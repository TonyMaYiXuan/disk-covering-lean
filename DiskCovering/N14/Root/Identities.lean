module

public import DiskCovering.N14.Root.Program
public import DiskCovering.N14.Root.IdentityData
public import DiskCovering.N14.Root.Chart
meta import DiskCovering.N14.Root.Program
meta import DiskCovering.N14.Root.IdentityData
meta import DiskCovering.N14.Root.Chart

@[expose] public section
namespace DiskCovering.N14.Root
open PolynomialSemantics

namespace IdentityChecks

theorem radiusBinding_check :
    checkIdentities Input.chartPolynomial Program.radiusBinding IdentityData.radiusBinding = true := by
  native_decide

theorem normalization_check :
    checkIdentities Input.chartPolynomial Program.normalization IdentityData.normalization = true := by
  native_decide

theorem rods_check :
    checkIdentities Input.chartPolynomial Program.rods IdentityData.rods = true := by
  native_decide

theorem anchors_check :
    checkIdentities Input.chartPolynomial Program.anchors IdentityData.anchors = true := by
  native_decide

theorem inactiveWitnesses_check :
    checkIdentities Input.chartPolynomial Program.inactiveWitnesses IdentityData.inactiveWitnesses = true := by
  native_decide

theorem freeStationarity_check :
    checkIdentities Input.chartPolynomial Program.freeStationarity IdentityData.freeStationarity = true := by
  native_decide

theorem anchorTangency_check :
    checkIdentities Input.chartPolynomial Program.anchorTangency IdentityData.anchorTangency = true := by
  native_decide

end IdentityChecks

namespace Program

theorem radiusBinding_zero : ∀ e ∈ radiusBinding, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.radiusBinding_check

theorem normalization_zero : ∀ e ∈ normalization, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.normalization_check

theorem rods_zero : ∀ e ∈ rods, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.rods_check

theorem anchors_zero : ∀ e ∈ anchors, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.anchors_check

theorem inactiveWitnesses_zero : ∀ e ∈ inactiveWitnesses, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.inactiveWitnesses_check

theorem freeStationarity_zero : ∀ e ∈ freeStationarity, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.freeStationarity_check

theorem anchorTangency_zero : ∀ e ∈ anchorTangency, e.eval chartVariable = 0 :=
  checkIdentities_sound chartPolynomial_zero _ _ IdentityChecks.anchorTangency_check

theorem identities_zero : ∀ e ∈ identities, e.eval chartVariable = 0 := by
  intro e he
  simp only [identities, List.mem_append, or_assoc] at he
  rcases he with h | h | h | h | h | h | h
  · exact radiusBinding_zero e h
  · exact normalization_zero e h
  · exact rods_zero e h
  · exact anchors_zero e h
  · exact inactiveWitnesses_zero e h
  · exact freeStationarity_zero e h
  · exact anchorTangency_zero e h

end Program
end DiskCovering.N14.Root
