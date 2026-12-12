module

public import DiskCovering.N12.Lower.Classification.OrbitLegal
public import DiskCovering.N12.Lower.Classification.ActionChecks
public import DiskCovering.N12.Lower.Classification.OrbitCertificates

@[expose] public section

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Classification.OrbitCertificates (catalog10_1_legal catalog10_2_legal catalog11_1_legal catalog9_1_legal catalog9_2_legal catalog9_3_legal)
open DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Energy.Metric

theorem catalog9_1_orbit_legal : catalog9_1.all (fun e => orbitLegalCheck 9 1 e.faces) = true :=
  orbitLegalCheck_all_of_legal catalog9_1_legal catalog9_1_action_legal

theorem catalog9_2_orbit_legal : catalog9_2.all (fun e => orbitLegalCheck 9 2 e.faces) = true :=
  orbitLegalCheck_all_of_legal catalog9_2_legal catalog9_2_action_legal

theorem catalog9_3_orbit_legal : catalog9_3.all (fun e => orbitLegalCheck 9 3 e.faces) = true :=
  orbitLegalCheck_all_of_legal catalog9_3_legal catalog9_3_action_legal

theorem catalog10_1_orbit_legal : catalog10_1.all (fun e => orbitLegalCheck 10 1 e.faces) = true :=
  orbitLegalCheck_all_of_legal catalog10_1_legal catalog10_1_action_legal

theorem catalog10_2_orbit_legal : catalog10_2.all (fun e => orbitLegalCheck 10 2 e.faces) = true :=
  orbitLegalCheck_all_of_legal catalog10_2_legal catalog10_2_action_legal

theorem catalog11_1_orbit_legal : catalog11_1.all (fun e => orbitLegalCheck 11 1 e.faces) = true :=
  orbitLegalCheck_all_of_legal catalog11_1_legal catalog11_1_action_legal

end DiskCovering.N12.Lower.Classification
