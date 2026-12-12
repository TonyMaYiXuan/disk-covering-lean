module

public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Classification.RootCounts
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog11_1
meta import DiskCovering.N12.Lower.Classification.OrbitCheck
meta import DiskCovering.N12.Lower.Classification.RootCounts
meta import DiskCovering.N12.Lower.Energy.Inputs.Catalog11_1

@[expose] public section
namespace DiskCovering.N12.Lower.Classification.OrbitCertificates
open DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Energy.Metric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog11_1_legal : catalog11_1.all (fun e => legalCheck 11 1 e.faces) = true := by native_decide

theorem catalog11_1_orbits_checked : orbitTableCheck 11 1 catalog11_1 75582 = true := by native_decide

theorem catalog11_1_disjoint : disjointOrbitCheck 11 1 catalog11_1 = true :=
  (orbitTableCheck_sound catalog11_1_orbits_checked).1

theorem catalog11_1_orbit_total : orbitTotal 11 1 catalog11_1 = 75582 :=
  (orbitTableCheck_sound catalog11_1_orbits_checked).2

theorem catalog11_1_count_matches : orbitTotal 11 1 catalog11_1 = rootedCount 11 1 := by
  have values := rootedCount_six_values
  simp only [List.cons.injEq] at values
  exact catalog11_1_orbit_total.trans values.2.2.2.2.2.1.symm

end DiskCovering.N12.Lower.Classification.OrbitCertificates
