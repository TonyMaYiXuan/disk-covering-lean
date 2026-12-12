module

public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Classification.RootCounts
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_1
meta import DiskCovering.N12.Lower.Classification.OrbitCheck
meta import DiskCovering.N12.Lower.Classification.RootCounts
meta import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_1

@[expose] public section
namespace DiskCovering.N12.Lower.Classification.OrbitCertificates
open DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Energy.Metric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog9_1_legal : catalog9_1.all (fun e => legalCheck 9 1 e.faces) = true := by native_decide

theorem catalog9_1_orbits_checked : orbitTableCheck 9 1 catalog9_1 5005 = true := by native_decide

theorem catalog9_1_disjoint : disjointOrbitCheck 9 1 catalog9_1 = true :=
  (orbitTableCheck_sound catalog9_1_orbits_checked).1

theorem catalog9_1_orbit_total : orbitTotal 9 1 catalog9_1 = 5005 :=
  (orbitTableCheck_sound catalog9_1_orbits_checked).2

theorem catalog9_1_count_matches : orbitTotal 9 1 catalog9_1 = rootedCount 9 1 := by
  have values := rootedCount_six_values
  simp only [List.cons.injEq] at values
  exact catalog9_1_orbit_total.trans values.1.symm

end DiskCovering.N12.Lower.Classification.OrbitCertificates
