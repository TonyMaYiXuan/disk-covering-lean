module

public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Classification.RootCounts
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog10_2
meta import DiskCovering.N12.Lower.Classification.OrbitCheck
meta import DiskCovering.N12.Lower.Classification.RootCounts
meta import DiskCovering.N12.Lower.Energy.Inputs.Catalog10_2

@[expose] public section
namespace DiskCovering.N12.Lower.Classification.OrbitCertificates
open DiskCovering.N12.Lower.Energy.Inputs.Metric DiskCovering.N12.Lower.Energy.Metric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog10_2_legal : catalog10_2.all (fun e => legalCheck 10 2 e.faces) = true := by native_decide

theorem catalog10_2_orbits_checked : orbitTableCheck 10 2 catalog10_2 388960 = true := by native_decide

theorem catalog10_2_disjoint : disjointOrbitCheck 10 2 catalog10_2 = true :=
  (orbitTableCheck_sound catalog10_2_orbits_checked).1

theorem catalog10_2_orbit_total : orbitTotal 10 2 catalog10_2 = 388960 :=
  (orbitTableCheck_sound catalog10_2_orbits_checked).2

theorem catalog10_2_count_matches : orbitTotal 10 2 catalog10_2 = rootedCount 10 2 := by
  have values := rootedCount_six_values
  simp only [List.cons.injEq] at values
  exact catalog10_2_orbit_total.trans values.2.2.2.2.1.symm

end DiskCovering.N12.Lower.Classification.OrbitCertificates
