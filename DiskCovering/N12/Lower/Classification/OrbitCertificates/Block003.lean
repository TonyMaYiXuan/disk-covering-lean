module

public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Classification.RootCounts
public import DiskCovering.N12.Lower.Metric.Catalog10_1.Inputs
meta import DiskCovering.N12.Lower.Classification.OrbitCheck
meta import DiskCovering.N12.Lower.Classification.RootCounts
meta import DiskCovering.N12.Lower.Metric.Catalog10_1.Inputs

@[expose] public section
namespace DiskCovering.N12.Classification
open DiskCovering.N12.Metric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog10_1_legal : catalog10_1.all (fun e => legalCheck 10 1 e.faces) = true := by native_decide

theorem catalog10_1_orbits_checked : orbitTableCheck 10 1 catalog10_1 19448 = true := by native_decide

theorem catalog10_1_disjoint : disjointOrbitCheck 10 1 catalog10_1 = true :=
  (orbitTableCheck_sound catalog10_1_orbits_checked).1

theorem catalog10_1_orbit_total : orbitTotal 10 1 catalog10_1 = 19448 :=
  (orbitTableCheck_sound catalog10_1_orbits_checked).2

theorem catalog10_1_count_matches : orbitTotal 10 1 catalog10_1 = rootedCount 10 1 := by
  have values := rootedCount_six_values
  simp only [List.cons.injEq] at values
  exact catalog10_1_orbit_total.trans values.2.2.2.1.symm

end DiskCovering.N12.Classification
