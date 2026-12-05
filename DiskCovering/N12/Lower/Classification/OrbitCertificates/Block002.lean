module

public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Classification.RootCounts
public import DiskCovering.N12.Lower.Metric.Catalog9_3.Inputs
meta import DiskCovering.N12.Lower.Classification.OrbitCheck
meta import DiskCovering.N12.Lower.Classification.RootCounts
meta import DiskCovering.N12.Lower.Metric.Catalog9_3.Inputs

@[expose] public section
namespace DiskCovering.N12.Classification
open DiskCovering.N12.Metric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog9_3_legal : catalog9_3.all (fun e => legalCheck 9 3 e.faces) = true := by native_decide

theorem catalog9_3_orbits_checked : orbitTableCheck 9 3 catalog9_3 2252250 = true := by native_decide

theorem catalog9_3_disjoint : disjointOrbitCheck 9 3 catalog9_3 = true :=
  (orbitTableCheck_sound catalog9_3_orbits_checked).1

theorem catalog9_3_orbit_total : orbitTotal 9 3 catalog9_3 = 2252250 :=
  (orbitTableCheck_sound catalog9_3_orbits_checked).2

theorem catalog9_3_count_matches : orbitTotal 9 3 catalog9_3 = rootedCount 9 3 := by
  have values := rootedCount_six_values
  simp only [List.cons.injEq] at values
  exact catalog9_3_orbit_total.trans values.2.2.1.symm

end DiskCovering.N12.Classification
