module

public import DiskCovering.N13.Lower.Energy.AssignmentChecked

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

theorem exclude_family9 (r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative) (hr : r ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.catalog9)
    (P : Physical 9 (decodedFaces 9 r.faces)) (hs : P.rho < radius) : False := by
  have hm := residual_contains (b := 9) hr (physical_family9 r hr P)
  apply exclude_residual routes_checked (p := (9,r.faces)) _ P hs
  simp only [residualList,List.mem_append]
  tauto

theorem exclude_family10 (r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative) (hr : r ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.catalog10)
    (P : Physical 10 (decodedFaces 10 r.faces)) (hs : P.rho < radius) : False := by
  have hm := residual_contains (b := 10) hr (physical_family10 r hr P)
  apply exclude_residual routes_checked (p := (10,r.faces)) _ P hs
  simp only [residualList,List.mem_append]
  tauto

theorem exclude_family11 (r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative) (hr : r ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.catalog11)
    (P : Physical 11 (decodedFaces 11 r.faces)) (hs : P.rho < radius) : False := by
  have hm := residual_contains (b := 11) hr (physical_family11 r hr P)
  apply exclude_residual routes_checked (p := (11,r.faces)) _ P hs
  simp only [residualList,List.mem_append]
  tauto

theorem exclude_family12 (r : DiskCovering.N13.Lower.Combinatorics.Orbit.Representative) (hr : r ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.catalog12)
    (P : Physical 12 (decodedFaces 12 r.faces)) (hs : P.rho < radius) : False := by
  have hm := residual_contains (b := 12) hr (physical_family12 r hr P)
  apply exclude_residual routes_checked (p := (12,r.faces)) _ P hs
  simp only [residualList,List.mem_append]
  tauto

end DiskCovering.N13.Lower.Energy.Metric
