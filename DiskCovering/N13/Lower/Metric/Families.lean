module

public import DiskCovering.N13.Lower.Metric.Family9
public import DiskCovering.N13.Lower.Metric.Family10
public import DiskCovering.N13.Lower.Metric.Family11
public import DiskCovering.N13.Lower.Metric.Family12
public import DiskCovering.N13.Lower.Orbits.Catalog
public import DiskCovering.N13.Lower.Metric.ExclusionChecked

@[expose] public section

namespace DiskCovering.N13.Metric

theorem physical_family9 (r : Orbit.Representative) (hr : r ∈ Orbit.catalog9)
    (P : Physical 9 (decodedFaces 9 r.faces)) : r.kind = 2 := by
  simp only [Orbit.catalog9,List.flatten_cons,List.flatten_nil,List.mem_append,
    List.not_mem_nil,or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact physical_residual B9.physical0 h mask_rules_checked P
  · exact physical_residual B9.physical1 h mask_rules_checked P
  · exact physical_residual B9.physical2 h mask_rules_checked P
  · exact physical_residual B9.physical3 h mask_rules_checked P
  · exact physical_residual B9.physical4 h mask_rules_checked P
  · exact physical_residual B9.physical5 h mask_rules_checked P
  · exact physical_residual B9.physical6 h mask_rules_checked P
  · exact physical_residual B9.physical7 h mask_rules_checked P
  · exact physical_residual B9.physical8 h mask_rules_checked P
  · exact physical_residual B9.physical9 h mask_rules_checked P
  · exact physical_residual B9.physical10 h mask_rules_checked P
  · exact physical_residual B9.physical11 h mask_rules_checked P
  · exact physical_residual B9.physical12 h mask_rules_checked P
  · exact physical_residual B9.physical13 h mask_rules_checked P
  · exact physical_residual B9.physical14 h mask_rules_checked P
  · exact physical_residual B9.physical15 h mask_rules_checked P
  · exact physical_residual B9.physical16 h mask_rules_checked P
  · exact physical_residual B9.physical17 h mask_rules_checked P
  · exact physical_residual B9.physical18 h mask_rules_checked P
  · exact physical_residual B9.physical19 h mask_rules_checked P
  · exact physical_residual B9.physical20 h mask_rules_checked P
  · exact physical_residual B9.physical21 h mask_rules_checked P

theorem physical_family10 (r : Orbit.Representative) (hr : r ∈ Orbit.catalog10)
    (P : Physical 10 (decodedFaces 10 r.faces)) : r.kind = 2 := by
  simp only [Orbit.catalog10,List.flatten_cons,List.flatten_nil,List.mem_append,
    List.not_mem_nil,or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h
  · exact physical_residual B10.physical0 h mask_rules_checked P
  · exact physical_residual B10.physical1 h mask_rules_checked P
  · exact physical_residual B10.physical2 h mask_rules_checked P
  · exact physical_residual B10.physical3 h mask_rules_checked P
  · exact physical_residual B10.physical4 h mask_rules_checked P
  · exact physical_residual B10.physical5 h mask_rules_checked P
  · exact physical_residual B10.physical6 h mask_rules_checked P
  · exact physical_residual B10.physical7 h mask_rules_checked P
  · exact physical_residual B10.physical8 h mask_rules_checked P
  · exact physical_residual B10.physical9 h mask_rules_checked P
  · exact physical_residual B10.physical10 h mask_rules_checked P

theorem physical_family11 (r : Orbit.Representative) (hr : r ∈ Orbit.catalog11)
    (P : Physical 11 (decodedFaces 11 r.faces)) : r.kind = 2 := by
  simp only [Orbit.catalog11,List.flatten_cons,List.flatten_nil,List.mem_append,
    List.not_mem_nil,or_false] at hr
  rcases hr with h | h | h | h | h
  · exact physical_residual B11.physical0 h mask_rules_checked P
  · exact physical_residual B11.physical1 h mask_rules_checked P
  · exact physical_residual B11.physical2 h mask_rules_checked P
  · exact physical_residual B11.physical3 h mask_rules_checked P
  · exact physical_residual B11.physical4 h mask_rules_checked P

theorem physical_family12 (r : Orbit.Representative) (hr : r ∈ Orbit.catalog12)
    (P : Physical 12 (decodedFaces 12 r.faces)) : r.kind = 2 := by
  simp only [Orbit.catalog12,List.flatten_cons,List.flatten_nil,List.mem_append,
    List.not_mem_nil,or_false] at hr
  rcases hr with h | h
  · exact physical_residual B12.physical0 h mask_rules_checked P
  · exact physical_residual B12.physical1 h mask_rules_checked P

end DiskCovering.N13.Metric
