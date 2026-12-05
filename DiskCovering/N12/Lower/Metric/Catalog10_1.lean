module

public import DiskCovering.N12.Lower.Metric.Certificates.Inputs
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N12.Lower.Metric.Catalog10_1.Inputs
meta import DiskCovering.N12.Lower.Metric.Certificates.Inputs
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N12.Lower.Metric.Catalog10_1.Inputs

@[expose] public section

namespace DiskCovering.N12.Metric

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog10_1_0_bound : catalog10_1_0.all (entryCheck 10 metricCertificates) = true := by native_decide

theorem catalog10_1_1_bound : catalog10_1_1.all (entryCheck 10 metricCertificates) = true := by native_decide

theorem catalog10_1_2_bound : catalog10_1_2.all (entryCheck 10 metricCertificates) = true := by native_decide

theorem catalog10_1_3_bound : catalog10_1_3.all (entryCheck 10 metricCertificates) = true := by native_decide

theorem catalog10_1_4_bound : catalog10_1_4.all (entryCheck 10 metricCertificates) = true := by native_decide

theorem catalog10_1_length : catalog10_1.length = 1004 := by native_decide

theorem catalog10_1_bound : catalog10_1.all (entryCheck 10 metricCertificates) = true := by
  apply (List.all_eq_true (p := entryCheck 10 metricCertificates) (l := catalog10_1)).mpr
  intro row member
  delta catalog10_1 at member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 10 metricCertificates) (l := catalog10_1_4)).mp catalog10_1_4_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 10 metricCertificates) (l := catalog10_1_3)).mp catalog10_1_3_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 10 metricCertificates) (l := catalog10_1_2)).mp catalog10_1_2_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 10 metricCertificates) (l := catalog10_1_1)).mp catalog10_1_1_bound row h)
  intro member
  exact (List.all_eq_true (p := entryCheck 10 metricCertificates) (l := catalog10_1_0)).mp catalog10_1_0_bound row member

theorem catalog10_1_residuals : residualIndices catalog10_1 = [997, 1002, 1003] := by native_decide

end DiskCovering.N12.Metric
