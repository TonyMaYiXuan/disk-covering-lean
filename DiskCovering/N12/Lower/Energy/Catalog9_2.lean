module

public import DiskCovering.N12.Lower.Energy.Certificates.Inputs
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_2
meta import DiskCovering.N12.Lower.Energy.Certificates.Inputs
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_2

@[expose] public section

namespace DiskCovering.N12.Lower.Energy.Metric
open Certificates.Metric (metricCertificates)
open Inputs.Metric (catalog9_2 catalog9_2_0 catalog9_2_1 catalog9_2_10 catalog9_2_2 catalog9_2_3 catalog9_2_4 catalog9_2_5 catalog9_2_6 catalog9_2_7 catalog9_2_8 catalog9_2_9)
open Geometry.Basic (length)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog9_2_0_bound : catalog9_2_0.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_1_bound : catalog9_2_1.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_2_bound : catalog9_2_2.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_3_bound : catalog9_2_3.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_4_bound : catalog9_2_4.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_5_bound : catalog9_2_5.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_6_bound : catalog9_2_6.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_7_bound : catalog9_2_7.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_8_bound : catalog9_2_8.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_9_bound : catalog9_2_9.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_10_bound : catalog9_2_10.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_2_length : catalog9_2.length = 2548 := by native_decide

theorem catalog9_2_bound : catalog9_2.all (entryCheck 9 metricCertificates) = true := by
  apply (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2)).mpr
  intro row member
  delta catalog9_2 at member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_10)).mp catalog9_2_10_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_9)).mp catalog9_2_9_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_8)).mp catalog9_2_8_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_7)).mp catalog9_2_7_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_6)).mp catalog9_2_6_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_5)).mp catalog9_2_5_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_4)).mp catalog9_2_4_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_3)).mp catalog9_2_3_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_2)).mp catalog9_2_2_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_1)).mp catalog9_2_1_bound row h)
  intro member
  exact (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_2_0)).mp catalog9_2_0_bound row member

theorem catalog9_2_residuals : residualIndices catalog9_2 = [2544, 2545, 2546, 2547] := by native_decide

end DiskCovering.N12.Lower.Energy.Metric
