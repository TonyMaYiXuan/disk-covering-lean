module

public import DiskCovering.N12.Lower.Energy.Certificates.Inputs
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog11_1
meta import DiskCovering.N12.Lower.Energy.Certificates.Inputs
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N12.Lower.Energy.Inputs.Catalog11_1

@[expose] public section

namespace DiskCovering.N12.Lower.Energy.Metric
open Certificates.Metric (metricCertificates)
open Inputs.Metric (catalog11_1 catalog11_1_0 catalog11_1_1 catalog11_1_10 catalog11_1_11 catalog11_1_12 catalog11_1_13 catalog11_1_2 catalog11_1_3 catalog11_1_4 catalog11_1_5 catalog11_1_6 catalog11_1_7 catalog11_1_8 catalog11_1_9)
open Geometry.Basic (length)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog11_1_0_bound : catalog11_1_0.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_1_bound : catalog11_1_1.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_2_bound : catalog11_1_2.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_3_bound : catalog11_1_3.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_4_bound : catalog11_1_4.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_5_bound : catalog11_1_5.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_6_bound : catalog11_1_6.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_7_bound : catalog11_1_7.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_8_bound : catalog11_1_8.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_9_bound : catalog11_1_9.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_10_bound : catalog11_1_10.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_11_bound : catalog11_1_11.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_12_bound : catalog11_1_12.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_13_bound : catalog11_1_13.all (entryCheck 11 metricCertificates) = true := by native_decide

theorem catalog11_1_length : catalog11_1.length = 3471 := by native_decide

theorem catalog11_1_bound : catalog11_1.all (entryCheck 11 metricCertificates) = true := by
  apply (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1)).mpr
  intro row member
  delta catalog11_1 at member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_13)).mp catalog11_1_13_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_12)).mp catalog11_1_12_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_11)).mp catalog11_1_11_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_10)).mp catalog11_1_10_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_9)).mp catalog11_1_9_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_8)).mp catalog11_1_8_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_7)).mp catalog11_1_7_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_6)).mp catalog11_1_6_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_5)).mp catalog11_1_5_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_4)).mp catalog11_1_4_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_3)).mp catalog11_1_3_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_2)).mp catalog11_1_2_bound row h)
  intro member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_1)).mp catalog11_1_1_bound row h)
  intro member
  exact (List.all_eq_true (p := entryCheck 11 metricCertificates) (l := catalog11_1_0)).mp catalog11_1_0_bound row member

theorem catalog11_1_residuals : residualIndices catalog11_1 = [328, 966, 1208, 1533, 2168, 2865, 2954, 3011, 3101, 3128, 3161, 3216, 3383, 3454, 3455, 3456, 3457, 3458, 3459, 3460, 3461, 3462, 3463, 3464, 3465, 3466, 3467, 3468, 3469, 3470] := by native_decide

end DiskCovering.N12.Lower.Energy.Metric
