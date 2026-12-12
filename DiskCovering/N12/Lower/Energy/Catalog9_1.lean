module

public import DiskCovering.N12.Lower.Energy.Certificates.Inputs
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_1
meta import DiskCovering.N12.Lower.Energy.Certificates.Inputs
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N12.Lower.Energy.Inputs.Catalog9_1

@[expose] public section

namespace DiskCovering.N12.Lower.Energy.Metric
open Certificates.Metric (metricCertificates)
open Inputs.Metric (catalog9_1 catalog9_1_0 catalog9_1_1)
open Geometry.Basic (length)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog9_1_0_bound : catalog9_1_0.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_1_1_bound : catalog9_1_1.all (entryCheck 9 metricCertificates) = true := by native_decide

theorem catalog9_1_length : catalog9_1.length = 291 := by native_decide

theorem catalog9_1_bound : catalog9_1.all (entryCheck 9 metricCertificates) = true := by
  apply (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_1)).mpr
  intro row member
  delta catalog9_1 at member
  rw [List.mem_append] at member
  refine Or.elim member ?_ (fun h =>
    (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_1_1)).mp catalog9_1_1_bound row h)
  intro member
  exact (List.all_eq_true (p := entryCheck 9 metricCertificates) (l := catalog9_1_0)).mp catalog9_1_0_bound row member

theorem catalog9_1_residuals : residualIndices catalog9_1 = [290] := by native_decide

end DiskCovering.N12.Lower.Energy.Metric
