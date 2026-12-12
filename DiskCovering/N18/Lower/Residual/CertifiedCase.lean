module

public import DiskCovering.N18.Lower.Residual.WholeTreeTransport

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest
open Root (thresholdU)

open DiskCovering.N18.Lower.Exact.RationalBoxTree

/-- An exclusion paired with its actual geometric domain.  Both constructors
below build the proof from the checked arithmetic tree; there is no assumed
continuous field in the generated data. -/
structure CertifiedCase where
  anchors : ℕ
  graph : Graph anchors
  matrix : QDBM (anchors+1)
  excludes : ∀ {r : ℝ}, (R : Realization graph r) → r ≤ (thresholdU : ℝ) →
    matrix.Contains R.theta → False

def CertifiedCase.direct (d : DirectRecord) (hc : d.check = true) : CertifiedCase :=
  ⟨d.anchors, d.graph, d.matrix, fun R hr hm => d.excludes hc R hr hm⟩

def CertifiedCase.transport (d : DirectRecord) (t : TreeTransport d)
    (hd : d.check = true) (ht : t.check = true) : CertifiedCase :=
  ⟨d.anchors, t.target, t.matrix, fun R hr hm => t.excludes hd ht R hr hm⟩

end DiskCovering.N18.Lower.Residual.Forest
