module

public import DiskCovering.N25.Root.ExactRoot
public import DiskCovering.N25.Upper.Data

@[expose] public section

/-! The exact 25 centers, boundary anchors and common witnesses, all normalized
by the one public radius.  The rational-pair source table is shared with the
finite checks, so there is no independent real-valued coordinate copy. -/

namespace DiskCovering.N25
open QuadraticMeshCertificate
noncomputable section

def centers : Fin 25 → Point :=
  fun i => vsmul radius (denote (UpperData.centerData i))

def anchors (i : Fin 16) : Point :=
  vsmul radius (denote (UpperData.anchorData i))

def witnesses (k : Fin 32) : Point :=
  vsmul radius (denote (UpperData.witnessData k))

def vertices (n : ℕ) : Point :=
  vsmul radius (denote (UpperData.vertexData n))

@[simp] theorem vertices_center (i : Fin 25) : vertices i.val = centers i := by
  simp only [vertices, centers, UpperData.vertexData_center]

@[simp] theorem vertices_anchor (i : Fin 16) : vertices (25+i.val) = anchors i := by
  simp only [vertices, anchors, UpperData.vertexData_anchor]

@[simp] theorem vertices_origin : vertices 24 = (0, 0) := by
  simp [vertices, UpperData.origin_data, vsmul]

end
end DiskCovering.N25
