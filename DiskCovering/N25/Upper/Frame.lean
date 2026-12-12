module

public import DiskCovering.N25.Configuration
public import DiskCovering.N25.Upper.Data

@[expose] public section

namespace DiskCovering.N25.Upper
open Geometry.Basic (vsmul)
open QuadraticMeshCertificate
noncomputable section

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
end DiskCovering.N25.Upper
