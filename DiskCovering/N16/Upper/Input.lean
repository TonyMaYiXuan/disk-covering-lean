module

public import DiskCovering.Geometry.Rod.MeshCertificate



@[expose] public section

namespace DiskCovering.N16.Upper.Input

open Geometry.Rod.MeshCertificate



/-! Exact index binding for the original twelve quarter-disk regions. -/

def initial : List Geometry.Rod.MeshCertificate.Face := [⟨0,7,9⟩,⟨0,9,10⟩,⟨0,10,8⟩]

def steps : List Step := [.edge 0 7 9 3,.insert 0 3 9 5,.insert 0 9 10 2,.insert 0 10 8 6,.edge 8 0 6 4,.edge 4 0 6 1,.flip 0 5 9 2,.flip 0 2 10 6,.flip 0 2 6 1,.flip 6 10 8 4]

def final : List Geometry.Rod.MeshCertificate.Face := [⟨3,7,9⟩,⟨0,3,5⟩,⟨3,9,5⟩,⟨2,9,10⟩,⟨1,6,4⟩,⟨0,5,2⟩,⟨2,5,9⟩,⟨2,10,6⟩,⟨0,2,1⟩,⟨1,2,6⟩,⟨4,6,10⟩,⟨4,10,8⟩]

def faces : Fin 12 → Geometry.Rod.MeshCertificate.Face := ![⟨3,7,9⟩,⟨0,3,5⟩,⟨3,9,5⟩,⟨2,9,10⟩,⟨1,6,4⟩,⟨0,5,2⟩,⟨2,5,9⟩,⟨2,10,6⟩,⟨0,2,1⟩,⟨1,2,6⟩,⟨4,6,10⟩,⟨4,10,8⟩]

def owners : Fin 12 → Fin 16 := ![4,0,4,8,2,0,8,8,0,2,12,12]

def quarterAnchors : Fin 4 → ℕ := ![7,9,10,8]

def capCenters : Fin 3 → Fin 16 := ![4,8,12]

def slackVertices : Fin 2 → ℕ := ![5,6]

theorem trace_endpoint : run steps initial = final := by decide +kernel

theorem final_faces : final = List.ofFn faces := by decide +kernel


end DiskCovering.N16.Upper.Input

