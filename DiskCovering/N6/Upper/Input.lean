module

public import DiskCovering.N6.Configuration
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! The actual upper-half fan and finite triangle subdivision for six disks.
The finite rewrite is proved here; geometric validity and covering are separate. -/

namespace DiskCovering.N6.Upper.UpperInput
open Root (a b point1 point2 point5 pointA pointB pointC pointD)
open Geometry.Rod.MeshCertificate
noncomputable section

/-- `O,V,P₂,P₅,P₁,U,A,B,C,D`, with the actual six-disk parameters. -/
def vertices : ℕ → Point
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => point2 b radius
  | 3 => point5 a radius
  | 4 => point1 a radius
  | 5 => (-1,0)
  | 6 => pointA a
  | 7 => pointB b
  | 8 => pointC a b radius
  | 9 => pointD a radius
  | _ => (0,0)

def anchors : Fin 5 → Point :=
  ![(1,0), point2 b radius, point5 a radius, point1 a radius, (-1,0)]

def arcCenters : Fin 4 → Fin 6 := ![1,2,3,0]

def slackWitness : Point := (-(1:ℝ)/10, (31:ℝ)/100)

def initial : List Face := [⟨0,1,2⟩,⟨0,2,3⟩,⟨0,3,4⟩,⟨0,4,5⟩]

def steps : List Step :=
  [.edge 0 1 2 7, .edge 5 0 4 6, .edge 3 4 0 9,
   .insert 0 2 3 8, .flip 0 7 2 8, .flip 0 8 3 9,
   .flip 0 9 4 6, .flip 0 8 9 6, .merge 6 7 8 0]

def final : List Face :=
  [⟨1,2,7⟩,⟨4,5,6⟩,⟨2,3,8⟩,⟨2,8,7⟩,
   ⟨3,9,8⟩,⟨4,6,9⟩,⟨6,8,9⟩,⟨6,7,8⟩]

/-- This is only the finite face rewrite, not a proof of its geometric premises. -/
theorem trace_endpoint : run steps initial = final := by decide +kernel

end
end DiskCovering.N6.Upper.UpperInput
