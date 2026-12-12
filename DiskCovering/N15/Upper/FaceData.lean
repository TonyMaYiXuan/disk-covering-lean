module

public import DiskCovering.N15.Upper.Data
meta import DiskCovering.N15.Upper.Data

@[expose] public section

/-! A single finite checker classifies the actual 39 faces.  Its inputs are
the original contact edges and the four retained rational slack witnesses;
it does not duplicate the face list or any coordinate table. -/
namespace DiskCovering.N15.Upper
open Geometry.Rod.MeshCertificate

/-- The equal-node case is included so that a center covers itself. -/
def linked (a b : ℕ) : Bool :=
  decide (a = b ∨ (a, b) ∈ Root.dataEdges ∨ (b, a) ∈ Root.dataEdges)

def isCenter (a : ℕ) : Bool := decide (11 ≤ a ∧ a < 26)

def oneCheck (f : Face) : Bool :=
  (List.range 15).any fun i =>
    linked f.a (11 + i) && linked f.b (11 + i) && linked f.c (11 + i)

def twoCheck (f : Face) : Bool :=
  isCenter f.b && isCenter f.c && linked f.a f.b && linked f.a f.c

def activeCheck (f : Face) : Bool :=
  (List.range 13).any fun i =>
    linked (26 + i) f.a && linked (26 + i) f.b && linked (26 + i) f.c

def slackCheck (f : Face) : Bool :=
  slackWitnesses.any fun w => decide
    (f.a = 11 + w.1.1 ∧ f.b = 11 + w.1.2.1 ∧ f.c = 11 + w.1.2.2)

def threeCheck (f : Face) : Bool :=
  isCenter f.a && isCenter f.b && isCenter f.c && (activeCheck f || slackCheck f)

def faceCheck (f : Face) : Bool := oneCheck f || twoCheck f || threeCheck f

set_option maxRecDepth 8192 in
theorem all_faces_checked : finalFaces.all faceCheck = true := by native_decide

end DiskCovering.N15.Upper
