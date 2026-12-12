module

public import DiskCovering.N15.Lower.Residual.TreeSoundness
public import DiskCovering.N15.Lower.Candidate.LocalBall
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Strict, completely consumed integer decoding of the actual N15 trees.
The wire format stores rational endpoints as numerator / positive denominator.
Original edge forces are retained without rescaling. An original cap weight
`L` is multiplied by 10^21 and a residual norm bound by 10^36; this common
positive scaling gives the integer normalization in `ForceCertificate`.
The parser checks the original support vector against the derived residual.
-/

namespace DiskCovering.N15.Lower.Residual.Forest
open Classification (Face Model)
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.CompactStream

def readRat : Reader ℚ := fun c => do
  let (num,c) ← readInt c
  let (den,c) ← readNat c
  if den = 0 then none else return ((num : ℚ)/(den : ℚ),c)

def readFace : Reader Face := fun c => do
  let (a,c) ← readNat c
  let (b,c) ← readNat c
  let (d,c) ← readNat c
  return ((a,b,d),c)

def readModel : Reader Model := fun c => do
  let (B,c) ← readNat c
  if B ≠ 10 ∧ B ≠ 11 then none else
    let (faces,c) ← readList readFace c
    return (⟨B,faces⟩,c)

def readBox : Reader AngleBox := fun c => do
  let (lo,c) ← readArray readRat c
  let (hi,c) ← readArray readRat c
  return (⟨lo,hi⟩,c)

structure OriginalCap where
  weight : Nat
  normal : IntPoint
  offset : Int
  support : IntPoint
  supportBound : Nat

def readOriginalCap : Reader OriginalCap := fun c => do
  let (weight,c) ← readNat c
  let (nx,c) ← readInt c
  let (ny,c) ← readInt c
  let (offset,c) ← readInt c
  let (sx,c) ← readInt c
  let (sy,c) ← readInt c
  let (bound,c) ← readNat c
  return (⟨weight,⟨nx,ny⟩,offset,⟨sx,sy⟩,bound⟩,c)

def OriginalCap.toCap (a : OriginalCap) : Cap :=
  ⟨a.weight*10^21,a.normal,a.offset,a.supportBound*10^36⟩

def readEdgeForce : Reader (IntPoint × Nat) := fun c => do
  let (x,c) ← readInt c
  let (y,c) ← readInt c
  let (bound,c) ← readNat c
  return ((⟨x,y⟩,bound),c)

def readForce (m : Model) : Reader ForceCertificate := fun c => do
  let (forces,c) ← readList readEdgeForce c
  let (caps,c) ← readList readOriginalCap c
  if forces.length ≠ m.rods.length ∨ caps.length+1 ≠ m.B then none else
    let rods := (m.rods.zip forces).map (fun (e,f) =>
      RodForce.mk e.1 e.2 f.1 f.2)
    let cert : ForceCertificate := ⟨m.B,rods,caps.map OriginalCap.toCap⟩
    let residuals := (List.finRange caps.length).all (fun i =>
      let a := caps.get i
      decide (cert.residual i.val a.toCap =
        ⟨a.support.x*10^36,a.support.y*10^36⟩) &&
      decide (a.support.sq ≤ (a.supportBound : Int)^2))
    if residuals then return (cert,c) else none

def readNode (m : Model) : Reader TreeNode := fun c => do
  let (incoming,c) ← readBox c
  let (box,c) ← readBox c
  let (tag,c) ← readNat c
  if tag = 0 then
    let (axis,c) ← readNat c
    let (cut,c) ← readRat c
    let (left,c) ← readNat c
    let (right,c) ← readNat c
    return (⟨incoming,box,.split axis cut left right⟩,c)
  else if tag = 1 then
    let (force,c) ← readForce m c
    return (⟨incoming,box,.dual force⟩,c)
  else if tag = 2 then
    return (⟨incoming,box,.local⟩,c)
  else none

def readForestCase : Reader ForestCase := fun c => do
  let (model,c) ← readModel c
  let (matrix,c) ← readArray readInt c
  let (nodes,c) ← readArray (readNode model) c
  return (⟨model,⟨model.B,matrix⟩,nodes⟩,c)

def readForestCases : Reader (Array ForestCase) := readArray readForestCase

def parseForestCases (p : Payload) : Option (Array ForestCase) :=
  parse p readForestCases

def readAnchorBox : Reader DiskCovering.N15.Lower.Candidate.AnchorBox := fun c => do
  let (xl,c) ← readRat c
  let (xh,c) ← readRat c
  let (yl,c) ← readRat c
  let (yh,c) ← readRat c
  return (⟨⟨xl,xh⟩,⟨yl,yh⟩⟩,c)

def parseReference (p : Payload) : Option (Array DiskCovering.N15.Lower.Candidate.AnchorBox) :=
  parse p (readArray readAnchorBox)

end DiskCovering.N15.Lower.Residual.Forest
