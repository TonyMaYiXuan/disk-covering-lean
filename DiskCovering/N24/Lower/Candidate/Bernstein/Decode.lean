module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Checker

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)
open Exact.Certificate.CompactStream
abbrev Decoder (α : Type) := StateT Cursor Option α

def reject {α : Type} : Decoder α := fun _ => none

def fin {n : Nat} : Decoder (Fin n) := do
  let i ← readNat
  if hi : i < n then return ⟨i,hi⟩ else reject

def phase : Decoder Phase := do
  let r ← readNat
  let p ← readNat
  let q ← readNat
  if r<3 ∧ p<2^15 ∧ q<2^15 ∧ (p &&& q)=0 then return ⟨r,p,q⟩ else reject

def rounded : Decoder Rounded := do
  let c ← readInt
  let s ← readInt
  let d ← readNat
  return ⟨c,s,(d:Int)⟩

def readFrequency : Decoder (Anchor × Int) := do
  let i ← fin
  let w ← readInt
  if w=0 then reject else return (i,w)

def readMode : Decoder HessianMode := do
  let ph ← phase
  let coeff ← rounded
  let f ← readList readFrequency
  if f.Pairwise (fun p q => p.1 < q.1) ∧ (f.map Prod.snd).sum=0 ∧
      (f.map (fun p => p.2.natAbs)).sum ≤ 4 then
    return ⟨ph,coeff,f⟩
  else reject

def readSparseRod : Decoder (Rod × Rounded) := do
  let j ← fin
  let val ← rounded
  return (j,val)

def readScalar : Decoder ScalarMode := do
  let ph ← phase
  let sparse ← readList readSparseRod
  if sparse.Pairwise (fun p q => p.1 < q.1) then
    let rods := sparse.foldl (fun t z => t.set! z.1.val z.2) (Array.replicate 90 (⟨0,0,0⟩ : Rounded))
    return ⟨ph,rods⟩
  else reject

def pair : Decoder (Int × Int) := do
  let c ← readInt
  let s ← readInt
  return (c,s)

def sourceFromBlocks (trig scalar : Payload) (hs : List Payload) : Option Source := do
  let t ← Exact.Certificate.CompactStream.parse trig (readMany pair 108)
  let x ← Exact.Certificate.CompactStream.parse scalar (readList readScalar)
  let parts ← hs.mapM (fun b => Exact.Certificate.CompactStream.parse b (readList readMode))
  let h := parts.flatten
  if h.length=5671 ∧ x.length=106 then
    return ⟨t.toArray,h.toArray,x.toArray⟩
  else none

end DiskCovering.N24.Lower.Candidate.Bernstein
