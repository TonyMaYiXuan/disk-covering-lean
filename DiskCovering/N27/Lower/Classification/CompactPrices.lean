module

public import DiskCovering.N27.Lower.Classification.OneDeepFamily
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! Compact one-deep price certificates.

Each row has one shared table of radial angle vectors and one shared table
of owner certificates.  A joint leaf refers to these tables by checked
indices.  Star leaves store only their mode and expensive angle witness;
their square-root enclosure is reconstructed exactly from the same closed
interval with integer square root.  The original checker then checks this
enclosure, every derivative sign and every strict price inequality.

There is no new analytic assumption or accepted truncation.  All splits
are the original two closed halves, all four star branches are retained,
all references are bounds checked, and the input must be consumed in full.
The exported soundness theorems return the original certificate type and
the original complete checker; every existing actual-geometry consumer is
therefore unchanged.
-/
namespace DiskCovering.N27.Lower.Classification.CompactPrices

open DiskCovering.Exact.Interval DiskCovering.Geometry.Circle.HarmonicCapTree DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker
open Residual.PhaseClosure.CompactSourcesCodec

def gridAngle : Parser ℚ := do
  return (← nat : ℕ) / (10 ^ 9 : ℚ)

def readBounds : Parser Bounds := do
  return ⟨← rat, ← rat⟩

/-- This is a proposed enclosure, independently verified by the original
`ValueCertificate.check`.  Even a malformed argument cannot create a
mathematical fact through this reconstruction. -/
def sqrtGrid (q : ℚ) : Bounds :=
  let denominator : ℕ := 10 ^ 10
  let n := Nat.sqrt (q.num.toNat * denominator ^ 2 / q.den)
  let lo : ℚ := n / (denominator : ℚ)
  ⟨lo, if lo ^ 2 = q then lo else (n + 1 : ℕ) / (denominator : ℚ)⟩

def valueAt (box : Bounds) (angle : ℚ) : ValueCertificate :=
  ⟨angle, ⟨(sqrtGrid (1 - box.hi ^ 2 / 4)).lo,
    (sqrtGrid (1 - box.lo ^ 2 / 4)).hi⟩⟩

def readStarTree : ℕ → Bounds → Parser Tree
  | 0, _ => reject
  | fuel + 1, box => do
      let tag ← nat
      if tag = 3 then
        let left ← readStarTree fuel (leftHalf box)
        let right ← readStarTree fuel (rightHalf box)
        return .split left right
      else if tag = 0 then return .leaf .direct (valueAt box (← gridAngle))
      else if tag = 1 then
        return .leaf .increasing (valueAt (pointBounds box.hi) (← gridAngle))
      else if tag = 2 then
        return .leaf .decreasing (valueAt (pointBounds box.lo) (← gridAngle))
      else reject

def readStar (r : Row) : Parser DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate := do
  let shell ← readBounds
  let bound ← rat
  let a ← option (readStarTree 128 (DiskCovering.N27.Lower.Classification.OneDeepStarChecker.branchBox r shell 0))
  let b ← option (readStarTree 128 (DiskCovering.N27.Lower.Classification.OneDeepStarChecker.branchBox r shell 1))
  let c ← option (readStarTree 128 (DiskCovering.N27.Lower.Classification.OneDeepStarChecker.branchBox r shell 2))
  let d ← option (readStarTree 128 (DiskCovering.N27.Lower.Classification.OneDeepStarChecker.branchBox r shell 3))
  return ⟨shell, bound, ![a, b, c, d]⟩

def entry {α : Type} (table : Array α) : Parser α := do
  let index ← nat
  match table[index]? with
  | none => reject
  | some value => pure value

def readOwner (angles : Array (List ℚ)) : Parser OwnerCertificate := do
  return ⟨← gridAngle, ← entry angles⟩

def readEndpoint : Parser EndpointCertificate := do
  match ← nat with
  | 0 => return .asin (← gridAngle)
  | 1 => return .acos (← gridAngle)
  | 2 => return .mixed (← gridAngle) (← gridAngle)
  | _ => reject

def readJointLeaf (angles : Array (List ℚ)) (owners : Array OwnerCertificate) :
    Parser JointLeaf := do
  return ⟨← readEndpoint, ← gridAngle, ← entry angles, ← entry owners, ← nat⟩

def readJointTree (angles : Array (List ℚ)) (owners : Array OwnerCertificate) :
    ℕ → Parser JointTree
  | 0 => reject
  | fuel + 1 => do
      let tag ← nat
      if tag = 0 then return .empty
      else if tag = 1 then return .leaf (← readJointLeaf angles owners)
      else if tag = 2 then
        return .ownerSplit (← readJointTree angles owners fuel)
          (← readJointTree angles owners fuel)
      else if tag = 3 then
        return .shellSplit (← readJointTree angles owners fuel)
          (← readJointTree angles owners fuel)
      else reject

def readOuterTree (owners : Array OwnerCertificate) : ℕ → Parser OuterTree
  | 0 => reject
  | fuel + 1 => do
      match ← nat with
      | 0 => return .leaf (← entry owners)
      | 1 => return .split (← readOuterTree owners fuel) (← readOuterTree owners fuel)
      | _ => reject

structure Payload where
  stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate
  single : Option JointTree
  double : Option JointTree
  triple : Option JointTree
  quadruple : Option JointTree
  outer : OuterTree
  auxiliary : List ℚ

def readPayload (r : Row) : Parser Payload := do
  let version ← nat
  if version ≠ 1 then reject else do
    let angles ← array (list gridAngle)
    let owners ← array (readOwner angles)
    let stars ← array (readStar r)
    let single ← option (readJointTree angles owners 128)
    let double ← option (readJointTree angles owners 128)
    let triple ← option (readJointTree angles owners 128)
    let quadruple ← option (readJointTree angles owners 128)
    let outer ← readOuterTree owners 128
    let auxiliary ← list gridAngle
    return ⟨stars, single, double, triple, quadruple, outer, auxiliary⟩

def decodeRow (r : Row) (text : String) : Option DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate := do
  let p ← parseCompressed (readPayload r) text
  let single ← p.single
  if p.triple.isNone && p.quadruple.isNone && p.auxiliary.isEmpty then
    some ⟨p.stars, single, p.double, p.outer⟩
  else none

def decodeFamily (f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family) (text : String) :
    Option DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate := do
  let p ← parseCompressed (readPayload f.base) text
  some ⟨p.stars, ![p.single, p.double, p.triple, p.quadruple], p.outer, p.auxiliary⟩

def checkRow (r : Row) (text : String) : Bool :=
  match decodeRow r text with
  | none => false
  | some c => c.check r

def checkFamily (f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family) (text : String) : Bool :=
  match decodeFamily f text with
  | none => false
  | some c => c.check f

theorem row_sound {r : Row} {text : String} (h : checkRow r text = true) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate, c.check r = true := by
  unfold checkRow at h
  cases hc : decodeRow r text with
  | none => simp [hc] at h
  | some c => exact ⟨c, by simpa only [hc] using h⟩

theorem family_sound {f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family} {text : String}
    (h : checkFamily f text = true) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate, c.check f = true := by
  unfold checkFamily at h
  cases hc : decodeFamily f text with
  | none => simp [hc] at h
  | some c => exact ⟨c, by simpa only [hc] using h⟩



end DiskCovering.N27.Lower.Classification.CompactPrices
