module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N22.Lower.Residual.RepeatedEndpointRectangleCertificate

@[expose] public section

namespace DiskCovering.N22.Lower.Certificates.FanDecoder

open Exact.Certificate.CompactStream

def readScaled (d : ℕ) : Reader ℚ := fun c => do
  let (value, next) ← readNat c
  return ((value : ℚ) / (d : ℚ), next)

def readFlag : Reader Bool := fun c => do
  let (v, next) ← readNat c
  match v with
  | 0 => return (false, next)
  | 1 => return (true, next)
  | _ => none

def readResource : Reader Residual.Compact.RectangleGate.ResourceCap := fun c => do
  let (first, c) ← readScaled (10^12) c
  let (second, c) ← readScaled (10^12) c
  return (⟨first, second⟩, c)

def readOrdinary : Reader Residual.EndpointRectangleCertificate.Leaf := fun c => do
  let (root, c) ← readScaled (10^16) c
  let (lower, c) ← readScaled (10^16) c
  let (empty, c) ← readFlag c
  let (sine, c) ← readFlag c
  let (cap, c) ← readScaled (10^12) c
  let (resource, c) ← readResource c
  return (⟨⟨root, lower⟩, empty, ⟨sine, cap⟩, resource⟩, c)

def readRepeated : Reader Residual.RepeatedEndpointRectangleCertificate.Leaf := fun c => do
  let (base, c) ← readOrdinary c
  let (middle, c) ← readResource c
  return (⟨base.radial, base.empty, base.angle, base.resource, middle⟩, c)

/-- Interior nodes bisect the arc or the bounded radial interval. A radial
split in the tail is rejected. Every leaf tag is range-checked. -/
def readTree {L T : Type} (leaves : Array L) (leaf : L → T)
    (arc radial : ℚ → T → T → T) (tail : Bool) : Nat → ℚ → ℚ → ℚ → ℚ → Reader T
  | 0, _, _, _, _ => fun _ => none
  | fuel + 1, al, ah, dl, dh => fun c => do
    let (tag, c) ← readNat c
    if tag = 0 then
      let mid := (al + ah) / 2
      let (left, c) ← readTree leaves leaf arc radial tail fuel al mid dl dh c
      let (right, c) ← readTree leaves leaf arc radial tail fuel mid ah dl dh c
      return (arc mid left right, c)
    else if tag = 1 then
      if tail then none else
        let mid := (dl + dh) / 2
        let (left, c) ← readTree leaves leaf arc radial tail fuel al ah dl mid c
        let (right, c) ← readTree leaves leaf arc radial tail fuel al ah mid dh c
        return (radial mid left right, c)
    else
      return (leaf (← leaves[tag - 2]?), c)

def decode {L T : Type} (getLeaf : Reader L) (leaf : L → T)
    (arc radial : ℚ → T → T → T) (minimum : ℚ) (payload : Payload) : Option (T × T) :=
  parse payload fun c => do
    let (leaves, c) ← readArray getLeaf c
    let read := readTree leaves leaf arc radial
    let (main, c) ← read false 48 0 Residual.ScalarPointCertificate.rationalCap minimum (21/10) c
    let (tail, c) ← read true 48 0 Residual.ScalarPointCertificate.rationalCap (21/10) (21/10) c
    return ((main, tail), c)

open Residual.EndpointRectangleCertificate in
  def ordinary := decode readOrdinary Tree.leaf Tree.splitArc Tree.splitRadius

open Residual.RepeatedEndpointRectangleCertificate in
  def repeated := decode readRepeated Tree.leaf Tree.splitArc Tree.splitRadius

/-- Both trees and every integer in the payload must be consumed for acceptance. -/
def accept {T : Type} (check : T → T → Bool) : Option (T × T) → Bool
  | none => false
  | some (main, tail) => check main tail

theorem accepted {T : Type} (check : T → T → Bool) (fallback : T) (data : Option (T × T))
    (h : accept check data = true) :
    check (data.getD (fallback, fallback)).1 (data.getD (fallback, fallback)).2 = true := by
  cases data with
  | none => simp [accept] at h
  | some pair => cases pair; exact h

end DiskCovering.N22.Lower.Certificates.FanDecoder
