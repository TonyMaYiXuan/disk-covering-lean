module

public import DiskCovering.N22.Lower.Residual.Compact.Tables
public import DiskCovering.N22.Lower.Residual.Compact.ChordRectangleCertificate

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.CompactChord

open Exact.Certificate.CompactStream DiskCovering.N22.Lower.Residual.Compact.ChordRectangleCertificate

def readLeaf : Reader Leaf := fun c => do
  let (root, c) ← readNat c
  let (lower, c) ← readNat c
  let (owner, c) ← readNat c
  return (⟨⟨(root : ℚ) / 10^16, (lower : ℚ) / 10^16⟩, (owner : ℚ) / 10^12⟩, c)

/-- Preorder tags 0 and 1 cut the arc and chord at the exact midpoint.
Other tags identify a leaf in the checked dictionary. -/
def readTree (dict : Array Leaf) : Nat → ℚ → ℚ → ℚ → ℚ → Reader Tree
  | 0, _, _, _, _ => fun _ => none
  | fuel + 1, al, ah, ul, uh => fun c => do
      let (tag, c) ← readNat c
      if tag = 0 then
        let m := (al + ah) / 2
        let (left, c) ← readTree dict fuel al m ul uh c
        let (right, c) ← readTree dict fuel m ah ul uh c
        return (.splitArc m left right, c)
      else if tag = 1 then
        let m := (ul + uh) / 2
        let (left, c) ← readTree dict fuel al ah ul m c
        let (right, c) ← readTree dict fuel al ah m uh c
        return (.splitChord m left right, c)
      else
        return (.leaf (← dict[tag - 2]?), c)

def decode (payload : Payload) : Option Tree :=
  parse payload fun c => do
    let (dict, c) ← readArray readLeaf c
    readTree dict 48 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap 0 (1/2) c

def accept (p : Parameters) : Option Tree → Bool
  | none => false
  | some tree => check p tree

def treeOf (tree : Option Tree) : Tree :=
  tree.getD (.leaf ⟨⟨0, 0⟩, 0⟩)

theorem accepted_check {p : Parameters} {t : Option Tree} (h : accept p t = true) :
    check p (treeOf t) = true := by
  cases t with
  | none => simp [accept] at h
  | some t => exact h

end DiskCovering.N22.Lower.Residual.Compact.CompactChord
