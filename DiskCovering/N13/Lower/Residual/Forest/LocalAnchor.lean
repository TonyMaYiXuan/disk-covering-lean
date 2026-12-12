module

public import DiskCovering.N13.Lower.Residual.Forest.Checker
public import DiskCovering.N13.Root.Existence

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest

open Exact.Interval

def rootIndex (i : Nat) : Root.Index := ⟨i % 119, Nat.mod_lt _ (by decide)⟩

def checkRootRange (i : Nat) (box : IntBox) : Bool :=
  let q := Root.midpointQ (rootIndex i)
  let b := box.scaled localScale
  decide (i < 18 ∧ b.lo ≤ q-Root.boxWidth ∧ q+Root.boxWidth ≤ b.hi)

theorem checkRootRange_contains {i : Nat} {box : IntBox}
    (h : checkRootRange i box = true) :
    Contains (box.scaled localScale) (Root.exactRoot (rootIndex i)) := by
  unfold checkRootRange at h
  obtain ⟨_,hl,hu⟩ := of_decide_eq_true h
  have hlo : ((box.scaled localScale).lo : ℝ) ≤
      (Root.midpointQ (rootIndex i) : ℝ) - (Root.boxWidth : ℝ) := by exact_mod_cast hl
  have hhi : (Root.midpointQ (rootIndex i) : ℝ) + (Root.boxWidth : ℝ) ≤
      ((box.scaled localScale).hi : ℝ) := by exact_mod_cast hu
  obtain ⟨hlow,hhigh⟩ := abs_le.mp (Root.exactRoot_mem (rootIndex i))
  constructor <;> linarith

def Leaf.checkRootRanges : Leaf → Bool
  | .dual _ _ _ _ => true
  | .localLeaf _ _ rows => rows.zipIdx.all fun (r,i) =>
      checkRootRange (2*i) r.anchor.1 && checkRootRange (2*i+1) r.anchor.2

end DiskCovering.N13.Lower.Residual.Forest
