module

public import DiskCovering.N28.Lower.Classification.SingleSupport
public import DiskCovering.N28.Lower.Classification.AnnularOrbit

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.AnnularProfile
open Root (upperRadius)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.Classification.AnnularReading Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def digit (w : List Nat) (i : Nat) := w[i]?.getD 0

def used (k : Nat) (w : List Nat) : Nat :=
  ∑ i : Fin k, if 0 < digit w i.val then 1 else 0

def single (k : Nat) (w : List Nat) : Nat :=
  ∑ i : Fin k, if 0 < digit w i.val ∧ 0 < digit w (finRotate k i).val then 1 else 0

def supported (b k : Nat) (w : List Nat) : Bool :=
  let u := single k w
  decide ((b,k,u,used k w-u) ∈ DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    (hQ : originalBlock A.root = interiorSites d) (ho : IsEmpty (OwnerFace d))
    {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev)

private theorem at_read (i : Fin k) : digit (word A S) i.val = A.advance (S.map i) := by
  simp [digit, word]

include hQ ho in
theorem read_used : used k (word A S) = DiskCovering.N28.Lower.Classification.SupportPrice.single A + DiskCovering.N28.Lower.Classification.SupportPrice.multiple A := by
  unfold used
  simp only [at_read]
  rw [S.map.sum_comp (fun j => if 0 < A.advance j then 1 else 0)]
  simpa only [DiskCovering.N28.Lower.Classification.SupportPrice.count_sum,mul_one,Nat.cast_id] using A.positive_fans_eq hQ ho

include hQ ho in
theorem read_single : single k (word A S) = DiskCovering.N28.Lower.Classification.SupportPrice.single A := by
  let f (j : Fin A.rim.size) : Nat :=
    if 0 < A.advance j ∧ 0 < A.advance (finRotate _ j) then 1 else 0
  have count : (∑ j,f j) = DiskCovering.N28.Lower.Classification.SupportPrice.single A := by
    simpa only [f,DiskCovering.N28.Lower.Classification.SupportPrice.count_sum,mul_one,Nat.cast_id] using A.single_count_eq hQ ho
  unfold single
  simp only [at_read]
  cases rev
  · have step (i : Fin k) : S.map (finRotate _ i) = finRotate _ (S.map i) := S.step i
    simp only [step]
    exact (S.map.sum_comp f).trans count
  · let e := (finRotate k).trans S.map
    have same (i : Fin k) :
        (if 0 < A.advance (S.map i) ∧ 0 < A.advance (S.map (finRotate k i)) then 1 else 0) =
          f (e i) := by
      change _ = (if 0 < A.advance (S.map (finRotate k i)) ∧
        0 < A.advance (finRotate A.rim.size (S.map (finRotate k i))) then 1 else 0)
      simp only [show finRotate A.rim.size (S.map (finRotate k i)) = S.map i from S.step i, and_comm]
    simp_rw [same]
    exact (e.sum_comp f).trans count

include hQ ho in
theorem read_supported (hw : 15 ≤ C.count ∧ C.count ≤ 18) (hu : σ < upperRadius)
    (hn : NormalizedCover d upperRadius) : supported C.count k (word A S) = true := by
  have hk : k = A.rim.size := by simpa using Fintype.card_congr S.map
  apply decide_eq_true
  rw [read_single A hQ ho S, read_used A hQ ho S, Nat.add_sub_cancel_left,hk]
  exact DiskCovering.N28.Lower.Classification.SupportPrice.survivors A (by decide) hw hu hn

end
end DiskCovering.N28.Lower.Classification.AnnularProfile
