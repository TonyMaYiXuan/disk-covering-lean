module

public import DiskCovering.N28.Lower.Classification.SupportCounts
public import DiskCovering.N28.Lower.Classification.SupportRows
meta import DiskCovering.N28.Lower.Classification.SupportCounts
meta import DiskCovering.N28.Lower.Classification.SupportRows

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.SupportPrice
open Root (upperRadius)

open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock

/-- For a fixed owner count the test ranges over all potentially physical shell
and support counts. Each test only evaluates the ten already certified prices. -/
private def tableFor (b : Nat) : Prop :=
  ∀ k : Fin 13, ∀ u : Fin 13, ∀ v : Fin 7,
    8 ≤ k.val → k.val + b < 28 →
    (admissible b k u v ↔ (b,k.val,u.val,v.val) ∈ originalRows)

private instance (b : Nat) : Decidable (tableFor b) := by
  unfold tableFor
  infer_instance

private theorem fifteen : tableFor 15 := by native_decide
private theorem sixteen : tableFor 16 := by native_decide
private theorem seventeen : tableFor 17 := by native_decide
private theorem eighteen : tableFor 18 := by native_decide

/-- Every actual central frame in the four owner layers maps to the original
support table. Its support map is the one obtained from its exterior faces. -/
theorem survivors {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hn28 : n ≤ 28) (hb : 15 ≤ C.count ∧ C.count ≤ 18)
    (hu : σ < upperRadius) (hn : NormalizedCover d upperRadius) :
    (C.count,A.rim.size,single A,multiple A) ∈ originalRows := by
  have ha := actual_prices A hu hn
  have hsupp := ha.1
  have hi := A.root_off_rim
  have hs := Finset.card_le_card (originalBlock_subset A.root)
  have hcard := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card] at hcard
  have cases : C.count = 15 ∨ C.count = 16 ∨ C.count = 17 ∨ C.count = 18 := by omega
  have table : tableFor C.count := by
    rcases cases with h | h | h | h
    · simpa only [h] using fifteen
    · simpa only [h] using sixteen
    · simpa only [h] using seventeen
    · simpa only [h] using eighteen
  have shellBound : A.rim.size < 13 := by omega
  have singleBound : single A < 13 := by omega
  have multipleBound : multiple A < 7 := by omega
  have room : A.rim.size + C.count < 28 := by omega
  exact (table ⟨A.rim.size, shellBound⟩ ⟨single A, singleBound⟩
    ⟨multiple A, multipleBound⟩ A.eight room).mp ha

end DiskCovering.N28.Lower.Classification.SupportPrice
