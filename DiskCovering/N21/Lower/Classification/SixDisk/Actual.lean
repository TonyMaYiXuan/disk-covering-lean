module

public import DiskCovering.N21.Lower.Classification.SixDisk.Sound
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Networks
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Shared
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block000
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block001
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block002
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block003
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block004
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block005
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block006
public import DiskCovering.N21.Lower.Classification.SixDisk.Actual.Block007

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk
open DiskCovering.N21.Lower.Classification.SixDisk.Actual (ears_network_check fan_network_check path_network_check)

open scoped BigOperators
open Energy.Analytic.Exact.CosineBoxCertificate

private theorem all_blocks : ∀ i, Checks.blockCheck i = true := by
  intro i
  fin_cases i
  · exact Actual.block0_check
  · exact Actual.block1_check
  · exact Actual.block2_check
  · exact Actual.block3_check
  · exact Actual.block4_check
  · exact Actual.block5_check
  · exact Actual.block6_check
  · exact Actual.block7_check

private theorem angle_check_of_fast (lookup : Fast.Lookup) (hl : lookup.check = true)
    (ht : tableCheck lookup.rows.toList = true) (response : Fin 15 → ℚ) (tree : Tree 5)
    (h : Fast.treeCheck lookup (Data.terms response)
      0 Data.budget Data.target tree Data.initial = true) :
    angleCheck response lookup.rows.toList tree = true := by
  rw [angleCheck, ← Fast.treeCheck_eq lookup hl]
  exact Bool.and_eq_true_iff.mpr ⟨ht, h⟩

private theorem data_angle_check (response : Fin 15 → ℚ) (tree : Tree 5)
    (h : Fast.treeCheck Data.lookup (Data.terms response)
      0 Data.budget Data.target tree Data.initial = true) :
    angleCheck response Data.lookup.rows.toList tree = true :=
  angle_check_of_fast Data.lookup Actual.lookup_check Actual.table_check response tree h

theorem fan_angle_check : angleCheck Data.Fan.response Data.lookup.rows.toList Data.Fan.tree = true :=
  data_angle_check
    Data.Fan.response Data.Fan.tree (Checks.fan_of_blocks all_blocks)

theorem path_angle_check : angleCheck Data.Path.response Data.lookup.rows.toList Data.Path.tree = true :=
  data_angle_check
    Data.Path.response Data.Path.tree (Checks.path_of_blocks all_blocks)

theorem ears_angle_check : angleCheck Data.Ears.response Data.lookup.rows.toList Data.Ears.tree = true :=
  data_angle_check
    Data.Ears.response Data.Ears.tree (Checks.ears_of_blocks all_blocks)

theorem fan_not_realizable (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i ≤ (Data.budget : ℝ)) (z : Fin 14 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 5 / 9)
    (hanchor : ∀ k, sqDist (z (Data.Fan.anchor (Data.pairs k).1))
      (z (Data.Fan.anchor (Data.pairs k).2)) =
      sqDist (point d (Data.pairs k).1) (point d (Data.pairs k).2))
    (hrods : ∀ k, sqDist (z (Data.Fan.rods k).1) (z (Data.Fan.rods k).2) ≤ ρ ^ 2) :
    False :=
  network_not_realizable Data.Fan.network Data.Fan.anchor Data.Fan.response rfl
    fan_network_check Data.lookup.rows.toList Data.Fan.tree fan_angle_check d hd hs z ρ hρ hsmall
    hanchor hrods

theorem path_not_realizable (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i ≤ (Data.budget : ℝ)) (z : Fin 14 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 5 / 9)
    (hanchor : ∀ k, sqDist (z (Data.Path.anchor (Data.pairs k).1))
      (z (Data.Path.anchor (Data.pairs k).2)) =
      sqDist (point d (Data.pairs k).1) (point d (Data.pairs k).2))
    (hrods : ∀ k, sqDist (z (Data.Path.rods k).1) (z (Data.Path.rods k).2) ≤ ρ ^ 2) :
    False :=
  network_not_realizable Data.Path.network Data.Path.anchor Data.Path.response rfl
    path_network_check Data.lookup.rows.toList Data.Path.tree path_angle_check d hd hs z ρ hρ hsmall
    hanchor hrods

theorem ears_not_realizable (d : Fin 5 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i ≤ (Data.budget : ℝ)) (z : Fin 13 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 5 / 9)
    (hanchor : ∀ k, sqDist (z (Data.Ears.anchor (Data.pairs k).1))
      (z (Data.Ears.anchor (Data.pairs k).2)) =
      sqDist (point d (Data.pairs k).1) (point d (Data.pairs k).2))
    (hrods : ∀ k, sqDist (z (Data.Ears.rods k).1) (z (Data.Ears.rods k).2) ≤ ρ ^ 2) :
    False :=
  network_not_realizable Data.Ears.network Data.Ears.anchor Data.Ears.response rfl
    ears_network_check Data.lookup.rows.toList Data.Ears.tree ears_angle_check d hd hs z ρ hρ hsmall
    hanchor hrods

end DiskCovering.N21.Lower.Classification.SixDisk
