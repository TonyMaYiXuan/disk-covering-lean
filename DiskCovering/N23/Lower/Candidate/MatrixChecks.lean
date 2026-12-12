module

public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block000
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block001
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block002
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block003
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block004
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block005
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block006
public import DiskCovering.N23.Lower.Candidate.MatrixBlocks.Block007

@[expose] public section

/-! The 120 prefix gates partition exactly the 38,760 sorted six-tuples.
Each actual matrix is reconstructed from the original scalar mode table. -/
namespace DiskCovering.N23.Lower.Candidate.MatrixChecks
open MatrixBlocks.MatrixChecks (prefix_00_00 prefix_00_01 prefix_00_02 prefix_00_03 prefix_00_04 prefix_00_05 prefix_00_06 prefix_00_07 prefix_00_08 prefix_00_09 prefix_00_10 prefix_00_11 prefix_00_12 prefix_00_13 prefix_00_14 prefix_01_01 prefix_01_02 prefix_01_03 prefix_01_04 prefix_01_05 prefix_01_06 prefix_01_07 prefix_01_08 prefix_01_09 prefix_01_10 prefix_01_11 prefix_01_12 prefix_01_13 prefix_01_14 prefix_02_02 prefix_02_03 prefix_02_04 prefix_02_05 prefix_02_06 prefix_02_07 prefix_02_08 prefix_02_09 prefix_02_10 prefix_02_11 prefix_02_12 prefix_02_13 prefix_02_14 prefix_03_03 prefix_03_04 prefix_03_05 prefix_03_06 prefix_03_07 prefix_03_08 prefix_03_09 prefix_03_10 prefix_03_11 prefix_03_12 prefix_03_13 prefix_03_14 prefix_04_04 prefix_04_05 prefix_04_06 prefix_04_07 prefix_04_08 prefix_04_09 prefix_04_10 prefix_04_11 prefix_04_12 prefix_04_13 prefix_04_14 prefix_05_05 prefix_05_06 prefix_05_07 prefix_05_08 prefix_05_09 prefix_05_10 prefix_05_11 prefix_05_12 prefix_05_13 prefix_05_14 prefix_06_06 prefix_06_07 prefix_06_08 prefix_06_09 prefix_06_10 prefix_06_11 prefix_06_12 prefix_06_13 prefix_06_14 prefix_07_07 prefix_07_08 prefix_07_09 prefix_07_10 prefix_07_11 prefix_07_12 prefix_07_13 prefix_07_14 prefix_08_08 prefix_08_09 prefix_08_10 prefix_08_11 prefix_08_12 prefix_08_13 prefix_08_14 prefix_09_09 prefix_09_10 prefix_09_11 prefix_09_12 prefix_09_13 prefix_09_14 prefix_10_10 prefix_10_11 prefix_10_12 prefix_10_13 prefix_10_14 prefix_11_11 prefix_11_12 prefix_11_13 prefix_11_14 prefix_12_12 prefix_12_13 prefix_12_14 prefix_13_13 prefix_13_14 prefix_14_14)

theorem checked : DiskCovering.N23.Lower.Candidate.ModalMatrices.check DiskCovering.N23.Lower.Candidate.Modal.supplied = true := by
  apply DiskCovering.N23.Lower.Candidate.ModalMatrices.check_of_prefixes
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact prefix_00_00
  · exact prefix_00_01
  · exact prefix_00_02
  · exact prefix_00_03
  · exact prefix_00_04
  · exact prefix_00_05
  · exact prefix_00_06
  · exact prefix_00_07
  · exact prefix_00_08
  · exact prefix_00_09
  · exact prefix_00_10
  · exact prefix_00_11
  · exact prefix_00_12
  · exact prefix_00_13
  · exact prefix_00_14
  · exact False.elim ((by decide : ¬ (1 : Fin 15) ≤ 0) hab)
  · exact prefix_01_01
  · exact prefix_01_02
  · exact prefix_01_03
  · exact prefix_01_04
  · exact prefix_01_05
  · exact prefix_01_06
  · exact prefix_01_07
  · exact prefix_01_08
  · exact prefix_01_09
  · exact prefix_01_10
  · exact prefix_01_11
  · exact prefix_01_12
  · exact prefix_01_13
  · exact prefix_01_14
  · exact False.elim ((by decide : ¬ (2 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (2 : Fin 15) ≤ 1) hab)
  · exact prefix_02_02
  · exact prefix_02_03
  · exact prefix_02_04
  · exact prefix_02_05
  · exact prefix_02_06
  · exact prefix_02_07
  · exact prefix_02_08
  · exact prefix_02_09
  · exact prefix_02_10
  · exact prefix_02_11
  · exact prefix_02_12
  · exact prefix_02_13
  · exact prefix_02_14
  · exact False.elim ((by decide : ¬ (3 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (3 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (3 : Fin 15) ≤ 2) hab)
  · exact prefix_03_03
  · exact prefix_03_04
  · exact prefix_03_05
  · exact prefix_03_06
  · exact prefix_03_07
  · exact prefix_03_08
  · exact prefix_03_09
  · exact prefix_03_10
  · exact prefix_03_11
  · exact prefix_03_12
  · exact prefix_03_13
  · exact prefix_03_14
  · exact False.elim ((by decide : ¬ (4 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (4 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (4 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (4 : Fin 15) ≤ 3) hab)
  · exact prefix_04_04
  · exact prefix_04_05
  · exact prefix_04_06
  · exact prefix_04_07
  · exact prefix_04_08
  · exact prefix_04_09
  · exact prefix_04_10
  · exact prefix_04_11
  · exact prefix_04_12
  · exact prefix_04_13
  · exact prefix_04_14
  · exact False.elim ((by decide : ¬ (5 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (5 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (5 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (5 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (5 : Fin 15) ≤ 4) hab)
  · exact prefix_05_05
  · exact prefix_05_06
  · exact prefix_05_07
  · exact prefix_05_08
  · exact prefix_05_09
  · exact prefix_05_10
  · exact prefix_05_11
  · exact prefix_05_12
  · exact prefix_05_13
  · exact prefix_05_14
  · exact False.elim ((by decide : ¬ (6 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (6 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (6 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (6 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (6 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (6 : Fin 15) ≤ 5) hab)
  · exact prefix_06_06
  · exact prefix_06_07
  · exact prefix_06_08
  · exact prefix_06_09
  · exact prefix_06_10
  · exact prefix_06_11
  · exact prefix_06_12
  · exact prefix_06_13
  · exact prefix_06_14
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (7 : Fin 15) ≤ 6) hab)
  · exact prefix_07_07
  · exact prefix_07_08
  · exact prefix_07_09
  · exact prefix_07_10
  · exact prefix_07_11
  · exact prefix_07_12
  · exact prefix_07_13
  · exact prefix_07_14
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (8 : Fin 15) ≤ 7) hab)
  · exact prefix_08_08
  · exact prefix_08_09
  · exact prefix_08_10
  · exact prefix_08_11
  · exact prefix_08_12
  · exact prefix_08_13
  · exact prefix_08_14
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 7) hab)
  · exact False.elim ((by decide : ¬ (9 : Fin 15) ≤ 8) hab)
  · exact prefix_09_09
  · exact prefix_09_10
  · exact prefix_09_11
  · exact prefix_09_12
  · exact prefix_09_13
  · exact prefix_09_14
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 7) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 8) hab)
  · exact False.elim ((by decide : ¬ (10 : Fin 15) ≤ 9) hab)
  · exact prefix_10_10
  · exact prefix_10_11
  · exact prefix_10_12
  · exact prefix_10_13
  · exact prefix_10_14
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 7) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 8) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 9) hab)
  · exact False.elim ((by decide : ¬ (11 : Fin 15) ≤ 10) hab)
  · exact prefix_11_11
  · exact prefix_11_12
  · exact prefix_11_13
  · exact prefix_11_14
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 7) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 8) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 9) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 10) hab)
  · exact False.elim ((by decide : ¬ (12 : Fin 15) ≤ 11) hab)
  · exact prefix_12_12
  · exact prefix_12_13
  · exact prefix_12_14
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 7) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 8) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 9) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 10) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 11) hab)
  · exact False.elim ((by decide : ¬ (13 : Fin 15) ≤ 12) hab)
  · exact prefix_13_13
  · exact prefix_13_14
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 0) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 1) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 2) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 3) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 4) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 5) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 6) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 7) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 8) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 9) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 10) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 11) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 12) hab)
  · exact False.elim ((by decide : ¬ (14 : Fin 15) ≤ 13) hab)
  · exact prefix_14_14

end DiskCovering.N23.Lower.Candidate.MatrixChecks
