module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Chart
meta import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Chart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositivePrices
open Ears.NinePath.Ring Equal.B18Actual.NineEqualChart

def rows0Arr : Array (Ears.NinePath.Ring.Faces.Row) := #[⟨0,12,0,-36,4261,-5404,1338635,1338873⟩,⟨0,-12,0,-12,4261,-5400,1338721,1338959⟩,⟨0,-36,0,12,4261,-5404,1338635,1338873⟩,⟨0,12,0,-36,4261,-5404,1338635,1338873⟩,⟨0,-12,0,-12,4261,-5400,1338721,1338959⟩,⟨0,-36,0,12,4261,-5404,1338635,1338873⟩,⟨0,12,0,-36,4261,-5404,1338635,1338873⟩,⟨0,-12,0,-12,4261,-5400,1338721,1338959⟩,⟨0,-36,0,12,4261,-5404,1338635,1338873⟩,⟨4261,36,4261,36,0,4960,2568862,2569097⟩,⟨4261,36,4261,36,0,4960,2568862,2569097⟩,⟨4261,36,4261,36,0,4960,2568862,2569097⟩,⟨4261,-4960,4261,-4960,4261,-4960,1521673,1521974⟩,⟨0,0,0,0,-5500,5404,1129387,1129624⟩,⟨0,0,0,0,-5500,5400,1129098,1129335⟩,⟨0,0,0,0,-5500,5404,1129387,1129624⟩,⟨0,0,0,0,-5500,5404,1129387,1129624⟩,⟨0,0,0,0,-5500,5400,1129098,1129335⟩,⟨0,0,0,0,-5500,5404,1129387,1129624⟩,⟨0,0,0,0,-5500,5404,1129387,1129624⟩,⟨0,0,0,0,-5500,5400,1129098,1129335⟩,⟨0,0,0,0,-5500,5404,1129387,1129624⟩]
theorem rows0Arr_size : rows0Arr.size = 22 := rfl
def rows0 (i : Fin 22) : Ears.NinePath.Ring.Faces.Row := rows0Arr[i.val]'(by rw [rows0Arr_size]; exact i.isLt)
def rates0 : Fin 12→Int:=![0,0,0,0,0,0,0,0,0,4261,4261,4261]

def rows1Arr : Array (Ears.NinePath.Ring.Faces.Row) := #[⟨-4500,2724,0,-516,2962,-4508,969498,969751⟩,⟨0,-852,0,-2724,2962,-5528,930766,931028⟩,⟨0,192,0,852,2962,-4456,1357781,1358019⟩,⟨0,-216,0,-576,3972,-5444,1247843,1248086⟩,⟨0,180,0,216,3972,-5208,1355273,1355512⟩,⟨0,-608,0,-180,3972,-5448,1247863,1248106⟩,⟨0,728,0,92,3073,-4480,1349694,1349931⟩,⟨0,-2576,0,-728,3073,-5492,965414,965674⟩,⟨0,-440,-4500,2576,3073,-4552,973499,973751⟩,⟨2962,576,3972,-192,0,4032,2356463,2356696⟩,⟨3972,-92,3073,608,0,4284,2396800,2397035⟩,⟨3073,516,2962,440,-4500,6376,2018599,2018849⟩,⟨2962,-4284,3972,-6376,3073,-4032,1247843,1248143⟩,⟨-4500,0,0,0,-5500,4508,619633,619864⟩,⟨0,0,0,0,-5500,5528,1138329,1138567⟩,⟨0,0,0,0,-5500,4456,1061560,1061791⟩,⟨0,0,0,0,-5500,5444,1132271,1132509⟩,⟨0,0,0,0,-5500,5208,1115252,1115488⟩,⟨0,0,0,0,-5500,5448,1132560,1132798⟩,⟨0,0,0,0,-5500,4480,1063256,1063487⟩,⟨0,0,0,0,-5500,5492,1135733,1135971⟩,⟨0,0,-4500,0,-5500,4552,622995,623227⟩]
theorem rows1Arr_size : rows1Arr.size = 22 := rfl
def rows1 (i : Fin 22) : Ears.NinePath.Ring.Faces.Row := rows1Arr[i.val]'(by rw [rows1Arr_size]; exact i.isLt)
def rates1 : Fin 12→Int:=![-4500,0,0,0,0,0,0,0,0,2962,3972,3073]

def rows : Bool → Fin 22 → Ears.NinePath.Ring.Faces.Row
  | false => rows0
  | true => rows1
def rates (marked : Bool):=if marked then rates1 else rates0

private theorem unmarked_rows_checked : ∀ i : Fin 22, Ears.NinePath.Ring.Faces.check (rows0 i) = true := by
  native_decide

private theorem marked_rows_checked : ∀ i : Fin 22, Ears.NinePath.Ring.Faces.check (rows1 i) = true := by
  native_decide

theorem checked (marked : Bool) (i : Fin 22) : Ears.NinePath.Ring.Faces.check (rows marked i) = true := by
  cases marked
  · simpa only [rows] using unmarked_rows_checked i
  · simpa only [rows] using marked_rows_checked i

end DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositivePrices
