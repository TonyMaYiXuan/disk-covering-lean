module

public import DiskCovering.N27.Upper.Circuit
meta import DiskCovering.N27.Upper.Circuit
public import DiskCovering.N27.Upper.RangeData.Part00
meta import DiskCovering.N27.Upper.RangeData.Part00
public import DiskCovering.Exact.Interval.IntervalCheckRow
meta import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u0 u1 u10 u100 u101 u102 u103 u104 u105 u106 u107 u108 u109 u11 u110 u111 u112 u113 u114 u115 u116 u117 u118 u119 u12 u120 u121 u122 u123 u124 u125 u126 u127 u13 u14 u15 u16 u17 u18 u19 u2 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u3 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 u4 u40 u41 u42 u43 u44 u45 u46 u47 u48 u49 u5 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 u6 u60 u61 u62 u63 u64 u65 u66 u67 u68 u69 u7 u70 u71 u72 u73 u74 u75 u76 u77 u78 u79 u8 u80 u81 u82 u83 u84 u85 u86 u87 u88 u89 u9 u90 u91 u92 u93 u94 u95 u96 u97 u98 u99)
open RangeData.Circuit (b0 b1 b10 b100 b101 b102 b103 b104 b105 b106 b107 b108 b109 b11 b110 b111 b112 b113 b114 b115 b116 b117 b118 b119 b12 b120 b121 b122 b123 b124 b125 b126 b127 b13 b14 b15 b16 b17 b18 b19 b2 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b3 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b4 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b5 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b6 b60 b61 b62 b63 b64 b65 b66 b67 b68 b69 b7 b70 b71 b72 b73 b74 b75 b76 b77 b78 b79 b8 b80 b81 b82 b83 b84 b85 b86 b87 b88 b89 b9 b90 b91 b92 b93 b94 b95 b96 b97 b98 b99)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block000

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .subset (Root.inputBounds 0) b0,
  .subset (Root.inputBounds 1) b1,
  .subset (Root.inputBounds 2) b2,
  .subset (Root.inputBounds 3) b3,
  .subset (Root.inputBounds 4) b4,
  .subset (Root.inputBounds 5) b5,
  .subset (Root.inputBounds 6) b6,
  .subset (Root.inputBounds 7) b7,
  .mul b0 b0 b8,
  .add b8 b0 b9,
  .subset ⟨1, 1⟩ b10,
  .add b9 b10 b11,
  .subset ⟨3, 3⟩ b12,
  .mul b12 b1 b13,
  .mul b13 b1 b14,
  .add b10 b14 b15,
  .subset ⟨2, 2⟩ b16,
  .add b0 b16 b17,
  .mul b0 b17 b18,
  .inv b11 b19,
  .mul b18 b19 b20,
  .mul b17 b19 b21,
  .neg b20 b22,
  .add b10 b22 b23,
  .inv b16 b24,
  .mul b23 b24 b25,
  .neg b14 b26,
  .add b10 b26 b27,
  .inv b15 b28,
  .mul b27 b28 b29,
  .add b25 b29 b30,
  .neg b10 b31,
  .add b20 b31 b32,
  .mul b32 b24 b33,
  .mul b16 b1 b34,
  .mul b34 b28 b35,
  .add b33 b35 b36,
  .neg b30 b37,
  .add b22 b37 b38,
  .mul b12 b36 b39,
  .add b38 b39 b40,
  .mul b12 b2 b41,
  .mul b41 b2 b42,
  .neg b42 b43,
  .add b10 b43 b44,
  .add b10 b42 b45,
  .inv b45 b46,
  .mul b44 b46 b47,
  .mul b16 b2 b48,
  .mul b48 b46 b49,
  .mul b12 b3 b50,
  .mul b50 b3 b51,
  .neg b51 b52,
  .add b10 b52 b53,
  .add b10 b51 b54,
  .inv b54 b55,
  .mul b53 b55 b56,
  .mul b16 b3 b57,
  .mul b57 b55 b58,
  .add b21 b47 b59,
  .mul b4 b56 b60,
  .add b10 b60 b61,
  .mul b4 b58 b62,
  .mul b61 b61 b63,
  .mul b12 b62 b64,
  .mul b64 b62 b65,
  .add b63 b65 b66,
  .mul b16 b61 b67,
  .mul b67 b61 b68,
  .inv b66 b69,
  .mul b68 b69 b70,
  .add b70 b31 b71,
  .mul b67 b62 b72,
  .mul b72 b69 b73,
  .neg b21 b74,
  .add b30 b74 b75,
  .neg b47 b76,
  .add b75 b76 b77,
  .mul b4 b77 b78,
  .add b71 b78 b79,
  .neg b73 b80,
  .neg b49 b81,
  .add b36 b81 b82,
  .mul b4 b82 b83,
  .neg b83 b84,
  .add b80 b84 b85,
  .mul b4 b40 b86,
  .mul b4 b20 b87,
  .mul b4 b30 b88,
  .mul b4 b36 b89,
  .mul b4 b21 b90,
  .subset ⟨0, 0⟩ b91,
  .mul b10 b61 b92,
  .add b91 b92 b93,
  .mul b91 b62 b94,
  .add b93 b94 b95,
  .mul b91 b61 b96,
  .add b91 b96 b97,
  .mul b10 b62 b98,
  .add b97 b98 b99,
  .subset ⟨(-1 / 2), (-1 / 2)⟩ b100,
  .mul b100 b61 b101,
  .add b91 b101 b102,
  .subset ⟨(-3 / 2), (-3 / 2)⟩ b103,
  .mul b103 b62 b104,
  .add b102 b104 b105,
  .subset ⟨(1 / 2), (1 / 2)⟩ b106,
  .mul b106 b61 b107,
  .add b91 b107 b108,
  .mul b100 b62 b109,
  .add b108 b109 b110,
  .subset ⟨(3 / 2), (3 / 2)⟩ b111,
  .mul b111 b62 b112,
  .add b102 b112 b113,
  .add b102 b109 b114,
  .subset ⟨-1, -1⟩ b115,
  .mul b115 b62 b116,
  .add b97 b116 b117,
  .mul b106 b62 b118,
  .add b108 b118 b119,
  .add b102 b118 b120,
  .mul b10 b79 b121,
  .add b91 b121 b122,
  .mul b91 b85 b123,
  .add b122 b123 b124,
  .mul b91 b79 b125,
  .add b91 b125 b126,
  .mul b10 b85 b127]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block000

theorem range0 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b0 (u0 z) :=
  Exact.Interval.subset (Block000.row_sound (0 : Fin 128)) (hz 0)

theorem range1 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1 (u1 z) :=
  Exact.Interval.subset (Block000.row_sound (1 : Fin 128)) (hz 1)

theorem range2 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2 (u2 z) :=
  Exact.Interval.subset (Block000.row_sound (2 : Fin 128)) (hz 2)

theorem range3 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b3 (u3 z) :=
  Exact.Interval.subset (Block000.row_sound (3 : Fin 128)) (hz 3)

theorem range4 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b4 (u4 z) :=
  Exact.Interval.subset (Block000.row_sound (4 : Fin 128)) (hz 4)

theorem range5 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b5 (u5 z) :=
  Exact.Interval.subset (Block000.row_sound (5 : Fin 128)) (hz 5)

theorem range6 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b6 (u6 z) :=
  Exact.Interval.subset (Block000.row_sound (6 : Fin 128)) (hz 6)

theorem range7 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b7 (u7 z) :=
  Exact.Interval.subset (Block000.row_sound (7 : Fin 128)) (hz 7)

theorem range8 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b8 (u8 z) :=
  Exact.Interval.mul (Block000.row_sound (8 : Fin 128)) (range0 z hz) (range0 z hz)

theorem range9 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b9 (u9 z) :=
  Exact.Interval.add (Block000.row_sound (9 : Fin 128)) (range8 z hz) (range0 z hz)

theorem range10 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b10 (u10 z) :=
  Exact.Interval.subset (Block000.row_sound (10 : Fin 128)) (Exact.Interval.constant (1))

theorem range11 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b11 (u11 z) :=
  Exact.Interval.add (Block000.row_sound (11 : Fin 128)) (range9 z hz) (range10 z hz)

theorem range12 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b12 (u12 z) :=
  Exact.Interval.subset (Block000.row_sound (12 : Fin 128)) (Exact.Interval.constant (3))

theorem range13 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b13 (u13 z) :=
  Exact.Interval.mul (Block000.row_sound (13 : Fin 128)) (range12 z hz) (range1 z hz)

theorem range14 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b14 (u14 z) :=
  Exact.Interval.mul (Block000.row_sound (14 : Fin 128)) (range13 z hz) (range1 z hz)

theorem range15 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b15 (u15 z) :=
  Exact.Interval.add (Block000.row_sound (15 : Fin 128)) (range10 z hz) (range14 z hz)

theorem range16 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b16 (u16 z) :=
  Exact.Interval.subset (Block000.row_sound (16 : Fin 128)) (Exact.Interval.constant (2))

theorem range17 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b17 (u17 z) :=
  Exact.Interval.add (Block000.row_sound (17 : Fin 128)) (range0 z hz) (range16 z hz)

theorem range18 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b18 (u18 z) :=
  Exact.Interval.mul (Block000.row_sound (18 : Fin 128)) (range0 z hz) (range17 z hz)

theorem range19 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b19 (u19 z) :=
  Exact.Interval.inv (Block000.row_sound (19 : Fin 128)) (range11 z hz)

theorem range20 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b20 (u20 z) :=
  Exact.Interval.mul (Block000.row_sound (20 : Fin 128)) (range18 z hz) (range19 z hz)

theorem range21 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b21 (u21 z) :=
  Exact.Interval.mul (Block000.row_sound (21 : Fin 128)) (range17 z hz) (range19 z hz)

theorem range22 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b22 (u22 z) :=
  Exact.Interval.neg (Block000.row_sound (22 : Fin 128)) (range20 z hz)

theorem range23 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b23 (u23 z) :=
  Exact.Interval.add (Block000.row_sound (23 : Fin 128)) (range10 z hz) (range22 z hz)

theorem range24 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b24 (u24 z) :=
  Exact.Interval.inv (Block000.row_sound (24 : Fin 128)) (range16 z hz)

theorem range25 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b25 (u25 z) :=
  Exact.Interval.mul (Block000.row_sound (25 : Fin 128)) (range23 z hz) (range24 z hz)

theorem range26 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b26 (u26 z) :=
  Exact.Interval.neg (Block000.row_sound (26 : Fin 128)) (range14 z hz)

theorem range27 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b27 (u27 z) :=
  Exact.Interval.add (Block000.row_sound (27 : Fin 128)) (range10 z hz) (range26 z hz)

theorem range28 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b28 (u28 z) :=
  Exact.Interval.inv (Block000.row_sound (28 : Fin 128)) (range15 z hz)

theorem range29 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b29 (u29 z) :=
  Exact.Interval.mul (Block000.row_sound (29 : Fin 128)) (range27 z hz) (range28 z hz)

theorem range30 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b30 (u30 z) :=
  Exact.Interval.add (Block000.row_sound (30 : Fin 128)) (range25 z hz) (range29 z hz)

theorem range31 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b31 (u31 z) :=
  Exact.Interval.neg (Block000.row_sound (31 : Fin 128)) (range10 z hz)

theorem range32 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b32 (u32 z) :=
  Exact.Interval.add (Block000.row_sound (32 : Fin 128)) (range20 z hz) (range31 z hz)

theorem range33 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b33 (u33 z) :=
  Exact.Interval.mul (Block000.row_sound (33 : Fin 128)) (range32 z hz) (range24 z hz)

theorem range34 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b34 (u34 z) :=
  Exact.Interval.mul (Block000.row_sound (34 : Fin 128)) (range16 z hz) (range1 z hz)

theorem range35 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b35 (u35 z) :=
  Exact.Interval.mul (Block000.row_sound (35 : Fin 128)) (range34 z hz) (range28 z hz)

theorem range36 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b36 (u36 z) :=
  Exact.Interval.add (Block000.row_sound (36 : Fin 128)) (range33 z hz) (range35 z hz)

theorem range37 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b37 (u37 z) :=
  Exact.Interval.neg (Block000.row_sound (37 : Fin 128)) (range30 z hz)

theorem range38 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b38 (u38 z) :=
  Exact.Interval.add (Block000.row_sound (38 : Fin 128)) (range22 z hz) (range37 z hz)

theorem range39 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b39 (u39 z) :=
  Exact.Interval.mul (Block000.row_sound (39 : Fin 128)) (range12 z hz) (range36 z hz)

theorem range40 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b40 (u40 z) :=
  Exact.Interval.add (Block000.row_sound (40 : Fin 128)) (range38 z hz) (range39 z hz)

theorem range41 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b41 (u41 z) :=
  Exact.Interval.mul (Block000.row_sound (41 : Fin 128)) (range12 z hz) (range2 z hz)

theorem range42 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b42 (u42 z) :=
  Exact.Interval.mul (Block000.row_sound (42 : Fin 128)) (range41 z hz) (range2 z hz)

theorem range43 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b43 (u43 z) :=
  Exact.Interval.neg (Block000.row_sound (43 : Fin 128)) (range42 z hz)

theorem range44 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b44 (u44 z) :=
  Exact.Interval.add (Block000.row_sound (44 : Fin 128)) (range10 z hz) (range43 z hz)

theorem range45 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b45 (u45 z) :=
  Exact.Interval.add (Block000.row_sound (45 : Fin 128)) (range10 z hz) (range42 z hz)

theorem range46 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b46 (u46 z) :=
  Exact.Interval.inv (Block000.row_sound (46 : Fin 128)) (range45 z hz)

theorem range47 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b47 (u47 z) :=
  Exact.Interval.mul (Block000.row_sound (47 : Fin 128)) (range44 z hz) (range46 z hz)

theorem range48 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b48 (u48 z) :=
  Exact.Interval.mul (Block000.row_sound (48 : Fin 128)) (range16 z hz) (range2 z hz)

theorem range49 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b49 (u49 z) :=
  Exact.Interval.mul (Block000.row_sound (49 : Fin 128)) (range48 z hz) (range46 z hz)

theorem range50 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b50 (u50 z) :=
  Exact.Interval.mul (Block000.row_sound (50 : Fin 128)) (range12 z hz) (range3 z hz)

theorem range51 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b51 (u51 z) :=
  Exact.Interval.mul (Block000.row_sound (51 : Fin 128)) (range50 z hz) (range3 z hz)

theorem range52 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b52 (u52 z) :=
  Exact.Interval.neg (Block000.row_sound (52 : Fin 128)) (range51 z hz)

theorem range53 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b53 (u53 z) :=
  Exact.Interval.add (Block000.row_sound (53 : Fin 128)) (range10 z hz) (range52 z hz)

theorem range54 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b54 (u54 z) :=
  Exact.Interval.add (Block000.row_sound (54 : Fin 128)) (range10 z hz) (range51 z hz)

theorem range55 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b55 (u55 z) :=
  Exact.Interval.inv (Block000.row_sound (55 : Fin 128)) (range54 z hz)

theorem range56 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b56 (u56 z) :=
  Exact.Interval.mul (Block000.row_sound (56 : Fin 128)) (range53 z hz) (range55 z hz)

theorem range57 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b57 (u57 z) :=
  Exact.Interval.mul (Block000.row_sound (57 : Fin 128)) (range16 z hz) (range3 z hz)

theorem range58 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b58 (u58 z) :=
  Exact.Interval.mul (Block000.row_sound (58 : Fin 128)) (range57 z hz) (range55 z hz)

theorem range59 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b59 (u59 z) :=
  Exact.Interval.add (Block000.row_sound (59 : Fin 128)) (range21 z hz) (range47 z hz)

theorem range60 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b60 (u60 z) :=
  Exact.Interval.mul (Block000.row_sound (60 : Fin 128)) (range4 z hz) (range56 z hz)

theorem range61 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b61 (u61 z) :=
  Exact.Interval.add (Block000.row_sound (61 : Fin 128)) (range10 z hz) (range60 z hz)

theorem range62 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b62 (u62 z) :=
  Exact.Interval.mul (Block000.row_sound (62 : Fin 128)) (range4 z hz) (range58 z hz)

theorem range63 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b63 (u63 z) :=
  Exact.Interval.mul (Block000.row_sound (63 : Fin 128)) (range61 z hz) (range61 z hz)

theorem range64 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b64 (u64 z) :=
  Exact.Interval.mul (Block000.row_sound (64 : Fin 128)) (range12 z hz) (range62 z hz)

theorem range65 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b65 (u65 z) :=
  Exact.Interval.mul (Block000.row_sound (65 : Fin 128)) (range64 z hz) (range62 z hz)

theorem range66 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b66 (u66 z) :=
  Exact.Interval.add (Block000.row_sound (66 : Fin 128)) (range63 z hz) (range65 z hz)

theorem range67 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b67 (u67 z) :=
  Exact.Interval.mul (Block000.row_sound (67 : Fin 128)) (range16 z hz) (range61 z hz)

theorem range68 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b68 (u68 z) :=
  Exact.Interval.mul (Block000.row_sound (68 : Fin 128)) (range67 z hz) (range61 z hz)

theorem range69 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b69 (u69 z) :=
  Exact.Interval.inv (Block000.row_sound (69 : Fin 128)) (range66 z hz)

theorem range70 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b70 (u70 z) :=
  Exact.Interval.mul (Block000.row_sound (70 : Fin 128)) (range68 z hz) (range69 z hz)

theorem range71 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b71 (u71 z) :=
  Exact.Interval.add (Block000.row_sound (71 : Fin 128)) (range70 z hz) (range31 z hz)

theorem range72 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b72 (u72 z) :=
  Exact.Interval.mul (Block000.row_sound (72 : Fin 128)) (range67 z hz) (range62 z hz)

theorem range73 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b73 (u73 z) :=
  Exact.Interval.mul (Block000.row_sound (73 : Fin 128)) (range72 z hz) (range69 z hz)

theorem range74 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b74 (u74 z) :=
  Exact.Interval.neg (Block000.row_sound (74 : Fin 128)) (range21 z hz)

theorem range75 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b75 (u75 z) :=
  Exact.Interval.add (Block000.row_sound (75 : Fin 128)) (range30 z hz) (range74 z hz)

theorem range76 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b76 (u76 z) :=
  Exact.Interval.neg (Block000.row_sound (76 : Fin 128)) (range47 z hz)

theorem range77 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b77 (u77 z) :=
  Exact.Interval.add (Block000.row_sound (77 : Fin 128)) (range75 z hz) (range76 z hz)

theorem range78 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b78 (u78 z) :=
  Exact.Interval.mul (Block000.row_sound (78 : Fin 128)) (range4 z hz) (range77 z hz)

theorem range79 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b79 (u79 z) :=
  Exact.Interval.add (Block000.row_sound (79 : Fin 128)) (range71 z hz) (range78 z hz)

theorem range80 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b80 (u80 z) :=
  Exact.Interval.neg (Block000.row_sound (80 : Fin 128)) (range73 z hz)

theorem range81 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b81 (u81 z) :=
  Exact.Interval.neg (Block000.row_sound (81 : Fin 128)) (range49 z hz)

theorem range82 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b82 (u82 z) :=
  Exact.Interval.add (Block000.row_sound (82 : Fin 128)) (range36 z hz) (range81 z hz)

theorem range83 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b83 (u83 z) :=
  Exact.Interval.mul (Block000.row_sound (83 : Fin 128)) (range4 z hz) (range82 z hz)

theorem range84 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b84 (u84 z) :=
  Exact.Interval.neg (Block000.row_sound (84 : Fin 128)) (range83 z hz)

theorem range85 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b85 (u85 z) :=
  Exact.Interval.add (Block000.row_sound (85 : Fin 128)) (range80 z hz) (range84 z hz)

theorem range86 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b86 (u86 z) :=
  Exact.Interval.mul (Block000.row_sound (86 : Fin 128)) (range4 z hz) (range40 z hz)

theorem range87 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b87 (u87 z) :=
  Exact.Interval.mul (Block000.row_sound (87 : Fin 128)) (range4 z hz) (range20 z hz)

theorem range88 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b88 (u88 z) :=
  Exact.Interval.mul (Block000.row_sound (88 : Fin 128)) (range4 z hz) (range30 z hz)

theorem range89 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b89 (u89 z) :=
  Exact.Interval.mul (Block000.row_sound (89 : Fin 128)) (range4 z hz) (range36 z hz)

theorem range90 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b90 (u90 z) :=
  Exact.Interval.mul (Block000.row_sound (90 : Fin 128)) (range4 z hz) (range21 z hz)

theorem range91 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b91 (u91 z) :=
  Exact.Interval.subset (Block000.row_sound (91 : Fin 128)) (Exact.Interval.constant (0))

theorem range92 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b92 (u92 z) :=
  Exact.Interval.mul (Block000.row_sound (92 : Fin 128)) (range10 z hz) (range61 z hz)

theorem range93 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b93 (u93 z) :=
  Exact.Interval.add (Block000.row_sound (93 : Fin 128)) (range91 z hz) (range92 z hz)

theorem range94 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b94 (u94 z) :=
  Exact.Interval.mul (Block000.row_sound (94 : Fin 128)) (range91 z hz) (range62 z hz)

theorem range95 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b95 (u95 z) :=
  Exact.Interval.add (Block000.row_sound (95 : Fin 128)) (range93 z hz) (range94 z hz)

theorem range96 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b96 (u96 z) :=
  Exact.Interval.mul (Block000.row_sound (96 : Fin 128)) (range91 z hz) (range61 z hz)

theorem range97 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b97 (u97 z) :=
  Exact.Interval.add (Block000.row_sound (97 : Fin 128)) (range91 z hz) (range96 z hz)

theorem range98 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b98 (u98 z) :=
  Exact.Interval.mul (Block000.row_sound (98 : Fin 128)) (range10 z hz) (range62 z hz)

theorem range99 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b99 (u99 z) :=
  Exact.Interval.add (Block000.row_sound (99 : Fin 128)) (range97 z hz) (range98 z hz)

theorem range100 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b100 (u100 z) :=
  Exact.Interval.subset (Block000.row_sound (100 : Fin 128)) (Exact.Interval.constant ((-1 / 2)))

theorem range101 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b101 (u101 z) :=
  Exact.Interval.mul (Block000.row_sound (101 : Fin 128)) (range100 z hz) (range61 z hz)

theorem range102 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b102 (u102 z) :=
  Exact.Interval.add (Block000.row_sound (102 : Fin 128)) (range91 z hz) (range101 z hz)

theorem range103 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b103 (u103 z) :=
  Exact.Interval.subset (Block000.row_sound (103 : Fin 128)) (Exact.Interval.constant ((-3 / 2)))

theorem range104 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b104 (u104 z) :=
  Exact.Interval.mul (Block000.row_sound (104 : Fin 128)) (range103 z hz) (range62 z hz)

theorem range105 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b105 (u105 z) :=
  Exact.Interval.add (Block000.row_sound (105 : Fin 128)) (range102 z hz) (range104 z hz)

theorem range106 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b106 (u106 z) :=
  Exact.Interval.subset (Block000.row_sound (106 : Fin 128)) (Exact.Interval.constant ((1 / 2)))

theorem range107 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b107 (u107 z) :=
  Exact.Interval.mul (Block000.row_sound (107 : Fin 128)) (range106 z hz) (range61 z hz)

theorem range108 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b108 (u108 z) :=
  Exact.Interval.add (Block000.row_sound (108 : Fin 128)) (range91 z hz) (range107 z hz)

theorem range109 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b109 (u109 z) :=
  Exact.Interval.mul (Block000.row_sound (109 : Fin 128)) (range100 z hz) (range62 z hz)

theorem range110 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b110 (u110 z) :=
  Exact.Interval.add (Block000.row_sound (110 : Fin 128)) (range108 z hz) (range109 z hz)

theorem range111 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b111 (u111 z) :=
  Exact.Interval.subset (Block000.row_sound (111 : Fin 128)) (Exact.Interval.constant ((3 / 2)))

theorem range112 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b112 (u112 z) :=
  Exact.Interval.mul (Block000.row_sound (112 : Fin 128)) (range111 z hz) (range62 z hz)

theorem range113 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b113 (u113 z) :=
  Exact.Interval.add (Block000.row_sound (113 : Fin 128)) (range102 z hz) (range112 z hz)

theorem range114 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b114 (u114 z) :=
  Exact.Interval.add (Block000.row_sound (114 : Fin 128)) (range102 z hz) (range109 z hz)

theorem range115 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b115 (u115 z) :=
  Exact.Interval.subset (Block000.row_sound (115 : Fin 128)) (Exact.Interval.constant (-1))

theorem range116 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b116 (u116 z) :=
  Exact.Interval.mul (Block000.row_sound (116 : Fin 128)) (range115 z hz) (range62 z hz)

theorem range117 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b117 (u117 z) :=
  Exact.Interval.add (Block000.row_sound (117 : Fin 128)) (range97 z hz) (range116 z hz)

theorem range118 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b118 (u118 z) :=
  Exact.Interval.mul (Block000.row_sound (118 : Fin 128)) (range106 z hz) (range62 z hz)

theorem range119 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b119 (u119 z) :=
  Exact.Interval.add (Block000.row_sound (119 : Fin 128)) (range108 z hz) (range118 z hz)

theorem range120 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b120 (u120 z) :=
  Exact.Interval.add (Block000.row_sound (120 : Fin 128)) (range102 z hz) (range118 z hz)

theorem range121 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b121 (u121 z) :=
  Exact.Interval.mul (Block000.row_sound (121 : Fin 128)) (range10 z hz) (range79 z hz)

theorem range122 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b122 (u122 z) :=
  Exact.Interval.add (Block000.row_sound (122 : Fin 128)) (range91 z hz) (range121 z hz)

theorem range123 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b123 (u123 z) :=
  Exact.Interval.mul (Block000.row_sound (123 : Fin 128)) (range91 z hz) (range85 z hz)

theorem range124 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b124 (u124 z) :=
  Exact.Interval.add (Block000.row_sound (124 : Fin 128)) (range122 z hz) (range123 z hz)

theorem range125 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b125 (u125 z) :=
  Exact.Interval.mul (Block000.row_sound (125 : Fin 128)) (range91 z hz) (range79 z hz)

theorem range126 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b126 (u126 z) :=
  Exact.Interval.add (Block000.row_sound (126 : Fin 128)) (range91 z hz) (range125 z hz)

theorem range127 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b127 (u127 z) :=
  Exact.Interval.mul (Block000.row_sound (127 : Fin 128)) (range10 z hz) (range85 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u128 u129 u130 u131 u132 u133 u134 u135 u136 u137 u138 u139 u140 u141 u142 u143 u144 u145 u146 u147 u148 u149 u150 u151 u152 u153 u154 u155 u156 u157 u158 u159 u160 u161 u162 u163 u164 u165 u166 u167 u168 u169 u170 u171 u172 u173 u174 u175 u176 u177 u178 u179 u180 u181 u182 u183 u184 u185 u186 u187 u188 u189 u190 u191 u192 u193 u194 u195 u196 u197 u198 u199 u200 u201 u202 u203 u204 u205 u206 u207 u208 u209 u210 u211 u212 u213 u214 u215 u216 u217 u218 u219 u220 u221 u222 u223 u224 u225 u226 u227 u228 u229 u230 u231 u232 u233 u234 u235 u236 u237 u238 u239 u240 u241 u242 u243 u244 u245 u246 u247 u248 u249 u250 u251 u252 u253 u254 u255)
open RangeData.Circuit (b10 b100 b103 b106 b111 b115 b12 b126 b127 b128 b129 b130 b131 b132 b133 b134 b135 b136 b137 b138 b139 b140 b141 b142 b143 b144 b145 b146 b147 b148 b149 b150 b151 b152 b153 b154 b155 b156 b157 b158 b159 b16 b160 b161 b162 b163 b164 b165 b166 b167 b168 b169 b170 b171 b172 b173 b174 b175 b176 b177 b178 b179 b180 b181 b182 b183 b184 b185 b186 b187 b188 b189 b190 b191 b192 b193 b194 b195 b196 b197 b198 b199 b200 b201 b202 b203 b204 b205 b206 b207 b208 b209 b210 b211 b212 b213 b214 b215 b216 b217 b218 b219 b220 b221 b222 b223 b224 b225 b226 b227 b228 b229 b230 b231 b232 b233 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b244 b245 b246 b247 b248 b249 b250 b251 b252 b253 b254 b255 b71 b73 b79 b80 b85 b86 b87 b88 b89 b90 b91)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block001

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b126 b127 b128,
  .mul b100 b79 b129,
  .add b91 b129 b130,
  .mul b103 b85 b131,
  .add b130 b131 b132,
  .mul b106 b79 b133,
  .add b91 b133 b134,
  .mul b100 b85 b135,
  .add b134 b135 b136,
  .mul b111 b85 b137,
  .add b130 b137 b138,
  .add b130 b135 b139,
  .mul b115 b85 b140,
  .add b126 b140 b141,
  .mul b106 b85 b142,
  .add b134 b142 b143,
  .add b130 b142 b144,
  .mul b10 b86 b145,
  .add b91 b145 b146,
  .mul b91 b91 b147,
  .add b146 b147 b148,
  .mul b91 b86 b149,
  .add b91 b149 b150,
  .mul b10 b91 b151,
  .add b150 b151 b152,
  .mul b100 b86 b153,
  .add b91 b153 b154,
  .mul b103 b91 b155,
  .add b154 b155 b156,
  .mul b106 b86 b157,
  .add b91 b157 b158,
  .mul b100 b91 b159,
  .add b158 b159 b160,
  .mul b111 b91 b161,
  .add b154 b161 b162,
  .add b154 b159 b163,
  .mul b10 b87 b164,
  .add b91 b164 b165,
  .add b165 b147 b166,
  .mul b91 b87 b167,
  .add b91 b167 b168,
  .add b168 b151 b169,
  .mul b100 b87 b170,
  .add b91 b170 b171,
  .add b171 b155 b172,
  .mul b106 b87 b173,
  .add b91 b173 b174,
  .add b174 b159 b175,
  .add b171 b161 b176,
  .add b171 b159 b177,
  .mul b10 b88 b178,
  .add b91 b178 b179,
  .mul b91 b89 b180,
  .add b179 b180 b181,
  .mul b91 b88 b182,
  .add b91 b182 b183,
  .mul b10 b89 b184,
  .add b183 b184 b185,
  .mul b100 b88 b186,
  .add b91 b186 b187,
  .mul b103 b89 b188,
  .add b187 b188 b189,
  .mul b106 b88 b190,
  .add b91 b190 b191,
  .mul b100 b89 b192,
  .add b191 b192 b193,
  .mul b111 b89 b194,
  .add b187 b194 b195,
  .add b187 b192 b196,
  .mul b115 b89 b197,
  .add b183 b197 b198,
  .mul b106 b89 b199,
  .add b191 b199 b200,
  .add b187 b199 b201,
  .mul b10 b90 b202,
  .add b91 b202 b203,
  .add b203 b147 b204,
  .mul b91 b90 b205,
  .add b91 b205 b206,
  .add b206 b151 b207,
  .mul b100 b90 b208,
  .add b91 b208 b209,
  .add b209 b155 b210,
  .mul b106 b90 b211,
  .add b91 b211 b212,
  .add b212 b159 b213,
  .add b209 b161 b214,
  .add b209 b159 b215,
  .mul b71 b79 b216,
  .mul b12 b80 b217,
  .mul b217 b85 b218,
  .add b216 b218 b219,
  .mul b16 b219 b220,
  .mul b79 b79 b221,
  .mul b12 b85 b222,
  .mul b222 b85 b223,
  .add b221 b223 b224,
  .inv b224 b225,
  .mul b220 b225 b226,
  .mul b226 b79 b227,
  .neg b71 b228,
  .add b227 b228 b229,
  .mul b226 b85 b230,
  .neg b80 b231,
  .add b230 b231 b232,
  .mul b10 b10 b233,
  .add b91 b233 b234,
  .add b234 b147 b235,
  .mul b91 b10 b236,
  .add b91 b236 b237,
  .add b237 b151 b238,
  .mul b10 b71 b239,
  .add b91 b239 b240,
  .mul b91 b73 b241,
  .add b240 b241 b242,
  .mul b91 b71 b243,
  .add b91 b243 b244,
  .mul b115 b73 b245,
  .add b244 b245 b246,
  .mul b10 b229 b247,
  .add b91 b247 b248,
  .mul b91 b232 b249,
  .add b248 b249 b250,
  .mul b91 b229 b251,
  .add b91 b251 b252,
  .mul b10 b232 b253,
  .add b252 b253 b254,
  .mul b100 b229 b255]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block001

theorem range128 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b128 (u128 z) :=
  Exact.Interval.add (Block001.row_sound (0 : Fin 128)) (range126 z hz) (range127 z hz)

theorem range129 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b129 (u129 z) :=
  Exact.Interval.mul (Block001.row_sound (1 : Fin 128)) (range100 z hz) (range79 z hz)

theorem range130 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b130 (u130 z) :=
  Exact.Interval.add (Block001.row_sound (2 : Fin 128)) (range91 z hz) (range129 z hz)

theorem range131 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b131 (u131 z) :=
  Exact.Interval.mul (Block001.row_sound (3 : Fin 128)) (range103 z hz) (range85 z hz)

theorem range132 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b132 (u132 z) :=
  Exact.Interval.add (Block001.row_sound (4 : Fin 128)) (range130 z hz) (range131 z hz)

theorem range133 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b133 (u133 z) :=
  Exact.Interval.mul (Block001.row_sound (5 : Fin 128)) (range106 z hz) (range79 z hz)

theorem range134 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b134 (u134 z) :=
  Exact.Interval.add (Block001.row_sound (6 : Fin 128)) (range91 z hz) (range133 z hz)

theorem range135 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b135 (u135 z) :=
  Exact.Interval.mul (Block001.row_sound (7 : Fin 128)) (range100 z hz) (range85 z hz)

theorem range136 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b136 (u136 z) :=
  Exact.Interval.add (Block001.row_sound (8 : Fin 128)) (range134 z hz) (range135 z hz)

theorem range137 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b137 (u137 z) :=
  Exact.Interval.mul (Block001.row_sound (9 : Fin 128)) (range111 z hz) (range85 z hz)

theorem range138 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b138 (u138 z) :=
  Exact.Interval.add (Block001.row_sound (10 : Fin 128)) (range130 z hz) (range137 z hz)

theorem range139 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b139 (u139 z) :=
  Exact.Interval.add (Block001.row_sound (11 : Fin 128)) (range130 z hz) (range135 z hz)

theorem range140 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b140 (u140 z) :=
  Exact.Interval.mul (Block001.row_sound (12 : Fin 128)) (range115 z hz) (range85 z hz)

theorem range141 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b141 (u141 z) :=
  Exact.Interval.add (Block001.row_sound (13 : Fin 128)) (range126 z hz) (range140 z hz)

theorem range142 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b142 (u142 z) :=
  Exact.Interval.mul (Block001.row_sound (14 : Fin 128)) (range106 z hz) (range85 z hz)

theorem range143 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b143 (u143 z) :=
  Exact.Interval.add (Block001.row_sound (15 : Fin 128)) (range134 z hz) (range142 z hz)

theorem range144 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b144 (u144 z) :=
  Exact.Interval.add (Block001.row_sound (16 : Fin 128)) (range130 z hz) (range142 z hz)

theorem range145 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b145 (u145 z) :=
  Exact.Interval.mul (Block001.row_sound (17 : Fin 128)) (range10 z hz) (range86 z hz)

theorem range146 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b146 (u146 z) :=
  Exact.Interval.add (Block001.row_sound (18 : Fin 128)) (range91 z hz) (range145 z hz)

theorem range147 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b147 (u147 z) :=
  Exact.Interval.mul (Block001.row_sound (19 : Fin 128)) (range91 z hz) (range91 z hz)

theorem range148 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b148 (u148 z) :=
  Exact.Interval.add (Block001.row_sound (20 : Fin 128)) (range146 z hz) (range147 z hz)

theorem range149 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b149 (u149 z) :=
  Exact.Interval.mul (Block001.row_sound (21 : Fin 128)) (range91 z hz) (range86 z hz)

theorem range150 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b150 (u150 z) :=
  Exact.Interval.add (Block001.row_sound (22 : Fin 128)) (range91 z hz) (range149 z hz)

theorem range151 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b151 (u151 z) :=
  Exact.Interval.mul (Block001.row_sound (23 : Fin 128)) (range10 z hz) (range91 z hz)

theorem range152 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b152 (u152 z) :=
  Exact.Interval.add (Block001.row_sound (24 : Fin 128)) (range150 z hz) (range151 z hz)

theorem range153 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b153 (u153 z) :=
  Exact.Interval.mul (Block001.row_sound (25 : Fin 128)) (range100 z hz) (range86 z hz)

theorem range154 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b154 (u154 z) :=
  Exact.Interval.add (Block001.row_sound (26 : Fin 128)) (range91 z hz) (range153 z hz)

theorem range155 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b155 (u155 z) :=
  Exact.Interval.mul (Block001.row_sound (27 : Fin 128)) (range103 z hz) (range91 z hz)

theorem range156 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b156 (u156 z) :=
  Exact.Interval.add (Block001.row_sound (28 : Fin 128)) (range154 z hz) (range155 z hz)

theorem range157 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b157 (u157 z) :=
  Exact.Interval.mul (Block001.row_sound (29 : Fin 128)) (range106 z hz) (range86 z hz)

theorem range158 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b158 (u158 z) :=
  Exact.Interval.add (Block001.row_sound (30 : Fin 128)) (range91 z hz) (range157 z hz)

theorem range159 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b159 (u159 z) :=
  Exact.Interval.mul (Block001.row_sound (31 : Fin 128)) (range100 z hz) (range91 z hz)

theorem range160 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b160 (u160 z) :=
  Exact.Interval.add (Block001.row_sound (32 : Fin 128)) (range158 z hz) (range159 z hz)

theorem range161 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b161 (u161 z) :=
  Exact.Interval.mul (Block001.row_sound (33 : Fin 128)) (range111 z hz) (range91 z hz)

theorem range162 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b162 (u162 z) :=
  Exact.Interval.add (Block001.row_sound (34 : Fin 128)) (range154 z hz) (range161 z hz)

theorem range163 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b163 (u163 z) :=
  Exact.Interval.add (Block001.row_sound (35 : Fin 128)) (range154 z hz) (range159 z hz)

theorem range164 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b164 (u164 z) :=
  Exact.Interval.mul (Block001.row_sound (36 : Fin 128)) (range10 z hz) (range87 z hz)

theorem range165 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b165 (u165 z) :=
  Exact.Interval.add (Block001.row_sound (37 : Fin 128)) (range91 z hz) (range164 z hz)

theorem range166 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b166 (u166 z) :=
  Exact.Interval.add (Block001.row_sound (38 : Fin 128)) (range165 z hz) (range147 z hz)

theorem range167 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b167 (u167 z) :=
  Exact.Interval.mul (Block001.row_sound (39 : Fin 128)) (range91 z hz) (range87 z hz)

theorem range168 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b168 (u168 z) :=
  Exact.Interval.add (Block001.row_sound (40 : Fin 128)) (range91 z hz) (range167 z hz)

theorem range169 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b169 (u169 z) :=
  Exact.Interval.add (Block001.row_sound (41 : Fin 128)) (range168 z hz) (range151 z hz)

theorem range170 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b170 (u170 z) :=
  Exact.Interval.mul (Block001.row_sound (42 : Fin 128)) (range100 z hz) (range87 z hz)

theorem range171 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b171 (u171 z) :=
  Exact.Interval.add (Block001.row_sound (43 : Fin 128)) (range91 z hz) (range170 z hz)

theorem range172 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b172 (u172 z) :=
  Exact.Interval.add (Block001.row_sound (44 : Fin 128)) (range171 z hz) (range155 z hz)

theorem range173 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b173 (u173 z) :=
  Exact.Interval.mul (Block001.row_sound (45 : Fin 128)) (range106 z hz) (range87 z hz)

theorem range174 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b174 (u174 z) :=
  Exact.Interval.add (Block001.row_sound (46 : Fin 128)) (range91 z hz) (range173 z hz)

theorem range175 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b175 (u175 z) :=
  Exact.Interval.add (Block001.row_sound (47 : Fin 128)) (range174 z hz) (range159 z hz)

theorem range176 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b176 (u176 z) :=
  Exact.Interval.add (Block001.row_sound (48 : Fin 128)) (range171 z hz) (range161 z hz)

theorem range177 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b177 (u177 z) :=
  Exact.Interval.add (Block001.row_sound (49 : Fin 128)) (range171 z hz) (range159 z hz)

theorem range178 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b178 (u178 z) :=
  Exact.Interval.mul (Block001.row_sound (50 : Fin 128)) (range10 z hz) (range88 z hz)

theorem range179 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b179 (u179 z) :=
  Exact.Interval.add (Block001.row_sound (51 : Fin 128)) (range91 z hz) (range178 z hz)

theorem range180 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b180 (u180 z) :=
  Exact.Interval.mul (Block001.row_sound (52 : Fin 128)) (range91 z hz) (range89 z hz)

theorem range181 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b181 (u181 z) :=
  Exact.Interval.add (Block001.row_sound (53 : Fin 128)) (range179 z hz) (range180 z hz)

theorem range182 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b182 (u182 z) :=
  Exact.Interval.mul (Block001.row_sound (54 : Fin 128)) (range91 z hz) (range88 z hz)

theorem range183 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b183 (u183 z) :=
  Exact.Interval.add (Block001.row_sound (55 : Fin 128)) (range91 z hz) (range182 z hz)

theorem range184 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b184 (u184 z) :=
  Exact.Interval.mul (Block001.row_sound (56 : Fin 128)) (range10 z hz) (range89 z hz)

theorem range185 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b185 (u185 z) :=
  Exact.Interval.add (Block001.row_sound (57 : Fin 128)) (range183 z hz) (range184 z hz)

theorem range186 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b186 (u186 z) :=
  Exact.Interval.mul (Block001.row_sound (58 : Fin 128)) (range100 z hz) (range88 z hz)

theorem range187 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b187 (u187 z) :=
  Exact.Interval.add (Block001.row_sound (59 : Fin 128)) (range91 z hz) (range186 z hz)

theorem range188 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b188 (u188 z) :=
  Exact.Interval.mul (Block001.row_sound (60 : Fin 128)) (range103 z hz) (range89 z hz)

theorem range189 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b189 (u189 z) :=
  Exact.Interval.add (Block001.row_sound (61 : Fin 128)) (range187 z hz) (range188 z hz)

theorem range190 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b190 (u190 z) :=
  Exact.Interval.mul (Block001.row_sound (62 : Fin 128)) (range106 z hz) (range88 z hz)

theorem range191 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b191 (u191 z) :=
  Exact.Interval.add (Block001.row_sound (63 : Fin 128)) (range91 z hz) (range190 z hz)

theorem range192 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b192 (u192 z) :=
  Exact.Interval.mul (Block001.row_sound (64 : Fin 128)) (range100 z hz) (range89 z hz)

theorem range193 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b193 (u193 z) :=
  Exact.Interval.add (Block001.row_sound (65 : Fin 128)) (range191 z hz) (range192 z hz)

theorem range194 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b194 (u194 z) :=
  Exact.Interval.mul (Block001.row_sound (66 : Fin 128)) (range111 z hz) (range89 z hz)

theorem range195 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b195 (u195 z) :=
  Exact.Interval.add (Block001.row_sound (67 : Fin 128)) (range187 z hz) (range194 z hz)

theorem range196 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b196 (u196 z) :=
  Exact.Interval.add (Block001.row_sound (68 : Fin 128)) (range187 z hz) (range192 z hz)

theorem range197 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b197 (u197 z) :=
  Exact.Interval.mul (Block001.row_sound (69 : Fin 128)) (range115 z hz) (range89 z hz)

theorem range198 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b198 (u198 z) :=
  Exact.Interval.add (Block001.row_sound (70 : Fin 128)) (range183 z hz) (range197 z hz)

theorem range199 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b199 (u199 z) :=
  Exact.Interval.mul (Block001.row_sound (71 : Fin 128)) (range106 z hz) (range89 z hz)

theorem range200 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b200 (u200 z) :=
  Exact.Interval.add (Block001.row_sound (72 : Fin 128)) (range191 z hz) (range199 z hz)

theorem range201 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b201 (u201 z) :=
  Exact.Interval.add (Block001.row_sound (73 : Fin 128)) (range187 z hz) (range199 z hz)

theorem range202 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b202 (u202 z) :=
  Exact.Interval.mul (Block001.row_sound (74 : Fin 128)) (range10 z hz) (range90 z hz)

theorem range203 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b203 (u203 z) :=
  Exact.Interval.add (Block001.row_sound (75 : Fin 128)) (range91 z hz) (range202 z hz)

theorem range204 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b204 (u204 z) :=
  Exact.Interval.add (Block001.row_sound (76 : Fin 128)) (range203 z hz) (range147 z hz)

theorem range205 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b205 (u205 z) :=
  Exact.Interval.mul (Block001.row_sound (77 : Fin 128)) (range91 z hz) (range90 z hz)

theorem range206 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b206 (u206 z) :=
  Exact.Interval.add (Block001.row_sound (78 : Fin 128)) (range91 z hz) (range205 z hz)

theorem range207 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b207 (u207 z) :=
  Exact.Interval.add (Block001.row_sound (79 : Fin 128)) (range206 z hz) (range151 z hz)

theorem range208 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b208 (u208 z) :=
  Exact.Interval.mul (Block001.row_sound (80 : Fin 128)) (range100 z hz) (range90 z hz)

theorem range209 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b209 (u209 z) :=
  Exact.Interval.add (Block001.row_sound (81 : Fin 128)) (range91 z hz) (range208 z hz)

theorem range210 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b210 (u210 z) :=
  Exact.Interval.add (Block001.row_sound (82 : Fin 128)) (range209 z hz) (range155 z hz)

theorem range211 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b211 (u211 z) :=
  Exact.Interval.mul (Block001.row_sound (83 : Fin 128)) (range106 z hz) (range90 z hz)

theorem range212 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b212 (u212 z) :=
  Exact.Interval.add (Block001.row_sound (84 : Fin 128)) (range91 z hz) (range211 z hz)

theorem range213 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b213 (u213 z) :=
  Exact.Interval.add (Block001.row_sound (85 : Fin 128)) (range212 z hz) (range159 z hz)

theorem range214 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b214 (u214 z) :=
  Exact.Interval.add (Block001.row_sound (86 : Fin 128)) (range209 z hz) (range161 z hz)

theorem range215 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b215 (u215 z) :=
  Exact.Interval.add (Block001.row_sound (87 : Fin 128)) (range209 z hz) (range159 z hz)

theorem range216 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b216 (u216 z) :=
  Exact.Interval.mul (Block001.row_sound (88 : Fin 128)) (range71 z hz) (range79 z hz)

theorem range217 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b217 (u217 z) :=
  Exact.Interval.mul (Block001.row_sound (89 : Fin 128)) (range12 z hz) (range80 z hz)

theorem range218 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b218 (u218 z) :=
  Exact.Interval.mul (Block001.row_sound (90 : Fin 128)) (range217 z hz) (range85 z hz)

theorem range219 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b219 (u219 z) :=
  Exact.Interval.add (Block001.row_sound (91 : Fin 128)) (range216 z hz) (range218 z hz)

theorem range220 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b220 (u220 z) :=
  Exact.Interval.mul (Block001.row_sound (92 : Fin 128)) (range16 z hz) (range219 z hz)

theorem range221 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b221 (u221 z) :=
  Exact.Interval.mul (Block001.row_sound (93 : Fin 128)) (range79 z hz) (range79 z hz)

theorem range222 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b222 (u222 z) :=
  Exact.Interval.mul (Block001.row_sound (94 : Fin 128)) (range12 z hz) (range85 z hz)

theorem range223 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b223 (u223 z) :=
  Exact.Interval.mul (Block001.row_sound (95 : Fin 128)) (range222 z hz) (range85 z hz)

theorem range224 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b224 (u224 z) :=
  Exact.Interval.add (Block001.row_sound (96 : Fin 128)) (range221 z hz) (range223 z hz)

theorem range225 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b225 (u225 z) :=
  Exact.Interval.inv (Block001.row_sound (97 : Fin 128)) (range224 z hz)

theorem range226 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b226 (u226 z) :=
  Exact.Interval.mul (Block001.row_sound (98 : Fin 128)) (range220 z hz) (range225 z hz)

theorem range227 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b227 (u227 z) :=
  Exact.Interval.mul (Block001.row_sound (99 : Fin 128)) (range226 z hz) (range79 z hz)

theorem range228 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b228 (u228 z) :=
  Exact.Interval.neg (Block001.row_sound (100 : Fin 128)) (range71 z hz)

theorem range229 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b229 (u229 z) :=
  Exact.Interval.add (Block001.row_sound (101 : Fin 128)) (range227 z hz) (range228 z hz)

theorem range230 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b230 (u230 z) :=
  Exact.Interval.mul (Block001.row_sound (102 : Fin 128)) (range226 z hz) (range85 z hz)

theorem range231 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b231 (u231 z) :=
  Exact.Interval.neg (Block001.row_sound (103 : Fin 128)) (range80 z hz)

theorem range232 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b232 (u232 z) :=
  Exact.Interval.add (Block001.row_sound (104 : Fin 128)) (range230 z hz) (range231 z hz)

theorem range233 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b233 (u233 z) :=
  Exact.Interval.mul (Block001.row_sound (105 : Fin 128)) (range10 z hz) (range10 z hz)

theorem range234 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b234 (u234 z) :=
  Exact.Interval.add (Block001.row_sound (106 : Fin 128)) (range91 z hz) (range233 z hz)

theorem range235 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b235 (u235 z) :=
  Exact.Interval.add (Block001.row_sound (107 : Fin 128)) (range234 z hz) (range147 z hz)

theorem range236 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b236 (u236 z) :=
  Exact.Interval.mul (Block001.row_sound (108 : Fin 128)) (range91 z hz) (range10 z hz)

theorem range237 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b237 (u237 z) :=
  Exact.Interval.add (Block001.row_sound (109 : Fin 128)) (range91 z hz) (range236 z hz)

theorem range238 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b238 (u238 z) :=
  Exact.Interval.add (Block001.row_sound (110 : Fin 128)) (range237 z hz) (range151 z hz)

theorem range239 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b239 (u239 z) :=
  Exact.Interval.mul (Block001.row_sound (111 : Fin 128)) (range10 z hz) (range71 z hz)

theorem range240 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b240 (u240 z) :=
  Exact.Interval.add (Block001.row_sound (112 : Fin 128)) (range91 z hz) (range239 z hz)

theorem range241 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b241 (u241 z) :=
  Exact.Interval.mul (Block001.row_sound (113 : Fin 128)) (range91 z hz) (range73 z hz)

theorem range242 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b242 (u242 z) :=
  Exact.Interval.add (Block001.row_sound (114 : Fin 128)) (range240 z hz) (range241 z hz)

theorem range243 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b243 (u243 z) :=
  Exact.Interval.mul (Block001.row_sound (115 : Fin 128)) (range91 z hz) (range71 z hz)

theorem range244 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b244 (u244 z) :=
  Exact.Interval.add (Block001.row_sound (116 : Fin 128)) (range91 z hz) (range243 z hz)

theorem range245 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b245 (u245 z) :=
  Exact.Interval.mul (Block001.row_sound (117 : Fin 128)) (range115 z hz) (range73 z hz)

theorem range246 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b246 (u246 z) :=
  Exact.Interval.add (Block001.row_sound (118 : Fin 128)) (range244 z hz) (range245 z hz)

theorem range247 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b247 (u247 z) :=
  Exact.Interval.mul (Block001.row_sound (119 : Fin 128)) (range10 z hz) (range229 z hz)

theorem range248 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b248 (u248 z) :=
  Exact.Interval.add (Block001.row_sound (120 : Fin 128)) (range91 z hz) (range247 z hz)

theorem range249 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b249 (u249 z) :=
  Exact.Interval.mul (Block001.row_sound (121 : Fin 128)) (range91 z hz) (range232 z hz)

theorem range250 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b250 (u250 z) :=
  Exact.Interval.add (Block001.row_sound (122 : Fin 128)) (range248 z hz) (range249 z hz)

theorem range251 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b251 (u251 z) :=
  Exact.Interval.mul (Block001.row_sound (123 : Fin 128)) (range91 z hz) (range229 z hz)

theorem range252 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b252 (u252 z) :=
  Exact.Interval.add (Block001.row_sound (124 : Fin 128)) (range91 z hz) (range251 z hz)

theorem range253 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b253 (u253 z) :=
  Exact.Interval.mul (Block001.row_sound (125 : Fin 128)) (range10 z hz) (range232 z hz)

theorem range254 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b254 (u254 z) :=
  Exact.Interval.add (Block001.row_sound (126 : Fin 128)) (range252 z hz) (range253 z hz)

theorem range255 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b255 (u255 z) :=
  Exact.Interval.mul (Block001.row_sound (127 : Fin 128)) (range100 z hz) (range229 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u256 u257 u258 u259 u260 u261 u262 u263 u264 u265 u266 u267 u268 u269 u270 u271 u272 u273 u274 u275 u276 u277 u278 u279 u280 u281 u282 u283 u284 u285 u286 u287 u288 u289 u290 u291 u292 u293 u294 u295 u296 u297 u298 u299 u300 u301 u302 u303 u304 u305 u306 u307 u308 u309 u310 u311 u312 u313 u314 u315 u316 u317 u318 u319 u320 u321 u322 u323 u324 u325 u326 u327 u328 u329 u330 u331 u332 u333 u334 u335 u336 u337 u338 u339 u340 u341 u342 u343 u344 u345 u346 u347 u348 u349 u350 u351 u352 u353 u354 u355 u356 u357 u358 u359 u360 u361 u362 u363 u364 u365 u366 u367 u368 u369 u370 u371 u372 u373 u374 u375 u376 u377 u378 u379 u380 u381 u382 u383)
open RangeData.Circuit (b10 b100 b103 b106 b111 b115 b117 b12 b124 b128 b155 b159 b16 b161 b162 b163 b181 b198 b204 b207 b229 b232 b24 b244 b252 b255 b256 b257 b258 b259 b260 b261 b262 b263 b264 b265 b266 b267 b268 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b279 b280 b281 b282 b283 b284 b285 b286 b287 b288 b289 b290 b291 b292 b293 b294 b295 b296 b297 b298 b299 b300 b301 b302 b303 b304 b305 b306 b307 b308 b309 b310 b311 b312 b313 b314 b315 b316 b317 b318 b319 b320 b321 b322 b323 b324 b325 b326 b327 b328 b329 b330 b331 b332 b333 b334 b335 b336 b337 b338 b339 b340 b341 b342 b343 b344 b345 b346 b347 b348 b349 b350 b351 b352 b353 b354 b355 b356 b357 b358 b359 b360 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b371 b372 b373 b374 b375 b376 b377 b378 b379 b380 b381 b382 b383 b4 b49 b59 b61 b62 b71 b73 b86 b87 b88 b89 b90 b91 b95 b99)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block002

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b91 b255 b256,
  .mul b111 b232 b257,
  .add b256 b257 b258,
  .mul b106 b229 b259,
  .add b91 b259 b260,
  .mul b106 b232 b261,
  .add b260 b261 b262,
  .mul b100 b71 b263,
  .add b91 b263 b264,
  .mul b103 b73 b265,
  .add b264 b265 b266,
  .mul b106 b71 b267,
  .add b91 b267 b268,
  .mul b100 b73 b269,
  .add b268 b269 b270,
  .mul b100 b10 b271,
  .add b91 b271 b272,
  .add b272 b155 b273,
  .mul b106 b10 b274,
  .add b91 b274 b275,
  .add b275 b159 b276,
  .mul b111 b73 b277,
  .add b264 b277 b278,
  .mul b106 b73 b279,
  .add b268 b279 b280,
  .mul b103 b232 b281,
  .add b256 b281 b282,
  .mul b100 b232 b283,
  .add b260 b283 b284,
  .add b256 b261 b285,
  .add b264 b269 b286,
  .add b272 b161 b287,
  .add b272 b159 b288,
  .add b264 b279 b289,
  .add b256 b283 b290,
  .mul b115 b232 b291,
  .add b252 b291 b292,
  .mul b10 b73 b293,
  .add b244 b293 b294,
  .add b61 b88 b295,
  .mul b4 b59 b296,
  .neg b296 b297,
  .add b295 b297 b298,
  .add b62 b89 b299,
  .mul b4 b49 b300,
  .neg b300 b301,
  .add b299 b301 b302,
  .add b86 b4 b303,
  .neg b303 b304,
  .mul b304 b24 b305,
  .neg b4 b306,
  .add b90 b306 b307,
  .neg b87 b308,
  .add b4 b308 b309,
  .mul b309 b24 b310,
  .add b87 b306 b311,
  .mul b311 b24 b312,
  .neg b95 b313,
  .add b95 b313 b314,
  .neg b99 b315,
  .add b117 b315 b316,
  .add b204 b313 b317,
  .add b207 b315 b318,
  .mul b314 b318 b319,
  .mul b316 b317 b320,
  .neg b320 b321,
  .add b319 b321 b322,
  .mul b314 b314 b323,
  .mul b12 b316 b324,
  .mul b324 b316 b325,
  .add b323 b325 b326,
  .mul b326 b318 b327,
  .mul b317 b317 b328,
  .mul b12 b318 b329,
  .mul b329 b318 b330,
  .add b328 b330 b331,
  .mul b331 b316 b332,
  .neg b332 b333,
  .add b327 b333 b334,
  .mul b16 b322 b335,
  .inv b335 b336,
  .mul b334 b336 b337,
  .add b95 b337 b338,
  .mul b314 b331 b339,
  .mul b317 b326 b340,
  .neg b340 b341,
  .add b339 b341 b342,
  .subset ⟨6, 6⟩ b343,
  .mul b343 b322 b344,
  .inv b344 b345,
  .mul b342 b345 b346,
  .add b99 b346 b347,
  .mul b10 b298 b348,
  .add b91 b348 b349,
  .mul b91 b302 b350,
  .add b349 b350 b351,
  .mul b91 b298 b352,
  .add b91 b352 b353,
  .mul b10 b302 b354,
  .add b353 b354 b355,
  .mul b10 b296 b356,
  .add b91 b356 b357,
  .mul b91 b300 b358,
  .add b357 b358 b359,
  .mul b91 b296 b360,
  .add b91 b360 b361,
  .mul b10 b300 b362,
  .add b361 b362 b363,
  .mul b115 b302 b364,
  .add b353 b364 b365,
  .mul b115 b300 b366,
  .add b361 b366 b367,
  .neg b124 b368,
  .add b162 b368 b369,
  .neg b128 b370,
  .add b163 b370 b371,
  .add b181 b368 b372,
  .add b198 b370 b373,
  .mul b369 b373 b374,
  .mul b371 b372 b375,
  .neg b375 b376,
  .add b374 b376 b377,
  .mul b369 b369 b378,
  .mul b12 b371 b379,
  .mul b379 b371 b380,
  .add b378 b380 b381,
  .mul b381 b373 b382,
  .mul b372 b372 b383]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block002

theorem range256 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b256 (u256 z) :=
  Exact.Interval.add (Block002.row_sound (0 : Fin 128)) (range91 z hz) (range255 z hz)

theorem range257 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b257 (u257 z) :=
  Exact.Interval.mul (Block002.row_sound (1 : Fin 128)) (range111 z hz) (range232 z hz)

theorem range258 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b258 (u258 z) :=
  Exact.Interval.add (Block002.row_sound (2 : Fin 128)) (range256 z hz) (range257 z hz)

theorem range259 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b259 (u259 z) :=
  Exact.Interval.mul (Block002.row_sound (3 : Fin 128)) (range106 z hz) (range229 z hz)

theorem range260 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b260 (u260 z) :=
  Exact.Interval.add (Block002.row_sound (4 : Fin 128)) (range91 z hz) (range259 z hz)

theorem range261 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b261 (u261 z) :=
  Exact.Interval.mul (Block002.row_sound (5 : Fin 128)) (range106 z hz) (range232 z hz)

theorem range262 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b262 (u262 z) :=
  Exact.Interval.add (Block002.row_sound (6 : Fin 128)) (range260 z hz) (range261 z hz)

theorem range263 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b263 (u263 z) :=
  Exact.Interval.mul (Block002.row_sound (7 : Fin 128)) (range100 z hz) (range71 z hz)

theorem range264 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b264 (u264 z) :=
  Exact.Interval.add (Block002.row_sound (8 : Fin 128)) (range91 z hz) (range263 z hz)

theorem range265 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b265 (u265 z) :=
  Exact.Interval.mul (Block002.row_sound (9 : Fin 128)) (range103 z hz) (range73 z hz)

theorem range266 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b266 (u266 z) :=
  Exact.Interval.add (Block002.row_sound (10 : Fin 128)) (range264 z hz) (range265 z hz)

theorem range267 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b267 (u267 z) :=
  Exact.Interval.mul (Block002.row_sound (11 : Fin 128)) (range106 z hz) (range71 z hz)

theorem range268 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b268 (u268 z) :=
  Exact.Interval.add (Block002.row_sound (12 : Fin 128)) (range91 z hz) (range267 z hz)

theorem range269 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b269 (u269 z) :=
  Exact.Interval.mul (Block002.row_sound (13 : Fin 128)) (range100 z hz) (range73 z hz)

theorem range270 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b270 (u270 z) :=
  Exact.Interval.add (Block002.row_sound (14 : Fin 128)) (range268 z hz) (range269 z hz)

theorem range271 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b271 (u271 z) :=
  Exact.Interval.mul (Block002.row_sound (15 : Fin 128)) (range100 z hz) (range10 z hz)

theorem range272 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b272 (u272 z) :=
  Exact.Interval.add (Block002.row_sound (16 : Fin 128)) (range91 z hz) (range271 z hz)

theorem range273 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b273 (u273 z) :=
  Exact.Interval.add (Block002.row_sound (17 : Fin 128)) (range272 z hz) (range155 z hz)

theorem range274 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b274 (u274 z) :=
  Exact.Interval.mul (Block002.row_sound (18 : Fin 128)) (range106 z hz) (range10 z hz)

theorem range275 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b275 (u275 z) :=
  Exact.Interval.add (Block002.row_sound (19 : Fin 128)) (range91 z hz) (range274 z hz)

theorem range276 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b276 (u276 z) :=
  Exact.Interval.add (Block002.row_sound (20 : Fin 128)) (range275 z hz) (range159 z hz)

theorem range277 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b277 (u277 z) :=
  Exact.Interval.mul (Block002.row_sound (21 : Fin 128)) (range111 z hz) (range73 z hz)

theorem range278 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b278 (u278 z) :=
  Exact.Interval.add (Block002.row_sound (22 : Fin 128)) (range264 z hz) (range277 z hz)

theorem range279 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b279 (u279 z) :=
  Exact.Interval.mul (Block002.row_sound (23 : Fin 128)) (range106 z hz) (range73 z hz)

theorem range280 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b280 (u280 z) :=
  Exact.Interval.add (Block002.row_sound (24 : Fin 128)) (range268 z hz) (range279 z hz)

theorem range281 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b281 (u281 z) :=
  Exact.Interval.mul (Block002.row_sound (25 : Fin 128)) (range103 z hz) (range232 z hz)

theorem range282 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b282 (u282 z) :=
  Exact.Interval.add (Block002.row_sound (26 : Fin 128)) (range256 z hz) (range281 z hz)

theorem range283 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b283 (u283 z) :=
  Exact.Interval.mul (Block002.row_sound (27 : Fin 128)) (range100 z hz) (range232 z hz)

theorem range284 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b284 (u284 z) :=
  Exact.Interval.add (Block002.row_sound (28 : Fin 128)) (range260 z hz) (range283 z hz)

theorem range285 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b285 (u285 z) :=
  Exact.Interval.add (Block002.row_sound (29 : Fin 128)) (range256 z hz) (range261 z hz)

theorem range286 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b286 (u286 z) :=
  Exact.Interval.add (Block002.row_sound (30 : Fin 128)) (range264 z hz) (range269 z hz)

theorem range287 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b287 (u287 z) :=
  Exact.Interval.add (Block002.row_sound (31 : Fin 128)) (range272 z hz) (range161 z hz)

theorem range288 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b288 (u288 z) :=
  Exact.Interval.add (Block002.row_sound (32 : Fin 128)) (range272 z hz) (range159 z hz)

theorem range289 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b289 (u289 z) :=
  Exact.Interval.add (Block002.row_sound (33 : Fin 128)) (range264 z hz) (range279 z hz)

theorem range290 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b290 (u290 z) :=
  Exact.Interval.add (Block002.row_sound (34 : Fin 128)) (range256 z hz) (range283 z hz)

theorem range291 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b291 (u291 z) :=
  Exact.Interval.mul (Block002.row_sound (35 : Fin 128)) (range115 z hz) (range232 z hz)

theorem range292 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b292 (u292 z) :=
  Exact.Interval.add (Block002.row_sound (36 : Fin 128)) (range252 z hz) (range291 z hz)

theorem range293 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b293 (u293 z) :=
  Exact.Interval.mul (Block002.row_sound (37 : Fin 128)) (range10 z hz) (range73 z hz)

theorem range294 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b294 (u294 z) :=
  Exact.Interval.add (Block002.row_sound (38 : Fin 128)) (range244 z hz) (range293 z hz)

theorem range295 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b295 (u295 z) :=
  Exact.Interval.add (Block002.row_sound (39 : Fin 128)) (range61 z hz) (range88 z hz)

theorem range296 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b296 (u296 z) :=
  Exact.Interval.mul (Block002.row_sound (40 : Fin 128)) (range4 z hz) (range59 z hz)

theorem range297 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b297 (u297 z) :=
  Exact.Interval.neg (Block002.row_sound (41 : Fin 128)) (range296 z hz)

theorem range298 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b298 (u298 z) :=
  Exact.Interval.add (Block002.row_sound (42 : Fin 128)) (range295 z hz) (range297 z hz)

theorem range299 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b299 (u299 z) :=
  Exact.Interval.add (Block002.row_sound (43 : Fin 128)) (range62 z hz) (range89 z hz)

theorem range300 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b300 (u300 z) :=
  Exact.Interval.mul (Block002.row_sound (44 : Fin 128)) (range4 z hz) (range49 z hz)

theorem range301 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b301 (u301 z) :=
  Exact.Interval.neg (Block002.row_sound (45 : Fin 128)) (range300 z hz)

theorem range302 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b302 (u302 z) :=
  Exact.Interval.add (Block002.row_sound (46 : Fin 128)) (range299 z hz) (range301 z hz)

theorem range303 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b303 (u303 z) :=
  Exact.Interval.add (Block002.row_sound (47 : Fin 128)) (range86 z hz) (range4 z hz)

theorem range304 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b304 (u304 z) :=
  Exact.Interval.neg (Block002.row_sound (48 : Fin 128)) (range303 z hz)

theorem range305 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b305 (u305 z) :=
  Exact.Interval.mul (Block002.row_sound (49 : Fin 128)) (range304 z hz) (range24 z hz)

theorem range306 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b306 (u306 z) :=
  Exact.Interval.neg (Block002.row_sound (50 : Fin 128)) (range4 z hz)

theorem range307 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b307 (u307 z) :=
  Exact.Interval.add (Block002.row_sound (51 : Fin 128)) (range90 z hz) (range306 z hz)

theorem range308 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b308 (u308 z) :=
  Exact.Interval.neg (Block002.row_sound (52 : Fin 128)) (range87 z hz)

theorem range309 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b309 (u309 z) :=
  Exact.Interval.add (Block002.row_sound (53 : Fin 128)) (range4 z hz) (range308 z hz)

theorem range310 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b310 (u310 z) :=
  Exact.Interval.mul (Block002.row_sound (54 : Fin 128)) (range309 z hz) (range24 z hz)

theorem range311 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b311 (u311 z) :=
  Exact.Interval.add (Block002.row_sound (55 : Fin 128)) (range87 z hz) (range306 z hz)

theorem range312 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b312 (u312 z) :=
  Exact.Interval.mul (Block002.row_sound (56 : Fin 128)) (range311 z hz) (range24 z hz)

theorem range313 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b313 (u313 z) :=
  Exact.Interval.neg (Block002.row_sound (57 : Fin 128)) (range95 z hz)

theorem range314 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b314 (u314 z) :=
  Exact.Interval.add (Block002.row_sound (58 : Fin 128)) (range95 z hz) (range313 z hz)

theorem range315 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b315 (u315 z) :=
  Exact.Interval.neg (Block002.row_sound (59 : Fin 128)) (range99 z hz)

theorem range316 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b316 (u316 z) :=
  Exact.Interval.add (Block002.row_sound (60 : Fin 128)) (range117 z hz) (range315 z hz)

theorem range317 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b317 (u317 z) :=
  Exact.Interval.add (Block002.row_sound (61 : Fin 128)) (range204 z hz) (range313 z hz)

theorem range318 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b318 (u318 z) :=
  Exact.Interval.add (Block002.row_sound (62 : Fin 128)) (range207 z hz) (range315 z hz)

theorem range319 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b319 (u319 z) :=
  Exact.Interval.mul (Block002.row_sound (63 : Fin 128)) (range314 z hz) (range318 z hz)

theorem range320 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b320 (u320 z) :=
  Exact.Interval.mul (Block002.row_sound (64 : Fin 128)) (range316 z hz) (range317 z hz)

theorem range321 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b321 (u321 z) :=
  Exact.Interval.neg (Block002.row_sound (65 : Fin 128)) (range320 z hz)

theorem range322 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b322 (u322 z) :=
  Exact.Interval.add (Block002.row_sound (66 : Fin 128)) (range319 z hz) (range321 z hz)

theorem range323 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b323 (u323 z) :=
  Exact.Interval.mul (Block002.row_sound (67 : Fin 128)) (range314 z hz) (range314 z hz)

theorem range324 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b324 (u324 z) :=
  Exact.Interval.mul (Block002.row_sound (68 : Fin 128)) (range12 z hz) (range316 z hz)

theorem range325 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b325 (u325 z) :=
  Exact.Interval.mul (Block002.row_sound (69 : Fin 128)) (range324 z hz) (range316 z hz)

theorem range326 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b326 (u326 z) :=
  Exact.Interval.add (Block002.row_sound (70 : Fin 128)) (range323 z hz) (range325 z hz)

theorem range327 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b327 (u327 z) :=
  Exact.Interval.mul (Block002.row_sound (71 : Fin 128)) (range326 z hz) (range318 z hz)

theorem range328 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b328 (u328 z) :=
  Exact.Interval.mul (Block002.row_sound (72 : Fin 128)) (range317 z hz) (range317 z hz)

theorem range329 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b329 (u329 z) :=
  Exact.Interval.mul (Block002.row_sound (73 : Fin 128)) (range12 z hz) (range318 z hz)

theorem range330 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b330 (u330 z) :=
  Exact.Interval.mul (Block002.row_sound (74 : Fin 128)) (range329 z hz) (range318 z hz)

theorem range331 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b331 (u331 z) :=
  Exact.Interval.add (Block002.row_sound (75 : Fin 128)) (range328 z hz) (range330 z hz)

theorem range332 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b332 (u332 z) :=
  Exact.Interval.mul (Block002.row_sound (76 : Fin 128)) (range331 z hz) (range316 z hz)

theorem range333 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b333 (u333 z) :=
  Exact.Interval.neg (Block002.row_sound (77 : Fin 128)) (range332 z hz)

theorem range334 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b334 (u334 z) :=
  Exact.Interval.add (Block002.row_sound (78 : Fin 128)) (range327 z hz) (range333 z hz)

theorem range335 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b335 (u335 z) :=
  Exact.Interval.mul (Block002.row_sound (79 : Fin 128)) (range16 z hz) (range322 z hz)

theorem range336 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b336 (u336 z) :=
  Exact.Interval.inv (Block002.row_sound (80 : Fin 128)) (range335 z hz)

theorem range337 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b337 (u337 z) :=
  Exact.Interval.mul (Block002.row_sound (81 : Fin 128)) (range334 z hz) (range336 z hz)

theorem range338 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b338 (u338 z) :=
  Exact.Interval.add (Block002.row_sound (82 : Fin 128)) (range95 z hz) (range337 z hz)

theorem range339 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b339 (u339 z) :=
  Exact.Interval.mul (Block002.row_sound (83 : Fin 128)) (range314 z hz) (range331 z hz)

theorem range340 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b340 (u340 z) :=
  Exact.Interval.mul (Block002.row_sound (84 : Fin 128)) (range317 z hz) (range326 z hz)

theorem range341 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b341 (u341 z) :=
  Exact.Interval.neg (Block002.row_sound (85 : Fin 128)) (range340 z hz)

theorem range342 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b342 (u342 z) :=
  Exact.Interval.add (Block002.row_sound (86 : Fin 128)) (range339 z hz) (range341 z hz)

theorem range343 (z : Root.Vector) (_hz : Root.InBox z) :
    Exact.Interval.Contains b343 (u343 z) :=
  Exact.Interval.subset (Block002.row_sound (87 : Fin 128)) (Exact.Interval.constant (6))

theorem range344 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b344 (u344 z) :=
  Exact.Interval.mul (Block002.row_sound (88 : Fin 128)) (range343 z hz) (range322 z hz)

theorem range345 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b345 (u345 z) :=
  Exact.Interval.inv (Block002.row_sound (89 : Fin 128)) (range344 z hz)

theorem range346 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b346 (u346 z) :=
  Exact.Interval.mul (Block002.row_sound (90 : Fin 128)) (range342 z hz) (range345 z hz)

theorem range347 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b347 (u347 z) :=
  Exact.Interval.add (Block002.row_sound (91 : Fin 128)) (range99 z hz) (range346 z hz)

theorem range348 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b348 (u348 z) :=
  Exact.Interval.mul (Block002.row_sound (92 : Fin 128)) (range10 z hz) (range298 z hz)

theorem range349 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b349 (u349 z) :=
  Exact.Interval.add (Block002.row_sound (93 : Fin 128)) (range91 z hz) (range348 z hz)

theorem range350 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b350 (u350 z) :=
  Exact.Interval.mul (Block002.row_sound (94 : Fin 128)) (range91 z hz) (range302 z hz)

theorem range351 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b351 (u351 z) :=
  Exact.Interval.add (Block002.row_sound (95 : Fin 128)) (range349 z hz) (range350 z hz)

theorem range352 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b352 (u352 z) :=
  Exact.Interval.mul (Block002.row_sound (96 : Fin 128)) (range91 z hz) (range298 z hz)

theorem range353 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b353 (u353 z) :=
  Exact.Interval.add (Block002.row_sound (97 : Fin 128)) (range91 z hz) (range352 z hz)

theorem range354 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b354 (u354 z) :=
  Exact.Interval.mul (Block002.row_sound (98 : Fin 128)) (range10 z hz) (range302 z hz)

theorem range355 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b355 (u355 z) :=
  Exact.Interval.add (Block002.row_sound (99 : Fin 128)) (range353 z hz) (range354 z hz)

theorem range356 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b356 (u356 z) :=
  Exact.Interval.mul (Block002.row_sound (100 : Fin 128)) (range10 z hz) (range296 z hz)

theorem range357 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b357 (u357 z) :=
  Exact.Interval.add (Block002.row_sound (101 : Fin 128)) (range91 z hz) (range356 z hz)

theorem range358 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b358 (u358 z) :=
  Exact.Interval.mul (Block002.row_sound (102 : Fin 128)) (range91 z hz) (range300 z hz)

theorem range359 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b359 (u359 z) :=
  Exact.Interval.add (Block002.row_sound (103 : Fin 128)) (range357 z hz) (range358 z hz)

theorem range360 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b360 (u360 z) :=
  Exact.Interval.mul (Block002.row_sound (104 : Fin 128)) (range91 z hz) (range296 z hz)

theorem range361 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b361 (u361 z) :=
  Exact.Interval.add (Block002.row_sound (105 : Fin 128)) (range91 z hz) (range360 z hz)

theorem range362 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b362 (u362 z) :=
  Exact.Interval.mul (Block002.row_sound (106 : Fin 128)) (range10 z hz) (range300 z hz)

theorem range363 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b363 (u363 z) :=
  Exact.Interval.add (Block002.row_sound (107 : Fin 128)) (range361 z hz) (range362 z hz)

theorem range364 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b364 (u364 z) :=
  Exact.Interval.mul (Block002.row_sound (108 : Fin 128)) (range115 z hz) (range302 z hz)

theorem range365 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b365 (u365 z) :=
  Exact.Interval.add (Block002.row_sound (109 : Fin 128)) (range353 z hz) (range364 z hz)

theorem range366 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b366 (u366 z) :=
  Exact.Interval.mul (Block002.row_sound (110 : Fin 128)) (range115 z hz) (range300 z hz)

theorem range367 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b367 (u367 z) :=
  Exact.Interval.add (Block002.row_sound (111 : Fin 128)) (range361 z hz) (range366 z hz)

theorem range368 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b368 (u368 z) :=
  Exact.Interval.neg (Block002.row_sound (112 : Fin 128)) (range124 z hz)

theorem range369 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b369 (u369 z) :=
  Exact.Interval.add (Block002.row_sound (113 : Fin 128)) (range162 z hz) (range368 z hz)

theorem range370 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b370 (u370 z) :=
  Exact.Interval.neg (Block002.row_sound (114 : Fin 128)) (range128 z hz)

theorem range371 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b371 (u371 z) :=
  Exact.Interval.add (Block002.row_sound (115 : Fin 128)) (range163 z hz) (range370 z hz)

theorem range372 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b372 (u372 z) :=
  Exact.Interval.add (Block002.row_sound (116 : Fin 128)) (range181 z hz) (range368 z hz)

theorem range373 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b373 (u373 z) :=
  Exact.Interval.add (Block002.row_sound (117 : Fin 128)) (range198 z hz) (range370 z hz)

theorem range374 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b374 (u374 z) :=
  Exact.Interval.mul (Block002.row_sound (118 : Fin 128)) (range369 z hz) (range373 z hz)

theorem range375 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b375 (u375 z) :=
  Exact.Interval.mul (Block002.row_sound (119 : Fin 128)) (range371 z hz) (range372 z hz)

theorem range376 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b376 (u376 z) :=
  Exact.Interval.neg (Block002.row_sound (120 : Fin 128)) (range375 z hz)

theorem range377 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b377 (u377 z) :=
  Exact.Interval.add (Block002.row_sound (121 : Fin 128)) (range374 z hz) (range376 z hz)

theorem range378 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b378 (u378 z) :=
  Exact.Interval.mul (Block002.row_sound (122 : Fin 128)) (range369 z hz) (range369 z hz)

theorem range379 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b379 (u379 z) :=
  Exact.Interval.mul (Block002.row_sound (123 : Fin 128)) (range12 z hz) (range371 z hz)

theorem range380 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b380 (u380 z) :=
  Exact.Interval.mul (Block002.row_sound (124 : Fin 128)) (range379 z hz) (range371 z hz)

theorem range381 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b381 (u381 z) :=
  Exact.Interval.add (Block002.row_sound (125 : Fin 128)) (range378 z hz) (range380 z hz)

theorem range382 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b382 (u382 z) :=
  Exact.Interval.mul (Block002.row_sound (126 : Fin 128)) (range381 z hz) (range373 z hz)

theorem range383 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b383 (u383 z) :=
  Exact.Interval.mul (Block002.row_sound (127 : Fin 128)) (range372 z hz) (range372 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u384 u385 u386 u387 u388 u389 u390 u391 u392 u393 u394 u395 u396 u397 u398 u399 u400 u401 u402 u403 u404 u405 u406 u407 u408 u409 u410 u411 u412 u413 u414 u415 u416 u417 u418 u419 u420 u421 u422 u423 u424 u425 u426 u427 u428 u429 u430 u431 u432 u433 u434 u435 u436 u437 u438 u439 u440 u441 u442 u443 u444 u445 u446 u447 u448 u449 u450 u451 u452 u453 u454 u455 u456 u457 u458 u459 u460 u461 u462 u463 u464 u465 u466 u467 u468 u469 u470 u471 u472 u473 u474 u475 u476 u477 u478 u479 u480 u481 u482 u483 u484 u485 u486 u487 u488 u489 u490 u491 u492 u493 u494 u495 u496 u497 u498 u499 u500 u501 u502 u503 u504 u505 u506 u507 u508 u509 u510 u511)
open RangeData.Circuit (b10 b100 b103 b105 b106 b110 b111 b113 b119 b12 b124 b128 b132 b136 b138 b143 b148 b152 b16 b162 b163 b189 b193 b195 b200 b210 b213 b296 b298 b300 b302 b305 b343 b369 b371 b372 b373 b377 b381 b382 b383 b384 b385 b386 b387 b388 b389 b390 b391 b392 b393 b394 b395 b396 b397 b398 b399 b400 b401 b402 b403 b404 b405 b406 b407 b408 b409 b410 b411 b412 b413 b414 b415 b416 b417 b418 b419 b420 b421 b422 b423 b424 b425 b426 b427 b428 b429 b430 b431 b432 b433 b434 b435 b436 b437 b438 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b449 b450 b451 b452 b453 b454 b455 b456 b457 b458 b459 b460 b461 b462 b463 b464 b465 b466 b467 b468 b469 b470 b471 b472 b473 b474 b475 b476 b477 b478 b479 b480 b481 b482 b483 b484 b485 b486 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b497 b498 b499 b500 b501 b502 b503 b504 b505 b506 b507 b508 b509 b510 b511 b91)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block003

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b12 b373 b384,
  .mul b384 b373 b385,
  .add b383 b385 b386,
  .mul b386 b371 b387,
  .neg b387 b388,
  .add b382 b388 b389,
  .mul b16 b377 b390,
  .inv b390 b391,
  .mul b389 b391 b392,
  .add b124 b392 b393,
  .mul b369 b386 b394,
  .mul b372 b381 b395,
  .neg b395 b396,
  .add b394 b396 b397,
  .mul b343 b377 b398,
  .inv b398 b399,
  .mul b397 b399 b400,
  .add b128 b400 b401,
  .neg b162 b402,
  .add b138 b402 b403,
  .neg b163 b404,
  .add b143 b404 b405,
  .add b189 b402 b406,
  .add b193 b404 b407,
  .mul b403 b407 b408,
  .mul b405 b406 b409,
  .neg b409 b410,
  .add b408 b410 b411,
  .mul b403 b403 b412,
  .mul b12 b405 b413,
  .mul b413 b405 b414,
  .add b412 b414 b415,
  .mul b415 b407 b416,
  .mul b406 b406 b417,
  .mul b12 b407 b418,
  .mul b418 b407 b419,
  .add b417 b419 b420,
  .mul b420 b405 b421,
  .neg b421 b422,
  .add b416 b422 b423,
  .mul b16 b411 b424,
  .inv b424 b425,
  .mul b423 b425 b426,
  .add b162 b426 b427,
  .mul b403 b420 b428,
  .mul b406 b415 b429,
  .neg b429 b430,
  .add b428 b430 b431,
  .mul b343 b411 b432,
  .inv b432 b433,
  .mul b431 b433 b434,
  .add b163 b434 b435,
  .mul b10 b305 b436,
  .add b91 b436 b437,
  .mul b91 b305 b438,
  .add b437 b438 b439,
  .add b91 b438 b440,
  .add b440 b436 b441,
  .mul b100 b298 b442,
  .add b91 b442 b443,
  .mul b103 b302 b444,
  .add b443 b444 b445,
  .mul b106 b298 b446,
  .add b91 b446 b447,
  .mul b100 b302 b448,
  .add b447 b448 b449,
  .neg b105 b450,
  .add b113 b450 b451,
  .neg b110 b452,
  .add b119 b452 b453,
  .add b210 b450 b454,
  .add b213 b452 b455,
  .mul b451 b455 b456,
  .mul b453 b454 b457,
  .neg b457 b458,
  .add b456 b458 b459,
  .mul b451 b451 b460,
  .mul b12 b453 b461,
  .mul b461 b453 b462,
  .add b460 b462 b463,
  .mul b463 b455 b464,
  .mul b454 b454 b465,
  .mul b12 b455 b466,
  .mul b466 b455 b467,
  .add b465 b467 b468,
  .mul b468 b453 b469,
  .neg b469 b470,
  .add b464 b470 b471,
  .mul b16 b459 b472,
  .inv b472 b473,
  .mul b471 b473 b474,
  .add b105 b474 b475,
  .mul b451 b468 b476,
  .mul b454 b463 b477,
  .neg b477 b478,
  .add b476 b478 b479,
  .mul b343 b459 b480,
  .inv b480 b481,
  .mul b479 b481 b482,
  .add b110 b482 b483,
  .mul b100 b296 b484,
  .add b91 b484 b485,
  .mul b103 b300 b486,
  .add b485 b486 b487,
  .mul b106 b296 b488,
  .add b91 b488 b489,
  .mul b100 b300 b490,
  .add b489 b490 b491,
  .mul b111 b302 b492,
  .add b443 b492 b493,
  .mul b106 b302 b494,
  .add b447 b494 b495,
  .mul b111 b300 b496,
  .add b485 b496 b497,
  .mul b106 b300 b498,
  .add b489 b498 b499,
  .neg b132 b500,
  .add b148 b500 b501,
  .neg b136 b502,
  .add b152 b502 b503,
  .add b195 b500 b504,
  .add b200 b502 b505,
  .mul b501 b505 b506,
  .mul b503 b504 b507,
  .neg b507 b508,
  .add b506 b508 b509,
  .mul b501 b501 b510,
  .mul b12 b503 b511]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block003

theorem range384 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b384 (u384 z) :=
  Exact.Interval.mul (Block003.row_sound (0 : Fin 128)) (range12 z hz) (range373 z hz)

theorem range385 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b385 (u385 z) :=
  Exact.Interval.mul (Block003.row_sound (1 : Fin 128)) (range384 z hz) (range373 z hz)

theorem range386 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b386 (u386 z) :=
  Exact.Interval.add (Block003.row_sound (2 : Fin 128)) (range383 z hz) (range385 z hz)

theorem range387 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b387 (u387 z) :=
  Exact.Interval.mul (Block003.row_sound (3 : Fin 128)) (range386 z hz) (range371 z hz)

theorem range388 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b388 (u388 z) :=
  Exact.Interval.neg (Block003.row_sound (4 : Fin 128)) (range387 z hz)

theorem range389 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b389 (u389 z) :=
  Exact.Interval.add (Block003.row_sound (5 : Fin 128)) (range382 z hz) (range388 z hz)

theorem range390 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b390 (u390 z) :=
  Exact.Interval.mul (Block003.row_sound (6 : Fin 128)) (range16 z hz) (range377 z hz)

theorem range391 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b391 (u391 z) :=
  Exact.Interval.inv (Block003.row_sound (7 : Fin 128)) (range390 z hz)

theorem range392 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b392 (u392 z) :=
  Exact.Interval.mul (Block003.row_sound (8 : Fin 128)) (range389 z hz) (range391 z hz)

theorem range393 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b393 (u393 z) :=
  Exact.Interval.add (Block003.row_sound (9 : Fin 128)) (range124 z hz) (range392 z hz)

theorem range394 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b394 (u394 z) :=
  Exact.Interval.mul (Block003.row_sound (10 : Fin 128)) (range369 z hz) (range386 z hz)

theorem range395 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b395 (u395 z) :=
  Exact.Interval.mul (Block003.row_sound (11 : Fin 128)) (range372 z hz) (range381 z hz)

theorem range396 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b396 (u396 z) :=
  Exact.Interval.neg (Block003.row_sound (12 : Fin 128)) (range395 z hz)

theorem range397 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b397 (u397 z) :=
  Exact.Interval.add (Block003.row_sound (13 : Fin 128)) (range394 z hz) (range396 z hz)

theorem range398 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b398 (u398 z) :=
  Exact.Interval.mul (Block003.row_sound (14 : Fin 128)) (range343 z hz) (range377 z hz)

theorem range399 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b399 (u399 z) :=
  Exact.Interval.inv (Block003.row_sound (15 : Fin 128)) (range398 z hz)

theorem range400 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b400 (u400 z) :=
  Exact.Interval.mul (Block003.row_sound (16 : Fin 128)) (range397 z hz) (range399 z hz)

theorem range401 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b401 (u401 z) :=
  Exact.Interval.add (Block003.row_sound (17 : Fin 128)) (range128 z hz) (range400 z hz)

theorem range402 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b402 (u402 z) :=
  Exact.Interval.neg (Block003.row_sound (18 : Fin 128)) (range162 z hz)

theorem range403 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b403 (u403 z) :=
  Exact.Interval.add (Block003.row_sound (19 : Fin 128)) (range138 z hz) (range402 z hz)

theorem range404 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b404 (u404 z) :=
  Exact.Interval.neg (Block003.row_sound (20 : Fin 128)) (range163 z hz)

theorem range405 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b405 (u405 z) :=
  Exact.Interval.add (Block003.row_sound (21 : Fin 128)) (range143 z hz) (range404 z hz)

theorem range406 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b406 (u406 z) :=
  Exact.Interval.add (Block003.row_sound (22 : Fin 128)) (range189 z hz) (range402 z hz)

theorem range407 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b407 (u407 z) :=
  Exact.Interval.add (Block003.row_sound (23 : Fin 128)) (range193 z hz) (range404 z hz)

theorem range408 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b408 (u408 z) :=
  Exact.Interval.mul (Block003.row_sound (24 : Fin 128)) (range403 z hz) (range407 z hz)

theorem range409 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b409 (u409 z) :=
  Exact.Interval.mul (Block003.row_sound (25 : Fin 128)) (range405 z hz) (range406 z hz)

theorem range410 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b410 (u410 z) :=
  Exact.Interval.neg (Block003.row_sound (26 : Fin 128)) (range409 z hz)

theorem range411 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b411 (u411 z) :=
  Exact.Interval.add (Block003.row_sound (27 : Fin 128)) (range408 z hz) (range410 z hz)

theorem range412 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b412 (u412 z) :=
  Exact.Interval.mul (Block003.row_sound (28 : Fin 128)) (range403 z hz) (range403 z hz)

theorem range413 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b413 (u413 z) :=
  Exact.Interval.mul (Block003.row_sound (29 : Fin 128)) (range12 z hz) (range405 z hz)

theorem range414 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b414 (u414 z) :=
  Exact.Interval.mul (Block003.row_sound (30 : Fin 128)) (range413 z hz) (range405 z hz)

theorem range415 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b415 (u415 z) :=
  Exact.Interval.add (Block003.row_sound (31 : Fin 128)) (range412 z hz) (range414 z hz)

theorem range416 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b416 (u416 z) :=
  Exact.Interval.mul (Block003.row_sound (32 : Fin 128)) (range415 z hz) (range407 z hz)

theorem range417 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b417 (u417 z) :=
  Exact.Interval.mul (Block003.row_sound (33 : Fin 128)) (range406 z hz) (range406 z hz)

theorem range418 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b418 (u418 z) :=
  Exact.Interval.mul (Block003.row_sound (34 : Fin 128)) (range12 z hz) (range407 z hz)

theorem range419 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b419 (u419 z) :=
  Exact.Interval.mul (Block003.row_sound (35 : Fin 128)) (range418 z hz) (range407 z hz)

theorem range420 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b420 (u420 z) :=
  Exact.Interval.add (Block003.row_sound (36 : Fin 128)) (range417 z hz) (range419 z hz)

theorem range421 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b421 (u421 z) :=
  Exact.Interval.mul (Block003.row_sound (37 : Fin 128)) (range420 z hz) (range405 z hz)

theorem range422 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b422 (u422 z) :=
  Exact.Interval.neg (Block003.row_sound (38 : Fin 128)) (range421 z hz)

theorem range423 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b423 (u423 z) :=
  Exact.Interval.add (Block003.row_sound (39 : Fin 128)) (range416 z hz) (range422 z hz)

theorem range424 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b424 (u424 z) :=
  Exact.Interval.mul (Block003.row_sound (40 : Fin 128)) (range16 z hz) (range411 z hz)

theorem range425 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b425 (u425 z) :=
  Exact.Interval.inv (Block003.row_sound (41 : Fin 128)) (range424 z hz)

theorem range426 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b426 (u426 z) :=
  Exact.Interval.mul (Block003.row_sound (42 : Fin 128)) (range423 z hz) (range425 z hz)

theorem range427 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b427 (u427 z) :=
  Exact.Interval.add (Block003.row_sound (43 : Fin 128)) (range162 z hz) (range426 z hz)

theorem range428 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b428 (u428 z) :=
  Exact.Interval.mul (Block003.row_sound (44 : Fin 128)) (range403 z hz) (range420 z hz)

theorem range429 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b429 (u429 z) :=
  Exact.Interval.mul (Block003.row_sound (45 : Fin 128)) (range406 z hz) (range415 z hz)

theorem range430 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b430 (u430 z) :=
  Exact.Interval.neg (Block003.row_sound (46 : Fin 128)) (range429 z hz)

theorem range431 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b431 (u431 z) :=
  Exact.Interval.add (Block003.row_sound (47 : Fin 128)) (range428 z hz) (range430 z hz)

theorem range432 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b432 (u432 z) :=
  Exact.Interval.mul (Block003.row_sound (48 : Fin 128)) (range343 z hz) (range411 z hz)

theorem range433 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b433 (u433 z) :=
  Exact.Interval.inv (Block003.row_sound (49 : Fin 128)) (range432 z hz)

theorem range434 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b434 (u434 z) :=
  Exact.Interval.mul (Block003.row_sound (50 : Fin 128)) (range431 z hz) (range433 z hz)

theorem range435 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b435 (u435 z) :=
  Exact.Interval.add (Block003.row_sound (51 : Fin 128)) (range163 z hz) (range434 z hz)

theorem range436 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b436 (u436 z) :=
  Exact.Interval.mul (Block003.row_sound (52 : Fin 128)) (range10 z hz) (range305 z hz)

theorem range437 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b437 (u437 z) :=
  Exact.Interval.add (Block003.row_sound (53 : Fin 128)) (range91 z hz) (range436 z hz)

theorem range438 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b438 (u438 z) :=
  Exact.Interval.mul (Block003.row_sound (54 : Fin 128)) (range91 z hz) (range305 z hz)

theorem range439 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b439 (u439 z) :=
  Exact.Interval.add (Block003.row_sound (55 : Fin 128)) (range437 z hz) (range438 z hz)

theorem range440 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b440 (u440 z) :=
  Exact.Interval.add (Block003.row_sound (56 : Fin 128)) (range91 z hz) (range438 z hz)

theorem range441 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b441 (u441 z) :=
  Exact.Interval.add (Block003.row_sound (57 : Fin 128)) (range440 z hz) (range436 z hz)

theorem range442 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b442 (u442 z) :=
  Exact.Interval.mul (Block003.row_sound (58 : Fin 128)) (range100 z hz) (range298 z hz)

theorem range443 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b443 (u443 z) :=
  Exact.Interval.add (Block003.row_sound (59 : Fin 128)) (range91 z hz) (range442 z hz)

theorem range444 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b444 (u444 z) :=
  Exact.Interval.mul (Block003.row_sound (60 : Fin 128)) (range103 z hz) (range302 z hz)

theorem range445 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b445 (u445 z) :=
  Exact.Interval.add (Block003.row_sound (61 : Fin 128)) (range443 z hz) (range444 z hz)

theorem range446 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b446 (u446 z) :=
  Exact.Interval.mul (Block003.row_sound (62 : Fin 128)) (range106 z hz) (range298 z hz)

theorem range447 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b447 (u447 z) :=
  Exact.Interval.add (Block003.row_sound (63 : Fin 128)) (range91 z hz) (range446 z hz)

theorem range448 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b448 (u448 z) :=
  Exact.Interval.mul (Block003.row_sound (64 : Fin 128)) (range100 z hz) (range302 z hz)

theorem range449 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b449 (u449 z) :=
  Exact.Interval.add (Block003.row_sound (65 : Fin 128)) (range447 z hz) (range448 z hz)

theorem range450 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b450 (u450 z) :=
  Exact.Interval.neg (Block003.row_sound (66 : Fin 128)) (range105 z hz)

theorem range451 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b451 (u451 z) :=
  Exact.Interval.add (Block003.row_sound (67 : Fin 128)) (range113 z hz) (range450 z hz)

theorem range452 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b452 (u452 z) :=
  Exact.Interval.neg (Block003.row_sound (68 : Fin 128)) (range110 z hz)

theorem range453 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b453 (u453 z) :=
  Exact.Interval.add (Block003.row_sound (69 : Fin 128)) (range119 z hz) (range452 z hz)

theorem range454 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b454 (u454 z) :=
  Exact.Interval.add (Block003.row_sound (70 : Fin 128)) (range210 z hz) (range450 z hz)

theorem range455 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b455 (u455 z) :=
  Exact.Interval.add (Block003.row_sound (71 : Fin 128)) (range213 z hz) (range452 z hz)

theorem range456 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b456 (u456 z) :=
  Exact.Interval.mul (Block003.row_sound (72 : Fin 128)) (range451 z hz) (range455 z hz)

theorem range457 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b457 (u457 z) :=
  Exact.Interval.mul (Block003.row_sound (73 : Fin 128)) (range453 z hz) (range454 z hz)

theorem range458 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b458 (u458 z) :=
  Exact.Interval.neg (Block003.row_sound (74 : Fin 128)) (range457 z hz)

theorem range459 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b459 (u459 z) :=
  Exact.Interval.add (Block003.row_sound (75 : Fin 128)) (range456 z hz) (range458 z hz)

theorem range460 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b460 (u460 z) :=
  Exact.Interval.mul (Block003.row_sound (76 : Fin 128)) (range451 z hz) (range451 z hz)

theorem range461 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b461 (u461 z) :=
  Exact.Interval.mul (Block003.row_sound (77 : Fin 128)) (range12 z hz) (range453 z hz)

theorem range462 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b462 (u462 z) :=
  Exact.Interval.mul (Block003.row_sound (78 : Fin 128)) (range461 z hz) (range453 z hz)

theorem range463 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b463 (u463 z) :=
  Exact.Interval.add (Block003.row_sound (79 : Fin 128)) (range460 z hz) (range462 z hz)

theorem range464 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b464 (u464 z) :=
  Exact.Interval.mul (Block003.row_sound (80 : Fin 128)) (range463 z hz) (range455 z hz)

theorem range465 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b465 (u465 z) :=
  Exact.Interval.mul (Block003.row_sound (81 : Fin 128)) (range454 z hz) (range454 z hz)

theorem range466 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b466 (u466 z) :=
  Exact.Interval.mul (Block003.row_sound (82 : Fin 128)) (range12 z hz) (range455 z hz)

theorem range467 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b467 (u467 z) :=
  Exact.Interval.mul (Block003.row_sound (83 : Fin 128)) (range466 z hz) (range455 z hz)

theorem range468 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b468 (u468 z) :=
  Exact.Interval.add (Block003.row_sound (84 : Fin 128)) (range465 z hz) (range467 z hz)

theorem range469 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b469 (u469 z) :=
  Exact.Interval.mul (Block003.row_sound (85 : Fin 128)) (range468 z hz) (range453 z hz)

theorem range470 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b470 (u470 z) :=
  Exact.Interval.neg (Block003.row_sound (86 : Fin 128)) (range469 z hz)

theorem range471 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b471 (u471 z) :=
  Exact.Interval.add (Block003.row_sound (87 : Fin 128)) (range464 z hz) (range470 z hz)

theorem range472 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b472 (u472 z) :=
  Exact.Interval.mul (Block003.row_sound (88 : Fin 128)) (range16 z hz) (range459 z hz)

theorem range473 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b473 (u473 z) :=
  Exact.Interval.inv (Block003.row_sound (89 : Fin 128)) (range472 z hz)

theorem range474 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b474 (u474 z) :=
  Exact.Interval.mul (Block003.row_sound (90 : Fin 128)) (range471 z hz) (range473 z hz)

theorem range475 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b475 (u475 z) :=
  Exact.Interval.add (Block003.row_sound (91 : Fin 128)) (range105 z hz) (range474 z hz)

theorem range476 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b476 (u476 z) :=
  Exact.Interval.mul (Block003.row_sound (92 : Fin 128)) (range451 z hz) (range468 z hz)

theorem range477 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b477 (u477 z) :=
  Exact.Interval.mul (Block003.row_sound (93 : Fin 128)) (range454 z hz) (range463 z hz)

theorem range478 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b478 (u478 z) :=
  Exact.Interval.neg (Block003.row_sound (94 : Fin 128)) (range477 z hz)

theorem range479 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b479 (u479 z) :=
  Exact.Interval.add (Block003.row_sound (95 : Fin 128)) (range476 z hz) (range478 z hz)

theorem range480 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b480 (u480 z) :=
  Exact.Interval.mul (Block003.row_sound (96 : Fin 128)) (range343 z hz) (range459 z hz)

theorem range481 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b481 (u481 z) :=
  Exact.Interval.inv (Block003.row_sound (97 : Fin 128)) (range480 z hz)

theorem range482 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b482 (u482 z) :=
  Exact.Interval.mul (Block003.row_sound (98 : Fin 128)) (range479 z hz) (range481 z hz)

theorem range483 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b483 (u483 z) :=
  Exact.Interval.add (Block003.row_sound (99 : Fin 128)) (range110 z hz) (range482 z hz)

theorem range484 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b484 (u484 z) :=
  Exact.Interval.mul (Block003.row_sound (100 : Fin 128)) (range100 z hz) (range296 z hz)

theorem range485 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b485 (u485 z) :=
  Exact.Interval.add (Block003.row_sound (101 : Fin 128)) (range91 z hz) (range484 z hz)

theorem range486 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b486 (u486 z) :=
  Exact.Interval.mul (Block003.row_sound (102 : Fin 128)) (range103 z hz) (range300 z hz)

theorem range487 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b487 (u487 z) :=
  Exact.Interval.add (Block003.row_sound (103 : Fin 128)) (range485 z hz) (range486 z hz)

theorem range488 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b488 (u488 z) :=
  Exact.Interval.mul (Block003.row_sound (104 : Fin 128)) (range106 z hz) (range296 z hz)

theorem range489 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b489 (u489 z) :=
  Exact.Interval.add (Block003.row_sound (105 : Fin 128)) (range91 z hz) (range488 z hz)

theorem range490 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b490 (u490 z) :=
  Exact.Interval.mul (Block003.row_sound (106 : Fin 128)) (range100 z hz) (range300 z hz)

theorem range491 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b491 (u491 z) :=
  Exact.Interval.add (Block003.row_sound (107 : Fin 128)) (range489 z hz) (range490 z hz)

theorem range492 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b492 (u492 z) :=
  Exact.Interval.mul (Block003.row_sound (108 : Fin 128)) (range111 z hz) (range302 z hz)

theorem range493 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b493 (u493 z) :=
  Exact.Interval.add (Block003.row_sound (109 : Fin 128)) (range443 z hz) (range492 z hz)

theorem range494 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b494 (u494 z) :=
  Exact.Interval.mul (Block003.row_sound (110 : Fin 128)) (range106 z hz) (range302 z hz)

theorem range495 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b495 (u495 z) :=
  Exact.Interval.add (Block003.row_sound (111 : Fin 128)) (range447 z hz) (range494 z hz)

theorem range496 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b496 (u496 z) :=
  Exact.Interval.mul (Block003.row_sound (112 : Fin 128)) (range111 z hz) (range300 z hz)

theorem range497 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b497 (u497 z) :=
  Exact.Interval.add (Block003.row_sound (113 : Fin 128)) (range485 z hz) (range496 z hz)

theorem range498 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b498 (u498 z) :=
  Exact.Interval.mul (Block003.row_sound (114 : Fin 128)) (range106 z hz) (range300 z hz)

theorem range499 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b499 (u499 z) :=
  Exact.Interval.add (Block003.row_sound (115 : Fin 128)) (range489 z hz) (range498 z hz)

theorem range500 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b500 (u500 z) :=
  Exact.Interval.neg (Block003.row_sound (116 : Fin 128)) (range132 z hz)

theorem range501 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b501 (u501 z) :=
  Exact.Interval.add (Block003.row_sound (117 : Fin 128)) (range148 z hz) (range500 z hz)

theorem range502 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b502 (u502 z) :=
  Exact.Interval.neg (Block003.row_sound (118 : Fin 128)) (range136 z hz)

theorem range503 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b503 (u503 z) :=
  Exact.Interval.add (Block003.row_sound (119 : Fin 128)) (range152 z hz) (range502 z hz)

theorem range504 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b504 (u504 z) :=
  Exact.Interval.add (Block003.row_sound (120 : Fin 128)) (range195 z hz) (range500 z hz)

theorem range505 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b505 (u505 z) :=
  Exact.Interval.add (Block003.row_sound (121 : Fin 128)) (range200 z hz) (range502 z hz)

theorem range506 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b506 (u506 z) :=
  Exact.Interval.mul (Block003.row_sound (122 : Fin 128)) (range501 z hz) (range505 z hz)

theorem range507 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b507 (u507 z) :=
  Exact.Interval.mul (Block003.row_sound (123 : Fin 128)) (range503 z hz) (range504 z hz)

theorem range508 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b508 (u508 z) :=
  Exact.Interval.neg (Block003.row_sound (124 : Fin 128)) (range507 z hz)

theorem range509 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b509 (u509 z) :=
  Exact.Interval.add (Block003.row_sound (125 : Fin 128)) (range506 z hz) (range508 z hz)

theorem range510 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b510 (u510 z) :=
  Exact.Interval.mul (Block003.row_sound (126 : Fin 128)) (range501 z hz) (range501 z hz)

theorem range511 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b511 (u511 z) :=
  Exact.Interval.mul (Block003.row_sound (127 : Fin 128)) (range12 z hz) (range503 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u512 u513 u514 u515 u516 u517 u518 u519 u520 u521 u522 u523 u524 u525 u526 u527 u528 u529 u530 u531 u532 u533 u534 u535 u536 u537 u538 u539 u540 u541 u542 u543 u544 u545 u546 u547 u548 u549 u550 u551 u552 u553 u554 u555 u556 u557 u558 u559 u560 u561 u562 u563 u564 u565 u566 u567 u568 u569 u570 u571 u572 u573 u574 u575 u576 u577 u578 u579 u580 u581 u582 u583 u584 u585 u586 u587 u588 u589 u590 u591 u592 u593 u594 u595 u596 u597 u598 u599 u600 u601 u602 u603 u604 u605 u606 u607 u608 u609 u610 u611 u612 u613 u614 u615 u616 u617 u618 u619 u620 u621 u622 u623 u624 u625 u626 u627 u628 u629 u630 u631 u632 u633 u634 u635 u636 u637 u638 u639)
open RangeData.Circuit (b100 b103 b105 b106 b113 b114 b12 b120 b132 b136 b138 b139 b144 b148 b152 b156 b16 b160 b189 b195 b196 b201 b214 b215 b305 b343 b443 b448 b485 b490 b494 b498 b501 b503 b504 b505 b509 b510 b511 b512 b513 b514 b515 b516 b517 b518 b519 b520 b521 b522 b523 b524 b525 b526 b527 b528 b529 b530 b531 b532 b533 b534 b535 b536 b537 b538 b539 b540 b541 b542 b543 b544 b545 b546 b547 b548 b549 b550 b551 b552 b553 b554 b555 b556 b557 b558 b559 b560 b561 b562 b563 b564 b565 b566 b567 b568 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b579 b580 b581 b582 b583 b584 b585 b586 b587 b588 b589 b590 b591 b592 b593 b594 b595 b596 b597 b598 b599 b600 b601 b602 b603 b604 b605 b606 b607 b608 b609 b610 b611 b612 b613 b614 b615 b616 b617 b618 b619 b620 b621 b622 b623 b624 b625 b626 b627 b628 b629 b630 b631 b632 b633 b634 b635 b636 b637 b638 b639 b91)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block004

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b511 b503 b512,
  .add b510 b512 b513,
  .mul b513 b505 b514,
  .mul b504 b504 b515,
  .mul b12 b505 b516,
  .mul b516 b505 b517,
  .add b515 b517 b518,
  .mul b518 b503 b519,
  .neg b519 b520,
  .add b514 b520 b521,
  .mul b16 b509 b522,
  .inv b522 b523,
  .mul b521 b523 b524,
  .add b132 b524 b525,
  .mul b501 b518 b526,
  .mul b504 b513 b527,
  .neg b527 b528,
  .add b526 b528 b529,
  .mul b343 b509 b530,
  .inv b530 b531,
  .mul b529 b531 b532,
  .add b136 b532 b533,
  .neg b148 b534,
  .add b132 b534 b535,
  .neg b152 b536,
  .add b144 b536 b537,
  .add b195 b534 b538,
  .add b196 b536 b539,
  .mul b535 b539 b540,
  .mul b537 b538 b541,
  .neg b541 b542,
  .add b540 b542 b543,
  .mul b535 b535 b544,
  .mul b12 b537 b545,
  .mul b545 b537 b546,
  .add b544 b546 b547,
  .mul b547 b539 b548,
  .mul b538 b538 b549,
  .mul b12 b539 b550,
  .mul b550 b539 b551,
  .add b549 b551 b552,
  .mul b552 b537 b553,
  .neg b553 b554,
  .add b548 b554 b555,
  .mul b16 b543 b556,
  .inv b556 b557,
  .mul b555 b557 b558,
  .add b148 b558 b559,
  .mul b535 b552 b560,
  .mul b538 b547 b561,
  .neg b561 b562,
  .add b560 b562 b563,
  .mul b343 b543 b564,
  .inv b564 b565,
  .mul b563 b565 b566,
  .add b152 b566 b567,
  .mul b100 b305 b568,
  .add b91 b568 b569,
  .mul b103 b305 b570,
  .add b569 b570 b571,
  .mul b106 b305 b572,
  .add b91 b572 b573,
  .add b573 b568 b574,
  .add b443 b448 b575,
  .neg b113 b576,
  .add b105 b576 b577,
  .neg b114 b578,
  .add b120 b578 b579,
  .add b214 b576 b580,
  .add b215 b578 b581,
  .mul b577 b581 b582,
  .mul b579 b580 b583,
  .neg b583 b584,
  .add b582 b584 b585,
  .mul b577 b577 b586,
  .mul b12 b579 b587,
  .mul b587 b579 b588,
  .add b586 b588 b589,
  .mul b589 b581 b590,
  .mul b580 b580 b591,
  .mul b12 b581 b592,
  .mul b592 b581 b593,
  .add b591 b593 b594,
  .mul b594 b579 b595,
  .neg b595 b596,
  .add b590 b596 b597,
  .mul b16 b585 b598,
  .inv b598 b599,
  .mul b597 b599 b600,
  .add b113 b600 b601,
  .mul b577 b594 b602,
  .mul b580 b589 b603,
  .neg b603 b604,
  .add b602 b604 b605,
  .mul b343 b585 b606,
  .inv b606 b607,
  .mul b605 b607 b608,
  .add b114 b608 b609,
  .add b485 b490 b610,
  .add b443 b494 b611,
  .add b485 b498 b612,
  .neg b138 b613,
  .add b156 b613 b614,
  .neg b139 b615,
  .add b160 b615 b616,
  .add b189 b613 b617,
  .add b201 b615 b618,
  .mul b614 b618 b619,
  .mul b616 b617 b620,
  .neg b620 b621,
  .add b619 b621 b622,
  .mul b614 b614 b623,
  .mul b12 b616 b624,
  .mul b624 b616 b625,
  .add b623 b625 b626,
  .mul b626 b618 b627,
  .mul b617 b617 b628,
  .mul b12 b618 b629,
  .mul b629 b618 b630,
  .add b628 b630 b631,
  .mul b631 b616 b632,
  .neg b632 b633,
  .add b627 b633 b634,
  .mul b16 b622 b635,
  .inv b635 b636,
  .mul b634 b636 b637,
  .add b138 b637 b638,
  .mul b614 b631 b639]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block004

theorem range512 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b512 (u512 z) :=
  Exact.Interval.mul (Block004.row_sound (0 : Fin 128)) (range511 z hz) (range503 z hz)

theorem range513 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b513 (u513 z) :=
  Exact.Interval.add (Block004.row_sound (1 : Fin 128)) (range510 z hz) (range512 z hz)

theorem range514 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b514 (u514 z) :=
  Exact.Interval.mul (Block004.row_sound (2 : Fin 128)) (range513 z hz) (range505 z hz)

theorem range515 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b515 (u515 z) :=
  Exact.Interval.mul (Block004.row_sound (3 : Fin 128)) (range504 z hz) (range504 z hz)

theorem range516 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b516 (u516 z) :=
  Exact.Interval.mul (Block004.row_sound (4 : Fin 128)) (range12 z hz) (range505 z hz)

theorem range517 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b517 (u517 z) :=
  Exact.Interval.mul (Block004.row_sound (5 : Fin 128)) (range516 z hz) (range505 z hz)

theorem range518 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b518 (u518 z) :=
  Exact.Interval.add (Block004.row_sound (6 : Fin 128)) (range515 z hz) (range517 z hz)

theorem range519 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b519 (u519 z) :=
  Exact.Interval.mul (Block004.row_sound (7 : Fin 128)) (range518 z hz) (range503 z hz)

theorem range520 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b520 (u520 z) :=
  Exact.Interval.neg (Block004.row_sound (8 : Fin 128)) (range519 z hz)

theorem range521 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b521 (u521 z) :=
  Exact.Interval.add (Block004.row_sound (9 : Fin 128)) (range514 z hz) (range520 z hz)

theorem range522 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b522 (u522 z) :=
  Exact.Interval.mul (Block004.row_sound (10 : Fin 128)) (range16 z hz) (range509 z hz)

theorem range523 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b523 (u523 z) :=
  Exact.Interval.inv (Block004.row_sound (11 : Fin 128)) (range522 z hz)

theorem range524 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b524 (u524 z) :=
  Exact.Interval.mul (Block004.row_sound (12 : Fin 128)) (range521 z hz) (range523 z hz)

theorem range525 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b525 (u525 z) :=
  Exact.Interval.add (Block004.row_sound (13 : Fin 128)) (range132 z hz) (range524 z hz)

theorem range526 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b526 (u526 z) :=
  Exact.Interval.mul (Block004.row_sound (14 : Fin 128)) (range501 z hz) (range518 z hz)

theorem range527 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b527 (u527 z) :=
  Exact.Interval.mul (Block004.row_sound (15 : Fin 128)) (range504 z hz) (range513 z hz)

theorem range528 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b528 (u528 z) :=
  Exact.Interval.neg (Block004.row_sound (16 : Fin 128)) (range527 z hz)

theorem range529 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b529 (u529 z) :=
  Exact.Interval.add (Block004.row_sound (17 : Fin 128)) (range526 z hz) (range528 z hz)

theorem range530 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b530 (u530 z) :=
  Exact.Interval.mul (Block004.row_sound (18 : Fin 128)) (range343 z hz) (range509 z hz)

theorem range531 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b531 (u531 z) :=
  Exact.Interval.inv (Block004.row_sound (19 : Fin 128)) (range530 z hz)

theorem range532 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b532 (u532 z) :=
  Exact.Interval.mul (Block004.row_sound (20 : Fin 128)) (range529 z hz) (range531 z hz)

theorem range533 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b533 (u533 z) :=
  Exact.Interval.add (Block004.row_sound (21 : Fin 128)) (range136 z hz) (range532 z hz)

theorem range534 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b534 (u534 z) :=
  Exact.Interval.neg (Block004.row_sound (22 : Fin 128)) (range148 z hz)

theorem range535 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b535 (u535 z) :=
  Exact.Interval.add (Block004.row_sound (23 : Fin 128)) (range132 z hz) (range534 z hz)

theorem range536 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b536 (u536 z) :=
  Exact.Interval.neg (Block004.row_sound (24 : Fin 128)) (range152 z hz)

theorem range537 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b537 (u537 z) :=
  Exact.Interval.add (Block004.row_sound (25 : Fin 128)) (range144 z hz) (range536 z hz)

theorem range538 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b538 (u538 z) :=
  Exact.Interval.add (Block004.row_sound (26 : Fin 128)) (range195 z hz) (range534 z hz)

theorem range539 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b539 (u539 z) :=
  Exact.Interval.add (Block004.row_sound (27 : Fin 128)) (range196 z hz) (range536 z hz)

theorem range540 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b540 (u540 z) :=
  Exact.Interval.mul (Block004.row_sound (28 : Fin 128)) (range535 z hz) (range539 z hz)

theorem range541 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b541 (u541 z) :=
  Exact.Interval.mul (Block004.row_sound (29 : Fin 128)) (range537 z hz) (range538 z hz)

theorem range542 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b542 (u542 z) :=
  Exact.Interval.neg (Block004.row_sound (30 : Fin 128)) (range541 z hz)

theorem range543 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b543 (u543 z) :=
  Exact.Interval.add (Block004.row_sound (31 : Fin 128)) (range540 z hz) (range542 z hz)

theorem range544 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b544 (u544 z) :=
  Exact.Interval.mul (Block004.row_sound (32 : Fin 128)) (range535 z hz) (range535 z hz)

theorem range545 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b545 (u545 z) :=
  Exact.Interval.mul (Block004.row_sound (33 : Fin 128)) (range12 z hz) (range537 z hz)

theorem range546 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b546 (u546 z) :=
  Exact.Interval.mul (Block004.row_sound (34 : Fin 128)) (range545 z hz) (range537 z hz)

theorem range547 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b547 (u547 z) :=
  Exact.Interval.add (Block004.row_sound (35 : Fin 128)) (range544 z hz) (range546 z hz)

theorem range548 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b548 (u548 z) :=
  Exact.Interval.mul (Block004.row_sound (36 : Fin 128)) (range547 z hz) (range539 z hz)

theorem range549 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b549 (u549 z) :=
  Exact.Interval.mul (Block004.row_sound (37 : Fin 128)) (range538 z hz) (range538 z hz)

theorem range550 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b550 (u550 z) :=
  Exact.Interval.mul (Block004.row_sound (38 : Fin 128)) (range12 z hz) (range539 z hz)

theorem range551 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b551 (u551 z) :=
  Exact.Interval.mul (Block004.row_sound (39 : Fin 128)) (range550 z hz) (range539 z hz)

theorem range552 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b552 (u552 z) :=
  Exact.Interval.add (Block004.row_sound (40 : Fin 128)) (range549 z hz) (range551 z hz)

theorem range553 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b553 (u553 z) :=
  Exact.Interval.mul (Block004.row_sound (41 : Fin 128)) (range552 z hz) (range537 z hz)

theorem range554 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b554 (u554 z) :=
  Exact.Interval.neg (Block004.row_sound (42 : Fin 128)) (range553 z hz)

theorem range555 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b555 (u555 z) :=
  Exact.Interval.add (Block004.row_sound (43 : Fin 128)) (range548 z hz) (range554 z hz)

theorem range556 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b556 (u556 z) :=
  Exact.Interval.mul (Block004.row_sound (44 : Fin 128)) (range16 z hz) (range543 z hz)

theorem range557 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b557 (u557 z) :=
  Exact.Interval.inv (Block004.row_sound (45 : Fin 128)) (range556 z hz)

theorem range558 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b558 (u558 z) :=
  Exact.Interval.mul (Block004.row_sound (46 : Fin 128)) (range555 z hz) (range557 z hz)

theorem range559 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b559 (u559 z) :=
  Exact.Interval.add (Block004.row_sound (47 : Fin 128)) (range148 z hz) (range558 z hz)

theorem range560 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b560 (u560 z) :=
  Exact.Interval.mul (Block004.row_sound (48 : Fin 128)) (range535 z hz) (range552 z hz)

theorem range561 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b561 (u561 z) :=
  Exact.Interval.mul (Block004.row_sound (49 : Fin 128)) (range538 z hz) (range547 z hz)

theorem range562 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b562 (u562 z) :=
  Exact.Interval.neg (Block004.row_sound (50 : Fin 128)) (range561 z hz)

theorem range563 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b563 (u563 z) :=
  Exact.Interval.add (Block004.row_sound (51 : Fin 128)) (range560 z hz) (range562 z hz)

theorem range564 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b564 (u564 z) :=
  Exact.Interval.mul (Block004.row_sound (52 : Fin 128)) (range343 z hz) (range543 z hz)

theorem range565 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b565 (u565 z) :=
  Exact.Interval.inv (Block004.row_sound (53 : Fin 128)) (range564 z hz)

theorem range566 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b566 (u566 z) :=
  Exact.Interval.mul (Block004.row_sound (54 : Fin 128)) (range563 z hz) (range565 z hz)

theorem range567 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b567 (u567 z) :=
  Exact.Interval.add (Block004.row_sound (55 : Fin 128)) (range152 z hz) (range566 z hz)

theorem range568 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b568 (u568 z) :=
  Exact.Interval.mul (Block004.row_sound (56 : Fin 128)) (range100 z hz) (range305 z hz)

theorem range569 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b569 (u569 z) :=
  Exact.Interval.add (Block004.row_sound (57 : Fin 128)) (range91 z hz) (range568 z hz)

theorem range570 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b570 (u570 z) :=
  Exact.Interval.mul (Block004.row_sound (58 : Fin 128)) (range103 z hz) (range305 z hz)

theorem range571 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b571 (u571 z) :=
  Exact.Interval.add (Block004.row_sound (59 : Fin 128)) (range569 z hz) (range570 z hz)

theorem range572 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b572 (u572 z) :=
  Exact.Interval.mul (Block004.row_sound (60 : Fin 128)) (range106 z hz) (range305 z hz)

theorem range573 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b573 (u573 z) :=
  Exact.Interval.add (Block004.row_sound (61 : Fin 128)) (range91 z hz) (range572 z hz)

theorem range574 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b574 (u574 z) :=
  Exact.Interval.add (Block004.row_sound (62 : Fin 128)) (range573 z hz) (range568 z hz)

theorem range575 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b575 (u575 z) :=
  Exact.Interval.add (Block004.row_sound (63 : Fin 128)) (range443 z hz) (range448 z hz)

theorem range576 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b576 (u576 z) :=
  Exact.Interval.neg (Block004.row_sound (64 : Fin 128)) (range113 z hz)

theorem range577 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b577 (u577 z) :=
  Exact.Interval.add (Block004.row_sound (65 : Fin 128)) (range105 z hz) (range576 z hz)

theorem range578 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b578 (u578 z) :=
  Exact.Interval.neg (Block004.row_sound (66 : Fin 128)) (range114 z hz)

theorem range579 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b579 (u579 z) :=
  Exact.Interval.add (Block004.row_sound (67 : Fin 128)) (range120 z hz) (range578 z hz)

theorem range580 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b580 (u580 z) :=
  Exact.Interval.add (Block004.row_sound (68 : Fin 128)) (range214 z hz) (range576 z hz)

theorem range581 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b581 (u581 z) :=
  Exact.Interval.add (Block004.row_sound (69 : Fin 128)) (range215 z hz) (range578 z hz)

theorem range582 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b582 (u582 z) :=
  Exact.Interval.mul (Block004.row_sound (70 : Fin 128)) (range577 z hz) (range581 z hz)

theorem range583 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b583 (u583 z) :=
  Exact.Interval.mul (Block004.row_sound (71 : Fin 128)) (range579 z hz) (range580 z hz)

theorem range584 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b584 (u584 z) :=
  Exact.Interval.neg (Block004.row_sound (72 : Fin 128)) (range583 z hz)

theorem range585 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b585 (u585 z) :=
  Exact.Interval.add (Block004.row_sound (73 : Fin 128)) (range582 z hz) (range584 z hz)

theorem range586 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b586 (u586 z) :=
  Exact.Interval.mul (Block004.row_sound (74 : Fin 128)) (range577 z hz) (range577 z hz)

theorem range587 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b587 (u587 z) :=
  Exact.Interval.mul (Block004.row_sound (75 : Fin 128)) (range12 z hz) (range579 z hz)

theorem range588 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b588 (u588 z) :=
  Exact.Interval.mul (Block004.row_sound (76 : Fin 128)) (range587 z hz) (range579 z hz)

theorem range589 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b589 (u589 z) :=
  Exact.Interval.add (Block004.row_sound (77 : Fin 128)) (range586 z hz) (range588 z hz)

theorem range590 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b590 (u590 z) :=
  Exact.Interval.mul (Block004.row_sound (78 : Fin 128)) (range589 z hz) (range581 z hz)

theorem range591 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b591 (u591 z) :=
  Exact.Interval.mul (Block004.row_sound (79 : Fin 128)) (range580 z hz) (range580 z hz)

theorem range592 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b592 (u592 z) :=
  Exact.Interval.mul (Block004.row_sound (80 : Fin 128)) (range12 z hz) (range581 z hz)

theorem range593 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b593 (u593 z) :=
  Exact.Interval.mul (Block004.row_sound (81 : Fin 128)) (range592 z hz) (range581 z hz)

theorem range594 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b594 (u594 z) :=
  Exact.Interval.add (Block004.row_sound (82 : Fin 128)) (range591 z hz) (range593 z hz)

theorem range595 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b595 (u595 z) :=
  Exact.Interval.mul (Block004.row_sound (83 : Fin 128)) (range594 z hz) (range579 z hz)

theorem range596 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b596 (u596 z) :=
  Exact.Interval.neg (Block004.row_sound (84 : Fin 128)) (range595 z hz)

theorem range597 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b597 (u597 z) :=
  Exact.Interval.add (Block004.row_sound (85 : Fin 128)) (range590 z hz) (range596 z hz)

theorem range598 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b598 (u598 z) :=
  Exact.Interval.mul (Block004.row_sound (86 : Fin 128)) (range16 z hz) (range585 z hz)

theorem range599 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b599 (u599 z) :=
  Exact.Interval.inv (Block004.row_sound (87 : Fin 128)) (range598 z hz)

theorem range600 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b600 (u600 z) :=
  Exact.Interval.mul (Block004.row_sound (88 : Fin 128)) (range597 z hz) (range599 z hz)

theorem range601 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b601 (u601 z) :=
  Exact.Interval.add (Block004.row_sound (89 : Fin 128)) (range113 z hz) (range600 z hz)

theorem range602 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b602 (u602 z) :=
  Exact.Interval.mul (Block004.row_sound (90 : Fin 128)) (range577 z hz) (range594 z hz)

theorem range603 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b603 (u603 z) :=
  Exact.Interval.mul (Block004.row_sound (91 : Fin 128)) (range580 z hz) (range589 z hz)

theorem range604 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b604 (u604 z) :=
  Exact.Interval.neg (Block004.row_sound (92 : Fin 128)) (range603 z hz)

theorem range605 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b605 (u605 z) :=
  Exact.Interval.add (Block004.row_sound (93 : Fin 128)) (range602 z hz) (range604 z hz)

theorem range606 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b606 (u606 z) :=
  Exact.Interval.mul (Block004.row_sound (94 : Fin 128)) (range343 z hz) (range585 z hz)

theorem range607 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b607 (u607 z) :=
  Exact.Interval.inv (Block004.row_sound (95 : Fin 128)) (range606 z hz)

theorem range608 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b608 (u608 z) :=
  Exact.Interval.mul (Block004.row_sound (96 : Fin 128)) (range605 z hz) (range607 z hz)

theorem range609 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b609 (u609 z) :=
  Exact.Interval.add (Block004.row_sound (97 : Fin 128)) (range114 z hz) (range608 z hz)

theorem range610 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b610 (u610 z) :=
  Exact.Interval.add (Block004.row_sound (98 : Fin 128)) (range485 z hz) (range490 z hz)

theorem range611 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b611 (u611 z) :=
  Exact.Interval.add (Block004.row_sound (99 : Fin 128)) (range443 z hz) (range494 z hz)

theorem range612 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b612 (u612 z) :=
  Exact.Interval.add (Block004.row_sound (100 : Fin 128)) (range485 z hz) (range498 z hz)

theorem range613 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b613 (u613 z) :=
  Exact.Interval.neg (Block004.row_sound (101 : Fin 128)) (range138 z hz)

theorem range614 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b614 (u614 z) :=
  Exact.Interval.add (Block004.row_sound (102 : Fin 128)) (range156 z hz) (range613 z hz)

theorem range615 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b615 (u615 z) :=
  Exact.Interval.neg (Block004.row_sound (103 : Fin 128)) (range139 z hz)

theorem range616 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b616 (u616 z) :=
  Exact.Interval.add (Block004.row_sound (104 : Fin 128)) (range160 z hz) (range615 z hz)

theorem range617 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b617 (u617 z) :=
  Exact.Interval.add (Block004.row_sound (105 : Fin 128)) (range189 z hz) (range613 z hz)

theorem range618 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b618 (u618 z) :=
  Exact.Interval.add (Block004.row_sound (106 : Fin 128)) (range201 z hz) (range615 z hz)

theorem range619 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b619 (u619 z) :=
  Exact.Interval.mul (Block004.row_sound (107 : Fin 128)) (range614 z hz) (range618 z hz)

theorem range620 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b620 (u620 z) :=
  Exact.Interval.mul (Block004.row_sound (108 : Fin 128)) (range616 z hz) (range617 z hz)

theorem range621 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b621 (u621 z) :=
  Exact.Interval.neg (Block004.row_sound (109 : Fin 128)) (range620 z hz)

theorem range622 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b622 (u622 z) :=
  Exact.Interval.add (Block004.row_sound (110 : Fin 128)) (range619 z hz) (range621 z hz)

theorem range623 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b623 (u623 z) :=
  Exact.Interval.mul (Block004.row_sound (111 : Fin 128)) (range614 z hz) (range614 z hz)

theorem range624 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b624 (u624 z) :=
  Exact.Interval.mul (Block004.row_sound (112 : Fin 128)) (range12 z hz) (range616 z hz)

theorem range625 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b625 (u625 z) :=
  Exact.Interval.mul (Block004.row_sound (113 : Fin 128)) (range624 z hz) (range616 z hz)

theorem range626 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b626 (u626 z) :=
  Exact.Interval.add (Block004.row_sound (114 : Fin 128)) (range623 z hz) (range625 z hz)

theorem range627 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b627 (u627 z) :=
  Exact.Interval.mul (Block004.row_sound (115 : Fin 128)) (range626 z hz) (range618 z hz)

theorem range628 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b628 (u628 z) :=
  Exact.Interval.mul (Block004.row_sound (116 : Fin 128)) (range617 z hz) (range617 z hz)

theorem range629 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b629 (u629 z) :=
  Exact.Interval.mul (Block004.row_sound (117 : Fin 128)) (range12 z hz) (range618 z hz)

theorem range630 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b630 (u630 z) :=
  Exact.Interval.mul (Block004.row_sound (118 : Fin 128)) (range629 z hz) (range618 z hz)

theorem range631 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b631 (u631 z) :=
  Exact.Interval.add (Block004.row_sound (119 : Fin 128)) (range628 z hz) (range630 z hz)

theorem range632 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b632 (u632 z) :=
  Exact.Interval.mul (Block004.row_sound (120 : Fin 128)) (range631 z hz) (range616 z hz)

theorem range633 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b633 (u633 z) :=
  Exact.Interval.neg (Block004.row_sound (121 : Fin 128)) (range632 z hz)

theorem range634 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b634 (u634 z) :=
  Exact.Interval.add (Block004.row_sound (122 : Fin 128)) (range627 z hz) (range633 z hz)

theorem range635 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b635 (u635 z) :=
  Exact.Interval.mul (Block004.row_sound (123 : Fin 128)) (range16 z hz) (range622 z hz)

theorem range636 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b636 (u636 z) :=
  Exact.Interval.inv (Block004.row_sound (124 : Fin 128)) (range635 z hz)

theorem range637 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b637 (u637 z) :=
  Exact.Interval.mul (Block004.row_sound (125 : Fin 128)) (range634 z hz) (range636 z hz)

theorem range638 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b638 (u638 z) :=
  Exact.Interval.add (Block004.row_sound (126 : Fin 128)) (range138 z hz) (range637 z hz)

theorem range639 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b639 (u639 z) :=
  Exact.Interval.mul (Block004.row_sound (127 : Fin 128)) (range614 z hz) (range631 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u640 u641 u642 u643 u644 u645 u646 u647 u648 u649 u650 u651 u652 u653 u654 u655 u656 u657 u658 u659 u660 u661 u662 u663 u664 u665 u666 u667 u668 u669 u670 u671 u672 u673 u674 u675 u676 u677 u678 u679 u680 u681 u682 u683 u684 u685 u686 u687 u688 u689 u690 u691 u692 u693 u694 u695 u696 u697 u698 u699 u700 u701 u702 u703 u704 u705 u706 u707 u708 u709 u710 u711 u712 u713 u714 u715 u716 u717 u718 u719 u720 u721 u722 u723 u724 u725 u726 u727 u728 u729 u730 u731 u732 u733 u734 u735 u736 u737 u738 u739 u740 u741 u742 u743 u744 u745 u746 u747 u748 u749 u750 u751 u752 u753 u754 u755 u756 u757 u758 u759 u760 u761 u762 u763 u764 u765 u766 u767)
open RangeData.Circuit (b10 b100 b111 b12 b124 b139 b141 b147 b151 b156 b159 b16 b160 b161 b166 b169 b172 b175 b176 b177 b181 b185 b204 b207 b305 b307 b310 b312 b343 b568 b569 b617 b622 b626 b639 b640 b641 b642 b643 b644 b645 b646 b647 b648 b649 b650 b651 b652 b653 b654 b655 b656 b657 b658 b659 b660 b661 b662 b663 b664 b665 b666 b667 b668 b669 b670 b671 b672 b673 b674 b675 b676 b677 b678 b679 b680 b681 b682 b683 b684 b685 b686 b687 b688 b689 b690 b691 b692 b693 b694 b695 b696 b697 b698 b699 b700 b701 b702 b703 b704 b705 b706 b707 b708 b709 b710 b711 b712 b713 b714 b715 b716 b717 b718 b719 b720 b721 b722 b723 b724 b725 b726 b727 b728 b729 b730 b731 b732 b733 b734 b735 b736 b737 b738 b739 b740 b741 b742 b743 b744 b745 b746 b747 b748 b749 b750 b751 b752 b753 b754 b755 b756 b757 b758 b759 b760 b761 b762 b763 b764 b765 b766 b767 b91)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block005

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b617 b626 b640,
  .neg b640 b641,
  .add b639 b641 b642,
  .mul b343 b622 b643,
  .inv b643 b644,
  .mul b642 b644 b645,
  .add b139 b645 b646,
  .neg b156 b647,
  .add b124 b647 b648,
  .neg b160 b649,
  .add b141 b649 b650,
  .add b181 b647 b651,
  .add b185 b649 b652,
  .mul b648 b652 b653,
  .mul b650 b651 b654,
  .neg b654 b655,
  .add b653 b655 b656,
  .mul b648 b648 b657,
  .mul b12 b650 b658,
  .mul b658 b650 b659,
  .add b657 b659 b660,
  .mul b660 b652 b661,
  .mul b651 b651 b662,
  .mul b12 b652 b663,
  .mul b663 b652 b664,
  .add b662 b664 b665,
  .mul b665 b650 b666,
  .neg b666 b667,
  .add b661 b667 b668,
  .mul b16 b656 b669,
  .inv b669 b670,
  .mul b668 b670 b671,
  .add b156 b671 b672,
  .mul b648 b665 b673,
  .mul b651 b660 b674,
  .neg b674 b675,
  .add b673 b675 b676,
  .mul b343 b656 b677,
  .inv b677 b678,
  .mul b676 b678 b679,
  .add b160 b679 b680,
  .mul b111 b305 b681,
  .add b569 b681 b682,
  .add b569 b568 b683,
  .neg b172 b684,
  .add b176 b684 b685,
  .neg b175 b686,
  .add b177 b686 b687,
  .add b166 b684 b688,
  .add b169 b686 b689,
  .mul b685 b689 b690,
  .mul b687 b688 b691,
  .neg b691 b692,
  .add b690 b692 b693,
  .mul b685 b685 b694,
  .mul b12 b687 b695,
  .mul b695 b687 b696,
  .add b694 b696 b697,
  .mul b697 b689 b698,
  .mul b688 b688 b699,
  .mul b12 b689 b700,
  .mul b700 b689 b701,
  .add b699 b701 b702,
  .mul b702 b687 b703,
  .neg b703 b704,
  .add b698 b704 b705,
  .mul b16 b693 b706,
  .inv b706 b707,
  .mul b705 b707 b708,
  .add b172 b708 b709,
  .mul b685 b702 b710,
  .mul b688 b697 b711,
  .neg b711 b712,
  .add b710 b712 b713,
  .mul b343 b693 b714,
  .inv b714 b715,
  .mul b713 b715 b716,
  .add b175 b716 b717,
  .mul b10 b307 b718,
  .add b91 b718 b719,
  .add b719 b147 b720,
  .mul b91 b307 b721,
  .add b91 b721 b722,
  .add b722 b151 b723,
  .mul b100 b307 b724,
  .add b91 b724 b725,
  .add b725 b161 b726,
  .add b725 b159 b727,
  .add b181 b684 b728,
  .add b185 b686 b729,
  .add b204 b684 b730,
  .add b207 b686 b731,
  .mul b728 b731 b732,
  .mul b729 b730 b733,
  .neg b733 b734,
  .add b732 b734 b735,
  .mul b728 b728 b736,
  .mul b12 b729 b737,
  .mul b737 b729 b738,
  .add b736 b738 b739,
  .mul b739 b731 b740,
  .mul b730 b730 b741,
  .mul b12 b731 b742,
  .mul b742 b731 b743,
  .add b741 b743 b744,
  .mul b744 b729 b745,
  .neg b745 b746,
  .add b740 b746 b747,
  .mul b16 b735 b748,
  .inv b748 b749,
  .mul b747 b749 b750,
  .add b172 b750 b751,
  .mul b728 b744 b752,
  .mul b730 b739 b753,
  .neg b753 b754,
  .add b752 b754 b755,
  .mul b343 b735 b756,
  .inv b756 b757,
  .mul b755 b757 b758,
  .add b175 b758 b759,
  .mul b10 b310 b760,
  .add b91 b760 b761,
  .mul b91 b312 b762,
  .add b761 b762 b763,
  .mul b91 b310 b764,
  .add b91 b764 b765,
  .mul b10 b312 b766,
  .add b765 b766 b767]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block005

theorem range640 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b640 (u640 z) :=
  Exact.Interval.mul (Block005.row_sound (0 : Fin 128)) (range617 z hz) (range626 z hz)

theorem range641 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b641 (u641 z) :=
  Exact.Interval.neg (Block005.row_sound (1 : Fin 128)) (range640 z hz)

theorem range642 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b642 (u642 z) :=
  Exact.Interval.add (Block005.row_sound (2 : Fin 128)) (range639 z hz) (range641 z hz)

theorem range643 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b643 (u643 z) :=
  Exact.Interval.mul (Block005.row_sound (3 : Fin 128)) (range343 z hz) (range622 z hz)

theorem range644 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b644 (u644 z) :=
  Exact.Interval.inv (Block005.row_sound (4 : Fin 128)) (range643 z hz)

theorem range645 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b645 (u645 z) :=
  Exact.Interval.mul (Block005.row_sound (5 : Fin 128)) (range642 z hz) (range644 z hz)

theorem range646 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b646 (u646 z) :=
  Exact.Interval.add (Block005.row_sound (6 : Fin 128)) (range139 z hz) (range645 z hz)

theorem range647 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b647 (u647 z) :=
  Exact.Interval.neg (Block005.row_sound (7 : Fin 128)) (range156 z hz)

theorem range648 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b648 (u648 z) :=
  Exact.Interval.add (Block005.row_sound (8 : Fin 128)) (range124 z hz) (range647 z hz)

theorem range649 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b649 (u649 z) :=
  Exact.Interval.neg (Block005.row_sound (9 : Fin 128)) (range160 z hz)

theorem range650 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b650 (u650 z) :=
  Exact.Interval.add (Block005.row_sound (10 : Fin 128)) (range141 z hz) (range649 z hz)

theorem range651 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b651 (u651 z) :=
  Exact.Interval.add (Block005.row_sound (11 : Fin 128)) (range181 z hz) (range647 z hz)

theorem range652 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b652 (u652 z) :=
  Exact.Interval.add (Block005.row_sound (12 : Fin 128)) (range185 z hz) (range649 z hz)

theorem range653 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b653 (u653 z) :=
  Exact.Interval.mul (Block005.row_sound (13 : Fin 128)) (range648 z hz) (range652 z hz)

theorem range654 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b654 (u654 z) :=
  Exact.Interval.mul (Block005.row_sound (14 : Fin 128)) (range650 z hz) (range651 z hz)

theorem range655 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b655 (u655 z) :=
  Exact.Interval.neg (Block005.row_sound (15 : Fin 128)) (range654 z hz)

theorem range656 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b656 (u656 z) :=
  Exact.Interval.add (Block005.row_sound (16 : Fin 128)) (range653 z hz) (range655 z hz)

theorem range657 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b657 (u657 z) :=
  Exact.Interval.mul (Block005.row_sound (17 : Fin 128)) (range648 z hz) (range648 z hz)

theorem range658 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b658 (u658 z) :=
  Exact.Interval.mul (Block005.row_sound (18 : Fin 128)) (range12 z hz) (range650 z hz)

theorem range659 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b659 (u659 z) :=
  Exact.Interval.mul (Block005.row_sound (19 : Fin 128)) (range658 z hz) (range650 z hz)

theorem range660 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b660 (u660 z) :=
  Exact.Interval.add (Block005.row_sound (20 : Fin 128)) (range657 z hz) (range659 z hz)

theorem range661 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b661 (u661 z) :=
  Exact.Interval.mul (Block005.row_sound (21 : Fin 128)) (range660 z hz) (range652 z hz)

theorem range662 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b662 (u662 z) :=
  Exact.Interval.mul (Block005.row_sound (22 : Fin 128)) (range651 z hz) (range651 z hz)

theorem range663 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b663 (u663 z) :=
  Exact.Interval.mul (Block005.row_sound (23 : Fin 128)) (range12 z hz) (range652 z hz)

theorem range664 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b664 (u664 z) :=
  Exact.Interval.mul (Block005.row_sound (24 : Fin 128)) (range663 z hz) (range652 z hz)

theorem range665 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b665 (u665 z) :=
  Exact.Interval.add (Block005.row_sound (25 : Fin 128)) (range662 z hz) (range664 z hz)

theorem range666 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b666 (u666 z) :=
  Exact.Interval.mul (Block005.row_sound (26 : Fin 128)) (range665 z hz) (range650 z hz)

theorem range667 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b667 (u667 z) :=
  Exact.Interval.neg (Block005.row_sound (27 : Fin 128)) (range666 z hz)

theorem range668 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b668 (u668 z) :=
  Exact.Interval.add (Block005.row_sound (28 : Fin 128)) (range661 z hz) (range667 z hz)

theorem range669 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b669 (u669 z) :=
  Exact.Interval.mul (Block005.row_sound (29 : Fin 128)) (range16 z hz) (range656 z hz)

theorem range670 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b670 (u670 z) :=
  Exact.Interval.inv (Block005.row_sound (30 : Fin 128)) (range669 z hz)

theorem range671 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b671 (u671 z) :=
  Exact.Interval.mul (Block005.row_sound (31 : Fin 128)) (range668 z hz) (range670 z hz)

theorem range672 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b672 (u672 z) :=
  Exact.Interval.add (Block005.row_sound (32 : Fin 128)) (range156 z hz) (range671 z hz)

theorem range673 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b673 (u673 z) :=
  Exact.Interval.mul (Block005.row_sound (33 : Fin 128)) (range648 z hz) (range665 z hz)

theorem range674 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b674 (u674 z) :=
  Exact.Interval.mul (Block005.row_sound (34 : Fin 128)) (range651 z hz) (range660 z hz)

theorem range675 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b675 (u675 z) :=
  Exact.Interval.neg (Block005.row_sound (35 : Fin 128)) (range674 z hz)

theorem range676 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b676 (u676 z) :=
  Exact.Interval.add (Block005.row_sound (36 : Fin 128)) (range673 z hz) (range675 z hz)

theorem range677 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b677 (u677 z) :=
  Exact.Interval.mul (Block005.row_sound (37 : Fin 128)) (range343 z hz) (range656 z hz)

theorem range678 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b678 (u678 z) :=
  Exact.Interval.inv (Block005.row_sound (38 : Fin 128)) (range677 z hz)

theorem range679 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b679 (u679 z) :=
  Exact.Interval.mul (Block005.row_sound (39 : Fin 128)) (range676 z hz) (range678 z hz)

theorem range680 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b680 (u680 z) :=
  Exact.Interval.add (Block005.row_sound (40 : Fin 128)) (range160 z hz) (range679 z hz)

theorem range681 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b681 (u681 z) :=
  Exact.Interval.mul (Block005.row_sound (41 : Fin 128)) (range111 z hz) (range305 z hz)

theorem range682 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b682 (u682 z) :=
  Exact.Interval.add (Block005.row_sound (42 : Fin 128)) (range569 z hz) (range681 z hz)

theorem range683 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b683 (u683 z) :=
  Exact.Interval.add (Block005.row_sound (43 : Fin 128)) (range569 z hz) (range568 z hz)

theorem range684 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b684 (u684 z) :=
  Exact.Interval.neg (Block005.row_sound (44 : Fin 128)) (range172 z hz)

theorem range685 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b685 (u685 z) :=
  Exact.Interval.add (Block005.row_sound (45 : Fin 128)) (range176 z hz) (range684 z hz)

theorem range686 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b686 (u686 z) :=
  Exact.Interval.neg (Block005.row_sound (46 : Fin 128)) (range175 z hz)

theorem range687 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b687 (u687 z) :=
  Exact.Interval.add (Block005.row_sound (47 : Fin 128)) (range177 z hz) (range686 z hz)

theorem range688 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b688 (u688 z) :=
  Exact.Interval.add (Block005.row_sound (48 : Fin 128)) (range166 z hz) (range684 z hz)

theorem range689 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b689 (u689 z) :=
  Exact.Interval.add (Block005.row_sound (49 : Fin 128)) (range169 z hz) (range686 z hz)

theorem range690 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b690 (u690 z) :=
  Exact.Interval.mul (Block005.row_sound (50 : Fin 128)) (range685 z hz) (range689 z hz)

theorem range691 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b691 (u691 z) :=
  Exact.Interval.mul (Block005.row_sound (51 : Fin 128)) (range687 z hz) (range688 z hz)

theorem range692 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b692 (u692 z) :=
  Exact.Interval.neg (Block005.row_sound (52 : Fin 128)) (range691 z hz)

theorem range693 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b693 (u693 z) :=
  Exact.Interval.add (Block005.row_sound (53 : Fin 128)) (range690 z hz) (range692 z hz)

theorem range694 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b694 (u694 z) :=
  Exact.Interval.mul (Block005.row_sound (54 : Fin 128)) (range685 z hz) (range685 z hz)

theorem range695 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b695 (u695 z) :=
  Exact.Interval.mul (Block005.row_sound (55 : Fin 128)) (range12 z hz) (range687 z hz)

theorem range696 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b696 (u696 z) :=
  Exact.Interval.mul (Block005.row_sound (56 : Fin 128)) (range695 z hz) (range687 z hz)

theorem range697 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b697 (u697 z) :=
  Exact.Interval.add (Block005.row_sound (57 : Fin 128)) (range694 z hz) (range696 z hz)

theorem range698 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b698 (u698 z) :=
  Exact.Interval.mul (Block005.row_sound (58 : Fin 128)) (range697 z hz) (range689 z hz)

theorem range699 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b699 (u699 z) :=
  Exact.Interval.mul (Block005.row_sound (59 : Fin 128)) (range688 z hz) (range688 z hz)

theorem range700 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b700 (u700 z) :=
  Exact.Interval.mul (Block005.row_sound (60 : Fin 128)) (range12 z hz) (range689 z hz)

theorem range701 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b701 (u701 z) :=
  Exact.Interval.mul (Block005.row_sound (61 : Fin 128)) (range700 z hz) (range689 z hz)

theorem range702 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b702 (u702 z) :=
  Exact.Interval.add (Block005.row_sound (62 : Fin 128)) (range699 z hz) (range701 z hz)

theorem range703 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b703 (u703 z) :=
  Exact.Interval.mul (Block005.row_sound (63 : Fin 128)) (range702 z hz) (range687 z hz)

theorem range704 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b704 (u704 z) :=
  Exact.Interval.neg (Block005.row_sound (64 : Fin 128)) (range703 z hz)

theorem range705 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b705 (u705 z) :=
  Exact.Interval.add (Block005.row_sound (65 : Fin 128)) (range698 z hz) (range704 z hz)

theorem range706 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b706 (u706 z) :=
  Exact.Interval.mul (Block005.row_sound (66 : Fin 128)) (range16 z hz) (range693 z hz)

theorem range707 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b707 (u707 z) :=
  Exact.Interval.inv (Block005.row_sound (67 : Fin 128)) (range706 z hz)

theorem range708 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b708 (u708 z) :=
  Exact.Interval.mul (Block005.row_sound (68 : Fin 128)) (range705 z hz) (range707 z hz)

theorem range709 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b709 (u709 z) :=
  Exact.Interval.add (Block005.row_sound (69 : Fin 128)) (range172 z hz) (range708 z hz)

theorem range710 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b710 (u710 z) :=
  Exact.Interval.mul (Block005.row_sound (70 : Fin 128)) (range685 z hz) (range702 z hz)

theorem range711 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b711 (u711 z) :=
  Exact.Interval.mul (Block005.row_sound (71 : Fin 128)) (range688 z hz) (range697 z hz)

theorem range712 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b712 (u712 z) :=
  Exact.Interval.neg (Block005.row_sound (72 : Fin 128)) (range711 z hz)

theorem range713 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b713 (u713 z) :=
  Exact.Interval.add (Block005.row_sound (73 : Fin 128)) (range710 z hz) (range712 z hz)

theorem range714 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b714 (u714 z) :=
  Exact.Interval.mul (Block005.row_sound (74 : Fin 128)) (range343 z hz) (range693 z hz)

theorem range715 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b715 (u715 z) :=
  Exact.Interval.inv (Block005.row_sound (75 : Fin 128)) (range714 z hz)

theorem range716 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b716 (u716 z) :=
  Exact.Interval.mul (Block005.row_sound (76 : Fin 128)) (range713 z hz) (range715 z hz)

theorem range717 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b717 (u717 z) :=
  Exact.Interval.add (Block005.row_sound (77 : Fin 128)) (range175 z hz) (range716 z hz)

theorem range718 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b718 (u718 z) :=
  Exact.Interval.mul (Block005.row_sound (78 : Fin 128)) (range10 z hz) (range307 z hz)

theorem range719 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b719 (u719 z) :=
  Exact.Interval.add (Block005.row_sound (79 : Fin 128)) (range91 z hz) (range718 z hz)

theorem range720 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b720 (u720 z) :=
  Exact.Interval.add (Block005.row_sound (80 : Fin 128)) (range719 z hz) (range147 z hz)

theorem range721 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b721 (u721 z) :=
  Exact.Interval.mul (Block005.row_sound (81 : Fin 128)) (range91 z hz) (range307 z hz)

theorem range722 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b722 (u722 z) :=
  Exact.Interval.add (Block005.row_sound (82 : Fin 128)) (range91 z hz) (range721 z hz)

theorem range723 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b723 (u723 z) :=
  Exact.Interval.add (Block005.row_sound (83 : Fin 128)) (range722 z hz) (range151 z hz)

theorem range724 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b724 (u724 z) :=
  Exact.Interval.mul (Block005.row_sound (84 : Fin 128)) (range100 z hz) (range307 z hz)

theorem range725 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b725 (u725 z) :=
  Exact.Interval.add (Block005.row_sound (85 : Fin 128)) (range91 z hz) (range724 z hz)

theorem range726 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b726 (u726 z) :=
  Exact.Interval.add (Block005.row_sound (86 : Fin 128)) (range725 z hz) (range161 z hz)

theorem range727 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b727 (u727 z) :=
  Exact.Interval.add (Block005.row_sound (87 : Fin 128)) (range725 z hz) (range159 z hz)

theorem range728 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b728 (u728 z) :=
  Exact.Interval.add (Block005.row_sound (88 : Fin 128)) (range181 z hz) (range684 z hz)

theorem range729 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b729 (u729 z) :=
  Exact.Interval.add (Block005.row_sound (89 : Fin 128)) (range185 z hz) (range686 z hz)

theorem range730 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b730 (u730 z) :=
  Exact.Interval.add (Block005.row_sound (90 : Fin 128)) (range204 z hz) (range684 z hz)

theorem range731 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b731 (u731 z) :=
  Exact.Interval.add (Block005.row_sound (91 : Fin 128)) (range207 z hz) (range686 z hz)

theorem range732 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b732 (u732 z) :=
  Exact.Interval.mul (Block005.row_sound (92 : Fin 128)) (range728 z hz) (range731 z hz)

theorem range733 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b733 (u733 z) :=
  Exact.Interval.mul (Block005.row_sound (93 : Fin 128)) (range729 z hz) (range730 z hz)

theorem range734 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b734 (u734 z) :=
  Exact.Interval.neg (Block005.row_sound (94 : Fin 128)) (range733 z hz)

theorem range735 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b735 (u735 z) :=
  Exact.Interval.add (Block005.row_sound (95 : Fin 128)) (range732 z hz) (range734 z hz)

theorem range736 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b736 (u736 z) :=
  Exact.Interval.mul (Block005.row_sound (96 : Fin 128)) (range728 z hz) (range728 z hz)

theorem range737 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b737 (u737 z) :=
  Exact.Interval.mul (Block005.row_sound (97 : Fin 128)) (range12 z hz) (range729 z hz)

theorem range738 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b738 (u738 z) :=
  Exact.Interval.mul (Block005.row_sound (98 : Fin 128)) (range737 z hz) (range729 z hz)

theorem range739 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b739 (u739 z) :=
  Exact.Interval.add (Block005.row_sound (99 : Fin 128)) (range736 z hz) (range738 z hz)

theorem range740 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b740 (u740 z) :=
  Exact.Interval.mul (Block005.row_sound (100 : Fin 128)) (range739 z hz) (range731 z hz)

theorem range741 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b741 (u741 z) :=
  Exact.Interval.mul (Block005.row_sound (101 : Fin 128)) (range730 z hz) (range730 z hz)

theorem range742 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b742 (u742 z) :=
  Exact.Interval.mul (Block005.row_sound (102 : Fin 128)) (range12 z hz) (range731 z hz)

theorem range743 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b743 (u743 z) :=
  Exact.Interval.mul (Block005.row_sound (103 : Fin 128)) (range742 z hz) (range731 z hz)

theorem range744 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b744 (u744 z) :=
  Exact.Interval.add (Block005.row_sound (104 : Fin 128)) (range741 z hz) (range743 z hz)

theorem range745 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b745 (u745 z) :=
  Exact.Interval.mul (Block005.row_sound (105 : Fin 128)) (range744 z hz) (range729 z hz)

theorem range746 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b746 (u746 z) :=
  Exact.Interval.neg (Block005.row_sound (106 : Fin 128)) (range745 z hz)

theorem range747 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b747 (u747 z) :=
  Exact.Interval.add (Block005.row_sound (107 : Fin 128)) (range740 z hz) (range746 z hz)

theorem range748 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b748 (u748 z) :=
  Exact.Interval.mul (Block005.row_sound (108 : Fin 128)) (range16 z hz) (range735 z hz)

theorem range749 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b749 (u749 z) :=
  Exact.Interval.inv (Block005.row_sound (109 : Fin 128)) (range748 z hz)

theorem range750 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b750 (u750 z) :=
  Exact.Interval.mul (Block005.row_sound (110 : Fin 128)) (range747 z hz) (range749 z hz)

theorem range751 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b751 (u751 z) :=
  Exact.Interval.add (Block005.row_sound (111 : Fin 128)) (range172 z hz) (range750 z hz)

theorem range752 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b752 (u752 z) :=
  Exact.Interval.mul (Block005.row_sound (112 : Fin 128)) (range728 z hz) (range744 z hz)

theorem range753 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b753 (u753 z) :=
  Exact.Interval.mul (Block005.row_sound (113 : Fin 128)) (range730 z hz) (range739 z hz)

theorem range754 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b754 (u754 z) :=
  Exact.Interval.neg (Block005.row_sound (114 : Fin 128)) (range753 z hz)

theorem range755 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b755 (u755 z) :=
  Exact.Interval.add (Block005.row_sound (115 : Fin 128)) (range752 z hz) (range754 z hz)

theorem range756 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b756 (u756 z) :=
  Exact.Interval.mul (Block005.row_sound (116 : Fin 128)) (range343 z hz) (range735 z hz)

theorem range757 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b757 (u757 z) :=
  Exact.Interval.inv (Block005.row_sound (117 : Fin 128)) (range756 z hz)

theorem range758 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b758 (u758 z) :=
  Exact.Interval.mul (Block005.row_sound (118 : Fin 128)) (range755 z hz) (range757 z hz)

theorem range759 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b759 (u759 z) :=
  Exact.Interval.add (Block005.row_sound (119 : Fin 128)) (range175 z hz) (range758 z hz)

theorem range760 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b760 (u760 z) :=
  Exact.Interval.mul (Block005.row_sound (120 : Fin 128)) (range10 z hz) (range310 z hz)

theorem range761 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b761 (u761 z) :=
  Exact.Interval.add (Block005.row_sound (121 : Fin 128)) (range91 z hz) (range760 z hz)

theorem range762 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b762 (u762 z) :=
  Exact.Interval.mul (Block005.row_sound (122 : Fin 128)) (range91 z hz) (range312 z hz)

theorem range763 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b763 (u763 z) :=
  Exact.Interval.add (Block005.row_sound (123 : Fin 128)) (range761 z hz) (range762 z hz)

theorem range764 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b764 (u764 z) :=
  Exact.Interval.mul (Block005.row_sound (124 : Fin 128)) (range91 z hz) (range310 z hz)

theorem range765 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b765 (u765 z) :=
  Exact.Interval.add (Block005.row_sound (125 : Fin 128)) (range91 z hz) (range764 z hz)

theorem range766 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b766 (u766 z) :=
  Exact.Interval.mul (Block005.row_sound (126 : Fin 128)) (range10 z hz) (range312 z hz)

theorem range767 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b767 (u767 z) :=
  Exact.Interval.add (Block005.row_sound (127 : Fin 128)) (range765 z hz) (range766 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u768 u769 u770 u771 u772 u773 u774 u775 u776 u777 u778 u779 u780 u781 u782 u783 u784 u785 u786 u787 u788 u789 u790 u791 u792 u793 u794 u795 u796 u797 u798 u799 u800 u801 u802 u803 u804 u805 u806 u807 u808 u809 u810 u811 u812 u813 u814 u815 u816 u817 u818 u819 u820 u821 u822 u823 u824 u825 u826 u827 u828 u829 u830 u831 u832 u833 u834 u835 u836 u837 u838 u839 u840 u841 u842 u843 u844 u845 u846 u847 u848 u849 u850 u851 u852 u853 u854 u855 u856 u857 u858 u859 u860 u861 u862 u863 u864 u865 u866 u867 u868 u869 u870 u871 u872 u873 u874 u875 u876 u877 u878 u879 u880 u881 u882 u883 u884 u885 u886 u887 u888 u889 u890 u891 u892 u893 u894 u895)
open RangeData.Circuit (b100 b103 b106 b12 b155 b159 b16 b166 b169 b172 b175 b176 b177 b181 b189 b193 b195 b198 b200 b201 b204 b207 b210 b213 b214 b215 b307 b310 b312 b343 b684 b686 b725 b768 b769 b770 b771 b772 b773 b774 b775 b776 b777 b778 b779 b780 b781 b782 b783 b784 b785 b786 b787 b788 b789 b790 b791 b792 b793 b794 b795 b796 b797 b798 b799 b800 b801 b802 b803 b804 b805 b806 b807 b808 b809 b810 b811 b812 b813 b814 b815 b816 b817 b818 b819 b820 b821 b822 b823 b824 b825 b826 b827 b828 b829 b830 b831 b832 b833 b834 b835 b836 b837 b838 b839 b840 b841 b842 b843 b844 b845 b846 b847 b848 b849 b850 b851 b852 b853 b854 b855 b856 b857 b858 b859 b860 b861 b862 b863 b864 b865 b866 b867 b868 b869 b870 b871 b872 b873 b874 b875 b876 b877 b878 b879 b880 b881 b882 b883 b884 b885 b886 b887 b888 b889 b890 b891 b892 b893 b894 b895 b91)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block006

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b214 b684 b768,
  .add b215 b686 b769,
  .add b189 b684 b770,
  .add b201 b686 b771,
  .mul b768 b771 b772,
  .mul b769 b770 b773,
  .neg b773 b774,
  .add b772 b774 b775,
  .mul b768 b768 b776,
  .mul b12 b769 b777,
  .mul b777 b769 b778,
  .add b776 b778 b779,
  .mul b779 b771 b780,
  .mul b770 b770 b781,
  .mul b12 b771 b782,
  .mul b782 b771 b783,
  .add b781 b783 b784,
  .mul b784 b769 b785,
  .neg b785 b786,
  .add b780 b786 b787,
  .mul b16 b775 b788,
  .inv b788 b789,
  .mul b787 b789 b790,
  .add b172 b790 b791,
  .mul b768 b784 b792,
  .mul b770 b779 b793,
  .neg b793 b794,
  .add b792 b794 b795,
  .mul b343 b775 b796,
  .inv b796 b797,
  .mul b795 b797 b798,
  .add b175 b798 b799,
  .add b725 b155 b800,
  .mul b106 b307 b801,
  .add b91 b801 b802,
  .add b802 b159 b803,
  .neg b176 b804,
  .add b204 b804 b805,
  .neg b177 b806,
  .add b207 b806 b807,
  .add b181 b804 b808,
  .add b198 b806 b809,
  .mul b805 b809 b810,
  .mul b807 b808 b811,
  .neg b811 b812,
  .add b810 b812 b813,
  .mul b805 b805 b814,
  .mul b12 b807 b815,
  .mul b815 b807 b816,
  .add b814 b816 b817,
  .mul b817 b809 b818,
  .mul b808 b808 b819,
  .mul b12 b809 b820,
  .mul b820 b809 b821,
  .add b819 b821 b822,
  .mul b822 b807 b823,
  .neg b823 b824,
  .add b818 b824 b825,
  .mul b16 b813 b826,
  .inv b826 b827,
  .mul b825 b827 b828,
  .add b176 b828 b829,
  .mul b805 b822 b830,
  .mul b808 b817 b831,
  .neg b831 b832,
  .add b830 b832 b833,
  .mul b343 b813 b834,
  .inv b834 b835,
  .mul b833 b835 b836,
  .add b177 b836 b837,
  .mul b100 b310 b838,
  .add b91 b838 b839,
  .mul b103 b312 b840,
  .add b839 b840 b841,
  .mul b106 b310 b842,
  .add b91 b842 b843,
  .mul b100 b312 b844,
  .add b843 b844 b845,
  .add b189 b804 b846,
  .add b193 b806 b847,
  .add b210 b804 b848,
  .add b213 b806 b849,
  .mul b846 b849 b850,
  .mul b847 b848 b851,
  .neg b851 b852,
  .add b850 b852 b853,
  .mul b846 b846 b854,
  .mul b12 b847 b855,
  .mul b855 b847 b856,
  .add b854 b856 b857,
  .mul b857 b849 b858,
  .mul b848 b848 b859,
  .mul b12 b849 b860,
  .mul b860 b849 b861,
  .add b859 b861 b862,
  .mul b862 b847 b863,
  .neg b863 b864,
  .add b858 b864 b865,
  .mul b16 b853 b866,
  .inv b866 b867,
  .mul b865 b867 b868,
  .add b176 b868 b869,
  .mul b846 b862 b870,
  .mul b848 b857 b871,
  .neg b871 b872,
  .add b870 b872 b873,
  .mul b343 b853 b874,
  .inv b874 b875,
  .mul b873 b875 b876,
  .add b177 b876 b877,
  .neg b166 b878,
  .add b210 b878 b879,
  .neg b169 b880,
  .add b213 b880 b881,
  .add b195 b878 b882,
  .add b200 b880 b883,
  .mul b879 b883 b884,
  .mul b881 b882 b885,
  .neg b885 b886,
  .add b884 b886 b887,
  .mul b879 b879 b888,
  .mul b12 b881 b889,
  .mul b889 b881 b890,
  .add b888 b890 b891,
  .mul b891 b883 b892,
  .mul b882 b882 b893,
  .mul b12 b883 b894,
  .mul b894 b883 b895]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block006

theorem range768 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b768 (u768 z) :=
  Exact.Interval.add (Block006.row_sound (0 : Fin 128)) (range214 z hz) (range684 z hz)

theorem range769 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b769 (u769 z) :=
  Exact.Interval.add (Block006.row_sound (1 : Fin 128)) (range215 z hz) (range686 z hz)

theorem range770 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b770 (u770 z) :=
  Exact.Interval.add (Block006.row_sound (2 : Fin 128)) (range189 z hz) (range684 z hz)

theorem range771 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b771 (u771 z) :=
  Exact.Interval.add (Block006.row_sound (3 : Fin 128)) (range201 z hz) (range686 z hz)

theorem range772 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b772 (u772 z) :=
  Exact.Interval.mul (Block006.row_sound (4 : Fin 128)) (range768 z hz) (range771 z hz)

theorem range773 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b773 (u773 z) :=
  Exact.Interval.mul (Block006.row_sound (5 : Fin 128)) (range769 z hz) (range770 z hz)

theorem range774 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b774 (u774 z) :=
  Exact.Interval.neg (Block006.row_sound (6 : Fin 128)) (range773 z hz)

theorem range775 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b775 (u775 z) :=
  Exact.Interval.add (Block006.row_sound (7 : Fin 128)) (range772 z hz) (range774 z hz)

theorem range776 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b776 (u776 z) :=
  Exact.Interval.mul (Block006.row_sound (8 : Fin 128)) (range768 z hz) (range768 z hz)

theorem range777 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b777 (u777 z) :=
  Exact.Interval.mul (Block006.row_sound (9 : Fin 128)) (range12 z hz) (range769 z hz)

theorem range778 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b778 (u778 z) :=
  Exact.Interval.mul (Block006.row_sound (10 : Fin 128)) (range777 z hz) (range769 z hz)

theorem range779 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b779 (u779 z) :=
  Exact.Interval.add (Block006.row_sound (11 : Fin 128)) (range776 z hz) (range778 z hz)

theorem range780 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b780 (u780 z) :=
  Exact.Interval.mul (Block006.row_sound (12 : Fin 128)) (range779 z hz) (range771 z hz)

theorem range781 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b781 (u781 z) :=
  Exact.Interval.mul (Block006.row_sound (13 : Fin 128)) (range770 z hz) (range770 z hz)

theorem range782 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b782 (u782 z) :=
  Exact.Interval.mul (Block006.row_sound (14 : Fin 128)) (range12 z hz) (range771 z hz)

theorem range783 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b783 (u783 z) :=
  Exact.Interval.mul (Block006.row_sound (15 : Fin 128)) (range782 z hz) (range771 z hz)

theorem range784 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b784 (u784 z) :=
  Exact.Interval.add (Block006.row_sound (16 : Fin 128)) (range781 z hz) (range783 z hz)

theorem range785 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b785 (u785 z) :=
  Exact.Interval.mul (Block006.row_sound (17 : Fin 128)) (range784 z hz) (range769 z hz)

theorem range786 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b786 (u786 z) :=
  Exact.Interval.neg (Block006.row_sound (18 : Fin 128)) (range785 z hz)

theorem range787 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b787 (u787 z) :=
  Exact.Interval.add (Block006.row_sound (19 : Fin 128)) (range780 z hz) (range786 z hz)

theorem range788 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b788 (u788 z) :=
  Exact.Interval.mul (Block006.row_sound (20 : Fin 128)) (range16 z hz) (range775 z hz)

theorem range789 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b789 (u789 z) :=
  Exact.Interval.inv (Block006.row_sound (21 : Fin 128)) (range788 z hz)

theorem range790 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b790 (u790 z) :=
  Exact.Interval.mul (Block006.row_sound (22 : Fin 128)) (range787 z hz) (range789 z hz)

theorem range791 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b791 (u791 z) :=
  Exact.Interval.add (Block006.row_sound (23 : Fin 128)) (range172 z hz) (range790 z hz)

theorem range792 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b792 (u792 z) :=
  Exact.Interval.mul (Block006.row_sound (24 : Fin 128)) (range768 z hz) (range784 z hz)

theorem range793 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b793 (u793 z) :=
  Exact.Interval.mul (Block006.row_sound (25 : Fin 128)) (range770 z hz) (range779 z hz)

theorem range794 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b794 (u794 z) :=
  Exact.Interval.neg (Block006.row_sound (26 : Fin 128)) (range793 z hz)

theorem range795 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b795 (u795 z) :=
  Exact.Interval.add (Block006.row_sound (27 : Fin 128)) (range792 z hz) (range794 z hz)

theorem range796 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b796 (u796 z) :=
  Exact.Interval.mul (Block006.row_sound (28 : Fin 128)) (range343 z hz) (range775 z hz)

theorem range797 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b797 (u797 z) :=
  Exact.Interval.inv (Block006.row_sound (29 : Fin 128)) (range796 z hz)

theorem range798 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b798 (u798 z) :=
  Exact.Interval.mul (Block006.row_sound (30 : Fin 128)) (range795 z hz) (range797 z hz)

theorem range799 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b799 (u799 z) :=
  Exact.Interval.add (Block006.row_sound (31 : Fin 128)) (range175 z hz) (range798 z hz)

theorem range800 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b800 (u800 z) :=
  Exact.Interval.add (Block006.row_sound (32 : Fin 128)) (range725 z hz) (range155 z hz)

theorem range801 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b801 (u801 z) :=
  Exact.Interval.mul (Block006.row_sound (33 : Fin 128)) (range106 z hz) (range307 z hz)

theorem range802 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b802 (u802 z) :=
  Exact.Interval.add (Block006.row_sound (34 : Fin 128)) (range91 z hz) (range801 z hz)

theorem range803 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b803 (u803 z) :=
  Exact.Interval.add (Block006.row_sound (35 : Fin 128)) (range802 z hz) (range159 z hz)

theorem range804 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b804 (u804 z) :=
  Exact.Interval.neg (Block006.row_sound (36 : Fin 128)) (range176 z hz)

theorem range805 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b805 (u805 z) :=
  Exact.Interval.add (Block006.row_sound (37 : Fin 128)) (range204 z hz) (range804 z hz)

theorem range806 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b806 (u806 z) :=
  Exact.Interval.neg (Block006.row_sound (38 : Fin 128)) (range177 z hz)

theorem range807 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b807 (u807 z) :=
  Exact.Interval.add (Block006.row_sound (39 : Fin 128)) (range207 z hz) (range806 z hz)

theorem range808 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b808 (u808 z) :=
  Exact.Interval.add (Block006.row_sound (40 : Fin 128)) (range181 z hz) (range804 z hz)

theorem range809 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b809 (u809 z) :=
  Exact.Interval.add (Block006.row_sound (41 : Fin 128)) (range198 z hz) (range806 z hz)

theorem range810 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b810 (u810 z) :=
  Exact.Interval.mul (Block006.row_sound (42 : Fin 128)) (range805 z hz) (range809 z hz)

theorem range811 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b811 (u811 z) :=
  Exact.Interval.mul (Block006.row_sound (43 : Fin 128)) (range807 z hz) (range808 z hz)

theorem range812 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b812 (u812 z) :=
  Exact.Interval.neg (Block006.row_sound (44 : Fin 128)) (range811 z hz)

theorem range813 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b813 (u813 z) :=
  Exact.Interval.add (Block006.row_sound (45 : Fin 128)) (range810 z hz) (range812 z hz)

theorem range814 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b814 (u814 z) :=
  Exact.Interval.mul (Block006.row_sound (46 : Fin 128)) (range805 z hz) (range805 z hz)

theorem range815 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b815 (u815 z) :=
  Exact.Interval.mul (Block006.row_sound (47 : Fin 128)) (range12 z hz) (range807 z hz)

theorem range816 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b816 (u816 z) :=
  Exact.Interval.mul (Block006.row_sound (48 : Fin 128)) (range815 z hz) (range807 z hz)

theorem range817 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b817 (u817 z) :=
  Exact.Interval.add (Block006.row_sound (49 : Fin 128)) (range814 z hz) (range816 z hz)

theorem range818 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b818 (u818 z) :=
  Exact.Interval.mul (Block006.row_sound (50 : Fin 128)) (range817 z hz) (range809 z hz)

theorem range819 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b819 (u819 z) :=
  Exact.Interval.mul (Block006.row_sound (51 : Fin 128)) (range808 z hz) (range808 z hz)

theorem range820 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b820 (u820 z) :=
  Exact.Interval.mul (Block006.row_sound (52 : Fin 128)) (range12 z hz) (range809 z hz)

theorem range821 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b821 (u821 z) :=
  Exact.Interval.mul (Block006.row_sound (53 : Fin 128)) (range820 z hz) (range809 z hz)

theorem range822 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b822 (u822 z) :=
  Exact.Interval.add (Block006.row_sound (54 : Fin 128)) (range819 z hz) (range821 z hz)

theorem range823 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b823 (u823 z) :=
  Exact.Interval.mul (Block006.row_sound (55 : Fin 128)) (range822 z hz) (range807 z hz)

theorem range824 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b824 (u824 z) :=
  Exact.Interval.neg (Block006.row_sound (56 : Fin 128)) (range823 z hz)

theorem range825 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b825 (u825 z) :=
  Exact.Interval.add (Block006.row_sound (57 : Fin 128)) (range818 z hz) (range824 z hz)

theorem range826 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b826 (u826 z) :=
  Exact.Interval.mul (Block006.row_sound (58 : Fin 128)) (range16 z hz) (range813 z hz)

theorem range827 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b827 (u827 z) :=
  Exact.Interval.inv (Block006.row_sound (59 : Fin 128)) (range826 z hz)

theorem range828 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b828 (u828 z) :=
  Exact.Interval.mul (Block006.row_sound (60 : Fin 128)) (range825 z hz) (range827 z hz)

theorem range829 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b829 (u829 z) :=
  Exact.Interval.add (Block006.row_sound (61 : Fin 128)) (range176 z hz) (range828 z hz)

theorem range830 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b830 (u830 z) :=
  Exact.Interval.mul (Block006.row_sound (62 : Fin 128)) (range805 z hz) (range822 z hz)

theorem range831 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b831 (u831 z) :=
  Exact.Interval.mul (Block006.row_sound (63 : Fin 128)) (range808 z hz) (range817 z hz)

theorem range832 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b832 (u832 z) :=
  Exact.Interval.neg (Block006.row_sound (64 : Fin 128)) (range831 z hz)

theorem range833 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b833 (u833 z) :=
  Exact.Interval.add (Block006.row_sound (65 : Fin 128)) (range830 z hz) (range832 z hz)

theorem range834 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b834 (u834 z) :=
  Exact.Interval.mul (Block006.row_sound (66 : Fin 128)) (range343 z hz) (range813 z hz)

theorem range835 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b835 (u835 z) :=
  Exact.Interval.inv (Block006.row_sound (67 : Fin 128)) (range834 z hz)

theorem range836 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b836 (u836 z) :=
  Exact.Interval.mul (Block006.row_sound (68 : Fin 128)) (range833 z hz) (range835 z hz)

theorem range837 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b837 (u837 z) :=
  Exact.Interval.add (Block006.row_sound (69 : Fin 128)) (range177 z hz) (range836 z hz)

theorem range838 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b838 (u838 z) :=
  Exact.Interval.mul (Block006.row_sound (70 : Fin 128)) (range100 z hz) (range310 z hz)

theorem range839 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b839 (u839 z) :=
  Exact.Interval.add (Block006.row_sound (71 : Fin 128)) (range91 z hz) (range838 z hz)

theorem range840 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b840 (u840 z) :=
  Exact.Interval.mul (Block006.row_sound (72 : Fin 128)) (range103 z hz) (range312 z hz)

theorem range841 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b841 (u841 z) :=
  Exact.Interval.add (Block006.row_sound (73 : Fin 128)) (range839 z hz) (range840 z hz)

theorem range842 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b842 (u842 z) :=
  Exact.Interval.mul (Block006.row_sound (74 : Fin 128)) (range106 z hz) (range310 z hz)

theorem range843 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b843 (u843 z) :=
  Exact.Interval.add (Block006.row_sound (75 : Fin 128)) (range91 z hz) (range842 z hz)

theorem range844 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b844 (u844 z) :=
  Exact.Interval.mul (Block006.row_sound (76 : Fin 128)) (range100 z hz) (range312 z hz)

theorem range845 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b845 (u845 z) :=
  Exact.Interval.add (Block006.row_sound (77 : Fin 128)) (range843 z hz) (range844 z hz)

theorem range846 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b846 (u846 z) :=
  Exact.Interval.add (Block006.row_sound (78 : Fin 128)) (range189 z hz) (range804 z hz)

theorem range847 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b847 (u847 z) :=
  Exact.Interval.add (Block006.row_sound (79 : Fin 128)) (range193 z hz) (range806 z hz)

theorem range848 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b848 (u848 z) :=
  Exact.Interval.add (Block006.row_sound (80 : Fin 128)) (range210 z hz) (range804 z hz)

theorem range849 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b849 (u849 z) :=
  Exact.Interval.add (Block006.row_sound (81 : Fin 128)) (range213 z hz) (range806 z hz)

theorem range850 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b850 (u850 z) :=
  Exact.Interval.mul (Block006.row_sound (82 : Fin 128)) (range846 z hz) (range849 z hz)

theorem range851 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b851 (u851 z) :=
  Exact.Interval.mul (Block006.row_sound (83 : Fin 128)) (range847 z hz) (range848 z hz)

theorem range852 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b852 (u852 z) :=
  Exact.Interval.neg (Block006.row_sound (84 : Fin 128)) (range851 z hz)

theorem range853 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b853 (u853 z) :=
  Exact.Interval.add (Block006.row_sound (85 : Fin 128)) (range850 z hz) (range852 z hz)

theorem range854 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b854 (u854 z) :=
  Exact.Interval.mul (Block006.row_sound (86 : Fin 128)) (range846 z hz) (range846 z hz)

theorem range855 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b855 (u855 z) :=
  Exact.Interval.mul (Block006.row_sound (87 : Fin 128)) (range12 z hz) (range847 z hz)

theorem range856 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b856 (u856 z) :=
  Exact.Interval.mul (Block006.row_sound (88 : Fin 128)) (range855 z hz) (range847 z hz)

theorem range857 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b857 (u857 z) :=
  Exact.Interval.add (Block006.row_sound (89 : Fin 128)) (range854 z hz) (range856 z hz)

theorem range858 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b858 (u858 z) :=
  Exact.Interval.mul (Block006.row_sound (90 : Fin 128)) (range857 z hz) (range849 z hz)

theorem range859 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b859 (u859 z) :=
  Exact.Interval.mul (Block006.row_sound (91 : Fin 128)) (range848 z hz) (range848 z hz)

theorem range860 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b860 (u860 z) :=
  Exact.Interval.mul (Block006.row_sound (92 : Fin 128)) (range12 z hz) (range849 z hz)

theorem range861 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b861 (u861 z) :=
  Exact.Interval.mul (Block006.row_sound (93 : Fin 128)) (range860 z hz) (range849 z hz)

theorem range862 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b862 (u862 z) :=
  Exact.Interval.add (Block006.row_sound (94 : Fin 128)) (range859 z hz) (range861 z hz)

theorem range863 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b863 (u863 z) :=
  Exact.Interval.mul (Block006.row_sound (95 : Fin 128)) (range862 z hz) (range847 z hz)

theorem range864 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b864 (u864 z) :=
  Exact.Interval.neg (Block006.row_sound (96 : Fin 128)) (range863 z hz)

theorem range865 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b865 (u865 z) :=
  Exact.Interval.add (Block006.row_sound (97 : Fin 128)) (range858 z hz) (range864 z hz)

theorem range866 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b866 (u866 z) :=
  Exact.Interval.mul (Block006.row_sound (98 : Fin 128)) (range16 z hz) (range853 z hz)

theorem range867 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b867 (u867 z) :=
  Exact.Interval.inv (Block006.row_sound (99 : Fin 128)) (range866 z hz)

theorem range868 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b868 (u868 z) :=
  Exact.Interval.mul (Block006.row_sound (100 : Fin 128)) (range865 z hz) (range867 z hz)

theorem range869 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b869 (u869 z) :=
  Exact.Interval.add (Block006.row_sound (101 : Fin 128)) (range176 z hz) (range868 z hz)

theorem range870 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b870 (u870 z) :=
  Exact.Interval.mul (Block006.row_sound (102 : Fin 128)) (range846 z hz) (range862 z hz)

theorem range871 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b871 (u871 z) :=
  Exact.Interval.mul (Block006.row_sound (103 : Fin 128)) (range848 z hz) (range857 z hz)

theorem range872 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b872 (u872 z) :=
  Exact.Interval.neg (Block006.row_sound (104 : Fin 128)) (range871 z hz)

theorem range873 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b873 (u873 z) :=
  Exact.Interval.add (Block006.row_sound (105 : Fin 128)) (range870 z hz) (range872 z hz)

theorem range874 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b874 (u874 z) :=
  Exact.Interval.mul (Block006.row_sound (106 : Fin 128)) (range343 z hz) (range853 z hz)

theorem range875 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b875 (u875 z) :=
  Exact.Interval.inv (Block006.row_sound (107 : Fin 128)) (range874 z hz)

theorem range876 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b876 (u876 z) :=
  Exact.Interval.mul (Block006.row_sound (108 : Fin 128)) (range873 z hz) (range875 z hz)

theorem range877 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b877 (u877 z) :=
  Exact.Interval.add (Block006.row_sound (109 : Fin 128)) (range177 z hz) (range876 z hz)

theorem range878 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b878 (u878 z) :=
  Exact.Interval.neg (Block006.row_sound (110 : Fin 128)) (range166 z hz)

theorem range879 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b879 (u879 z) :=
  Exact.Interval.add (Block006.row_sound (111 : Fin 128)) (range210 z hz) (range878 z hz)

theorem range880 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b880 (u880 z) :=
  Exact.Interval.neg (Block006.row_sound (112 : Fin 128)) (range169 z hz)

theorem range881 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b881 (u881 z) :=
  Exact.Interval.add (Block006.row_sound (113 : Fin 128)) (range213 z hz) (range880 z hz)

theorem range882 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b882 (u882 z) :=
  Exact.Interval.add (Block006.row_sound (114 : Fin 128)) (range195 z hz) (range878 z hz)

theorem range883 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b883 (u883 z) :=
  Exact.Interval.add (Block006.row_sound (115 : Fin 128)) (range200 z hz) (range880 z hz)

theorem range884 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b884 (u884 z) :=
  Exact.Interval.mul (Block006.row_sound (116 : Fin 128)) (range879 z hz) (range883 z hz)

theorem range885 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b885 (u885 z) :=
  Exact.Interval.mul (Block006.row_sound (117 : Fin 128)) (range881 z hz) (range882 z hz)

theorem range886 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b886 (u886 z) :=
  Exact.Interval.neg (Block006.row_sound (118 : Fin 128)) (range885 z hz)

theorem range887 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b887 (u887 z) :=
  Exact.Interval.add (Block006.row_sound (119 : Fin 128)) (range884 z hz) (range886 z hz)

theorem range888 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b888 (u888 z) :=
  Exact.Interval.mul (Block006.row_sound (120 : Fin 128)) (range879 z hz) (range879 z hz)

theorem range889 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b889 (u889 z) :=
  Exact.Interval.mul (Block006.row_sound (121 : Fin 128)) (range12 z hz) (range881 z hz)

theorem range890 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b890 (u890 z) :=
  Exact.Interval.mul (Block006.row_sound (122 : Fin 128)) (range889 z hz) (range881 z hz)

theorem range891 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b891 (u891 z) :=
  Exact.Interval.add (Block006.row_sound (123 : Fin 128)) (range888 z hz) (range890 z hz)

theorem range892 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b892 (u892 z) :=
  Exact.Interval.mul (Block006.row_sound (124 : Fin 128)) (range891 z hz) (range883 z hz)

theorem range893 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b893 (u893 z) :=
  Exact.Interval.mul (Block006.row_sound (125 : Fin 128)) (range882 z hz) (range882 z hz)

theorem range894 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b894 (u894 z) :=
  Exact.Interval.mul (Block006.row_sound (126 : Fin 128)) (range12 z hz) (range883 z hz)

theorem range895 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b895 (u895 z) :=
  Exact.Interval.mul (Block006.row_sound (127 : Fin 128)) (range894 z hz) (range883 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open DiskCovering.N27.Upper.Circuit (u1000 u1001 u1002 u1003 u1004 u1005 u1006 u1007 u1008 u1009 u1010 u1011 u1012 u1013 u1014 u1015 u1016 u1017 u1018 u1019 u1020 u1021 u1022 u1023 u896 u897 u898 u899 u900 u901 u902 u903 u904 u905 u906 u907 u908 u909 u910 u911 u912 u913 u914 u915 u916 u917 u918 u919 u920 u921 u922 u923 u924 u925 u926 u927 u928 u929 u930 u931 u932 u933 u934 u935 u936 u937 u938 u939 u940 u941 u942 u943 u944 u945 u946 u947 u948 u949 u950 u951 u952 u953 u954 u955 u956 u957 u958 u959 u960 u961 u962 u963 u964 u965 u966 u967 u968 u969 u970 u971 u972 u973 u974 u975 u976 u977 u978 u979 u980 u981 u982 u983 u984 u985 u986 u987 u988 u989 u990 u991 u992 u993 u994 u995 u996 u997 u998 u999)
open RangeData.Circuit (b1000 b1001 b1002 b1003 b1004 b1005 b1006 b1007 b1008 b1009 b1010 b1011 b1012 b1013 b1014 b1015 b1016 b1017 b1018 b1019 b1020 b1021 b1022 b1023 b111 b12 b16 b166 b169 b196 b214 b215 b235 b238 b266 b278 b280 b282 b284 b285 b286 b287 b288 b289 b312 b343 b839 b844 b878 b879 b880 b881 b882 b887 b891 b892 b893 b895 b896 b897 b898 b899 b900 b901 b902 b903 b904 b905 b906 b907 b908 b909 b910 b911 b912 b913 b914 b915 b916 b917 b918 b919 b920 b921 b922 b923 b924 b925 b926 b927 b928 b929 b930 b931 b932 b933 b934 b935 b936 b937 b938 b939 b940 b941 b942 b943 b944 b945 b946 b947 b948 b949 b950 b951 b952 b953 b954 b955 b956 b957 b958 b959 b960 b961 b962 b963 b964 b965 b966 b967 b968 b969 b970 b971 b972 b973 b974 b975 b976 b977 b978 b979 b980 b981 b982 b983 b984 b985 b986 b987 b988 b989 b990 b991 b992 b993 b994 b995 b996 b997 b998 b999)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block007

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b893 b895 b896,
  .mul b896 b881 b897,
  .neg b897 b898,
  .add b892 b898 b899,
  .mul b16 b887 b900,
  .inv b900 b901,
  .mul b899 b901 b902,
  .add b166 b902 b903,
  .mul b879 b896 b904,
  .mul b882 b891 b905,
  .neg b905 b906,
  .add b904 b906 b907,
  .mul b343 b887 b908,
  .inv b908 b909,
  .mul b907 b909 b910,
  .add b169 b910 b911,
  .mul b111 b312 b912,
  .add b839 b912 b913,
  .add b839 b844 b914,
  .add b196 b880 b915,
  .add b214 b878 b916,
  .add b215 b880 b917,
  .mul b882 b917 b918,
  .mul b915 b916 b919,
  .neg b919 b920,
  .add b918 b920 b921,
  .mul b12 b915 b922,
  .mul b922 b915 b923,
  .add b893 b923 b924,
  .mul b924 b917 b925,
  .mul b916 b916 b926,
  .mul b12 b917 b927,
  .mul b927 b917 b928,
  .add b926 b928 b929,
  .mul b929 b915 b930,
  .neg b930 b931,
  .add b925 b931 b932,
  .mul b16 b921 b933,
  .inv b933 b934,
  .mul b932 b934 b935,
  .add b166 b935 b936,
  .mul b882 b929 b937,
  .mul b916 b924 b938,
  .neg b938 b939,
  .add b937 b939 b940,
  .mul b343 b921 b941,
  .inv b941 b942,
  .mul b940 b942 b943,
  .add b169 b943 b944,
  .neg b282 b945,
  .add b282 b945 b946,
  .neg b284 b947,
  .add b285 b947 b948,
  .add b235 b945 b949,
  .add b238 b947 b950,
  .mul b946 b950 b951,
  .mul b948 b949 b952,
  .neg b952 b953,
  .add b951 b953 b954,
  .add b278 b945 b955,
  .add b280 b947 b956,
  .mul b949 b956 b957,
  .mul b950 b955 b958,
  .neg b958 b959,
  .add b957 b959 b960,
  .mul b946 b956 b961,
  .mul b948 b955 b962,
  .neg b962 b963,
  .add b961 b963 b964,
  .neg b285 b965,
  .add b238 b965 b966,
  .add b280 b965 b967,
  .mul b949 b967 b968,
  .mul b966 b955 b969,
  .neg b969 b970,
  .add b968 b970 b971,
  .add b286 b965 b972,
  .mul b955 b966 b973,
  .mul b972 b949 b974,
  .neg b974 b975,
  .add b973 b975 b976,
  .mul b955 b967 b977,
  .mul b972 b955 b978,
  .neg b978 b979,
  .add b977 b979 b980,
  .neg b278 b981,
  .add b235 b981 b982,
  .neg b286 b983,
  .add b238 b983 b984,
  .add b278 b981 b985,
  .add b280 b983 b986,
  .mul b982 b986 b987,
  .mul b984 b985 b988,
  .neg b988 b989,
  .add b987 b989 b990,
  .add b287 b981 b991,
  .add b288 b983 b992,
  .mul b991 b984 b993,
  .mul b992 b982 b994,
  .neg b994 b995,
  .add b993 b995 b996,
  .mul b991 b986 b997,
  .mul b992 b985 b998,
  .neg b998 b999,
  .add b997 b999 b1000,
  .neg b287 b1001,
  .add b235 b1001 b1002,
  .neg b288 b1003,
  .add b238 b1003 b1004,
  .add b278 b1001 b1005,
  .add b280 b1003 b1006,
  .mul b1002 b1006 b1007,
  .mul b1004 b1005 b1008,
  .neg b1008 b1009,
  .add b1007 b1009 b1010,
  .add b266 b1001 b1011,
  .add b289 b1003 b1012,
  .mul b1011 b1004 b1013,
  .mul b1012 b1002 b1014,
  .neg b1014 b1015,
  .add b1013 b1015 b1016,
  .mul b1011 b1006 b1017,
  .mul b1012 b1005 b1018,
  .neg b1018 b1019,
  .add b1017 b1019 b1020,
  .neg b266 b1021,
  .add b235 b1021 b1022,
  .neg b289 b1023]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block007

theorem range896 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b896 (u896 z) :=
  Exact.Interval.add (Block007.row_sound (0 : Fin 128)) (range893 z hz) (range895 z hz)

theorem range897 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b897 (u897 z) :=
  Exact.Interval.mul (Block007.row_sound (1 : Fin 128)) (range896 z hz) (range881 z hz)

theorem range898 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b898 (u898 z) :=
  Exact.Interval.neg (Block007.row_sound (2 : Fin 128)) (range897 z hz)

theorem range899 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b899 (u899 z) :=
  Exact.Interval.add (Block007.row_sound (3 : Fin 128)) (range892 z hz) (range898 z hz)

theorem range900 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b900 (u900 z) :=
  Exact.Interval.mul (Block007.row_sound (4 : Fin 128)) (range16 z hz) (range887 z hz)

theorem range901 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b901 (u901 z) :=
  Exact.Interval.inv (Block007.row_sound (5 : Fin 128)) (range900 z hz)

theorem range902 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b902 (u902 z) :=
  Exact.Interval.mul (Block007.row_sound (6 : Fin 128)) (range899 z hz) (range901 z hz)

theorem range903 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b903 (u903 z) :=
  Exact.Interval.add (Block007.row_sound (7 : Fin 128)) (range166 z hz) (range902 z hz)

theorem range904 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b904 (u904 z) :=
  Exact.Interval.mul (Block007.row_sound (8 : Fin 128)) (range879 z hz) (range896 z hz)

theorem range905 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b905 (u905 z) :=
  Exact.Interval.mul (Block007.row_sound (9 : Fin 128)) (range882 z hz) (range891 z hz)

theorem range906 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b906 (u906 z) :=
  Exact.Interval.neg (Block007.row_sound (10 : Fin 128)) (range905 z hz)

theorem range907 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b907 (u907 z) :=
  Exact.Interval.add (Block007.row_sound (11 : Fin 128)) (range904 z hz) (range906 z hz)

theorem range908 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b908 (u908 z) :=
  Exact.Interval.mul (Block007.row_sound (12 : Fin 128)) (range343 z hz) (range887 z hz)

theorem range909 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b909 (u909 z) :=
  Exact.Interval.inv (Block007.row_sound (13 : Fin 128)) (range908 z hz)

theorem range910 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b910 (u910 z) :=
  Exact.Interval.mul (Block007.row_sound (14 : Fin 128)) (range907 z hz) (range909 z hz)

theorem range911 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b911 (u911 z) :=
  Exact.Interval.add (Block007.row_sound (15 : Fin 128)) (range169 z hz) (range910 z hz)

theorem range912 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b912 (u912 z) :=
  Exact.Interval.mul (Block007.row_sound (16 : Fin 128)) (range111 z hz) (range312 z hz)

theorem range913 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b913 (u913 z) :=
  Exact.Interval.add (Block007.row_sound (17 : Fin 128)) (range839 z hz) (range912 z hz)

theorem range914 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b914 (u914 z) :=
  Exact.Interval.add (Block007.row_sound (18 : Fin 128)) (range839 z hz) (range844 z hz)

theorem range915 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b915 (u915 z) :=
  Exact.Interval.add (Block007.row_sound (19 : Fin 128)) (range196 z hz) (range880 z hz)

theorem range916 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b916 (u916 z) :=
  Exact.Interval.add (Block007.row_sound (20 : Fin 128)) (range214 z hz) (range878 z hz)

theorem range917 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b917 (u917 z) :=
  Exact.Interval.add (Block007.row_sound (21 : Fin 128)) (range215 z hz) (range880 z hz)

theorem range918 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b918 (u918 z) :=
  Exact.Interval.mul (Block007.row_sound (22 : Fin 128)) (range882 z hz) (range917 z hz)

theorem range919 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b919 (u919 z) :=
  Exact.Interval.mul (Block007.row_sound (23 : Fin 128)) (range915 z hz) (range916 z hz)

theorem range920 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b920 (u920 z) :=
  Exact.Interval.neg (Block007.row_sound (24 : Fin 128)) (range919 z hz)

theorem range921 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b921 (u921 z) :=
  Exact.Interval.add (Block007.row_sound (25 : Fin 128)) (range918 z hz) (range920 z hz)

theorem range922 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b922 (u922 z) :=
  Exact.Interval.mul (Block007.row_sound (26 : Fin 128)) (range12 z hz) (range915 z hz)

theorem range923 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b923 (u923 z) :=
  Exact.Interval.mul (Block007.row_sound (27 : Fin 128)) (range922 z hz) (range915 z hz)

theorem range924 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b924 (u924 z) :=
  Exact.Interval.add (Block007.row_sound (28 : Fin 128)) (range893 z hz) (range923 z hz)

theorem range925 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b925 (u925 z) :=
  Exact.Interval.mul (Block007.row_sound (29 : Fin 128)) (range924 z hz) (range917 z hz)

theorem range926 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b926 (u926 z) :=
  Exact.Interval.mul (Block007.row_sound (30 : Fin 128)) (range916 z hz) (range916 z hz)

theorem range927 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b927 (u927 z) :=
  Exact.Interval.mul (Block007.row_sound (31 : Fin 128)) (range12 z hz) (range917 z hz)

theorem range928 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b928 (u928 z) :=
  Exact.Interval.mul (Block007.row_sound (32 : Fin 128)) (range927 z hz) (range917 z hz)

theorem range929 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b929 (u929 z) :=
  Exact.Interval.add (Block007.row_sound (33 : Fin 128)) (range926 z hz) (range928 z hz)

theorem range930 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b930 (u930 z) :=
  Exact.Interval.mul (Block007.row_sound (34 : Fin 128)) (range929 z hz) (range915 z hz)

theorem range931 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b931 (u931 z) :=
  Exact.Interval.neg (Block007.row_sound (35 : Fin 128)) (range930 z hz)

theorem range932 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b932 (u932 z) :=
  Exact.Interval.add (Block007.row_sound (36 : Fin 128)) (range925 z hz) (range931 z hz)

theorem range933 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b933 (u933 z) :=
  Exact.Interval.mul (Block007.row_sound (37 : Fin 128)) (range16 z hz) (range921 z hz)

theorem range934 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b934 (u934 z) :=
  Exact.Interval.inv (Block007.row_sound (38 : Fin 128)) (range933 z hz)

theorem range935 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b935 (u935 z) :=
  Exact.Interval.mul (Block007.row_sound (39 : Fin 128)) (range932 z hz) (range934 z hz)

theorem range936 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b936 (u936 z) :=
  Exact.Interval.add (Block007.row_sound (40 : Fin 128)) (range166 z hz) (range935 z hz)

theorem range937 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b937 (u937 z) :=
  Exact.Interval.mul (Block007.row_sound (41 : Fin 128)) (range882 z hz) (range929 z hz)

theorem range938 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b938 (u938 z) :=
  Exact.Interval.mul (Block007.row_sound (42 : Fin 128)) (range916 z hz) (range924 z hz)

theorem range939 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b939 (u939 z) :=
  Exact.Interval.neg (Block007.row_sound (43 : Fin 128)) (range938 z hz)

theorem range940 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b940 (u940 z) :=
  Exact.Interval.add (Block007.row_sound (44 : Fin 128)) (range937 z hz) (range939 z hz)

theorem range941 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b941 (u941 z) :=
  Exact.Interval.mul (Block007.row_sound (45 : Fin 128)) (range343 z hz) (range921 z hz)

theorem range942 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b942 (u942 z) :=
  Exact.Interval.inv (Block007.row_sound (46 : Fin 128)) (range941 z hz)

theorem range943 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b943 (u943 z) :=
  Exact.Interval.mul (Block007.row_sound (47 : Fin 128)) (range940 z hz) (range942 z hz)

theorem range944 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b944 (u944 z) :=
  Exact.Interval.add (Block007.row_sound (48 : Fin 128)) (range169 z hz) (range943 z hz)

theorem range945 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b945 (u945 z) :=
  Exact.Interval.neg (Block007.row_sound (49 : Fin 128)) (range282 z hz)

theorem range946 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b946 (u946 z) :=
  Exact.Interval.add (Block007.row_sound (50 : Fin 128)) (range282 z hz) (range945 z hz)

theorem range947 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b947 (u947 z) :=
  Exact.Interval.neg (Block007.row_sound (51 : Fin 128)) (range284 z hz)

theorem range948 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b948 (u948 z) :=
  Exact.Interval.add (Block007.row_sound (52 : Fin 128)) (range285 z hz) (range947 z hz)

theorem range949 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b949 (u949 z) :=
  Exact.Interval.add (Block007.row_sound (53 : Fin 128)) (range235 z hz) (range945 z hz)

theorem range950 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b950 (u950 z) :=
  Exact.Interval.add (Block007.row_sound (54 : Fin 128)) (range238 z hz) (range947 z hz)

theorem range951 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b951 (u951 z) :=
  Exact.Interval.mul (Block007.row_sound (55 : Fin 128)) (range946 z hz) (range950 z hz)

theorem range952 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b952 (u952 z) :=
  Exact.Interval.mul (Block007.row_sound (56 : Fin 128)) (range948 z hz) (range949 z hz)

theorem range953 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b953 (u953 z) :=
  Exact.Interval.neg (Block007.row_sound (57 : Fin 128)) (range952 z hz)

theorem range954 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b954 (u954 z) :=
  Exact.Interval.add (Block007.row_sound (58 : Fin 128)) (range951 z hz) (range953 z hz)

theorem range955 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b955 (u955 z) :=
  Exact.Interval.add (Block007.row_sound (59 : Fin 128)) (range278 z hz) (range945 z hz)

theorem range956 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b956 (u956 z) :=
  Exact.Interval.add (Block007.row_sound (60 : Fin 128)) (range280 z hz) (range947 z hz)

theorem range957 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b957 (u957 z) :=
  Exact.Interval.mul (Block007.row_sound (61 : Fin 128)) (range949 z hz) (range956 z hz)

theorem range958 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b958 (u958 z) :=
  Exact.Interval.mul (Block007.row_sound (62 : Fin 128)) (range950 z hz) (range955 z hz)

theorem range959 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b959 (u959 z) :=
  Exact.Interval.neg (Block007.row_sound (63 : Fin 128)) (range958 z hz)

theorem range960 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b960 (u960 z) :=
  Exact.Interval.add (Block007.row_sound (64 : Fin 128)) (range957 z hz) (range959 z hz)

theorem range961 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b961 (u961 z) :=
  Exact.Interval.mul (Block007.row_sound (65 : Fin 128)) (range946 z hz) (range956 z hz)

theorem range962 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b962 (u962 z) :=
  Exact.Interval.mul (Block007.row_sound (66 : Fin 128)) (range948 z hz) (range955 z hz)

theorem range963 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b963 (u963 z) :=
  Exact.Interval.neg (Block007.row_sound (67 : Fin 128)) (range962 z hz)

theorem range964 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b964 (u964 z) :=
  Exact.Interval.add (Block007.row_sound (68 : Fin 128)) (range961 z hz) (range963 z hz)

theorem range965 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b965 (u965 z) :=
  Exact.Interval.neg (Block007.row_sound (69 : Fin 128)) (range285 z hz)

theorem range966 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b966 (u966 z) :=
  Exact.Interval.add (Block007.row_sound (70 : Fin 128)) (range238 z hz) (range965 z hz)

theorem range967 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b967 (u967 z) :=
  Exact.Interval.add (Block007.row_sound (71 : Fin 128)) (range280 z hz) (range965 z hz)

theorem range968 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b968 (u968 z) :=
  Exact.Interval.mul (Block007.row_sound (72 : Fin 128)) (range949 z hz) (range967 z hz)

theorem range969 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b969 (u969 z) :=
  Exact.Interval.mul (Block007.row_sound (73 : Fin 128)) (range966 z hz) (range955 z hz)

theorem range970 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b970 (u970 z) :=
  Exact.Interval.neg (Block007.row_sound (74 : Fin 128)) (range969 z hz)

theorem range971 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b971 (u971 z) :=
  Exact.Interval.add (Block007.row_sound (75 : Fin 128)) (range968 z hz) (range970 z hz)

theorem range972 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b972 (u972 z) :=
  Exact.Interval.add (Block007.row_sound (76 : Fin 128)) (range286 z hz) (range965 z hz)

theorem range973 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b973 (u973 z) :=
  Exact.Interval.mul (Block007.row_sound (77 : Fin 128)) (range955 z hz) (range966 z hz)

theorem range974 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b974 (u974 z) :=
  Exact.Interval.mul (Block007.row_sound (78 : Fin 128)) (range972 z hz) (range949 z hz)

theorem range975 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b975 (u975 z) :=
  Exact.Interval.neg (Block007.row_sound (79 : Fin 128)) (range974 z hz)

theorem range976 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b976 (u976 z) :=
  Exact.Interval.add (Block007.row_sound (80 : Fin 128)) (range973 z hz) (range975 z hz)

theorem range977 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b977 (u977 z) :=
  Exact.Interval.mul (Block007.row_sound (81 : Fin 128)) (range955 z hz) (range967 z hz)

theorem range978 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b978 (u978 z) :=
  Exact.Interval.mul (Block007.row_sound (82 : Fin 128)) (range972 z hz) (range955 z hz)

theorem range979 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b979 (u979 z) :=
  Exact.Interval.neg (Block007.row_sound (83 : Fin 128)) (range978 z hz)

theorem range980 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b980 (u980 z) :=
  Exact.Interval.add (Block007.row_sound (84 : Fin 128)) (range977 z hz) (range979 z hz)

theorem range981 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b981 (u981 z) :=
  Exact.Interval.neg (Block007.row_sound (85 : Fin 128)) (range278 z hz)

theorem range982 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b982 (u982 z) :=
  Exact.Interval.add (Block007.row_sound (86 : Fin 128)) (range235 z hz) (range981 z hz)

theorem range983 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b983 (u983 z) :=
  Exact.Interval.neg (Block007.row_sound (87 : Fin 128)) (range286 z hz)

theorem range984 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b984 (u984 z) :=
  Exact.Interval.add (Block007.row_sound (88 : Fin 128)) (range238 z hz) (range983 z hz)

theorem range985 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b985 (u985 z) :=
  Exact.Interval.add (Block007.row_sound (89 : Fin 128)) (range278 z hz) (range981 z hz)

theorem range986 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b986 (u986 z) :=
  Exact.Interval.add (Block007.row_sound (90 : Fin 128)) (range280 z hz) (range983 z hz)

theorem range987 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b987 (u987 z) :=
  Exact.Interval.mul (Block007.row_sound (91 : Fin 128)) (range982 z hz) (range986 z hz)

theorem range988 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b988 (u988 z) :=
  Exact.Interval.mul (Block007.row_sound (92 : Fin 128)) (range984 z hz) (range985 z hz)

theorem range989 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b989 (u989 z) :=
  Exact.Interval.neg (Block007.row_sound (93 : Fin 128)) (range988 z hz)

theorem range990 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b990 (u990 z) :=
  Exact.Interval.add (Block007.row_sound (94 : Fin 128)) (range987 z hz) (range989 z hz)

theorem range991 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b991 (u991 z) :=
  Exact.Interval.add (Block007.row_sound (95 : Fin 128)) (range287 z hz) (range981 z hz)

theorem range992 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b992 (u992 z) :=
  Exact.Interval.add (Block007.row_sound (96 : Fin 128)) (range288 z hz) (range983 z hz)

theorem range993 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b993 (u993 z) :=
  Exact.Interval.mul (Block007.row_sound (97 : Fin 128)) (range991 z hz) (range984 z hz)

theorem range994 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b994 (u994 z) :=
  Exact.Interval.mul (Block007.row_sound (98 : Fin 128)) (range992 z hz) (range982 z hz)

theorem range995 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b995 (u995 z) :=
  Exact.Interval.neg (Block007.row_sound (99 : Fin 128)) (range994 z hz)

theorem range996 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b996 (u996 z) :=
  Exact.Interval.add (Block007.row_sound (100 : Fin 128)) (range993 z hz) (range995 z hz)

theorem range997 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b997 (u997 z) :=
  Exact.Interval.mul (Block007.row_sound (101 : Fin 128)) (range991 z hz) (range986 z hz)

theorem range998 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b998 (u998 z) :=
  Exact.Interval.mul (Block007.row_sound (102 : Fin 128)) (range992 z hz) (range985 z hz)

theorem range999 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b999 (u999 z) :=
  Exact.Interval.neg (Block007.row_sound (103 : Fin 128)) (range998 z hz)

theorem range1000 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1000 (u1000 z) :=
  Exact.Interval.add (Block007.row_sound (104 : Fin 128)) (range997 z hz) (range999 z hz)

theorem range1001 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1001 (u1001 z) :=
  Exact.Interval.neg (Block007.row_sound (105 : Fin 128)) (range287 z hz)

theorem range1002 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1002 (u1002 z) :=
  Exact.Interval.add (Block007.row_sound (106 : Fin 128)) (range235 z hz) (range1001 z hz)

theorem range1003 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1003 (u1003 z) :=
  Exact.Interval.neg (Block007.row_sound (107 : Fin 128)) (range288 z hz)

theorem range1004 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1004 (u1004 z) :=
  Exact.Interval.add (Block007.row_sound (108 : Fin 128)) (range238 z hz) (range1003 z hz)

theorem range1005 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1005 (u1005 z) :=
  Exact.Interval.add (Block007.row_sound (109 : Fin 128)) (range278 z hz) (range1001 z hz)

theorem range1006 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1006 (u1006 z) :=
  Exact.Interval.add (Block007.row_sound (110 : Fin 128)) (range280 z hz) (range1003 z hz)

theorem range1007 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1007 (u1007 z) :=
  Exact.Interval.mul (Block007.row_sound (111 : Fin 128)) (range1002 z hz) (range1006 z hz)

theorem range1008 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1008 (u1008 z) :=
  Exact.Interval.mul (Block007.row_sound (112 : Fin 128)) (range1004 z hz) (range1005 z hz)

theorem range1009 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1009 (u1009 z) :=
  Exact.Interval.neg (Block007.row_sound (113 : Fin 128)) (range1008 z hz)

theorem range1010 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1010 (u1010 z) :=
  Exact.Interval.add (Block007.row_sound (114 : Fin 128)) (range1007 z hz) (range1009 z hz)

theorem range1011 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1011 (u1011 z) :=
  Exact.Interval.add (Block007.row_sound (115 : Fin 128)) (range266 z hz) (range1001 z hz)

theorem range1012 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1012 (u1012 z) :=
  Exact.Interval.add (Block007.row_sound (116 : Fin 128)) (range289 z hz) (range1003 z hz)

theorem range1013 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1013 (u1013 z) :=
  Exact.Interval.mul (Block007.row_sound (117 : Fin 128)) (range1011 z hz) (range1004 z hz)

theorem range1014 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1014 (u1014 z) :=
  Exact.Interval.mul (Block007.row_sound (118 : Fin 128)) (range1012 z hz) (range1002 z hz)

theorem range1015 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1015 (u1015 z) :=
  Exact.Interval.neg (Block007.row_sound (119 : Fin 128)) (range1014 z hz)

theorem range1016 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1016 (u1016 z) :=
  Exact.Interval.add (Block007.row_sound (120 : Fin 128)) (range1013 z hz) (range1015 z hz)

theorem range1017 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1017 (u1017 z) :=
  Exact.Interval.mul (Block007.row_sound (121 : Fin 128)) (range1011 z hz) (range1006 z hz)

theorem range1018 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1018 (u1018 z) :=
  Exact.Interval.mul (Block007.row_sound (122 : Fin 128)) (range1012 z hz) (range1005 z hz)

theorem range1019 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1019 (u1019 z) :=
  Exact.Interval.neg (Block007.row_sound (123 : Fin 128)) (range1018 z hz)

theorem range1020 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1020 (u1020 z) :=
  Exact.Interval.add (Block007.row_sound (124 : Fin 128)) (range1017 z hz) (range1019 z hz)

theorem range1021 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1021 (u1021 z) :=
  Exact.Interval.neg (Block007.row_sound (125 : Fin 128)) (range266 z hz)

theorem range1022 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1022 (u1022 z) :=
  Exact.Interval.add (Block007.row_sound (126 : Fin 128)) (range235 z hz) (range1021 z hz)

theorem range1023 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b1023 (u1023 z) :=
  Exact.Interval.neg (Block007.row_sound (127 : Fin 128)) (range289 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end
