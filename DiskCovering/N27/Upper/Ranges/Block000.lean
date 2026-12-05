module

public import DiskCovering.N27.Upper.Circuit
meta import DiskCovering.N27.Upper.Circuit
public import DiskCovering.N27.Upper.RangeData.Block000
meta import DiskCovering.N27.Upper.RangeData.Block000
public import DiskCovering.Exact.Interval.IntervalCheckRow
meta import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block000

def rows : Array IntervalCheckRow.Row := #[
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
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block000

theorem range0 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b0 (u0 z) :=
  Interval.subset (Block000.row_sound (0 : Fin 128)) (hz 0)

theorem range1 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1 (u1 z) :=
  Interval.subset (Block000.row_sound (1 : Fin 128)) (hz 1)

theorem range2 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2 (u2 z) :=
  Interval.subset (Block000.row_sound (2 : Fin 128)) (hz 2)

theorem range3 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b3 (u3 z) :=
  Interval.subset (Block000.row_sound (3 : Fin 128)) (hz 3)

theorem range4 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b4 (u4 z) :=
  Interval.subset (Block000.row_sound (4 : Fin 128)) (hz 4)

theorem range5 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b5 (u5 z) :=
  Interval.subset (Block000.row_sound (5 : Fin 128)) (hz 5)

theorem range6 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b6 (u6 z) :=
  Interval.subset (Block000.row_sound (6 : Fin 128)) (hz 6)

theorem range7 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b7 (u7 z) :=
  Interval.subset (Block000.row_sound (7 : Fin 128)) (hz 7)

theorem range8 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b8 (u8 z) :=
  Interval.mul (Block000.row_sound (8 : Fin 128)) (range0 z hz) (range0 z hz)

theorem range9 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b9 (u9 z) :=
  Interval.add (Block000.row_sound (9 : Fin 128)) (range8 z hz) (range0 z hz)

theorem range10 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b10 (u10 z) :=
  Interval.subset (Block000.row_sound (10 : Fin 128)) (Interval.constant (1))

theorem range11 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b11 (u11 z) :=
  Interval.add (Block000.row_sound (11 : Fin 128)) (range9 z hz) (range10 z hz)

theorem range12 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b12 (u12 z) :=
  Interval.subset (Block000.row_sound (12 : Fin 128)) (Interval.constant (3))

theorem range13 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b13 (u13 z) :=
  Interval.mul (Block000.row_sound (13 : Fin 128)) (range12 z hz) (range1 z hz)

theorem range14 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b14 (u14 z) :=
  Interval.mul (Block000.row_sound (14 : Fin 128)) (range13 z hz) (range1 z hz)

theorem range15 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b15 (u15 z) :=
  Interval.add (Block000.row_sound (15 : Fin 128)) (range10 z hz) (range14 z hz)

theorem range16 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b16 (u16 z) :=
  Interval.subset (Block000.row_sound (16 : Fin 128)) (Interval.constant (2))

theorem range17 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b17 (u17 z) :=
  Interval.add (Block000.row_sound (17 : Fin 128)) (range0 z hz) (range16 z hz)

theorem range18 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b18 (u18 z) :=
  Interval.mul (Block000.row_sound (18 : Fin 128)) (range0 z hz) (range17 z hz)

theorem range19 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b19 (u19 z) :=
  Interval.inv (Block000.row_sound (19 : Fin 128)) (range11 z hz)

theorem range20 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b20 (u20 z) :=
  Interval.mul (Block000.row_sound (20 : Fin 128)) (range18 z hz) (range19 z hz)

theorem range21 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b21 (u21 z) :=
  Interval.mul (Block000.row_sound (21 : Fin 128)) (range17 z hz) (range19 z hz)

theorem range22 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b22 (u22 z) :=
  Interval.neg (Block000.row_sound (22 : Fin 128)) (range20 z hz)

theorem range23 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b23 (u23 z) :=
  Interval.add (Block000.row_sound (23 : Fin 128)) (range10 z hz) (range22 z hz)

theorem range24 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b24 (u24 z) :=
  Interval.inv (Block000.row_sound (24 : Fin 128)) (range16 z hz)

theorem range25 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b25 (u25 z) :=
  Interval.mul (Block000.row_sound (25 : Fin 128)) (range23 z hz) (range24 z hz)

theorem range26 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b26 (u26 z) :=
  Interval.neg (Block000.row_sound (26 : Fin 128)) (range14 z hz)

theorem range27 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b27 (u27 z) :=
  Interval.add (Block000.row_sound (27 : Fin 128)) (range10 z hz) (range26 z hz)

theorem range28 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b28 (u28 z) :=
  Interval.inv (Block000.row_sound (28 : Fin 128)) (range15 z hz)

theorem range29 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b29 (u29 z) :=
  Interval.mul (Block000.row_sound (29 : Fin 128)) (range27 z hz) (range28 z hz)

theorem range30 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b30 (u30 z) :=
  Interval.add (Block000.row_sound (30 : Fin 128)) (range25 z hz) (range29 z hz)

theorem range31 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b31 (u31 z) :=
  Interval.neg (Block000.row_sound (31 : Fin 128)) (range10 z hz)

theorem range32 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b32 (u32 z) :=
  Interval.add (Block000.row_sound (32 : Fin 128)) (range20 z hz) (range31 z hz)

theorem range33 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b33 (u33 z) :=
  Interval.mul (Block000.row_sound (33 : Fin 128)) (range32 z hz) (range24 z hz)

theorem range34 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b34 (u34 z) :=
  Interval.mul (Block000.row_sound (34 : Fin 128)) (range16 z hz) (range1 z hz)

theorem range35 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b35 (u35 z) :=
  Interval.mul (Block000.row_sound (35 : Fin 128)) (range34 z hz) (range28 z hz)

theorem range36 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b36 (u36 z) :=
  Interval.add (Block000.row_sound (36 : Fin 128)) (range33 z hz) (range35 z hz)

theorem range37 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b37 (u37 z) :=
  Interval.neg (Block000.row_sound (37 : Fin 128)) (range30 z hz)

theorem range38 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b38 (u38 z) :=
  Interval.add (Block000.row_sound (38 : Fin 128)) (range22 z hz) (range37 z hz)

theorem range39 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b39 (u39 z) :=
  Interval.mul (Block000.row_sound (39 : Fin 128)) (range12 z hz) (range36 z hz)

theorem range40 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b40 (u40 z) :=
  Interval.add (Block000.row_sound (40 : Fin 128)) (range38 z hz) (range39 z hz)

theorem range41 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b41 (u41 z) :=
  Interval.mul (Block000.row_sound (41 : Fin 128)) (range12 z hz) (range2 z hz)

theorem range42 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b42 (u42 z) :=
  Interval.mul (Block000.row_sound (42 : Fin 128)) (range41 z hz) (range2 z hz)

theorem range43 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b43 (u43 z) :=
  Interval.neg (Block000.row_sound (43 : Fin 128)) (range42 z hz)

theorem range44 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b44 (u44 z) :=
  Interval.add (Block000.row_sound (44 : Fin 128)) (range10 z hz) (range43 z hz)

theorem range45 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b45 (u45 z) :=
  Interval.add (Block000.row_sound (45 : Fin 128)) (range10 z hz) (range42 z hz)

theorem range46 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b46 (u46 z) :=
  Interval.inv (Block000.row_sound (46 : Fin 128)) (range45 z hz)

theorem range47 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b47 (u47 z) :=
  Interval.mul (Block000.row_sound (47 : Fin 128)) (range44 z hz) (range46 z hz)

theorem range48 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b48 (u48 z) :=
  Interval.mul (Block000.row_sound (48 : Fin 128)) (range16 z hz) (range2 z hz)

theorem range49 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b49 (u49 z) :=
  Interval.mul (Block000.row_sound (49 : Fin 128)) (range48 z hz) (range46 z hz)

theorem range50 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b50 (u50 z) :=
  Interval.mul (Block000.row_sound (50 : Fin 128)) (range12 z hz) (range3 z hz)

theorem range51 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b51 (u51 z) :=
  Interval.mul (Block000.row_sound (51 : Fin 128)) (range50 z hz) (range3 z hz)

theorem range52 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b52 (u52 z) :=
  Interval.neg (Block000.row_sound (52 : Fin 128)) (range51 z hz)

theorem range53 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b53 (u53 z) :=
  Interval.add (Block000.row_sound (53 : Fin 128)) (range10 z hz) (range52 z hz)

theorem range54 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b54 (u54 z) :=
  Interval.add (Block000.row_sound (54 : Fin 128)) (range10 z hz) (range51 z hz)

theorem range55 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b55 (u55 z) :=
  Interval.inv (Block000.row_sound (55 : Fin 128)) (range54 z hz)

theorem range56 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b56 (u56 z) :=
  Interval.mul (Block000.row_sound (56 : Fin 128)) (range53 z hz) (range55 z hz)

theorem range57 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b57 (u57 z) :=
  Interval.mul (Block000.row_sound (57 : Fin 128)) (range16 z hz) (range3 z hz)

theorem range58 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b58 (u58 z) :=
  Interval.mul (Block000.row_sound (58 : Fin 128)) (range57 z hz) (range55 z hz)

theorem range59 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b59 (u59 z) :=
  Interval.add (Block000.row_sound (59 : Fin 128)) (range21 z hz) (range47 z hz)

theorem range60 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b60 (u60 z) :=
  Interval.mul (Block000.row_sound (60 : Fin 128)) (range4 z hz) (range56 z hz)

theorem range61 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b61 (u61 z) :=
  Interval.add (Block000.row_sound (61 : Fin 128)) (range10 z hz) (range60 z hz)

theorem range62 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b62 (u62 z) :=
  Interval.mul (Block000.row_sound (62 : Fin 128)) (range4 z hz) (range58 z hz)

theorem range63 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b63 (u63 z) :=
  Interval.mul (Block000.row_sound (63 : Fin 128)) (range61 z hz) (range61 z hz)

theorem range64 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b64 (u64 z) :=
  Interval.mul (Block000.row_sound (64 : Fin 128)) (range12 z hz) (range62 z hz)

theorem range65 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b65 (u65 z) :=
  Interval.mul (Block000.row_sound (65 : Fin 128)) (range64 z hz) (range62 z hz)

theorem range66 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b66 (u66 z) :=
  Interval.add (Block000.row_sound (66 : Fin 128)) (range63 z hz) (range65 z hz)

theorem range67 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b67 (u67 z) :=
  Interval.mul (Block000.row_sound (67 : Fin 128)) (range16 z hz) (range61 z hz)

theorem range68 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b68 (u68 z) :=
  Interval.mul (Block000.row_sound (68 : Fin 128)) (range67 z hz) (range61 z hz)

theorem range69 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b69 (u69 z) :=
  Interval.inv (Block000.row_sound (69 : Fin 128)) (range66 z hz)

theorem range70 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b70 (u70 z) :=
  Interval.mul (Block000.row_sound (70 : Fin 128)) (range68 z hz) (range69 z hz)

theorem range71 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b71 (u71 z) :=
  Interval.add (Block000.row_sound (71 : Fin 128)) (range70 z hz) (range31 z hz)

theorem range72 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b72 (u72 z) :=
  Interval.mul (Block000.row_sound (72 : Fin 128)) (range67 z hz) (range62 z hz)

theorem range73 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b73 (u73 z) :=
  Interval.mul (Block000.row_sound (73 : Fin 128)) (range72 z hz) (range69 z hz)

theorem range74 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b74 (u74 z) :=
  Interval.neg (Block000.row_sound (74 : Fin 128)) (range21 z hz)

theorem range75 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b75 (u75 z) :=
  Interval.add (Block000.row_sound (75 : Fin 128)) (range30 z hz) (range74 z hz)

theorem range76 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b76 (u76 z) :=
  Interval.neg (Block000.row_sound (76 : Fin 128)) (range47 z hz)

theorem range77 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b77 (u77 z) :=
  Interval.add (Block000.row_sound (77 : Fin 128)) (range75 z hz) (range76 z hz)

theorem range78 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b78 (u78 z) :=
  Interval.mul (Block000.row_sound (78 : Fin 128)) (range4 z hz) (range77 z hz)

theorem range79 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b79 (u79 z) :=
  Interval.add (Block000.row_sound (79 : Fin 128)) (range71 z hz) (range78 z hz)

theorem range80 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b80 (u80 z) :=
  Interval.neg (Block000.row_sound (80 : Fin 128)) (range73 z hz)

theorem range81 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b81 (u81 z) :=
  Interval.neg (Block000.row_sound (81 : Fin 128)) (range49 z hz)

theorem range82 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b82 (u82 z) :=
  Interval.add (Block000.row_sound (82 : Fin 128)) (range36 z hz) (range81 z hz)

theorem range83 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b83 (u83 z) :=
  Interval.mul (Block000.row_sound (83 : Fin 128)) (range4 z hz) (range82 z hz)

theorem range84 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b84 (u84 z) :=
  Interval.neg (Block000.row_sound (84 : Fin 128)) (range83 z hz)

theorem range85 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b85 (u85 z) :=
  Interval.add (Block000.row_sound (85 : Fin 128)) (range80 z hz) (range84 z hz)

theorem range86 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b86 (u86 z) :=
  Interval.mul (Block000.row_sound (86 : Fin 128)) (range4 z hz) (range40 z hz)

theorem range87 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b87 (u87 z) :=
  Interval.mul (Block000.row_sound (87 : Fin 128)) (range4 z hz) (range20 z hz)

theorem range88 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b88 (u88 z) :=
  Interval.mul (Block000.row_sound (88 : Fin 128)) (range4 z hz) (range30 z hz)

theorem range89 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b89 (u89 z) :=
  Interval.mul (Block000.row_sound (89 : Fin 128)) (range4 z hz) (range36 z hz)

theorem range90 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b90 (u90 z) :=
  Interval.mul (Block000.row_sound (90 : Fin 128)) (range4 z hz) (range21 z hz)

theorem range91 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b91 (u91 z) :=
  Interval.subset (Block000.row_sound (91 : Fin 128)) (Interval.constant (0))

theorem range92 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b92 (u92 z) :=
  Interval.mul (Block000.row_sound (92 : Fin 128)) (range10 z hz) (range61 z hz)

theorem range93 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b93 (u93 z) :=
  Interval.add (Block000.row_sound (93 : Fin 128)) (range91 z hz) (range92 z hz)

theorem range94 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b94 (u94 z) :=
  Interval.mul (Block000.row_sound (94 : Fin 128)) (range91 z hz) (range62 z hz)

theorem range95 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b95 (u95 z) :=
  Interval.add (Block000.row_sound (95 : Fin 128)) (range93 z hz) (range94 z hz)

theorem range96 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b96 (u96 z) :=
  Interval.mul (Block000.row_sound (96 : Fin 128)) (range91 z hz) (range61 z hz)

theorem range97 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b97 (u97 z) :=
  Interval.add (Block000.row_sound (97 : Fin 128)) (range91 z hz) (range96 z hz)

theorem range98 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b98 (u98 z) :=
  Interval.mul (Block000.row_sound (98 : Fin 128)) (range10 z hz) (range62 z hz)

theorem range99 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b99 (u99 z) :=
  Interval.add (Block000.row_sound (99 : Fin 128)) (range97 z hz) (range98 z hz)

theorem range100 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b100 (u100 z) :=
  Interval.subset (Block000.row_sound (100 : Fin 128)) (Interval.constant ((-1 / 2)))

theorem range101 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b101 (u101 z) :=
  Interval.mul (Block000.row_sound (101 : Fin 128)) (range100 z hz) (range61 z hz)

theorem range102 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b102 (u102 z) :=
  Interval.add (Block000.row_sound (102 : Fin 128)) (range91 z hz) (range101 z hz)

theorem range103 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b103 (u103 z) :=
  Interval.subset (Block000.row_sound (103 : Fin 128)) (Interval.constant ((-3 / 2)))

theorem range104 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b104 (u104 z) :=
  Interval.mul (Block000.row_sound (104 : Fin 128)) (range103 z hz) (range62 z hz)

theorem range105 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b105 (u105 z) :=
  Interval.add (Block000.row_sound (105 : Fin 128)) (range102 z hz) (range104 z hz)

theorem range106 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b106 (u106 z) :=
  Interval.subset (Block000.row_sound (106 : Fin 128)) (Interval.constant ((1 / 2)))

theorem range107 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b107 (u107 z) :=
  Interval.mul (Block000.row_sound (107 : Fin 128)) (range106 z hz) (range61 z hz)

theorem range108 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b108 (u108 z) :=
  Interval.add (Block000.row_sound (108 : Fin 128)) (range91 z hz) (range107 z hz)

theorem range109 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b109 (u109 z) :=
  Interval.mul (Block000.row_sound (109 : Fin 128)) (range100 z hz) (range62 z hz)

theorem range110 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b110 (u110 z) :=
  Interval.add (Block000.row_sound (110 : Fin 128)) (range108 z hz) (range109 z hz)

theorem range111 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b111 (u111 z) :=
  Interval.subset (Block000.row_sound (111 : Fin 128)) (Interval.constant ((3 / 2)))

theorem range112 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b112 (u112 z) :=
  Interval.mul (Block000.row_sound (112 : Fin 128)) (range111 z hz) (range62 z hz)

theorem range113 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b113 (u113 z) :=
  Interval.add (Block000.row_sound (113 : Fin 128)) (range102 z hz) (range112 z hz)

theorem range114 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b114 (u114 z) :=
  Interval.add (Block000.row_sound (114 : Fin 128)) (range102 z hz) (range109 z hz)

theorem range115 (z : Root.Vector) (_hz : Root.InBox z) :
    Interval.Contains b115 (u115 z) :=
  Interval.subset (Block000.row_sound (115 : Fin 128)) (Interval.constant (-1))

theorem range116 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b116 (u116 z) :=
  Interval.mul (Block000.row_sound (116 : Fin 128)) (range115 z hz) (range62 z hz)

theorem range117 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b117 (u117 z) :=
  Interval.add (Block000.row_sound (117 : Fin 128)) (range97 z hz) (range116 z hz)

theorem range118 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b118 (u118 z) :=
  Interval.mul (Block000.row_sound (118 : Fin 128)) (range106 z hz) (range62 z hz)

theorem range119 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b119 (u119 z) :=
  Interval.add (Block000.row_sound (119 : Fin 128)) (range108 z hz) (range118 z hz)

theorem range120 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b120 (u120 z) :=
  Interval.add (Block000.row_sound (120 : Fin 128)) (range102 z hz) (range118 z hz)

theorem range121 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b121 (u121 z) :=
  Interval.mul (Block000.row_sound (121 : Fin 128)) (range10 z hz) (range79 z hz)

theorem range122 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b122 (u122 z) :=
  Interval.add (Block000.row_sound (122 : Fin 128)) (range91 z hz) (range121 z hz)

theorem range123 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b123 (u123 z) :=
  Interval.mul (Block000.row_sound (123 : Fin 128)) (range91 z hz) (range85 z hz)

theorem range124 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b124 (u124 z) :=
  Interval.add (Block000.row_sound (124 : Fin 128)) (range122 z hz) (range123 z hz)

theorem range125 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b125 (u125 z) :=
  Interval.mul (Block000.row_sound (125 : Fin 128)) (range91 z hz) (range79 z hz)

theorem range126 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b126 (u126 z) :=
  Interval.add (Block000.row_sound (126 : Fin 128)) (range91 z hz) (range125 z hz)

theorem range127 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b127 (u127 z) :=
  Interval.mul (Block000.row_sound (127 : Fin 128)) (range10 z hz) (range85 z hz)

end DiskCovering.N27.Upper.Circuit
