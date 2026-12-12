module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.NonWheel.PriceModel
meta import DiskCovering.N25.Lower.B15.NonWheel.PriceModel

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Headers.OldHeaders.Block001

open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def row000 : Header oldCount := ⟨349,#[.empty, .empty, .edge 1 17, .triangle 3 17 18, .edge 6 18, .edge 6 20, .triangle 9 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23]⟩
private def row001 : Header oldCount := ⟨410,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .triangle 8 20 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .triangle 20 21 22]⟩
private def row002 : Header oldCount := ⟨414,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .triangle 9 20 21, .empty, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 21 23]⟩
private def row003 : Header oldCount := ⟨415,#[.empty, .empty, .single 16, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .edge 9 20, .empty, .edge 10 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row004 : Header oldCount := ⟨416,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .triangle 8 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .triangle 20 21 22]⟩
private def row005 : Header oldCount := ⟨417,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .triangle 21 22 23]⟩
private def row006 : Header oldCount := ⟨418,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .edge 8 20, .empty, .edge 9 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row007 : Header oldCount := ⟨419,#[.triangle 0 1 15, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 7 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .triangle 22 23 15]⟩
private def row008 : Header oldCount := ⟨422,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .edge 9 20, .empty, .empty, .single 10, .triangle 11 22 23, .edge 0 23, .edge 20 22]⟩
private def row009 : Header oldCount := ⟨423,#[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .edge 9 19, .empty, .empty, .triangle 10 11 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .edge 19 21]⟩
private def row010 : Header oldCount := ⟨426,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 4 19, .triangle 7 19 20, .empty, .triangle 8 20 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row011 : Header oldCount := ⟨428,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .edge 19 21]⟩
private def row012 : Header oldCount := ⟨430,#[.empty, .single 24, .single 17, .empty, .empty, .edge 3 18, .empty, .triangle 5 18 19, .triangle 18 19 24, .edge 8 19, .empty, .empty, .empty, .empty, .empty, .edge 10 22, .empty, .triangle 12 22 23, .triangle 22 23 24, .edge 0 23, .empty]⟩
private def row013 : Header oldCount := ⟨431,#[.empty, .empty, .triangle 1 2 16, .triangle 2 16 17, .edge 4 17, .empty, .empty, .empty, .empty, .single 20, .empty, .edge 9 22, .triangle 12 22 23, .edge 0 23, .edge 23 16]⟩
private def row014 : Header oldCount := ⟨435,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .edge 18 20]⟩
private def row015 : Header oldCount := ⟨436,#[.empty, .empty, .edge 3 18, .empty, .triangle 6 18 19, .triangle 18 19 24, .edge 8 19, .empty, .empty, .empty, .empty, .empty, .edge 10 22, .empty, .triangle 12 22 23, .triangle 22 23 24, .edge 0 23, .empty, .empty, .empty]⟩
private def row016 : Header oldCount := ⟨437,#[.triangle 0 1 15, .empty, .empty, .edge 2 17, .edge 4 17, .empty, .empty, .empty, .empty, .empty, .empty, .edge 9 22, .triangle 12 22 23, .triangle 0 23 15, .edge 15 17]⟩
private def row017 : Header oldCount := ⟨439,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .empty, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .triangle 19 20 21]⟩
private def row018 : Header oldCount := ⟨440,#[.empty, .empty, .empty, .empty, .triangle 2 3 17, .triangle 3 17 18, .triangle 5 18 19, .empty, .triangle 6 19 20, .triangle 9 20 21, .edge 12 21, .empty, .empty, .empty, .edge 17 19]⟩
private def row019 : Header oldCount := ⟨443,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .edge 10 20, .empty, .empty, .empty, .edge 12 23, .edge 0 23, .edge 17 19]⟩
private def row020 : Header oldCount := ⟨446,#[.empty, .empty, .empty, .empty, .triangle 2 3 17, .triangle 3 17 18, .triangle 5 18 19, .triangle 7 19 20, .edge 10 20, .empty, .empty, .empty, .edge 12 23, .edge 0 23, .edge 17 19]⟩
private def row021 : Header oldCount := ⟨449,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .triangle 20 21 22]⟩
private def row022 : Header oldCount := ⟨451,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .empty, .triangle 8 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .edge 18 20]⟩
private def row023 : Header oldCount := ⟨452,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .edge 6 18, .empty, .empty, .triangle 7 8 20, .triangle 8 20 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 18 20]⟩
private def row024 : Header oldCount := ⟨456,#[.empty, .empty, .empty, .edge 2 17, .edge 4 17, .empty, .edge 5 19, .triangle 7 19 20, .edge 10 20, .empty, .empty, .empty, .edge 12 23, .edge 0 23, .edge 17 19]⟩
private def row025 : Header oldCount := ⟨462,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 4 19, .triangle 7 19 20, .edge 9 20, .empty, .edge 10 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row026 : Header oldCount := ⟨463,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 10 11 21, .empty, .empty, .edge 12 23, .edge 0 23, .edge 21 23]⟩
private def row027 : Header oldCount := ⟨465,#[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 4 19, .triangle 6 19 20, .triangle 8 20 21, .empty, .triangle 9 21 22, .triangle 12 22 23, .edge 0 23, .edge 19 21]⟩
private def row028 : Header oldCount := ⟨466,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .empty, .triangle 8 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .triangle 20 21 22]⟩
private def row029 : Header oldCount := ⟨467,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .edge 9 20, .empty, .edge 10 22, .triangle 13 22 23, .edge 0 23, .edge 20 22]⟩
private def row030 : Header oldCount := ⟨469,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 7 8 20, .triangle 8 20 21, .triangle 10 21 22, .empty, .triangle 11 22 23, .edge 0 23, .edge 20 22]⟩
private def row031 : Header oldCount := ⟨470,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 7 8 20, .triangle 8 20 21, .triangle 10 21 22, .triangle 13 22 23, .edge 0 23, .triangle 20 21 22]⟩
private def row032 : Header oldCount := ⟨471,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .empty, .triangle 10 21 22, .triangle 13 22 23, .edge 0 23, .triangle 21 22 23]⟩
private def row033 : Header oldCount := ⟨472,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .edge 11 21, .empty, .edge 12 23, .edge 0 23, .edge 21 23]⟩
private def row034 : Header oldCount := ⟨473,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .triangle 6 7 19, .single 19, .empty, .edge 8 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 19 21]⟩
private def row035 : Header oldCount := ⟨475,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .empty, .triangle 6 19 20, .triangle 9 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .triangle 19 20 21]⟩
private def row036 : Header oldCount := ⟨476,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 8 19 20, .triangle 8 9 20, .empty, .empty, .edge 10 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row037 : Header oldCount := ⟨477,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .edge 10 20, .empty, .empty, .triangle 11 12 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row038 : Header oldCount := ⟨479,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 8 19 20, .edge 10 20, .empty, .single 22, .triangle 11 12 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row039 : Header oldCount := ⟨480,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .empty, .triangle 8 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row040 : Header oldCount := ⟨482,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .edge 9 20, .empty, .edge 10 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row041 : Header oldCount := ⟨484,#[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 9 19 20, .triangle 9 10 20, .edge 10 20, .empty, .edge 11 22, .triangle 13 22 23, .edge 0 23, .edge 20 22]⟩
private def row042 : Header oldCount := ⟨486,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .edge 19 21]⟩
private def row043 : Header oldCount := ⟨490,#[.triangle 0 1 15, .empty, .empty, .empty, .empty, .empty, .empty, .edge 4 19, .triangle 6 19 20, .triangle 8 20 21, .triangle 10 21 22, .edge 13 22, .empty, .edge 22 15]⟩
private def row044 : Header oldCount := ⟨492,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .edge 8 19, .empty, .empty, .triangle 9 10 21, .triangle 10 21 22, .triangle 13 22 23, .edge 0 23, .edge 19 21]⟩
private def row045 : Header oldCount := ⟨496,#[.empty, .empty, .empty, .empty, .empty, .empty, .triangle 3 4 18, .triangle 4 18 19, .triangle 6 19 20, .triangle 8 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .edge 18 20]⟩
private def row046 : Header oldCount := ⟨498,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .edge 7 19, .empty, .edge 8 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .edge 19 21]⟩
private def row047 : Header oldCount := ⟨501,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .edge 5 18, .empty, .edge 6 20, .triangle 8 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .edge 18 20]⟩
private def row048 : Header oldCount := ⟨503,#[.empty, .empty, .empty, .empty, .empty, .empty, .triangle 3 4 18, .edge 4 19, .triangle 6 19 20, .triangle 8 20 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 18 20]⟩
private def row049 : Header oldCount := ⟨504,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .edge 5 18, .empty, .edge 6 20, .triangle 9 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .edge 18 20]⟩
private def row050 : Header oldCount := ⟨510,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .empty, .triangle 5 18 19, .triangle 18 19 24, .edge 7 19, .empty, .empty, .empty, .empty, .empty, .edge 9 22, .empty, .triangle 11 22 23, .triangle 22 23 24, .edge 0 23, .empty]⟩
private def row051 : Header oldCount := ⟨512,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 7 8 20, .triangle 8 20 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 20 22]⟩
private def row052 : Header oldCount := ⟨513,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .edge 8 19, .empty, .empty, .triangle 9 10 21, .triangle 10 21 22, .triangle 12 22 23, .edge 0 23, .edge 19 21]⟩
private def row053 : Header oldCount := ⟨514,#[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 5 6 19, .triangle 6 19 20, .triangle 8 20 21, .triangle 11 21 22, .triangle 13 22 23, .edge 0 23, .triangle 19 20 21]⟩
private def row054 : Header oldCount := ⟨515,#[.empty, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 4 5 18, .triangle 5 18 19, .triangle 7 19 20, .empty, .triangle 8 20 21, .edge 12 21, .empty, .empty, .single 15, .triangle 18 19 20]⟩
private def row055 : Header oldCount := ⟨519,#[.empty, .empty, .empty, .empty, .empty, .empty, .triangle 3 4 18, .triangle 4 18 19, .triangle 6 19 20, .triangle 8 20 21, .triangle 11 21 22, .empty, .triangle 12 22 23, .edge 0 23, .triangle 18 19 20]⟩

@[no_expose] def rows : List (Header oldCount) := [row000, row001, row002, row003, row004, row005, row006, row007, row008, row009, row010, row011, row012, row013, row014, row015, row016, row017, row018, row019, row020, row021, row022, row023, row024, row025, row026, row027, row028, row029, row030, row031, row032, row033, row034, row035, row036, row037, row038, row039, row040, row041, row042, row043, row044, row045, row046, row047, row048, row049, row050, row051, row052, row053, row054, row055]

theorem actual_check : ((fun xs : List (Header oldCount) => xs.all (PriceModel.Header.checked old))) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.NonWheel.Headers.OldHeaders.Block001
