module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Transport
meta import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Headers.EightAnnulus.Block000
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport

private def row00 : Header := ⟨1,#[.empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row01 : Header := ⟨9,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]⟩
private def row02 : Header := ⟨11,#[.empty, .empty, .edge 1 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row03 : Header := ⟨15,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row04 : Header := ⟨16,#[.empty, .empty, .empty, .edge 2 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row05 : Header := ⟨17,#[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]⟩
private def row06 : Header := ⟨18,#[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]⟩
private def row07 : Header := ⟨20,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row08 : Header := ⟨32,#[.empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row09 : Header := ⟨45,#[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row10 : Header := ⟨49,#[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]⟩
private def row11 : Header := ⟨61,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row12 : Header := ⟨63,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]⟩
private def row13 : Header := ⟨64,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .empty, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .empty, .empty, .triangle 14 0 22, .empty]⟩
private def row14 : Header := ⟨65,#[.empty, .triangle 0 1 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .empty, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .edge 0 22]⟩
private def row15 : Header := ⟨71,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]⟩
private def row16 : Header := ⟨72,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row17 : Header := ⟨73,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]⟩
private def row18 : Header := ⟨74,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row19 : Header := ⟨75,#[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row20 : Header := ⟨78,#[.edge 0 16, .triangle 3 16 17, .edge 5 17, .empty, .empty, .empty, .edge 7 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row21 : Header := ⟨79,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row22 : Header := ⟨80,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]⟩
private def row23 : Header := ⟨82,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row24 : Header := ⟨83,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .edge 7 18, .empty, .empty, .empty, .edge 9 21, .triangle 11 21 22, .edge 0 22]⟩
private def row25 : Header := ⟨84,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .edge 7 18, .empty, .empty, .empty, .edge 9 21, .triangle 12 21 22, .edge 0 22]⟩
private def row26 : Header := ⟨85,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]⟩
private def row27 : Header := ⟨86,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row28 : Header := ⟨87,#[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .edge 9 19, .empty, .empty, .empty, .edge 11 22, .edge 0 22]⟩
private def row29 : Header := ⟨98,#[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row30 : Header := ⟨99,#[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]⟩
private def row31 : Header := ⟨105,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row32 : Header := ⟨109,#[.empty, .single 15, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]⟩
private def row33 : Header := ⟨110,#[.empty, .empty, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 21 22, .empty, .empty, .triangle 23 16 17]⟩
private def row34 : Header := ⟨111,#[.empty, .empty, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 16 17, .triangle 23 17 18, .empty, .triangle 23 19 20]⟩
private def row35 : Header := ⟨112,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]⟩

@[no_expose] def rows : List Header := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport.Header => l.all DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport.Header.check) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Headers.EightAnnulus.Block000
