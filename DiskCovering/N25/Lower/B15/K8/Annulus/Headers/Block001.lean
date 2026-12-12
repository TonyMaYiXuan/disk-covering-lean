module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Transport
meta import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Headers.EightAnnulus.Block001
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport

private def row00 : Header := ⟨113,#[.empty, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]⟩
private def row01 : Header := ⟨114,#[.empty, .triangle 1 15 16, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]⟩
private def row02 : Header := ⟨115,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 18 19, .empty, .triangle 23 20 21, .triangle 23 21 22]⟩
private def row03 : Header := ⟨116,#[.triangle 0 1 15, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 15 16, .empty, .triangle 23 17 18, .triangle 23 18 19]⟩
private def row04 : Header := ⟨117,#[.empty, .triangle 1 15 16, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]⟩
private def row05 : Header := ⟨118,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]⟩
private def row06 : Header := ⟨119,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22, .empty, .empty, .triangle 17 18 24, .empty, .empty, .empty, .triangle 21 22 24, .empty, .empty, .empty]⟩
private def row07 : Header := ⟨120,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]⟩
private def row08 : Header := ⟨121,#[.empty, .empty, .empty, .empty, .triangle 2 3 17, .empty, .triangle 4 17 18, .empty, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .empty]⟩
private def row09 : Header := ⟨122,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]⟩
private def row10 : Header := ⟨123,#[.triangle 0 1 15, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 22 15, .empty, .empty, .triangle 23 17 18]⟩
private def row11 : Header := ⟨124,#[.triangle 0 1 15, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .triangle 23 21 22, .triangle 23 22 15]⟩
private def row12 : Header := ⟨125,#[.empty, .triangle 1 15 16, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .triangle 23 17 18, .empty, .triangle 23 19 20]⟩
private def row13 : Header := ⟨126,#[.empty, .empty, .triangle 1 2 16, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 21 22, .empty, .empty, .triangle 23 16 17]⟩
private def row14 : Header := ⟨127,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row15 : Header := ⟨128,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]⟩
private def row16 : Header := ⟨129,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row17 : Header := ⟨130,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]⟩
private def row18 : Header := ⟨131,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row19 : Header := ⟨132,#[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]⟩
private def row20 : Header := ⟨133,#[.empty, .empty, .empty, .edge 2 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]⟩
private def row21 : Header := ⟨137,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15]⟩
private def row22 : Header := ⟨139,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .triangle 0 22 15]⟩
private def row23 : Header := ⟨141,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .triangle 0 22 15]⟩
private def row24 : Header := ⟨142,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 21 22, .empty, .triangle 23 15 16, .triangle 23 16 17]⟩
private def row25 : Header := ⟨143,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]⟩
private def row26 : Header := ⟨144,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]⟩
private def row27 : Header := ⟨145,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]⟩
private def row28 : Header := ⟨146,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]⟩
private def row29 : Header := ⟨147,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .triangle 16 17 24, .triangle 17 18 24, .triangle 18 19 23, .triangle 19 20 23, .empty, .triangle 21 22 23, .triangle 22 15 24, .triangle 18 23 24, .triangle 22 23 24]⟩
private def row30 : Header := ⟨148,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .empty, .empty, .triangle 18 19 24, .triangle 19 20 24, .triangle 20 21 24, .triangle 21 22 24, .triangle 22 15 24, .empty, .empty]⟩
private def row31 : Header := ⟨149,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]⟩
private def row32 : Header := ⟨150,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]⟩
private def row33 : Header := ⟨151,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 22 15, .empty, .triangle 23 16 17, .triangle 23 17 18]⟩
private def row34 : Header := ⟨152,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]⟩
private def row35 : Header := ⟨153,#[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .triangle 23 21 22, .triangle 23 22 15]⟩

@[no_expose] def rows : List Header := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport.Header => l.all DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport.Header.check) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Headers.EightAnnulus.Block001
