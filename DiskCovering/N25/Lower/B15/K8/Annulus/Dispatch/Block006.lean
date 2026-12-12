module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block006
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨27107,.window [.linked 0 7 2 3, .same 7 12 5, .same 12 0 7]⟩
private def row01 : Spelling := ⟨27159,.window [.rise 1, .rise 2, .linked 3 9 3 4, .rise 9, .same 10 0 7, .rise 0]⟩
private def row02 : Spelling := ⟨27163,.window [.rise 8, .linked 9 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row03 : Spelling := ⟨27167,.window [.rise 8, .linked 9 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row04 : Spelling := ⟨27171,.window [.rise 14, .linked 0 7 2 3, .rise 7, .rise 8, .same 9 14 6]⟩
private def row05 : Spelling := ⟨27183,.window [.rise 10, .same 11 0 7, .linked 0 7 2 3, .rise 7, .rise 8, .rise 9]⟩
private def row06 : Spelling := ⟨27187,.source ⟨174, ⟨⟨1,true⟩,#[0, 0, 0, 0, 0, 0, 19, 18, 17, 0]⟩⟩⟩
private def row07 : Spelling := ⟨27207,.window [.rise 13, .rise 14, .linked 0 7 2 3, .rise 7, .same 8 12 5, .rise 12]⟩
private def row08 : Spelling := ⟨27283,.window [.rise 1, .rise 2, .linked 3 10 3 4, .rise 10, .same 11 0 7, .rise 0]⟩
private def row09 : Spelling := ⟨27287,.source ⟨0, ⟨⟨1,true⟩,#[0, 0, 0, 0, 0, 19, 18, 17, 0, 0]⟩⟩⟩
private def row10 : Spelling := ⟨27307,.source ⟨0, ⟨⟨1,true⟩,#[0, 0, 0, 0, 0, 19, 18, 17, 0, 0]⟩⟩⟩
private def row11 : Spelling := ⟨27407,.window [.rise 3, .linked 4 11 3 4, .linked 11 3 4 3]⟩
private def row12 : Spelling := ⟨27659,.window [.linked 1 8 2 3, .linked 8 0 3 2, .rise 0]⟩
private def row13 : Spelling := ⟨27663,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row14 : Spelling := ⟨27667,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row15 : Spelling := ⟨27671,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row16 : Spelling := ⟨27683,.window [.linked 1 8 2 3, .linked 8 0 3 2, .rise 0]⟩
private def row17 : Spelling := ⟨27687,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row18 : Spelling := ⟨27707,.window [.linked 1 8 2 3, .linked 8 0 3 2, .rise 0]⟩
private def row19 : Spelling := ⟨27783,.window [.linked 8 0 3 2, .rise 0, .linked 1 8 2 3]⟩
private def row20 : Spelling := ⟨27787,.window [.linked 8 0 3 2, .rise 0, .linked 1 8 2 3]⟩
private def row21 : Spelling := ⟨27807,.window [.linked 8 0 3 2, .rise 0, .linked 1 8 2 3]⟩
private def row22 : Spelling := ⟨27907,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row23 : Spelling := ⟨28919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row24 : Spelling := ⟨28923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row25 : Spelling := ⟨28939,.window [.linked 8 0 6 7, .same 0 5 2, .same 5 7 4, .rise 7]⟩
private def row26 : Spelling := ⟨28943,.window [.linked 8 0 6 7, .same 0 5 2, .same 5 7 4, .rise 7]⟩
private def row27 : Spelling := ⟨28947,.window [.same 0 5 2, .rise 5, .rise 6, .rise 7, .linked 8 0 6 7]⟩
private def row28 : Spelling := ⟨28959,.window [.same 0 5 2, .linked 5 10 4 5, .same 10 0 7]⟩
private def row29 : Spelling := ⟨28963,.window [.same 0 5 2, .rise 5, .same 6 10 5, .rise 10, .same 11 0 7]⟩
private def row30 : Spelling := ⟨28967,.window [.rise 13, .rise 14, .same 0 5 2, .rise 5, .linked 6 13 5 6]⟩
private def row31 : Spelling := ⟨28971,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row32 : Spelling := ⟨28983,.window [.same 0 5 2, .linked 5 11 4 5, .same 11 0 7]⟩
private def row33 : Spelling := ⟨28987,.window [.rise 13, .rise 14, .same 0 5 2, .rise 5, .linked 6 13 5 6]⟩
private def row34 : Spelling := ⟨29039,.window [.same 0 5 2, .same 5 8 4, .linked 8 0 6 7]⟩
private def row35 : Spelling := ⟨29043,.window [.same 0 5 2, .same 5 8 4, .linked 8 0 6 7]⟩
private def row36 : Spelling := ⟨29047,.window [.same 0 5 2, .same 5 8 4, .linked 8 0 6 7]⟩
private def row37 : Spelling := ⟨29059,.window [.same 0 5 2, .linked 5 10 4 5, .same 10 0 7]⟩
private def row38 : Spelling := ⟨29063,.window [.linked 9 0 6 7, .same 0 5 2, .same 5 8 4, .rise 8]⟩
private def row39 : Spelling := ⟨29067,.window [.linked 9 0 6 7, .same 0 5 2, .same 5 8 4, .rise 8]⟩
private def row40 : Spelling := ⟨29071,.window [.linked 0 6 2 3, .rise 6, .linked 7 14 5 6, .rise 14]⟩
private def row41 : Spelling := ⟨29083,.window [.same 0 5 2, .linked 5 11 4 5, .same 11 0 7]⟩
private def row42 : Spelling := ⟨29087,.window [.rise 14, .same 0 5 2, .linked 5 11 4 5, .rise 11, .rise 12, .rise 13]⟩
private def row43 : Spelling := ⟨29107,.window [.same 0 5 2, .linked 5 12 4 5, .same 12 0 7]⟩
private def row44 : Spelling := ⟨29159,.window [.same 0 5 2, .same 5 9 4, .linked 9 0 6 7]⟩
private def row45 : Spelling := ⟨29163,.window [.same 0 5 2, .same 5 9 4, .linked 9 0 6 7]⟩
private def row46 : Spelling := ⟨29167,.window [.same 0 5 2, .same 5 9 4, .linked 9 0 6 7]⟩
private def row47 : Spelling := ⟨29171,.window [.same 0 5 2, .same 5 9 4, .linked 9 0 6 7]⟩
private def row48 : Spelling := ⟨29183,.window [.same 0 5 2, .linked 5 11 4 5, .same 11 0 7]⟩
private def row49 : Spelling := ⟨29187,.window [.rise 14, .same 0 5 2, .linked 5 11 4 5, .rise 11, .rise 12, .rise 13]⟩
private def row50 : Spelling := ⟨29207,.window [.same 0 5 2, .linked 5 12 4 5, .same 12 0 7]⟩
private def row51 : Spelling := ⟨29283,.window [.same 0 5 2, .same 5 10 4, .linked 10 0 6 7]⟩
private def row52 : Spelling := ⟨29287,.window [.same 0 5 2, .same 5 10 4, .linked 10 0 6 7]⟩
private def row53 : Spelling := ⟨29307,.window [.same 0 5 2, .linked 5 12 4 5, .same 12 0 7]⟩
private def row54 : Spelling := ⟨29539,.window [.linked 8 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row55 : Spelling := ⟨29543,.window [.linked 8 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row56 : Spelling := ⟨29547,.window [.linked 0 7 2 3, .rise 7, .linked 8 0 6 7]⟩
private def row57 : Spelling := ⟨29559,.window [.linked 0 7 2 3, .same 7 10 5, .same 10 0 7]⟩
private def row58 : Spelling := ⟨29563,.window [.linked 9 0 6 7, .linked 0 7 2 3, .rise 7, .rise 8]⟩
private def row59 : Spelling := ⟨29567,.window [.rise 14, .linked 0 7 2 3, .linked 7 13 5 6, .rise 13]⟩
private def row60 : Spelling := ⟨29571,.window [.rise 14, .linked 0 7 2 3, .linked 7 14 5 6]⟩
private def row61 : Spelling := ⟨29583,.window [.linked 0 7 2 3, .same 7 11 5, .same 11 0 7]⟩
private def row62 : Spelling := ⟨29587,.window [.rise 14, .linked 0 7 2 3, .linked 7 13 5 6, .rise 13]⟩
private def row63 : Spelling := ⟨29607,.window [.linked 0 7 2 3, .same 7 12 5, .same 12 0 7]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block006
