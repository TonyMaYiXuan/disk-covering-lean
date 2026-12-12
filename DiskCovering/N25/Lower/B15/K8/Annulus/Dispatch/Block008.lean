module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block008
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨35859,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .rise 4, .same 5 10 5]⟩
private def row01 : Spelling := ⟨35863,.window [.rise 1, .rise 2, .rise 3, .rise 4, .same 5 10 5, .rise 10, .same 11 0 7, .rise 0]⟩
private def row02 : Spelling := ⟨35867,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row03 : Spelling := ⟨35919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row04 : Spelling := ⟨35923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row05 : Spelling := ⟨35939,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row06 : Spelling := ⟨35943,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row07 : Spelling := ⟨35947,.source ⟨175, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row08 : Spelling := ⟨35959,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row09 : Spelling := ⟨35963,.source ⟨30, ⟨⟨5,true⟩,#[0, 0, 0, 0, 22, 21, 20, 19, 0, 0]⟩⟩⟩
private def row10 : Spelling := ⟨35967,.source ⟨174, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row11 : Spelling := ⟨35983,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row12 : Spelling := ⟨35987,.source ⟨175, ⟨⟨5,true⟩,#[0, 0, 0, 0, 0, 0, 21, 20, 19, 0]⟩⟩⟩
private def row13 : Spelling := ⟨36039,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row14 : Spelling := ⟨36043,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row15 : Spelling := ⟨36047,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row16 : Spelling := ⟨36059,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row17 : Spelling := ⟨36063,.source ⟨29, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row18 : Spelling := ⟨36067,.source ⟨30, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row19 : Spelling := ⟨36083,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row20 : Spelling := ⟨36087,.source ⟨174, ⟨⟨5,true⟩,#[0, 0, 0, 0, 0, 0, 21, 20, 19, 0]⟩⟩⟩
private def row21 : Spelling := ⟨36107,.window [.rise 4, .linked 5 12 4 5, .linked 12 4 5 4]⟩
private def row22 : Spelling := ⟨36159,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row23 : Spelling := ⟨36163,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row24 : Spelling := ⟨36167,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row25 : Spelling := ⟨36183,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row26 : Spelling := ⟨36187,.source ⟨175, ⟨⟨3,true⟩,#[0, 0, 0, 0, 0, 0, 20, 19, 18, 0]⟩⟩⟩
private def row27 : Spelling := ⟨36207,.window [.rise 4, .linked 5 12 4 5, .linked 12 4 5 4]⟩
private def row28 : Spelling := ⟨36419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row29 : Spelling := ⟨36423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row30 : Spelling := ⟨36439,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row31 : Spelling := ⟨36443,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row32 : Spelling := ⟨36447,.window [.rise 1, .same 2 6 3, .linked 6 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row33 : Spelling := ⟨36459,.window [.rise 0, .rise 1, .same 2 6 3, .same 6 10 5, .same 10 0 7]⟩
private def row34 : Spelling := ⟨36463,.window [.same 6 10 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row35 : Spelling := ⟨36467,.window [.rise 1, .same 2 6 3, .linked 6 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row36 : Spelling := ⟨36483,.window [.rise 0, .rise 1, .same 2 6 3, .same 6 11 5, .same 11 0 7]⟩
private def row37 : Spelling := ⟨36487,.window [.rise 1, .same 2 6 3, .linked 6 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row38 : Spelling := ⟨36539,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row39 : Spelling := ⟨36543,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row40 : Spelling := ⟨36547,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row41 : Spelling := ⟨36559,.window [.rise 8, .rise 9, .same 10 0 7, .rise 0, .rise 1, .linked 2 8 3 4]⟩
private def row42 : Spelling := ⟨36563,.source ⟨8, ⟨⟨0,false⟩,#[0, 0, 0, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row43 : Spelling := ⟨36567,.source ⟨29, ⟨⟨3,true⟩,#[0, 0, 0, 0, 21, 20, 19, 18, 0, 0]⟩⟩⟩
private def row44 : Spelling := ⟨36583,.window [.rise 6, .same 7 11 5, .same 11 0 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row45 : Spelling := ⟨36587,.source ⟨30, ⟨⟨13,false⟩,#[0, 0, 0, 0, 18, 19, 20, 21, 0, 0]⟩⟩⟩
private def row46 : Spelling := ⟨36607,.window [.rise 13, .rise 14, .rise 0, .rise 1, .same 2 6 3, .rise 6, .same 7 12 5, .rise 12]⟩
private def row47 : Spelling := ⟨36659,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row48 : Spelling := ⟨36663,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row49 : Spelling := ⟨36667,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row50 : Spelling := ⟨36683,.window [.rise 9, .rise 10, .same 11 0 7, .rise 0, .rise 1, .linked 2 9 3 4]⟩
private def row51 : Spelling := ⟨36687,.source ⟨174, ⟨⟨3,true⟩,#[0, 0, 0, 0, 0, 0, 20, 19, 18, 0]⟩⟩⟩
private def row52 : Spelling := ⟨36707,.source ⟨0, ⟨⟨3,true⟩,#[0, 0, 0, 0, 0, 20, 19, 18, 0, 0]⟩⟩⟩
private def row53 : Spelling := ⟨36783,.window [.rise 2, .linked 3 10 3 4, .linked 10 2 4 3]⟩
private def row54 : Spelling := ⟨36787,.window [.rise 2, .linked 3 10 3 4, .linked 10 2 4 3]⟩
private def row55 : Spelling := ⟨37039,.window [.rise 0, .rise 1, .same 2 7 3, .rise 7, .linked 8 0 6 7]⟩
private def row56 : Spelling := ⟨37043,.window [.rise 0, .rise 1, .same 2 7 3, .rise 7, .linked 8 0 6 7]⟩
private def row57 : Spelling := ⟨37047,.window [.rise 0, .rise 1, .same 2 7 3, .rise 7, .linked 8 0 6 7]⟩
private def row58 : Spelling := ⟨37059,.window [.rise 0, .rise 1, .same 2 7 3, .same 7 10 5, .same 10 0 7]⟩
private def row59 : Spelling := ⟨37063,.window [.rise 7, .rise 8, .linked 9 0 6 7, .rise 0, .rise 1, .same 2 7 3]⟩
private def row60 : Spelling := ⟨37067,.window [.rise 1, .same 2 7 3, .linked 7 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row61 : Spelling := ⟨37083,.window [.rise 0, .rise 1, .same 2 7 3, .same 7 11 5, .same 11 0 7]⟩
private def row62 : Spelling := ⟨37087,.window [.rise 1, .same 2 7 3, .linked 7 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row63 : Spelling := ⟨37107,.window [.rise 0, .rise 1, .same 2 7 3, .same 7 12 5, .same 12 0 7]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block008
