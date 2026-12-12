module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block012
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨54559,.source ⟨26, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row01 : Spelling := ⟨54563,.source ⟨27, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row02 : Spelling := ⟨54659,.source ⟨28, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 0, 0, 22, 0, 0]⟩⟩⟩
private def row03 : Spelling := ⟨55159,.window [.rise 8, .rise 9, .same 10 0 7, .rise 0, .rise 1, .linked 2 8 2 3]⟩
private def row04 : Spelling := ⟨57039,.window [.rise 7, .linked 8 0 6 7, .linked 0 6 1 2, .rise 6]⟩
private def row05 : Spelling := ⟨57043,.window [.rise 7, .linked 8 0 6 7, .linked 0 6 1 2, .rise 6]⟩
private def row06 : Spelling := ⟨57059,.window [.rise 9, .same 10 0 7, .linked 0 6 1 2, .rise 6, .rise 7, .rise 8]⟩
private def row07 : Spelling := ⟨57159,.window [.same 10 0 7, .linked 0 6 1 2, .same 6 9 4, .rise 9]⟩
private def row08 : Spelling := ⟨57659,.window [.rise 0, .rise 1, .linked 2 8 2 3, .rise 8, .rise 9, .same 10 0 7]⟩
private def row09 : Spelling := ⟨60159,.window [.rise 14, .linked 0 7 1 2, .linked 7 14 2 1]⟩
private def row10 : Spelling := ⟨66419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row11 : Spelling := ⟨66439,.window [.rise 7, .linked 8 0 6 7, .same 0 4 1, .rise 4, .rise 5, .rise 6]⟩
private def row12 : Spelling := ⟨66459,.window [.same 0 4 1, .rise 4, .rise 5, .same 6 10 5, .same 10 0 7]⟩
private def row13 : Spelling := ⟨66539,.window [.rise 7, .linked 8 0 6 7, .same 0 4 1, .rise 4, .rise 5, .rise 6]⟩
private def row14 : Spelling := ⟨66559,.window [.rise 5, .rise 6, .rise 7, .rise 8, .rise 9, .same 10 0 7, .same 0 4 1, .rise 4]⟩
private def row15 : Spelling := ⟨66659,.window [.same 0 4 1, .rise 4, .same 5 9 4, .rise 9, .same 10 0 7]⟩
private def row16 : Spelling := ⟨67039,.window [.linked 8 0 6 7, .same 0 4 1, .same 4 7 3, .rise 7]⟩
private def row17 : Spelling := ⟨67059,.window [.same 10 0 7, .same 0 4 1, .same 4 7 3, .rise 7, .rise 8, .rise 9]⟩
private def row18 : Spelling := ⟨69539,.window [.rise 7, .linked 8 0 6 7, .linked 0 6 1 2, .rise 6]⟩
private def row19 : Spelling := ⟨97699,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row20 : Spelling := ⟨97719,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row21 : Spelling := ⟨97723,.window [.linked 12 4 6 5, .rise 4, .linked 5 12 5 6]⟩
private def row22 : Spelling := ⟨97739,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .same 4 9 5, .rise 9]⟩
private def row23 : Spelling := ⟨97799,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row24 : Spelling := ⟨97819,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row25 : Spelling := ⟨97823,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row26 : Spelling := ⟨97839,.window [.linked 3 9 4 5, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row27 : Spelling := ⟨97843,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row28 : Spelling := ⟨97847,.window [.linked 13 5 6 5, .rise 5, .linked 6 13 5 6]⟩
private def row29 : Spelling := ⟨97859,.window [.rise 2, .linked 3 10 4 5, .linked 10 1 7 0, .rise 1]⟩
private def row30 : Spelling := ⟨97863,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row31 : Spelling := ⟨97919,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row32 : Spelling := ⟨97923,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row33 : Spelling := ⟨97939,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row34 : Spelling := ⟨97943,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row35 : Spelling := ⟨97959,.window [.rise 2, .linked 3 10 4 5, .linked 10 1 7 0, .rise 1]⟩
private def row36 : Spelling := ⟨98039,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row37 : Spelling := ⟨98299,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row38 : Spelling := ⟨98319,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row39 : Spelling := ⟨98323,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row40 : Spelling := ⟨98339,.window [.rise 1, .rise 2, .rise 3, .rise 4, .same 5 9 5, .rise 9, .same 10 0 7, .rise 0]⟩
private def row41 : Spelling := ⟨98343,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row42 : Spelling := ⟨98347,.window [.linked 13 5 6 5, .rise 5, .linked 6 13 5 6]⟩
private def row43 : Spelling := ⟨98359,.window [.rise 4, .same 5 10 5, .linked 10 1 7 0, .rise 1, .rise 2, .rise 3]⟩
private def row44 : Spelling := ⟨98363,.window [.rise 1, .rise 2, .rise 3, .rise 4, .same 5 10 5, .rise 10, .same 11 0 7, .rise 0]⟩
private def row45 : Spelling := ⟨98367,.window [.linked 13 5 6 5, .rise 5, .linked 6 13 5 6]⟩
private def row46 : Spelling := ⟨98419,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row47 : Spelling := ⟨98423,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row48 : Spelling := ⟨98439,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row49 : Spelling := ⟨98443,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row50 : Spelling := ⟨98447,.source ⟨175, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row51 : Spelling := ⟨98459,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row52 : Spelling := ⟨98463,.source ⟨30, ⟨⟨5,true⟩,#[0, 0, 0, 0, 22, 21, 20, 19, 0, 0]⟩⟩⟩
private def row53 : Spelling := ⟨98467,.source ⟨174, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row54 : Spelling := ⟨98483,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row55 : Spelling := ⟨98487,.source ⟨175, ⟨⟨5,true⟩,#[0, 0, 0, 0, 0, 0, 21, 20, 19, 0]⟩⟩⟩
private def row56 : Spelling := ⟨98539,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row57 : Spelling := ⟨98543,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row58 : Spelling := ⟨98547,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row59 : Spelling := ⟨98559,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row60 : Spelling := ⟨98563,.source ⟨29, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row61 : Spelling := ⟨98567,.source ⟨30, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row62 : Spelling := ⟨98583,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row63 : Spelling := ⟨98659,.window [.rise 0, .rise 1, .linked 2 9 3 4, .rise 9, .same 10 0 7]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block012
