module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block011
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨45159,.window [.rise 0, .linked 1 8 2 3, .rise 8, .rise 9, .same 10 0 7]⟩
private def row01 : Spelling := ⟨45163,.window [.linked 9 0 6 7, .rise 0, .linked 1 8 2 3, .rise 8]⟩
private def row02 : Spelling := ⟨45183,.window [.rise 9, .rise 10, .same 11 0 7, .rise 0, .linked 1 8 2 3, .rise 8]⟩
private def row03 : Spelling := ⟨45283,.window [.same 11 0 7, .rise 0, .linked 1 8 2 3, .rise 8, .rise 9, .rise 10]⟩
private def row04 : Spelling := ⟨45783,.window [.linked 2 9 2 3, .linked 9 1 3 2, .rise 1]⟩
private def row05 : Spelling := ⟨50799,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row06 : Spelling := ⟨50819,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row07 : Spelling := ⟨50823,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row08 : Spelling := ⟨50839,.window [.rise 1, .rise 2, .rise 3, .rise 4, .same 5 9 5, .rise 9, .same 10 0 7, .rise 0]⟩
private def row09 : Spelling := ⟨50843,.window [.rise 12, .rise 13, .same 14 3 1, .rise 3, .rise 4, .linked 5 12 5 6]⟩
private def row10 : Spelling := ⟨50859,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .rise 4, .same 5 10 5]⟩
private def row11 : Spelling := ⟨50863,.window [.linked 5 12 5 6, .rise 12, .rise 13, .same 14 3 1, .rise 3, .rise 4]⟩
private def row12 : Spelling := ⟨50919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row13 : Spelling := ⟨50923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row14 : Spelling := ⟨50939,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row15 : Spelling := ⟨50943,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row16 : Spelling := ⟨50959,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row17 : Spelling := ⟨50963,.source ⟨30, ⟨⟨5,true⟩,#[0, 0, 0, 0, 22, 21, 20, 19, 0, 0]⟩⟩⟩
private def row18 : Spelling := ⟨50983,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row19 : Spelling := ⟨51039,.window [.rise 3, .same 4 8 4, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row20 : Spelling := ⟨51043,.window [.rise 3, .same 4 8 4, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row21 : Spelling := ⟨51059,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row22 : Spelling := ⟨51063,.source ⟨29, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row23 : Spelling := ⟨51083,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row24 : Spelling := ⟨51159,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .same 4 9 4, .rise 9]⟩
private def row25 : Spelling := ⟨51163,.window [.rise 3, .same 4 9 4, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row26 : Spelling := ⟨51183,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row27 : Spelling := ⟨51419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row28 : Spelling := ⟨51423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row29 : Spelling := ⟨51439,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row30 : Spelling := ⟨51443,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row31 : Spelling := ⟨51459,.window [.rise 1, .rise 2, .rise 3, .rise 4, .rise 5, .same 6 10 5, .same 10 0 7, .rise 0]⟩
private def row32 : Spelling := ⟨51463,.source ⟨11, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row33 : Spelling := ⟨51483,.window [.rise 1, .rise 2, .rise 3, .rise 4, .rise 5, .same 6 11 5, .same 11 0 7, .rise 0]⟩
private def row34 : Spelling := ⟨51539,.source ⟨178, ⟨⟨0,false⟩,#[0, 0, 3, 0, 0, 19, 20, 21, 22, 0]⟩⟩⟩
private def row35 : Spelling := ⟨51543,.source ⟨7, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row36 : Spelling := ⟨51559,.source ⟨12, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row37 : Spelling := ⟨51583,.source ⟨15, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row38 : Spelling := ⟨51659,.window [.rise 1, .rise 2, .linked 3 9 3 4, .rise 9, .same 10 0 7, .rise 0]⟩
private def row39 : Spelling := ⟨51663,.source ⟨16, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row40 : Spelling := ⟨51683,.source ⟨17, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row41 : Spelling := ⟨52039,.window [.rise 1, .rise 2, .same 3 7 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row42 : Spelling := ⟨52043,.window [.rise 1, .rise 2, .same 3 7 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row43 : Spelling := ⟨52059,.window [.rise 1, .rise 2, .same 3 7 3, .rise 7, .rise 8, .rise 9, .same 10 0 7, .rise 0]⟩
private def row44 : Spelling := ⟨52063,.source ⟨18, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row45 : Spelling := ⟨52083,.window [.same 3 7 3, .same 7 11 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row46 : Spelling := ⟨52159,.window [.rise 1, .rise 2, .linked 3 9 3 4, .rise 9, .same 10 0 7, .rise 0]⟩
private def row47 : Spelling := ⟨52163,.source ⟨19, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row48 : Spelling := ⟨52659,.window [.linked 3 9 3 4, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row49 : Spelling := ⟨52663,.window [.rise 11, .rise 12, .rise 13, .same 14 3 1, .same 3 8 3, .rise 8, .rise 9, .rise 10]⟩
private def row50 : Spelling := ⟨53919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row51 : Spelling := ⟨53923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row52 : Spelling := ⟨53939,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row53 : Spelling := ⟨53943,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row54 : Spelling := ⟨53959,.window [.rise 1, .rise 2, .rise 3, .rise 4, .rise 5, .same 6 10 5, .same 10 0 7, .rise 0]⟩
private def row55 : Spelling := ⟨53963,.source ⟨20, ⟨⟨0,false⟩,#[0, 16, 17, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row56 : Spelling := ⟨54039,.source ⟨178, ⟨⟨0,false⟩,#[0, 0, 3, 0, 0, 19, 20, 21, 22, 0]⟩⟩⟩
private def row57 : Spelling := ⟨54043,.source ⟨21, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row58 : Spelling := ⟨54059,.source ⟨22, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row59 : Spelling := ⟨54063,.source ⟨179, ⟨⟨6,true⟩,#[0, 0, 17, 16, 0, 22, 21, 20, 19, 0]⟩⟩⟩
private def row60 : Spelling := ⟨54159,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .rise 4, .same 5 9 4, .rise 9]⟩
private def row61 : Spelling := ⟨54163,.source ⟨23, ⟨⟨0,false⟩,#[0, 16, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row62 : Spelling := ⟨54539,.source ⟨24, ⟨⟨0,false⟩,#[0, 16, 17, 18, 0, 0, 21, 22, 0, 0]⟩⟩⟩
private def row63 : Spelling := ⟨54543,.source ⟨25, ⟨⟨0,false⟩,#[0, 16, 17, 18, 0, 0, 21, 22, 0, 0]⟩⟩⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block011
