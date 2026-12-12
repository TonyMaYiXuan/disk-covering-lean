module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block014
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨98663,.window [.rise 1, .linked 2 9 3 4, .linked 9 0 6 7, .rise 0]⟩
private def row01 : Spelling := ⟨98683,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row02 : Spelling := ⟨98919,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row03 : Spelling := ⟨98923,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row04 : Spelling := ⟨98939,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row05 : Spelling := ⟨98943,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row06 : Spelling := ⟨98959,.window [.same 2 6 3, .same 6 10 5, .linked 10 1 7 0, .rise 1]⟩
private def row07 : Spelling := ⟨98963,.window [.same 6 10 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .same 2 6 3]⟩
private def row08 : Spelling := ⟨98983,.window [.same 2 6 3, .same 6 11 5, .linked 11 1 7 0, .rise 1]⟩
private def row09 : Spelling := ⟨99039,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row10 : Spelling := ⟨99043,.window [.rise 1, .linked 2 8 3 4, .linked 8 0 6 7, .rise 0]⟩
private def row11 : Spelling := ⟨99059,.window [.rise 8, .rise 9, .same 10 0 7, .rise 0, .rise 1, .linked 2 8 3 4]⟩
private def row12 : Spelling := ⟨99063,.source ⟨8, ⟨⟨0,false⟩,#[0, 0, 0, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row13 : Spelling := ⟨99159,.window [.rise 0, .rise 1, .linked 2 9 3 4, .rise 9, .same 10 0 7]⟩
private def row14 : Spelling := ⟨99539,.window [.rise 0, .rise 1, .same 2 7 3, .rise 7, .linked 8 0 6 7]⟩
private def row15 : Spelling := ⟨99559,.window [.same 2 7 3, .same 7 10 5, .linked 10 1 7 0, .rise 1]⟩
private def row16 : Spelling := ⟨100819,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row17 : Spelling := ⟨100823,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row18 : Spelling := ⟨100839,.window [.rise 1, .rise 2, .rise 3, .rise 4, .same 5 9 5, .rise 9, .same 10 0 7, .rise 0]⟩
private def row19 : Spelling := ⟨100843,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row20 : Spelling := ⟨100859,.window [.rise 4, .same 5 10 5, .linked 10 1 7 0, .rise 1, .rise 2, .rise 3]⟩
private def row21 : Spelling := ⟨100919,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row22 : Spelling := ⟨100923,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row23 : Spelling := ⟨100939,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row24 : Spelling := ⟨100943,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row25 : Spelling := ⟨100947,.source ⟨175, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row26 : Spelling := ⟨100959,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row27 : Spelling := ⟨100963,.source ⟨30, ⟨⟨5,true⟩,#[0, 0, 0, 0, 22, 21, 20, 19, 0, 0]⟩⟩⟩
private def row28 : Spelling := ⟨100967,.source ⟨174, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row29 : Spelling := ⟨100983,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row30 : Spelling := ⟨100987,.source ⟨175, ⟨⟨5,true⟩,#[0, 0, 0, 0, 0, 0, 21, 20, 19, 0]⟩⟩⟩
private def row31 : Spelling := ⟨101039,.window [.rise 3, .same 4 8 4, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row32 : Spelling := ⟨101043,.window [.rise 3, .same 4 8 4, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row33 : Spelling := ⟨101047,.window [.rise 3, .same 4 8 4, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row34 : Spelling := ⟨101059,.window [.rise 3, .linked 4 10 4 5, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row35 : Spelling := ⟨101063,.source ⟨29, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row36 : Spelling := ⟨101067,.source ⟨30, ⟨⟨0,false⟩,#[0, 0, 0, 0, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row37 : Spelling := ⟨101083,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row38 : Spelling := ⟨101087,.source ⟨174, ⟨⟨5,true⟩,#[0, 0, 0, 0, 0, 0, 21, 20, 19, 0]⟩⟩⟩
private def row39 : Spelling := ⟨101107,.window [.rise 4, .linked 5 12 4 5, .linked 12 4 5 4]⟩
private def row40 : Spelling := ⟨101159,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .same 4 9 4, .rise 9]⟩
private def row41 : Spelling := ⟨101163,.window [.rise 3, .same 4 9 4, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row42 : Spelling := ⟨101167,.window [.rise 3, .same 4 9 4, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row43 : Spelling := ⟨101183,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row44 : Spelling := ⟨101187,.source ⟨176, ⟨⟨13,false⟩,#[0, 0, 0, 0, 0, 0, 19, 20, 21, 0]⟩⟩⟩
private def row45 : Spelling := ⟨101419,.window [.linked 8 0 6 7, .linked 0 7 7 6, .rise 7]⟩
private def row46 : Spelling := ⟨101439,.source ⟨176, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row47 : Spelling := ⟨101443,.source ⟨174, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row48 : Spelling := ⟨101447,.source ⟨175, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row49 : Spelling := ⟨101459,.window [.rise 1, .rise 2, .rise 3, .rise 4, .rise 5, .same 6 10 5, .same 10 0 7, .rise 0]⟩
private def row50 : Spelling := ⟨101463,.source ⟨31, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row51 : Spelling := ⟨101467,.source ⟨174, ⟨⟨7,true⟩,#[0, 0, 0, 0, 0, 0, 22, 21, 20, 0]⟩⟩⟩
private def row52 : Spelling := ⟨101483,.window [.rise 1, .rise 2, .rise 3, .rise 4, .rise 5, .same 6 11 5, .same 11 0 7, .rise 0]⟩
private def row53 : Spelling := ⟨101487,.source ⟨176, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 0, 20, 21, 22, 0]⟩⟩⟩
private def row54 : Spelling := ⟨101539,.source ⟨178, ⟨⟨0,false⟩,#[0, 0, 3, 0, 0, 19, 20, 21, 22, 0]⟩⟩⟩
private def row55 : Spelling := ⟨101543,.source ⟨3, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row56 : Spelling := ⟨101547,.source ⟨177, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 19, 20, 21, 22, 0]⟩⟩⟩
private def row57 : Spelling := ⟨101559,.source ⟨32, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row58 : Spelling := ⟨101583,.source ⟨43, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row59 : Spelling := ⟨101659,.window [.linked 3 9 3 4, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row60 : Spelling := ⟨101663,.source ⟨50, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row61 : Spelling := ⟨101667,.source ⟨51, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row62 : Spelling := ⟨101683,.source ⟨1, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row63 : Spelling := ⟨101783,.window [.linked 3 10 3 4, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block014
