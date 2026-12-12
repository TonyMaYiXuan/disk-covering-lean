module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block010
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨39543,.window [.linked 1 7 2 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row01 : Spelling := ⟨39547,.window [.linked 1 7 2 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row02 : Spelling := ⟨39559,.window [.rise 8, .rise 9, .same 10 0 7, .rise 0, .linked 1 7 2 3, .rise 7]⟩
private def row03 : Spelling := ⟨39563,.source ⟨52, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row04 : Spelling := ⟨39567,.source ⟨50, ⟨⟨13,false⟩,#[0, 0, 16, 17, 18, 19, 20, 21, 0, 0]⟩⟩⟩
private def row05 : Spelling := ⟨39583,.window [.linked 1 7 2 3, .same 7 11 5, .same 11 0 7, .rise 0]⟩
private def row06 : Spelling := ⟨39587,.source ⟨51, ⟨⟨2,true⟩,#[0, 0, 22, 21, 20, 19, 18, 17, 0, 0]⟩⟩⟩
private def row07 : Spelling := ⟨39659,.window [.linked 3 9 3 4, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row08 : Spelling := ⟨39663,.source ⟨54, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row09 : Spelling := ⟨39667,.source ⟨1, ⟨⟨13,false⟩,#[0, 0, 16, 17, 18, 19, 20, 21, 0, 0]⟩⟩⟩
private def row10 : Spelling := ⟨39683,.source ⟨55, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row11 : Spelling := ⟨39783,.window [.linked 3 10 3 4, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row12 : Spelling := ⟨40159,.window [.rise 0, .linked 1 8 2 3, .rise 8, .rise 9, .same 10 0 7]⟩
private def row13 : Spelling := ⟨40163,.window [.linked 1 8 2 3, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row14 : Spelling := ⟨40167,.window [.linked 1 8 2 3, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row15 : Spelling := ⟨40183,.window [.rise 9, .rise 10, .same 11 0 7, .rise 0, .linked 1 8 2 3, .rise 8]⟩
private def row16 : Spelling := ⟨40283,.window [.linked 3 10 3 4, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row17 : Spelling := ⟨41419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row18 : Spelling := ⟨41423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row19 : Spelling := ⟨41439,.window [.linked 8 0 6 7, .rise 0, .same 1 5 2, .rise 5, .rise 6, .rise 7]⟩
private def row20 : Spelling := ⟨41443,.window [.linked 8 0 6 7, .rise 0, .same 1 5 2, .rise 5, .rise 6, .rise 7]⟩
private def row21 : Spelling := ⟨41447,.window [.linked 6 13 5 6, .rise 13, .linked 14 5 1 2, .rise 5]⟩
private def row22 : Spelling := ⟨41459,.window [.rise 0, .same 1 5 2, .rise 5, .same 6 10 5, .same 10 0 7]⟩
private def row23 : Spelling := ⟨41463,.window [.same 6 10 5, .rise 10, .same 11 0 7, .rise 0, .same 1 5 2, .rise 5]⟩
private def row24 : Spelling := ⟨41467,.window [.linked 6 13 5 6, .rise 13, .linked 14 5 1 2, .rise 5]⟩
private def row25 : Spelling := ⟨41483,.window [.rise 0, .same 1 5 2, .rise 5, .same 6 11 5, .same 11 0 7]⟩
private def row26 : Spelling := ⟨41539,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .same 1 5 2, .rise 5]⟩
private def row27 : Spelling := ⟨41543,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .same 1 5 2, .rise 5]⟩
private def row28 : Spelling := ⟨41547,.window [.rise 6, .rise 7, .linked 8 0 6 7, .rise 0, .same 1 5 2, .rise 5]⟩
private def row29 : Spelling := ⟨41559,.window [.same 1 5 2, .rise 5, .rise 6, .rise 7, .rise 8, .rise 9, .same 10 0 7, .rise 0]⟩
private def row30 : Spelling := ⟨41563,.source ⟨56, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row31 : Spelling := ⟨41567,.source ⟨52, ⟨⟨13,false⟩,#[0, 0, 16, 17, 18, 19, 20, 21, 0, 0]⟩⟩⟩
private def row32 : Spelling := ⟨41583,.window [.same 1 5 2, .linked 5 11 4 5, .same 11 0 7, .rise 0]⟩
private def row33 : Spelling := ⟨41659,.window [.same 1 5 2, .same 5 9 4, .linked 9 0 6 7, .rise 0]⟩
private def row34 : Spelling := ⟨41663,.window [.same 1 5 2, .same 5 9 4, .linked 9 0 6 7, .rise 0]⟩
private def row35 : Spelling := ⟨41667,.window [.same 1 5 2, .same 5 9 4, .linked 9 0 6 7, .rise 0]⟩
private def row36 : Spelling := ⟨41683,.window [.same 1 5 2, .linked 5 11 4 5, .same 11 0 7, .rise 0]⟩
private def row37 : Spelling := ⟨41783,.window [.rise 0, .same 1 5 2, .same 5 10 4, .rise 10, .same 11 0 7]⟩
private def row38 : Spelling := ⟨42039,.window [.linked 8 0 6 7, .rise 0, .linked 1 7 2 3, .rise 7]⟩
private def row39 : Spelling := ⟨42043,.window [.linked 8 0 6 7, .rise 0, .linked 1 7 2 3, .rise 7]⟩
private def row40 : Spelling := ⟨42047,.window [.linked 8 0 6 7, .rise 0, .linked 1 7 2 3, .rise 7]⟩
private def row41 : Spelling := ⟨42059,.window [.rise 8, .rise 9, .same 10 0 7, .rise 0, .linked 1 7 2 3, .rise 7]⟩
private def row42 : Spelling := ⟨42063,.source ⟨4, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row43 : Spelling := ⟨42067,.source ⟨54, ⟨⟨2,true⟩,#[0, 0, 22, 21, 20, 19, 18, 17, 0, 0]⟩⟩⟩
private def row44 : Spelling := ⟨42083,.window [.linked 1 7 2 3, .same 7 11 5, .same 11 0 7, .rise 0]⟩
private def row45 : Spelling := ⟨42159,.window [.same 10 0 7, .rise 0, .linked 1 7 2 3, .rise 7, .rise 8, .rise 9]⟩
private def row46 : Spelling := ⟨42163,.source ⟨4, ⟨⟨2,true⟩,#[0, 0, 22, 21, 20, 19, 18, 17, 0, 0]⟩⟩⟩
private def row47 : Spelling := ⟨42183,.source ⟨56, ⟨⟨2,true⟩,#[0, 0, 22, 21, 20, 19, 18, 17, 0, 0]⟩⟩⟩
private def row48 : Spelling := ⟨42283,.window [.same 6 10 4, .rise 10, .same 11 0 7, .rise 0, .same 1 5 2, .rise 5]⟩
private def row49 : Spelling := ⟨42659,.window [.rise 0, .linked 1 8 2 3, .rise 8, .rise 9, .same 10 0 7]⟩
private def row50 : Spelling := ⟨42663,.window [.linked 1 8 2 3, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row51 : Spelling := ⟨42683,.window [.rise 9, .rise 10, .same 11 0 7, .rise 0, .linked 1 8 2 3, .rise 8]⟩
private def row52 : Spelling := ⟨42783,.window [.rise 9, .rise 10, .same 11 0 7, .rise 0, .linked 1 8 2 3, .rise 8]⟩
private def row53 : Spelling := ⟨43283,.window [.linked 2 9 2 3, .linked 9 1 3 2, .rise 1]⟩
private def row54 : Spelling := ⟨44539,.window [.linked 1 7 2 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row55 : Spelling := ⟨44543,.window [.linked 1 7 2 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row56 : Spelling := ⟨44547,.window [.linked 1 7 2 3, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row57 : Spelling := ⟨44559,.window [.rise 8, .rise 9, .same 10 0 7, .rise 0, .linked 1 7 2 3, .rise 7]⟩
private def row58 : Spelling := ⟨44563,.window [.linked 9 0 6 7, .rise 0, .same 1 6 2, .rise 6, .rise 7, .rise 8]⟩
private def row59 : Spelling := ⟨44583,.window [.same 1 6 2, .linked 6 11 4 5, .same 11 0 7, .rise 0]⟩
private def row60 : Spelling := ⟨44659,.window [.same 1 6 2, .same 6 9 4, .linked 9 0 6 7, .rise 0]⟩
private def row61 : Spelling := ⟨44663,.window [.rise 7, .rise 8, .linked 9 0 6 7, .rise 0, .same 1 6 2, .rise 6]⟩
private def row62 : Spelling := ⟨44683,.window [.same 1 6 2, .rise 6, .rise 7, .rise 8, .rise 9, .rise 10, .same 11 0 7, .rise 0]⟩
private def row63 : Spelling := ⟨44783,.window [.rise 0, .same 1 6 2, .same 6 10 4, .rise 10, .same 11 0 7]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block010
