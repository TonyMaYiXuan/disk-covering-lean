module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block000
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨19599,.window [.rise 3, .linked 4 11 5 6, .linked 11 3 6 5]⟩
private def row01 : Spelling := ⟨19619,.window [.rise 3, .linked 4 11 5 6, .linked 11 3 6 5]⟩
private def row02 : Spelling := ⟨19623,.window [.linked 12 4 6 5, .rise 4, .linked 5 12 5 6]⟩
private def row03 : Spelling := ⟨19699,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row04 : Spelling := ⟨19719,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row05 : Spelling := ⟨19723,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row06 : Spelling := ⟨19739,.window [.rise 0, .rise 1, .linked 2 9 4 5, .rise 9, .same 10 0 7]⟩
private def row07 : Spelling := ⟨19743,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row08 : Spelling := ⟨19747,.window [.linked 5 12 5 6, .linked 12 4 6 5, .same 4 8 5, .same 8 13 6, .linked 13 5 6 5]⟩
private def row09 : Spelling := ⟨19799,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row10 : Spelling := ⟨19819,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row11 : Spelling := ⟨19823,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row12 : Spelling := ⟨19839,.window [.rise 0, .rise 1, .linked 2 9 4 5, .rise 9, .same 10 0 7]⟩
private def row13 : Spelling := ⟨19843,.window [.rise 1, .linked 2 8 4 5, .linked 8 0 6 7, .rise 0]⟩
private def row14 : Spelling := ⟨19847,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row15 : Spelling := ⟨19859,.window [.rise 2, .linked 3 10 4 5, .linked 10 2 5 4]⟩
private def row16 : Spelling := ⟨19863,.window [.linked 10 2 5 4, .rise 2, .linked 3 10 4 5]⟩
private def row17 : Spelling := ⟨19867,.window [.rise 2, .linked 3 10 4 5, .linked 10 2 5 4]⟩
private def row18 : Spelling := ⟨19871,.window [.linked 14 6 6 5, .linked 6 13 5 6, .linked 13 5 6 5, .same 5 10 5, .linked 10 2 5 4, .linked 2 9 4 5, .same 9 14 6]⟩
private def row19 : Spelling := ⟨19919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row20 : Spelling := ⟨19923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row21 : Spelling := ⟨19939,.window [.rise 0, .rise 1, .same 2 7 4, .rise 7, .linked 8 0 6 7]⟩
private def row22 : Spelling := ⟨19943,.window [.rise 0, .rise 1, .same 2 7 4, .rise 7, .linked 8 0 6 7]⟩
private def row23 : Spelling := ⟨19947,.window [.rise 0, .rise 1, .same 2 7 4, .rise 7, .linked 8 0 6 7]⟩
private def row24 : Spelling := ⟨19959,.window [.rise 2, .linked 3 10 4 5, .linked 10 2 5 4]⟩
private def row25 : Spelling := ⟨19963,.window [.linked 10 2 5 4, .rise 2, .linked 3 10 4 5]⟩
private def row26 : Spelling := ⟨19967,.window [.linked 10 2 5 4, .rise 2, .linked 3 10 4 5]⟩
private def row27 : Spelling := ⟨19971,.window [.rise 2, .linked 3 10 4 5, .linked 10 2 5 4]⟩
private def row28 : Spelling := ⟨19983,.window [.linked 3 10 4 5, .linked 10 2 5 4, .same 2 6 4, .same 6 11 5, .linked 11 3 5 4]⟩
private def row29 : Spelling := ⟨19987,.window [.same 2 6 4, .same 6 11 5, .linked 11 3 5 4, .linked 3 10 4 5, .linked 10 2 5 4]⟩
private def row30 : Spelling := ⟨19991,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row31 : Spelling := ⟨20199,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row32 : Spelling := ⟨20219,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row33 : Spelling := ⟨20223,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row34 : Spelling := ⟨20239,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .same 4 9 5, .rise 9]⟩
private def row35 : Spelling := ⟨20243,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row36 : Spelling := ⟨20247,.window [.linked 5 12 5 6, .linked 12 4 6 5, .same 4 8 5, .same 8 13 6, .linked 13 5 6 5]⟩
private def row37 : Spelling := ⟨20299,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row38 : Spelling := ⟨20319,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row39 : Spelling := ⟨20323,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row40 : Spelling := ⟨20339,.window [.linked 3 9 4 5, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row41 : Spelling := ⟨20343,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row42 : Spelling := ⟨20347,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row43 : Spelling := ⟨20359,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row44 : Spelling := ⟨20363,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row45 : Spelling := ⟨20367,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row46 : Spelling := ⟨20371,.window [.linked 6 13 5 6, .linked 13 5 6 5, .same 5 9 5, .same 9 14 6, .linked 14 6 6 5]⟩
private def row47 : Spelling := ⟨20419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row48 : Spelling := ⟨20423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row49 : Spelling := ⟨20439,.window [.linked 1 7 3 4, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row50 : Spelling := ⟨20443,.window [.linked 1 7 3 4, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row51 : Spelling := ⟨20447,.window [.linked 1 7 3 4, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row52 : Spelling := ⟨20459,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row53 : Spelling := ⟨20463,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row54 : Spelling := ⟨20467,.source ⟨0, ⟨⟨4,true⟩,#[0, 0, 0, 0, 0, 21, 20, 19, 0, 0]⟩⟩⟩
private def row55 : Spelling := ⟨20471,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row56 : Spelling := ⟨20483,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row57 : Spelling := ⟨20487,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row58 : Spelling := ⟨20491,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row59 : Spelling := ⟨20539,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row60 : Spelling := ⟨20543,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row61 : Spelling := ⟨20547,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row62 : Spelling := ⟨20559,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row63 : Spelling := ⟨20563,.window [.linked 1 8 3 4, .rise 8, .linked 9 0 6 7, .rise 0]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block000
