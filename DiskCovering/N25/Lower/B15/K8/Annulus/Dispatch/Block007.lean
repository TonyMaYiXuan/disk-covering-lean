module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block007
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨29659,.window [.same 10 0 7, .same 0 4 2, .linked 4 9 3 4, .rise 9]⟩
private def row01 : Spelling := ⟨29663,.window [.rise 8, .linked 9 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row02 : Spelling := ⟨29667,.window [.rise 8, .linked 9 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row03 : Spelling := ⟨29683,.window [.rise 10, .same 11 0 7, .linked 0 7 2 3, .rise 7, .rise 8, .rise 9]⟩
private def row04 : Spelling := ⟨29687,.source ⟨176, ⟨⟨9,false⟩,#[0, 0, 0, 0, 0, 0, 17, 18, 19, 0]⟩⟩⟩
private def row05 : Spelling := ⟨29707,.window [.rise 13, .rise 14, .same 0 5 2, .rise 5, .linked 6 12 4 5, .rise 12]⟩
private def row06 : Spelling := ⟨29783,.window [.same 0 5 2, .rise 5, .same 6 10 4, .rise 10, .same 11 0 7]⟩
private def row07 : Spelling := ⟨29787,.window [.same 6 10 4, .rise 10, .rise 11, .rise 12, .rise 13, .rise 14, .same 0 5 2, .rise 5]⟩
private def row08 : Spelling := ⟨29807,.window [.rise 13, .rise 14, .same 0 5 2, .rise 5, .linked 6 12 4 5, .rise 12]⟩
private def row09 : Spelling := ⟨29907,.window [.rise 14, .same 0 4 2, .linked 4 11 3 4, .rise 11, .rise 12, .rise 13]⟩
private def row10 : Spelling := ⟨30159,.window [.linked 1 8 2 3, .linked 8 0 3 2, .rise 0]⟩
private def row11 : Spelling := ⟨30163,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row12 : Spelling := ⟨30167,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row13 : Spelling := ⟨30183,.window [.linked 1 8 2 3, .linked 8 0 3 2, .rise 0]⟩
private def row14 : Spelling := ⟨30187,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row15 : Spelling := ⟨30207,.window [.linked 1 8 2 3, .linked 8 0 3 2, .rise 0]⟩
private def row16 : Spelling := ⟨30283,.window [.linked 8 0 3 2, .rise 0, .linked 1 8 2 3]⟩
private def row17 : Spelling := ⟨30287,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row18 : Spelling := ⟨30307,.window [.linked 8 0 3 2, .rise 0, .linked 1 8 2 3]⟩
private def row19 : Spelling := ⟨30407,.window [.rise 0, .linked 1 8 2 3, .linked 8 0 3 2]⟩
private def row20 : Spelling := ⟨30783,.window [.linked 1 8 2 3, .linked 8 0 3 2, .same 0 4 2, .same 4 9 3, .linked 9 1 3 2]⟩
private def row21 : Spelling := ⟨30787,.window [.linked 1 8 2 3, .linked 8 0 3 2, .same 0 4 2, .same 4 9 3, .linked 9 1 3 2]⟩
private def row22 : Spelling := ⟨30807,.window [.linked 1 8 2 3, .linked 8 0 3 2, .same 0 4 2, .same 4 9 3, .linked 9 1 3 2]⟩
private def row23 : Spelling := ⟨30907,.window [.linked 1 8 2 3, .linked 8 0 3 2, .same 0 4 2, .same 4 9 3, .linked 9 1 3 2]⟩
private def row24 : Spelling := ⟨35199,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row25 : Spelling := ⟨35219,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row26 : Spelling := ⟨35223,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row27 : Spelling := ⟨35239,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .same 4 9 5, .rise 9]⟩
private def row28 : Spelling := ⟨35243,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row29 : Spelling := ⟨35247,.window [.linked 5 12 5 6, .linked 12 4 6 5, .same 4 8 5, .same 8 13 6, .linked 13 5 6 5]⟩
private def row30 : Spelling := ⟨35299,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row31 : Spelling := ⟨35319,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row32 : Spelling := ⟨35323,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row33 : Spelling := ⟨35339,.window [.linked 3 9 4 5, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row34 : Spelling := ⟨35343,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row35 : Spelling := ⟨35347,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row36 : Spelling := ⟨35359,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row37 : Spelling := ⟨35363,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row38 : Spelling := ⟨35367,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row39 : Spelling := ⟨35419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row40 : Spelling := ⟨35423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row41 : Spelling := ⟨35439,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row42 : Spelling := ⟨35443,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row43 : Spelling := ⟨35447,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row44 : Spelling := ⟨35459,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row45 : Spelling := ⟨35463,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row46 : Spelling := ⟨35467,.source ⟨0, ⟨⟨4,true⟩,#[0, 0, 0, 0, 0, 21, 20, 19, 0, 0]⟩⟩⟩
private def row47 : Spelling := ⟨35483,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row48 : Spelling := ⟨35487,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row49 : Spelling := ⟨35539,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row50 : Spelling := ⟨35543,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row51 : Spelling := ⟨35547,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row52 : Spelling := ⟨35559,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row53 : Spelling := ⟨35563,.window [.same 3 8 4, .rise 8, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row54 : Spelling := ⟨35567,.window [.same 3 8 4, .rise 8, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row55 : Spelling := ⟨35583,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row56 : Spelling := ⟨35587,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row57 : Spelling := ⟨35607,.window [.linked 4 11 4 5, .linked 11 3 5 4, .same 3 7 4, .same 7 12 5, .linked 12 4 5 4]⟩
private def row58 : Spelling := ⟨35799,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row59 : Spelling := ⟨35819,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row60 : Spelling := ⟨35823,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row61 : Spelling := ⟨35839,.window [.rise 1, .rise 2, .rise 3, .rise 4, .same 5 9 5, .rise 9, .same 10 0 7, .rise 0]⟩
private def row62 : Spelling := ⟨35843,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row63 : Spelling := ⟨35847,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block007
