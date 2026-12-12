module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block002
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨21543,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row01 : Spelling := ⟨21547,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row02 : Spelling := ⟨21559,.window [.rise 0, .linked 1 8 3 4, .rise 8, .rise 9, .same 10 0 7]⟩
private def row03 : Spelling := ⟨21563,.window [.linked 1 8 3 4, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row04 : Spelling := ⟨21567,.window [.linked 1 8 3 4, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row05 : Spelling := ⟨21571,.window [.rise 14, .rise 0, .same 1 6 3, .rise 6, .linked 7 14 5 6]⟩
private def row06 : Spelling := ⟨21583,.window [.rise 0, .same 1 6 3, .rise 6, .same 7 11 5, .same 11 0 7]⟩
private def row07 : Spelling := ⟨21587,.window [.same 1 6 3, .rise 6, .linked 7 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row08 : Spelling := ⟨21591,.window [.rise 14, .rise 0, .same 1 6 3, .rise 6, .linked 7 14 5 6]⟩
private def row09 : Spelling := ⟨21607,.window [.rise 0, .same 1 6 3, .rise 6, .same 7 12 5, .same 12 0 7]⟩
private def row10 : Spelling := ⟨21611,.window [.rise 14, .rise 0, .same 1 6 3, .rise 6, .linked 7 14 5 6]⟩
private def row11 : Spelling := ⟨21659,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row12 : Spelling := ⟨21663,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row13 : Spelling := ⟨21667,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row14 : Spelling := ⟨21671,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row15 : Spelling := ⟨21683,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row16 : Spelling := ⟨21687,.window [.linked 9 1 4 3, .rise 1, .linked 2 9 3 4]⟩
private def row17 : Spelling := ⟨21691,.window [.linked 9 1 4 3, .rise 1, .linked 2 9 3 4]⟩
private def row18 : Spelling := ⟨21707,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row19 : Spelling := ⟨21711,.window [.linked 9 1 4 3, .rise 1, .linked 2 9 3 4]⟩
private def row20 : Spelling := ⟨21731,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row21 : Spelling := ⟨21783,.window [.linked 2 9 3 4, .linked 9 1 4 3, .same 1 5 3, .same 5 10 4, .linked 10 2 4 3]⟩
private def row22 : Spelling := ⟨21787,.window [.linked 2 9 3 4, .linked 9 1 4 3, .same 1 5 3, .same 5 10 4, .linked 10 2 4 3]⟩
private def row23 : Spelling := ⟨21791,.window [.linked 2 9 3 4, .linked 9 1 4 3, .same 1 5 3, .same 5 10 4, .linked 10 2 4 3]⟩
private def row24 : Spelling := ⟨21807,.window [.linked 2 9 3 4, .linked 9 1 4 3, .same 1 5 3, .same 5 10 4, .linked 10 2 4 3]⟩
private def row25 : Spelling := ⟨21811,.window [.same 1 5 3, .same 5 10 4, .linked 10 2 4 3, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row26 : Spelling := ⟨22699,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row27 : Spelling := ⟨22719,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row28 : Spelling := ⟨22723,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row29 : Spelling := ⟨22739,.window [.same 10 0 7, .rise 0, .rise 1, .rise 2, .rise 3, .same 4 9 5, .rise 9]⟩
private def row30 : Spelling := ⟨22743,.window [.rise 4, .linked 5 12 5 6, .linked 12 4 6 5]⟩
private def row31 : Spelling := ⟨22747,.window [.linked 5 12 5 6, .linked 12 4 6 5, .same 4 8 5, .same 8 13 6, .linked 13 5 6 5]⟩
private def row32 : Spelling := ⟨22799,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row33 : Spelling := ⟨22819,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row34 : Spelling := ⟨22823,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row35 : Spelling := ⟨22839,.window [.linked 3 9 4 5, .rise 9, .same 10 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row36 : Spelling := ⟨22843,.source ⟨0, ⟨⟨0,false⟩,#[0, 0, 0, 0, 0, 20, 21, 22, 0, 0]⟩⟩⟩
private def row37 : Spelling := ⟨22847,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row38 : Spelling := ⟨22859,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row39 : Spelling := ⟨22863,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row40 : Spelling := ⟨22867,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row41 : Spelling := ⟨22871,.window [.linked 6 13 5 6, .linked 13 5 6 5, .same 5 9 5, .same 9 14 6, .linked 14 6 6 5]⟩
private def row42 : Spelling := ⟨22919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row43 : Spelling := ⟨22923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row44 : Spelling := ⟨22939,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row45 : Spelling := ⟨22943,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row46 : Spelling := ⟨22947,.window [.same 3 7 4, .rise 7, .linked 8 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row47 : Spelling := ⟨22959,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row48 : Spelling := ⟨22963,.window [.linked 3 10 4 5, .rise 10, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row49 : Spelling := ⟨22967,.source ⟨0, ⟨⟨4,true⟩,#[0, 0, 0, 0, 0, 21, 20, 19, 0, 0]⟩⟩⟩
private def row50 : Spelling := ⟨22971,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row51 : Spelling := ⟨22983,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row52 : Spelling := ⟨22987,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row53 : Spelling := ⟨22991,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row54 : Spelling := ⟨23039,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row55 : Spelling := ⟨23043,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row56 : Spelling := ⟨23047,.window [.rise 0, .rise 1, .rise 2, .same 3 8 4, .linked 8 0 6 7]⟩
private def row57 : Spelling := ⟨23059,.window [.rise 0, .rise 1, .rise 2, .linked 3 10 4 5, .same 10 0 7]⟩
private def row58 : Spelling := ⟨23063,.window [.same 3 8 4, .rise 8, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row59 : Spelling := ⟨23067,.window [.same 3 8 4, .rise 8, .linked 9 0 6 7, .rise 0, .rise 1, .rise 2]⟩
private def row60 : Spelling := ⟨23071,.window [.rise 14, .same 0 3 2, .same 3 8 4, .rise 8, .same 9 14 6]⟩
private def row61 : Spelling := ⟨23083,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row62 : Spelling := ⟨23087,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row63 : Spelling := ⟨23091,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block002
