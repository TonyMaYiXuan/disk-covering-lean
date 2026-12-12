module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block001
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨20567,.window [.linked 1 8 3 4, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row01 : Spelling := ⟨20571,.window [.rise 14, .rise 0, .linked 1 8 3 4, .rise 8, .same 9 14 6]⟩
private def row02 : Spelling := ⟨20583,.window [.rise 3, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row03 : Spelling := ⟨20587,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row04 : Spelling := ⟨20591,.window [.linked 11 3 5 4, .rise 3, .linked 4 11 4 5]⟩
private def row05 : Spelling := ⟨20607,.window [.linked 4 11 4 5, .linked 11 3 5 4, .same 3 7 4, .same 7 12 5, .linked 12 4 5 4]⟩
private def row06 : Spelling := ⟨20611,.window [.same 3 7 4, .same 7 12 5, .linked 12 4 5 4, .linked 4 11 4 5, .linked 11 3 5 4]⟩
private def row07 : Spelling := ⟨20799,.window [.linked 0 7 7 6, .rise 7, .linked 8 0 6 7]⟩
private def row08 : Spelling := ⟨20819,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row09 : Spelling := ⟨20823,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row10 : Spelling := ⟨20839,.window [.rise 0, .same 1 5 3, .same 5 9 5, .rise 9, .same 10 0 7]⟩
private def row11 : Spelling := ⟨20843,.window [.rise 0, .same 1 5 3, .linked 5 12 5 6, .rise 12, .rise 13, .rise 14]⟩
private def row12 : Spelling := ⟨20847,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row13 : Spelling := ⟨20859,.window [.same 1 5 3, .same 5 10 5, .same 10 0 7, .rise 0]⟩
private def row14 : Spelling := ⟨20863,.window [.rise 0, .same 1 5 3, .same 5 10 5, .rise 10, .same 11 0 7]⟩
private def row15 : Spelling := ⟨20867,.window [.rise 5, .linked 6 13 5 6, .linked 13 5 6 5]⟩
private def row16 : Spelling := ⟨20871,.window [.linked 6 13 5 6, .linked 13 5 6 5, .same 5 9 5, .same 9 14 6, .linked 14 6 6 5]⟩
private def row17 : Spelling := ⟨20919,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row18 : Spelling := ⟨20923,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row19 : Spelling := ⟨20939,.window [.linked 1 7 3 4, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row20 : Spelling := ⟨20943,.window [.linked 1 7 3 4, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row21 : Spelling := ⟨20947,.window [.linked 1 7 3 4, .rise 7, .linked 8 0 6 7, .rise 0]⟩
private def row22 : Spelling := ⟨20959,.window [.rise 0, .same 1 5 3, .rise 5, .same 6 10 5, .same 10 0 7]⟩
private def row23 : Spelling := ⟨20963,.window [.same 1 5 3, .rise 5, .same 6 10 5, .rise 10, .same 11 0 7, .rise 0]⟩
private def row24 : Spelling := ⟨20967,.window [.same 1 5 3, .rise 5, .linked 6 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row25 : Spelling := ⟨20971,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row26 : Spelling := ⟨20983,.window [.rise 0, .same 1 5 3, .rise 5, .same 6 11 5, .same 11 0 7]⟩
private def row27 : Spelling := ⟨20987,.window [.same 1 5 3, .rise 5, .linked 6 13 5 6, .rise 13, .rise 14, .rise 0]⟩
private def row28 : Spelling := ⟨20991,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row29 : Spelling := ⟨21039,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row30 : Spelling := ⟨21043,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row31 : Spelling := ⟨21047,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩
private def row32 : Spelling := ⟨21059,.window [.rise 0, .linked 1 8 3 4, .rise 8, .rise 9, .same 10 0 7]⟩
private def row33 : Spelling := ⟨21063,.window [.linked 1 8 3 4, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row34 : Spelling := ⟨21067,.window [.linked 1 8 3 4, .rise 8, .linked 9 0 6 7, .rise 0]⟩
private def row35 : Spelling := ⟨21071,.window [.rise 14, .rise 0, .linked 1 8 3 4, .rise 8, .same 9 14 6]⟩
private def row36 : Spelling := ⟨21083,.window [.rise 3, .linked 4 11 4 5, .same 11 0 7, .rise 0, .rise 1, .rise 2]⟩
private def row37 : Spelling := ⟨21087,.source ⟨0, ⟨⟨2,true⟩,#[0, 0, 0, 0, 0, 20, 19, 18, 0, 0]⟩⟩⟩
private def row38 : Spelling := ⟨21091,.window [.linked 1 7 3 4, .linked 7 14 5 6, .rise 14, .rise 0]⟩
private def row39 : Spelling := ⟨21107,.window [.rise 4, .linked 5 12 4 5, .linked 12 4 5 4]⟩
private def row40 : Spelling := ⟨21111,.window [.linked 12 4 5 4, .rise 4, .linked 5 12 4 5]⟩
private def row41 : Spelling := ⟨21159,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row42 : Spelling := ⟨21163,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row43 : Spelling := ⟨21167,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row44 : Spelling := ⟨21171,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row45 : Spelling := ⟨21183,.window [.linked 9 1 4 3, .rise 1, .linked 2 9 3 4]⟩
private def row46 : Spelling := ⟨21187,.window [.linked 9 1 4 3, .rise 1, .linked 2 9 3 4]⟩
private def row47 : Spelling := ⟨21191,.window [.linked 9 1 4 3, .rise 1, .linked 2 9 3 4]⟩
private def row48 : Spelling := ⟨21207,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row49 : Spelling := ⟨21211,.window [.rise 1, .linked 2 9 3 4, .linked 9 1 4 3]⟩
private def row50 : Spelling := ⟨21231,.window [.linked 13 5 5 4, .linked 5 12 4 5, .linked 12 4 5 4, .same 4 9 4, .linked 9 1 4 3, .linked 1 8 3 4, .same 8 13 5]⟩
private def row51 : Spelling := ⟨21419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row52 : Spelling := ⟨21423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row53 : Spelling := ⟨21439,.window [.rise 0, .same 1 6 3, .rise 6, .rise 7, .linked 8 0 6 7]⟩
private def row54 : Spelling := ⟨21443,.window [.rise 0, .same 1 6 3, .rise 6, .rise 7, .linked 8 0 6 7]⟩
private def row55 : Spelling := ⟨21447,.window [.rise 14, .linked 0 6 2 3, .linked 6 13 5 6, .rise 13]⟩
private def row56 : Spelling := ⟨21459,.window [.same 1 6 3, .same 6 10 5, .same 10 0 7, .rise 0]⟩
private def row57 : Spelling := ⟨21463,.window [.rise 0, .same 1 6 3, .same 6 10 5, .rise 10, .same 11 0 7]⟩
private def row58 : Spelling := ⟨21467,.window [.rise 14, .linked 0 6 2 3, .linked 6 13 5 6, .rise 13]⟩
private def row59 : Spelling := ⟨21471,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row60 : Spelling := ⟨21483,.window [.same 1 6 3, .same 6 11 5, .same 11 0 7, .rise 0]⟩
private def row61 : Spelling := ⟨21487,.window [.rise 14, .linked 0 6 2 3, .linked 6 13 5 6, .rise 13]⟩
private def row62 : Spelling := ⟨21491,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row63 : Spelling := ⟨21539,.window [.rise 0, .linked 1 8 3 4, .linked 8 0 6 7]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block001
