module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block005
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (check)

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

private def row00 : Spelling := ⟨25991,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row01 : Spelling := ⟨26039,.window [.same 0 4 2, .same 4 8 4, .linked 8 0 6 7]⟩
private def row02 : Spelling := ⟨26043,.window [.same 0 4 2, .same 4 8 4, .linked 8 0 6 7]⟩
private def row03 : Spelling := ⟨26047,.window [.same 0 4 2, .same 4 8 4, .linked 8 0 6 7]⟩
private def row04 : Spelling := ⟨26059,.window [.same 0 4 2, .linked 4 10 4 5, .same 10 0 7]⟩
private def row05 : Spelling := ⟨26063,.window [.linked 9 0 6 7, .same 0 4 2, .same 4 8 4, .rise 8]⟩
private def row06 : Spelling := ⟨26067,.window [.linked 9 0 6 7, .same 0 4 2, .same 4 8 4, .rise 8]⟩
private def row07 : Spelling := ⟨26071,.window [.same 0 4 2, .same 4 7 4, .linked 7 14 5 6, .rise 14]⟩
private def row08 : Spelling := ⟨26083,.window [.same 0 4 2, .linked 4 11 4 5, .same 11 0 7]⟩
private def row09 : Spelling := ⟨26087,.window [.rise 14, .same 0 4 2, .linked 4 11 4 5, .rise 11, .rise 12, .rise 13]⟩
private def row10 : Spelling := ⟨26091,.window [.same 0 4 2, .same 4 7 4, .linked 7 14 5 6, .rise 14]⟩
private def row11 : Spelling := ⟨26107,.window [.rise 4, .linked 5 12 4 5, .linked 12 4 5 4]⟩
private def row12 : Spelling := ⟨26159,.window [.same 0 4 2, .same 4 9 4, .linked 9 0 6 7]⟩
private def row13 : Spelling := ⟨26163,.window [.same 0 4 2, .same 4 9 4, .linked 9 0 6 7]⟩
private def row14 : Spelling := ⟨26167,.window [.same 0 4 2, .same 4 9 4, .linked 9 0 6 7]⟩
private def row15 : Spelling := ⟨26171,.window [.same 0 4 2, .same 4 9 4, .linked 9 0 6 7]⟩
private def row16 : Spelling := ⟨26183,.window [.same 0 4 2, .linked 4 11 4 5, .same 11 0 7]⟩
private def row17 : Spelling := ⟨26187,.window [.rise 14, .same 0 4 2, .linked 4 11 4 5, .rise 11, .rise 12, .rise 13]⟩
private def row18 : Spelling := ⟨26191,.window [.rise 14, .same 0 4 2, .same 4 9 4, .rise 9, .same 10 14 6]⟩
private def row19 : Spelling := ⟨26207,.window [.rise 4, .linked 5 12 4 5, .linked 12 4 5 4]⟩
private def row20 : Spelling := ⟨26419,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row21 : Spelling := ⟨26423,.window [.rise 7, .linked 8 0 6 7, .linked 0 7 7 6]⟩
private def row22 : Spelling := ⟨26439,.window [.linked 8 0 6 7, .linked 0 6 2 3, .rise 6, .rise 7]⟩
private def row23 : Spelling := ⟨26443,.window [.linked 8 0 6 7, .linked 0 6 2 3, .rise 6, .rise 7]⟩
private def row24 : Spelling := ⟨26447,.window [.rise 14, .linked 0 6 2 3, .linked 6 13 5 6, .rise 13]⟩
private def row25 : Spelling := ⟨26459,.window [.linked 0 6 2 3, .same 6 10 5, .same 10 0 7]⟩
private def row26 : Spelling := ⟨26463,.window [.same 11 0 7, .linked 0 6 2 3, .same 6 10 5, .rise 10]⟩
private def row27 : Spelling := ⟨26467,.window [.rise 14, .linked 0 6 2 3, .linked 6 13 5 6, .rise 13]⟩
private def row28 : Spelling := ⟨26471,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row29 : Spelling := ⟨26483,.window [.linked 0 6 2 3, .same 6 11 5, .same 11 0 7]⟩
private def row30 : Spelling := ⟨26487,.window [.rise 14, .linked 0 6 2 3, .linked 6 13 5 6, .rise 13]⟩
private def row31 : Spelling := ⟨26491,.window [.rise 6, .linked 7 14 5 6, .linked 14 6 6 5]⟩
private def row32 : Spelling := ⟨26539,.window [.rise 7, .linked 8 0 6 7, .linked 0 6 2 3, .rise 6]⟩
private def row33 : Spelling := ⟨26543,.window [.rise 7, .linked 8 0 6 7, .linked 0 6 2 3, .rise 6]⟩
private def row34 : Spelling := ⟨26547,.window [.rise 7, .linked 8 0 6 7, .linked 0 6 2 3, .rise 6]⟩
private def row35 : Spelling := ⟨26559,.window [.rise 9, .same 10 0 7, .linked 0 6 2 3, .rise 6, .rise 7, .rise 8]⟩
private def row36 : Spelling := ⟨26563,.source ⟨2, ⟨⟨0,false⟩,#[0, 0, 17, 18, 19, 20, 21, 22, 0, 0]⟩⟩⟩
private def row37 : Spelling := ⟨26567,.source ⟨8, ⟨⟨1,true⟩,#[0, 0, 0, 21, 20, 19, 18, 17, 0, 0]⟩⟩⟩
private def row38 : Spelling := ⟨26571,.window [.linked 7 14 5 6, .rise 14, .linked 0 6 2 3, .rise 6]⟩
private def row39 : Spelling := ⟨26583,.window [.linked 5 11 4 5, .same 11 0 7, .same 0 4 2, .rise 4]⟩
private def row40 : Spelling := ⟨26587,.source ⟨29, ⟨⟨1,true⟩,#[0, 0, 0, 0, 20, 19, 18, 17, 0, 0]⟩⟩⟩
private def row41 : Spelling := ⟨26591,.window [.linked 7 14 5 6, .rise 14, .linked 0 6 2 3, .rise 6]⟩
private def row42 : Spelling := ⟨26607,.window [.rise 13, .rise 14, .same 0 4 2, .rise 4, .linked 5 12 4 5, .rise 12]⟩
private def row43 : Spelling := ⟨26659,.window [.same 0 4 2, .rise 4, .same 5 9 4, .rise 9, .same 10 0 7]⟩
private def row44 : Spelling := ⟨26663,.window [.same 5 9 4, .linked 9 0 6 7, .same 0 4 2, .rise 4]⟩
private def row45 : Spelling := ⟨26667,.window [.same 5 9 4, .linked 9 0 6 7, .same 0 4 2, .rise 4]⟩
private def row46 : Spelling := ⟨26671,.window [.same 0 3 2, .linked 3 9 3 4, .same 9 14 6, .rise 14]⟩
private def row47 : Spelling := ⟨26683,.window [.linked 5 11 4 5, .same 11 0 7, .same 0 4 2, .rise 4]⟩
private def row48 : Spelling := ⟨26687,.source ⟨30, ⟨⟨11,false⟩,#[0, 0, 0, 0, 17, 18, 19, 20, 0, 0]⟩⟩⟩
private def row49 : Spelling := ⟨26691,.window [.same 5 9 4, .rise 9, .same 10 14 6, .rise 14, .same 0 4 2, .rise 4]⟩
private def row50 : Spelling := ⟨26707,.window [.rise 13, .rise 14, .same 0 4 2, .rise 4, .linked 5 12 4 5, .rise 12]⟩
private def row51 : Spelling := ⟨26783,.window [.same 0 4 2, .rise 4, .same 5 10 4, .rise 10, .same 11 0 7]⟩
private def row52 : Spelling := ⟨26787,.window [.same 5 10 4, .rise 10, .rise 11, .rise 12, .rise 13, .rise 14, .same 0 4 2, .rise 4]⟩
private def row53 : Spelling := ⟨26807,.window [.rise 13, .rise 14, .same 0 4 2, .rise 4, .linked 5 12 4 5, .rise 12]⟩
private def row54 : Spelling := ⟨27039,.window [.linked 8 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row55 : Spelling := ⟨27043,.window [.linked 8 0 6 7, .linked 0 7 2 3, .rise 7]⟩
private def row56 : Spelling := ⟨27047,.window [.linked 0 7 2 3, .rise 7, .linked 8 0 6 7]⟩
private def row57 : Spelling := ⟨27059,.window [.linked 0 7 2 3, .same 7 10 5, .same 10 0 7]⟩
private def row58 : Spelling := ⟨27063,.window [.linked 9 0 6 7, .linked 0 7 2 3, .rise 7, .rise 8]⟩
private def row59 : Spelling := ⟨27067,.window [.rise 14, .linked 0 7 2 3, .linked 7 13 5 6, .rise 13]⟩
private def row60 : Spelling := ⟨27071,.window [.rise 14, .linked 0 7 2 3, .linked 7 14 5 6]⟩
private def row61 : Spelling := ⟨27083,.window [.linked 0 7 2 3, .same 7 11 5, .same 11 0 7]⟩
private def row62 : Spelling := ⟨27087,.window [.rise 14, .linked 0 7 2 3, .linked 7 13 5 6, .rise 13]⟩
private def row63 : Spelling := ⟨27091,.window [.rise 14, .linked 0 7 2 3, .linked 7 14 5 6]⟩

@[no_expose] def rows : List Spelling := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63]

theorem actual_check : (fun l : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling => l.all (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.Spelling.check Headers.EightAnnulus.bank)) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.EightAnnulus.Block005
