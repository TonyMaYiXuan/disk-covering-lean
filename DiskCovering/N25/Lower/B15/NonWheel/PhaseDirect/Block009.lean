module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block013
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block001
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block013
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block009
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 110

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block011.signatures,
  .extra PhaseExtra.Wide.Block012.signatures,
  .main PhaseArea.Block001.shapes PhaseArea.Block001.publication.val PhaseArea.Block001.publication.property,
  .main PhaseArea.Block002.shapes PhaseArea.Block002.publication.val PhaseArea.Block002.publication.property,
  .extra PhaseExtra.Block012.signatures,
  .extra PhaseExtra.Wide.Block013.signatures,
  .extra PhaseExtra.Wide.Block014.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2684, r"00C1&0RR-I1q1?EG*k%(VE])&@dfs!ZR.?y(+r)fjGi:ft*XiM,m,RAD+kKS]=Z+;(EBItE86G:lz]u26IZ$c@vjXcAPBQP-M9SHI0K7hcC4Hqu,Ff?hY^tx=oL~cg$fm!Occli6c7Sy]+J1ffhvB;frSm~V1n]YObj6b%A4dM/^6daXU6mZ-Q?F3Ki-kp@-3UYtJ?!leA/smn!-&k;.aWx1[kMVq3GNMnehNce7:*.hFVO3]apehwLfTk(E79iYXd5N&!8r?Ud;bn5DlE#.*Mio1V7f7hkC$f2s^w:r15_~Q^X8a!]Pvo53OVjGY[p,-C_UhC_O.gt3X5[!U6lXx(G%A[&04Wcd7-PNrVPo06dS7skJ-U.9F~wIMZ#dtbi#[3Zb:U,pR;RYtG0x]d7EQK/lo?CrE(UARcokPi=ajL/-F6E$:?s5J[vvKzJWOfPj4p1q)$?!R:kxXhWm=xdCE/pu[22Fv;g7Pi[,ZR0#r77[VUfq(G;R(,0LsTwP%:K.W=I@HRV7&Ij%RS!&P+n1DVI+XM,R4TJ^RihkSF54mUt03J[+-suv&=EpnmgFqR209c=[f7yeXKrmBrK]SCB*B4q-f^yiIMsaGL2qG@_.O(3Nlm/GQFd0_n83,:uC#,2OXiNmeoEF9c.n)*c2mugEi34MlSfuW6U=#d@Fk/RQ[TOAzKzJemo7#XrtAU%@p_D?@5?gvUT?.gVfaD.dCd5EMu8$=@5JM;tuSUQoIH=G/K+,XCeNU;/2IhQ#F0bq;Fh3afS.@&0z,&NSI#)q(9fAieIUr.^@gB+!/_0T]1qIpoA@$4^;0qmFv=y?F@db_ILK#8.76,@^;C[:fCvk:SOf0#GI!u6N/:;F6&x^H62nK9!pbiiefhp%o20]R@2t+QJZSW8xL~ldwiUWiU61sdMP!EV4Svx:*T!Lyq1^ksZ3:O6$Tct.[AzQA[AXFe-Yaw8Aks:b74g;VxcXz$16%-X&&~QEw;).]V1%wkKg6]aXlSLIN:b$-gR6t~=e)RgfA&G#h1L!^k5DXGzfYdl~I3J^@U@M^^H=Dr:0%QU80W/&i1jGrVeevYvUW~vUl2V9Y:)FG/2EDf%%QIVA2juV1VZzW5pg15O6hOc_a9?KJ(_1]eU^09-aLQ^hg_VU!0$~I~?8o&Av-y$6rb7b$;wbQr3#b8S5Ed:nb6[_1%kdF!APR~C1ooH.V;qiu0W:Zd.8%;lfiAWQEp6lkWh-jZ(EzZ3&f#4-fohx+RJsnKAeWR24];wg"⟩

@[no_expose] def decoded : Option (Array Row) := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.decodeBlock banks payload

theorem checked : DiskCovering.Exact.Certificate.IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock accept blockSize :=
  DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

def tickets : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.bindAll rows rows_checked

def word357 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 4
def word358 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 4).take 9
def word359 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 3
def word360 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 16).take 5
def word361 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 3
def word362 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 24).take 7
def word363 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 2
def word365 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 2
def word366 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 35).take 1
def word367 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 36).take 2
def word368 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 38).take 2
def word369 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 40).take 15
def word370 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 55).take 1
def word371 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 56).take 4
def word372 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 60).take 2
def word373 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 62).take 6
def word374 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 68).take 14
def word375 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 82).take 3
def word377 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 85).take 1
def word378 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 86).take 3
def word379 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 89).take 2
def word380 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 91).take 1
def word381 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 92).take 2
def word382 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 94).take 3
def word383 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 97).take 1
def word384 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 98).take 2
def word385 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 100).take 4
def word386 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 104).take 6

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block009
