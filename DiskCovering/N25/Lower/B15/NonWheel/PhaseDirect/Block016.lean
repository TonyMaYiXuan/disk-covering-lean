module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block033
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block030
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block031
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block032
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block033
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block034
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block016
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 117

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block030.signatures,
  .extra PhaseExtra.Wide.Block032.signatures,
  .extra PhaseExtra.Block031.signatures,
  .extra PhaseExtra.Wide.Block033.signatures,
  .main PhaseArea.Block004.shapes PhaseArea.Block004.publication.val PhaseArea.Block004.publication.property,
  .extra PhaseExtra.Wide.Block034.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2650, r"2mw./y9yNA&-+~$(FDB&(*)84)&$f900h;r1OoyARSE^MKvzUGzW=heEiu#j:?jctG^tlu&hw1!j,R=73!U8OPcG,/#[1aDb(VLNfINm+c;cKU0syc-1y9ofB:=Ja0?oQFMvx4tqj?veCW(j%0X,TZxfy@(A[q/W4OH[uN(IcwV1N(_TM#aWyzFTM0XF)_ZsY~yL-(QZ6Z47ZxP!WP?bk)/1W=9Dfx4N*P#g#hf(*bi19mf.fZm^*51;,5IRpg6lpDdAUhbjrl8sPi$3cuBX6@,]AQV6!ra&KZ(SUqG0ru#Cts)2R;cKrQKt9wPfM^nsLjc$4$SMK:e+O@q@=FgGi_*Xq&UhJ+5K.lJ@#nn[JK3CoYJi$@2!]!DC=(m4p&~#Z*G#_.Dd?V(3/aHmKyOMTna.#jC.F^TyO.1&[GsMuG7l+$I8eY4mI3%6HV@QAPXPjOkpuEstO(=+1x5ijC[1Iz2o;wk?)ldKL-_JQ?BGhx1B7US^11y%8T:$#HUhXKIZ;8nY#/EJK^K;qih&^De2joWAr]s;vYi0.N2vMpK7DMm0x*H%nEmrH1^xwQ@uk5Mp[Z.-]J6*uJ.tY7f*B3.i2EJ=@dNjwA/a4]a1$XQNReNIBR;mgiRgjl;soxTBuLNEk:9h:zlWe8Pe4H/jDAXgQ~YQE]PYPDh^DCn1kt.3lU]vf31lEJn/b[^-fRx82]rrcpDwry:!2W$CTHaLg:dSSKEP~F[AzsBz.mh,5(Ywa[UpWG4hrdnol-e$92Q%$U^bjubn3uzJ[nl?)&R?vq!1ags3IaFtb_QSNq[me3@?hTs1S(R46GngAY=LMiG+YGge$Gp1XJmE3h!71k:ur+PXEo,bXgFH.5&]+C;)pGP/=%6FZNOcEsiXKiEue&XaooU;VwUPDlz-?]ny8c27+]38e-]43EU1&RdOxk%YZUrK0tDb&?AGJ2%v_uA(9~fgUWz#]e[%hBako/2-BI$95u^,5)DZKKIR@[!9O_c1L)QO3G5J=z7ReC$by7G%115&1BCejAUROk0;ehN;h7;f8ti%lf/p;A%bNm$j0D00FnZWfCy$5/*OS!%ms0PD(a1[aFq0T,,p?bRoGMeJqBbx[e!zV*@,F$LJY?mpn*f,=3.L&l&xi]M,-E#)p$2p#1n%eo4_UQMAnFt,6sq&nP9&iO&[OXHFiNkX5C_KWxoMDNPKY3g!R~QKK1J5URW*XWJ7:ra2inrWz*ncpy%BKI$hv95(vVlD5JwYu08pQu#U$P9G6@Th1f%5Nq;;UQA3Na-J^Mi7j#dDsW[0.GW%Z~47rH2?"⟩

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

def word570 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 2
def word571 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 8
def word572 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 10).take 10
def word573 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 20).take 18
def word574 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 38).take 3
def word575 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 41).take 2
def word576 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 1
def word579 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 44).take 1
def word580 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 45).take 1
def word581 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 46).take 2
def word582 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 48).take 2
def word583 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 50).take 1
def word585 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 51).take 1
def word586 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 52).take 2
def word587 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 54).take 1
def word589 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 55).take 3
def word590 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 58).take 1
def word591 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 59).take 1
def word592 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 60).take 12
def word593 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 72).take 5
def word594 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 77).take 6
def word595 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 83).take 12
def word596 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 95).take 6
def word597 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 101).take 3
def word598 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 104).take 6
def word599 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 110).take 4
def word600 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 114).take 2
def word601 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 116).take 1

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block016
