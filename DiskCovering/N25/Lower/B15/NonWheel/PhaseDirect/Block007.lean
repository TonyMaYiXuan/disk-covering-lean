module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block009
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block009
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block007
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 173

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block008.signatures,
  .extra PhaseExtra.Wide.Block007.signatures,
  .main PhaseArea.Block001.shapes PhaseArea.Block001.publication.val PhaseArea.Block001.publication.property,
  .extra PhaseExtra.Wide.Block008.signatures,
  .extra PhaseExtra.Block009.signatures,
  .extra PhaseExtra.Wide.Block009.signatures,
  .extra PhaseExtra.Block010.signatures,
  .extra PhaseExtra.Wide.Block010.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨4469, r"00C1&0RSTP1q1?EG,L;~Q2.9o*1rG-,&r]u8p+zW$=?=a(+r$GjGi:faD2)0jq@=.)@@;Iwn+SUJL,TS%F[u(F93N56VH-oXT!CylL2S4h!iRI3sPr^Iaoee1+a)1?zB&#i^b68*aXT0P0X42eohR4+uQ!zlRupTbs!Zn1TNK_#1Vl5m:4V-O^oZ/0!2LIPEzu+w)/xhR-$5u5Fbk4#Q,W#=1PH%#?4[HeL-Mo!2tSq%nRiKThizU0^0?.R[s+61ptRK+PW74MH082J^GN)6H=J9TLC0s-N&nt29SiT46SymW:8?R%HH-18L$RegBNO$q8Bm&6elnRkTuz^u+%6FgH~WZV+7EG*f7Ws2FYXY%#2HdY@J:.0rL7l+7Rh7@5WZGuUFLr:.7vOI4[Ytfo3oq,*Fp4momq@76:u_ci0^I71Xiuxo#q,P!k9i,K$@/AW#La?@U5W;Iu84tQ8r8aB9DHQ]lncAlgU^SS+u=D[Ak&2w]i/H;ZM~1Op=mm/CxdkBV6E$OP0G4TUBGCx#k9LoIw]fzl9rcho:w1r)XO%q9UrhzF(5TF5#Fw38qo@CaldrXUZ!]RL7WlIMm%5cm*a-Nh=2K+R0KJe~lU=Gz-D3SRVZfkJqLkC(kHmaSlfrUxMb&ql%R17rZo46xx@VDCwgX~QH4-4&bG8UP%g4XXo_kOp3KfT1vvKvP2Df]-Km/,Gh#d?lDEpgz*L@nqh*q#gP4biwIxq5~?0CNI0bkS$P#lUL:6Fh3MD,Sto$,XAr7HhS6sjX*$Q5PAQJ0L(ya2Lbo5z3rwG+n(72!L:GjaN*d*XIfQ29E7?l6(Af;0tE%G6dOVYFL3ZuFf$,1!l:Xl.O7y0sI5dQ?Ki0$fvHT]12F^5Ds1^*p#d/(,NL8?g$5u.S%Ja-1i_tZIKW.rfMtvyF$3pp3W?X2DYN:@6e@~U@X:y,.w;!oaR7o)/:dU7&rly=U!@q@?YL&$:uE;A3/a+iV5A?iA9?4=Q-(A%3JfVA?574jP2Q9RK%jvjA)C75APpcgz91lz3G#D;aQL.Y0)+?YFiu^4v^y;*/:Ypck02j&0QrzS1A@!4+)dw,2i(qI=W;!.!kI#HA@Bn_rx6$jUmk%PO/F6]C@pkGSX+ES93WzX(hJjrocK2epi[FvgFqiifbpeX?%-c7+zW?SOsvcYuvS5!Wrkof=]]yHR)JW6$OA1rxF(.sSvk_3m=22/gY:_UaR%T%/:hwI-DCK6:.,d@2h;Z:4%6V!FRcAkuwe(NRK=_PR)L7455?DbL/E%UOH,%we,I7;.6yE7Sb-Kyu7%,&SZt$suNC0DExw&RyzfWso*,tOy&E7@v:@UuOaaOTuz+P_Aqb*;OpC;;IXiqhoPmNU[7#EkI#&f;48jJ?O)w0M6Swm~2n!)PsS7YF.O$F~#BP/(L.R:8)VzEc430.#H?eK#T;zsx5NRuD0SGW3wXFo1i5nCPB*6pnJbT@YMm#[$2hz4dKR?x$Cy$Hp2]Mp7vwAcFkp2h?&2oS&XRoUuQvwQTuREn&0t;S)OQld2D@bY8S,Ze#VGV$Qdi/Zryucua&)dY+e6m3&x:N_eQa*h3J+731oIwzu0R[;rW+(xp#x9W!fvXV&8MIvk7.mK_LEdl?v**:)1c46s2pl(TfRZ2$zpVq=fZUUxhB!d%57Gn]3Q++2RSkgg)Cb(UYR^/F0rzb%+v*2[1NEF5I)47Mv.rrn2cmxe;,&GeAda9v08?hPgaP)OBSGd2[UCN#UQz*?3+FTkP.Sxr44~i!2qiD*;[.#]TL!R5K#m^VVAn!-rCb+p;D$~toHv&OL:5%R21Enz!I)~KlDdNU[C9]EH3S6Lm2iX=5@A]0l:AgP;qJdeusaR^A3;A)2pc&d$D%,LC=&[mGyhfg)F,2Z82%6xU_i9o5[@Nqf(I~.g!XI=5HcEKC&PnV-RF:lhWdC7F@1MrLqmQzlao*t!Hi73AL/9d.x1I9IRz2nogxGxfRW6c0Cm"⟩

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

def word291 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 2
def word292 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 1
def word293 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 3).take 2
def word294 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 5).take 7
def word297 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 1
def word299 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 13
def word300 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 16
def word301 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 42).take 2
def word302 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 44).take 6
def word303 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 50).take 12
def word304 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 62).take 1
def word305 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 63).take 1
def word309 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 64).take 2
def word310 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 66).take 13
def word311 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 79).take 8
def word312 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 87).take 2
def word313 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 89).take 14
def word314 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 103).take 11
def word315 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 114).take 12
def word316 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 126).take 4
def word317 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 130).take 5
def word318 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 135).take 8
def word319 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 143).take 6
def word320 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 149).take 10
def word321 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 159).take 6
def word322 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 165).take 4
def word323 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 169).take 2
def word324 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 171).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block007
