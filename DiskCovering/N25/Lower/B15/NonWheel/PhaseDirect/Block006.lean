module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block007
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block007
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block008
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block006
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block007
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block006
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 126

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block006.signatures,
  .extra PhaseExtra.Wide.Block005.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block007.signatures,
  .extra PhaseExtra.Wide.Block006.signatures,
  .extra PhaseExtra.Wide.Block007.signatures,
  .extra PhaseExtra.Block008.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3055, r"00C1&0RR]81q1?EG*k%(LI5]2e;I@rUFSLntd4bO,5l(XUC!:fQ:uz^VqyWs1Azefe4SnJpmyf~/);tzI:^slOu,Nn0D%_lKunF)%%GPfz&-QeJm=9SU6#OJfD6Zhz.[--2E9BB@rx#f5E#gyVsB6:fpn=51j7UXKocZb,ynKMXVf0d7i0ow&;_wQAqccL#v]OhA1o$F51p$_Kw&2k2Gc@Dkc-_Vl]ffbM.WOc5o~Y3&VlTT2ZY.3neu/idItc22LvXc)eN]g3Rf3(Hss$ye^[dF6[/r[=Y[Q@4uFg+H[ogVBM1u[c5m;e!39Dcd+f*rK;qVGh*+o+vp[)d3doJCpevJvfk+Y~0m3Ma;A!#w!0sh,Gy.SNGl?cio+o&3joV,$0ModgBA2H46T86?Kwc0CNO+~K6_~6_o?XI6.Vyfk2MEXm0mA-o8puP8L6C~sknvl4Eq+h^PA:s6a^MDglPiGm2ZNvwfPA4[5Q8c(vS42fxs)NuP[6JPpmJ]Q-6OfhRu3V8Ko(DY@O_7;d]fjSv-kp&q,O(T5IY.Z&IZI$sH7uEB7y?AH150LLmbNjLWmM=I$#+HKx9E7G5_MZLXH9Q4@_Dvw4fgZC1]Ppta!)/7+HvbMnE^)GezRIfMg)#1&0LCMHjn@fPi3HbE6ltPU2Wz=_&TG2nPZIz.faRfg/]j-DG!PoPEX#m.SA/-R9$Q9M9T56m8C&!@+WVk&%n_1A,C~It[JFu=gdca1#UoAS@74i2xoB]CLHg8MG([A3,1aX2AAt5db,SY:_%^/tLwSs_tRV0e*SWNVpG)4UnL68nZp00%L~B)f%)ecui$=vPSJsiv;L@7AHpSAmheR2-I3%Ao&a)lLtU#6ca)LO7IYELI$HIa26Z_FhE$*tR=2igb~e]!Vn-lfq_!^xdaaY+-a5j2f@tO$1RU!9/.Ud.zQA1MCAdJ$Q%d]S0FNAPiG)(3k(A$qU8WE9&rH4J(:gV$RG=x-efDU44f@u$UtCl$FE6%=jx155~S$$gC2Ow*&e;sgeC!s:Cq;&5$bguCom(Vi66Jsj2Oa;e*B.rU_2tgo/OAaUi9RCWpVp]wd80Ehz!3U:PQKr,cFEOF]glF2gn5;0rR^+djtZ7ivi$J1WE_70r*jnoxtR)Ws+b#gRnq8.d9c,5D%SY1F%32Sl%8&VhX?J2E?$HV~]C[U]*]Az/N0_&?d+%0OY,qQbKVa1LTJHJ~(IsK3vz_0c4y&7tIRMklY%[q8vjg1(PyhN]#;?Ac4sh7!C*za#bKQfvXNcu#+-Ws*i(MOb!b(=.yoaIR^JUUGxGtK:;6KFcv5isKkoaBv*D/z(6A81:*ui"⟩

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

def word259 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 4
def word260 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 4).take 4
def word262 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 8).take 1
def word263 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 9).take 4
def word264 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 5
def word265 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 18).take 3
def word268 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 1
def word269 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 22).take 4
def word270 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 1
def word271 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 1
def word272 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 28).take 1
def word273 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 29).take 2
def word274 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 2
def word275 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 2
def word276 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 35).take 3
def word277 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 38).take 4
def word278 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 42).take 1
def word279 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 18
def word280 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 61).take 10
def word281 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 71).take 2
def word282 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 73).take 5
def word283 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 78).take 8
def word284 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 86).take 2
def word286 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 88).take 11
def word287 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 99).take 5
def word288 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 104).take 10
def word289 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 114).take 10
def word290 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 124).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block006
