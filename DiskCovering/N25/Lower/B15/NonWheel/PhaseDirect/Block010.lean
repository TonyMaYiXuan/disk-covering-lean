module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block013
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block013
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block010
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 135

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block012.signatures,
  .extra PhaseExtra.Wide.Block014.signatures,
  .extra PhaseExtra.Block013.signatures,
  .main PhaseArea.Block002.shapes PhaseArea.Block002.publication.val PhaseArea.Block002.publication.property,
  .extra PhaseExtra.Wide.Block015.signatures,
  .extra PhaseExtra.Block014.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3055, r"00C1&0RR]81q1?EG*k%)VE],(hkpQvcdxiN+b3/E:uR!oa%&C?Oq[#x,_5IY9vj2~!Sb_:c+)4!7k^z&0%~tCR0I%WC.16cAPB-~V*6??A@8Fq2$cIwE85jy:wx:52N21@IbPLRfX.Up0Qf/_2nQ=)&;?iFKyuBhfZ)Nv4qn=NAUSIAKyaZTE!:1;)CGhGD;^.p5IJ)6fz1G:HwxEo4qO#T1Dl)35vK)V!n@?wO&Ay]8RYMf]b7Hu1&ID3P9?Bj25:/]Q-C1xASN)5p~Sk^z4q8B=Ib7=e~M]:jB!tAa1Dq97mxzWVgk/,ax4mv0c19iO_HOr8&z:]7!Ttg04(J&vJQcP0f6][C.[Rf*Q3y29f)&S]A.~-VW0[QWP/bBOu$V5Qr6;2-g_f&i0T_3G&s[-pN]kdC@z(WanI*N5D*k7jC-b!A2Z;r52*cMK#NI[:L9tF4FG*,$b:9=J=CvAEm9uFd+E;@(1B~*kA5_)gm?-DY/TK=APC4jHb9a,KtGUu0;#zTPz))8LFISYwh.^&9(Q0S=4]JR0E~-$4pZ[CKtAJOfe?w,Ek*;ak$7FKfXM=u?^J*s(jcoMbPc2gXFwLM@FyI-1:pf^LX=[kmMws?=(!y3W08E@z+j*mA?=]iA@8U?;(q=#0:lJ%44=GN0AS?qfU!Xlq6QAx7oq[Yddvn;qC?nD87KYUAV,unM(rRIc7t#eCY9R2c^edrvjT8~CxiskN$GazNI,r5*$2~$T**CdhQk!0HR1*ZHVH)!N?(zpNWIh-kmTOjYqe+!G0$:u,pm6;@7z-43==2SV3rtF4FFAxeBA@swd*I8)D37=A8O18ccGx*Be[WCcDUfLbqF#!Odwh;%0F#=2z29ouL+035J=ER^7^g4?[HrP1WVaha2Y6L%D;W@gCroJ:rVuD=eLCyFa=Cq2tg5jS[E:HLITTa-CP4,oXWqnD)7@mE3knxxp$@PGcS!QM%I[;T*x34DUlQgmxGWv42&~bl?[_iLuOu1oT11O0t$=4QXGK!d6^1Uc!5xZ0:FcX1lV+[X[m=AV4e?YI#s~.A4CN1PY5cA5,MR(6Nm%?ED=Oqu)_b[B?hD:3b!l+6,WZYns@)&vB6a*)dK^vnE;CG1V#wNr,k~wFF36?Ao&oq/SrXs1@*OcD;^uL1QKLkC=CPsx1%r+6O:X_3t,^Pm~k@28/-OtePr[*T[Yyd!:yZn0r7%3(ymkCWI)KBTY#~?5=ZSr*m$T%h$t&[%B(b4AfUCdh!DXvfU=?ZpA(cAhz52pa4raa-hcLo(*sb#XeZ+c1D0]~JwhX)fDQ,DpdVqv3IIHxn1N,dHUX866aoV,QwT^nS-zChxEK@iXC4-]Ch&0YAXJUR0-t1OtcOAB5g[Jk&h$9Mf_1Sk?tf52GL]QEq7S47x#!i//~MvK!W]eVQ3Nx9Jp/OTIocTM2hqQ5FlZ#muhrlpfZotNfS81w/pVOA281qN8VB]T)wq6,(2kS==@HAwJ8TA%01"⟩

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

def word387 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 2
def word388 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 2
def word389 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 4).take 11
def word390 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 15).take 1
def word392 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 16).take 1
def word393 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 17).take 4
def word394 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 4
def word395 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 1
def word396 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 4
def word397 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 30).take 3
def word398 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 4
def word399 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 37).take 6
def word400 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 43).take 5
def word401 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 48).take 13
def word402 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 61).take 8
def word403 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 69).take 3
def word404 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 72).take 7
def word405 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 79).take 8
def word407 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 87).take 1
def word409 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 88).take 12
def word410 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 100).take 5
def word411 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 105).take 10
def word412 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 115).take 10
def word413 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 125).take 1
def word414 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 126).take 1
def word415 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 127).take 1
def word416 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 128).take 6
def word417 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 134).take 1

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block010
