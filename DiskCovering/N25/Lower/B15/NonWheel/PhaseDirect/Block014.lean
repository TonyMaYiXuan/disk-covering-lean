module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block024
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block025
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block023
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block024
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block025
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block026
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block028
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block029
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block014
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 125

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block023.signatures,
  .extra PhaseExtra.Wide.Block028.signatures,
  .extra PhaseExtra.Block024.signatures,
  .extra PhaseExtra.Block025.signatures,
  .extra PhaseExtra.Wide.Block029.signatures,
  .extra PhaseExtra.Block026.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2615, r"2mw./f&~._iv)xOi3ErQ0s#O72;YcLL?M.i2XRnVPoG_?TW4B,Pupbem_KGh]cToGPIc$:JXf4niQxHJ;P]z80H;pFAR6ZsnE~4N2WJ7~:G)ja#eg+WVg&4A,-K@&gD@8iv,%)ZfLTnRf[jHv0LvC210)0E0hTakpWFGe+?B/npcn[i]=:NA2m_g]yI;*D2tED3/TI?T&wp:qvT^euoInTvZT:$y8:#0SKosSWOPs+7aee-3]=SYtqzni3(+]K)ddNQ:fbdWg^Lp+)-3kLqg^vYf7z~00ME0mHh87@Lg4.L@qYaRNNGpN;C-flhh&VwR3_z2AxyT2?7Ekl@^Gy2afq+2=ze)g?2*,c@K.+;bJHPMa)euiW+#pWo)BzxY1n4sd5)31PlQ0kn&?SOhgdiZJsDZ(N*ar4;cB%q03Wx?y+Vm[l=Qwfnh-z]t4Z#8MDFOO&a7+kuAI4!+k$]2@VgdvqA.O~(1VDy3;s5S#h&KT:]9Nn@#t-Mm*uhkw[!@xY1Vott2=NuI/b&d:K7.GA;g2nR1)%]3xzr^xLkJH1@RIrHV1OVOybb6LiURmuH$lE_lu!V?FO]$pHRKRL3/8LU(FFKS1=yB3fP]u#!U7d-wc4r(CRo7NcGy=DUQjjff*3ap7GUUb0;[1/+(HkfDVw!iV_Qtk3:voqABb~/E!rSxTu=:I.:)dHf$SiZ4&I2s5I4pK]d3qD1OX5^K-0.oi6me;f$!@J9JmW1H~z=*2~muQH~#HY2O*HCucQV:AdaXv.?lx_2z,Nlp.*GkG7,i9#D6A0W$&ngL_-AA5upHNAb:-bPpY9r?bigI#em:ojRt@EV1e01BoM&;fXGLz3kVw!]#X$LnnVGU0A&V%3DJgGQf3-5C:RI?z,B-dDKQ?LkT4PhKy4sUwP13yfXfbn24)8YL.U,D4B7)P2n=K--X*L%Ucn#d!rW#E5U~75D)GNkDoT4O3Xl#Ahqx!tvk;&yQ3bRBKp9H;v@OeJFpvgQOK?!m9w])N*6.EmgS6,-TK!cC]F5L_S3tlZr6E4psvd:_#01]LbwCIp1o&YfAkv[j:4e%mi1CnRvz&[Z2HzM&0Ls&-fSUK^LIDID39)7vL~*VV2H!S-0GN]b[m+pjA]J-m0$~J~-];Rwec!4R.uqg+55Fu9)&+q6;hqMrXuwQh(hHKkA[icBu:m%^OP~baU;%-z.)px!2pa;qa6_+iWd05nptKPHhOmiAgfB,zfWT+O2wr+s0wGfg5WTdm0W/A!r/_4heh^X~A214*M)+[$4Klx^0SJIKUXuXPctep1[f#nL2,yfqo%q_Y69gL2n1B,q7J0%$[CvH?=SWjsHh:C8f[1BL3ngiQARwQJ]3&@brJw/]3Y5aPt-h+G3E0B7wU]cjOg@T5dxeK,fbf7dE)yL.Nop3pA#3AH7tPQUIdB+5"⟩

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

def word506 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 5
def word507 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 5).take 6
def word508 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 11).take 2
def word509 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 8
def word510 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 1
def word511 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 22).take 5
def word513 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 4
def word514 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 9
def word515 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 40).take 1
def word516 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 41).take 7
def word518 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 48).take 8
def word519 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 56).take 2
def word520 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 58).take 9
def word521 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 67).take 11
def word522 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 78).take 1
def word523 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 79).take 9
def word524 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 88).take 1
def word525 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 89).take 4
def word526 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 93).take 2
def word527 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 95).take 8
def word528 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 103).take 5
def word529 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 108).take 2
def word530 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 110).take 2
def word531 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 112).take 3
def word532 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 115).take 3
def word533 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 118).take 4
def word534 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 122).take 2
def word536 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 124).take 1

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block014
