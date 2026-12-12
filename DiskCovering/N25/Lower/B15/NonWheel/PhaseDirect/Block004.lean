module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block004
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 67

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block004.signatures,
  .extra PhaseExtra.Wide.Block004.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block005.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨1392, r"00C1&0RRf]1q1?EGgJr%VgNQXaNhs[eYMiE#okZXAD,(c+UY+$:QCEA$zJkg2oOXB1js)q53L=MB+0_E?HM,9P!K==.d6)WldJVBE_Bf*qlIu8p=7MCv~jcr4P7:,AYKRwrK6R1m=EPda3Cij!UEBNCcVTS0fgWmuHymnKnaKTu5^%qFd#n[D*%]56N&.5Ac9uVcu+nxQ~]BJI,6R%kwIPvU^zWcp#aE$7)B5Uf,tswS9Ag+0*PBZ7VqoSph5=&4x$7^b,Vgj0$@si@YMvAuHpg(9lyGH*G:z7*b5syBI)Y87z05U[N.*6E&z!BARpg3tM?3!CXj]!0ogze22Bogm/AT:g7DB2PfY,6rUYg9H!j0[a6x/v1kThUKr!G1g*5p9YYb.?cd..buz*bUY=1]WjQ;E%bbvxl4g%:iA@51JMhFJT+(1kapJTXNfvz^qC/7/iry.[25.kdq.[aSd1TtK$XhI+m5P,w%L6Yy*L..FlfIwzTW~F+8882Q2pkN508NiGnwo98(6(s/4HcPuo2^$3cAPHvzAcAaQ8X^-v9~do/V0-J@1weqvL.)!^(kRmqc:z%1-%wJD2nB[;rgIQbA4wttD3J:sp6JNIBZHm+G^+UY6DaG)0D,&?Od3T2kXfSZcCH4Xa6&ZFw4Ia_Wdt3IrtfdCRe[X7-Baa=TLz/T9^:xTRpyZM)2]=R5Fuu(UmXw;[EWorf@!UL,l:HENe~1z[F;-]HQkhehm-YqGYJ8ZHL&+k3#W5+2%k,dAGQz*DFVT;07"⟩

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

def word178 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 3
def word180 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 3).take 6
def word181 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 9).take 6
def word182 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 15).take 2
def word183 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 17).take 2
def word184 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 19).take 1
def word186 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 20).take 3
def word190 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 23).take 2
def word191 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 1
def word192 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 2
def word193 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 28).take 1
def word194 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 29).take 1
def word195 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 30).take 2
def word198 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 32).take 4
def word199 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 36).take 1
def word200 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 37).take 2
def word201 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 39).take 9
def word205 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 48).take 1
def word206 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 49).take 1
def word207 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 50).take 1
def word208 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 51).take 2
def word209 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 53).take 1
def word210 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 54).take 2
def word211 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 56).take 1
def word212 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 57).take 2
def word213 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 59).take 4
def word215 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 63).take 2
def word216 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 65).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block004
