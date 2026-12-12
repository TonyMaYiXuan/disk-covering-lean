module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block003
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 55

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block003.signatures,
  .extra PhaseExtra.Block003.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block004.signatures,
  .extra PhaseExtra.Wide.Block004.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨1122, r"00C1&0RRZ%1q1?EGgAl#VgNTZd%pk&L,MJIU)Go9/ALn-67ABLK0p&ac-W%1t$LS/a3:^~DTF]+F@#c6W7i,p03Sb$jB:Z60Wd%iKx^s^J9&d40rHr~983hkmh/Ro9svZRZ,8MK9YYxFAC&.zbLUE476EMh&(.(7Tn*(hnaq3l1@U@)z-M69Okw%NyIaH)2nLtO7LahMPBkcASO?P_Ljvhwl6R-EaOyE$S.I8g]0=Qy2jre=C#sklK;SmzP*M-JALQJshyelxI3Qq4q6MUaY$/p[m4Hle1%vXBB%^$25EGCklk$#r.E20lx[BBN0RQy7Gp=A/3kV5:G%nRBx$0r[MDJ6A?.ZKxjt;apAGgR5As^2tBnmdYIY12vBgG)*QoH.:oxH%D+)#Td-]gCbg30P.igyo@hflC32+WH5i[5SwA,own0-T4p?:3F2ZXgU2Ef1[KTZgcbDg-jDKqgDzP/F*Xm2Xsp2G0o:OcDYFFq?8wWH;KZ97h81?s9WPHIKJMA@55ILbdwf3;YLA0DLe.%&l.Sxzqc/E&yhJ5O?z]=AiR?/m;7yUhVv2pr9&4*fk0dm.TW&J@9g,BZvbg$RI39#oq_AfdGD9hwNT00j@[+"⟩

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

def word135 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 1
def word137 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 1).take 1
def word138 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 1
def word140 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 3).take 5
def word142 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 8).take 2
def word143 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 10).take 2
def word144 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 1
def word146 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 13).take 5
def word147 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 18).take 1
def word148 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 19).take 4
def word156 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 23).take 1
def word157 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 24).take 1
def word161 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 1
def word162 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 26).take 1
def word163 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 3
def word164 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 30).take 1
def word165 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 31).take 1
def word166 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 32).take 2
def word167 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 34).take 1
def word168 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 35).take 2
def word169 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 37).take 1
def word171 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 38).take 6
def word172 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 44).take 1
def word173 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 45).take 2
def word174 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 47).take 2
def word175 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 49).take 2
def word176 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 51).take 2
def word177 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 53).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block003
