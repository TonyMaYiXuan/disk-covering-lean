module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block000
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 84

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block000.signatures,
  .extra PhaseExtra.Block000.signatures,
  .extra PhaseExtra.Block001.signatures,
  .extra PhaseExtra.Wide.Block001.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2035, r"00C1&0RRv41q1?EGeZXkQUG)[YCiyWR9[EeXnkqE,7w9/IL+fsC^_gypb$L@rn!w%1@a%e*~kot7CvhjQyXLeV2Dlmf*~t4I2N9=]0m86c!6mQrfGpXPHcf3-9)20MTjGo#qyvU1j)Zms1REO?)UEAm4*PEn=^cNkP-S~1tZh6W];vB1RTlSTZ%9W7GQvRfeG[%pl$:f/4e5H0l.KK9_F3VDXojpOq/l/0&*,svUa;zTDhSE07fgE2pW=O/A.[?=JTUlT7GO/nYn8KR&8M5UjYGAPy++Zz.@+)pDj26u0VVt0r/,v?ka[%ix3$-Q0IVH.94ir1n_@zP#+-#P$bWrC9[%l0t2yOJF:D4kTP,/)&ihH5P416,KC%:;O,MkwX-jMDhQDtf%_(45I)^3EA]9I2tgooNDd?HI1HAvfUrQ~^7HzhAR$?zv/bnN2=6j5q48#rco0k:Up8sL+6bbGXh4Jzzp7tW%qn.Lg13#)fxA2jv-,jlASzt)1*HqnS&&MQCe#Pc1dw3KP*5SoBY/GEe@5*pa1ie.L.+G$89!JCS?,SJ$ZgA/F-3jHrOz@~@FCR?gbnE65M7E0%K[Fr2_,-+1Owp&-wms6!2!uyh)e@qYLE*jvVDO0ZI[G3$sl+b8)hqlCKzgh@0O9i0MNk=TQ7Z75(LCBz5Q$iP#UxO0s^yAp/1~vATm:B1B3[jbtoBx4Cwpc1R/@jLxw@O)rMp!90(K+kVc;=FOOCM]2:^-,4US%9_o?tdjcpR1Ov.+=v.Of=Ies8ARs]sva6teyg)YkSddUYzAFy-/^zYbgFvb)z&$/.Jp:nq#dIH#4uN84fOLJF;/U^X.Xr*Lm~R#aA=E_GBLM*5[A[l5DTn0rGJb5RV$+8,1&Fr+Xdqz(JNWwrlnVfYpPvX.X8@V1JXrvNW?gtd*=CDbGBz4K0TU"⟩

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

def word007 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 1
def word016 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 1).take 1
def word017 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 2).take 3
def word018 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 5).take 7
def word019 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 12).take 2
def word021 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 14).take 4
def word022 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 18).take 1
def word024 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 19).take 2
def word025 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 2
def word026 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 23).take 4
def word027 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 27).take 6
def word029 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 33).take 1
def word030 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 34).take 1
def word031 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 35).take 1
def word032 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 36).take 1
def word037 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 37).take 2
def word038 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 39).take 1
def word039 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 40).take 1
def word040 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 41).take 1
def word041 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 42).take 2
def word042 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 44).take 1
def word043 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 45).take 2
def word046 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 47).take 15
def word047 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 62).take 9
def word048 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 71).take 1
def word049 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 72).take 5
def word050 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 77).take 5
def word052 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 82).take 2

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block000
