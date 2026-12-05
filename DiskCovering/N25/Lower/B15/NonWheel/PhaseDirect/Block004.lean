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

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block004

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 67

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block004.signatures,
  .extra PhaseExtra.Wide.Block004.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block005.signatures]

private def payload : CompactData.Payload := ⟨1392,
    "1v 4y 2 5 6 7 5 7 9 0 0 e 4y 5 0 7 8 0 7 9 5 6 9 6 7 9 3 9 9 0 1 2 @k,3 8 @h,7 7 8 @k,6 3 50 7 @p,3 0 2 9 @1a,6 2 3 @w,3 @1u,6 f @q,4 9 1 2 3 1 3 \
      9 3 4 9 4 5 @q,9 g 50 5 @q,5 @1a,c h 50 4 3 4 5 3 @11,4 @2n,4 0 0 i 50 @36,4 @2h,4 8 @14,4 @t,8 @1a,4 7 8 @r,3 4 @w,g @2q,a @w,5 5 51 @49,i \
      @2i,6 j 51 @3j,6 @49,4 @k,8 k @k,7 @14,c l @1u,3 3 @1r,7 @2n,8 @q,6 m 51 6 0 8 @43,9 @7j,7 0 0 n @1d,6 @q,4 @1a,a @3x,5 6 52 @3x,g @z,6 0 0 o 52 \
      2 @b,7 1 7 53 @5,3 @y,7 @3u,6 @3a,d 2 7 53 5 0 @k,f 1 8 54 1 @h,3 0 0 p 56 @1o,u 8 56 5 0 6 @n,d 0 0 q 56 4 @e,a @cs,4 9 5a @1x,u 9 5a @3l,i a \
      5b 3 2 3 4 2 4 @e,6 b 5c @6g,f @q,8 0 r 5c @14,c c 5d @e,c d 5e 1 @10,5 s 5f @hg,7 @ew,b t @k,3 @dd,5 @d7,b e 5i 5 @9a,f 0 0 u @k,4 @4c,6 6 4 \
      @br,7 v 5i 4 @ce,7 9 9 5 @69,4 f @h,3 8 @ji,c g 5j 7 @b6,f @60,8 h 5k 2 @dc,6 0 3 0 5k @11,i @4d,5 1 i 5l @hw,6 3 @dz,8 @ep,e 3 1 5l @4p,d @2h,4 \
      3 2 @1g,4 @1d,7 1 2 3 @1g,h 3 5l @mv,4 @at,9 @5r,a 3 4 5l 6 @q,c @4q,7 3 5 5l 4 @jz,9 @h,5 6 @1u,3 @hz,l 3 7 @17,3 @jz,8 @17,5 8 @17,3 @9q,4 \
      @az,4 @2y,9 @9w,5 j 5p 4 @6n,8 @n,4 0 3 9 5q @f1,u a 5r @qp,9 @7x,6 k 5s @cu,h 3 a @k,3 @cu,g l 5t 3 @y,a 1 m 5u @ag,9 b 5u @hb,i n 5v @c1,o o \
      5w @1l,9 c 5w @k9,7 0 9 9 7 @dj,4 p 5x @22,h 3 d 5x @7g,a @17,4 3 e 5x @1t,9 f 5x 3 @8v,6 @4h,5 q 5z @6y,u b 5z @l1,7 @f4,h r 60 3 @om,9 0 3 g \
      60 @hq,4 @aj,5 8 6 @2h,4 s"⟩

@[no_expose] def decoded : Option (Array Row) := Codec.decodeBlock banks payload

theorem checked : IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : IndexedBlocks.CheckedArrayBlock accept blockSize :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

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

def tickets : List PhaseDirect.Ticket := PhaseDirect.bindAll rows rows_checked

def word178 : List PhaseDirect.Ticket := (tickets.drop 0).take 3
def word180 : List PhaseDirect.Ticket := (tickets.drop 3).take 6
def word181 : List PhaseDirect.Ticket := (tickets.drop 9).take 6
def word182 : List PhaseDirect.Ticket := (tickets.drop 15).take 2
def word183 : List PhaseDirect.Ticket := (tickets.drop 17).take 2
def word184 : List PhaseDirect.Ticket := (tickets.drop 19).take 1
def word186 : List PhaseDirect.Ticket := (tickets.drop 20).take 3
def word190 : List PhaseDirect.Ticket := (tickets.drop 23).take 2
def word191 : List PhaseDirect.Ticket := (tickets.drop 25).take 1
def word192 : List PhaseDirect.Ticket := (tickets.drop 26).take 2
def word193 : List PhaseDirect.Ticket := (tickets.drop 28).take 1
def word194 : List PhaseDirect.Ticket := (tickets.drop 29).take 1
def word195 : List PhaseDirect.Ticket := (tickets.drop 30).take 2
def word198 : List PhaseDirect.Ticket := (tickets.drop 32).take 4
def word199 : List PhaseDirect.Ticket := (tickets.drop 36).take 1
def word200 : List PhaseDirect.Ticket := (tickets.drop 37).take 2
def word201 : List PhaseDirect.Ticket := (tickets.drop 39).take 9
def word205 : List PhaseDirect.Ticket := (tickets.drop 48).take 1
def word206 : List PhaseDirect.Ticket := (tickets.drop 49).take 1
def word207 : List PhaseDirect.Ticket := (tickets.drop 50).take 1
def word208 : List PhaseDirect.Ticket := (tickets.drop 51).take 2
def word209 : List PhaseDirect.Ticket := (tickets.drop 53).take 1
def word210 : List PhaseDirect.Ticket := (tickets.drop 54).take 2
def word211 : List PhaseDirect.Ticket := (tickets.drop 56).take 1
def word212 : List PhaseDirect.Ticket := (tickets.drop 57).take 2
def word213 : List PhaseDirect.Ticket := (tickets.drop 59).take 4
def word215 : List PhaseDirect.Ticket := (tickets.drop 63).take 2
def word216 : List PhaseDirect.Ticket := (tickets.drop 65).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block004
