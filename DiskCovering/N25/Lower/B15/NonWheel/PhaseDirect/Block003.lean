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

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block003

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 55

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block003.signatures,
  .extra PhaseExtra.Block003.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Block004.signatures,
  .extra PhaseExtra.Wide.Block004.signatures]

private def payload : CompactData.Payload := ⟨1122,
    "1j 3r 5 0 7 8 0 7 9 2 3 9 5 6 7 5 7 9 0 0 b 3t 3 @k,6 3 4 @e,3 c 3u 9 0 1 2 0 2 9 @14,9 @n,3 4 5 9 5 6 9 6 @1a,4 d 3w 6 @w,i 0 1 i 3w @5,3 @k,7 1 \
      2 @1j,c @2t,5 1 j 3w 5 @w,3 @k,5 6 4 @23,6 1 k @23,3 @3d,8 @2q,a 1 l 3w 4 0 8 @k,7 7 8 9 0 0 e 3y @2k,o @1d,5 2 3 3y 5 @34,g 0 f 3z 7 @1g,4 8 9 \
      1 2 3 1 @t,5 6 7 8 6 8 9 0 1 m 3z 1 @6h,5 g 40 2 @59,7 0 h 42 @2p,5 @19,b @2m,8 @1f,6 n 42 3 0 6 @6j,9 o 42 7 @7w,h @6d,6 p 42 @5t,l q 42 5 0 8 \
      @1a,7 @2b,7 0 i 43 7 0 6 @3,3 @5z,4 @5t,c 0 1 r 44 5 @31,9 @k,8 s 44 @2h,l t 44 @8a,a @14,4 0 j 44 @7e,i k 4c 4 @1c,7 9 9 3 9 @h,3 l 4d 4 @25,6 \
      @cz,8 m 4h 4 3 4 5 3 @dg,a n 4i 2 @2r,8 u 4j @3e,9 @y,b 1 v @n,a @41,b 3 0 4j @41,4 @e,6 @cb,5 o 4k 0 0 3 1 4l @27,8 3 2 4m @3g,7 @7f,5 @h,3 3 \
      4m 3 @2i,9 0 3 4 4n @4b,e 3 5 4o 1 @be,4 3 6 4o 3 @hi,6 2 3 9 0 0 p 4p @29,9 7 4r @j3,f 4 2 @42,d 8 4r @hk,4 @2d,e 9 @k,4 2 @11,a @7p,4 q 4r 7 0 \
      1 3 @s,3 1 2 3 @kx,e r @2q,4 @f1,6 @2n,g @6b,5 s 4r @8u,f t 4s 5 0 @mu,g u 4t @jn,u 4 4t @1g,h 3 a 4u @1g,u 5 4u 4 @2t,e v 4v 2 @dx,7 3 b 4v \
      @dx,e 4 0 4w 7 0 3 @25,7 @2v,e c @q,6 @g8,b @62,7 4 1 4x @3l,u 6 4x @51,i d"⟩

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

def word135 : List PhaseDirect.Ticket := (tickets.drop 0).take 1
def word137 : List PhaseDirect.Ticket := (tickets.drop 1).take 1
def word138 : List PhaseDirect.Ticket := (tickets.drop 2).take 1
def word140 : List PhaseDirect.Ticket := (tickets.drop 3).take 5
def word142 : List PhaseDirect.Ticket := (tickets.drop 8).take 2
def word143 : List PhaseDirect.Ticket := (tickets.drop 10).take 2
def word144 : List PhaseDirect.Ticket := (tickets.drop 12).take 1
def word146 : List PhaseDirect.Ticket := (tickets.drop 13).take 5
def word147 : List PhaseDirect.Ticket := (tickets.drop 18).take 1
def word148 : List PhaseDirect.Ticket := (tickets.drop 19).take 4
def word156 : List PhaseDirect.Ticket := (tickets.drop 23).take 1
def word157 : List PhaseDirect.Ticket := (tickets.drop 24).take 1
def word161 : List PhaseDirect.Ticket := (tickets.drop 25).take 1
def word162 : List PhaseDirect.Ticket := (tickets.drop 26).take 1
def word163 : List PhaseDirect.Ticket := (tickets.drop 27).take 3
def word164 : List PhaseDirect.Ticket := (tickets.drop 30).take 1
def word165 : List PhaseDirect.Ticket := (tickets.drop 31).take 1
def word166 : List PhaseDirect.Ticket := (tickets.drop 32).take 2
def word167 : List PhaseDirect.Ticket := (tickets.drop 34).take 1
def word168 : List PhaseDirect.Ticket := (tickets.drop 35).take 2
def word169 : List PhaseDirect.Ticket := (tickets.drop 37).take 1
def word171 : List PhaseDirect.Ticket := (tickets.drop 38).take 6
def word172 : List PhaseDirect.Ticket := (tickets.drop 44).take 1
def word173 : List PhaseDirect.Ticket := (tickets.drop 45).take 2
def word174 : List PhaseDirect.Ticket := (tickets.drop 47).take 2
def word175 : List PhaseDirect.Ticket := (tickets.drop 49).take 2
def word176 : List PhaseDirect.Ticket := (tickets.drop 51).take 2
def word177 : List PhaseDirect.Ticket := (tickets.drop 53).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block003
