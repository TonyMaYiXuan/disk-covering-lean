module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block005
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block005
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block006
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block004
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block005
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block005

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 59

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block004.signatures,
  .extra PhaseExtra.Block005.signatures,
  .extra PhaseExtra.Wide.Block005.signatures,
  .extra PhaseExtra.Block006.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property]

private def payload : CompactData.Payload := ⟨1214,
    "1n 61 2 2 3 9 3 4 9 0 0 t 62 9 0 1 2 0 2 9 0 6 7 0 6 9 0 7 8 @q,6 4 5 9 5 @f,3 1 h 62 4 0 1 @n,4 @k,6 0 1 i 62 4 @v,9 6 7 8 0 1 j @h,a 7 5 7 9 0 \
      0 u 63 7 @1f,4 6 9 1 2 9 @25,8 6 4 @25,4 k 63 5 0 @2m,b 6 7 @k,3 l @k,3 6 @14,9 @39,6 m @1u,3 7 8 0 7 @n,c @2k,5 1 n 63 4 @q,6 @n,3 @1r,5 o @h,3 \
      8 @e,6 8 6 8 9 0 0 v 63 3 @h,6 7 @e,3 2 0 65 7 @67,5 3 @3c,h p 66 1 2 3 @8,3 q 67 @8,6 r 68 2 @6b,8 s 69 @1h,o t 6c 1 @8,5 u 6g @79,c @h,3 v 6h \
      2 @b,7 3 0 6i @b,9 1 6j @b,9 2 6k @a0,8 @61,g @w,6 3 6k @2a,e 2 1 6l @8c,h 2 2 6n @7s,i @1r,6 4 6r @q,9 4 2 @1g,d 3 6s @q,o 4 6u 5 @k,h 5 6x 9 \
      @dr,6 0 7 @cf,c @2w,9 5 6x 3 @1a,b 6 6y 5 @5x,6 @y,b 6 6y 6 @1u,9 @n,b 7 6y @9g,n 2 @q,5 @n,4 1 2 3 @q,e 8 6y @3x,5 8 @q,4 1 @1j,e @d9,5 9 @w,a \
      @66,g @w,5 a 6z @ac,6 @2l,4 @es,6 @w,d 3 8 6z @5b,7 2 3 @4o,9 9 6z 6 @k,4 @5b,g a 6z @4l,n 3 b @1d,4 @8i,a @n,8 c @1d,4 @55,j 0 2 b @q,3 8 @4w,l \
      c 6z 5 3 4 5 3 @17,9 9 @k,3 d 70 5 0 7 8 @az,c 0 3 d 70 1 @8,4 2 e 71 @ch,h 3 e 71 @g8,e 3 f 72 @1t,4 @5q,e g @k,3 8 @7h,f h 73 0 0 3 i 75 7 \
      @so,m 3 j 75 @1z,h 2 f 76 @k4,8 @5s,4 @9s,h 4 c @w,4 @cg,q 4 d 76 @kj,h 3 k 76 4 @3d,e l 76 4 @v,a @7m,4 g"⟩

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

def word217 : List PhaseDirect.Ticket := (tickets.drop 0).take 1
def word218 : List PhaseDirect.Ticket := (tickets.drop 1).take 4
def word219 : List PhaseDirect.Ticket := (tickets.drop 5).take 7
def word221 : List PhaseDirect.Ticket := (tickets.drop 12).take 1
def word222 : List PhaseDirect.Ticket := (tickets.drop 13).take 1
def word223 : List PhaseDirect.Ticket := (tickets.drop 14).take 1
def word224 : List PhaseDirect.Ticket := (tickets.drop 15).take 1
def word225 : List PhaseDirect.Ticket := (tickets.drop 16).take 1
def word228 : List PhaseDirect.Ticket := (tickets.drop 17).take 1
def word232 : List PhaseDirect.Ticket := (tickets.drop 18).take 1
def word233 : List PhaseDirect.Ticket := (tickets.drop 19).take 1
def word234 : List PhaseDirect.Ticket := (tickets.drop 20).take 1
def word235 : List PhaseDirect.Ticket := (tickets.drop 21).take 1
def word236 : List PhaseDirect.Ticket := (tickets.drop 22).take 2
def word237 : List PhaseDirect.Ticket := (tickets.drop 24).take 1
def word239 : List PhaseDirect.Ticket := (tickets.drop 25).take 1
def word243 : List PhaseDirect.Ticket := (tickets.drop 26).take 1
def word244 : List PhaseDirect.Ticket := (tickets.drop 27).take 1
def word246 : List PhaseDirect.Ticket := (tickets.drop 28).take 1
def word249 : List PhaseDirect.Ticket := (tickets.drop 29).take 2
def word250 : List PhaseDirect.Ticket := (tickets.drop 31).take 6
def word251 : List PhaseDirect.Ticket := (tickets.drop 37).take 8
def word252 : List PhaseDirect.Ticket := (tickets.drop 45).take 2
def word253 : List PhaseDirect.Ticket := (tickets.drop 47).take 2
def word254 : List PhaseDirect.Ticket := (tickets.drop 49).take 2
def word255 : List PhaseDirect.Ticket := (tickets.drop 51).take 1
def word257 : List PhaseDirect.Ticket := (tickets.drop 52).take 2
def word258 : List PhaseDirect.Ticket := (tickets.drop 54).take 5

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block005
