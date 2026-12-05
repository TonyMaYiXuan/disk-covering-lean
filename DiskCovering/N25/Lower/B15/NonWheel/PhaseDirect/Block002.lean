module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block003
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block002

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 44

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Wide.Block002.signatures,
  .extra PhaseExtra.Block002.signatures,
  .extra PhaseExtra.Block003.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property,
  .extra PhaseExtra.Wide.Block003.signatures]

private def payload : CompactData.Payload := ⟨821,
    "18 2m 3 0 7 8 0 7 9 2 3 9 0 0 k 2o 5 0 1 9 @h,6 1 2 3 1 @k,3 1 u 2p @a,3 @8,3 v 2q @8,5 2 0 2r 6 @x,6 3 4 9 4 5 9 5 6 9 6 7 9 0 0 l 2s 0 0 0 m 2u \
      4 @s,c 0 2 1 2w 9 @29,b @2t,4 @1i,d 3 2 2w 7 0 1 2 0 2 3 0 @q,f 2 2 2w 5 @1a,b 7 5 @2s,4 n 2x 1 @h,3 0 0 o 2y 2 @s,6 0 0 p 30 5 @1t,5 @2j,a 0 2 \
      3 30 7 @39,4 6 @36,g 0 2 4 @q,6 @3z,h 0 2 5 @20,4 @6s,7 @k,8 6 30 @6i,k 2 7 30 3 0 8 @11,8 0 q 31 7 0 6 @3,3 @2e,4 @31,d 0 r 32 9 @64,9 @20,k 8 \
      32 4 @1d,e s 33 @b0,7 @v,5 9 @e,3 8 @b,4 7 8 @s,3 t 34 3 2 3 4 2 4 @a5,6 u 35 @e,c v 36 @1k,c a 38 1 @8,5 b 39 @6k,4 @6e,5 @16,4 @93,a 2 c 39 \
      @9n,h 4 0 3a @1i,6 d 3c @8,6 e 3e 4 @4u,d 4 1 3h @h,f 2 3j @cb,n 4 3 @q,4 @n,4 1 2 3 @q,e 4 3k @en,c @a4,a @7n,8 f 3k @2c,o 5 3k 3 @26,6 @e,5 6 \
      3l @14,6 @db,c @5k,6 7 3l 6 @dy,e @n,6 8 3p @bq,n 2 g @q,3 @ld,8 @37,e 9 3q @er,c 5 3 @er,4 h 3q 0 0 4 a"⟩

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

def word094 : List PhaseDirect.Ticket := (tickets.drop 0).take 1
def word096 : List PhaseDirect.Ticket := (tickets.drop 1).take 1
def word097 : List PhaseDirect.Ticket := (tickets.drop 2).take 1
def word098 : List PhaseDirect.Ticket := (tickets.drop 3).take 1
def word099 : List PhaseDirect.Ticket := (tickets.drop 4).take 1
def word100 : List PhaseDirect.Ticket := (tickets.drop 5).take 1
def word102 : List PhaseDirect.Ticket := (tickets.drop 6).take 1
def word104 : List PhaseDirect.Ticket := (tickets.drop 7).take 3
def word105 : List PhaseDirect.Ticket := (tickets.drop 10).take 1
def word106 : List PhaseDirect.Ticket := (tickets.drop 11).take 1
def word108 : List PhaseDirect.Ticket := (tickets.drop 12).take 6
def word109 : List PhaseDirect.Ticket := (tickets.drop 18).take 1
def word110 : List PhaseDirect.Ticket := (tickets.drop 19).take 2
def word111 : List PhaseDirect.Ticket := (tickets.drop 21).take 2
def word112 : List PhaseDirect.Ticket := (tickets.drop 23).take 1
def word113 : List PhaseDirect.Ticket := (tickets.drop 24).take 1
def word114 : List PhaseDirect.Ticket := (tickets.drop 25).take 1
def word116 : List PhaseDirect.Ticket := (tickets.drop 26).take 1
def word117 : List PhaseDirect.Ticket := (tickets.drop 27).take 2
def word118 : List PhaseDirect.Ticket := (tickets.drop 29).take 1
def word120 : List PhaseDirect.Ticket := (tickets.drop 30).take 1
def word122 : List PhaseDirect.Ticket := (tickets.drop 31).take 1
def word125 : List PhaseDirect.Ticket := (tickets.drop 32).take 1
def word127 : List PhaseDirect.Ticket := (tickets.drop 33).take 2
def word128 : List PhaseDirect.Ticket := (tickets.drop 35).take 3
def word129 : List PhaseDirect.Ticket := (tickets.drop 38).take 2
def word133 : List PhaseDirect.Ticket := (tickets.drop 40).take 2
def word134 : List PhaseDirect.Ticket := (tickets.drop 42).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block002
