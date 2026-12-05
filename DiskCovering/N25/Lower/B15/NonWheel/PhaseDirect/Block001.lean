module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block000
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block000
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block002
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block001

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 96

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block001.signatures,
  .extra PhaseExtra.Wide.Block001.signatures,
  .extra PhaseExtra.Block002.signatures,
  .extra PhaseExtra.Wide.Block002.signatures,
  .main PhaseArea.Block000.shapes PhaseArea.Block000.publication.val PhaseArea.Block000.publication.property]

private def payload : CompactData.Payload := ⟨2492,
    "2o 1i 7 0 1 2 0 2 9 0 7 8 0 7 9 4 5 6 4 6 9 6 7 9 0 0 a 1i 5 @q,9 4 5 9 5 6 @k,3 b 1i 4 0 1 @h,c c 1i 3 @h,3 @1i,6 0 0 d @1f,3 3 9 3 4 @h,3 @v,4 \
      @1z,5 e 1i 9 @1z,7 8 9 2 3 4 2 @t,4 @2s,7 7 8 @r,3 a @w,d @1p,6 @w,a c 0 2 0 0 2 1 0 3 0 0 3 1 0 5 0 0 5 @6,3 2 2 b 1 7 0 0 8 @3,3 1 0 8 2 1 b \
      @1v,t 9 @1v,d 7 0 0 7 1 @1n,a c @1n,17 @3i,8 @1w,6 1 d 1j @1n,8 6 7 0 6 @7p,4 @1t,8 @70,4 @55,m @3j,7 7 2 2 e 1 8 0 0 f @1v,t @55,k 7 2 @58,7 g \
      @1n,17 @3i,9 @1n,6 h @1n,4 @1k,a 1 2 @6y,9 @d0,6 i 1j 7 @el,6 @n,c @cs,4 1 e 1k 7 @33,l 0 0 j 1k @3z,6 3 0 3 @ga,7 @1m,c @3z,e 6 0 0 6 @ar,b f \
      @1n,t a @5m,s 8 2 1 g @3d,17 @1q,9 @3m,5 1 h @1n,c 8 @1k,d @ii,5 i @6m,3 1 @t,4 1 2 3 @7c,e j 1l 6 @lj,6 @mq,5 @kr,9 k 1l 5 @7t,h l 1l @o0,7 \
      @l8,8 @1x,9 k @1x,6 8 @3a,f l @1x,3 @ag,g m 1o 2 @2e,6 0 0 m 1p @2s,i n 1q 0 0 0 o 1v @5q,f 5 3 @2g,c 0 p 1v 7 @50,9 1 2 3 1 3 @53,9 q @q,d \
      @dy,4 @q,8 r 1v 4 @ei,c 0 0 s @17,3 8 @7k,6 @2n,f t 1v 5 @11,5 @n,6 7 5 @1r,4 u @1r,8 @4s,6 0 1 n @11,d @64,6 o 1w @w1,d @3i,b v 1w @5o,4 @e,7 2 \
      0 1w 4 @pq,c 0 2 1 @1l,4 @5n,7 @8f,e p @17,4 @2s,c q 1x 3 0 7 8 @3q,7 2 2 1x 4 @dr,9 @ab,5 r 1y @ab,i s 1z 7 @95,m 2 3 1z 5 @3c,9 @1a,8 t @k,3 \
      @1u,g u 20 @72,4 @bu,9 0 2 4 20 @8t,4 @cb,b @86,4 @3l,5 v 21 @oi,n 2 5 25 @hn,a 0 2 6 26 @fn,4 @6r,f 0 2 7 @n,7 @qw,e 2 8 26 @14d,4 @8l,9 0 2 9 \
      26 @qn,n 2 a 26 @9p,6 @cb,8 2 b @17,3 @ba,e @w,3 @42,4 3 0 26 @17b,7 @k,8 8 0 3 1 @k,3 @56,f 3 2 27 @wx,s 0 2 c 27 @hi,5 @w6,h 0 2 d 27 @fr,a \
      @79,5 e 28 @79,c f 29 @j3,a @8d,e g @q,3 @31,m h 29 @68,f i @1x,4 @mm,7 @54,e 3 29 @54,8 @b6,l 3 4 @1m,4 @t2,k 3 5 @1m,4 @fn,4 @ic,i @di,4 3 6 \
      2a @w,t 4 0 @w,4 @y3,p 0 2 j 2a @ib,9 @2i,f 7 @q,3 @6x,l 3 8 @q,3 @s3,8 @4u,e 9 @q,8 @6a,h a 2c @93,o k 2c 3 @k0,a 3 b 2d @5s,5 @u0,b @20,d 4 1 \
      2d @9w,n 2 l @q,3 @2q,m m 2f 2 @j8,6 0 2 n 2f 4 @h5,c 0 3 c 2g @cl,9 9 0 9 @h,3 d 2h @g3,6 @l7,i o 2h @a3,o 8 6 @qs,4 p 2h 6 @9u,k q @n,3 @9r,j \
      e 2h 4 @9i,e f 2i 5 0 1 @8v,4 1 @yk,9 3 g 2i @ja,4 @e,7 @4e,4 h 2j 5 0 6 @48,f r 2j @3c,l s 2j @wi,a @2p,5 i 2l @9n,c @5f,6 @y9,b 2 t 2l 0 0 3 j"⟩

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

def word054 : List PhaseDirect.Ticket := (tickets.drop 0).take 9
def word055 : List PhaseDirect.Ticket := (tickets.drop 9).take 5
def word056 : List PhaseDirect.Ticket := (tickets.drop 14).take 6
def word057 : List PhaseDirect.Ticket := (tickets.drop 20).take 5
def word060 : List PhaseDirect.Ticket := (tickets.drop 25).take 1
def word061 : List PhaseDirect.Ticket := (tickets.drop 26).take 1
def word062 : List PhaseDirect.Ticket := (tickets.drop 27).take 1
def word067 : List PhaseDirect.Ticket := (tickets.drop 28).take 8
def word068 : List PhaseDirect.Ticket := (tickets.drop 36).take 5
def word069 : List PhaseDirect.Ticket := (tickets.drop 41).take 2
def word070 : List PhaseDirect.Ticket := (tickets.drop 43).take 1
def word071 : List PhaseDirect.Ticket := (tickets.drop 44).take 3
def word072 : List PhaseDirect.Ticket := (tickets.drop 47).take 2
def word073 : List PhaseDirect.Ticket := (tickets.drop 49).take 1
def word077 : List PhaseDirect.Ticket := (tickets.drop 50).take 1
def word078 : List PhaseDirect.Ticket := (tickets.drop 51).take 8
def word079 : List PhaseDirect.Ticket := (tickets.drop 59).take 3
def word080 : List PhaseDirect.Ticket := (tickets.drop 62).take 1
def word081 : List PhaseDirect.Ticket := (tickets.drop 63).take 7
def word082 : List PhaseDirect.Ticket := (tickets.drop 70).take 6
def word084 : List PhaseDirect.Ticket := (tickets.drop 76).take 2
def word085 : List PhaseDirect.Ticket := (tickets.drop 78).take 3
def word087 : List PhaseDirect.Ticket := (tickets.drop 81).take 2
def word088 : List PhaseDirect.Ticket := (tickets.drop 83).take 1
def word089 : List PhaseDirect.Ticket := (tickets.drop 84).take 5
def word090 : List PhaseDirect.Ticket := (tickets.drop 89).take 2
def word091 : List PhaseDirect.Ticket := (tickets.drop 91).take 3
def word093 : List PhaseDirect.Ticket := (tickets.drop 94).take 2

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block001
