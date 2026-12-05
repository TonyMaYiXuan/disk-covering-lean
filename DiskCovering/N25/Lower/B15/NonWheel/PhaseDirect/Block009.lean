module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block013
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block001
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block013
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block009

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 110

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block011.signatures,
  .extra PhaseExtra.Wide.Block012.signatures,
  .main PhaseArea.Block001.shapes PhaseArea.Block001.publication.val PhaseArea.Block001.publication.property,
  .main PhaseArea.Block002.shapes PhaseArea.Block002.publication.val PhaseArea.Block002.publication.property,
  .extra PhaseExtra.Block012.signatures,
  .extra PhaseExtra.Wide.Block013.signatures,
  .extra PhaseExtra.Wide.Block014.signatures]

private def payload : CompactData.Payload := ⟨2684,
    "32 9x 5 0 1 2 0 2 9 4 5 9 5 6 9 6 7 9 0 0 l 9x 9 0 1 9 0 7 8 0 7 9 1 2 3 1 3 9 3 4 @w,c m 9x 7 @w,b @q,c n @26,3 @1a,f 1 1 9y @5,3 @2q,4 0 8 9 2 \
      @t,e 7 8 9 0 2 q @w,d 4 2 @w,4 6 4 @w,9 0 o 9y @4i,7 @t,6 @2c,5 2 @k,a @29,4 @k,5 3 9y @46,n 1 4 @2q,4 @2n,4 @n,3 @2q,8 @3m,b 1 5 @1m,5 @6i,j 1 \
      6 9y 4 @q,3 @40,9 0 1 7 @3d,3 @11,g 8 9z 3 @2e,9 0 0 p 9z @4b,d @k,4 1 9 9z 4 @3f,5 @h,9 a a0 @7o,t 3 0 @w,4 @5o,a @z,f 0 3 1 a0 @c6,i q a0 \
      @ba,o r @26,6 @74,p b a1 7 @1j,6 @t,f 0 0 s a1 4 @5p,c 0 1 c a1 5 @8b,5 @ah,8 9 @k,3 d a2 @5p,u 2 @w,4 @5p,r 3 @1s,9 6 7 0 6 @15,4 @z,c 0 0 t \
      @1s,6 @t,8 @1v,f 0 1 e a2 @5b,n 1 f @q,3 @gl,a @6r,c g a2 5 @3s,g 1 h a3 2 5 6 7 5 @b,4 i a3 4 @m,7 9 9 3 @6c,4 j a5 @dg,c u a5 4 2 3 @s,4 5 9 9 \
      7 @v,4 k a6 3 @3n,6 @85,5 l a7 @6p,u 4 @w,4 @6p,5 @53,7 @3t,f m a8 6 @26,9 @n,b n @n,3 8 @9r,h 1 o a9 3 0 3 @c2,9 v a9 @7h,9 9 3 4 5 3 @17,4 \
      @5w,5 4 0 a9 @3a,f @8d,f p @w,g @1s,9 @w,6 q @2i,3 @dj,e @3m,8 r @1m,4 @ts,q 1 s @w,d @3e,i t @2i,4 @w,7 @38,e u @q,6 @je,4 @2f,4 @6u,b v a9 5 \
      @8u,f 0 5 0 a9 @8o,7 @q9,9 2 9 @n,3 1 @1x,3 @ee,l 5 2 @q,7 @3a,d @q,5 3 @2n,3 @q,5 @8u,6 @k,5 4 @k,5 @wt,d 5 5 aa @ei,4 @3l,6 @ei,4 5 6 ab @oc,9 \
      @7d,9 @1d,6 8 6 8 9 0 4 1 @w,j @3d,6 @w,6 2 ab 3 @1g,9 0 5 7 ab 4 @kp,a @2n,4 8 ac @6v,4 @pa,7 9 @ow,5 5 9 ac @jw,7 6 7 8 @k,8 a ad @hv,u 5 @w,4 \
      @ok,q 4 3 ad @dp,5 @hy,i 5 b @2i,6 @pa,o 5 c @1m,3 @ei,8 @1m,e d ad @jk,k 5 e ae @7m,o @u7,6 6 @w,a @5k,f @8i,5 3 7 @w,4 2 0 2 @li,4 @4x,j 4 4 \
      ae @jc,7 @199,f 0 4 5 @q,4 9 0 6 @2i,c @ag,5 4 6 ae 6 @pu,i 0 5 f @23,8 @h3,8 @64,9 g @3p,4 @3m,a @70,h h @5h,6 @lf,g @3v,8 5 i @35,4 @c0,g 0 5 \
      j @n,b @26,b k @3s,3 @c8,l 5 l ae @jc,6 @1ey,7 @9t,5 m ae @g5,4 @f1,b n af @14h,l @kp,8 4 7 af @h1,a @2h,8 o af @10x,c @uq,5 5 p ah @za,7 @zx,4 \
      5 q ai @16v,u 8 @w,4 @ib,r 9 @1s,9 @106,l 5 r aj @1dg,h 4 8 @k,4 @1da,e 4 9 ak 1 @8,5 a al @zu,c @y,c b al 6 @w4,g @7r,4 s am @3l,t 4 c @w,4 \
      @5d,q 4 d am @1ag,n 5 t an 4 @yg,d 4 e ao @1fr,a @k,8 f ao 2 @1c,8 u ap @16p,9 @1i,b 5 v @n,a @2m,b 6 0 @n,3 @ns,4 @xv,e 6 1 @n,7 @av,e 6 2 aq \
      @93,6 @185,b 4 g @k,7 @3z,c h aq 7 @k2,6 @jw,g 4 i @q,4 @161,k 4 j aq 5 @1a,5 @6j,c k @1a,7 @18x,h 6 3"⟩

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

def word357 : List PhaseDirect.Ticket := (tickets.drop 0).take 4
def word358 : List PhaseDirect.Ticket := (tickets.drop 4).take 9
def word359 : List PhaseDirect.Ticket := (tickets.drop 13).take 3
def word360 : List PhaseDirect.Ticket := (tickets.drop 16).take 5
def word361 : List PhaseDirect.Ticket := (tickets.drop 21).take 3
def word362 : List PhaseDirect.Ticket := (tickets.drop 24).take 7
def word363 : List PhaseDirect.Ticket := (tickets.drop 31).take 2
def word365 : List PhaseDirect.Ticket := (tickets.drop 33).take 2
def word366 : List PhaseDirect.Ticket := (tickets.drop 35).take 1
def word367 : List PhaseDirect.Ticket := (tickets.drop 36).take 2
def word368 : List PhaseDirect.Ticket := (tickets.drop 38).take 2
def word369 : List PhaseDirect.Ticket := (tickets.drop 40).take 15
def word370 : List PhaseDirect.Ticket := (tickets.drop 55).take 1
def word371 : List PhaseDirect.Ticket := (tickets.drop 56).take 4
def word372 : List PhaseDirect.Ticket := (tickets.drop 60).take 2
def word373 : List PhaseDirect.Ticket := (tickets.drop 62).take 6
def word374 : List PhaseDirect.Ticket := (tickets.drop 68).take 14
def word375 : List PhaseDirect.Ticket := (tickets.drop 82).take 3
def word377 : List PhaseDirect.Ticket := (tickets.drop 85).take 1
def word378 : List PhaseDirect.Ticket := (tickets.drop 86).take 3
def word379 : List PhaseDirect.Ticket := (tickets.drop 89).take 2
def word380 : List PhaseDirect.Ticket := (tickets.drop 91).take 1
def word381 : List PhaseDirect.Ticket := (tickets.drop 92).take 2
def word382 : List PhaseDirect.Ticket := (tickets.drop 94).take 3
def word383 : List PhaseDirect.Ticket := (tickets.drop 97).take 1
def word384 : List PhaseDirect.Ticket := (tickets.drop 98).take 2
def word385 : List PhaseDirect.Ticket := (tickets.drop 100).take 4
def word386 : List PhaseDirect.Ticket := (tickets.drop 104).take 6

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block009
