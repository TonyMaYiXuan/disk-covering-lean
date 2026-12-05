module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block013
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block002
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block012
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block013
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block014
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block010

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 135

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block012.signatures,
  .extra PhaseExtra.Wide.Block014.signatures,
  .extra PhaseExtra.Block013.signatures,
  .main PhaseArea.Block002.shapes PhaseArea.Block002.publication.val PhaseArea.Block002.publication.property,
  .extra PhaseExtra.Wide.Block015.signatures,
  .extra PhaseExtra.Block014.signatures]

private def payload : CompactData.Payload := ⟨3055,
    "3r ar 3 0 1 9 1 2 9 2 3 9 0 0 l ar 4 0 9 9 3 9 9 5 9 9 7 9 9 0 1 4 as 5 0 7 8 0 7 9 5 6 9 6 7 @q,4 0 1 5 @k,3 8 @h,7 7 8 @k,6 6 at @5,3 2 0 2 3 0 \
      3 9 @t,3 3 4 5 3 5 @z,a 0 0 m at 7 @w,9 3 4 9 4 @t,8 0 0 n @1m,7 9 @2w,6 2 @w,g o @1m,6 @t,5 @2f,c 0 0 p @1m,4 @35,5 @t,5 1 2 3 @1m,e q @1m,4 \
      @41,7 @t,3 @3y,b r @1m,4 @n,7 1 @35,4 @4u,f s @1m,3 @2c,a @38,c t @4u,9 8 @4r,g @1m,4 1 7 @38,4 @2f,9 @3y,b 1 8 at 5 @1d,5 @26,b 1 9 au 0 0 0 u \
      aw @9v,i a ax 5 0 1 2 @5r,e v ax 5 @6b,g 2 0 ax 4 @2a,d 2 1 ax @62,5 @59,7 @9a,h 1 b ay 6 @97,j 2 2 @n,a @2n,c 3 @n,3 @ct,i 2 4 @n,7 @70,e 2 5 \
      az 0 0 2 6 b0 @2p,l 7 @n,a @2p,c 8 @n,3 @2p,j 9 @n,7 @2p,f a b1 @cu,4 @1o,8 b b1 @8o,i c @k,3 @ij,g d b2 2 0 1 2 @1f,5 c b2 4 0 1 9 4 5 6 4 \
      @7j,7 e b2 @9g,6 @b9,c f b2 4 @4i,a @1t,4 g b3 @dw,t 3 a @w,4 @ac,q 3 b @w,6 @ha,a @1s,f c b3 @dp,4 @m4,6 @65,8 d b3 3 @j7,9 0 2 e b3 4 @40,9 2 \
      @43,4 h b4 @43,u d b4 @8x,l f @n,3 @au,i 1 i b4 5 2 3 4 2 @k,d j b4 @gq,e 1 k b5 @6e,u e @w,4 @qw,c @29,6 @a3,8 2 g b5 @6e,6 @q,7 @2c,5 l b5 \
      @t2,6 @26,6 @32,c m @1a,a @2w,4 @k,5 n @1a,4 @rx,a 1 @8e,9 1 o @q,d @dd,c p b5 6 @q,c @1d,8 q @n,6 @b7,8 @qm,8 r @20,6 @n,4 @1x,a @q,5 s @1d,a \
      @rz,c t @1d,3 @z5,l 1 u @5d,3 @ot,g v b6 @5x,7 @40,6 @7r,5 h @k,9 8 @br,9 i @k,4 @51,a @14,5 j @k,3 @28,f 2 k b6 7 @e8,5 @cb,d @1u,5 l b6 @4v,7 \
      @5i,d 4 0 @1d,3 @wu,l 4 1 b6 5 @ap,d 9 @k,3 2 b7 4 @17,c 0 2 m b7 3 @dz,9 0 2 n b7 0 0 4 3 b8 @5b,5 @p4,b 0 2 o @k,6 @p4,b 0 2 p b8 @14c,8 @ac,5 \
      @s2,h q @w,g @5t,f r b8 @qi,4 @ci,a 2 s @2t,3 @ei,8 @k,8 t b8 @cf,9 @f2,a @6x,5 4 b9 @mo,c @8g,i u b9 6 @5j,9 @9t,b v b9 @io,5 @ne,i 5 0 b9 \
      @bn,4 @fb,5 @1a,8 5 1 @1x,3 @zf,i 5 2 @n,3 @f5,i 5 3 b9 @15b,h 5 4 b9 3 @jg,a 5 5 bb 0 0 5 6 bd @1fd,a @9f,d 5 7 @q,7 @p7,9 @1l,9 8 bd @5q,5 \
      @px,e 0 5 9 bd 4 @6d,9 @14,5 a @1u,4 @1ep,k 5 b bd @hu,7 @ll,9 0 5 c @k,d @2b,6 d @k,3 @au,f 5 e @14,4 @k2,e 4 5 @42,4 @og,h 4 @65,5 @nq,7 @t3,9 \
      @q,5 7 @4s,4 @vc,7 @ip,5 8 be @z6,u f @w,4 @wv,r g be 5 0 6 7 0 6 @z,4 @t,6 0 5 f be 4 @7i,9 @11z,4 4 9 @h,3 @51,8 @h,5 a bf @96,7 @ki,d 5 g bf \
      @ki,h 5 h bf @ki,t 5 i bf @xq,n 5 j @2t,4 @x0,h 5 k @29,4 @7x,d @hv,e l @29,3 @5u,e @ba,8 m @29,3 @15z,i 5 n @n,3 @jv,j o @2w,a @1sd,k 4 b bg \
      @55,5 @2z,8 @9p,9 0 5 p bg @1yt,b @35,i 4 c @w,c @3e,i 4 d @2i,4 @d0,d @q,8 e @q,3 @1xx,l 4 f bg @he,7 @17d,a 4 g bg @op,k 4 h @17,3 @5y,5 \
      @1l9,a 4 i @17,3 @p9,i 4 j bg 3 @1av,a 4 k bh @1a5,d @z2,4 5 q bi 2 @6v,8 r bj 4 @a8,e s bk @ik,u h @w,4 @ik,r i bk @1kx,h 5 t bk @1kx,b 5 u bk \
      @20t,h 4 l @k,7 @7y,c m bl @2y,u j"⟩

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

def word387 : List PhaseDirect.Ticket := (tickets.drop 0).take 2
def word388 : List PhaseDirect.Ticket := (tickets.drop 2).take 2
def word389 : List PhaseDirect.Ticket := (tickets.drop 4).take 11
def word390 : List PhaseDirect.Ticket := (tickets.drop 15).take 1
def word392 : List PhaseDirect.Ticket := (tickets.drop 16).take 1
def word393 : List PhaseDirect.Ticket := (tickets.drop 17).take 4
def word394 : List PhaseDirect.Ticket := (tickets.drop 21).take 4
def word395 : List PhaseDirect.Ticket := (tickets.drop 25).take 1
def word396 : List PhaseDirect.Ticket := (tickets.drop 26).take 4
def word397 : List PhaseDirect.Ticket := (tickets.drop 30).take 3
def word398 : List PhaseDirect.Ticket := (tickets.drop 33).take 4
def word399 : List PhaseDirect.Ticket := (tickets.drop 37).take 6
def word400 : List PhaseDirect.Ticket := (tickets.drop 43).take 5
def word401 : List PhaseDirect.Ticket := (tickets.drop 48).take 13
def word402 : List PhaseDirect.Ticket := (tickets.drop 61).take 8
def word403 : List PhaseDirect.Ticket := (tickets.drop 69).take 3
def word404 : List PhaseDirect.Ticket := (tickets.drop 72).take 7
def word405 : List PhaseDirect.Ticket := (tickets.drop 79).take 8
def word407 : List PhaseDirect.Ticket := (tickets.drop 87).take 1
def word409 : List PhaseDirect.Ticket := (tickets.drop 88).take 12
def word410 : List PhaseDirect.Ticket := (tickets.drop 100).take 5
def word411 : List PhaseDirect.Ticket := (tickets.drop 105).take 10
def word412 : List PhaseDirect.Ticket := (tickets.drop 115).take 10
def word413 : List PhaseDirect.Ticket := (tickets.drop 125).take 1
def word414 : List PhaseDirect.Ticket := (tickets.drop 126).take 1
def word415 : List PhaseDirect.Ticket := (tickets.drop 127).take 1
def word416 : List PhaseDirect.Ticket := (tickets.drop 128).take 6
def word417 : List PhaseDirect.Ticket := (tickets.drop 134).take 1

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block010
