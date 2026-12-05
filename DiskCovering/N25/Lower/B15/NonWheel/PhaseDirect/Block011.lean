module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block002
public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block015
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block016
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block017
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block016
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block017
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block019
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block002
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block014
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block015
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block016
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block017
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block015
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block016
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block017
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block018
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block019
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block011

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 298

private def banks : Array Codec.SourceBank := #[
  .main PhaseArea.Block002.shapes PhaseArea.Block002.publication.val PhaseArea.Block002.publication.property,
  .extra PhaseExtra.Block014.signatures,
  .extra PhaseExtra.Block015.signatures,
  .extra PhaseExtra.Wide.Block015.signatures,
  .extra PhaseExtra.Wide.Block016.signatures,
  .extra PhaseExtra.Wide.Block017.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .extra PhaseExtra.Block016.signatures,
  .extra PhaseExtra.Wide.Block018.signatures,
  .extra PhaseExtra.Wide.Block019.signatures,
  .extra PhaseExtra.Block017.signatures,
  .extra PhaseExtra.Wide.Block020.signatures,
  .extra PhaseExtra.Block018.signatures]

private def payload : CompactData.Payload := ⟨7497,
    "8a bm 9 0 1 2 0 2 9 0 8 9 2 3 9 3 4 9 4 5 9 5 6 9 6 7 9 7 8 9 0 0 k bm 7 @w,5 3 0 3 @z,4 @q,a 1 v bm 3 1 2 3 @h,6 0 2 0 bm 3 2 3 @v,7 0 2 1 @2e,7 \
      @1i,5 7 8 0 7 @2h,d 0 3 n bn @3a,u l @w,4 @1m,7 1 2 @z,g 0 0 m @w,d 3 1 @w,4 5 3 @w,9 2 2 bn 7 @t,6 @1m,5 @q,6 7 5 @q,4 3 bn 6 @3e,6 @q,9 7 9 9 \
      0 3 o @1d,3 @n,a @2z,6 @1d,5 3 p bn 5 @q,c @5b,5 q @1a,4 @3j,f @1g,4 0 3 r @55,j @49,b 3 s @w,6 8 @52,j @6x,4 3 t @4f,4 @w,c @n,6 u @35,6 @n,4 \
      @55,b @q,4 v @q,5 @84,b 6 4 @2z,6 4 0 @q,g @5v,8 4 1 @q,3 @cu,5 @3j,g 4 2 @6l,3 @a4,f 4 3 bn 3 2 3 4 2 @6z,6 4 4 bo @d6,t 2 @w,8 @t,7 @1m,6 \
      @46,a 2 5 bo @be,o 6 @2i,c @4c,j 5 @w,g @fo,e 4 @1s,8 @gk,6 @3b,6 @w,c 7 @3e,3 @hg,e @q,8 8 @44,a @1j,d 0 4 9 @4u,d @9q,c a @q,g @9q,9 b bo 5 \
      @q,9 @20,8 c @1a,3 @3a,7 @5y,f d @1a,3 @q,5 @1r,6 @k,5 e bo 4 1 2 3 @1l,4 9 9 3 9 9 6 0 1 0 0 1 1 0 2 0 0 2 1 0 4 0 0 4 1 4 f @z,e 7 0 6 0 0 6 1 \
      0 7 0 0 7 @6,3 2 0 8 0 0 8 1 4 g bo 5 @ap,g 4 h bp 3 0 1 @ad,9 7 bp @y,3 @n1,f 8 bp 6 @k5,c @5g,8 i bq @8w,8 @66,a @1x,6 9 @q,j @23,6 a @q,4 \
      @mh,d @q,8 b @q,d @1g,c c bq 5 @q,9 @2q,8 d @1a,3 @hc,m e bq 4 @fh,9 @8t,4 2 f bq 6 @f2,b @9g,8 2 g @n,d @an,8 2 h br @jz,u i br @j3,o j @q,3 \
      @109,l 4 j br @tu,7 @1m,6 4 9 @k,3 k br @vr,7 @60,8 @9g,6 l @1x,7 @j8,a @1x,8 m @q,d @f2,c n @23,9 @q,5 @1d,8 o @5m,4 @5j,a 1 2 3 @cf,e p @29,4 \
      @az,k 4 q @q,d @3s,a 0 4 r @2z,4 @13b,g 0 4 s @1d,g @23,9 t @q,6 @x4,7 @5s,c u @q,d @c1,b 4 v @q,3 @z4,5 @m4,g 5 0 @95,3 @q,7 @k,9 1 bs @13j,d \
      @12t,4 2 k bu 2 @3o,6 0 2 l bu @6v,6 @kv,4 0 2 m bu 2 @27,5 8 0 2 n bu @zy,6 @k8,h 5 2 bv @1ak,u n @w,4 @1ak,r o bv @eh,a @fx,e o @2i,9 6 7 0 6 \
      @1v,4 @1p,c 0 2 p @2i,6 @t,8 @2l,f 0 2 q bv 5 @cn,g 5 3 bv @q9,6 @k,c 4 bw @5e,u p @w,4 @5e,r q @w,6 @19x,b @1s,d 6 0 @w,a @1p,f 8 6 @w,4 1 \
      @3k,7 @n9,o r @w,c @15m,i 2 s @5c,9 @88,m t @5c,j @p7,c u bw @nx,k 5 5 @n,8 @14t,c 0 5 6 bw @1kb,i @f8,5 5 7 @2w,6 @b4,o 5 8 @29,4 @5e,4 @11r,9 \
      @ib,5 9 @29,4 @gr,l a @1d,5 @1i5,f 0 5 b bw 4 @n,3 @7b,9 0 5 c bw @z7,4 @3x,e d @k,3 @28,g e @k,3 @108,b 3 9 @k,3 f @2s,3 @9g,i 5 g @17,3 @wm,4 \
      @tz,7 @17,5 h bw @173,h 5 i @k,a @2v,9 j bx @gg,t 6 2 @w,4 @fk,r 3 @w,a @fk,l 4 @2o,7 @fk,o v bx @zg,8 6 @aq,e 7 0 @q,4 @n,4 @9g,g 7 1 @q,j \
      @1g,6 @4u,7 @fy,o 7 3 @1m,3 @ig,l 7 4 @3s,9 @1de,f 5 k @82,j @9f,6 @6a,5 5 l @1m,9 @14u,f 5 m @q,8 @1h3,g 5 n @q,6 @7k,i 5 o @64,6 @q,j p @ay,p \
      @3s,6 q @ay,j @4o,c r @2i,6 @w,8 @4o,b s bx @is,f t bx @i8,i u bx @1g5,9 @lt,c v bx @h4,h 8 0 @k,a @1r,8 8 1 @k,4 @1ug,e 8 2 @k,a @a6,8 8 3 @k,d \
      @m7,5 8 4 by 7 0 1 @1i4,4 1 2 9 1 @1vq,b 0 7 5 @q,3 @ug,l 7 6 by @1qx,k 8 5 by @11v,h 8 6 by 4 @3o,e 7 bz @11g,t 6 5 @w,6 @l0,p 6 @w,4 @zo,q 7 \
      @2o,5 @zo,q 7 8 bz @1op,n 7 9 @2i,g @pa,e 8 8 @2i,9 @240,l 8 9 bz @11a,k 8 a @1j,9 @28f,l 8 b @41,3 @kj,l 8 c @q,g @1g,9 d @q,8 @cv,h e @q,4 \
      @5e,7 @2ty,9 @1g,5 f @q,4 @rd,k 8 g @q,6 @1n7,i 8 h @q,5 @2s9,j 8 i @6l,4 @mm,g 0 8 j @1d,7 @2de,h 8 k @1d,7 @q8,d 0 8 l bz @14i,c @95,6 m @1x,3 \
      @y9,l 8 n c0 @11t,u 7 @w,4 @gt,r 8 @w,6 @12p,p 9 @2o,7 @11t,n 7 a @w,c @hp,j b @4g,9 @hp,m c @w,9 @2qd,l 7 d @68,d @t,d @2o,5 e @68,d @ba,h 7 f \
      @74,j @kj,c g @3k,m @9s,9 o @w,g @dy,f p @w,j @1s,c q @5c,j @jc,c r @cg,j @11j,b 8 s c0 @15h,i @es,6 t @q,d @fi,c u @q,j @lo,6 v @32,4 @2bu,q 9 \
      0 @8e,6 @1pj,j @1e3,5 9 1 @w,p @cu,5 9 2 @b2,j @2o,c 3 @b2,g @dq,e 9 4 @w,m @1s,9 5 @cu,p @w,6 6 @jy,a @fi,k 9 @lq,7 @rc,e @v4,a 9 8 c0 @1vr,7 \
      @127,9 @1r2,4 9 9 @9d,4 @1d5,j 0 9 a @q,g @at,8 9 b c0 @qv,4 @2is,b 8 0 9 c @1a,3 @11m,l 9 d @q,3 @366,l 9 e @43,3 @ns,i 9 f @n,7 @69,f g c1 \
      @1nc,a @o9,e h @q,8 @4q,g 7 i c1 4 @q,6 @ms,8 j @h,4 @57,4 @y,8 k c1 @wj,h 7 l @28,3 @ea,4 @dh,h 7 m c1 9 @1fk,l @7u,8 h @w,4 @vn,q 9 i c2 \
      @28t,k 7 n @n,g @60,6 o c2 @34k,7 @17,b p @k,d @14,6 q @1r,4 @1y5,i r c2 @ch,i @bx,5 7 s @1x,6 @4n,b 0 9 j c3 @3o,l t c3 @8y,7 @2e,8 u c3 @20j,o \
      v @1u,4 @17q,h a 0 @1u,4 @48,b a 1 c3 4 @la,c 0 a 2 @h,4 @17s,b a 3 c3 @15m,t 9 k @w,6 @lo,p l c3 @68,9 @vi,8 9 m c4 @273,n a 4 c4 @2zh,5 @16q,b \
      0 a 5 c4 @6v,5 @jz,8 0 a 6 @1r,4 @6v,k a 7 @q,6 @4t,h 0 a 8 @q,5 @7l,e @fc,5 a 9 c4 @2w4,h a a @37,4 @n6,a 0 9 n c5 @19c,t a b @w,9 @1r7,l a c \
      c5 @zz,4 @2n,8 d c5 @2af,g @2w,8 o @q,8 @xg,h p c5 @es,9 @c0,b 9 q c5 @37y,c @37,4 0 9 r @17,a @11y,c s @2k,4 @2gr,k 9 t @1d,4 @xc,g 0 9 u @5x,4 \
      @29o,q 9 v @1j,5 @h1,g b 0 c5 @rc,6 @n,4 @57,4 b 1 @3d,5 @13d,j b 2 @1u,7 @5x,e b 3 @1d,a @x3,e b 4 @6n,3 @fo,f b 5 @1a,3 @1p2,g @4h,5 b 6 @1a,3 \
      @q,b @i8,4 b 7 c6 @cq,u e @w,9 @1gq,l a f @w,4 @vr,q a g @w,4 @1b0,q a h c6 6 @1r5,e @1j,6 i @n,3 @3xx,i a j @3y,9 @1vc,l b 8 @26,5 @lk,g b 9 c6 \
      @2eg,k b a c7 @46y,4 @q,6 0 a k c7 4 @2s7,a 9 @v,3 b @h,3 @2v,5 7 8 @h,6 c c8 @y,f d @h,3 @y,d e c9 @37e,n a l c9 @6g,9 @1ff,b a m @n,a @73,c n \
      @n,3 @1a7,i a o @n,7 @7q,f p c9 @2k0,h a q c9 4 @oj,e r ca @m2,7 @2v,b s ca @28n,n a t @1a,4 @4y3,e a u @1a,7 @im,c @20,6 v ca @4fp,h c 0 ca \
      @3l,e c 1 @3l,d @aq,6 f @2b,5 @wx,j b g ca 6 @1oo,h @n,3 h cb 1 2 3 9 0 c 2 cc @109,a @36,8 3 cc @43q,n c 4 cc 3 @hu,9 0 c 5 cc @9p,k c 6 cc \
      @4ft,6 @h,9 7 cc @l7,l @ot,9 i @34,4 @205,k b j @q,d @8a,b b k @54,4 @4k,d 0 b l @k,3 @3iy,f b m cd @2ch,t c 8 cd @42s,n c 9 @q,7 @1wn,h c a \
      @2c,4 @1xj,q c b cd @g7,h c c cd @8q,7 @4q,5 n @e,3 @kw,8 0 b o ce @3f2,n c d @q,j @28,6 e @q,4 @4hh,k c f ce @2er,t c g @1m,d @2c,c h @q,b \
      @a6,d c i @q,3 @2m9,l c j ce @4ti,e c k @h,7 @109,8 c l"⟩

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

def word418 : List PhaseDirect.Ticket := (tickets.drop 0).take 5
def word419 : List PhaseDirect.Ticket := (tickets.drop 5).take 17
def word420 : List PhaseDirect.Ticket := (tickets.drop 22).take 16
def word421 : List PhaseDirect.Ticket := (tickets.drop 38).take 3
def word422 : List PhaseDirect.Ticket := (tickets.drop 41).take 9
def word423 : List PhaseDirect.Ticket := (tickets.drop 50).take 17
def word424 : List PhaseDirect.Ticket := (tickets.drop 67).take 1
def word426 : List PhaseDirect.Ticket := (tickets.drop 68).take 4
def word427 : List PhaseDirect.Ticket := (tickets.drop 72).take 7
def word428 : List PhaseDirect.Ticket := (tickets.drop 79).take 23
def word429 : List PhaseDirect.Ticket := (tickets.drop 102).take 26
def word430 : List PhaseDirect.Ticket := (tickets.drop 128).take 5
def word431 : List PhaseDirect.Ticket := (tickets.drop 133).take 21
def word432 : List PhaseDirect.Ticket := (tickets.drop 154).take 35
def word433 : List PhaseDirect.Ticket := (tickets.drop 189).take 8
def word434 : List PhaseDirect.Ticket := (tickets.drop 197).take 7
def word435 : List PhaseDirect.Ticket := (tickets.drop 204).take 10
def word436 : List PhaseDirect.Ticket := (tickets.drop 214).take 8
def word437 : List PhaseDirect.Ticket := (tickets.drop 222).take 19
def word438 : List PhaseDirect.Ticket := (tickets.drop 241).take 9
def word439 : List PhaseDirect.Ticket := (tickets.drop 250).take 3
def word440 : List PhaseDirect.Ticket := (tickets.drop 253).take 2
def word441 : List PhaseDirect.Ticket := (tickets.drop 255).take 7
def word442 : List PhaseDirect.Ticket := (tickets.drop 262).take 9
def word443 : List PhaseDirect.Ticket := (tickets.drop 271).take 1
def word444 : List PhaseDirect.Ticket := (tickets.drop 272).take 10
def word445 : List PhaseDirect.Ticket := (tickets.drop 282).take 7
def word446 : List PhaseDirect.Ticket := (tickets.drop 289).take 9

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block011
