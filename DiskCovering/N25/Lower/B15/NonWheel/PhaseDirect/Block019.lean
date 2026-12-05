module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block008
public import DiskCovering.N25.Lower.B15.PhaseArea.Block009
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block037
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block038
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block039
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block040
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block047
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block048
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block049
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block050
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block008
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block009
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block037
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block038
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block039
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block040
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block046
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block047
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block048
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block049
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block050
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block019

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 234

private def banks : Array Codec.SourceBank := #[
  .main PhaseArea.Block008.shapes PhaseArea.Block008.publication.val PhaseArea.Block008.publication.property,
  .main PhaseArea.Block009.shapes PhaseArea.Block009.publication.val PhaseArea.Block009.publication.property,
  .extra PhaseExtra.Block037.signatures,
  .extra PhaseExtra.Wide.Block046.signatures,
  .extra PhaseExtra.Wide.Block047.signatures,
  .extra PhaseExtra.Wide.Block048.signatures,
  .extra PhaseExtra.Block038.signatures,
  .extra PhaseExtra.Block039.signatures,
  .extra PhaseExtra.Wide.Block049.signatures,
  .extra PhaseExtra.Block040.signatures,
  .extra PhaseExtra.Wide.Block050.signatures]

private def payload : CompactData.Payload := ⟨6346,
    "6i ih 9 0 1 2 0 2 9 0 8 9 2 3 9 3 4 9 4 5 6 4 6 9 6 7 9 7 8 9 0 0 p @w,j 9 5 6 7 5 @w,7 q @w,4 9 0 7 8 0 7 9 1 2 @z,6 5 3 @z,4 @1v,4 0 1 0 @1s,9 \
      @z,5 @w,g 2 @w,5 8 1 2 9 1 @2o,7 @t,a @2o,4 2 1 ih 7 @2o,9 @1m,e 2 ih 6 0 8 @k,9 @41,8 2 3 ih 6 1 2 3 1 @4r,e 0 2 4 @n,4 @2q,c @n,6 5 ih 6 @6u,j \
      2 6 @3a,4 @52,f @26,4 0 3 s @7k,d 4 2 @1m,f 3 t @w,j @4f,b 3 u @w,m @1s,9 v @a8,g @7k,e 4 @9c,a @b4,d @w,3 8 6 @w,4 1 @w,p @1s,6 @8m,4 @w,5 \
      @6v,c 0 4 3 @av,g @1j,f @8v,3 @dj,h @n,3 5 @e6,6 8 @e3,j @1j,5 @94,3 @b1,8 @q,f 7 @q,a @8y,e 4 8 @ch,g @dr,5 4 9 ih 4 @2t,5 @8j,4 @14,5 a @1u,4 \
      @3a,f @78,6 b @q,a @2k,9 @q,6 c @q,d @bc,b 4 d @q,g @1g,9 e ii @ma,t 1 1 @w,j @2i,b 1 2 @w,4 @9n,f @1s,c 3 ii 7 @w,l 0 2 7 ii 5 @84,f 0 2 8 ii \
      @8o,c @4o,b 2 9 ii @d6,7 @j8,c 0 4 f @n,9 @2n,8 6 9 @n,3 g @3a,6 @n5,4 @7e,f h ii 5 @q,e @k,3 i ii 4 @p2,b @h,3 j @1r,4 @e1,6 @3x,a @1r,5 k @q,a \
      @h0,f l @3u,4 @q,f @n,3 m ij 5 @ia,b @cr,4 0 2 a @k,d @14,5 2 b @k,4 @48,6 @11,4 @q0,5 c @k,4 @r7,f d @k,d @to,6 e ij @t1,l f @n,g @1a,6 g @n,4 \
      @cs,g 0 2 h ij @mc,u n @w,4 @mc,g @jm,b o ik @g9,u 4 @w,j @g9,c 5 @w,4 @g9,r 6 @w,4 @3k,c @v2,d 0 1 7 @w,6 @c4,e @2o,b 8 @w,a @1p,f @gx,5 1 9 \
      @4g,d @zf,h 2 i ik @111,7 @4d,f 0 2 j @q,g @9g,9 k @38,j @q9,b 2 l @1m,3 @jz,7 @5q,e 2 m ik @cz,l n @n,4 @4f,g 0 2 o ik 5 @13i,f 0 2 p ik 6 \
      @6f,j 2 q @n,4 @u3,h 2 r @5g,j @d4,6 p @bc,j @ew,c q @bc,g @1s,f @2i,5 @mn,g @q,5 s ik 3 @1cz,9 0 4 t ik @10z,o u @7g,g @1r,6 v ik @10z,6 @6q,8 \
      5 0 @6q,g @1r,5 5 1 @6q,a @7d,b 5 2 il @j4,u a @w,j @gg,c b @w,4 @i8,r c @w,g @1mj,f d @w,6 @j4,p e @w,a @j4,l f il @101,d @ft,8 s @53,d @e8,i t \
      @1j,9 @w,8 @ke,5 u @6m,g @1o8,f v @1j,8 @z9,d 6 0 il @l7,n 6 1 @29,4 8 @64,6 @13c,j 6 2 @29,4 @8v,g 0 6 3 @29,4 @8m,j 0 6 4 @q,6 @7k,b @5v,7 6 5 \
      il @103,4 @1hm,c 0 6 6 @1a,5 @n7,j 6 7 @4z,8 @6i,6 @fd,b 3 @4z,7 @kq,n 5 4 @cy,j @du,b 5 5 @5v,5 @do,f 0 5 6 @n,d @8r,8 5 7 il 4 @4f,9 @1r,5 8 \
      il 5 @63,b @37,6 9 il 3 @k,3 @kh,8 a il 5 @ct,c 2 9 @k,3 b im @jr,u g @w,j @h3,c h im @1zg,d @5r,a 6 8 @1m,d @1yk,h 6 9 @w,m @bb,9 a @3e,m @4a,8 \
      6 b @3e,8 @m3,g 6 c im @h9,l d im @1fb,a @cu,8 e @2t,4 @c4,9 @3p,i f @w,d @k8,h 6 g @2z,4 @w,a @1j,8 h @1j,4 @rh,i @xn,8 6 i @58,4 @w,a @8m,b j \
      @29,4 @q,a @4o,8 k @1d,6 @ji,j l im @ym,9 @78,c m im @zz,n 6 n @q,4 @28u,k 6 o im @zl,9 @1d,c p @bt,p @h1,6 c @eb,9 @1tw,9 @10k,7 d @8u,g @1m,f \
      e @1m,4 @w,a @9k,a 5 @ag,5 @7b,9 @14t,h 5 @ag,5 @28r,g 0 5 @ag,7 @1un,h @41,8 i @w,j @3b,c j @w,m @1s,9 @av,6 @8v,e @nw,6 l @q,3 @2ku,d @do,8 5 \
      @ay,e @73,c n @cb,4 @jj,h 5 o @bl,7 @cb,h 5 p in @2sv,f @184,e 6 q @w,9 @1ok,l 6 r in 4 @w,6 @gn,8 s in @ha,l t in @102,a @k,8 u @17,3 @2ug,i 6 \
      v @17,3 @sa,7 @6q,8 7 0 @4n,g @cd,f @4n,k @7s,c r @w,d @2la,h 5 s @w,g @di,f t @w,j @cm,c u in @j5,i @2i,6 v in 3 @286,6 @28k,4 8 @5k,5 @14h,q 8 \
      1 @8u,6 @ph,b @1x,4 8 2 @2n,4 @2rb,j 0 8 3 @q,g @ws,8 8 4 @2z,6 @hl,o 8 5 @1m,e @j7,a 8 6 @d0,4 @bw,7 @46,5 7 @17,5 @1n7,j 8 8 io @164,u i @w,j \
      @164,c j @w,4 @1pv,r k @w,g @1pv,f l @w,6 @1pv,p m @3k,9 @ne,l 7 1 @w,m @ir,8 7 2 io @1ak,n 7 3 @62,d @m1,h 7 4 @w,j @4a,b 7 5 @7u,g @16v,e 7 6 \
      @8q,m @2o,9 7 @w,4 @3ig,l @db,5 7 8 io @18n,5 @hk,4 @47,c 9 io @2qd,7 @2z,b a @at,m @85,9 b @at,p @85,6 c @2z,4 @82,c @n,6 d @bg,g @6a,f e @1j,3 \
      @sf,i 7 f io @1a6,k 7 g @ay,9 @177,f 8 9 @q,8 @f2,g 8 @61,5 @17x,q 8 b @84,6 @1gr,f 8 c @6o,d @17u,h 8 @61,7 @qt,p e @6x,a @d7,k 8 f @w,m @3k,9 \
      g @w,g @wd,e 8 h @w,j @2o,c @ol,5 @sa,r j @8h,4 @19v,k 8 k @f2,3 @12z,f 8 l io @1kn,n 8 m @q,d @9l,c n @q,4 @12h,k 8 o io @1ld,k 8 p @n,a @1a,c \
      q ip @n9,u h ip @et,a @6c,d 7 i @q,8 @et,g 7 j ip @dx,6 @2dj,a @23,5 k @2z,4 @1x3,f @mx,c l @w,d @jy,i m @w,m @41,9 n @3b,6 @4o,g o @1j,4 @h8,l \
      @n9,6 p @w,d @c2,h 7 q @6g,4 @zl,f @16o,5 7 r @q,8 @3v,h s @3v,4 @ru,g 0 7 t @1d,3 @10m,m u @1d,3 @4ca,i 7 v ip @q2,k 9 0 ip @34g,k 9 1 @cs,j \
      @eb,c r @do,m @w,9 s @w,d @i6,i t @w,j @ly,c u @eq,d @q8,c v @9w,g @5t,e a 0 @w,j @1s,b a @62,5 @1ad,q a 2 @w,a @2du,k a 3 @bu,a @q,f 4 @q,5 \
      @w4,j a 5 @q,7 @13i,h a 6 @cn,a @1fx,e a 7 @dd,g @1g,9 8 ip @q8,n a 9 @q,a @a8,e a a"⟩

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

def word665 : List PhaseDirect.Ticket := (tickets.drop 0).take 29
def word666 : List PhaseDirect.Ticket := (tickets.drop 29).take 14
def word667 : List PhaseDirect.Ticket := (tickets.drop 43).take 10
def word668 : List PhaseDirect.Ticket := (tickets.drop 53).take 26
def word669 : List PhaseDirect.Ticket := (tickets.drop 79).take 27
def word670 : List PhaseDirect.Ticket := (tickets.drop 106).take 34
def word671 : List PhaseDirect.Ticket := (tickets.drop 140).take 22
def word672 : List PhaseDirect.Ticket := (tickets.drop 162).take 39
def word673 : List PhaseDirect.Ticket := (tickets.drop 201).take 33

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block019
