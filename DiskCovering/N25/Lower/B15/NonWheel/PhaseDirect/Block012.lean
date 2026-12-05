module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block003
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block019
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block020
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block021
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block022
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block023
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block024
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block003
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block018
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block019
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block020
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block021
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block020
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block021
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block022
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block023
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block024
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block025
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.PhaseDirect.Block012

open _root_.DiskCovering

abbrev Row := PhaseDirect.Data
abbrev accept : Row → Bool := PhaseDirect.Data.check
abbrev blockSize : Nat := 245

private def banks : Array Codec.SourceBank := #[
  .extra PhaseExtra.Block018.signatures,
  .extra PhaseExtra.Wide.Block020.signatures,
  .extra PhaseExtra.Wide.Block021.signatures,
  .extra PhaseExtra.Block019.signatures,
  .main PhaseArea.Block003.shapes PhaseArea.Block003.publication.val PhaseArea.Block003.publication.property,
  .extra PhaseExtra.Wide.Block022.signatures,
  .extra PhaseExtra.Block020.signatures,
  .extra PhaseExtra.Wide.Block023.signatures,
  .extra PhaseExtra.Wide.Block024.signatures,
  .extra PhaseExtra.Wide.Block025.signatures,
  .extra PhaseExtra.Block021.signatures]

private def payload : CompactData.Payload := ⟨6266,
    "6t cf 3 0 3 9 5 6 9 6 7 9 0 0 m cf 4 0 7 8 0 7 9 3 4 5 3 5 @h,3 n cf 9 0 1 2 0 2 9 @n,6 2 3 4 2 4 9 4 5 6 4 @1d,6 1 p @w,m @29,8 1 q cf 6 @w,e 9 \
      3 4 @n,3 r @1j,9 8 @2c,g 7 8 @r,3 s @w,j @2c,7 @w,5 t @w,d @4u,7 5 6 7 5 @w,7 u @w,m @1s,9 v @w,g @2o,6 @1s,8 2 0 cf 7 @w,f @1m,7 2 1 @q,4 @5q,7 \
      1 2 3 1 @1p,8 0 2 2 @2c,4 @q,9 @2f,g 0 2 3 @1m,d @2f,a 0 2 4 @85,4 @2z,4 @29,9 @2z,5 5 cf 5 @n,6 @5b,6 @k,5 6 @k,5 @1r,5 @7q,4 @1r,5 7 cg @k,3 \
      @4t,4 @37,9 0 2 8 cg 4 @3o,c @t,3 ch 4 0 1 @42,9 9 0 0 o ch 3 0 6 @b5,8 2 a @v,3 @e1,7 @2d,6 b ci @v,b 0 p ci @cn,8 @7k,5 6 7 8 6 @3y,4 c ci 4 \
      @3e,9 @1i,5 d @14,4 @5m,6 @14,c e @14,4 @k,9 @h,3 f cj @ev,a @4l,a 0 q cj @af,7 @8t,b @1x,4 0 0 r cj @6c,5 @7g,4 @n,4 @7g,4 0 s @1a,4 @9d,7 \
      @a3,d 0 t @2n,3 @n,d @ke,6 u cj 4 @9x,6 @34,8 v @3r,4 @bx,f 9 0 2 g ck @e6,8 @4e,b @q,4 3 0 @q,8 @da,g 3 1 @q,4 @3x,k 3 2 @q,5 @fg,c @40,7 3 3 \
      ck 9 0 1 7 0 7 8 1 2 9 1 @m5,8 @fm,b h @1m,4 @w,5 @5m,f 2 i @1m,4 9 0 6 7 0 6 @38,4 @5e,h j @3y,6 @8f,8 @ka,b k ck 5 @9p,e @k,3 l cl 3 @k,3 \
      @4w,8 4 @e,7 @4k,6 5 cm @kw,j @1i,5 m @q,6 @ja,b @mc,8 n cm 5 @sv,c @1a,5 o @1a,3 @sj,b @ub,a 2 p @1a,3 @rq,8 @1u,8 q @1a,3 @pm,a @t6,b 2 r cn \
      @bg,a 0 7 @20,b 3 6 @q,9 8 @1g,e 3 7 @q,8 @wv,g 3 8 cn @qc,f @yn,e 3 9 @1m,4 @w,a @1m,b a @1m,4 @yh,g @9g,b s cn @lm,a @3s,6 4 9 @n,3 t cn @qo,7 \
      @75,b u co 0 0 3 b cp 3 @8e,a 3 c @e,4 @a2,8 3 d cr 2 @s,6 0 3 e cs @ht,f @4r,9 f cs @sm,7 @4l,b g @1a,4 @id,f @q,6 h @q,5 @6r,b @q,9 i @20,4 \
      @2k,f j cs 5 @7v,h k cs @8r,5 @e7,b @143,d 2 v ct @zz,o @1s,5 4 a cw @6b,4 0 9 9 7 9 9 0 5 0 cx @1a,u b @w,4 2 0 2 @1bh,4 @5s,k l @w,7 @b3,c \
      @178,a 0 3 m cx 5 @1m,4 8 @4i,b 3 n cx @1b0,d @23,7 5 1 @n,9 @1a,c 5 2 cx @ai,n 5 3 @3g,4 @49,a @v4,9 @29,8 4 @29,4 @64,a @n,8 5 @n,6 @f6,5 \
      @2w,b 6 @4q,3 @tr,8 @17,8 7 @k,5 @3a,e 8 cx @b8,h 5 9 @k,4 @6y,e 5 a @k,7 @ux,b 5 b cy @fg,7 @n9,8 9 0 3 o @k,9 @n3,4 @82,6 p @k,8 @e0,b q cy \
      @fu,9 @yx,f r @1a,4 @kc,e 3 s @k,a @bw,9 t @1u,3 @bq,m u cy @5c,c @1a,6 v @1a,3 @1k5,l 5 c cz @md,7 @5c,4 6 0 @e,5 @gg,8 d d0 @6a,d @q,4 6 1 \
      @k,9 @28,5 @1w,4 6 2 @k,4 @5q,7 @3q,7 6 3 d0 @1bi,e 6 4 d1 @gt,t 6 5 d1 @v4,f @73,8 6 6 d1 @1rz,k 5 e @n,9 @yt,8 @5t,5 f @20,4 @lh,j 0 5 g @q,5 \
      @k,b @dv,9 h d1 4 @u0,a @6y,4 i d1 @90,a @7i,8 j d2 @8a,c 7 d3 @1rx,l @hu,8 4 c @w,4 @p8,r d d3 4 @k,c 0 6 8 d3 @54,5 6 @4h,g 0 5 k d3 @1nb,7 \
      @6y,8 l d3 3 @3a,9 0 5 m d4 @3u,u e @w,4 @3u,r f @1s,7 @t2,n 6 9 @2o,9 @24e,l 6 a d4 @1r9,b 6 b @1a,g @a3,f n d4 @1a3,d @fm,a 5 o d4 @ui,l p \
      @1d,9 @212,a @1sh,5 5 q @q,e @k5,b r @q,b @1c6,d 5 s @2t,9 @wo,d t @52,4 @vy,r u @29,4 @90,d @52,8 v @q,e @6i,a 7 0 @ag,6 @15o,d @3v,b 7 1 @w,a \
      @87,f @67,5 7 2 @w,j @1xn,7 @w,5 3 @3e,6 @w,8 @73,a 7 4 @q,b @38,e 5 @q,5 @1tz,j 7 6 @q,7 @1cc,h 7 7 d4 @25x,6 @uo,7 0 7 8 d4 @16v,h 7 9 d5 \
      @hx,u g d5 @b6,8 @ff,8 @l4,8 c @1m,9 @gv,m d @w,g @u0,f e @3e,j @93,b 6 f @3e,4 @ns,k 6 @44,5 @q,f @44,6 h d5 @i3,k 7 a @6d,p @b6,6 b @1j,9 \
      @7w,d c @2w,6 @1s0,i 7 @64,5 @cj,9 @2oy,h 7 @64,5 @f7,r f @w,j @41,c g @41,4 @t,9 @ch,9 @67,4 @1yx,e 2 9 @n,3 i @n,3 @mo,e @n,5 j d5 @255,b 7 k \
      d6 @dl,u h @w,4 @vi,r i @1s,7 @vi,o @w,8 @2ag,a @bf,e j d6 @17r,o @4a,8 @2i,5 @2b9,a @99,9 l @2i,a 8 @hy,f @2la,4 7 m @w,9 @32e,l 7 n @3e,8 \
      @i1,f 0 7 o @1m,g @1jo,e 7 p @1m,j @2c,6 q @9a,d @e9,i r @a6,g @1j2,e 7 s @w,m @1s,9 t @by,m @1s,9 u @4a,9 @125,f 7 v @q,4 @m5,k 8 0 @de,d @ui,6 \
      @1nw,b 8 1 @ea,g @94,e 8 2 @f6,j @r5,b 8 3 @w,p @1s,6 4 @gy,p @1s,6 5 @w,6 @12w,a @7o,e 8 6 @62,6 @ol,b @q,8 7 d6 @321,d @db,7 8 8 @29,a @91,k 8 \
      9 @w,m @97,8 8 a @2f,5 @vz,g 8 b @3s,3 @iy,7 @4i,f c @q,3 @1ag,l 8 d @23,3 @qi,i 8 e @1d,3 @32s,b @23,b f @1d,3 @lo,7 @16w,b 8 g d7 @2nt,t 4 j \
      @w,9 @rq,m k @w,4 @rq,r l @1s,7 @rq,o @w,8 @rq,o m @4g,g @rw,f n @4g,d @3qz,h 6 o d7 @16d,o p @2i,m @9u,9 h @7u,j @hq,c i @2i,4 @1q8,k 8 @8k,e \
      @r0,h 8 @8k,5 @q4,q 8 l @2i,9 @1qn,f 8 m d7 @194,7 @g1,e n @1d,8 @y3,g 8 o @2z,4 @1qn,q 8 @79,5 @3cq,q 8 q @db,d @rn,i r @w,j @2o,c s @f3,g \
      @9x,f t @bj,6 @1u7,i 8 u @q,e @dv,a 8 v @2c,6 @1u7,o 9 0 @1m,6 @w,8 @9l,a 9 1 @1m,a @bd,k 9 2 @w,d @1gm,h 9 3 @2i,a @bd,e 9 4 @q,b @3y,e 5 @c3,4 \
      @1h6,h 9 6 @1d,5 @tk,i 0 9 7 d7 @1ud,h 9 8 d8 3 @39q,9 0 6 q d8 @c5,o @ka,6 r @w,6 @120,o 6 s @w,j @no,c t d8 @1pj,i @1m,6 u @q,6 @8x,e @o8,5 v \
      @2c,6 @10y,e @81,a a 0 @1m,3 @o8,l a 1 d8 @3q7,9 @k,9 2 @1a,3 @m4,l a 3 @3m,4 @37c,k 9 9 @7q,p @aa,6 a d8 6 @17p,j 9 b d8 @4bf,a @20,5 c d9 \
      @o4,k a 4 @n,g @2e,5 a 5 d9 @b0,t a 6 d9 @98,7 @40,g a 7 @q,5 @h6,i 0 a 8 @q,m 9 0 a 9 @q,g @fq,8 a a"⟩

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

def word447 : List PhaseDirect.Ticket := (tickets.drop 0).take 17
def word448 : List PhaseDirect.Ticket := (tickets.drop 17).take 2
def word449 : List PhaseDirect.Ticket := (tickets.drop 19).take 3
def word450 : List PhaseDirect.Ticket := (tickets.drop 22).take 5
def word451 : List PhaseDirect.Ticket := (tickets.drop 27).take 7
def word452 : List PhaseDirect.Ticket := (tickets.drop 34).take 9
def word453 : List PhaseDirect.Ticket := (tickets.drop 43).take 2
def word454 : List PhaseDirect.Ticket := (tickets.drop 45).take 6
def word455 : List PhaseDirect.Ticket := (tickets.drop 51).take 8
def word456 : List PhaseDirect.Ticket := (tickets.drop 59).take 1
def word457 : List PhaseDirect.Ticket := (tickets.drop 60).take 2
def word459 : List PhaseDirect.Ticket := (tickets.drop 62).take 1
def word460 : List PhaseDirect.Ticket := (tickets.drop 63).take 7
def word461 : List PhaseDirect.Ticket := (tickets.drop 70).take 1
def word464 : List PhaseDirect.Ticket := (tickets.drop 71).take 1
def word465 : List PhaseDirect.Ticket := (tickets.drop 72).take 15
def word466 : List PhaseDirect.Ticket := (tickets.drop 87).take 9
def word467 : List PhaseDirect.Ticket := (tickets.drop 96).take 2
def word468 : List PhaseDirect.Ticket := (tickets.drop 98).take 4
def word469 : List PhaseDirect.Ticket := (tickets.drop 102).take 8
def word470 : List PhaseDirect.Ticket := (tickets.drop 110).take 1
def word471 : List PhaseDirect.Ticket := (tickets.drop 111).take 6
def word472 : List PhaseDirect.Ticket := (tickets.drop 117).take 24
def word473 : List PhaseDirect.Ticket := (tickets.drop 141).take 18
def word474 : List PhaseDirect.Ticket := (tickets.drop 159).take 33
def word475 : List PhaseDirect.Ticket := (tickets.drop 192).take 32
def word476 : List PhaseDirect.Ticket := (tickets.drop 224).take 14
def word477 : List PhaseDirect.Ticket := (tickets.drop 238).take 7

end DiskCovering.N25.B15.NonWheel.PhaseDirect.Block012
