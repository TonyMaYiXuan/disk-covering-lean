module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
public import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
public import DiskCovering.N19.Lower.Hexagon.CentralTrigData
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.CentralData.Codec
meta import DiskCovering.N19.Lower.Hexagon.CentralRangeChecker.Check
meta import DiskCovering.N19.Lower.Hexagon.CentralTrigData

@[expose] public section

/-! Deterministic central-range partition subtree with 3915 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block104
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(4111 / 6400), (17 / 32), (830357142857 / 1000000000000)], ![(87 / 128), (9 / 16), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11922, String.intercalate " " [
  "1n 2 r w 0 6j1 9vk 1 z 1s 2 2o4u0rbt 36ujjmkg 0 cvf jr4 1 1x 3k 0 pk7 13i8 1 3t 74 2 5bhzblbf 6dp3394w 0 a6r fsw 1 7l e8 2 24r4o7zt 2jvmu3nk 1 7n e8 0 \
1fb1 270g 2 am89x9an cre66i9s 1 3v 74 1 7p e8 1 7r e8 0 56p 7wg 0 1fob 270g 0 1g1l @l,2 5d1crfzt @13,1 2 apb0synf @o,1 2 aque8tbt @r,2 1z 3k 1 3x 74 1 7t \
e8 1 7v e8 1 3z 74 1 7x e8 1 7z e8 0 d8p jr4 0 qar 13i8 0 1gev @16,2 ak1 fsw 0 qo1 @9,2 1h5f @9,2 1hip @1f,2 auotug0r @1c,2 25tw2x2h @2c,1 2 5e6vuc03 \
@1l,2 2phaa4o5 @36,1 2 ocgf801 spmvwn4 2 auazhhcn @f,2 asrm1mo9 @3,1 0 ioe5ji9 @9,1 0 46hqtpxb @36,2 8e238tpx @9,2 8bww21zb @f,2 aw87aap5 @3,2 5fq9a6oh \
@u,2 5fjc3pcf @3,2 26d9s9lt @13,1 0 87mhoii3 @i,2 44cjmy6p @o,2 89rova8p @i,2 63 74 2 2q5ietcb @1c,2 axdqd6pf @f,2 1 2 3 4 5 6 7 8 9 a -5n9vd 29x @2,1 f \
@5,2 7 @5,2 b 9 -5na9m -m @2,1 m 9 -5nagr -e @2,1 m 8 9 c @g,1 -f -5ooft f @5,2 @n,8 n @n,2 -f @2,1 n 7 8 d @16,2 -w @1b,3 e -5n9vc 7 -5na2h 8 @5,5 b d \
@s,1 -t a @1i,2 @2,1 f d a @w,1 -u @2,1 g @5,2 7 @2,1 f 8 d @1l,2 -v @12,2 c @x,4 9 @12,8 -u c @1x,2 @12,3 c @12,4 @5,2 @12,2 g 6 f 8 9 g @2s,1 -25 @2u,2 \
@5,2 7 @2,1 g b 9 -5oou2 @3h,a h @g,1 -g @i,2 @5,2 @n,7 @2,1 m 9 -5op17 -e @2,1 n f 8 d g @2d,1 -x @2f,2 g @2f,9 9 @2f,3 -v g @2f,3 g d g @1j,1 -v @2a,2 \
@5,2 @2f,3 8 d @1l,2 -w @1q,3 @57,2 @1q,3 d @1q,2 h @w,5 h @w,4 @5,2 @w,3 5 i 7 8 j @5d,3 -34 @4b,7 @b,3 -1 @4m,8 j @5m,2 -u @4k,2 @5,2 8 @5,2 j @5r,4 f \
a -5lvwb 8 @2,1 g 8 j @5m,3 -x @10,7 @b,3 @1b,a @5v,2 @1b,2 g @5,2 7 @5,2 j @5v,2 @2p,3 @60,5 7 8 k @2c,3 -1d @2n,9 -7ehfc -1 -7d321 9 @5,2 7 @5,2 b k a \
-5lvp6 -v @2,1 g a -7d396 7 @2,1 g k @2i,2 -v @2i,2 a -7d3gb 8 @2,1 g 8 k @2n,5 @9b,5 9 c @1b,3 -7ehmh @1b,4 @5,2 b k @2i,2 -v @2n,3 @1b,2 -7ehtm h k c \
@19,1 -w @2n,3 @1b,4 i f 8 j @77,3 -28 @1d,7 @b,3 @40,2 @b,3 8 @40,4 @7g,2 @1d,3 @5,2 @5b,2 g j @7l,9 h 8 j h @v,2 -y @8i,7 @b,3 @5b,7 9 b j @7v,2 -w \
@2,1 h @5,2 @5b,2 h j @7v,2 @2o,3 @5,2 8 @5,2 f 8 k @2c,3 -1f @11,4 @2c,3 g @40,7 8 @5,1 8 b k @2n,6 @3y,1 8 @2,1 g k @2i,2 @1c,2 h g -7ei0r 8 @2,1 g 8 k \
@2n,d @1b,8 9 b k @2i,2 -x @2n,3 @1b,3 h k @2i,2 -x @1b,2 h @1b,3 h 4 5 l 6 7 m 9 -5nanw -7f a @3,1 m @2,1 f 9 a -5nav1 -u @2,1 f @5,2 8 @5,2 @k,3 -f c \
@k,3 g 9 c @k,4 @5,2 7 @2,1 g 7 m d @13,2 -w @j,2 @5,2 7 @18,2 d @18,6 -5lwal @18,4 d @16,2 -f @n,2 @5,2 @n,2 g d @16,2 -v @16,2 @1b,5 6 7 n 9 a -5nb26 \
-2z @2,1 f @5,2 7 @5,2 9 a -5nb9b -u @2,1 f a -5lwov 8 @5,2 n 9 c @g,1 -f @2,1 g @5,2 @n,4 c @n,4 @5,2 @n,3 7 n d a -5lwhq -v @1b,3 @5,1 8 @2,1 f d @16,2 \
-u @2,1 @1b,4 @5,2 n d @1b,6 @l,1 @1b,2 g d @16,2 -v @1b,3 @n,3 g l 6 @4l,4 -25 g @4l,5 g @3a,4 @5,2 @3a,3 m 9 -5op8c -f h @i,1 n @k,3 h @k,3 f @5,2 \
@4h,2 g f m d @13,2 -x @j,2 @5,2 8 @55,3 @18,7 @o,3 m d @16,2 -g @n,2 @5,2 @n,2 g d @16,2 -w @i,2 @1b,5 6 f n 9 g @30,1 -32 @32,2 @5,2 @37,3 9 g @37,3 g \
@5,2 7 @5,2 n 9 h @3u,3 f @5,2 8 @n,3 h @g,1 -w @i,2 @5,2 @55,2 g f n d @16,2 -x @1b,4 @o,3 d @16,2 @o,3 @5,2 @o,3 n d @16,2 -g @i,2 @1b,5 d @1b,4 h @5,2 \
@1y,2 h 5 l i 7 m j a -5lw3g -35 @96,3 @5,1 7 @2,1 g j @91,2 -v @2,1 g @5,2 7 @5,2 m j @91,2 @41,3 c @l,1 @41,3 j c @g,1 @41,3 @5,2 8 @n,2 7 m k @16,2 -w \
@2,1 f a -7d3ng 8 @2,1 g k @1b,6 -7d3ul 8 @2,1 g m k @16,2 -g @1t,2 c @n,5 @1b,3 @n,2 c @n,4 i 7 n j @91,2 -33 @2,1 g @5,2 7 @5,2 j @91,2 -v @8e,2 @5,2 7 \
@5,2 n j @91,2 -g @i,2 @5,2 @9t,2 g j @91,2 -w @2,1 h @5,2 @n,2 h 7 n k @16,2 -x @1b,3 -7d41q 8 @2,1 g k @16,2 @o,2 g a -7d48v 8 @2,1 g n k @1b,6 @n,3 h \
k @16,2 -x @1b,3 @n,4 l i f m j @97,2 -29 @9c,6 g j @97,2 @4o,2 h @ak,4 h m j @97,2 -h @2,1 h @9c,5 j @9c,9 h f m k @16,2 -y @1b,3 @4o,3 h k g @4m,1 -x \
@1b,3 @4o,3 h m k @1b,6 -7ei7w 8 @2,1 h k @16,2 @n,2 g h @n,2 -7eif1 h i f n j @97,2 -36 @9c,3 @4o,2 @5,2 j g @40,2 @9c,3 @du,4 n j @9c,4 h @9c,5 j @97,2 \
-x @9c,3 @gf,3 h f n k @16,2 -y @2,1 h g @5b,5 @16,2 @4o,3 g @4o,3 h n k h @l,1 -h @1b,3 @5b,5 @16,2 @n,3 h @n,4 3 4 o 6 p 8 9 q @wg,1 -5v @z0,2 @5,2 \
@yd,8 n @yd,2 -f @yd,2 8 9 @yz,2 r @3,1 n @k,c o p 8 d @13,2 -y @j,2 @18,6 @xv,2 -n @2,1 o d @o,2 q @n5,1 o @yl,4 @19,2 -x @l,2 @5,2 @q,2 h @q,8 -g @2,1 \
p 6 s @20,3 -1t @2,1 o @1x,3 -7 @j,2 @1x,5 8 9 -5q309 -h @2,1 @h,c s 8 d t @y,1 -10 @1j,2 @5,2 @1o,b @15,4 d @f,1 -h u @1n,2 @k,5 -o @2,1 p @28,5 o i p 8 \
j q e -5oofs -2u @sh,2 @o,1 8 q @12o,7 @su,2 9 b j q @tv,3 g @5,2 @v6,2 h j @41,2 @tv,3 @5,2 @tv,2 h 8 j @41,2 -z @1t,2 r @1d,2 @10,3 @2n,2 b j @2l,2 r \
@x,1 p @z,3 r @s7,4 @5,2 @z,3 p 8 k @20,3 -1h @tj,7 q @tj,c @2b,4 h q @tj,5 @26,2 @1c,3 q @tj,4 8 k r @16,2 -10 @1b,3 @2b,4 r @1b,5 -7ehfd 8 b k @2f,2 -n \
@18,2 @17,2 k @2c,2 -g @2h,3 @15,4 i s 8 j @5v,2 -2d @60,8 @3f,3 @5g,2 j @5g,2 t @v,1 p @5,1 h 8 j @61,2 @48,3 @5,2 @5i,2 @q,4 @66,3 @q,3 @2,1 q s 8 k \
@19,2 -12 @2,1 i t -7fvzt 8 @2,1 h b k t @2a,1 -o @2c,3 9 k @1f,2 -h @2,1 i @2b,2 8 k @1c,2 -j @t,2 u @t,3 i b k @1f,1 -p -7fwe2 q k @1h,2 @n,1 q 4 o l 6 \
p @rv,3 -7e @2,1 o 9 q @fs,1 -g -5opfh g @5,2 @r4,4 @h,2 -g @h,3 @e,1 -f r @3,1 n @2,1 h p m d q @hj,3 h @5,2 @wo,2 h d @x,2 @i7,3 @12,6 d @12,2 r @i,1 o \
@k,3 r @hg,3 h @5,2 @ir,3 6 p n 9 q @hg,3 h @5,2 @s3,4 q @q5,4 @5,2 @s3,5 r -5opmm -f @2,1 g r @s3,5 r @n,2 -5optr g @5,2 @hg,3 p n d @16,2 -y @j,2 @5,2 \
@o,2 h d @16,2 @i4,3 @1b,4 h n d @16,2 @ir,3 @5,2 @1y,2 h d @16,2 @n,3 @1b,5 l 6 s @4c,3 -2a @4c,4 @4s,2 @54,4 0 @2,1 p @b,4 o s @3x,3 -i @c,2 d @c,2 t \
@3p,1 p @4z,2 @e,3 -h @e,5 @11,2 6 s n 9 @3c,1 -2r t @3,1 o @2,1 h 9 t @3a,1 -x @2,1 h t @2o,2 @5,2 @k,3 -g @2,1 p 9 @9,1 -g u @3,1 o @2,1 i s n d t \
@2w,1 -10 @g,1 i @5,2 @33,2 i d @x,2 -y @2y,2 @5,2 @33,3 n d @12,2 u @13,2 @p,2 d @13,2 -z @13,2 u @k,4 o l i p m j @7g,2 -3d @7l,4 @ps,2 h j @7g,2 @71,3 \
@5,2 @qf,5 @7j,2 @vq,2 h @5,2 @n,4 @7j,2 -y @7o,6 i p m k @16,2 -z @1b,3 @ps,5 @16,2 @o,3 q @pq,1 9 @ps,2 m k @16,2 @qf,3 r @n,3 i k @1b,6 @l,1 @qf,2 i i \
p n j @7j,2 -3b @8z,4 @7o,3 j @7o,7 @3y,4 j @7j,2 @p4,3 @8z,4 i j @7j,2 @4l,3 @8z,7 k @16,2 -z @1b,3 -7eim6 9 @2,1 h k @16,2 @o,3 q @ps,2 -7eitb i n k \
@1b,6 @l,1 8 @2,1 i k @1b,6 @l,1 9 @2,1 h l i s m j t @3b,1 -2e @7z,1 h @5,2 @4o,4 @8g,2 @5b,3 @5,2 @4o,3 m j @8z,3 q j u @a,1 -h @8m,1 i @5,2 @h,3 s m k \
@10,2 -10 @10,2 @4h,2 k @x,2 -g @12,3 @52,3 i m k u @i,1 -i @2,1 i @k,3 @15,3 @2,1 j @4y,2 i s n j @8p,2 -2x @44,2 @5,2 @49,4 @8p,2 -z @2,1 i @8u,4 i n j \
u @3l,4 @5,2 @n,4 @8s,2 @3l,3 @5,2 9 @n,2 s n k @16,2 -11 @1b,3 @49,5 @1b,6 @47,1 @4w,2 j n k @16,2 -i @n,2 @5i,2 k @13,2 -i @k,2 u @4t,3 j 2 3 v 5 w 7 8 \
x a e -7d2uw -88 @1nz,3 @5,1 @1nz,3 a -7d2ux -1 @2,1 g b x @1nz,2 -n @1nz,2 @2,1 @q,3 -7d3gb -f @1ml,2 @1mp,2 8 x @1nn,3 -i @1oy,5 @nn,2 c @z,2 @nq,1 \
@z,3 @1nn,2 -m @z,5 @1nk,2 -g @2,1 h @z,2 7 8 y @1o,2 -z @1o,2 @5,2 8 @2,1 h b y @1s,3 o y @1p,3 o 8 y @1c,2 -i @n,2 @5,2 @n,8 p @n,2 @1d,2 p w f 8 x \
@1lz,3 -1x @r5,7 g @2a,1 @2c,2 h b x @1lz,2 -o @r5,2 @q2,2 x @37,2 @2c,5 8 x @1ln,3 -j @u,1 a @r,1 7 h @qw,2 @w,4 @r,1 -n @2,1 p x @1le,2 @nu,2 @4,2 8 f \
8 y g @2b,1 -10 @3u,2 @5,2 9 @2i,5 -o @2,1 q @2i,2 -h @2,1 q 8 y @19,2 -k @2,1 i @1e,6 y @29,2 @n,4 @26,2 q 5 z 7 8 10 @4d,2 -2x @18,2 @3u,2 b 10 @l,1 -7 \
@n,2 10 @1a,5 10 @4a,2 -k @k,3 9 @k,b 7 8 11 @g,1 -11 -94aex q b -94at6 -7 -94b0b a @b,3 6 @b,6 9 z f 8 10 @d,1 -1a @2,1 q @16,5 r @1q,7 @2z,2 @h,c r f \
@1c,3 -13 @1c,1 r @1n,a @b,6 v 5 l w 7 m x @1eh,2 -6w @196,2 @19a,2 x @1ee,2 -g @1dr,2 @18k,2 m x @1eb,2 0 @1eb,2 @2,1 9 x @1e8,2 @h,5 7 m y @d,1 -h @2,1 \
p y @e,3 p @b,3 @s,2 @b,3 -h @2,1 q w 7 n x @1dh,2 -2s @17j,2 @17n,2 x @1de,2 -g @1cr,2 @1dj,4 h n x @1de,2 -h @k,5 @1db,2 @k,3 @2,1 9 7 n y @h,3 p y \
@a,1 -h -7bpof q @b,3 -1 @2,1 q @b,3 @2,1 q l w f m x @2t,2 -1x @3e,5 @2t,2 @2j,2 @1by,3 m x @d,2 0 @mm,2 @h,3 @d,2 @h,5 f @33,3 -i @2,1 q @3e,a @b,3 \
@3e,2 r w f n x @1bk,2 -2v @2u,5 @2q,2 @25,2 @1ay,2 9 n x @d,2 0 @h,5 @d,2 @h,2 i @3u,2 f @3b,5 @30,6 @3b,5 r @b,5 5 l z 7 m 10 @20,1 -2x @5g,2 10 @2d,2 \
-7bpa5 p @b,3 @2d,3 @b,2 @5r,3 7 m -92wn0 -i -92wu5 9 m -94b7g q @5,1 a z 7 n 10 -7bpha -26 @2,1 p 10 @4y,1 @50,2 r n 10 @1p,2 @b,1 q @b,5 7 n -92x1a -i \
-92x8f 9 @5,2 q @5,2 l z f @1o,3 -1a @2,1 r @1o,5 @1z,5 @b,3 -i @4c,2 f @1u,2 -i -94bel @1z,3 r @5,1 a z f @1o,3 -29 @3d,2 10 @3b,1 -i @2,1 @1z,4 @4g,2 \
@b,5 s f n -94blq -j @1u,1 a @5,2 r -94bsv a 3 v o w p 8 x q @c0,1 -5b @eu,2 @5,2 @ez,2 i @gd,3 @h8,2 p x @gc,3 q 8 x r @fm,4 @5,2 @n,6 -p @2,1 q @n,5 p \
8 y @16,2 -12 @1b,2 @2,1 9 @g7,3 -7 @l,2 y @18,5 y @18,5 @193,3 @k,2 -6 @k,4 -h @2,1 r w s 8 x t @i,1 -21 @m,2 @5,2 @2h,8 @1u,3 @p,3 8 x @175,2 -k @175,2 \
@179,2 @k,3 @19,2 r @k,2 -i @2,1 s s 8 y @10,1 -14 @2,1 r @2b,5 r @1r,5 @h,3 -l @2,1 s @h,5 s @h,2 @z,3 o z p @gp,3 -36 @11,3 10 @k,2 @gp,7 @h,3 @11,2 \
@h,5 @11,2 10 @1i,2 @h,2 p @gv,3 -14 @gv,1 s @h6,7 @r,1 6 -95ozd @b,5 b z s @16,3 -1e @27,3 @15,2 @12,1 a @b,3 6 @2,1 t @b,5 s 8 @x,1 -d -95pdn m @5,2 h \
@5,2 v o l w p m x @10w,2 -74 @109,2 @vc,2 x @10t,2 -h @vr,2 @vc,2 m x @c,1 @eq,2 q x @d,3 r p m y @a,1 -j @9y,2 @ho,5 @b,3 @n,2 r y @n,2 @el,3 p n x q \
@9m,1 -2z @2,1 i @e4,3 @zn,2 @e4,4 9 n x @uo,1 0 @2,1 q x r @e,2 @101,2 @e,2 p @e7,3 -j @e7,4 @au,4 @b,2 @au,2 s @b,4 s l w s @2l,3 -22 @1y,2 @2l,2 -i \
@2l,2 @2w,5 @b,3 @2w,3 s @2w,4 @2l,5 @n,3 @2w,4 s @b,2 @y,2 t w s @2f,3 -33 @2,1 r x @2c,1 -i @2,1 @b,4 @2q,2 @b,6 s n y @a,1 -k @2,1 s y @c,2 @2c,2 @b,3 \
@n,2 t @b,2 -j @2,1 t o l z @gu,4 -37 @f6,6 r @f6,5 s @f6,4 s p @f1,2 -k @f1,2 @5,2 s @5,1 b z p @ev,3 -2d @41,2 @ev,5 n @4b,2 @5,1 a p @ev,2 8 @ev,1 b \
@5,2 s @f0,2 l z s m @3g,1 -1e @3d,1 b @5,2 s @5,2 s -94b7h 8 -95prx 14 z @10,3 -25 @10,2 n @2r,2 @5,1 b s -94blr 8 @2,1 15 1 2 12 @2yh,4 13 9 a 14 \
-5lww0 -gc -5lx36 7 14 -5nbgg 8 @5,2 @b,3 0 @6,1 8 @5,2 @b,3 15 9 a -5lxhg -v @2,1 g @5,2 7 16 -5lxhf g -5lxok 3 9 a 17 -5lxvp -y -5ly2u 3 @5,2 c @5,1 4 \
@b,3 4 @b,7 13 9 c @1l,2 -y -5nbnm 8 @1q,3 @5,1 7 @b,3 @1q,4 @b,2 18 -5nbnl 8 -5lxaa 3 15 9 c @1m,2 -z @1m,1 4 16 -5nc1v c @5,2 @b,3 3 @b,3 @5,1 @b,3 9 c \
@1m,2 -z @1r,7 @b,3 @22,2 4 @b,5 7 13 d @3i,3 -1f @3i,7 @3t,a 8 15 d a @1k,2 -w @1p,7 @b,3 4 @3x,2 @b,5 d @3r,3 @20,8 @42,5 @20,6 13 d c @1j,2 -z 18 \
-5lx35 @3m,2 4 @8,2 4 @8,5 @h,3 -4 @h,d 15 d @40,3 -10 @2b,7 @4b,b d @40,3 -10 @20,7 @4b,b 6 f 13 9 g @5z,2 -29 @6a,2 @6f,4 8 @b,3 0 @6a,2 7 -5nbuq 4 \
@8,2 5 @j,2 15 9 g @6a,2 -v -5nc90 @6f,4 @5,1 3 g @4f,4 @b,5 4 9 g 17 -5ncg5 @24,4 @5,1 c -5ncna 4 g @4f,b 9 h @1j,2 -z @8h,6 8 @b,3 0 @b,7 15 9 h @1j,2 \
-w @1u,2 @5,2 d @1o,2 @b,3 3 @2a,4 @b,3 9 h @1u,2 -11 @1u,2 @5,2 d @5,1 3 @b,3 4 @b,4 @2a,3 f 13 d @3r,3 -1g @5y,6 @8,1 4 @a9,3 @3z,2 g 14 19 @6g,2 @2,1 \
c @k,2 -4 @k,3 19 @l,2 @b,7 15 d @46,3 @6l,8 @4h,7 @6l,5 @46,3 -11 @46,4 d @5,2 @4h,5 @97,3 @b,3 13 d @46,3 -10 @29,5 @68,3 @8,5 @h,3 -5 @9,2 9 @2y,a 15 \
d @4i,3 -11 @4i,7 h @6s,8 @2b,3 h @2b,6 @4t,2 @5,2 @b,3 @6s,8 5 i 7 13 j @cy,3 -39 @40,2 7 @at,a @h,3 @ba,f j @da,3 @4p,8 @dl,5 @b,6 j @da,3 @ba,8 @dl,c \
j @d4,3 @4p,2 @1u,6 5 @dl,7 1a @a,1 -5 @2,1 d @c,2 -5 @k,a 15 j @dd,3 -11 @23,4 d @ft,2 @b,3 @2e,5 @b,2 4 j @dd,3 @73,5 @do,b @53,3 7 13 k @49,3 -1h \
@49,d a 14 -7d4g0 -4 -7d4n6 9 @5,2 8 @5,1 8 15 k @49,3 -x @1v,7 a -7bqh0 4 -7d51g g k a 17 -5kjb9 -x -5kjie @20,4 @5,2 a -7bqva 5 @2,1 g 13 k @48,3 -w \
@1t,6 1b @1u,2 @au,7 c @1w,c @3r,3 @1w,8 c @1u,1 @1w,2 h k @3l,3 @nx,2 @3l,6 c -7d5fq 4 @2,1 h i f 13 j g 14 1c @1o,1 -2a @cv,8 @b,2 @21,8 g @6c,3 @di,9 \
@b,2 5 @di,8 j @d7,3 @6f,5 @di,8 5 @8t,6 @di,8 @6f,3 @b,3 5 @8t,9 h @2c,3 -10 @2n,9 @d5,2 @2,1 @8n,3 @b,3 h @8z,8 @2n,6 @3a,2 @b,6 15 j @dj,3 -12 @50,7 \
@du,7 @92,5 @dj,3 -12 @56,7 @du,8 @b,3 f 13 k g @71,3 -1i @2o,8 @7c,4 @21,6 g @7c,4 8 @5,2 9 @7c,4 @4o,3 -y @21,7 g @7c,3 i k @4i,3 @7c,5 @4i,2 5 g @7c,4 \
13 k h @1o,3 -y @40,8 @1z,a h @1z,9 9 15 k @40,3 @vc,4 @1z,3 5 h @9b,5 @3u,3 @9b,8 h @1z,3 i 4 5 1d 6 7 1e 9 a 1f -5ly9z -7q -5lyh4 3 @5,2 c @5,1 4 @b,3 \
4 @6,2 @b,4 3 9 a 1g -5lyo9 -z -5lyve 4 @5,2 c @5,1 3 @b,3 4 @b,6 4 1e 9 c @v,2 -j @10,6 4 @b,3 3 @b,7 9 c @v,2 -10 1h @w,2 @2,1 @8,3 0 @8,5 @9,3 -8 1i \
@1o,2 @h,4 1 @8,5 7 1e d @2o,3 -1b @1d,7 @2z,5 @3a,3 d @5,2 d @2z,5 3 @2o,3 1j @1l,4 @e,3 -8 @32,5 19 @e,4 1e d @2u,3 -v @35,a @4g,7 4 d @2g,3 -11 @1c,5 \
@2o,3 @8,2 @2o,3 @35,4 @1f,5 @h,3 @8,2 @h,2 d 6 7 1k 9 a 1l -5lz2j -3k 1h -5lz9o 4 @2,1 b 1l 1h @9,1 1 @2,1 b @b,2 -8 @2,1 c a 1l 1i @a,1 -8 @2,1 c 1i \
@c,4 @b,3 0 @b,7 9 a 1m 1h -5lzgt -1c @2,1 c 1h -5lzny -8 @2,1 b @b,3 1 @b,4 -9 @2,1 c a 1m 1i @a,1 -7 @2,1 b 1i @n,3 c @b,3 0 @n,2 @b,5 1k 9 c @2c,3 -u \
@2c,7 @b,3 @20,3 @b,5 @2c,4 @2n,k c @2n,8 @2c,3 @2n,b @2c,4 -8 @2c,7 @2n,b 7 1k d a 1l 1j @1o,1 -1b @1q,2 1j @1o,1 -9 @21,3 @b,2 @5b,2 @b,6 a 1l 19 \
-5kki3 -7 @2,1 c 19 -5kkp8 -9 @2,1 c @b,2 @n,4 19 @n,2 @b,2 d a 1m 1j @2o,2 -5kkwd c 1j -5kl3i -8 @2,1 c @b,3 @21,3 1j @21,2 @b,2 a 1m 19 @l,1 -8 @n,2 19 \
@n,5 @b,2 0 @b,7 1k d @2c,4 -v @2c,4 @4o,4 @b,2 @4o,3 @b,5 @2c,4 @5b,3 @2c,2 @n,4 @b,2 @n,3 @b,5 d @2c,4 -1d @2c,5 @4o,3 @2n,4 d @b,2 @5b,5 19 @5b,3 d 19 \
@c,2 @2n,4 @5y,4 @b,2 @y,3 1d 6 f 1e 9 g @bu,2 -2m @dg,3 -5ncuf d 1h @6,2 @2,1 c @e,3 -8 @cd,5 1i @6,2 @e,2 9 g 1g 1h @bs,1 -1c @dh,2 @fg,2 @dp,2 c @b,3 \
0 @b,7 g 1g 1i @cn,2 @c,2 @fm,2 @n,4 @b,2 @n,3 @b,5 1e 9 h @20,2 -v -5nd1k 4 @5,2 c @5,2 h @ef,3 @1x,5 @e,2 0 @25,6 h @1u,3 -1d @25,9 -5nd8p 1 @2,1 c 1h \
-5ndfu @b,3 h @1u,3 -9 @2,1 d @1u,2 -9 @25,5 1 @25,7 f 1e d @3x,3 -1d @3x,4 @hr,3 @b,3 @gl,5 @b,2 4 d g 1g 1j @gm,2 @i0,4 @20,4 @b,2 @3i,3 @b,5 g 1g 19 \
@45,4 @gm,2 @n,4 @b,2 @20,3 @b,5 1e d @3u,3 -w 1j @3u,5 @8,1 1 @8,5 @h,3 -9 @25,8 h @25,g d @b,2 @3t,2 @n,3 @1u,2 @45,3 @1u,2 @c,3 @b,3 @n,3 @b,5 6 f 1k \
9 g @g7,3 -3o @g7,7 @j5,5 @b,3 @du,3 g @gi,e @n,3 @b,2 @n,3 9 g @gi,j @ak,3 g @gi,8 @n,4 @b,2 @n,3 @j5,7 h @2c,3 @du,3 @j5,g h @2n,l d 9 h @2c,3 -1e \
@2c,7 @2n,b h @2n,a d @j5,5 d @2y,5 f 1k d g @g7,3 -1d @2,1 d @j5,d @2c,3 g @gi,g d @j5,3 @2o,2 d g @g7,3 @2o,3 @gi,f @n,3 @g7,2 -9 @gi,5 @2o,3 @b,2 @n,3 \
@b,4 @j5,3 h @2c,3 -w @2n,6 d @j5,5 @b,6 h @2c,3 -9 @2c,7 @2n,c h @2c,3 -1f @2n,a @5b,3 @b,5 h @j5,9 @n,3 @j5,4 @2y,6 5 1d i 7 1e j @wm,3 -3o @ev,7 a 1f \
-5kjpj 5 -5kjwo @wx,5 4 j a 1g -5kk3t -11 -5kkay @wj,4 1c @v4,2 @8,1 @wx,3 @e,1 -8 @e,3 @5,1 d @5,1 3 1e j @zz,e @g9,8 j @wu,4 @19,2 @w5,3 @zz,3 @1h,3 \
@wu,6 @1v,4 d @d,2 7 1e k @2l,3 -11 @2l,1 4 @5,2 c @5,2 a -7br9k 5 @2,1 g k @2c,3 -x @2c,4 c @5,2 a -7brnu 5 @2,1 g 1e k @26,3 -g @z,3 @26,4 c @x,1 4 1f \
-7br9j h -7brgo 4 k c @x,2 -12 @1x,5 @5,2 c @10,1 4 1g -7brnt h -7bruy 4 i 7 1k j a 1l @sv,1 -3c @sh,1 3 1l 1c @6,1 d @t3,2 1c @9,1 -8 @ss,2 @h,3 @6,2 4 \
@5,2 c @5,2 j a 1m 1c @s3,1 -11 @s5,2 1c @sg,5 @b,2 @sg,2 d @b,2 @q4,3 a 1m @t2,2 @6,1 4 @5,2 d @5,2 1k j c 1l 1c @8m,1 -k @1q,2 @1o,2 @ur,4 @b,2 @c9,3 \
1c @sr,6 1a @20,2 @1x,2 1a @2b,4 @b,2 @n,2 @b,7 j @20,4 -1e @2b,9 @bm,2 @2b,6 @te,3 1a @ve,4 1a @c,4 @b,3 @n,3 @b,5 7 1k k @40,3 -1d @4h,3 @2q,2 @40,2 a \
-7bs24 4 @2,1 h k @3i,3 -y @3i,7 a -7bsge 4 @2,1 h 1k k c @u,2 -g @4z,4 @z,3 c @z,2 1l -7bs23 h -7bs98 4 k c @x,2 -12 @12,7 c 1m -7bsgd 4 -7bsni 4 @5,2 d \
@5,2 1d i f 1e j @qd,3 -2e @af,7 @b,3 5 @b,7 j g @af,5 @16s,4 1c @nt,4 @b,2 @nt,3 @k,3 @18w,6 @5,1 5 1e j @ps,3 -l @bo,7 @ue,4 @6,1 5 @bz,6 h @v,2 -13 \
@1k,4 @bz,8 @px,3 @1h,6 @bz,3 f 1e k @2r,3 -12 @1i,7 g 1f -7d5tz 4 -7d614 4 @5,2 d @5,1 5 k @2i,3 -13 @11,7 g @b1,2 4 @b1,2 1g -7d689 e -7d6fe 4 1e k \
@2t,a 5 h -7d5u0 4 @2,1 h k @26,3 @1fw,5 e @5,2 h @10,2 4 @10,2 @15,5 i f 1k j g @a7,3 -3h @j6,2 @a7,2 @jh,4 @b,2 @jh,3 @b,5 g @a7,3 @k4,3 1a @15l,3 d \
@b,3 @n,3 @b,3 @n,2 j g @a7,3 @k4,2 d 1c @m4,5 @ai,3 @b,7 g @a7,3 -9 @a7,7 @b,2 @n,4 1a @13k,3 d 1k j h @2c,3 -x @2n,i h @2c,3 @pe,2 @2c,6 @2n,c h @2c,3 \
-1g @2n,i h @2c,3 @mr,3 @2c,3 @n,3 @2n,8 @b,2 f 1k k g @c1,2 -1f @c6,3 @1s,2 1b @1gk,2 @4q,2 g @c7,2 -8 @c7,2 @5,2 d @cc,3 g 1m 1b @41,1 -13 @43,2 1b \
@43,5 @b,2 @el,3 @b,5 g @cj,2 -8 @co,7 1k k h @1l,2 -l @1k,1 5 @1q,3 @1p,2 h 1l -7d6mj 5 @1n,3 @5,1 d -7d6to 5 k h 1m 1b @2q,1 -14 @1n,9 @33,4 1b @33,3 e \
h @1i,2 -9 @1n,3 -7d70t e @5,2 12 @4kz,4 13 9 q @29m,2 -64 @2eh,4 9 @5,2 @b,3 -1 @b,7 15 9 q @29j,2 -x @29u,2 -5nc1w c @8,3 8 @2ep,8 q @2ep,7 @2ee,3 @b,3 \
@2ep,5 @2f0,2 4 13 9 r @2c7,3 @1l,7 @b,3 @1w,a r @1r,1 -x @2,1 h r @1o,2 7 @21,3 d 9 r @1a,2 -x @1f,7 @b,3 3 @b,7 p 13 d @3c,3 -1i @3n,a @2kh,3 @2e9,5 4 \
@e,1 9 15 d @3i,3 -y @3i,7 @b,3 4 @b,7 d @3i,3 -12 @1s,7 @3t,4 @2e0,5 @3t,3 d @3t,8 @2k6,2 @44,4 @3t,2 9 @b,5 15 d @3o,3 @1z,3 @3o,2 @8,3 @5p,8 d @3o,3 \
@1w,8 @b,3 @5p,5 e @5,2 6 s 13 9 t 14 -5oq0w -2f @1y,3 @5,1 @40,3 t @2mf,7 @5r,5 t @5r,4 @5,2 7 @5,2 9 t @5o,5 -5ncg6 d @8,3 7 @8,1 5 @8,2 13 9 u @1c,2 -x",
  "-5oq82 @1h,4 @5,1 @b,4 @78,4 @b,4 15 9 u @1a,1 -y -5oqmc h @5,2 8 @1h,3 u @14,1 -y @2,1 h @5,2 8 @2,1 i s 13 d @2i,3 -1h @4g,4 @2t,d @4r,3 @2o,2 -z \
@2,1 i @5,2 @1c,3 @2l,4 -y @4i,7 @b,3 @4i,8 13 d u @17,2 -12 @1n,3 @4g,4 @b,3 @1n,a @2u,2 @1n,3 @2z,4 i d @2u,2 -z @2z,4 9 @2z,2 o i p 13 j @9j,3 -3f \
@2nb,3 @9j,5 @8,5 q 14 1a @2nt,2 @264,8 @k,5 @2a1,4 q @2a1,6 @a6,6 @2a1,6 e @5,2 j q @25r,2 -13 @25w,6 5 @b,3 @2a1,8 13 j @9v,3 @3s,4 @dz,7 @3s,9 j @9y,3 \
-z @1u,1 5 @1z,5 @b,3 @2pu,5 e @b,2 j @9y,3 @1z,4 @5r,3 5 r @1z,6 @2q5,3 5 p 13 k q @2j9,2 -1l @2j9,4 5 @3u,4 @8,1 @3u,3 q @29q,2 -5 @2j6,4 @29v,5 @3u,3 \
@29v,8 q @2bu,5 @3o,3 @2pg,2 5 @3o,5 q -7d5fq 5 @2bu,4 @3i,3 -z @5f,4 @1t,4 @e2,4 @1l,1 0 @1q,3 -7ej0g @1q,5 r @2rc,7 @5k,3 r @1o,1 5 @1q,3 @3f,3 @2r6,5 e \
@5,2 r @2bl,3 j @b0,3 j @ap,3 -2g @b0,c @b,5 @5l,3 @av,2 -10 @b0,4 9 @5,2 j @ap,3 -10 @ap,7 @b0,5 @dw,4 j @am,3 @31s,2 @19,6 @ax,5 @1k,8 @as,2 @1k,3 @5,2 \
@1k,4 @as,2 -10 @as,2 @ax,5 s 13 k @2l,3 -1j @11,7 t @4g,2 0 -7ej7m @4l,4 @5,2 15 k @2w,6 @4d,1 9 -7ejlw i k t @4f,5 @1a,1 e t @4a,1 9 @4c,2 13 k @2f,3 \
-11 @19,1 a @2q,7 @19,1 -1 @19,1 a @1e,4 a 15 k @2l,2 -11 @2q,3 @1c,1 @1e,2 j k @2l,2 -11 @2,1 j u -7ek06 8 @2,1 k 4 o 1d 6 p 1e 9 q @1xu,2 -89 -5nd1k \
@20i,4 @1yd,2 @b,3 4 @1yo,4 @b,2 3 9 q @1xw,3 -11 @1xw,5 @2,1 @1y7,a @b,2 q 1g 1i @a,1 @20c,5 @1u2,4 @b,2 0 @2,1 d 1i @l,1 -9 @2,1 d 1e 9 r @1j,2 -w @1o,6 \
4 @b,3 3 @b,7 9 r 1g @1y,2 @1l,2 3 @y,2 @8,2 1 @8,5 r @1i,3 -9 @1i,7 @k,2 0 @8,2 4 @8,2 p 1e d @3f,3 -1f @1xq,4 d @8,2 0 1j @1k,2 @8,2 q @1xy,b q @1xn,3 \
-12 @1xn,7 @1xy,b q @1xy,m 1e d @3l,3 -x @3l,4 e @3w,5 @5v,7 4 @3f,3 1j @35,1 -13 @3f,2 1j @3f,2 @1c,3 @3z,2 @8,2 @3f,2 c r @21z,5 @1w,7 @3z,2 @2j1,4 d 6 \
p 1k 9 q 1l 1h -5ndmz -3r @1wt,3 -5ndu4 @1x4,5 @b,1 1 @2,1 @b,3 -9 @2,1 d q @1wt,3 @17p,3 @1wt,5 @b,2 @l,1 @152,3 @b,5 9 q @1wt,3 @17p,3 @1zr,7 -5ne19 \
@1x4,8 q @2g9,e @1zr,a r @2c,3 -w @2,1 d @2c,5 @b,3 0 @b,7 r @2c,3 -9 @c,2 1i @c,2 @2n,6 @b,5 @n,2 9 r @2c,3 -1f @2,1 c 1h -5ne8e -8 @2,1 @2n,5 @2,1 d \
@b,2 -9 @2,1 d r 1m 1i @a,1 @1x3,3 @1zr,7 @b,1 0 @n,2 1i @n,2 @b,2 p 1k @4o,3 @1wt,2 -1f @1x4,i q @1x4,n q @1x4,g @1zr,6 q @1zr,l d 1k @4o,3 @2c,2 @1d0,3 \
@2n,7 @7y,3 d 1j @4z,4 r @2n,j @8w,2 d @4o,3 @2c,2 -1h @2c,7 @2n,b r @2n,e @1zr,8 1d 6 s 1e 9 t @c3,2 -2s @c8,7 @b,3 @cj,8 9 t @bo,2 -12 @c7,2 @5,2 d @5,2 \
@b,3 @cg,2 @b,6 1e 9 u @v,2 -k @du,7 @b,3 @hq,2 5 @1b,6 u @v,2 -13 @10,4 e @5,2 @b,3 @1b,7 5 s 1e d @2c,3 -14 @2c,6 5 @2n,a 5 d @2c,3 -14 @1c,7 @2n,8 @b,3 \
1e d @2c,3 -l @2n,a @1b,2 5 -5ncug d d @29,3 -z @2k,f @b,3 6 s 1k 9 t @cy,3 -3j @d9,8 @7x,2 @8,2 4 @2,1 c t @cv,3 -8 @g5,2 @cv,2 -8 @c,2 @b,3 @8i,3 @d6,6 \
t @cv,3 -1g @cv,7 @d6,5 @dh,6 t @cv,3 -8 @c,2 @cv,2 @dt,4 @b,2 @dt,3 @d6,3 @y,2 1k 9 u @29,2 -x @29,4 @2h,4 @7,2 @e,3 4 @20,2 @e,8 9 u @1u,3 -14 @25,c \
@b,6 u @fb,4 @1u,7 @25,b s 1k d t @cd,3 -1h @cd,5 @1v,5 @8,2 @23,3 t 1l 19 @hw,2 @cl,8 @k,2 19 @k,2 @8,1 e d t 1m 1j @1i,1 -1i @c7,3 @gv,4 @b,3 @1v,3 @b,3 \
@1v,2 t @ci,5 e @ci,7 @ht,2 @b,7 1k d @49,3 -y @1l,2 @5,2 e @4k,6 @b,4 f @5,2 @3u,3 @1o,2 -15 @1o,6 e @b,3 @j5,2 e @b,2 -a @b,2 u @1o,3 @4h,3 19 @2m,5 \
@2l,2 @8,2 4 @k,2 o 1d i p 1e j @sm,3 -3y @sm,4 e @5,2 @b,3 @2cr,7 5 j q @20s,7 @394,4 @8,4 @sr,3 @sq,2 @1ym,7 1e j r @1zg,6 @by,2 @5,2 @b,3 @1h,5 @b,3 j \
r @v,2 -14 @234,2 @20r,5 @b,3 5 @1b,7 p 1e k @2i,3 -14 @2t,8 @20s,3 i k @26,3 -10 @v,7 q -7d68a 5 @2,1 i 1e k @20,3 -i @249,4 @2b,4 @z,3 j k @1u,3 -11 \
@z,6 5 r @x,1 4 @z,2 i p 1k j q @1yn,3 -3g @1yy,i q @21l,5 e @1yy,6 @m,2 @8,2 @9d,3 j q @1yk,3 @lv,3 @1yv,g q @1yv,g e @b,5 1k j r @29,3 -y @2k,8 @2dz,2 \
@8,2 @1x,2 @of,3 @2g,2 @8,2 @5,2 e @5,2 j r @1x,3 -14 @28,a @ng,3 @b,5 r @1x,3 @bl,3 @28,g p 1k k q @1k,2 -1h @1p,7 q @1z8,2 4 @1z8,2 @1zd,6 q @1z2,3 -15 \
@1z2,7 1m @1c,2 @8,2 4 @8,2 q @1z5,2 -9 -7d77y @1za,4 @5,2 1k k @39,3 @20x,2 @1k,6 r -7d6mk 5 @2,1 i k r @13,2 -11 @12,2 @5,2 f @5,2 r @10,2 4 @10,1 5 \
-7d70u e 1d i s 1e j @ns,3 -2g @ms,7 t @au,6 @b,3 5 j @ns,3 -15 @8p,3 @o3,6 @au,9 1e j @o3,6 @ns,1 e u @3,1 9 @2,1 i j @nm,3 -11 @q1,2 @nx,a @b,5 @qh,3 k \
@23,3 -16 @bw,6 5 t @ax,5 @1x,3 @ax,8 t @ax,3 j 1e k @1u,2 -i @2,1 j u @r,1 9 @t,3 u @o,2 -12 @t,2 -5nd8q f u @o,1 9 @q,2 i s 1k j t @55,2 -3l @8s,5 @ka,3 \
@7,2 @e,3 @b,2 @26l,3 @8x,4 t @8m,3 @6x,3 @8m,4 e @b5,5 e @b,2 -a @b,2 t @61,2 @h,2 @66,3 e @5,1 5 1k j @jv,3 -m @jv,7 u @1n,6 @kh,3 5 j u @v,2 -16 @19,2 \
@89,3 @jg,2 0 @jd,1 5 @e,3 @b,2 @7k,6 s 1k k @2r,3 -16 @2r,7 t @8f,3 j k @29,3 -12 @v,7 t @8a,1 @8c,2 j 1k k @23,3 -i @9e,4 f @14,2 u @x,1 4 @z,3 @1u,3 \
@z,7 5 u @x,1 4 @2,1 k 2 12 @5ze,4 13 x @4ce,3 -8f -7bq2q @417,3 @4ai,2 9 a 14 -7bpvk 0 @b,3 @5,1 8 @5,1 9 15 x @4ce,2 -y @2,1 h @5,2 9 @2,1 g x @4c8,2 -x \
@4c8,2 @5,2 9 @2,1 h 13 x @4bt,3 -y @4bt,7 @b,3 @1b,2 @b,5 @1b,3 c @1b,2 @42i,2 @5,2 8 @2,1 i x c @14,1 -z @16,2 @5,2 @1b,3 7 13 y a -7bpvm -1f @2,1 h \
@5,2 8 @2,1 i 15 y @s,1 -q @2,1 q y @m,1 -i @2,1 q 13 y c @g,1 -h -7d4g2 h @5,2 9 @s,2 @n,8 -h @n,2 w f 13 x @475,3 -1x @456,7 @b,3 -1 @1vm,8 x @475,2 -z \
@2o,2 @5,2 9 @5,2 x @46z,2 -z @450,2 g @2o,2 @1va,3 x @46h,3 -z @10,7 @b,3 @1b,3 @2e,1 @18,3 @46e,2 -q @13,2 @5,2 @18,2 i x @468,2 -10 @18,2 @5,2 @18,2 i \
f 13 y g @t,1 -1i @2,1 i g @39,2 @5,2 15 y @s,1 -r @39,1 r @3w,4 r 13 y h @g,1 -i @i,2 @5,2 8 @2,1 j @n,4 @2,1 r y @19,1 @n,3 5 z 7 13 10 @17,1 -2z @2,1 r \
15 10 @15,1 -9 @4g,2 10 @4g,4 @h,3 -i @h,7 r @h,2 @11,3 7 13 11 @g,1 -10 -92xfm r 15 -92y10 -9 -92yfa 9 @b,3 9 @b,6 a z f 13 10 @25,1 -1a @16,c s @h,3 -j \
@2,1 @h,6 t @h,2 -j @h,2 f @1c,3 -12 @1c,1 s @1c,5 @1n,5 @b,6 v 5 1d w 7 1e x @37w,2 -78 @2,1 h @5,2 8 @5,2 x @37q,2 -y @2,1 h @5,2 8 @5,2 1e x @37k,2 -g \
@i,2 @5,2 @n,2 i x @37b,2 -z @i,2 @5,2 9 @5,2 7 1e y @g,1 -y @2,1 q y @a,1 -i @2,1 q @b,3 0 @2,1 r @b,4 r w 7 1k x @338,2 -2x @338,2 @5,2 8 @2,1 i x \
@332,2 -z @332,2 @5,2 8 @2,1 i 1k x @32w,2 -h @n,2 @5,2 9 @5,2 x c @n,4 @5,2 9 @n,2 7 1k y @g,1 -z @2,1 r y @a,1 -i @2,1 q @b,3 0 @b,6 r 1d w f 1e x g \
@2c,1 -1y @2yl,2 @5,2 9 @3c,3 g @2i,1 -10 @2,1 i @5,2 @3c,3 1e x @2z8,2 -h @yg,2 h @n,2 @5,2 x h @lm,1 -10 @2,1 h h @n,3 j f @3o,3 -10 @3o,4 -j @3o,2 1e y \
@r,1 1 @3z,8 f 1k x g @2c,1 -30 @37,2 @5,2 @3c,2 i x g @2i,1 -10 @37,2 @5,2 @3c,2 h 1k x h @3z,3 i @5,2 @n,4 h @n,4 @5,2 @3z,3 f @3o,3 -10 @3o,7 @3z,5 s \
@b,2 -j @2,1 s 5 1d z 7 1e 10 @2c,1 -30 @2e,2 10 @2e,4 @b,3 @6o,3 @b,5 7 1e -92ytk -i -91kne 9 @5,2 s -92z7u 9 z 7 1k 10 @1c,1 -2b -7adho s 10 -7advy -j \
@2,1 r @b,3 @1p,3 10 @1p,2 @b,1 s 7 1k -91l1o -i -91lfy 9 1k -92zm4 s @5,2 1d z f @1o,3 -1a @2,1 s @1o,2 @4o,2 s @1z,5 @b,5 t f @1u,2 -j @1u,1 a @1z,4 a z \
f @1o,3 -2e @1o,5 @3d,2 @1z,5 t @b,4 t f @1u,2 -j -9300e 9 -92zm6 u 12 @61t,4 13 x @2eh,3 -56 @hv,7 q @df,1 0 @gs,3 x @2eb,2 @g6,2 i @hr,2 x @2e2,2 -i \
@hk,2 @ho,2 13 x @2dq,3 -i @z,6 a r @x,1 -1 @z,4 @2dk,2 @z,2 j @z,3 @2db,2 -j @28z,2 @z,2 p 13 y @1o,2 -11 @p,2 @5,2 @il,7 @2,1 s @hy,2 @q,2 s 13 y @1c,2 \
@fs,2 j @k5,3 @k,2 -9 @2,1 t @k,5 w s 13 x @2be,3 -22 @2fz,5 @2a0,2 t @29,3 j 15 x @2be,2 -s @29,5 @2b8,2 @38,4 a 13 x u -7ej0i -j @2,1 j @5,2 9 @5,2 15 x \
-7ejlw -s @2,1 s x -7ek06 @p,2 s @29,3 @1c,2 -13 @29,e t 13 y @10,1 -k @h,1 t @h,5 u @h,2 -k @2,1 u o z p @j4,3 -39 @2,1 s 15 10 @11,4 10 @k,2 @j4,1 t \
@jl,5 s 15 @g,2 @2k,2 p 13 11 @a,1 -a @j4,1 t @jf,6 -94c02 9 -94cli k z @kf,4 -14 @2,1 u @u,2 -a @u,1 b @b,3 @5g,2 @b,3 @15,3 s @u,2 -b @u,1 l @5,2 k @5,1 \
m v o 1d w p 1e x @1e2,2 -7k @fh,2 @5,2 @fm,4 @1dw,2 @fm,2 i @5,2 @11f,2 i 1e x @1dq,2 -i @120,2 @m,2 x @1dh,2 -j @11u,2 @j,2 p @fs,3 -j @2,1 s y @a,1 \
@d3,2 s @b,3 0 @2,1 t @b,2 -k @2,1 t w p 1k x q @y2,1 -35 @y4,2 q @fg,2 @17n,2 x q @ay,1 -11 @xy,1 i @5,2 @fg,2 j 1k x @185,2 -i @n,2 @5,2 @n,2 j x r @l,1 \
-12 @zk,2 @5,2 9 @5,2 p @fs,3 -11 @fs,7 1k y @r,1 1 @2,1 t y @l,1 -k @cf,2 1d w s 1e x @15z,2 -23 @36,5 @15q,2 @36,5 1e x @15n,2 1 @h,3 a x @15h,2 @2y,2 k \
@h,2 @3c,4 @3n,2 @3c,5 u @3n,5 u @b,5 w s 1k x @12q,2 -3a @2v,2 @2,1 a x @12h,2 -k @2s,2 @2,1 a 1k x @128,2 @2j,2 @h,4 @11z,2 @h,2 k @3d,2 @30,4 -j @30,5 \
@2,1 u @3b,5 u @b,2 -l @2,1 @75,3 z p @h4,3 -3b @2,1 t @h4,2 -k @2,1 u 1e @2c,2 @8,2 @mn,2 u p -92ytm -k @2,1 15 z p @gv,3 -28 @gv,4 @4g,2 u 1k @h5,2 @5,1 \
a p @gv,1 a @2,1 15 1d z s @13,2 -14 @4e,3 @5,1 v @5,1 b s -94de2 a @2,1 16 z s 1k @27,1 -2c @u,2 @5,2 w @3d,2 s @x,1 b -94e6m 17"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block104
