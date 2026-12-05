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

/-! Deterministic central-range partition subtree with 2845 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block075
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (11 / 32), (642857142857 / 1000000000000)], ![(2653 / 3200), (3 / 8), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨8703, "1k 2 49tc17q3 6dp3394w 0 805 9vk 1 n 1s 2 8dh6b0qn cre66i9s 0 ftn jr4 1 19 3k 2 22llutuh 36ujjmkg 0 19b 1kw 1 2h 74 2 44fizqcr @r,2 1qqn 270g 1 \
4x e8 2 883d9jdb @r,1 2 1niy52t5 2jvmu3nk 1 4z e8 0 1r3x 270g 2 8bxsv629 @c,2 tx0ex9t 19xtf1ts 2 11l6p4xb 1lf9rta8 1 2j 74 1 51 e8 1 53 e8 0 vtx 13i8 0 \
1rh7 270g 0 crp fsw 2 uge49t5 @o,2 23r4xpur @1o,1 2 8e8v0y2t @x,2 8fs8gsr7 @3,2 129ettlh @x,1 2 8hblwnfl @6,2 8iuzci3z @3,1 1 1b 3k 1 2l 74 1 55 e8 1 57 \
e8 1 2n 74 1 59 e8 1 5b e8 0 38l 3y8 0 w77 @1i,2 1s7r @1i,2 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl @2i,2 1qr8d615 @2r,1 2 8mpey4sx @1f,2 8l61ia4j @3,2 uzrtmch \
@20,2 8o8sdzhb @6,2 12xmyi9n @1u,2 4ci8jyer @3l,1 2 13lv36xt @6,2 vj5iyvt @f,2 4f752p3f @3u,2 1 2 3 4 5 6 7 8 9 a b c -i2ssy 1gl -i2t03 c @5,2 -4 @5,2 \
@b,3 -5 @b,7 d a -i2t78 -b @2,1 f a -i2ted -3 -i1etx f 9 a e @j,2 -y @o,7 @b,3 -6 @b,4 -3 @z,7 e @z,2 -2 @2,1 e 8 9 f @1o,3 -11 @1z,9 -ju0cy -5 -ju0k3 c \
@5,2 -4 @5,2 d f @10,2 -ju0r8 f f @1x,1 -3 -jsmdx f 9 f @1o,3 -z @z,6 d e @u,2 -6 @z,6 d @z,3 -c @z,3 @1z,2 -ju0yd f 7 8 g a b h -i1f12 -1e -i1f87 c @5,2 \
-4 @5,2 @b,3 -5 @b,7 i a -i1ffc -b @2,1 f a -i1fmh -4 @2,1 g g a e @j,2 -z @o,4 -3 @5,2 @b,3 @z,b -c @2,1 g @z,4 f 8 g f @1o,3 -11 @1z,9 -jsml2 -5 -jsms7 \
c @5,2 -4 @5,1 d i f @10,2 -jsmzc f f @y,1 -3 -jsn6h f g f @1o,3 -y @z,7 e @z,9 c @z,3 -b @z,7 6 7 j 9 a k @4w,2 -35 @60,7 @b,3 @7z,h @2,1 f 9 a l @7z,a \
@b,3 @7z,d @z,6 j 9 f @1o,3 -12 @1z,9 @7z,g @10,2 @70,2 9 f @1o,3 @7z,8 l @7z,d @z,8 7 j g a k h -i2tli @7z,4 @5,1 @51,2 d @b,3 -6 @b,4 @7b,3 @70,5 @7z,3 \
-3 @70,2 g a l @j,2 -y -i2tsn @z,4 @5,2 @b,3 -5 @b,6 d i a -i2tzs @z,8 j g f @1o,3 -12 @1u,2 @1z,4 c k @70,6 -ju15i @70,e g f @1o,3 -z @1o,4 -3 @1z,4 \
@u,1 -6 @8t,2 @z,3 -ju1cn @z,c 5 6 m 8 9 n @dp,3 -3c @5q,7 @e0,c n @50,1 @52,3 n @dy,1 @e0,4 n @dp,3 -z @5q,7 @e0,c @z,6 @5z,1 @61,3 8 9 o @1o,3 -12 \
@1z,j o @10,3 g o @1z,5 o @1o,3 -10 @1j,2 @t,4 @1z,6 @b,6 @z,5 f o @1z,3 g m 8 g n @dp,3 -1f @4r,3 @cq,4 @e0,a c i n @50,1 @52,3 n @50,1 @61,4 n @dp,3 -z \
@eo,7 @b,3 @61,4 @z,f 8 g o @1o,3 -12 @10,7 @b,3 @10,9 o @10,4 o @10,3 g g o @1o,3 -10 @1z,j @z,a 6 m j 9 n @dp,3 -39 @4q,4 @5p,3 @e0,c @70,7 @l0,3 9 n \
@dp,3 @60,8 @e0,5 @60,7 @7z,9 g j 9 o @1o,3 -13 @1o,7 @1z,a @70,c 9 o @1o,3 -11 @2y,7 @1z,8 @z,6 @ny,2 g @z,4 f m j g n @dp,3 -1e @dp,6 d @b,3 @d1,6 \
@7z,f @dp,3 @7z,4 @dp,3 d @e0,c @z,9 g j g o @1o,3 -13 @1z,e @7z,h @1o,3 @7z,4 @z,4 @1z,9 @z,d p 4 5 7 8 q a b -i1ftn -44 @2,1 9 @5,2 7 r -i1ftm 8 -i1g0r \
c s a -i01ng -c @2,1 f -i01ul -3 q a e @g,2 -j @g,2 @5,2 -3 @5,1 b @b,3 -5 @b,6 @w,3 -i1g7w -c @2,1 f a @x,2 @2,1 f 8 q f b @k,2 -11 -i01gb @p,3 -4 @p,2 \
b r -jsndm -5 -jr90b d @5,2 -4 -jsnkr c s f @1w,2 -jr97g g -jr9el -4 q f @1w,8 @w,2 d e @r,2 -6 @r,1 @w,8 @1w,2 -jsnrw g @2t,2 -4 @z,1 g 7 j q a k @w,2 \
-1u @2m,7 @b,3 -6 @17,2 @28,5 @2x,5 g a -i1gf1 -4 @2,1 g q a l @j,2 -z @z,7 @b,3 @3w,5 @z,e j q f @1o,3 -12 @1z,9 @3w,2 @2v,2 @30,c @10,2 -jsnz1 g q f \
@1z,d @z,8 d @z,3 -d @z,4 -3 @z,2 5 m 8 q n b -jsndn -21 @2,1 9 @5,2 7 @2,1 8 s @5i,1 0 @4j,1 c q n @57,3 -j @18,4 -3 @5,2 e @l,1 -5 @8,2 8 @1g,3 n @1e,1 \
@1g,3 @t,1 -3 8 q o @16,2 -n @1b,6 9 @1b,6 o @10,2 -k @c,2 @5,2 @h,4 @z,1 @h,2 d m j q n @41,3 -1g @1u,7 @4c,a @1x,4 @4c,3 n @3b,1 @7c,3 q n @41,3 -10 \
@80,7 @4c,5 @8b,7 @z,8 @4c,2 j q o @1o,3 -12 @1o,7 k @2m,1 -6 @8,2 9 @1w,3 @w,2 @r,1 c q o @1f,3 -k @2p,7 @62,c o @1q,4 @w,1 -3 4 5 t 7 8 u -i021q -3s \
-i028v c @5,2 6 @5,1 b 8 u -jr9lq 3 -jr9sv c @5,2 5 @5,2 7 8 v -i02g0 -11 -i02n5 c @5,2 5 @5,2 8 v -jra00 3 -jra75 c @5,2 5 @5,2 t 7 j u a @17,1 -1e @2,1 \
g a @1a,1 -4 @2,1 g u a -i1gm6 -b @2,1 @b,6 j u f @l,1 -e @1l,1 g @1l,1 -4 u f @i,1 6 -jso66 g f @k,2 @b,1 g 7 j @1r,2 -1h @1w,3 a @1x,2 @2,1 g @8,1 -4 j \
@1z,a 5 t m @30,3 -1k @30,7 @3b,b m @30,3 -11 @11,7 @3b,8 6 @3b,3 m j @v,2 -1g @v,1 d u n @2j,1 5 @2t,4 @e,3 2 @e,3 @1e,3 d m @2f,3 -12 @1e,6 d @b,3 2 \
@6,2 @b,5 3 4 w 6 7 x 9 a y @14l,2 -7a @14q,3 -i47de @14q,3 @b,3 @16p,5 @b,3 @16p,3 -c @16p,4 @1eo,2 f 9 a z @u,2 @15p,4 @z,2 -i47kj c @b,3 @18n,4 @1a,3 \
@17o,5 z @10,2 @2,1 9 @12,2 -c @2,1 g x 9 f @1r,3 -13 @17r,7 y @rs,b f y @23,3 9 @qw,1 7 @17u,7 @1u,3 -10 @2o,2 @1u,5 z c -jvexe @rv,4 @5,1 @18t,5 @23,2 \
@19u,2 9 z @13,1 6 @2,1 @z,3 @16,1 -b @2,1 8 z @19,1 7 @2,1 8 7 x g a y @153,2 -1m @177,7 @b,3 @177,c @2,1 f a -i2u6x @177,2 g g a z @167,7 @z,3 @b,3 \
@z,h @2,1 g x g f @1o,3 -13 @177,7 y @r8,3 @td,2 @177,7 @y,1 -b -ju1js @177,5 g g f @1o,3 -10 @z,7 z @z,h @1z,2 -ju1qx g 6 7 10 9 a 11 @58,2 -38 @7d,1 \
@5d,4 @7i,2 @b,3 -6 @b,7 d a 11 @5d,2 -i47ro 9 @5,2 6 @7l,3 11 @7m,3 9 @5,2 7 @5i,2 9 a 12 @v,2 -18 @10,7 @b,3 @1b,a 12 @19,1 @1b,3 @5,2 6 @5,2 a 12 \
@1b,2 -i47yt 9 @5,2 @1b,3 10 9 f @2c,3 -1c @2n,9 @80,2 -jvf4j @80,4 @5,1 c d f @2n,3 @2i,2 11 @80,5 @2i,2 @80,3 11 @80,3 9 9 f @2c,3 -19 @2n,9 @1b,b \
@2n,6 -jvfbo 6 @2,1 @z,3 @1b,4 12 @1b,4 7 10 g a 11 @68,2 -1n @81,7 @b,3 -6 @8c,c g @8c,4 f g a 12 @9b,9 d @b,3 @z,2 @1gs,4 @g,2 @z,3 -b @9b,6 f 10 g f \
@1o,3 @9b,2 @p,6 11 @87,2 -5 @87,2 @12t,5 @8c,3 -c @8c,1 g @8c,4 f g f @1o,3 @9b,2 @z,5 @1z,3 @9b,3 @z,8 12 @2z,3 9 @12,1 7 @9e,5 w 6 m x 9 n @fj,3 -3g \
@fj,7 @b,3 @1gl,i g 9 n @fg,3 @19l,2 c @fg,4 d z @z,6 @b,4 d n @fm,2 @10,2 8 @5,2 7 @5,2 n @fm,2 -b @6b,2 @6f,2 x 9 o @1x,3 -14 @1aj,7 @28,5 @196,6 \
@1ht,7 @18v,4 9 o @1x,3 @1bt,4 @1x,1 @z,3 @28,5 @hz,7 o @28,4 @j1,3 @1hw,6 x g n @fg,3 -1f @56,7 @fr,c n @5c,1 @es,3 @18y,5 g n @fg,3 -10 @z,7 @fr,a d \
@z,3 @7f,3 n @6b,1 -4 @6d,2 x g o @1o,3 -13 @1z,h d i o @10,2 -jsmzc g @18y,4 f g o @1z,5 @o,3 @98,2 @1z,d @z,3 @1z,2 @1hw,7 10 9 n @es,3 -3b @4t,5 @dm,2 \
@f3,4 @7c,5 @b,2 d n @ey,2 @7c,3 @5,2 @7c,2 @z,3 @56,1 -c @7c,2 @f3,4 8 9 n @es,3 -19 @es,6 d @b,3 -7 @b,7 d n 12 @1b,2 @ey,1 8 @5,2 7 @f3,2 n @ey,2 \
@8n,2 @f3,6 10 9 o @2c,3 -1d @7r,5 @2n,7 @gf,7 o @2n,4 @hq,3 @9z,3 o @2i,2 @9z,5 9 o @29,3 -11 @29,4 @18,3 @hn,a d d o @2k,8 @1d,2 o @2f,2 @3v,3 @2k,5 m \
10 g n @fd,3 -1o @8x,7 @b,3 @89,g @em,3 g n @fd,3 -11 @o,7 @fo,5 @7k,6 @a7,7 @z,4 10 g o @1o,3 -14 @10,7 @1z,8 @10,4 @89,2 @10,2 g o @10,3 f g o @1z,j \
@98,a @1z,4 p 4 w 7 x q a y @1ci,2 -46 @1cn,7 @b,3 @1em,7 d @1em,3 -d @1em,4 -3 @2,1 f q a z @j,2 -y @o,6 c @b,3 @1jh,d @1fl,6 x q f @1o,3 -13 @1h9,7 y \
@18k,7 @18v,3 @1fl,d @1o,3 @1fl,5 @2n,3 z @1jk,h @1fl,4 7 10 q a 11 r -i2ue2 -1v @11,3 @5,1 @2p,3 @b,3 @1jk,4 @5,1 @3z,g 12 @j,2 -z -i2ul7 @o,4 @5,1 c \
@b,3 -5 @6,2 @1a,3 @5,2 @3z,b 10 q f 11 @3z,4 @1z,8 @3z,5 -ju1y2 @3z,g @1z,4 @z,4 @1z,2 d 12 @u,2 @3z,4 @5,1 -4 -ju257 @1jk,4 @z,8 w m x q n @5p,3 -22 \
@1e9,7 @b,3 @51,7 @1h9,6 f @1ga,2 @51,3 q n @5p,3 @1h9,8 @b,3 @6z,9 @1h9,7 @z,3 x q o @1o,3 -14 @1o,7 @1z,c @1gj,5 o @1i9,4 q o @1z,5 @1o,6 @1z,5 @7z,7 \
@z,7 @1z,3 m 10 q n @5p,3 -1w @5p,4 @1p,3 @b,3 @3z,d @1k9,5 h q n @5p,3 -11 @5p,5 @5,2 @60,9 @z,c @7z,3 o @1o,3 @3z,8 @1z,c @30,a q o @1z,d @z,5 @1z,5 \
@z,a 4 w t 7 x @1jy,3 -49 @2,1 f a -i1gtb -3 @2,1 @1k9,8 @9,1 -4 @b,2 x @1k1,3 -e @1k1,3 @n,2 -jsodb g @b,3 -b @b,4 -4 @b,2 7 x @1k7,3 -1h @1k7,2 a \
@1k8,2 @2,1 g v a -i1h0g -a @2,1 @b,6 x v f @l,1 -e -jra00 g -jra75 -4 v f @i,1 6 -jsokg @8,3 t 7 10 @26,3 -1f @26,7 @b,3 -a @b,7 10 @2h,8 @26,3 @b,3 -a \
@2h,8 10 @26,3 -1i @26,3 -i1h7l -3 @2,1 @2h,4 -b @b,7 10 @29,3 -e @29,2 f @a,1 -4 @2c,1 g @b,3 -a @b,5 -jsorl h w t m x @1ly,3 -24 @2,1 h @1n,1 -4 @8,3 5 \
@1y,2 n @9,1 @4q,3 x u @9,1 -e @1nn,3 @5,1 6 @b,1 c m x @1m9,4 d v @1d,1 @1ly,3 @b,3 @1m9,8 t m 10 @1c,3 -1h @1c,7 @b,3 @62,3 @b,5 10 @1n,3 @1i,2 u o \
@1o,2 @h,2 @2c,2 m 10 @1l,2 -12 @2v,1 d v n @1r,2 @2,1 h @8,1 -4 @e,3 @1t,4 @d,2 @j,2 2 3 13 5 6 14 8 9 15 @2lh,3 -7s @15w,7 @b,3 @2et,9 15 @u0,2 -jsm6s \
f 15 @2ls,3 g 9 15 @2lh,3 @2dt,8 @b,3 @1n0,9 @z,3 @176,2 @z,5 8 9 16 @1o,3 @15y,5 @2nr,8 @1z,7 16 @1x,1 @1z,3 16 @y,1 -2 @2nr,3 16 @1z,8 @2nr,b @1z,4 16 \
@1z,4 @z,2 @1z,3 14 8 g 15 @2nr,5 @2ls,9 @31r,9 15 -jsmzc @13w,3 15 @13w,5 15 @2ls,l @z,c 8 g 16 @1o,3 @2fs,2 @2pq,b @b,3 @5,3 i 16 @2et,3 g @x,1 -4 g 16 \
@1l,3 -l @w,7 @33n,5 @w,c 16 @x,2 @15s,3 14 j 9 15 @2le,3 @15s,4 @4y,4 @b,3 @1bv,9 @6x,4 g 15 @1e3,5 15 @2lp,5 @7l,6 @2no,c @z,a j 9 16 @1o,3 @1du,8 \
@1z,a @6x,4 @2mp,3 16 @1z,5 16 @1o,3 @2wm,2 @o,6 @1z,c @7w,4 @z,6 14 j g 15 @2le,3 @7w,8 @2lp,a @6x,b g g 15 @2le,3 -11 @2le,4 @5p,3 @2lp,a @z,c j g 16 \
@1o,3 -14 @1o,7 @2no,c @70,7 @1z,4 16 l @2wm,4 @1o,6 @b,3 @1z,9 @z,2 @1z,3 @z,5 5 6 17 8 9 18 b c -ll7wy -3i -ljtjn d @5,2 -4 -ll843 c @b,3 -5 @b,4 -5 \
@b,1 d d 18 -ljtqs -b @2,1 g 18 -ljtxx -3 @2,1 g 9 18 e @j,2 -12 @j,2 @o,5 @b,3 -6 @6,1 @5,3 @z,5 -ll8b8 -b @2,1 @z,6 8 9 19 @1o,3 -15 @1z,6 d @b,3 -6 \
@1z,5 @5,1 e d 19 @1z,3 f 19 @y,1 -2 @1z,3 19 @1j,3 -13 @1z,4 @z,3 @1z,5 @2a,5 @z,3 @1x,1 -c @1z,2 @z,5 17 8 g 18 b -lju53 -1g h -lju52 8 -ljuc7 d @8,2 \
-5 @2,1 8 i -ljujc 2 -ljuqh c g 18 e @i,2 -l @i,2 @5,2 -5 @5,2 e @n,2 @v,5 @q,2 -b @q,1 d 8 g 19 @13,2 -o @13,2 @5,2 8 @18,6 d g 19 @x,2 -m @c,2 @5,2 \
@h,8 6 17 j 9 18 k @2x,2 -2y @5c,7 @b,3 @3d,5 @3o,3 @5c,7 -ll8id -3 @2,1 @6b,3 l @4c,4 @60,6 @b,3 @z,j j 9 19 @1o,3 -15 @51,7 @1z,8 @5c,a @y,1 @6b,5 \
@1z,5 @o,6 @1z,8 @z,c @1z,2 17 j g 18 k @5e,2 -1g @5r,7 @b,3 @6,3 @5,4 e @4v,2 -c @5c,3 18 l @d,2 -m @i,3 -ll8pi -4 @5,2 @b,3 -6 @t,4 @b,3 i 18 @u,2 @2,1 \
g @w,1 -3 j g 19 k @6q,2 @76,4 e @8,2 -6 @2,1 9 @1h,2 1 @l,1 e g 19 @16,3 -n @16,7 l @n,6 @6z,3 p 13 5 14 8 q 15 @2rz,2 -3s @2s4,3 -jr8t7 @2s4,9 15 \
@2s4,b @h,3 d 8 q 16 @u,2 @2t3,4 @z,8 d q 16 @u,2 -l @z,9 1 @1g,2 14 j q 15 @2qt,2 -1h @e,2 @5,2 @2tm,5 @j,3 q 15 l @1z,2 @2v3,5 @8,2 -5 @k,4 0 -jsnz1 d \
j q 16 @x,2 @22,2 8 @5,2 8 @2,2 @12,4 @22,3 @u,2 @22,3 @5,2 @1j,6 @z,2 5 17 8 q 18 -ljuxn -1n @2,1 g @2g,2 a @v,3 @b,2 -l @b,3 -ljvbw 9 @3q,4 19 @a,1 -n \
@c,4 @n,4 @b,2 -m @2,1 h @b,3 -ljvj1 d 17 j q 18 k @c,1 -1j @2,1 9 @2,1 7 @g,5 q 18 l @1f,3 8 @2,2 @e,5 j @16,3 -o @1h,5 @q,3 @1h,a 13 5 t 14 @2qp,3 -3v \
@2qp,6 d @2r0,a d 14 @2qp,3 @2pm,8 8 -jra01 3 @2,1 i t 14 @2qg,3 -15 @2qg,6 c @b,3 @15,2 @b,5 d 14 @2qg,3 -13 @147,7 @2qr,b 5 t 17 @26,3 -1m @2h,8 -jr9lr \
3 @2,1 i 17 @20,2 -q @20,2 @5,2 g @25,3 17 @1u,3 -16 @1u,3 -ljvq6 @t,3 j -ljvq7 3 @2,1 i 17 j @t,4 @5,2 @t,3 3 13 w 6 14 x 9 15 @27z,3 -7a @2ai,c @vg,h 9 \
15 @27z,3 @ug,8 @28a,7 @z,f x 9 16 @1o,3 -15 @10,7 @1z,c @vg,a 9 16 @1z,l e @14b,7 @3n1,4 14 x g 15 @2a6,5 @1yo,6 @b,3 @11g,4 @b,4 @vg,3 @3h5,3 @wf,7 \
@27w,3 @1yz,8 @287,c 15 @1yz,4 @z,5 x g 16 @1o,3 -15 @3ks,6 @2a6,5 @b,7 @vg,5 h @13f,4 h g 16 @1o,3 -12 @2y,6 e @1z,8 @b,3 i 16 @1z,4 @wf,5 6 14 10 9 15 \
@278,3 -3e @2ez,6 @27j,9 @51,4 @o,2 @12g,3 @2fa,3 @82,7 @272,3 -12 -jvf4j e @27d,h @o,2 @2b8,4 @27d,5 @15,2 @28k,2 g 10 9 16 @1x,3 -16 @1s,2 @2hi,5 11 \
@79,6 @2jq,5 @88,c @1u,3 -13 @25,b @1a,5 @25,3 @14n,b 10 g 15 @26w,3 -1g @277,f @79,a @268,3 h g 15 @26w,3 @69,5 @296,d e @z,a g 10 g 16 @1o,3 -15 @1z,j \
@79,2 @296,3 16 @2b5,5 16 @1z,8 @1o,3 @1z,c @88,6 @x,1 -2 @2qq,4 17 x 9 18 y @uy,2 -3m @xd,7 @b,3 @yc,l z @yc,a @b,3 @14n,f @z,4 x 9 19 @1o,3 @yc,8 @1z,8 \
@xd,6 @10,3 @xd,2 @1z,4 19 @1z,5 @2n,6 @1z,5 @z,g h 17 x g 18 y @xe,2 -1h @wk,2 @5,2 @y6,3 @b,3 @xj,2 @b,6 @xj,3 -b @xj,4 g 18 z @g,2 -m -ll8wn @yf,3 -5 \
@5,1 e @b,3 -6 @b,4 -4 @5,2 @yf,5 h @w,2 x g 19 @1i,3 -q @1i,6 e y -ll8pj -6 @2,1 @14u,5 @yi,3 @19,3 -n @19,7 z @n,3 @yi,6 6 17 10 9 18 11 @3r,2 -30 \
@3w,3 -lmmhe @3w,3 @b,3 -7 @66,3 @b,3 @66,9 @12j,3 9 18 12 @j,2 @56,4 @o,2 -lmmoj e @b,3 @56,4 @b,4 @75,b 10 9 19 @1o,3 -16 @7u,7 @b,3 @85,9 @66,7 @1z,4 \
19 @1o,3 -14 @2n,6 @1z,4 @2y,7 @75,9 @15h,4 10 g 18 11 @75,3 @64,2 @69,4 @d6,3 @69,3 @b,5 e i 18 -ll93s -c @2,1 g 18 @6a,2 @2,1 h g 18 12 @j,2 -13 @5o,7 \
@b,3 @z,7 @78,3 @x,1 -b @z,3 -ll9ax -3 @2,1 h 10 g 19 @1o,3 -16 @88,7 11 @6o,5 @r,1 @1cm,5 @1c,3 @7b,2 @2b,6 12 @7y,5 @n,1 3 @1b,1 d p 13 w 14 x q 15 \
@2de,3 -3u @2dp,8 @3uy,b d q 15 @2d5,3 -l @q,7 @2lf,a d s 15 @3uy,6 x q 16 @1c,2 -o @14a,2 @5,2 @14f,2 @13y,6 q 16 z @a,1 -m @c,2 @5,2 @14f,8 14 10 q 15 \
@2c2,3 -1i @2cd,a @2fd,7 @1x,4 @41h,2 h @2dc,2 q 15 @2bz,3 @2t,4 @2ca,9 e @b,2 @11,2 e @w,8 10 q 16 @1i,3 -o @1t,8 @4g,2 @2i,6 e q 16 @19,3 -m @n,7 12 \
@53,6 e @q,2 -d @q,2 w 17 x q 18 y -ljuxn -1p @16c,2 @5,2 @161,5 2 @16f,4 z @15q,3 9 @5,2 7 @5,2 @h,2 1 @h,1 e x @167,3 -p @167,7 @17z,c 10 q 18 11 \
@17z,4 @5,2 @16,5 @1n,5 12 @1n,4 @5,2 @h,8 10 @1n,a e @19x,5 @b,6 13 w t 14 @2b7,3 -3y @14v,3 @2bn,2 -jsodb d @b,3 @170,4 @b,2 @170,3 @2b7,3 @170,8 @b,3 \
@3z5,2 @b,6 t 14 @2av,3 -1j @16,2 @2ci,4 d @b,3 2 @b,4 @1m,3 @n,2 @2ak,2 @1b,4 @5,1 6 @2ap,2 10 @18b,6 @b,2 @5,2 w t 17 x @17d,2 -1p -ljvxb @17i,4 @5,2 x \
@17i,5 x @17i,2 @x,2 j @2e,3 -ljw4h 3 @2,1 i t 17 10 @r,2 -17 @r,1 e @w,5 @b,3 2 @b,6 e @n,2 v -ljw4g -14 @10,1 e @5,2 5 -ljwbl d 10 @15,4 1a 1 2 1b \
@4ku,4 1c a -i02ub -9a @2,1 g 1d -hyoo4 8 -hyov9 c @b,3 -i @b,4 7 @b,2 8 1c f @a,1 -l -jraeb h @c,5 @b,3 -i @b,1 @y,6 7 j @10,3 -1f @2,1 h 1d -i038k @o,4 \
@1b,6 @b,1 8 -i03fp c j @1b,5 g 1d -jrask @1y,4 @b,2 -j @1m,3 @b,2 -jrazp c 5 m 8 1c n @c,1 -1l @p,2 -jrasl @8,4 -6 @8,4 8 1c @6,1 -9 @6,1 o 1c o @6,1 -7 \
@10,2 @e,2 m j @o,3 -14 @1a,7 @b,3 @1l,8 j @x,3 -m @x,4 @15,8 4 5 1e 7 8 -hyp2f -3l @2,1 i @5,2 f @5,2 7 8 -hypgp -r @2,1 h @5,2 g @2,1 i 1e 7 j 1f \
-hyp2e -13 -hyp9j c @5,2 6 @5,2 j @r,1 3 @8,2 i @8,2 7 j @p,1 -13 @r,2 @5,2 f @5,2 5 1e m @1f,2 -19 @1k,4 g -jrb6v i m @1f,2 -s @j,2 @1j,2 1e m @16,2 -m \
@f,2 j @3,1 @k,4 @13,2 @24,2 @18,3 @24,3 1b @399,4 1c a y @5c,1 -4b @2,1 9 @5,2 7 @5,2 @64,2 -1 @64,2 1c a z @6g,3 9 @5,2 @h,8 x @6a,3 @4d,3 @50,6 f @o,2 \
-j @o,2 @e,1 8 @e,5 7 10 1c a 11 @80,3 9 @5,2 @1q,a 12 @1q,2 -i1her 9 @5,2 7 @5,2 @h,4 d @z,2 f @u,2 -n @z,3 @1g,2 @2,1 9 @1i,2 -1 @1i,1 d 1c f @u,2 \
@1w,3 12 @f,1 7 @h,4 0 @1z,2 w m x @7g,3 -1n @7r,h d x @7j,3 -n @7r,a @k,2 9 @v,2 m 10 @x,3 -1h @d,7 1c n @1y,2 @19,2 @3z,2 7 @e,4 @2z,3 @1b,4 @ba,3 @c,3 \
@b,3 -k @11,6 d 4 w 1e 7 x 1f -i03mu -40 @8l,3 @5,1 6 -i03tz c x 1f -jrb6u 3 @b,3 @5,1 6 -jrbdz d 7 x @79,1 -14 1g -hypgo i -hypnt c @8,2 3 @2,1 j 1e 7 \
10 @x,2 -13 @x,2 @12,5 @b,2 @12,2 @x,1 @12,7 10 1g -i0414 -14 @10,2 @5,2 7 -i0489 c @b,2 -jrbl4 3 @b,3 @5,1 6 -jrbs9 d w 1e m x @9b,1 -1n @9d,2 @5,2 \
@9i,4 @1u,2 -s -jrbl5 j x @3,1 g @2,1 i 1e m @1o,3 -14 @1o,7 10 @r,1 3 @2,1 j m 10 @m,1 @t,3 @5,2 f @5,2 2 1b @21r,4 @es,2 -4q @5w,1 p @5,2 -7 @5,2 @b,3 \
-a @b,7 14 j @7,2 -15 @7,1 q @c,5 @b,3 @n,2 @b,3 -8 @5,2 5 17 @10,3 -1a @d,7 @1b,5 @b,5 r 17 @10,3 -17 @c,7 @1b,a r 13 5 1e 14 8 @37,1 -3q @39,2 @46,2 14 \
@43,1 -a @35,1 z @e,2 @a,2 -n @4g,2 @e,3 @c,1 -9 @e,2 5 1e 17 @a,1 -s @2,1 z 17 @c,4 @b,3 -o @b,6 10 1b @103,4 1c 15 @1s,1 -41 @a4,5 @8,2 @hv,4 9 x @3o,a \
14 10 @l,3 -16 @l,4 @t,8 @h,2 @6,1 -b @31,2 @36,5 @vu,3 @8,2 -1c @3j,7 @b,3 @o,8 17 @10,3 @4h,2 @c,6 @1b,7 -ljwir @4h,4 w 1e 14 @8j,2 -3r @43,9 @e,2 \
@84,2 @4h,2 j @5,2 @92,2 j @h,2 @88,2 10 w @49,3 -t @49,7 @4k,a 11 1 2 1h @qn,4 1i -hypuz -97 -hyq99 n @5,2 -5 @5,2 @b,3 -8 @6,1 o @5,2 -6 @5,2 7 j @7,2 \
-13 @c,7 @b,3 @n,8 5 m @10,3 -19 @d,6 p @b,3 -9 @6,2 @o,5 m @10,3 -14 @n,7 @b,3 @n,7 p 4 5 1j 7 -hyqnj -3s @2,1 y 7 -hyr1t -b @2,1 z @b,3 -l @2,1 z @b,4 \
y 5 1j m @a,1 -q @c,2 m @n,5 @b,2 -m @2,1 10 @b,5 1h @n2,4 @1l,2 -3v @21,7 @b,3 @21,2 @b,6 7 10 @2o,7 @4m,2 o @b,3 @2o,8 w m @10,3 -1b @d,7 @1b,5 @b,6 m \
@10,3 -15 @c,3 -jrbzf @c,3 @b,2 @6,1 @n,4 @b,3 q 4 w @3o,3 -3u @3z,6 10 1j 7 10 @40,3 j @2,1 g @4d,5 w @3r,3 -s @3r,6 @q,2 @42,9 10 2 1h @gt,4 @25,2 -4a \
@2h,4 -7 @6r,3 -hypv1 -8 @8,2 j @8,2 14 @6d,3 -16 @31,7 @6o,5 q @v,4 @gq,4 @x,1 -1b @2,1 j @5,2 h -jrbzh j 17 j @4,1 -h @6,2 @5,2 @b,3 13 5 1j @28,1 -36 \
@25,1 p 1j 14 @6,1 d @2g,2 @2f,2 @e,3 9 @6,1 q @5,2 d @5,2 1h @fb,4 @1n,2 -33 @4h,7 x @6,2 -a @23,3 @b,4 14 @54,3 -17 @c,4 -7 -jrcdp r @b,3 -a @6,1 @b,6 \
@ez,3 @28,1 -1d @2,1 k @5,2 @2q,4 10 @2q,3 k @5,2 @b,2 k 13 w @2l,3 -38 @2l,4 @8,3 e @2,1 11 @8,2 w 1j -jrcrz 8 @2t,3 @5,1 e -jrd69 r"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block075
