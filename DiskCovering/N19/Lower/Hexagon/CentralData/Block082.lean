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

/-! Deterministic central-range partition subtree with 3249 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block082
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (3 / 8), (642857142857 / 1000000000000)], ![(2653 / 3200), (13 / 32), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9921, String.intercalate " " [
  "1m 2 49tc17q3 6dp3394w 0 805 9vk 1 p 1s 2 8dh6b0qn cre66i9s 0 ftn jr4 1 1d 3k 2 22llutuh 36ujjmkg 0 19b 1kw 1 2p 74 2 44fizqcr @r,2 1qqn 270g 1 5d e8 \
2 883d9jdb @r,1 2 1niy52t5 2jvmu3nk 1 5f e8 0 1r3x 270g 2 8bxsv629 @c,2 tx0ex9t 19xtf1ts 2 11l6p4xb 1lf9rta8 1 2r 74 1 5h e8 1 5j e8 0 vtx 13i8 0 1rh7 \
270g 0 crp fsw 2 uge49t5 @o,2 23r4xpur @1o,1 2 8e8v0y2t @x,2 8fs8gsr7 @3,2 129ettlh @x,1 2 8hblwnfl @6,2 8iuzci3z @3,1 1 1f 3k 1 2t 74 1 5l e8 1 5n e8 1 \
2v 74 1 5p e8 1 5r e8 0 38l 3y8 0 w77 @1i,2 1s7r @1i,2 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl @2i,2 1qr8d615 @2r,1 2 8mpey4sx @1f,2 8l61ia4j @3,2 253l7373 \
@1x,2 uzrtmch @23,2 8o8sdzhb @9,2 12xmyi9n @1x,2 4ci8jyer @3o,1 2 13lv36xt @6,2 vj5iyvt @f,2 4f752p3f @9,2 8s37zm69 @4i,2 1 2 3 4 5 6 7 8 9 a b c -i47de \
1ka -i47kj d @5,2 -4 @5,1 c @b,3 -6 @b,7 d a b -i47ro -b @2,1 9 @5,2 6 @5,2 a b -i47yt -b @2,1 8 @5,2 7 @5,2 9 a e @v,2 -18 @10,7 @b,3 @1b,a e @1b,4 @5,2 \
@1b,4 e @1b,4 @5,2 @1b,2 9 8 9 f @2c,3 -1d @2n,9 -jvexe -6 -jvf4j d @5,2 -4 @5,1 c d f @2n,6 -jvfbo 7 @2,1 8 f @2n,4 9 b -jvfit 6 @2,1 9 9 f @2c,3 -19 \
@1b,6 d e @16,2 -7 @1b,6 d d f @2n,4 8 e @1b,3 @z,3 @19,1 -c @1b,2 e @19,1 7 @2,1 8 7 8 g a b h -i2tli -1n -i2tsn d h -i485y -4 @5,1 c @b,3 -6 @b,3 @5,1 \
@b,2 d i a b -i2tzs -c @2,1 9 @5,2 6 @5,2 a b -i2u6x -c @2,1 9 @2,1 7 g a e @13,2 -10 @18,6 d @b,3 @18,2 c @b,5 i a e @18,4 @5,2 7 @18,3 e @18,4 @5,2 7 \
@2,1 8 8 g f @29,3 -1c @11,3 @29,4 b h -ju15i -6 -ju1cn d @5,2 -4 @5,2 i f @2k,6 -ju1js 7 @2,1 8 f @14,1 -b -ju1qx f g f @2h,d @15,3 c h -jvfpy @15,5 \
@2h,6 @15,3 9 f @2h,6 @19,1 7 @2,1 9 6 7 j 9 a k @6b,2 -3j @6g,7 @b,3 -7 @b,7 d a k @6g,4 @5,2 7 @5,2 a k @7r,4 @5,2 6 @5,2 9 a l @7r,6 -i5lxu @10,3 @b,3 \
@1b,4 @b,4 d a l @92,4 @5,2 @ae,4 l @ae,4 @5,2 @ae,3 j 9 f @2c,3 -1e @2n,9 @93,b @2n,4 9 k @91,1 6 @93,3 @2n,4 8 k @93,3 9 9 f @2n,5 c @1b,5 l @bp,7 -5 \
@1b,4 @2n,6 @ae,5 @2i,2 @ae,3 l @1b,4 7 j g a k @6k,2 -1o -i48d3 @8v,3 -3 @5,2 @b,3 -6 @6,1 @70,4 @5,2 i a k @6p,4 @5,2 @96,2 8 a k @7v,2 @91,2 @5,2 \
@96,2 9 g a l @v,2 -19 @10,7 @b,3 @1b,2 @1m,6 i a l -i48k8 -b @2,1 9 @5,2 6 @5,2 a l @80,4 @5,2 @1b,3 j g f @2c,3 -1d @11,4 @1c,3 k @97,2 @ah,4 @9c,2 \
-jvfx3 d i f @2n,6 @9c,5 @2i,2 @1c,3 k @9c,4 g f @2c,3 -1a @2n,9 @1b,2 @16,2 @1b,7 @2i,2 -c @2n,3 @1b,2 -jvg48 9 f @2n,6 @1b,4 5 6 m 8 9 n @i4,3 -3t \
@7q,7 @if,5 c @81,6 n @ia,2 -b @6l,2 @5,2 @81,3 n b -ju0yd -b @gz,2 @5,2 @81,4 n @i4,3 -1a @1b,7 @b,3 @81,9 n @ia,2 @1b,3 @if,4 8 n @ia,2 @1b,2 @if,6 8 9 \
o @2c,3 -1d @11,7 @l2,a d d o @2n,a o @2n,4 9 @5,2 6 @2,1 9 9 o @2n,e @bz,2 @5,3 @2n,4 o @2n,9 @z,3 @19,1 -c @2n,6 9 m 8 g n @i7,3 -1o @h2,3 @i7,4 @ii,c \
n @6k,1 -c @2,1 g n @6c,1 -3 @2,1 g g n @i1,3 -11 @8p,5 @5,2 @ic,5 @b,3 -5 @5,1 e i n @i7,2 @10,2 9 @7o,2 @12,5 8 g o @1r,3 -15 @1r,7 @22,8 @13,2 d i o \
@y,1 -b @22,2 o @22,5 o @1r,3 -12 @z,7 @22,7 @31,5 @z,a 6 m j 9 n @h4,3 -3d @6r,7 @b,3 @6r,9 n @ha,2 @5g,2 8 @5,2 @5g,3 n @ha,2 @9e,3 @hf,6 n @h4,3 @6r,8 \
@b,3 @6r,9 n @ha,2 @6r,3 @hf,4 8 n @ha,2 @82,3 @hf,5 j 9 o @2c,3 -1f @11,7 @2n,8 @b,2 e d o @2n,a o @2n,4 9 @1b,2 9 o @29,3 -12 @x,7 @2k,c o @2k,5 @17,2 \
o @10,1 -2 @2,1 f m j g n @gs,3 -1f @7s,5 @fh,2 @h3,c n @gy,2 @62,2 @83,2 6 @83,2 -2 @95,4 @gj,3 -12 @gj,7 @gu,c n @gp,2 -c @gp,2 @2,1 @95,3 @12,3 j g o \
@1u,3 -16 @a8,7 @25,9 @86,5 @b7,3 @86,2 @22,4 o @22,n @z,a p 4 5 7 8 q a b r -i2ue2 -48 -i2ul7 c @5,2 -3 @5,2 @b,3 -6 @6,1 d @5,2 -4 @5,2 s a -i2usc -c \
@2,1 g a -i1gf1 -4 @2,1 g q a e @j,2 -10 @o,7 @b,3 @z,d f a -i2uzh -3 @2,1 g 8 q f @1o,3 -14 @p,7 b r -ju1y2 -6 -ju257 d @5,2 -4 @5,2 s f @y,1 -d -ju2cc \
g f @1x,1 -3 -jsnz1 g q f @1z,d @z,8 c @z,3 -c @z,3 @1z,2 -ju2jh g 7 j q a k @w,2 -1w @11,7 @b,3 @30,b -d @3z,3 @30,4 q a l @20,a @b,3 @z,j j q f @1o,3 \
@3z,8 k @30,4 c @5,2 -3 @3z,9 @30,4 q f @1z,d @4y,e h @z,2 -4 @z,2 5 m 8 q n @5p,3 -24 @r,7 @60,c n @10,1 -d -jsnrw h n @5y,1 -4 @60,3 n @5p,3 -10 @o,7 \
@60,a @z,5 @21,2 n @1z,1 @z,2 h 8 q o @1o,3 -15 @1z,b -jsnkr @10,7 o @1x,1 -c @2,1 g o @y,1 @7z,4 o @1o,3 -11 @1z,j o @1x,1 @7z,3 @z,5 m j q n @5p,3 -1x \
@q,7 @60,5 @30,9 @11,3 @30,3 @2,1 h q n @5p,3 @20,8 @60,c @z,7 @6z,3 j q o @1o,3 @3z,8 @1z,c @30,6 @10,3 h q o @1o,3 -12 @1z,h e @z,3 @5y,3 @z,4 g 4 5 t \
7 8 u a -i1gm6 -4b @2,1 g a -i1gtb -4 @2,1 g @b,3 -a @b,7 8 u f @a,1 -e -jso66 g f @c,2 -jsodb g @b,3 -a @b,6 h 7 8 v a -i1h0g -1j @2,1 h a -i1h7l -4 \
@2,1 g @b,3 -b @b,7 8 v f @a,1 -e -jsokg g f @c,2 -jsorl h @b,3 -b @b,4 -3 @b,1 g t 7 j u a -i2v6m -1w @2,1 @2n,8 @9,1 -a @b,3 -i2vdr -4 @2,1 h j u f \
@a,1 -f -ju2qm @2c,3 -3 @2n,4 @b,1 -b @b,3 @l,1 -3 -ju2xr g 7 j @2c,3 -1i @2,1 g @2c,4 h @2n,5 @b,3 -3 @2n,2 j @2c,3 -f @2c,1 h @2n,g 5 t m 8 u n @4b,1 \
-25 @4d,2 n @1z,1 @21,4 @b,2 -b @2,1 h @b,2 @4o,3 8 u o @a,1 -f @n,2 @m,2 @8,3 5 @k,2 @j,2 m 8 v n @1i,1 -12 @1k,2 @1h,1 -4 @8,3 6 @8,3 -3 8 v @6,1 2 \
@6,1 d @5,2 5 @5,2 t m j @1o,3 -1i @1o,7 u n @3y,1 @40,3 @2a,5 j @1z,5 h o @2m,5 o @n,3 @b,3 @y,3 m j @1x,3 -1k @40,2 n @26,2 @40,3 @b,2 @40,2 @b,6 j \
@26,2 -f @2b,6 e 3 4 w 6 7 x 9 a y @1h6,2 -7l @1hb,4 -5 -i5m4z d @b,3 @1s0,4 @b,4 d a y @1ez,4 @5,2 @1ix,4 y @1ix,4 @5,2 @1ix,5 z @v,2 -19 @v,2 @1im,3 \
@5,2 @b,3 -7 @b,7 d a z @1b,2 -i5mc4 9 @5,2 @1ix,4 z @1b,4 @5,2 @1b,3 x 9 f @2c,3 @1ix,4 @1jy,4 y c -jwthu @1ix,4 @5,1 @1ix,5 @2n,6 @1ix,5 @2n,6 @1tb,6 \
@2c,3 -1a @2n,9 @16,1 -6 -jwtoz @1b,3 -5 @5,1 e d f @2n,3 @3t,2 z @1ix,5 @2n,4 8 z @1ix,5 x g a y @1ix,4 @1ez,6 @b,3 -7 @1ix,9 y @1ez,4 @5,2 7 @5,2 a y \
-i48rd -c @2,1 9 @5,2 7 @5,2 g a z @1ix,9 c @b,3 @1k8,a z @1b,4 @5,2 @1b,4 z @1b,4 @5,2 @1b,3 x g f @2c,3 -1e @2n,9 @yl,1 -7 @1hm,9 @2i,2 @1k9,3 y @10t,2 \
@1hm,3 y @1hm,2 @2n,3 @1hm,2 -jvgbd 9 g f @2c,3 @1ix,8 z @1b,c @2i,2 @1b,3 z @1b,5 @2n,5 @18,1 7 6 7 10 9 a 11 @6h,2 -3c @6m,4 @a9,3 @b,3 -6 @99,9 @96,1 \
-b 11 @3,1 f @9b,2 a 11 @6j,2 -i5mj9 8 @5,2 @1s3,3 9 a 12 @7u,a @b,3 @ah,2 e @bs,7 @18,2 @2,1 g a @12,1 -3 @2,1 g 10 9 f @1x,3 -16 @10,7 11 @a5,3 @8u,4 \
-4 @5,2 d f @26,2 @bh,3 11 -jwtw4 7 @2,1 @z,3 @1rr,4 11 @1t2,6 @2b,8 @20,2 e 12 @1b,c @1a,2 @15,1 g f 12 @2c,3 9 12 -jwu39 7 @2,1 9 7 10 g a 11 @5w,2 -1p \
@61,7 @b,3 @8o,a 11 @8o,4 @5,2 @8o,4 11 @61,4 @5,2 @9z,5 12 @7c,6 -i5mqe @10,2 e @b,3 @ba,a @7b,2 12 @3,1 f @18,3 @10,1 -b @2,1 f 10 g f @23,3 -15 @2e,9 \
@8f,8 e i f @2e,5 @8e,2 f @26,2 -3 @8c,4 @3x,3 @10,2 -11 @15,7 12 @15,4 e @1d0,4 e i @23,2 @1bm,2 g f @11,2 @z,1 g w 6 m x 9 n @gy,3 -3n @1el,3 @fn,2 \
@gy,2 y @1g4,6 @h9,5 n @h4,2 @1ew,3 @h9,5 n @h4,2 @1g4,3 @5,2 @1qu,3 9 n @gy,3 @1ir,4 @6t,4 @b,3 @1g7,4 @h9,5 n @h4,2 -c @16,2 @h9,5 n @h4,2 @1b,3 @5,2 \
@ik,3 x 9 o @2c,3 @1ir,4 @2n,g o @2n,5 @1hj,4 -3 @2,1 g 9 o @23,3 @1il,4 @2e,d @1jt,4 @11,3 f @1ii,4 g m x g n @gd,3 -1g @f2,7 @b,3 @1hg,a @gj,2 @1hg,6 \
@5u,1 -2 @5w,2 g n @g4,3 @1gg,8 @b,3 @12,a @11,3 g @z,5 x g o @1r,3 -16 @22,j o @10,4 @1if,7 @1z,n @z,2 -b @z,3 @1x,1 @8u,3 6 m 10 9 n @fm,3 -3f @og,7 \
@fx,c n 11 @55,2 @fs,2 @fw,2 n @fp,2 @58,2 @1ou,2 6 9 n @fg,3 -12 @10,2 @15,5 @fr,c n @10,1 @fr,3 n @fj,1 -2 @2,1 f 10 9 o @1u,3 -16 @25,c @9n,7 o @10,3 \
@79,6 9 o @1o,3 -13 @1z,c @z,d @1z,2 @88,3 10 g n @ev,3 @88,8 @b,3 @76,b @57,3 @76,2 @57,3 g n @ep,3 @66,2 @ep,6 @f0,c @85,7 @z,2 h 10 g o @1o,3 -17 \
@1z,h e @85,7 @10,4 g o @1o,3 -13 @1z,j @z,7 @a4,3 p 4 w 7 x q a y @1ji,2 -4a @1jn,7 @b,3 @1qk,f @1jn,2 @1ml,4 z r -i48yi @1km,4 @5,1 @o,3 @b,3 @z,4 @b,4 \
@z,8 @1ml,3 x q f @1o,3 -15 @1z,9 @1lm,c @1pl,8 q f z @u,2 -11 @1z,9 @z,5 -jvgii @z,e 7 10 q a 11 @w,2 -1x -i495n @11,4 @5,2 @b,3 -6 @b,7 @30,b q a 12 \
@3z,3 @o,7 @b,3 @z,a -i49cs -c @2,1 @z,6 10 q f @1o,3 -16 @30,5 @p,1 e 11 @2v,2 -7 @30,5 -jvgpn e @1pl,8 @3z,5 @1o,3 -11 @1z,9 @u,1 -6 @u,1 @z,5 d s f \
@1z,2 -jvgws @3z,5 h w m x q n @5p,3 -27 @5p,7 @60,c @1lm,9 h q n @5p,3 @1km,8 @60,5 @1oq,3 -5 @5,2 @1qk,8 @30,3 x q o @1o,3 -16 @1lb,7 @b,3 @40,2 @10,3 \
@1ml,g @1o,3 -13 @o,7 @7z,7 @1ml,f m 10 q n @5p,3 -1z @11,3 @8p,4 @b,3 @90,9 @3z,c @5p,3 -12 @5p,6 e @b,3 -7 @6,2 @5,2 -5 @6z,3 @z,a 10 q o @1o,3 -17 \
@1o,6 @7z,3 @3z,5 @1z,5 @3z,4 @30,6 q o @1z,4 @8n,7 @1z,4 @z,4 @1z,4 @z,7 @1ti,3 4 w t 7 x @1nm,3 -4e @1nm,4 -3 @2,1 @1nx,c x @1nx,7 @1nm,4 @1nx,5 h @b,2 \
-4 @b,1 h 7 x v a -i2vkw -1j @2,1 @1nx,8 @9,1 -b @2,1 h a -i2vs1 -4 @2,1 h x v f @a,1 -g @1nx,9 @n,2 -ju34w h f @n,2 @b,2 t 7 10 @2c,3 -1y @2n,f @b,3 10 \
@2n,e -a @b,7 7 10 @2n,7 @1p,1 -3 @2c,2 @2n,5 @b,6 10 @2n,4 @2c,5 -ju3c1 @2n,a @b,2 w t m x @1oa,3 -28 @4d,2 n @1o,1 @21,4 @1ol,4 @b,3 @4o,3 x @1oa,3 \
@2o,3 o @n,3 h @b,3 -c @n,2 @b,5 m x @1ol,5 g @1oa,2 @1sa,2 h v n @1z,1 @21,2 @b,6 x @1og,2 -g @1og,2 v @e,1 @1ol,3 t m 10 @20,3 -1j @1ql,3 @1o,5 @1qw,6 \
@b,4 10 @20,3 -g @20,2 @b,2 @8,3 5 @8,4 m 10 @1u,3 -14 @3v,2 n @3t,1 -3 @46,3 @25,6 @b,4 10 @20,2 -g @6,1 @25,3 6 @5,1 d 2 3 13 5 6 14 8 9 15 @2w2,3 -88 \
@2wd,j 15 @2wd,5 @148,2 15 -ju0yd -3 @2,1 g 9 15 @2md,3 @2mt,5 @2w4,d e d 15 @2vz,2 @16m,3 @12,3 @x2,4 8 9 16 @1u,3 -16 @2nw,7 @b,3 @13,9 16 @12,3 g 16 \
@20,1 -2 @22,3 16 @j,3 -13 @o,6 @30t,9 @34,4 @z,2 @33,2 g 16 @179,3 h 14 8 g 15 @2vh,3 -1h @2wf,2 @2vh,5 @2vs,5 @b,6 i 15 @2ut,4 15 @2vs,5 15 @2vs,n @z,a \
8 g 16 @1o,3 @2om,2 @1o,5 e @b,3 -7 @b,7 i 16 @2nn,4 16 @10,3 h g 16 @j,3 -13 @1z,c @z,h 6 14 j 9 15 @2ut,3 -3h @2v4,f @85,5 @51,4 @70,2 @1ca,4 15 @2uv,8 \
@2xf,d @82,3 @z,9 j 9 16 @1o,3 @7z,8 @3h5,5 @7z,9 @70,7 @7z,3 @1o,3 @7z,7 @2wu,b @8y,8 @9y,4 14 j g 15 @2ub,3 -1g @2um,9 @34u,6 @70,6 @51,2 h @7z,7 \
@2um,4 @2xf,7 @2um,4 @b,7 @7z,b j g 16 @1o,3 @2wl,a @70,h @1e6,4 16 @1o,3 @7z,4 @1z,9 @161,4 @z,d 5 6 17 8 9 18 b c -lmmhe -3p -lmmoj e @5,2 -5 @5,1 d \
@b,3 -6 @b,7 d 18 -lmmvo -b @2,1 g 18 -ll8id -2 @2,1 g 9 18 @j,3 -13 @j,2 @o,4 e @b,3 -7 @z,6 e @z,7 -lmn2t @z,3 8 9 19 @1o,3 -17 @1z,h e d 19 -ll8b8 -c \
@2,1 h 19 @y,1 -3 @2,1 h 9 19 @j,3 -15 @o,7 @1z,c 19 @1z,4 @z,2 @1z,3 17 8 g 18 b h -ll8pi -1h -ll8wn e @5,2 -5 @5,2 @b,3 -6 @6,1 d @5,2 -4 @5,2 i 18 \
-ll93s -b @2,1 g 18 -ll9ax -3 @2,1 h g 18 @u,3 -14 @z,7 @6,3 @z,j 8 g 19 @1o,3 -17 @1z,8 -ll8pj -7 @2,1 9 i @r,1 3 @o,1 d g 19 @i,3 -n @1n,8 @n,8 e 6 17 \
j 9 18 k @3x,2 -34 @42,7 @b,3 @6c,g -3 @2,1 h 9 18 l @j,2 -14 @o,7 @b,3 @z,b -c @2,1 h @z,5 j 9 19 @1o,3 -18 @1z,j @6c,6 @8b,2 @2,1 g 9 19 @1z,n @z,a 17 \
j g 18 k @7b,a @b,3 @6c,e @4y,1 -2 g 18 l h -lmn9y -o @w,3 @5,1 @w,3 @b,3 @w,2 @b,6 @w,3 -c @2,1 h @77,2 j g 19 @1i,3 -r @1t,8 @6i,3 a @6i,2 2 @6i,2 g 19 \
l @i,2 @1k,9 @l,1 -6 -lmn9z @75,3 @n,3 p 13 5 14 8 q 15 @30t,3 -3w @30t,7 @314,5 @1bk,4 @5,2 s 15 -jsnrw @333,3 15 @314,5 15 @j,3 @1cj,8 @314,5 @1bj,7 15 \
@18k,4 @z,4 h 8 q 16 @1o,3 -16 @1z,5 @5,2 @1z,c @332,2 @u,1 d q 16 @d,3 -m @1t,d -ju1y3 -4 s @1n,1 1 @q,2 14 j q 15 @30e,3 -1j @1et,7 @30p,c @2l,4 h 15 \
@35o,4 q 15 @30e,3 @1e4,8 @30p,c @z,2 @1e4,3 @z,2 @1c4,3 j q 16 @1o,3 @1c4,2 @1z,7 @2m,1 -6 @2,1 9 @2o,4 e q 16 @1c,3 -n @1n,8 @n,6 2 @1b,1 d 5 17 8 q 18 \
b -ll9i3 -1q @2,1 9 b -ljuxn 7 @5,1 a s -ljvbw 1 -ljvj1 e q 18 e @a,1 -n @h,2 @5,2 8 @5,2 @h,5 8 q 19 @u,2 -q @d,2 @h,2 @f,2 b @w,3 19 @9,1 -o @2,1 h \
@b,5 17 j q 18 k @c,1 -1l @1l,2 @5,2 @1q,2 9 s -ll9wc 2 @1q,4 l @1q,4 @5,2 @1q,4 @h,2 -lla3h d j @1c,3 @1p,2 h @c,2 @1n,8 i @b,5 13 5 t 14 8 u -jso66 -40 \
-jsodb d @5,2 5 @5,2 @b,3 2 @6,1 e @b,5 14 @2z4,3 -13 @2wt,4 6 @5,2 @2zf,8 @b,3 t 14 j @v,2 -1j @1b,3 @17s,2 @15,2 @b,3 1 @1b,6 e 14 @2y4,3 -14 @19j,3 \
@2y4,4 @b,3 @1b,8 5 t 17 8 u -ljvq6 -1r -ljvxb e @5,2 5 @5,1 d @b,3 2 @b,6 e 17 8 v -ljw4g -14 -ljwbl e @5,2 5 @5,2 8 -ljw4h 2 @2,1 j t 17 j @p,2 -17 \
@10,2 @u,5 @b,3 @15,9 j @15,a j @15,4 3 13 w 6 14 x 9 15 @2dw,3 -7n @yl,7 @b,3 @10v,b @yw,3 @18u,5 9 15 @2dt,3 @zv,4 @2dt,4 @2e4,a @12t,9 @z,3 x 9 16 \
@1o,3 -17 @13t,7 @2g6,7 @18u,c @1z,4 16 z @11u,4 @28u,4 @1z,4 @2y,5 @b,4 @z,b 14 x g 15 @2g3,n 15 @27v,4 @10v,4 h g 15 @2dq,3 @25w,2 @2e1,g e @z,3 @25w,3 \
15 @2g0,6 16 @1o,3 @27v,2 @26l,6 @2yq,5 @b,6 i 16 @10,2 @13t,2 @19t,7 @1o,3 -14 @o,7 @2ye,5 @z,9 @2y,3 @11u,5 6 14 10 9 15 @2dk,3 -3j @2cl,7 @2g0,c @70,a \
9 15 @2dv,g @z,5 @8y,3 -jwtw4 -c @2fu,2 @z,5 10 9 16 @1o,3 -18 @2p6,7 @1z,4 @b,7 @70,a h 9 16 @1o,3 -15 @1z,6 f @b,3 -8 @6,2 @z,7 @2ht,4 @7z,6 10 g 15 \
@2dk,3 -1h @4q,7 @2v0,5 @51,7 @70,4 h @70,2 @2dv,4 15 @2dk,3 @60,8 @2dv,8 @7z,e 10 g 16 @1o,3 -18 @1z,a @8z,2 @7z,a @1z,2 16 @1z,5 16 @1z,j @b,2 f @z,5 g \
@z,2 @1z,2 h w 6 17 x 9 18 y @z4,2 -3t @18u,7 @b,3 @17u,5 @5,2 f @11j,b 9 18 z @17u,6 -lo11u @z,3 @b,3 @10j,2 f @z,8 @19t,6 @10j,2 x 9 19 @1o,3 @12i,8 \
@b,3 @11j,i h 9 19 @1z,7 @o,4 @1z,5 @z,b h @z,2 @2y,3 17 x g 18 y @zx,2 -1i -lmnh3 @102,4 @5,1 f @b,3 -7 @10d,5 @g,2 @11m,8 g 18 z @g,2 -n @w,6 e @b,3 -7 \
@17,7 i 18 -lmno8 -c @2,1 @w,3 x g 19 @1i,3 -s @1i,1 f -lmn9z -5 y @3,1 7 @11s,4 @18x,3 g 19 z @a,1 -o @c,2 @5,2 @h,2 a i @12,1 @129,2 f 6 17 10 9 18 11 \
@5s,2 -37 @5m,3 @5,1 @5m,3 @b,3 -8 @b,4 @1fq,c @17f,3 18 12 @j,2 -15 -lo18z @o,4 @5,1 @ew,3 @6,1 -7 @6,2 @b,5 d 18 -lo1g4 @z,7 h 10 9 19 @1o,3 -19 @7w,7 \
@b,3 @5x,4 @b,3 f @5x,3 @8v,3 @z,2 9 19 @1l,3 -p @1l,6 @et,3 @2v,4 -lo11v -6 d @q,1 4 @q,1 e 17 10 g 18 11 @4r,2 -11 @5d,7 11 @4b,1 -7 @4u,3 @4d,2 -lmnvd \
f g 18 12 @18t,3 @6b,7 12 @n,6 3 @n,1 e 10 g 19 @10,2 -s @5d,2 @5,2 @5z,4 @i,4 g 19 @u,2 @5z,3 @5,2 8 @h,7 p 13 w 14 x q 15 @2ih,3 -3y @2is,j @14o,8 \
@2gs,3 15 @2is,g @2kr,7 @z,4 g @14n,2 x q 16 @1l,3 -q @m,7 y @14l,7 @o,1 e q 16 @19,3 @14l,3 @17o,2 z @3,1 7 @2,1 a @k,5 14 10 q 15 @2hn,3 -1k @2go,5 \
@2hy,9 @16u,a @26,2 q 15 @2hk,3 @19h,4 @2iu,4 @2hv,8 @w,b 10 q 16 11 @25,1 -r @27,2 @5,2 @2c,2 @16u,5 @2w,3 12 -jvgij -n @2,1 9 12 @f,1 8 @5,2 @h,5 w 17 \
x q 18 y -ll9i3 -1t @15l,2 @5,2 @17b,4 -ll9wc 1 -lla3h e q 18 z @15l,4 @5,2 @15l,7 e x @15a,3 -r @15l,4 c @t,3 @178,6 @b,4 17 10 q 18 11 @c,1 -1m @17z,5 \
@161,2 @g,1 f q 18 12 @s,2 -lmo2j 9 @2,1 @e,6 10 @16,3 -s @1h,h f 13 w t 14 x @15m,2 -43 -ju2xr e @5,2 5 @5,2 @b,3 @15r,4 @b,4 14 @2fa,3 @15r,8 @b,3 \
@15r,7 e t 14 10 @v,2 -1l @1b,7 @b,3 1 @b,6 f @n,2 @2eb,2 @1b,2 d @2eg,4 e @b,3 1 @2gw,4 @b,3 w t 17 x u -llaam -1u @15m,3 @5,1 5 -llahr f x -ljvq7 1 \
-llaan j 17 x @15m,2 -q @15m,2 -ljw4h 6 x @3,1 g @16t,4 10 @r,2 -18 @r,1 @w,6 10 @u,1 @w,4 10 @m,1 -q -llaox k @5,2 g @5,2 1a 1 2 1b @4wx,4 1c a b -i1her \
-9m 1d -i1heq 9 -i1hlv d @8,2 -6 @2,1 a 1e -i038k -1 -i03fp c 1c a e @i,2 -j @i,2 @5,2 -3 @5,1 c e @l,1 -5 @2,1 9 1e a -i1ht0 -1 @2,1 h @q,1 -4 8 1c f \
@13,2 -n @g,2 b -jsoyr 7 @2,1 a 1e -jrask -1 -jrazp d 1c f @x,2 -k @1k,2 e @h,3 9 1e -jspd0 0 @h,1 c 7 j 1c a k @1m,2 -1g @1m,2 @1r,4 d @b,3 -6 @22,7 \
@1x,3 -d @1x,2 -i1i05 -4 1c a l @g,2 -k @l,7 @b,3 -5 @b,4 -4 @5,2 @w,5 g a @x,2 @2,1 h j 1c f k @2d,1 -14 @2w,2 k @2d,1 8 @2f,4 -1 -jspk5 @2w,3 l @f,1 -j \
@h,2 l @3d,5 @h,4 5 m 8 1c n b -jraeb -1p @w,2 @10,2 @3u,2 9 @3d,2 1c n @3p,2 -j @e,2 @3u,4 @4b,6 8 1c o @a,1 -n @x,1 h @t,4 d @b,3 -l @2,1 @b,6 m j 1c n \
@2g,2 -1i @11,2 @5,2 @24,6 @u,3 n @2g,2 -k @c,2 @2l,4 @5h,4 @2l,2 j @1c,3 -o @1c,3 @c,1 @1c,2 e @1n,7 @b,4 4 5 1f 7 8 1g -i03mu -42 -i03tz c @5,2 6 @5,1 \
d 8 1g -jrb6u 2 -jrbdz d @5,2 6 @5,2 7 8 1h -i0414 -15 -i0489 d @5,2 6 @5,2 8 1h -jrbl4 2 -jrbs9 d @5,2 6 @5,2 1f 7 j @16,2 -1h @16,2 1g -i1i7a @1b,3 j \
@1b,b j @1b,a j @1b,7 7 @5,1 c 5 1f m @2c,3 -1p @11,7 8 -jrb6v 2 @2,1 k m 8 -jrbl5 -s @2,1 j @5,2 f @2,1 k 1f m @1u,3 -16 @t,7 j @r,1 3 @8,2 j @8,2 m j \
@p,1 -15 @w,2 @5,2 g @w,2 1b @3j9,4 1c a y @99,2 -4i @9p,7 @b,3 @9p,j 1c a z @j,2 -10 @o,7 @b,3 @z,j x 1c f @1o,3 -15 @1z,6 d y @73,1 -6 @ad,7 1c f @1c,3 \
@cb,7 d z @n,9 7 10 1c a 11 @k,2 -1h @p,3 -i2vz6 @21,3 @b,3 @2c,4 @b,4 @dw,6 @3b,7 12 @j,2 -11 @o,4 -3 -i2w6b d @b,3 @ev,4 @z,f 10 1c f @1o,3 -16 @2o,7 \
11 @2o,6 @b3,3 1c f @1c,3 @3b,4 @1c,4 12 -ju3j7 -6 @2,1 @n,6 w m x 1c n @4d,2 -1r @c5,2 @5,2 @fc,5 @17,4 n @47,2 @cr,3 @5,2 @d8,5 @h,3 x @cg,3 -p @cg,4 a \
@t,3 @cr,7 @b,2 e m 10 1c n @2p,2 -1k @11,2 @5,2 @16,8 1c n 12 @v,2 @2j,2 @5,2 8 @5,1 @24,5 e @z,2 @1c,2 -q @2,1 i @1n,g 4 w 1f 7 x @cy,2 -45 -i1ief \
@d3,4 @5,2 x 1g -jspra @d3,4 @5,1 6 -jspyf d 7 x @cy,2 -14 @cy,1 c 1h -i1ilk 7 @d3,2 x @d3,9 @ee,3 10 @16,2 -1i @1b,7 @b,2 @1b,2 @16,2 @1b,4 e 7 10 @16,2 \
-16 -i1isp d @1b,3 @5,2 @b,2 -jsq5k @1b,4 @5,1 7 -jsqcp d w 1f m @2c,3 -1r @2c,7 x @fq,4 e @b,3 @5,2 m @2c,3 -16 @2c,7 x @ds,1 2 @eq,4 @26,3 -16 @26,7 \
@2h,6 -jsprb 7 m @23,3 -t @x,1 e @5,2 @hs,2 e 10 @12,2 -jsq5l k 2 1b @2do,4 1c 15 @ln,1 -51 @lp,2 -jrasl 9 @8,2 @5j,1 -8 @5l,2 @8,1 a 8 1c 16 @f,1 -b \
@h,3 a @8,2 @h,2 @8,4 14 j @r,3 -17 @md,4 a @lu,3 @b,2 @6n,2 @6y,3 @l1,3 j @x,3 @8x,3 @15,6 @8,2 -jspd1 a 5 17 8 1c -ljwir -1d @g,1 r @5,2 -8 @5,2 @b,3 \
-b @b,5 -ljwx1 s 17 j @7,2 -18 @7,1",
  "@c,6 @b,3 -c @6,2 @b,5 13 5 1f 14 @jv,2 -3u @2,1 j @5,2 g @k0,2 14 @k0,5 @j3,2 @k,2 @jm,2 -n @k,2 @5,2 @k,4 @g,2 -t @5p,2 @k,2 5 1f 17 @d,1 -u @2,1 10 \
17 @a,1 -9 @2,1 11 @b,3 -p -ljxbb 11 @b,5 1b @1ar,4 @41,3 -48 @az,8 @4c,4 @az,6 x @44,3 @bm,3 @44,2 @4c,7 b 14 10 @u,3 -18 @i,5 @6g,5 @i,2 @h,2 @r,2 -d \
@h,5 @g,2 @5,1 s w 17 x @45,2 -1f @4a,4 -9 @5,2 @b,3 @4l,2 t @b,4 @10r,3 @7,2 -19 @4x,6 t @b,3 -d @n,7 13 w 1f 14 x @3t,1 -3w @9h,1 k @5,2 @4o,2 j 14 \
@ad,2 @58,2 @4o,3 @k,2 10 @i,1 -o @k,2 @5,2 h @5,2 @b,2 @58,5 h w 1f 17 @4v,1 -w @4x,7 @b,3 @58,4 -ljxpl -8 @2,1 11 1 2 1i @12e,4 1j a -hypuz -9j @2,1 h \
-hyq99 @8,3 -i04ff -6 @2,1 @8,3 8 1j -jrbzf -a @6,1 p @5,2 -6 @5,1 q 7 j @l,3 -15 @l,2 -i04tp @t,6 i @8,2 j @t,8 -jrcdp q 5 m @16,3 -1d @16,7 @1h,4 @j,2 \
@o,5 m @10,3 -16 @c,4 -7 @5,2 @1b,4 @6,1 r @b,4 r 4 5 1k 7 8 -hyqnj -3x @2,1 k @2,1 f 7 -hyr1t -a @2,1 z 1k 7 j @a,1 -l @e,2 @5,2 g @2,1 j 7 j @g,1 -u \
@2,1 k @2,1 g 5 1k m @d,1 -t @2,1 10 m @a,1 -b @2,1 11 1k m -jrcrz -m @2,1 @b,6 1i @u5,4 @3m,3 -41 @3u,7 -5 @8,2 1l -i04to 8 -i050t d x 1j f @a,1 -n @2k,1 \
h @2k,1 9 @8,3 -6 @8,4 7 10 @u,3 -16 @4o,2 @u,5 @b,3 -j @b,7 @n,2 @x,2 -o @x,1 i @15,5 -7 @8,4 w m x @45,2 -1f @4x,6 r @b,3 -b @4l,7 m 10 @7,2 -17 @c,7 \
@b,3 @n,5 @y,3 4 w 1k 7 x @48,1 -3z -i057z k @5,2 f @44,1 l 7 x @43,1 -v @4u,4 1k 7 10 @i,1 -l @k,2 10 @i,1 g @2,1 k 7 10 @5e,2 -i05m9 k -jrd69 g w @53,3 \
-u @53,4 -a @c,1 @5e,6 11 m @9,1 -b @2,1 12 2 1i @kn,4 @24,2 -4l @7s,6 r @8f,5 @2v,6 14 @84,3 -18 @c,7 @8f,b @jt,3 -jrbzh -1e @2,1 k @5,2 h @5,2 17 j @4,1 \
-h @6,2 @5,2 @b,3 13 5 1k 14 @2c,1 -39 @2e,2 @2d,2 @8,3 e @8,3 -a 5 1k @6,1 7 @6,1 r @5,2 e @5,1 s 1i @i5,4 @1q,2 -39 @1v,6 s @60,5 s @5,2 -8 @5,2 14 \
@5p,3 @2t,7 s @60,5 @n,3 @b,3 @he,3 @2b,1 -1h @2,1 l @5,2 @2i,2 l 17 10 @2t,4 @5,2 i @b,2 13 w @2l,3 -3c @2l,4 @2t,5 12 @8,2 w @2t,4 s @2t,4 t"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block082
