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

/-! Deterministic central-range partition subtree with 1819 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block086
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (3 / 8), (642857142857 / 1000000000000)], ![(723 / 800), (1 / 2), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5685, "24 1 7 g 0 ut zk 1 d w 2 49tc17q3 6dp3394w 0 8df 9vk 1 p 1s 2 8dh6b0qn cre66i9s 0 gk7 jr4 1 1d 3k 2 22llutuh 36ujjmkg 0 wxr 13i8 1 2p 74 2 \
44fizqcr @r,2 d4z fsw 1 5d e8 2 883d9jdb @r,1 2 1niy52t5 2jvmu3nk 1 5f e8 0 1u25 270g 2 8bxsv629 @c,2 11l6p4xb 1lf9rta8 1 2r 74 1 5h e8 1 5j e8 0 6nt 7wg \
0 1uff 270g 0 1usp @o,2 uge49t5 19xtf1ts 2 23r4xpur @1l,1 2 8fs8gsr7 @u,2 129ettlh @u,2 1f 3k 1 2t 74 1 5l e8 1 5n e8 1 2v 74 1 5p e8 1 5r e8 0 gxh jr4 0 \
xob 13i8 0 1v5z @19,2 y1l 13i8 2 1qr8d615 @26,1 2 8mpey4sx @16,2 8l61ia4j @3,2 8o8sdzhb @3,2 13lv36xt @1c,1 2 4f752p3f @2x,1 1 r 1s 1 1h 3k 1 2x 74 1 5t \
e8 1 5v e8 1 2z 74 1 1j 3k 1 31 74 1 33 74 0 8qp 9vk 0 har jr4 0 yev @1o,2 ys5 @3,2 ho1 @9,2 713 7wg 1 f w 1 t 1s 1 1l 3k 1 35 74 1 37 74 1 1n 3k 1 39 74 \
1 3b 74 1 v 1s 1 1p 3k 1 3d 74 1 3f 74 1 1r 3k 0 1 2 3 4 5 6 7 8 9 a b c d e f -lmmhe 1r6 -ll843 @5,3 -5 -lmmoj e @6,3 -7 @b,7 g d -ll8b8 -b @2,1 g \
-ll8id -2 c d h @g,2 -o @g,2 @5,2 -6 @5,1 f @b,3 -7 @b,4 @w,5 -lmmvo -b @2,1 @w,3 b c i @h,3 -s @1i,1 f @x,4 e e -lmmhf -6 @2,1 9 g @1k,1 3 @o,1 e c i \
@19,3 -p @19,7 h @n,3 8 g @1b,1 4 @n,2 a b j d e -ll8pj -11 @2,1 9 @5,2 8 @5,2 k -ll93s 2 -ll9ax e j d h @a,1 -o @c,2 @5,2 @h,8 b j i @a,1 -r @2,1 h @c,2 \
c @t,3 @b,2 -p @b,7 9 a l c d m @28,2 -37 @2d,7 @b,3 @36,3 @3x,b -lmn2t @4t,3 n @39,a @b,3 @4t,2 @47,5 f @3f,2 -b @t,1 e l c i m @3q,1 -s @4f,2 @5,2 7 \
@4k,3 @3x,2 @i,2 c i n @a,1 -p @c,2 @5,2 @h,8 a l j d m @4e,4 @5,2 @3x,7 f j d n @3m,2 -lmn9z 9 @5,2 @h,5 3 @3r,2 l @4e,5 g @43,4 f @4e,a f 8 9 o b c p e \
-ndu1f -3f @2,1 9 @5,2 8 @5,2 g -ncfv8 3 -ncg2d e c p h @a,1 -p @c,2 @5,2 @h,7 f b c q @a,1 -t @2,1 h @c,2 d @t,3 @b,2 -q @b,6 f o b j p -ncg9j -12 @2,1 \
h k -ncgns c -ncgux e @b,3 -p @b,2 -ncgnt c b j @6,1 -d @6,1 t @5,2 -b @5,1 u 9 o l c p m @19,1 -2w @1y,2 @22,2 g -ndufo c @1d,2 c p n @1p,3 @e,6 -ndumt \
f l @2e,7 @c,1 @23,3 @b,3 -r @b,5 @n,2 o l @2e,5 i @23,2 @8,3 -b @2b,3 d l @26,2 -e @26,2 @5,2 -c @5,2 r 7 8 a b s d -ljuxn -3m @2,1 h t -ljvbw b -ljvj1 \
e s d -ll9i3 -o @2,1 @b,3 c @b,2 b s i @l,1 -r @n,2 -ljvbx c s i @i,1 -a @k,2 @8,1 b a l @u,3 -18 @u,4 @15,2 f @15,7 -ll9wc @b,3 l @x,3 -s @2,1 i @x,2 s \
@14,2 -ll9wd t 8 o b s -nch23 -1e @d,1 t @5,2 -b @5,1 u @b,3 -d @b,4 -a -nchgd t o l @7,2 -1a @i,2 @n,3 @c,1 u @b,3 -d @6,2 @b,5 7 8 u a b -ljvq7 -3r \
@2,1 j @5,2 g @5,2 a b -ljw4h -q @2,1 j @2,1 h u a l @d,1 -q @f,2 @5,2 @k,2 k a l @k,5 g 8 u o @d,1 -v @2,1 10 o @a,1 -7 @2,1 10 @b,3 -r -nchun 11 @b,4 \
11 6 7 v 9 a w c d x @df,2 -7l @dv,6 f @b,3 -8 @6,2 @ct,1 -5 @ct,2 3 @da,3 d y @el,4 @ea,6 y @l,1 -7 @dg,4 @n,2 f w c i x @b,1 -t @d,2 @5,2 @dy,2 a @i,5 \
c i @u,2 -q @h,2 @5,2 8 @ef,8 w j d x @dw,1 -11 @dy,2 @2,1 7 @d8,2 d @iq,4 y @a,1 @ec,3 @2,1 8 k -lmno8 @dm,3 w j i @a,1 -t @2,1 @dy,3 @q,4 @b,2 @p,2 \
@b,6 9 a z c d 10 @31,2 -3a @31,2 -lo11v -6 10 @24,2 @5,1 @h0,7 d 11 @a,1 -p @c,2 @5,2 7 @h,6 f z c i @u,2 -u @3f,2 @5,2 @hi,7 f c i @u,2 -q @u,2 @2,1 \
@ma,3 d @e,2 a z j d @2b,1 -12 @2d,3 @30,4 @b,3 @2o,4 @b,2 -lmnvd f z @3b,7 @c,1 @3b,9 -lmno9 d v 9 o w c p x @ds,1 -34 @ej,6 @dw,3 c p @e7,9 w @eu,9 \
@n,3 @eu,5 -ndufp e o w j p -ndutz -n @2,1 @gu,3 @8,3 -b @2,1 @ez,3 w j @6,1 @er,4 @d,2 @5,1 v 9 o z @1r,3 -2z @1f,8 p -nf8lv -r @2,1 @b,3 e @b,2 z @1r,3 \
-u @1r,3 d c q @i,1 -c @k,2 @1z,3 z @1d,2 -n -ndv89 @1i,4 @5,1 v @b,3 -f @1o,2 @5,2 -c @b,2 r 7 v a w @f4,3 -3p @es,2 @en,1 b @8,3 @fx,2 @8,2 c w @f1,2 \
-e @6,1 u @5,2 -b @5,2 a z @l,3 -1a @l,4 @t,5 h @8,2 z @t,7 @fz,2 u v o w @ew,2 -1h @f1,4 @fo,2 u @b,3 -e @fc,6 v o z @7,2 -1b @c,7 @b,3 @n,2 v @5,2 -c \
@5,1 w 7 v u a w @ek,1 -3u -llaan k @5,2 @ff,4 w @eo,1 -r @2,1 k @fz,4 z @i,1 -r @k,2 @2,1 g a -llaox -6 @fh,2 v u o @fg,1 -x @fi,6 12 @b,3 -s @b,3 \
-nci8x -6 @2,1 11 5 6 12 8 9 13 b c 14 @5v,1 -84 @5x,2 -ncfv9 d @8,3 -c @8,4 b c @6,1 -e @6,1 u @5,2 -c @5,2 13 @os,3 -n @mh,4 @os,3 @b,3 @81,2 v @ms,4 v \
9 13 l @19,3 -30 @7e,5 @1h,5 @7e,2 l @1c,2 -f @1c,1 v @1h,3 @b,1 v 13 @ny,3 @1h,5 @16,3 @o9,5 @1h,6 8 9 15 b c -p51lf -36 @11,3 @5,1 -d @5,2 @b,3 @2t,2 \
@b,4 -p51zp w 15 @2t,5 @11,6 @2t,c 15 l @v,2 -33 @10,7 @b,3 -f @6,2 @1b,6 @2c,3 -o @v,1 w @t1,4 w @2n,5 @b,6 r 12 8 13 @od,3 -3s @82,7 @b,3 @82,7 @40,3 \
@7,2 -1c @c,4 @oo,8 @n,6 8 15 b -nch25 -1g @2,1 j @5,2 i @5,2 15 l @4,1 -i @2,1 k @5,2 @b,3 12 8 u 13 @94,1 -30 @82,2 @8a,1 -6 u @5,1 8 @84,1 v 8 @6,2 5 \
@6,2 @5,2 9 @5,1 w 6 12 @6x,3 w @6b,2 -71 @6b,1 @7x,4 @6g,2 @b,3 -f @6,2 @6r,6 @3o,3 @5f,4 @e5,2 @5,2 @b,3 @5f,4 @b,3 w 9 13 z @v,2 -33 @10,3 @fi,2 @5,2 \
@b,3 @1b,7 w 13 @fg,3 @5f,4 @fg,4 @fr,5 @b,4 @5,2 @6r,3 @6b,3 -3a @6g,7 @6,3 -g @6,1 x @87,3 @5,2 15 @2n,5 w j -p52dz @6g,3 @6,3 @1c,2 x -p52e1 -d 9 15 z \
@s,2 -2a @18,7 @b,3 @18,5 @b,2 x 15 z @x,2 @2k,2 x @18,4 x z @13,1 -g @2,1 k r 12 @4f,3 @6q,2 -2x @76,6 v @gi,5 @fv,6 13 @g7,3 -1d @7,2 @c,5 z @6y,1 -f \
@75,2 v 15 w @5,1 -m @7,2 @2,1 h 15 @f,2 3 @8,3 i 12 @6y,3 -2i @73,4 a @5,2 @6,3 4 @6,1 x @7p,4 y 16 4 5 17 @113,4 18 -ljwir -8t -ljwx1 t @5,2 -9 @5,1 s \
@b,3 -c @b,6 t a l @7,2 -1a @c,7 @b,3 @n,5 -a @5,1 u 8 o @10,3 -1g @d,2 -ljwit -9 b @3,1 h @2,1 k o l @4,1 -i @6,2 @5,2 i @5,2 7 8 19 a -jrb6v -35 -ljxbb \
11 -jrbl5 -9 19 a @6,1 c @8,2 -ljxpl -9 8 19 @6,1 7 @6,1 t @5,2 b @5,1 u 17 @nf,4 @1l,2 -3f @1y,7 @b,3 -d @6,2 @b,5 a z @7,2 -1b @c,4 @2w,2 u @b,3 @n,7 v \
v o w @2b,1 -1i @2d,2 @5,2 @2t,2 l o z @2t,3 @2s,2 h 7 v @2i,3 -2m @2,1 12 @2i,2 @2c,2 c @2c,2 v @6,2 5 @6,1 @5,3 @2n,2 v 5 17 @fr,3 @x,1 -3u @2,1 12 \
@5,2 2 @2,1 13 8 15 @4,1 -2 @6,2 -ncin9 2 12 @3l,3 -1l @14,2 @y,5 8 -ljxbd 7 @2,1 16 17 @90,3 @p,1 -2t @r,2 @s,3 @2,1 14 v @3,1 -3 @2,1 @h,3 @m,1 -1m \
@2,1 17 @5,2 12 @2,1 18 4 5 1a 7 8 a -jrbzh -8g @2,1 12 @5,2 3 @2,1 13 8 o @4,1 -3 @2,1 14 @5,2 2 @5,2 7 8 1b -jrcrz -2u -jrd69 s @5,2 e @5,1 t 8 -jrcs1 \
@2,2 17 1a 7 v @10,2 -2p @10,2 a -ljy3x 4 @2,1 13 v o @4,1 -3 @2,1 14 @2,1 3 7 v @x,2 -1r @x,1 u @u,1 e v @3,1 11 @2,1 19 5 1a 12 8 @k,1 -32 @2,1 16 @q,2 \
12 @d,1 -l -ljywh 2d @e,2 v @a,1 -1p @2,1 18 @2,1 15 12 @c,1 @e,2 2g 3 4 1c 6 7 1d 9 a 1e c d 1f -lo11v -gb @10r,2 @5,2 @127,4 -lo1g4 @118,4 d 1g @118,5 \
7 @e,2 e -lo1n9 e 1e c i @a,1 -u @2,1 h @11k,4 g @b,3 -r @b,3 @n,1 @b,3 a 1e @11k,3 -13 @2,1 i @11k,5 @b,3 -q @b,6 g 1e @11k,3 -u @11k,4 @8,3 -b @8,4 9 a \
1h c d @1h,1 -2y @1j,5 @26,1 g @b,3 @1u,5 @2h,2 f 1h @26,3 -v @n,8 @2h,5 -lo1g5 e a 1h @23,3 -n @13m,5 @2e,4 -lo1uf -q @2,1 @1u,3 1h j @h,1 -f @6,1 v j \
@b,1 -b @5,2 1d 9 o 1e @11h,3 -38 @11h,7 @11s,6 -nf905 @4k,3 @6,1 -g @m3,5 @b,1 v o 1e @11j,4 @ms,3 @11j,3 @b,3 -f @b,4 @m3,2 w 9 o 1h @v,2 -32 @v,2 \
@10,5 @b,3 -g @6,1 w @5,2 -d @5,2 o 1h @1b,6 -nf9ef @1b,3 @b,3 @1b,7 x r 7 1d a 1e s -lmo2j -3s @11k,3 @5,1 @11k,3 @b,3 -f @6,1 v @5,2 @12o,2 v a 1h @7,2 \
-1b -lmogt @c,4 @5,2 @b,3 @n,6 @b,2 1d o 1e @l8,2 -1j @lp,3 -ndvmj @m0,3 @b,3 -f @lo,3 @b,1 @lo,3 o 1h @7,2 @tt,4 @n,2 -ndw0t w @b,3 -g @b,1 x @n,5 7 1d \
u a 1e -llaan -3w @11y,7 @2,1 11 u a @12b,3 11 @b,5 1d @11y,3 -z @2,1 12 @m2,1 -7 @8,3 a @8,3 -6 6 7 1i 9 a 1j @8p,3 -6y @8p,7 c d -lpfmb @90,8 1j @90,6 \
@8p,2 c @5,1 -c @5,1 v a 1j @85,2 -n @8a,5 -lo28p v @b,3 -g @b,6 w 9 a 1k @1f,3 -32 @2,1 @13,2 f c @5,1 -c -lpg0l v 1k @6,2 -h @b,1 w @b,3 @5,2 a 1k \
@1e,3 @19,2 @1e,5 @b,3 -g @19,2 @5,2 -c @5,2 1i 9 o 1j @7z,2 -3c @84,7 @b,3 @8f,7 x o 1j @8a,2 -o @9a,2 @5,2 @84,3 @b,3 -h @6,2 @5,2 -d @5,2 9 o 1k c \
-ngn6b -35 @10,3 @5,1 @9q,2 w 1k @16,2 -h @16,2 @b,2 @1b,4 1k @1b,3 -nf9sp @10,3 -c @5,1 w @b,3 -g @1b,5 @g,2 r 7 1i a 1j @8n,2 -3u @93,7 @b,3 -f @b,6 \
@40,3 @7,2 -1c @7,2 s -lo2mz @c,3 @b,3 -g @b,3 @5,1 -c @5,1 x 1i o 1j @8n,2 -1m @8y,2 @93,5 @b,3 -g @6,1 @93,4 @5,2 o 1k @7,2 -1d @n,4 @c,3 1k -ndvml -g \
@2,1 l 7 1i u a -lmov3 -32 @2,1 @96,5 12 @b,3 -r @b,3 -lmp9d @b,3 1i u -ndwf3 -10 @12u,2 @5,2 @vw,2 x 1c 6 12 1d 9 13 @fm,3 -7m @11p,6 w @fx,5 @67,4 \
@11p,3 @fx,5 @11p,5 w @b,3 @4w,4 @5,1 @67,4 13 @fm,3 -36 @77,7 @b,3 -h @16,1 x @b,5 @n,2 @1b,7 @10,3 @b,3 @1b,8 1d 9 15 1e c -p6g5v -3e @11h,3 @5,1 \
@12p,2 y 1e @11n,2 -h @b,4 @11s,4 1e @11n,2 -n -p52s9 @12p,3 1e @3,1 h @11p,2 9 15 1h @m,2 -2c @r,5 -p6gk5 x 1h -p6g5x -h @2,1 k @h,2 @m,1 b @o,2 @2,1 i \
r 12 1d 13 @g4,3 -2f @11s,6 x 1e -nch25 -g @2,1 l 13 1h @66,1 -h @2,1 k 1h @11s,2 @6d,2 1d 15 @6,1 -o -p536l 13 15 @3,1 3 @5,2 12 1d @11h,2 -2j @61,3 \
@190,3 x @b,3 3 @11s,2 -nchup 9 6 12 1i 9 13 @c4,3 -6j @at,3 @4m,4 @b,3 -i @6,1 y @5,2 -e @5,2 @n,2 @4x,4 @c4,6 1j -nduu1 -h -nf9eh l 9 13 @by,3 -2c @u,3 \
@by,1 @u,3 @b,3 @15,7 z @n,2 @dk,4 y @x,1 -d 1k @3,1 g @12,2 1i 9 15 1j @4m,2 -2k @4m,1 y @4j,1 -e 1j @3,1 g @4o,3 1j @4k,1 c @4o,4 9 15 1k @d,1 -1u @f,2 \
@2,1 h 15 -p6gyh w @2,1 13 r 12 1i 13 1j @4e,1 -2g @4g,2 @2,1 h 13 @3,1 4 @2,1 @e,2 @4i,2 -3 @4i,2 @2,1 4 @al,3 @49,1 -1h @49,2 @al,2 @4k,2 z 1i -p53z5 2 \
@2,1 18 16 4 1c 17 @o0,4 @12c,2 -89 @12s,7 @b,3 @12s,3 -ljwit -a a 1h 18 -llb37 -h @12w,2 @5,2 @131,3 1h @f,1 -e -llb39 l @nr,3 @7,1 -o @12v,2 -ncin9 h o \
1h @4,1 4 @2,1 @8,2 i 7 1d @11m,2 -2o @11r,4 @130,2 v @b,3 @130,5 @b,2 w 17 @gi,4 @1j,2 -3n @1j,1 w @1g,1 -a 1j @3,1 h @1l,2 a 1k @4,1 -h @2,1 m @5,2 \
@b,2 m 1i o @1j,1 -q @2,1 13 @5,2 @1s,2 15 7 1i @1a,2 -2r @1a,2 19 -llbvr @1f,2 x @b,2 -ncjfr 3 @6,2 -ncjft c 1c 17 @a6,3 @r,1 -39 @13g,2 @2,1 3 1d @3,1 \
11 @2,1 18 @e,2 -ljxbd -1n @m,1 19 @2,1 13 @n,2 1i @d,1 -1q @f,2 @2,1 12 @8,2 @d,1 -e @2,1 1a @2,1 14 4 1c 1a @52,3 -ljy3x -7m @11q,2 @12r,4 15 1d @3,1 \
-4 @2,1 19 7 1d -jrcs1 -1s -ljywh 19 1d @3,1 @11u,2 1a 1a @3n,3 @h,1 -2u @o,2 @s,2 1i @3,1 11 @2,1 1b 7 1i @j,1 -1t @2,1 1b @p,2 1c 1a 12 @d,1 -22 @2,1 \
2f @x,2 -k @2,1 2j @b,2 -nck8d -1t @2,1 2i @b,2 -j @2,1 2l 2 3 1l 5 6 1m 8 9 1n @1q5,3 -i7 @1h6,7 @b,3 @1p5,8 1n b -ncg9l -n @2,1 j @5,2 i @9x,1 j 9 1n \
@1pt,3 -2b @1j2,7 @b,3 @1i5,3 -p51lh -e 1n l @p,1 a @aq,3 h 8 9 1o b @e,1 -1v @2,1 j @2,1 i 1o @d,1 t @2,1 12 9 1o l @a,1 -1u @e,6 u @2,1 13 r 1m 8 1n \
@fe,1 -2g @2,1 12 @5,2 2 @5,2 8 @3,1 -1 @az,1 14 1m @1oj,3 -1g @fe,2 @f8,1 8 8 @3,1 12 @2,1 16 6 1m v 9 1n @34,3 -6n @2l,7 w @1k,1 -f @1o,2 1n w @2i,5 i \
9 1n @1l5,3 -1t @30,4 z @3,1 h @2,1 k 1n @ii,3 12 v 9 1o @a,1 -1z @2,1 12 @2l,2 v @2l,2 @b,3 -1x @b,2 @8,1 w r 1m v @2o,2 -1d @2,1 13 1n @2m,1 1 @2o,2 v \
@3,1 -2 @2,1 16 1m v @2j,1 -1h @2l,2 @dj,1 13 5 6 1p 8 9 1q @10,1 -5u @12,3 v @8,3 -u @1a,4 8 9 @6,1 -x @6,1 20 9 -qxnpx -w @5,2 r 1p @17,1 -1e @2,1 2a \
1p @16,1 -b @16,1 2d 6 1p v @j,2 -60 @j,1 1z @5,2 -v @o,2 @b,3 -y @6,1 22 @5,4 24 @z,3 -1f @2,1 2c 1p @x,1 -a @2,1 2f 16 1l 5 17 1m 8 @b1,1 -7i @2,1 16 \
@bt,2 1m @bl,1 -g @b2,1 2d @e,2 @9,1 -1u @2,1 2c 1m @9,1 -f @2,1 2f 5 17 1p @a,1 -21 @2,1 2h @9,1 -h 17 -p54rp h @5,1 24 1l 5 1a 1m @a8,1 -5k @2,1 2g \
@1d0,2 1a @a4,1 n @5,1 1z 5 @6,2 j @6,1 23 @5,2 m -ncl0x 27 3 1l 1c 6 1m 1d 9 1n 1e @3o,1 -gi @j7,1 j @2,1 i @5v,2 @5j,2 12 9 1n @oq,2 -1v @jn,3 @e,3 \
@6x,2 13 1d @5y,3 -22 @3e,1 @4o,2 x @3j,2 -u @4i,3 1m 1d @4j,3 16 @2,1 12 @8,2 @4m,1 @3n,2 18 @5u,2 6 1m 1i 9 1n @17,1 -5v @2,1 @x,4 @8,2 -u @2,1 13 \
@l1,1 y 1i @16,2 -11 -qxoih @4u,3 -w @5,1 23 r @u,2 @4v,3 18 @kz,2 1m @4x,3 2e 1c 6 1p 1d @n,2 -6e @5m,4 -x @s,1 24 @b,3 @13,2 25 @5,2 -z @5,1 27 @5x,5 \
2e @z,2 6 1p @1o,3 -3z @g,1 26 @l,5 @b,3 -14 @6,1 29 @11,4 2b r -qxpb1 -1g @t,1 28 16 1l 1c @69,3 -5d @2,1 2f @69,4 2i @b,3 -1z @63,1 2i @hy,2 @k,2 @6,1 \
a @6,1 28 @5,2 i -p55k9 2d @w,2 @5v,2 -5z @60,1 22 @5,2 p @60,2 1c -nck8h g @2,1 30 1 1r 3 4 1s 6 7 1t 9 a 1u @15m,2 -no -lpg0l @15r,4 @5,2 @b,3 -h @b,7 \
a 1u @162,4 @15r,6 @b,3 -h @6,1 x @b,5 9 a 1v @v,2 -34 @10,7 @b,3 @1b,7 x a 1v j -lpgev -o @10,3 @5,1 @10,2 x @b,3 -i @b,7 1t 9 o 1u @to,2 -3h @15r,5 \
-ngnkl y @b,3 @tt,2 @b,6 o 1u @162,9 x @b,3 -h @6,2 @u4,2 9 o 1v @s,2 -2a @s,1 @x,6 @b,3 -j @6,2 @18,6 1v @18,4 y j -ngnyv @16z,2 y 1v @13,1 -i @2,1 m r \
7 1t a 1u @16c,2 -2z @16h,4 @166,3 @b,3 -h @6,2 @b,5 a 1v @7,2 -1d -lo319 @c,3 -b @5,2 @b,3 -i @6,1 y -lo2n1 -c 1t o 1u @169,2 -r -ndw0t y -nfa71 -c 1u \
@v9,1 g @5,1 m o 1v @4,1 -h @6,2 @2,1 g 7 1t @168,3 -2i @2,1 12 @167,2 u @5,1 b @5,1 x 1t @vk,2 0 -ndwtd @vp,3 a @5,1 z 6 7 1w 9 a 1x @5z,2 -7f @5z,2 c \
-lqu6r -d @5,2 @b,3 -i @b,6 y a 1x @5z,2 -n -lpgt5 @64,4 @5,2 @b,3 @6f,2 y -lpgex -d 9 a 1y @s,2 -2a @x,5 -lqul1 y @b,3 -j @13,2 -lqu6t -d a 1y @u,2 b \
@10,2 @u,1 -c 1y @3,1 f @2,1 m 1w 9 o 1x @5n,2 -2o @5s,7 1x -ngn6d -j @2,1 l o 1x -ngnyx c @2,1 l @2,1 g 9 o 1y -ni1qt -1s @2,1 l @2,1 f o @c,1 x @2,1 12 \
r 7 1w a 1x @54,2 -2f @5a,2 @54,2 1x @3,1 g @2,1 m a 1y @4,1 -g -lph7h m @2,1 g 1w o @4y,1 -6 @2,1 13 @5,2 6 @5,2 7 1w u -lo3fj -2k @4x,1 y @5,2 b -lo3tt \
y 1w u -nfazj -1 @4x,1 10 -nfazl a 1s 6 12 1t 9 13 @9s,3 -7a @13w,7 1u @2q,1 -i @2,1 k @h,2 @8c,1 c @13i,2 @13m,2 9 13 1v @d,1 -1t @37,2 @2,1 g 13 @c,1 \
@9z,2 @15,3 15 -p7uqd -23 @2,1 11 @138,2 y @2,1 12 @b,3 -1w @2,1 12 @8,1 z r @m,2 13 @2i,1 -1e @7z,1 13 @5,2 4 @2,1 14 1t @hb,1 -5 -p6hr1 19 @h,2 -ndwf5 \
-1i @2,1 19 @gq,1 11 6 12 1w 9 13 @1m,1 -5q @2,1 11 13 @4e,1 y @4g,2 9 13 @4p,1 -1v @2,1 12 @8,1 z 1w 9 @1i,1 -14 -p7vix 22 9 -p99at -v @5,1 23 r @x,2 \
@1m,2 @2,1 19 @1e,1 10 @8,2 @1c,1 -8 @3u,1 1b -p6ijl 11 16 4 1s 17 @bl,4 -llb39 -7e @11o,2 @11s,2 a -lmpnp 5 @2,1 14 1t @11q,2 -5 @11q,2 -ndx7p 5 7 1t \
@11n,2 -1o -llca1 x @5,2 d @5,1 y 1t @ii,1 2 @2,1 @15k,3 1w @x,2 -2x @x,2 @5,2 6 @2,1 15 1w @x,1 -6 @2,1 1c 7 1w -llbvt -1p -lmqg9 1c -ndy09 11 1s 17 12 \
1t @1f,1 -2a @2,1 1b @jh,1 12 12 @13,1 -d @2,1 2h @e,2 @r,1 -1u @b,1 2g @b,4 2l 4 1s 1a 7 1t @q8,1 -84 @10z,2 @jw,1 12 7 1t @10c,3 1e @2,1 13 1a 7 1w \
-llcod -1o @2,1 1e @h,1 13 7 @c,1 -i @kg,1 2k @w,2 @114,2 -2c @2,1 2l @9,1 -j @ku,2 s @qu,3 4 1z 6 7 20 9 a 21 @b9,1 -g6 @2,1 l @5,2 f @5,2 a 21 @b6,1 c \
-lquzd l @4,1 g 9 a 22 @d,1 -1r @f,2 @j,2 a @e,1 x @2,1 12 20 9 o @62,1 -26 @2,1 11 @av,2 @6f,4 @b,2 -1u @6f,2 -ni2jd z r 7 20 a @ak,1 -1f @2,1 13 @5,2 7 \
@5,2 20 -ngorh -7 @2,1 1a 7 20 @ag,2 -1i @ag,1 10 -lpi01 b 20 @6j,1 y @2,1 1c 6 7 23 9 a -ls8r9 -6y @2,1 10 @1u,2 z @1u,2 9 @8,1 -1u @5,1 21 23 9 -njgb9 \
-17 @1l,1 22 @5,2 -t @5,1 24 r 7 23 @1p,2 -lqvrx 1b -ni3bx w 7 23 @1c,1 -6 @2,1 1d -ngpk1 y 1z 6 @2u,3 @2g,1 -6n @2o,1 22 @5,2 -u @v,2 20 @8v,2 -17 @8v,1 \
25 @5,2 -w @5,1 27 r 12 @2i,1 -1g -p7wbh 2c 12 @29,1 -7 @8u,1 2g 6 12 23 @u,2 -69 @u,1 26 @1u,2 -w @5,1 27 23 @u,2 -1a -p9a3d 29 9 -panv9 -y @5,1 2b @z,5 \
2e -p7x41 -6 16 4 1z 17 7 20 -lo485 -5e @2,1 1d -nfbs5 z 7 20 @8a,1 -c @2,1 1e @8c,1 12 17 7 @e,1 -1q @e,1 2f 7 -lo50p -b -nfckp 2j @t,2 -p6jc5 -2l @ry,1 \
28 @5,2 p @s3,2 4 1z 1a 7 -lmr8t -61 @77,1 2k 7 -lldgx -h @7a,1 2o 1a -ndyst -1t -ndzld 28 @h,2 -p56ct 3 @b,1 2c -p56cx v 1r 3 1l 1s 6 1m 1t @ck,2 -go \
@e2,1 22 @5,2 -v @5,1 23 1t @un,4 25 9 -qz2ad @vu,2 27 r 1m @cq,1 -1g @uq,1 2d @wj,2 -8 @2,1 2h 6 1m @dj,3 -6d @u,1 25 @5,2 -x @4j,2 1w @u,2 -17 @vm,3 \
@5,1 @vx,2 2b @z,3 -1h @z,1 2g -qxq3l -8 1s 6 1p @1l,3 -4j @m,4 -10 @m,2 1t -qxnq1 -18 -sq9uh 1b @wd,2 x @o,1 @13z,3 1w -qz2ah -4e @2,1 1b @e,1 14 @e,2 \
2d @e,1 2i 16 1l 1s @w2,2 -5s @3z,1 27 @5,2 m @5,1 2c 1s -p54rt 6 @2,1 33 @h,2 @bd,2 -3x @3s,3 r @2,1 2v 3 1l 1z 6 1m @7d,3 -dz @2p,1 29 @5,2 -z @5,1 2b \
20 @23,2 -1b -qz32x 2d -r0gux -11 r -qz3vh @20,4 1m @74,3 -4b @l,1 2d -p99ax -10 @h,1 11 @h,2 2f @23,2 1z 6 1p @a,1 -57 @2f,1 2i -qxpb5 2k 6 -sroex -2a \
-sqbfl 5e 16 1l 1z @24,1 -3j -qxqw9 36 @2,1 2q 1l @20,1 -s @2,1 6u"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block086
