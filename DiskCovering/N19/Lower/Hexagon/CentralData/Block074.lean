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

/-! Deterministic central-range partition subtree with 1677 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block074
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (5 / 16), (642857142857 / 1000000000000)], ![(2653 / 3200), (11 / 32), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5187, "1g 2 49tc17q3 6dp3394w 0 805 9vk 1 l 1s 2 8dh6b0qn cre66i9s 0 ftn jr4 1 15 3k 2 22llutuh 36ujjmkg 0 19b 1kw 1 29 74 2 44fizqcr @r,2 1qqn 270g 2 \
1niy52t5 2jvmu3nk 0 1r3x 270g 1 4j e8 2 8bxsv629 @x,1 2 11l6p4xb 1lf9rta8 1 2b 74 1 4l e8 1 4n e8 0 vtx 13i8 0 1rh7 270g 0 crp fsw 1 4h e8 2 883d9jdb \
@r,2 uge49t5 19xtf1ts 2 23r4xpur @1l,1 2 8fs8gsr7 @9,2 129ettlh @10,1 2 8hblwnfl @6,1 1 17 3k 1 2d 74 1 4p e8 1 4r e8 1 2f 74 1 4t e8 1 4v e8 2 tx0ex9t \
@10,2 8iuzci3z @2u,2 38l 3y8 0 w77 @1o,2 1s7r @1o,2 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl @2u,2 1qr8d615 @2u,1 2 8mpey4sx @1o,2 8l61ia4j @3,2 8o8sdzhb @3,2 \
13lv36xt @1u,2 vj5iyvt @16,2 4f752p3f @3i,2 1 2 3 4 5 6 7 8 9 a -i1e8j 1d2 @2,1 e b -i1ems 8 -i009h c @b,3 -j @2,1 f @b,3 -i1etx c 8 9 c @a,1 -l -jslsj f \
b -jsm6s 8 -jr7th b @b,3 -i d @c,1 e @2,1 8 @e,2 1 -jsmdx b 7 8 e a -i00gn -y @2,1 f f -i00uw 8 -i0121 b @b,3 -i @b,7 8 e c @a,1 -k -jr80n f f -jr8ew 8 \
-jr8m1 b @b,3 -i @b,7 6 7 g @2f,3 -2m h @2g,2 @2,1 8 @2i,2 0 @2i,2 9 a i @2u,3 8 @5,2 7 @h,7 g 9 c @u,2 -m @d,2 h @2p,1 7 @2r,7 9 c @z,6 @h,9 7 g e a \
-i1f13 -y @2,1 @38,8 @9,1 -i i @c,2 @2,1 8 @e,2 0 @e,1 c g @30,3 -l h @31,2 @2,1 8 @33,2 0 @33,1 c e c @r,2 -j @r,2 i -jsml3 7 @2,1 @h,6 5 6 j 8 9 k \
@20,1 -2s @5o,3 -jr7mc 9 @5o,3 k @5m,2 -j @2e,2 @5,2 @2j,5 0 @h,1 c 8 9 l m @b,1 @6i,2 8 @5,2 @i,4 @z,1 @i,3 9 l @z,f j 8 e k @2n,1 -y @5s,6 c @b,3 -j \
@b,7 8 e l @a,1 -l @c,4 9 @6q,3 @b,2 @n,5 @b,2 c 6 j g 9 k @5p,2 -2p @1q,2 @5u,7 0 @5d,1 c 9 k @5p,2 @2c,3 @5u,7 @h,3 g 9 l @u,2 @3b,3 @z,4 7 @6c,4 c 9 l \
@z,3 n -jslsi 8 -jslzn c @8,2 -6 @8,2 9 @8,2 @n,2 -b @n,2 j g e k @67,2 -z @67,2 @5,2 7 @6c,8 k i @31,2 @67,2 @5,2 @6c,5 1 @h,2 g e l @u,2 -m @u,2 @w,4 \
@4j,4 l @w,c @1d,3 o 4 5 7 8 p a -i0197 -3l @2,1 f -hyn31 @8,4 -6 @8,2 q -i01ng 7 -hyna5 b 8 p c @a,1 -j -jr8t7 @k,2 7 @8,3 -6 @8,2 q -jr97g 8 @k,2 7 g \
@x,3 -1c @x,4 8 -i01ul b @b,3 -i @b,6 c g @10,3 -l @10,5 -jr9el c @b,3 -i @b,6 b 5 j 8 p k @c,1 -1h @2,1 g -jr97h 7 @8,3 -7 @8,3 8 8 p l @7,1 -9 @v,2 \
@9,2 @8,3 @h,5 j g @r,3 -12 @1o,8 @b,2 @37,2 g @b,5 g @x,3 @2b,5 9 @20,2 @b,3 @n,8 4 5 r 7 8 -hynhb -3o @2,1 h @5,2 e @5,2 7 8 -hynvl -p @2,1 g @5,2 f \
@2,1 h r 7 g @g,1 -12 s -i021q h -hynof b @8,2 3 s -jr9lq @8,2 c 7 g @m,1 -11 @o,2 @5,2 e @5,2 5 r j @1c,2 -16 @1h,3 -jr9lr f @2,1 g j @1h,4 h @1h,6 j g \
@g,1 -12 @19,2 g -jr9sv c @8,2 3 @2,1 h j @19,2 @q,3 @5,2 f -jra01 h 3 4 t 6 7 u 9 a v @h6,1 -6o @h8,2 @5,2 @i7,8 9 a w @hp,2 n -i1e8i 8 -i1efn c w @6,2 \
-5 @6,1 b @5,2 -3 @5,2 b a @r,1 -b @2,1 f a @u,1 -3 @2,1 f u 9 c @19,2 -11 @x,5 v @br,2 -5 @br,2 @5,2 -4 @bw,3 c @x,2 @bz,1 f c @x,2 @c2,1 e 9 @1l,4 -y \
@u,2 @5,2 -4 @1w,4 @z,j f 7 u e a v @iu,1 -1e @iw,2 @5,2 7 @js,3 -i1ffc 1 @k6,4 w @k7,2 @c,2 @5,2 @h,5 0 -i1fmh c u e c @u,2 -m @z,3 @jv,5 -jsmzc @dj,2 b \
e c @z,6 @h,5 c @10,2 @k,1 f -jsn6h -3 6 7 x 9 a y n -i2ssy -2o @34,3 @5,1 @34,3 @b,3 @50,4 @5,1 @50,2 c @50,3 -c @50,7 9 a z @j,2 -y -i2t03 @z,4 @5,2 \
@b,3 -5 @b,7 b a -i2t78 -b @2,1 @z,5 e x 9 @1o,4 -11 @1z,9 -ju0cy @53,4 @5,1 @53,e 9 @1o,4 @1z,a @u,1 -6 -ju0k3 @z,3 -3 @5,2 @z,5 e @z,4 g 7 x e a y \
@62,4 @5,2 7 10 -i1f12 8 -i1f87 c f a @4p,1 -c @2,1 f a @5s,1 -3 @2,1 f e a z @j,2 -y @j,2 @5,2 -3 @5,1 b @b,3 -5 @b,6 @z,c x e c y @k,2 -11 @p,4 -4 @5,2 \
y 10 -jsml2 -5 -jsms7 c @5,2 -4 @5,2 @6o,3 -b @6o,2 c @10,2 @6r,1 f e c @1o,3 -z @1o,7 z @z,d -c @z,1 g @z,2 -4 @z,1 g t 6 j u 9 k @bj,3 -3a @ak,7 @bu,c \
k @nr,2 @5s,2 k @4r,1 @5s,4 k @bj,3 -z @o,7 @bu,c @z,a u 9 l @1o,3 -11 @1z,j l @10,4 l @1z,5 l @1z,n @z,a j u e k @cp,2 -1e @2,1 9 @cu,6 @qu,6 @cp,2 \
@py,3 @cu,6 @db,3 c u e l @u,2 -m @d,2 @z,7 @i,3 e l @u,2 -k @1g,2 @z,7 @1g,2 d 6 j x 9 k y @2l,2 -2r @bg,7 @b,3 @br,9 @5z,c @bg,3 @40,4 @o,2 @bg,1 d \
@br,4 @b,7 @z,b x 9 l @1o,3 -12 @1z,j @50,4 g @5z,7 @1o,3 -10 @j,1 d @ej,3 @1z,7 @b,6 @5z,c x e k @bp,3 -1e @aq,6 d @b,3 -6 @6,2 @b1,6 k @4w,1 @b1,3 k \
@az,1 @b1,3 e k @bp,3 -z @bp,7 @c0,a d @z,5 f @z,2 @cz,2 g x e l @1o,3 -12 @10,7 @dz,a d f l @1z,4 @1y,2 e l @1l,3 -k @2k,7 @dw,c @w,2 @ev,3 l @1w,4 o 4 \
t 7 u @xd,3 -42 @xo,9 w @xp,3 8 @5,2 7 @2,1 9 @h,2 -1 @xu,2 u @xu,d @t,6 @f,1 7 @2,1 8 @h,2 0 @h,2 7 x p a y @h,1 -1d @j,2 @5,2 @1c,2 8 @1c,2 0 @1c,2 p a \
z -i1ftn -j @2,1 9 @5,2 7 @2,1 @h,6 x p c @u,2 -m @26,2 y @1i,9 p c @z,6 @h,2 -jsndn @h,6 t j u @yp,3 -1j @yd,8 k @2p,2 @10p,2 8 @u,2 @38,5 u @z3,5 @ys,6 \
@z3,5 @11,5 c j x p k @2a,2 -1f @2,1 @2f,c k @2a,2 -j @2a,1 @2f,b x p l @u,2 -m @z,6 9 @z,6 l @u,2 -k @c,2 @z,3 @h,7 4 t r 7 u @10d,2 -3p -i028v b @5,2 5 \
@5,1 c u @z7,2 3 @z7,1 b @5,2 6 @5,2 7 u 11 -hynvk -10 -hyo2p b 11 -i02g0 6 @5,2 @b,3 3 @6,1 c 11 -jra00 5 @5,2 r 7 x @16,2 -1e @16,2 @1b,5 x @1b,9 c 7 x \
@16,2 -11 -i02n5 @1b,4 @5,2 x @16,2 3 -jra75 @1b,4 @5,2 t r j @2c,3 -1j @w,2 @5,2 5 @5,2 @2n,5 @b,6 j u -jra01 -11 @y,2 h @y,2 @8,2 3 @11x,2 r j @23,3 \
-13 @r,7 @2e,5 @12,7 @23,3 -11 @23,7 @2e,8 6 @5,2 2 3 12 5 6 13 8 9 14 @1hb,2 -7e @1hg,9 1 @1hg,3 14 @1hb,2 -k @1hg,9 @h,3 8 9 15 @u,2 -m @z,d 15 @z,f 13 \
8 e 14 @1ex,3 g @1dw,6 @b,2 @1hs,8 8 e 15 @1el,3 @n,7 @b,2 @1pg,2 @b,3 @n,3 6 13 g 9 14 @1hb,2 -2r @1if,9 @1hg,4 14 @1h8,2 -k @1hg,7 -5 @8,5 @1hg,5 g 9 \
15 @10,2 @3h,3 @15,b 15 i @v,2 -k @rs,7 @b,3 @s3,7 d b 15 @u,1 -c @n3,2 @m3,2 13 g @3w,5 @3l,6 e 14 @1hn,2 @3a,2 @1hs,3 @1i9,5 @qv,3 g @42,5 @t,7 15 @t,c \
@s5,3 5 6 16 8 9 17 m -ljtcj -2w @2,1 8 @5,2 7 @5,2 b -ljtqs 2 @6l,3 17 d @a,1 -l @c,2 @5,2 @h,6 -ljtxx c 8 9 18 @u,2 -m @d,2 @h,2 @f,2 a @f,2 9 18 @w,f \
16 8 e 17 @7h,6 @2s,4 @b,2 @1pk,2 @b,6 8 e 18 @1pw,8 d @b,4 -lju53 @7h,7 16 g 9 17 h @1o,1 -2u @1q,2 @5,2 @2c,2 @1v,3 1 @2c,3 17 i @2c,2 n -ljtci 8 \
-ljtjn d @8,2 -5 @k,6 d g 9 18 @x,2 -n @12,4 @2x,2 9 @i,5 9 18 @u,2 @3s,3 @5,2 @1j,7 d 16 g @3e,4 @2g,7 e 17 @61,2 @2s,2 9 @2,1 7 @35,5 g e 18 @a,1 -n \
@q,6 @3h,3 @9,1 @3h,4 -ljujc @b,3 o 12 5 13 8 p @js,1 -3p -jr97h o p 14 @1ma,3 @1mi,3 @e,3 -9 @6,1 p p 15 @6,1 -8 @1mo,4 13 g @o,3 -13 @a,4 @w,6 @mv,5 g \
@u,3 @r2,3 @k,1 9 @12,7 9 5 16 @1i,3 -17 @1i,3 @f,2 @21,2 @1t,7 @b,3 p 16 g p 17 @8,1 -15 @y,4 @8,3 @16,5 g @o,2 -a @6,1 q p 18 @1pi,3 h @e,2 12 5 r 13 \
@1md,2 -3f @1md,2 @5,2 @1lu,2 g 13 @1mi,3 @jq,2 @2,1 g r 13 @d,2 -n @1m7,2 @5,2 @1n2,2 h 13 g @g,1 @k,3 @5,2 @2,2 h 5 r 16 @13,2 -17 @j,2 @18,4 h 16 @g,1 \
-q @2,1 x r 16 @15,7 @h,4 @y,2 @i,2 i @14,2 3 12 t 6 13 u 9 14 @17z,3 -6j @18a,j 14 @11c,4 14 @11c,3 @ht,3 @17z,3 @12b,2 @18a,g d @z,3 @g7,3 @z,4 f u 9 \
15 @1o,3 @14a,4 @1z,9 d @5,5 @h7,3 @1z,3 15 @1z,5 15 @1o,3 @1b8,2 @o,6 @b,3 @14a,4 @2y,5 @z,4 g @z,4 f 13 u e 14 @1a9,4 @19a,c 14 @19a,4 @1a9,3 8 @1a9,9 \
15 @1a9,e d e 15 @u,2 -l @z,8 @1g,4 6 13 x 9 14 @17z,3 -2t @17z,6 d @b,3 @31,5 @40,4 @5z,c @17z,3 @40,4 @z,3 @1m0,4 @199,9 @z,4 @5z,6 x 9 15 @1a9,7 @4p,4 \
@1a9,7 @n6,7 @5z,a @1z,8 @2n,3 @1a9,8 @5z,f x e 14 y @5z,2 @170,2 8 @187,3 @8,1 -5 @8,4 d @5o,2 -c -jsn6h d e 14 @17q,3 -l @181,h d f 14 @18x,5 -3 x e 15 \
@1c,2 -n @5y,2 @5,2 @6k,2 9 @72,5 e 15 @1e,g @b,6 @t,2 -b @1b,1 c t 6 16 u 9 17 v @lq,2 -2y @lq,1 c @5,2 -4 @5,2 @b,3 -5 @m1,2 @5,5 @l2,2 -b @ml,4 w @d,2 \
-l @t,6 d @b,3 -6 @t,8 17 @u,2 @2,1 g @w,1 -3 u 9 18 v @m9,1 -o @j,2 9 @1n,3 @ni,6 @px,2 @n0,3 @16,3 -m @16,7 @1h,8 @1s,3 @t,2 -c @nc,3 u e 17 v @ma,1 \
@nd,2 8 @5,2 8 @2,2 @mh,2 @4j,4 17 w @mt,3 9 @5,2 7 @5,2 @h,3 -ljuqh c u @nl,7 @c,1 a @c,2 e 18 @t,4 @17,5 @e,3 6 16 x 9 17 y @26,2 -2w @2m,7 @b,3 @6,2 \
@4e,6 @43,5 f 17 @44,2 @2,1 @s4,3 z n -ll7wy -11 @o,3 @5,1 @o,3 z @3l,6 @b,1 @52,9 @z,5 x 9 18 @1o,3 -14 @1z,c @62,7 18 @62,6 9 18 @1l,3 @5h,4 @1l,4 \
@1w,8 @2v,4 @w,7 16 x e 17 y @46,1 -10 @48,2 @5,2 @5k,6 @4d,1 d e 17 z @4r,4 @5,2 @h,8 x e 18 @u,2 @5l,2 @z,8 2 @5q,4 @z,c @h,2 @th,3 t 13 u @sg,3 -3r \
@1fm,4 @sg,3 @b,3 @1ds,2 @b,6 u @sj,3 @1el,2 @n,7 @b,2 @n,8 13 x @10,3 -1g @1b,9 @1f4,4 8 @5,2 @1hq,2 @1g3,3 1 @1g3,4 @1h,c @t,5 @q,4 @e,2 d t 16 u @tm,3 \
-1l @tu,a @m,5 u @ts,3 -n @k,3 a @u0,8 16 x @uw,6 @u,5 @b,3 -l -ljuxn @b,3 a @2h,4 18 @a,1 -n @2,1 h @n,6 @b,2 @n,4 -ljvbw @b,3 12 t r 13 u @tf,1 -3t \
@2if,3 @1fi,3 @2h6,4 13 @1f4,2 @uu,3 @5,2 @uu,3 r 13 @1ey,3 -14 @o,1 d @1f9,f d 13 x @s,1 -12 @u,2 @5,2 @z,3 t r 16 @1i,2 -18 @1i,2 @5,2 @vc,4 @1n,9 i r \
16 x @g,1 -15 @i,2 @5,2 @n,4 @16,2 @n,2 i @5,2 @2jg,2 i 19 1 2 1a @2r9,4 1b -hyo9v -90 -hyoo5 m @5,2 -5 @5,2 @b,3 -8 @6,1 n @5,2 -6 @5,2 7 g @7,2 -11 \
@n,4 @c,3 @b,3 @n,8 5 j @10,3 -16 @d,7 @1b,5 o @5,2 -7 @5,2 j @10,3 -13 @n,7 @1b,5 @n,6 4 5 1c 7 -hyp2f -3i @2,1 x 7 -hypgp -a @2,1 w @b,3 -k @2,1 w @b,4 \
x 5 1c j @a,1 -p @n,2 j @c,4 @b,3 -m @b,6 y 1a @1wf,4 @1l,2 -3p @21,4 @3z,2 n @b,3 -9 @2c,6 o 7 x 1b a @8,1 -12 @2,1 g @a,1 7 @8,3 -6 @8,4 x 1b c @2v,2 \
@h,5 @8,2 @h,4 8 t j @1c,3 -18 @3d,4 @3o,3 @b,3 @3o,4 -jraeb @4b,4 x @7,2 @4b,2 o 1b k @d,2 @2,1 h @1k,4 @6,1 @2d,2 p @q,3 -jrasl o 4 t 1c 7 u @3f,1 -3j \
@2,1 h @5,2 f @2,1 i @49,2 -r @3x,3 7 x @a,1 -l @c,2 @5,2 @h,2 h 7 x @i,3 i @2,1 f t @4i,3 -q @4i,4 -9 @4t,4 @r,2 @4u,2 @w,3 g @5,2 @h,2 -s @4z,2 2 1a \
@1ax,4 @32,2 -3z @7o,f @50,3 13 @7d,3 -14 @7d,7 g @35,2 @40,8 5 16 @8z,5 @d,6 8 @o,4 @3y,3 @5,3 16 @10,3 -15 @c,5 @4a,1 p @1b,4 @6,2 @5,5 12 5 1c 13 \
@30,1 -3l @3j,2 13 @81,4 @b,3 @8c,3 @b,5 5 1c 16 @8z,3 y 16 @c,3 z @b,3 -o @b,4 @4h,2 y 1a @lf,4 @1l,2 -3w @6b,5 @2o,2 @b,3 @6m,7 p 13 @6y,3 -15 @2d,4 \
@c,3 @79,4 @74,2 @b,5 @ju,3 @8,2 -18 @31,6 q @1b,4 @b,7 16 @10,3 -16 @1b,c q @n,5 12 t @3o,3 -3n @31,2 @3z,8 -n -jrb6v @b,3 @3c,3 t 1c 16 @a,1 -q @c,2 \
@3o,4 @3z,3 @9,1 -o @b,3 -jrbl5 -9 @2,1 z 1 2 1d @gz,4 -g63ql -8w @2,1 h @5,2 f @2,1 i 7 g 1e -g63qj -g -g644t n 1e -hypuz -5 @5,1 m g -hypv1 -7 @8,2 i \
@d,2 5 j 8 @a,1 -17 @2,1 i @5,2 @h,2 h j @4,2 -f @6,2 @5,2 @2,2 i 4 5 1f -g64j3 -30 -g64xd l 1f 7 @6,1 e @2,1 x @8,1 -b @e,3 a @6,1 m 1f -hyqnj d @5,1 n \
1d @fb,4 @1n,2 -2s @20,5 -hyq99 n @b,3 -7 @6,1 m @b,5 7 x @7,2 -12 @7,2 @c,5 @b,3 -8 @b,6 o t j @10,3 -18 @o,7 u @3b,5 @l,2 j @x,3 -14 @x,7 @18,5 o @5,2 \
-6 @5,2 4 t @36,3 -3p @36,2 7 @37,2 @2,1 y 1f 7 @34,1 -k @2,1 y @b,2 -c @2,1 z t 1f j @a,1 -q @2,1 z -hyr1t -b @8,3 d @8,3 -c 2 1d @e2,4 @25,1 -31 @4v,2 \
@5,2 h @4v,2 13 @4z,2 -h @6,2 @56,5 5 16 @4,1 -j @2,1 z 16 @a,2 1 @c,2 @r,2 12 5 @51,2 -2l @1s,1 o @5,2 c @1g,1 o @b,3 a @6,2 @5h,3 @5,2 1d @bt,4 @u,1 \
-2y @y,2 @5,2 @15,2 j 13 x @1q,2 @46,4 p @8,2 -8 @j,2 @b8,3 @5,1 -k @l,2 @5,2 @2g,3 16 @q,3 @b,2 @5,2 @b,3 12 t @1m,2 -34 @1r,7 @b,3 @22,2 p @2d,4 q"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block074
