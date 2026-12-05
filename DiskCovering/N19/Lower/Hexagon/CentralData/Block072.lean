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

/-! Deterministic central-range partition subtree with 1986 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block072
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 4), (642857142857 / 1000000000000)], ![(2653 / 3200), (5 / 16), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6126, "1k 0 3wr 4xs 1 9 w 2 49tc17q3 6dp3394w 0 1iz 1z4 1 h 1s 2 8dh6b0qn cre66i9s 0 f33 jr4 1 x 3k 2 22llutuh 36ujjmkg 0 uct 13i8 2 uge49t5 19xtf1ts \
1 z 3k 0 tzj 13i8 1 1z 74 2 129ettlh 1lf9rta8 0 fgd jr4 0 uq3 13i8 0 v3d @f,2 1v 74 1 1x 74 2 44fizqcr @1i,1 2 8bxsv629 @1c,1 2 1qr8d615 2jvmu3nk 2 \
8mpey4sx @6,2 8o8sdzhb @3,2 13lv36xt @x,1 1 j 1s 1 11 3k 1 23 74 1 21 74 2 23r4xpur @1u,1 1 13 3k 1 25 74 1 27 74 0 1qdd 270g 2 1niy52t5 @13,2 8l61ia4j \
@10,2 4f752p3f @2x,2 805 9vk 0 ftn jr4 0 19b 1kw 1 1t 74 0 vtx @26,2 38l 3y8 0 w77 @6,2 wkh @3,2 1qqn 270g 0 1r3x @13,2 11l6p4xb @2u,2 1rh7 @9,2 crp fsw \
0 1s7r @6,2 1sl1 @3,2 1syb @3,2 1tbl 270g 1 4f e8 0 1 2 3 4 5 6 7 8 -g7djp 106 -g5zrt 12 @5,2 -9 -g7ec9 13 @b,3 -d @b,3 9 @c,2 @2,1 r 9 @f,1 c @2,1 s a 6 \
7 -g60kd -23 @2,1 u @5,2 q 9 @6,2 @2,1 s 6 7 -g61cx -25 @2,1 u @5,2 r @2,1 v 5 6 b 8 c -eg5zp -3z @14,1 s c -eg6s9 b @14,2 8 c -ehkk5 -11 -g8s45 r @b,2 \
@1f,3 b @1r,3 -16 @1r,4 d @n,3 9 @l,1 -13 d @3,1 s @2,1 f @e,2 -3 @f,2 t @2,1 f a 6 b c -eet0d -2i @21,2 c -eg7kt 2 -g7f4t s b @2c,2 -2 @b,2 9 @9,1 @b,2 \
t 6 b @2h,2 e -g61cv u -g61r5 j b @6,2 8 @6,2 @5,2 c @5,2 4 5 f 7 8 g @22,1 -4r -hyl3p s g @44,1 b @2,1 t @b,3 -13 @b,3 @46,2 -hylw9 s 7 8 h @a,1 -15 \
@c,2 h @a,1 @c,2 t @b,3 -14 i @c,2 @2,1 f @e,2 -2 @e,2 a f 7 g @2b,1 -24 @2,1 t @5,2 1 @5,2 7 h @4,1 -1 @6,2 @5,2 1 -hymot t f @50,2 -26 @2d,2 v @2d,2 7 \
@6,2 9 @6,1 k @5,2 a @5,2 5 f b @2c,3 -4p j @1p,4 @2f,2 -2 j @2g,2 @2,1 f 8 g d @i,1 -1i @4v,2 d @i,1 d k -hzzo3 f -hylhx l g @51,2 -n @51,2 d @o,1 @2,2 \
f b 8 h @16,2 -1m @16,2 @5,2 d k -hyl3n @r,3 h @1c,2 -m @m,2 @5,2 e @1h,3 h @j,3 -1k @j,2 @1f,2 -6 @5,2 @b,3 -8 @6,1 m @b,2 -7 @5,2 h @1j,2 -n l -hylw7 f \
-hymah l d @6,2 -7 @6,2 @5,2 -6 @5,2 a f b @4c,2 -34 @4h,3 d @4,1 @6v,2 f d @4a,1 @2,2 g b h j @c,1 -h @7,1 f j @3,1 e @c,2 h @g,2 -e @b,2 @5,2 @b,2 f f \
@7f,3 -2l @4r,4 b @5,2 @7q,5 k e -hynhb @b,2 l m 3 4 n 6 7 -edg11 -6y @2,1 v @5,2 r -g625h v 6 7 -edgtl -1g @2,1 v @5,2 s @5,2 n 6 b @g,1 -1t c -eeulh v \
@5,1 t b 9 @4,1 -2 @6,2 @5,2 2 @5,2 6 b @p,1 -29 @r,2 b -g62y1 s o -g62xz w -edh7t j 4 n f 7 @k,1 -2k @1i,2 @5,2 t h @6,2 @2,1 u f @1l,2 -2a @r,1 v 7 \
@3,1 t @5,2 n f b g @h,1 -1w @j,2 @5,2 1 @5,2 b @u,2 -1 @6,2 @5,2 @b,2 v f b @1m,2 -2b -g63c9 k @5,2 c @5,2 @b,3 9 @b,7 3 4 p 6 -edhm5 -76 7 @3,1 1o @2,1 \
w 6 -ediep -1k @2,1 1p p 6 b @a,1 -y @c,2 @5,2 s @h,3 b @g,1 -1j @2,1 w @5,2 t @5,2 4 p f @10,2 -20 @2,1 v @5,2 u @o,2 f @15,2 7 @3,1 1r @l,2 p f @13,2 \
-1x g @g,2 @n,2 b -g63ql -1 h @3,1 w @2,2 f @19,2 -2f @1e,4 v @2,1 x 2 3 q 5 6 r @gg,3 -bt @fs,2 c -ehlcp c -g8swp @gr,4 -12 @g2,2 @g4,3 c s @f,1 -3 @2,1 \
g s @i,1 @k,2 f r 8 9 t @h,1 -1m @j,2 @5,2 @gu,2 f 9 @go,2 -2 @bp,2 @5,2 @bw,2 f 8 9 @14,2 -1i k -g8s43 f -g8sid l s @6,2 -8 @6,2 @5,2 -6 @5,2 9 @1f,2 -n \
l -g8swn f -g7eqh l s @6,2 -8 @6,2 @5,2 -5 @5,1 k a 6 r @hv,2 -33 @hv,2 c s @6,1 3 @2,1 f s @9,1 d @2,1 g r 9 t @5,1 -i @b7,2 @5,2 @c,3 9 @i,2 -d @b,2 \
@n,3 u -g7f4r g -g7fj1 k 6 r e -g7fxb -35 @an,3 @5,1 b -g7gbl k r @ay,2 7 @b,3 9 @c,2 @2,1 t @g9,2 -9 @2,1 t 5 6 v 8 c w @4j,1 -5g -eiz4l g w @3f,1 c k \
-ga6oj @3f,3 c w @4m,1 -n @2,1 f w @39,1 d @39,3 -g8tax k 8 c x @r,1 -21 k -eiz4j f -eizit l x @u,2 -9 @43,3 @5,1 -5 -ga72t k c x l -ehlcn -m -ehlqx k \
@5,2 -5 @5,1 l x @46,3 @13,2 @46,3 @5,1 l v 8 9 w @4z,2 -29 @11,5 @5,1 k @b,3 @5f,4 @b,1 @5f,4 w @w,2 -m @11,7 @b,3 @1c,2 @5i,3 -6 @5,2 8 9 @2c,3 -23 \
@10,5 @2c,1 @2n,4 @1b,6 @b,2 9 @2c,3 @1b,8 @2n,5 @1b,5 m a 6 v c w @6m,1 -34 -ehm59 f w @61,7 c x u -ehm57 -x -eg7z1 k @5,2 -4 -ehmjh k x u -g8tp7 -8 \
@i,1 l @5,2 -5 -g8u3h l v 9 w @v,2 -13 @v,2 @5,2 -5 @i,2 @b,3 @o,4 @b,4 9 @10,3 -y @10,5 @5,2 @1b,9 @5,2 6 v e c -eg8db -36 @7j,1 s c -eg8rl -9 @80,1 t \
@b,3 -h @7u,2 @b,5 v @86,3 -n @2,1 u 9 @a,1 @n,4 @b,2 -i @b,7 q 5 f r 8 g t @65,2 -5t -g7dxx k @5,2 @6g,3 t @ml,4 @n1,4 -i002d l g @cm,2 -n l -g7ec7 \
@bv,3 t @mq,4 k @5,2 -5 @mq,2 8 g @cs,3 -24 @cs,7 s @13,2 -8 @13,2 @18,6 @cv,3 -m @cq,2 @cv,4 l s @16,2 -8 @o1,3 -i00gn @o1,2 m r 8 h @29,3 -29 @29,7 \
@b,3 @pa,6 @b,1 m h @2c,3 -n @p2,4 @2c,3 @b,3 @1c,2 m @2s,4 m 8 h @2c,3 -26 @2c,6 m @b,3 -9 @6,2 @b,5 h @2c,3 @1b,4 @2c,4 @2n,b a f r g @f7,2 -35 @f7,2 t \
@qj,2 u -hymor g -hyn31 k g s @7w,2 @7p,4 @81,4 s @i,2 -8 @i,1 l @5,2 -5 @5,2 r h t @8,2 -13 @d,7 @b,3 -7 @b,4 -6 @5,1 m h @10,3 -z @c,6 @1b,4 @n,5 @y,3 \
f r e g @gp,1 -37 @zl,3 -a e g @gr,2 @rs,1 u g @gr,3 u r e h @a,1 -n @c,2 h @c,2 -hynvl u @b,3 -j @b,3 @9,1 @b,3 5 f v 8 g @f1,3 -5p @f1,6 m w @51,7 \
@6c,3 g @f1,3 -n @dq,4 @fc,5 @4w,1 -8 -i00ux @51,4 @5,1 m 8 g @f1,3 -25 @f1,6 m x k -i1e8j @1b,2 l @5,2 -6 -i1emt m g @f1,3 @1b,2 m @gc,5 x @1b,4 m @1b,4 \
l v 8 h @2c,3 -2b @7d,7 @2n,b h @2c,3 -m @7d,5 @16,2 @2n,4 @8z,3 @5,1 -7 @2n,3 h @2c,3 -27 @10,3 @2c,2 @5,2 @2n,5 m k y @6,1 -7 @2,1 f z -i002c 8 -i009h \
b h @2i,3 -y @2i,6 m @b,3 -9 @b,3 y @c,2 @2,1 f @8,1 7 a f v g @gv,3 -36 @8u,7 w @86,a g @gv,3 -z @h6,9 -i0197 @9h,2 m @5,2 @n,3 v h @10,3 -14 @8j,7 @b,3 \
@o,4 @9h,5 x @9h,6 @10,4 @b,3 @1b,8 f v @99,3 -38 @99,3 @hj,2 @8x,3 @b,2 @8x,3 @b,5 v @9k,7 @99,4 e h x @9l,3 g @5,2 @125,2 g @h,2 -p @2,1 v m 3 q n 6 r \
@11j,2 -7w @10j,2 @5,2 @11d,2 u r @11j,2 -3 @6,2 9 s @11p,3 g @5,2 e @5,2 6 r @zl,2 -2q @11n,2 @5,2 d @zq,1 j @b,3 @101,2 @b,6 n @nx,4 @1d,1 -2e @2,1 g w \
@z,1 d @11,2 c x -eg95x -d 10 -eg95v g -eeuzp k x -g7gpx -6 10 -g7gpv g -g62jp k v 9 @o,2 -13 @o,2 @5,2 @1u,3 9 x 10 -g625f -e @j,2 @o,2 -4 @5,1 l @b,3 \
-7 @6,2 @b,2 -5 @5,2 6 v @21,2 -3b @127,3 c -eevdz d @8,1 u c -eevs9 -b @b,1 v v o 9 @a,1 -n @c,2 @9,1 -a @8,3 @k,3 @2z,2 -a @k,2 q n f r @144,2 -3k \
@149,3 @3y,2 @13z,2 @5,3 f @5,2 r h t @5,1 -i @7,2 @5,2 @2l,3 h @i,2 -e @4q,6 h f @4f,3 -2r @14g,7 @4q,5 l @b,5 n @af,4 @u,1 -2i @3d,2 @47,2 l @8,2 -7 \
@8,5 g @3s,3 -z @3s,7 @43,7 -hyo9v @4e,3 v h w @d,2 -14 @d,7 w @6,2 @o,5 @z,2 m h x @7,2 -10 @c,5 -hyoo5 m @b,3 -7 @6,1 @b,6 f v o g @2q,1 -3d @4x,5 @8,2 \
@4x,2 v g @9,1 @5h,5 h @5h,3 w h @c,3 w @b,3 -j @n,2 @b,2 @5k,2 w 3 q p 6 r -edhm5 -87 c @16v,4 r 9 @4,1 -3 @6,2 @5,2 2 -g63ql v 6 r -ediep -2e 11 -edien \
w -edisx j @8,2 a @8,2 x @8,2 p 6 v @10,2 -2e @p,1 u c x @6,1 3 -eew6l h x @9,1 d @2,1 h v 9 @4,1 -j @16,2 9 @c,2 @1c,2 @h,3 e @5,2 6 v @17,2 -2v @17,2 \
@5,2 e @5,2 v 11 -g64j3 9 @6,1 k @5,2 e -g64xd k q p f r g @u,1 -2p @17,2 @5,2 @2i,3 r @19m,2 -2 @19m,2 @5,2 1 @5,2 f @2l,2 -2g @y,2 y @2t,3 @6,2 b @19,4 \
d @19,1 l p f @13,3 -2j @18,3 @2f,a v @19,2 @2w,2 w @c,3 @h,5 f @5,2 f @2l,3 -2x @2g,2 @2l,5 @b,3 a @1i,2 @1n,5 1 2 12 4 5 13 7 8 14 -hyl3p -d7 15 @3,1 t \
@2,1 e 14 -hylw9 -1 @1p4,3 14 @1p2,2 -16 @1m7,2 @5,2 e @1m7,5 14 i @1m7,4 @5,2 @1m7,3 7 8 16 @13,2 @1my,2 e @5,2 f @5,2 @b,2 @19,3 f @5,2 f @2,2 8 16 i \
@17,2 -1m @xa,3 @5,1 @zz,3 @b,3 @6,2 @b,5 m 16 @1i,2 -n @1n,4 f @1n0,4 m a 13 7 14 -g60kd -36 @vx,1 u 14 @3,1 0 i @6,2 @1lz,2 7 16 @4,1 -f @8,2 16 @c,2 0 \
@c,2 @5,2 f @2,2 13 @1r7,3 -2m @1m0,2 @k0,2 @1r7,2 l 7 @6,2 @1b9,2 @b,4 @k8,1 l 5 13 b 8 14 j @29,2 -4y @10a,3 @5,1 @1pk,3 @b,3 @12u,4 @b,4 14 @1qj,8 \
@1pp,5 8 14 @1qb,3 -26 @1qm,a @12,4 -jr783 @12,4 @1qe,3 @sd,4 @1qe,3 m @b,3 @11c,8 b 8 16 @23,3 @12o,4 @11,4 j @6,2 @53,4 @5,4 16 j @11d,4 @11,6 @b,3 \
@6,3 @5,5 8 16 d @v,2 -28 @10,5 -jr7md m @b,3 -8 @6,2 @b,5 16 @2n,5 @10,6 @2n,5 n @b,5 a 13 b 14 @1sq,2 @6o,2 @1sv,3 @64,3 14 @1sv,3 @rk,2 f @rv,2 @8,2 \
-7 @132,4 m b 16 @o,2 -12 @t,7 16 @13l,3 -f @sy,7 @b,3 @uk,2 @b,3 @5,2 n 13 b @74,2 -39 @74,2 e 14 @7a,2 @s4,2 @s3,2 @e,3 9 @e,3 16 @e,3 v 16 @si,3 v 4 5 \
17 7 8 18 @b1,2 -5z @5i,2 e @47,2 15 @ag,6 @5d,4 @k,2 @ag,4 @bf,6 18 i @j,2 -1n @o,7 @b,3 @z,6 @51,2 18 @bf,3 @4n,2 g @4n,2 i @69,a 7 8 19 15 @t,2 -2a \
@y,7 @b,3 @6,3 @5,5 @n,2 @9z,2 @cj,5 15 @14,4 @67,3 @6c,3 8 19 @26,3 -2b @x,4 @7c,2 n @b,3 @6,3 @5,4 o 19 @29,3 @8t,4 -jr80n @15,3 i @6,2 @7i,4 @b,4 a 17 \
7 18 15 @6i,1 -38 @6k,2 @5,2 @6p,2 g 18 @ds,2 -g @6,2 @dx,5 7 19 @i,2 @ef,2 g @n,5 19 @n,4 @ek,3 g @2,2 17 @e9,3 -2o @6b,1 m @6r,4 m @b,3 @ef,2 @b,6 5 17 \
b 8 18 @bv,3 -57 @4a,6 n @b,3 @av,8 18 @bv,3 @av,8 @c6,7 @3d,4 8 18 @bv,3 @4o,2 @4d,5 n @c6,5 @b,6 18 d @v,2 @4o,2 @4d,5 m @b,3 @1b,6 -jr8ex n b 8 19 \
@2c,3 -2d @11,4 @2n,8 @1c,6 19 j @1c,8 @11,2 @b,3 -8 @6,2 @5,4 o 8 19 @2c,3 @1b,5 @2n,d o 19 @2n,4 @10,7 @b,3 @1b,8 a 17 b 18 @dv,2 -39 @ea,5 j @dm,a 18 \
@dy,3 -12 @7,2 @h,5 @e9,5 @b,5 n b 19 @10,3 @1hn,2 @d,3 @17d,2 n @1b,5 @o,6 19 @10,3 @n,5 @c,3 d u -jr8t7 @t,2 o @5,5 17 b e 18 @85,1 -3c @2,1 w @87,1 -a \
@8,3 @f9,3 18 @f9,3 w b e 19 @183,3 @k,2 -9 @8,3 9 @8,2 19 @k,4 m 12 4 n @p9,3 -g625h -85 @279,2 @5,2 0 @5,2 7 16 @6,4 @5,5 13 @28j,2 -2b @12k,2 v @12p,2 \
@8,2 a @8,2 w @8,2 @hy,3 @10,2 -2l @14l,2 @5,2 @28j,3 b @10,2 -1 -hyo9x w 16 @17r,2 0 @6,1 g d @3,2 @2,2 13 @28p,3 -2s @13y,4 b @5,2 @b,3 a @b,6 m 4 n \
@dr,3 @11,1 -2p @2,1 w @5,2 @16,2 v 7 19 @4,1 1 @1i,2 @5,2 @1n,2 x 17 7 @w,2 -2d @1c,7 @b,3 @15g,2 l o -hyp2f @1c,3 n @7r,3 @t,1 -2r @10,2 18 @2d,2 @1c,2 \
h @5,2 f @5,2 b @1c,2 -h @1c,2 19 @h,4 @2z,5 h 17 @2o,3 -2u @17,2 @1c,5 b @6,2 a -hypgp n @5,5 12 4 p 13 7 @yp,1 -7j @z2,2 @5,2 v @2,1 x 13 @2av,2 @2c3,2 \
w @5,2 w -g64j5 x p 13 @2as,2 -21 14 @j,2 @q,2 b 16 @2b1,2 @8,2 @5,2 0 @w,3 b @p,1 -2h @r,2 @5,2 @w,3 4 p 17 @1f,2 -23 @j,2 @5,2 @z,2 @48,3 @h,1 -1l @j,2 \
@5,2 y @2,2 p @3w,3 @h,1 -26 @j,2 @5,2 @12o,2 x b 19 @1i,3 y @5,2 @1s,2 y 17 @1i,2 -2j @u,2 @5,2 @z,3 2 12 q 5 13 r 8 14 @1wk,3 -cx @1wk,7 t @dy,3 @mx,7 \
14 @1wv,5 @i1,3 @2lx,3 @1zi,5 @u7,7 14 @1wk,3 -28 @1ow,6 n s @16,2 -9 @jn,7 14 @1wv,5 @1nq,4 @1wv,7 @jc,5 m r 8 16 @2c,3 @o1,5 @2c,3 @2n,4 @h1,7 16 @2n,7 \
@11,1 @1c,3 t @o1,9 @wu,3 @2c,3 -2a @jc,6 m @b,3 @lz,7 n 16 s @jc,9 m @b,3 @i1,5 @jn,3 a 13 r 14 @1y5,3 -37 @1pz,7 @b,3 @1oz,8 14 @1y5,3 -10 @c,6 @1yg,6 \
@n,6 r 16 @1zr,5 @j4,5 @1b,4 @o,8 16 @10,3 -11 @c,7 @212,5 @if,6 13 r @xj,3 -3a @hw,2 14 @x5,4 @b,3 -l @b,7 r @xs,3 @i7,2 @xs,6 @b,3 @n,3 @b,5 5 13 v 8 \
14 @1ww,3 -5z @80,3 1a @81,2 @2wy,2 @8,1 8 w @83,6 1b @e,2 @8,1 f z -jr7mc 8 -jr7th b 14 @1x5,3 -y @89,5 @1xg,4 @6x,3 @qa,6 8 14 x k 1a -i1e8j -29 @2,1 e \
@1x0,5 @b,3 -i @1xb,7 x @1o,3 -k @1o,1 e @1o,4 c k 1b @l,1 -j -jslsj @1z,5 c 14 @1xy,7 1a @1z5,2 @1xn,2 1c -i00uw 8 -i0121 b x l 1b @a,1 -k @23,1 f @23,1 \
8 @8,3 -7 @8,2 1c -jr8ew 8 -jr8m1 b v 8 16 w k 1d @1q,1 -2p @3g,2 @3o,1 8 @8,3 -8 @3o,6 c w k 1e @a,1 -l @k,5 @8,2 @48,7 c 16 @3x,3 -z @9j,7 @b,3 -9 @b,7 \
8 16 x @1l,3 -2b @59,7 k 1d @3j,1 -i @2,1 @3w,3 9 @b,2 x @1w,6 @c,5 k 1e @l,1 @48,5 @b,3 16 x l 1d @1k,1 -y @3r,5 @8,2 @3r,8 x l 1e @a,1 @4b,6 @8,2 @k,7 \
c a 13 v 14 @20z,3 -3k @ad,7 @21a,5 @ad,6 14 @20z,3 @b0,4 @20z,3 n @b,3 -9 @n,3 @t4,1 @n,3 v 16 @22l,5 m @d,2 @1b,5 @tn,3 @o,6 16 x @7,2 @1b,2 @c,6 @b,3 \
-8 -jr97h @b,4 @5,2 13 @c0,4 -3b @cb,9 @21t,2 -k @21y,6 h @h,2 @21y,3 @c6,4 -o @c6,6 w e 16 @o,2 -m @o,2 @5,2 f @y,2 @h,2 @t,2 w q 5 17 r 8 18 @j1,3 -6a \
@11d,7 @b,3 @cl,2 @b,6 18 @j1,3 @102,5 @7w,3 @b,3 @87,2 o @i6,5 8 18 @j1,3 -2c @10,3 1f @9d,3 e @8,1 9 @m2,5 n k 1g @ab,4 @e,2 18 @ji,4 @1h,7 @ji,8 @5,2 \
o r 8 19 @2i,3 -2f @12f,2 @lu,5 @2t,5 @b,5 o 19 @2t,e @17,3 @2t,6 19 @2f,3 -2e @10,3 1h @16,2 @2,1 g @ce,2 s k 1i @9,6 @8,3 @2w,5 19 @2w,5 @19,5 o @b,3 \
@4d,7 o a 17 r 18 @ks,3 -39 @147,7 @l3,7 @8g,4 18 @ks,3 @14i,4 @c,4 s @9f,8 @8s,1 o r 19 t @8,2 @a3,2 @o,6 @b,3 @9g,2 @13v,4 @5,2 19 @10,3 -13 @9s,7 \
@1b,4 @n,7 17 r @14i,5 @14a,6 @b,3 @99,2 w @b,5 r @14d,3 @9x,2 @14d,5 x @14w,4 -jr9lr @b,6 5 17 v 8 18 w @8a,3 -6b @hn,7 @b,3 -j @ii,9 @8j,2 @gm,9 @b,2 \
@n,8 18 @ia,3 -y @il,c @61,6 8 18 x @1o,3 -2e @1c,6 @1z,3 @hw,1 -k @hy,6 c x @1o,3 -m @n,8 1g @n,2 1j @c,2 @2,1 8 @e,2 1 @22,3 x l 1f @ko,2 @2,1 g @i4,3 \
@8,2 -8 @8,2 @i4,5 x l 1g @a,1 -l @io,3 9 @8,3 @k,8 v 8 19 w @a1,3 -2t @1y,8 @b,2 @p2,2 @b,6 w @a7,3 -m -ljtcj g @n,6 1i @9,1 -l @b,7 19 @n5,5 @49,6 \
@4k,c 19 x @1o,3 -2g @1c,8 1h @1c,9 x @1o,3 @1z,2 f z -ljtqs a @1z,7 @b,4 -ljtxx c 19 x l 1h @4h,3 @3x,4 @8,2 @3x,3 @4p,2 x l 1i @26,2 @9,3 9 @8,8 a 17 v \
18 @ld,3 -3b @by,7 @b,3 -9 @ay,7 18 @ld,3 @bl,2 @c,3 @bl,3 @lo,5 @n,6 v 19 @10,3 -15 @d,7 @1b,5 p @cw,6 @10,3 -14 @1b,6 o @b,3 @n,8 17 v @cl,3 -3e @by,2 \
@cl,2 -8 @cw,4 @m1,2 @ca,2 h x @3,1 f @5,2 @h,2 -p -jra01 w v e 19 @a,1 -p @2,1 x @cr,3 @c,1 @d2,3 @9,1 -o @b,3 @9,1 @b,3 m 12 q n @13i,4 -g625h -8b \
@2kp,4 @1dn,2 g 14 s @4,1 -f @1dc,2 @5,2 e @2hn,2 h @2hn,2 r 16 t @a,1 -14 @f,2 @5,2 @q,3 16 @q,3 @l,2 g @l,2 @8,2 -6 @8,5 13 @2la,3 -3f @1ed,3 14 @1g1,2 \
@1il,3 -a r @1eb,2 @2lo,2 m o 16 @1es,2 @2,1 w -hypgp -a @qy,3 14 @2kb,3 -2o @2k6,2 @5,2 -6 @18,2 @2km,4 @6,2 @2jz,5 14 @2kb,3 -11 @c,4 @n,3 @2km,5 @n,6 \
@tl,3 @8,2 -14 @o,6 n @b,3 -8 @6,2 @b,5 16 @10,3 -12 @n,7 @1b,5 @n,6 13 v @3c,3 -3h @2y,2 14 @2l2,4 o 14 @9,1 -k @b,5 @3c,1 w v @3l,3 -o @2,1 x 16 @2m0,2 \
@c,1 x @b,3 -l @b,3 @9,1 @b,3 q n @ni,4 @55,1 -3r @5j,2 @5,2 @1mj,3 18 @6e,4 g @5,2 @b,3 @mu,3 @1kd,3 @6b,3 @c,2 h 19 @i,2 @b,3 @n,4 h 17 @5r,3 -2u @1k,1 \
@1ki,4 @5,2 @b,3 @1ki,5 @b,2 n n @cl,4 @3l,2 -2t @3q,4 @3v,3 @5z,5 @41,6 18 @4d,3 -13 @c,7 @4o,8 @5,2 @cl,4 @8,2 -15 @o,7 w @2g,1 -7 @9j,4 @ci,3 @k,4 o \
@x,4 p @b,3 @6j,2 o 10 -jraeb @18,3 17 v o 18 @2t,1 -3k @2,1 y @4x,2 @8,3 @92,2 y 18 @93,2 @56,2 v o 19 @5t,3 @k,4 @8,2 @k,3 @j,2 12 q p @c2,3 -g63ql -7p \
@1ng,2 @5,2 @2om,3 r @1nl,7 @b,2 x 13 @2op,3 -2i @2n2,7 @b,3 b @b,6 m p @az,3 @2q8,3 x 14 @1nw,2 @11,2 @2oj,3 @2pd,2 h v @1c,2 -i @1h,3 @h,8 -hypv1 h 13 \
@2op,3 -2z @1c,4 @2p0,2 l @b,3 @1n,2 m @5,2 c @5,1 n q p @8n,3 @w,1 -2v @1ox,7 r @1ox,3 @17,1 y 19 @3,1 @5,2 z 17 r -g64j5 -2k @y,2 z @13,2 @8,2 c @8,2 y \
@16,2 p @7t,3 @n,1 -2u @u,2 @5,2 1 @5,2 v @10,2 -1 @15,4 @b,2 z 17 @26,3 -2l @v,2 11 -hyqnj @3t,2 n v @6,2 @2h,2 @b,3 c -hyr1t o"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block072
