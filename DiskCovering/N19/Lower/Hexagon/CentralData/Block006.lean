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

/-! Deterministic central-range partition subtree with 1341 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block006
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (1 / 8), (117857142857 / 200000000000)], ![(723 / 800), (3 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4158, "19 2 7v0p0sm3 cre66i9s 0 ut zk 1 5 w 2 1x7stch5 36ujjmkg 0 8df 9vk 1 9 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 0 gxh jr4 1 h 3k 1 j 3k 0 y1l 13i8 2 \
3tnwwrm3 6dp3394w 2 7rxy539b @13,1 2 1kanwzl5 2jvmu3nk 1 b 1s 1 l 3k 1 n 3k 0 6nt 7wg 0 xob 13i8 1 19 74 1 1b 74 0 wxr @x,2 7qekp8kx @1x,2 8qp 9vk 0 har \
jr4 0 yev 13i8 0 ys5 @o,2 13 74 0 ho1 @c,2 713 7wg 1 z 74 0 zip @f,2 x 74 2 r83w6l5 19xtf1ts 1 11 74 1 15 74 1 17 74 2 40l3e3nt @26,2 3z1py8zf @3,2 \
1zwpc35t @33,1 2 1mg6qdqh @29,1 2 85sb3rcr @2f,2 zkib2wt @33,1 2 82pk81zz @1r,2 1 2 3 4 5 6 7 -jr0vp ri -ljn05 1g 7 -jr1o9 -b @2,1 1h 6 7 @9,1 -1b @b,4 \
-a -ljnsp 1h 5 6 8 @a,1 -12 9 @3,1 1h @2,1 o 8 @d,1 -y 9 @3,1 1i @2,1 o 6 8 a @d,1 -22 @f,2 @5,2 t b @6,2 @2,1 r 8 a @j,1 -1o @l,2 @5,2 u c -ljnsn o \
-ljo6x n 4 5 d 7 -jr2gt -5y @2,1 1i 7 -jr39d -d @2,1 1j @b,3 -1b a @3,1 1h @2,1 p @e,2 -11 a @f,2 @2,1 p 5 d 8 @d,1 -1q 9 @3,1 1j -ljol9 o 8 9 @e,1 -10 \
@2,1 o @5,2 w @5,2 d 8 @10,2 -22 @i,2 a b @4,1 v @2,1 r @5,2 -3 @2,1 s 8 @19,2 -1s @19,2 a e -jr39b v -jr3nl m e -ljpdr 3 @5,2 3 4 f @43,3 -83 g @44,2 \
@36,2 7 @2y,1 -x g @47,2 @3r,3 7 h @d,1 -20 @2,1 p @5,2 r i @6,2 @2,1 q 7 h @j,1 -1n @2,1 p h @3p,2 s @3p,1 m @5,2 3 @5,2 f 6 8 @1c,2 -2f j @4j,3 q g \
@4p,2 3 @13,2 @5,2 -3 -nc94l r 8 g @t,2 -1o @4n,2 @5,2 2 @y,2 @b,3 8 @19,4 @b,2 n 6 8 h @16,2 -2q @10,2 @5,2 @10,3 h b @4,1 2 k @7,2 @2,1 c b l @4,1 -e \
@6,2 @5,2 f @5,2 8 @2i,3 -20 @1k,6 n @b,3 7 @b,3 -nc9x3 1 @5,1 o 4 f d 7 g @5a,1 -5z @2,1 o @5,2 t @54,1 p 7 g @5x,3 p @5,2 u @5,2 d 7 h @i,1 -21 m @6y,2 \
@5u,2 h i @4,1 2 @6,2 @5,2 -2 @5,2 7 h @p,1 -1r @5x,2 q @5s,1 l h @6,2 8 @63,4 4 @5,2 f d 8 g j @r,1 -2f @t,2 @5,2 @y,3 g @74,2 3 @74,2 @79,6 g @11,2 -1s \
@74,7 g @6,2 9 -ljps1 n @5,2 2 @5,2 d 8 h @16,2 -2q @1b,5 l @6,2 @2,1 d h b k @5,1 -a @2,1 c @5,2 g @5,2 b @i,2 -f @i,2 l n -ljol7 f -ljozh n @5,2 -a \
@5,2 8 h @1g,2 -2r @1g,1 @1w,4 @1l,2 @b,3 8 @1w,6 o 2 3 o 5 6 p @d1,2 -7p q @3,1 n @2,1 s 9 r @7y,3 s @5,2 -4 @6r,2 p @dd,2 -1o @cn,4 m 9 @6,2 9 @6m,4 \
@6b,2 n 6 p a @13,2 -2s @7v,2 @5,2 @7v,3 a @7q,2 3 @2,1 s r s @4,1 @19,2 c @5,2 g @5,2 p a @7s,7 @16,3 @b,3 @9c,2 @7s,6 5 6 t 9 u @u,1 -2f @17,2 @5,2 -4 \
v @6,2 @2,1 b 9 w x @5,1 -7 @1b,2 @5,2 g y -nc94j c -nc9it o w @l,2 -15 @9,4 p v @6,2 -8 @f,2 @5,2 -d @b,2 t 9 @1n,2 -2p @1n,2 @5,2 0 -ncabd o @b,3 9 \
@6,2 @b,3 w @6,2 @2,1 t 6 t a u z @1d,1 -3q @1r,2 @5,2 @1r,6 u @2a,2 -14 @9,5 s @1r,7 -c @1r,2 a w z @8,2 -x @8,2 @24,5 @b,3 -9 @b,7 w @10,3 -15 @c,7 \
@b,3 @n,8 t a @32,3 @2r,3 u @2s,2 @2,1 t u @9,1 -5 @2u,2 a c w @a,1 -k @c,2 @36,2 @c,3 @b,3 -t @b,4 -4 @b,2 o 5 d p 9 q @9j,1 -6x @b6,2 @5,2 -4 @5,2 9 \
@ac,2 4 @6,2 @5,2 @b,2 t p 9 @bm,2 -1t @bh,1 @9f,4 @bm,2 9 @6,2 b @a1,4 @bm,4 p a @16,2 -2t @1b,4 @cm,3 a @1b,3 z @7,2 @bg,2 r @4,2 -g @bg,2 @5,2 @br,3 p \
a @14,2 -24 @ba,6 m @b,3 a @d6,7 5 d t 9 u @u,1 -2e x @2h,2 @z,2 u @ln,2 -h @1a,2 @5,2 @1a,3 9 w @i,2 -7 @7,2 x @cx,2 h @cx,1 o @5,2 -c @5,2 w v @7,2 -15 \
@c,6 p v n -ncapn -8 @6,2 @5,2 @n,3 t @3o,3 -2t @24,4 1 @de,2 @3z,5 n e w @c,2 @2,1 u w @9,1 -6 @2,1 u d @8z,4 @1y,1 -3r @20,2 z @20,a u s @20,7 -b @5,2 \
@b,3 @20,8 a w z @8,2 -w @o,3 @d,4 @b,3 -7 @o,4 -d -ncb3x p w s @7,2 -16 @10,5 @c,2 @b,3 -8 @6,2 @n,5 t @5f,3 -2u @36,2 e u @30,4 u @30,4 a @3c,3 -k \
@3c,4 -5 @c,2 @b,3 -u -ncbi7 @b,6 3 o f 6 p g q @ca,1 -9j 10 @nw,4 q 11 @4,1 -f @6,2 @5,2 @nw,3 g r @i,2 -9 @7,2 @5,2 @d9,6 r 11 @7,2 -14 @d1,7 @b,3 \
@c1,2 @b,5 o p @q7,3 -2o @gv,4 @oy,3 g @6,2 8 @be,1 n c r @h7,2 @2,1 s r @bp,3 s 6 p h q @qb,2 -3m @1x,2 k @18,2 f @1o,7 q l @7,2 -13 @7,1 n @5,2 -b @h,2 \
@b,3 @20,8 h r @10,3 @fc,2 @d,6 @b,3 @ep,8 r @10,3 @3b,2 @c,6 @1b,a p p h @fc,3 q @if,2 @2s,2 c q @9,1 -r @33,2 q @33,4 h @3f,3 -l @3f,7 @b,3 @n,3 @b,4 t \
f 6 t g u 10 @1j,2 -3c @1z,7 @b,3 @2m,8 u @5m,3 @hy,5 @39,3 @5x,5 @n,6 g w @10,3 @j9,8 @1b,7 -p4v8z @b,2 q w @10,3 -16 @c,7 11 @6,2 -a @6,2 @b,3 -p4vn9 p \
t g @j4,3 -2p @32,2 @j4,2 @32,3 @b,3 @is,3 @b,5 g @j4,3 @40,2 @j4,6 @b,3 -u @b,6 u 6 t h u @6a,3 -3s @2o,7 @6l,7 @2c,3 p u @6a,3 @3z,7 p l @2o,4 @n,3 \
@b,3 h w k @8,2 -y @10,7 @b,3 -9 @37,1 @3c,3 -e @5,2 w @10,3 -16 @c,4 @3o,3 @b,3 @n,2 @y,4 @g,2 t h @3o,3 -2q @3o,7 @3z,b h @3o,3 -m -p4w1j @3o,3 -3 \
@3z,4 l @40,3 d l @f,1 g @2,1 d @h,2 -g l @i,2 @2,1 d o f d p g @m7,2 -7c 10 @m1,4 q 11 @xh,3 c @5,2 g @hu,2 c @hc,2 @ek,3 @a,1 -x @l6,2 10 @d,2 g @iu,7 \
r 11 @7,2 -14 @iu,7 @b,3 @iu,2 @ih,6 p @104,3 -2s @my,7 @10f,5 o e r @c,2 @2,1 t r @ku,5 @en,4 @1y,1 -3o @2a,5 k @1g,6 @23,4 q @10b,3 -13 @23,6 n @b,3 \
@23,5 @2e,3 h r @10,3 -y @d,7 k @nl,4 @2r,4 @ka,2 r l @7,2 @3e,4 @c,4 @b,3 -9 @kx,4 @b,3 p h e q @o9,2 @2,1 s q @k5,3 t @b,3 -r @39,2 @b,5 h @3l,3 -l \
@3l,4 @l3,4 @b,2 -s @l3,1 @b,6 f d @et,4 @2p,2 -3d @nz,7 10 @qa,8 @22,1 o u 11 @7,2 @ox,2 @c,6 @b,3 @nm,5 @2p,3 @et,3 @8,2 -y @d,7 @1b,4 @oa,7 w @10,3 \
-16 @n,7 @1b,b t g @os,3 -2u @3d,2 @os,2 @3d,4 @b,2 -t @og,2 @p3,5 g e w @a,1 -k @os,5 -ncbwh u @b,3 @p3,4 @9,1 @b,2 v d @et,4 @1l,2 -3u @37,2 @1q,5 \
@6o,4 @2o,7 u @6d,3 -15 @2d,7 @6o,b h w @10,3 @3z,8 @b,3 @o,2 q @1b,4 q w @10,3 -17 @c,7 @1b,5 @b,5 p t h e u @2z,1 -2u @71,2 @3z,3 @3c,3 @b,2 @7c,3 u \
@3c,3 u h @3o,3 -l @3o,7 @3z,8 -4 @n,2 1 2 12 4 5 13 7 -hyhxh -gd -jr41x 1j 7 -hyiq1 -f @2,1 1k 13 7 @9,1 -1a a @c,2 @2,1 p @e,2 -13 a @f,2 @2,1 q 5 13 8 \
9 @e,1 -1q @g,2 @5,2 w @5,2 8 9 @m,2 @2,1 p 9 -jr4uh w @2,1 q 13 8 @13,2 -24 @2,1 q a b @4,1 v @2,1 t @5,2 -4 @5,2 8 a @m,1 -1w @o,2 a 14 -jr4uf w -jr58p \
m @5,2 4 @5,2 4 5 15 7 -hyjil -6e @2,1 1l 7 -g5y6p -h -hykb5 1m @b,3 -1b a @3,1 1m @2,1 q 7 @c,1 -17 @e,2 5 15 8 9 @b,1 -z @d,2 @5,2 x @5,2 8 @i,2 9 @3,1 \
1o @2,1 q 15 8 @x,2 -24 @f,2 a -jr5n1 x b @3,1 q @2,1 u 8 a @j,1 -21 @2,1 r @5,2 x 16 -hykb3 r -hykpd m 12 4 f 13 7 g @2u,1 -8a @37,2 @5,2 u @4f,3 g \
@3u,3 q g @34,1 u @3u,3 7 h @g,1 -21 m @o,2 @2,1 s h i @4,1 2 @6,2 @5,2 -2 @5,2 7 h @p,1 -1v @3p,2 q @3p,1 l h @6,2 9 @40,4 5 @5,2 f 13 8 g j @r,1 -2f \
@t,2 @5,2 @y,3 g @51,2 3 @56,4 -3 11 @c,2 @2,1 d 8 g @z,2 -28 @1a,2 @14,5 @b,3 a @5f,7 13 8 h @19,2 -2r @13,2 @5,2 -3 l @6,2 @13,2 h b k @5,1 -a @7,2 k \
-ljq6d f @2,1 d b l @4,1 -f @6,2 @5,2 f 17 -ljq6b e -ljqkl n 8 @2x,3 -2w @1i,6 n @38,5 n 14 -ljqyv @78,4 f 15 7 g @5w,1 -6g @2,1 r @5,2 v @70,3 g @5q,1 \
-16 @6g,2 @5,2 w @60,2 15 7 h @g,1 -22 m @o,2 @2,1 t h i @4,1 2 @6m,1 t i @3,1 -3 @6r,2 7 h @p,1 -20 @r,2 h @6p,2 w @6p,1 l @5,2 6 @6u,2 f 15 8 g j @v,1 \
-2f @q,2 j @v,3 t g @7s,2 3 @b,2 @5,2 @16,3 8 @1x,2 -21 @7s,5 g 16 -jr6fj b @6,1 n @5,2 4 -jr6tt n 15 8 h @13,2 -2s @18,6 u h @13,2 @2e,2 @18,4 l @6,2 \
@2,1 e 8 h @y,2 -2e @19,2 @5,2 5 @13,2 @b,3 b @6,1 @b,6 2 12 o 5 13 p 9 @8r,2 -7t @65,2 @5,2 @ck,3 9 r @4,1 4 @6,2 @5,2 -4 @5y,1 u @dj,3 -1x @5k,2 p \
@5f,2 9 @6,2 c @5q,3 @5,1 3 @7j,3 p a @13,2 -2t @18,5 @x,1 t a r @4,1 4 z @14,2 @77,2 r s @4,1 -h @6,2 @5,2 g @5,2 p @e7,3 -29 @8s,7 @b,3 b @7a,4 @1k,2 n \
5 13 t 9 @15,2 -2e @19,2 @5,2 -5 v @1f,4 9 w x @5,1 -8 @7,2 @5,2 h @5,2 w @i,2 -i @6,2 @5,2 i @94,2 c @94,1 p t @33,3 -2z @1j,7 9 @6,2 c -ljrd5 o @5,2 2 \
@5,2 13 @1fl,4 @z,1 -2y @2,1 c @5,2 i @5,2 u @36,6 @1d,2 h @1d,1 o @5,2 -b @5,2 a w @o,2 -w @a,2 d @a,2 z @6,2 -7 @1y,2 @5,2 -c @5,2 w @x,3 -17 @c,7 @b,3 \
@n,8 t a @2a,2 -2z @2a,1 @2q,4 @5,2 @b,3 @2q,4 w @2r,2 @2,1 v w @9,1 -7 @2,1 w o 5 15 p 9 @8g,1 -7i @hr,2 @ht,3 9 r @4,1 4 @2,1 v @5,2 -5 @5,2 p @ip,2 \
-22 @bd,2 9 @8l,2 z @91,4 @a4,4 p a @y,2 -2u @10,2 @5,2 -4 @5,2 a @15,b a @v,2 -21 @a1,6 m @b,3 d @a1,4 @1b,3 5 15 t 9 @av,2 -2e @w,2 @5,2 @11,3 9 w @4,1 \
6 @6,2 @5,2 -5 v @6,2 @2,1 d t @2f,3 -2f @z,2 @14,5 @b,3 e @b,4 3 @5,1 o 15 t a @19,2 -2z @1e,3 s @1f,3 d @5,2 @f5,2 e a w z @5,1 -9 @c,2 @5,2 j -ljrrh d \
w @i,2 -i @6,2 s @3,1 i @2,1 e t @2x,3 -2g @1d,2 @1i,5 @38,5 @b,6 12 o f 13 p g @bv,2 -8y 10 @bw,2 @8d,2 q 11 @4,1 -g @8p,2 @5,2 @a9,3 g r @i,2 -a @7,2 \
@5,2 h @8i,5 r @l,2 -15 @9,5 11 @84,4 @9c,6 p @lg,3 -2x @co,3 @jn,3 n g @6,2 @lr,2 o 14 r @8g,2 @2,1 u @83,2 13 @15o,4 @1d,1 -2w @2,1 e k @15,2 g @l3,2 \
@5,2 -a @1a,2 q l @7,2 -14 @c,6 n @b,3 @1x,8 h r @10,3 -y @d,7 @b,3 @o,8 r @10,3 -15 @b1,4 @c,3 @b,3 -8 @bc,7 p h @2x,2 -2y @e2,3 q @39,2 @2x,2 @qi,2 \
@b1,2 u h @39,3 -k @c,2 r @a,1 -6 @c,2 @b,3 -r @b,7 f 13 @15f,4 @1g,2 -3d @28,7 @b,3 @2j,8 u @5g,3 @2j,2 @c,6 @5r,a @15f,4 @3u,4 @2w,6 @1b,5 @f6,7 @10,3 \
@f6,8 @1b,5 @f6,7 g 14 u @f7,2 @eq,2 @6m,2 @8,3 @ey,3 @6v,3 @2,1 v g @fa,3 @3x,2 w @fa,4 v @b,3 -t @fl,4 @3x,2 v 13 @15c,4 @1i,2 -3w @2y,7 @b,3 @5s,8 u \
@64,3 -16 @6f,c q @n,5 h w @10,3 -z @d,7 k 17 -nccar @o,4 @5,1 -d @5,2 w l @7,2 @3w,4 @5,1 @n,2 @9c,3 @n,2 -nccp1 @b,4 @5,1 q t h @3o,3 -30 @3o,7 @b,3 -s \
@b,6 w h @3o,3 -l @3o,7 @3z,a w o f 15 p g @id,2 -7m @ii,4 @sm,3 g @ii,3 10 @h1,4 r 11 @4,1 -h @6,2 @5,2 h @g6,2 p @tv,3 @hc,5 @ir,3 @b,3 c @fj,4 @k2,5 h \
q k @u,1 -2w @11,2 @5,2 @11,3 q @tz,2 @1c,3 @5,2 @b,3 h r @i,2 -a @n,4 i 18 -ljrrf d -jr619 o r l 18 -jr5mz -15 @7,2 @c,2 -b @5,1 p l @6,2 -7 @b,7 p \
@uv,3 -33 @jq,6 o @v6,5 @2e,5 @3z,3 @bw,4 @1n,1 -2j @1s,2 @5,2 @iz,2 d u @3r,3 @6,2 11 @ja,2 @23,4 @bb,4 @a,1 -y @jk,2 @5,2 @f,3 e -ljs5p @b2,3 @7,2 -18 \
@7,2 @27,3 @5,2 @b,3 -7 @b,7 t @4l,3 -35 @27,7 g 16 -ljsjz @4w,2 p @5,2 3 -ljsy9 p 15 @ah,4 @x,2 -32 @3k,7 @b,3 @1d,8 u @47,3 -17 @c,6 o @4i,4 @n,7 h w \
@10,3 -y @d,4 -c @5,1 q @1b,8 @b,3 w @10,3 @3b,8 @1b,5 q @n,5 t h @2v,2 -36 @30,3 u @ng,2 @8,1 w @8,1 -7 h 16 w @3f,2 @9,2 @3c,1 -7 @8,3 @h,3 @8,2"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block006
