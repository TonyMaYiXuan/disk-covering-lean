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

/-! Deterministic central-range partition subtree with 1674 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block032
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (7 / 16), (117857142857 / 200000000000)], ![(2653 / 3200), (1 / 2), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨5193, "1l 2 7v0p0sm3 cre66i9s 0 3wr 4xs 1 f w 2 1x7stch5 36ujjmkg 0 1iz 1z4 1 t 1s 2 y821pkh 1lf9rta8 0 f33 jr4 0 fgd jr4 1 1l 3k 2 3tnwwrm3 6dp3394w \
1 1n 3k 2 7rxy539b @10,1 2 1kanwzl5 2jvmu3nk 0 uq3 13i8 0 v3d 13i8 1 v 1s 1 1p 3k 1 1r 3k 0 805 9vk 0 ftn jr4 0 vtx @l,2 38l 3y8 0 w77 @6,2 wkh @r,2 35 \
74 0 19b 1kw 2 7qekp8kx @19,1 1 37 74 1 39 74 1 3b 74 2 40l3e3nt @1r,1 2 3z1py8zf @3,1 0 tzj @u,2 uct 13i8 2 1zwpc35t @2o,1 2 zkib2wt @2i,1 2 1mg6qdqh \
@20,1 2 82pk81zz @26,2 85sb3rcr @3,2 439zwuch @r,2 41qmgzo3 @r,2 1qdd 270g 2 2195lgi5 @o,1 1 3d 74 1 3f 74 1 3h 74 2 80ei29zf @o,2 1ldfbont @2x,2 1qqn \
270g 0 1r3x @3,2 1rh7 @3,2 crp fsw 0 1s7r @6,2 1sl1 @3,2 1syb @3,2 1tbl @3,2 1 2 3 4 5 6 -go20l 1ah 7 -gmo8p 1e @2,1 1d 6 -gpgl1 -10 7 -go2t5 1f @2,1 1e \
5 6 8 -if9kl -1w @2,1 1e 8 9 -idvsp 3 @2,1 w 9 a -idvsn i -idw6x r @8,1 6 @k,3 -20 @k,3 -ifad5 4 b @c,1 1f @5,1 x 4 5 c 7 -gmp19 -5i 9 -glagt 1e @5,1 x 7 \
9 -glb9d -x @2,1 x 9 d -glb9b i -glbnl q @5,2 7 @5,2 @q,3 -2n @2,1 1f 7 -gmptt 0 b @n,1 1g @5,1 y 5 c 8 9 e @14,1 -2t -ici0t q e @k,1 7 -idwl9 q 9 f @9,1 \
-7 @b,2 f @9,1 7 @5,2 8 9 d -icitb -1m -ib4n5 q @5,2 7 -icj7l r @b,3 -7 f @c,1 r @2,2 @8,2 -l @e,1 s c 8 b @x,1 -2t @2,1 y b @13,2 i @2,1 r @17,2 8 b \
@m,2 -w @10,2 d -idxdr @15,3 @b,3 -8 @x,2 @b,4 s 3 4 g @4x,2 -8l -gphdl 1g 6 -gqv5h e @5,1 1h g 6 8 -igo51 -m @2,1 @4f,3 5 @2,1 1f 6 -ii2ph -13 8 -igoxl \
1k @2,1 1f 4 g c 7 -go3lp -4n @2,1 1f 7 -go4e9 1 @3r,1 1h c 7 -gpi65 -10 @2,1 @b,3 2 @2,1 1h g c 8 -ifb5p -20 h @2g,1 1g @5,1 z 8 h -idxdt -w @2,1 z h \
@27,2 j -idxs1 s @8,1 7 c 8 -igpq5 -23 @k,1 1h 8 -ifby9 3 i @c,1 1i @5,1 10 2 3 j 5 6 k 9 -k52k5 -9u -k6h4l w 9 l @6,1 j @2,1 q l @9,1 6 @5,2 k 9 a \
-k53cn -1i -k3p6h r @5,2 5 -k53qx s @b,3 -8 @b,1 s @b,5 6 k @t,1 -2w b @3,1 1f @2,1 x k b @g,2 -s @g,2 -k6hx5 5 @8,3 k @8,1 t a -k6hx3 4 @5,2 5 6 m 9 n \
@1n,1 -3o @1p,2 @5,2 @1u,3 9 o p -lwa45 -6 @2,1 g @5,2 b @5,2 o @3,1 -a @2,1 q m @2b,5 t @5,2 @17,3 9 a -lwawn -8 o -luwqh u @2,1 r @8,2 -o -lwbax u 6 m \
b n @2b,1 -32 @2,1 r @3d,2 b o -lxool k @2,1 r @2,1 @h,3 @13,2 -r @13,1 u @18,4 u b @10,2 -9 @10,2 @5,2 3 @5,1 v j 5 c k 9 q p @9g,1 -6j @2,1 g p r \
-k3pkr a -k3pz1 s -k3pkt -b q @b,1 -a @6,2 r @2,1 g 9 l @i,3 -n @i,1 t @5,2 -c @n,2 @b,3 -i @b,6 t l @u,2 -13 @2,1 h s @1a,4 t @8,1 -c k 9 d q @9l,1 -24 \
-k3qdb r q @aq,1 0 -k2c75 s d @8,1 -l q @9r,2 -k3qrl r 9 d l @a,1 -y -k2bsv s l @i,1 @k,4 @b,2 -m @2,1 s l @l,1 @b,2 t c k b q @8t,1 -3r -k5459 r @5,2 7 \
@5,2 b l t @5,1 -7 @2,1 h @1v,2 b @5,2 l @3,1 -b @2,1 s k b @1r,2 -1n @13,1 @1w,3 6 @5,1 t @b,3 -8 @1f,2 t @2,2 @8,2 -n @5,2 5 c m 9 n @3m,3 -3q @3m,7 \
@b,3 -j @6,1 u @5,2 -d @5,2 n @3s,3 -15 @c,7 @b,3 @n,8 9 o p r -lux4r -1h -ltiyl u @5,2 -d -luxj1 u @b,3 -j @b,1 v @5,2 -e @b,1 v o s @7,2 -16 @i,2 @n,5 \
@b,3 -j @i,2 @n,5 m 9 d n @4v,1 -2z @4x,2 n @4k,1 1 @4m,2 d n @38,1 -o @4x,2 @b,5 9 d o -ltjcv -z @2,1 t o -ltjr5 1 @2,1 t d o -luxxb -p @2,1 @b,5 u c m \
b n @54,2 -3y @59,3 @31,2 b @31,2 @8,1 -d n @3,1 -a @6,2 s @g,2 b o t @28,2 -o @28,2 -lwbp9 -e @8,3 c @2r,2 -lux4t -d o u @c,1 -b @2,1 h @5,2 b @2,1 i m \
b @2i,3 -25 @2i,3 @5t,1 1 @60,6 u b @2c,3 -8 @2c,3 -luybl 2 @2,1 t d @8,1 -o @5,1 v 3 j g 6 k -k7vp1 -9f @2,1 1f k h @eg,1 6 @2,1 y @5,2 j @5,2 @h,3 -25 \
@h,3 -k7whl 7 @2,1 1i g 6 m h @cy,1 -24 @d,1 y h @cz,2 -lz391 x m h @f7,2 -q @cs,2 @x,1 4 h a -lxph3 k @cp,1 w -lxph5 3 6 m @q,1 -2a @n,1 1h m @13,1 9 \
-lz41l 1j j g c k h @9y,2 -4t @9y,2 -k6ipp 7 @9p,3 k @4c,2 @8,2 k h d -k54xr -w -k55c1 t @5,2 7 @5,2 @b,3 -9 @3j,2 @5,2 6 @b,1 u c k @r,1 -32 i @3,1 1j \
@2,1 10 k i -k54xt -v -k6ji9 10 i @l,2 k @l,1 v @8,1 6 g c m h @5y,2 -35 @1l,2 @5,2 @bw,2 t h o @5b,1 -7 @2,1 s @5,2 7 @2,1 t m @1o,3 -1o @1o,1 v @5,2 5 \
@13,2 h d -lwchr -9 @51,1 w @5,2 5 @5,2 c m @1x,2 -39 @1x,2 i -lxq9p l @2,1 10 m @1x,3 -u @u,2 @27,1 6 i @r,2 l -lwcw1 x -lwcht 5 1 2 v 4 5 w 7 9 x \
-espxh -g4 -gjxhh q x -eu4hx 7 -glc1x r 9 y @9,1 -8 p @3,1 r @2,1 h y @c,1 -a s @8,4 7 9 z -gjy9z -29 -gjyo9 p @5,2 a @5,2 9 z y @7,1 -6 @2,1 s y -gik3t \
-2 @2,1 s @h,2 -j y @i,1 q @2,1 s w 7 b @16,1 -3h @2,1 z b @1c,2 j @2,1 q @5,2 8 @1v,2 7 b @s,2 -1r @1e,3 -glcuf @1e,2 q @b,3 -7 @6,2 @b,2 9 @5,1 r 5 w 8 \
9 e p 10 -gjxhf -3l -gjxvp q @5,2 -9 @5,2 p 10 -ib51f -g -ib5fp r @5,2 -a @5,2 e @2y,2 -11 @2y,2 s @c,2 a @h,4 -9 @5,2 9 f @u,3 -1g @d,7 @b,3 -h @15,6 s \
f @10,3 -12 @1h,7 @b,3 @n,2 @5,3 @n,3 8 9 z e @2w,1 -32 -ib5tz s e @47,1 -1 -i9rnt s @b,3 -k @b,3 @35,1 -1 -ib689 s 9 z f @a,1 -y p -i9r9j t @2,1 h f p \
@p,1 -j @2,1 i @5,2 b @2,1 h @k,3 -12 @2,1 t f @u,1 -2 s @c,1 t @j,2 w 8 b e t @50,1 -44 @2,1 h t -icjlx a @2,1 h e @6t,2 @5,1 s b f t @2e,2 -8 @2e,2 \
@a,1 -a @8,3 @42,2 s 10 -icjlv @3e,4 u @f,1 -12 @w,2 @5,2 @11,2 i 8 b @2r,3 -2a @2r,6 t z -ickef -k @8,2 r @8,2 b @2f,3 -z @k,2 @2f,2 @k,4 @b,2 -l @2q,4 \
@b,2 u 4 5 11 7 9 x p 12 -ercy3 -7r -erdcd @5,3 -7 @5,2 p 12 -giki3 -f -gikwd @5,3 -8 @5,1 q x s @i,2 -10 @i,2 -esril -7 s @f,2 a @k,4 -7 @5,2 9 y @8,3 \
-1e @x,7 @18,b y @10,3 -10 @7,2 @5,2 -9 @5,1 r @b,3 -g @b,4 @n,3 7 9 13 x -erdqn -35 -gilan s x -epzkh -3 p -gh74h s @2,1 i @e,3 -z @e,3 -ere4x -3 -gilox \
s 9 13 y p -gh6q7 -w @d,1 i @5,2 a @2,1 i y @u,2 -l @u,2 p 14 -gh74g b -gh7bl d @8,1 5 13 y @n,1 -11 s @3,1 t @s,2 y @1f,2 -l @16,1 j @5,2 b @5,1 i 11 7 \
b x t @3v,1 -41 @2,1 h t 12 -gjz2j @3x,2 q -gjz2l -8 x @b,1 -a u @6,1 s @2,1 i b y @i,3 -q @3a,2 @5,2 @3f,3 @b,3 @3f,4 @5,1 @42,4 u @7,2 -11 -gjzgt r \
@15,2 @8,3 a @8,2 @v,3 @5,2 7 b @3l,3 -36 @3l,6 t 13 x -essb3 -i -gjzv3 t @b,5 b @36,3 -y @35,2 y @a,1 -3 t @d,2 @35,2 @e,3 -12 @2,1 u @e,3 @2,1 u 5 11 \
@et,4 @5o,2 -4g @64,7 p 12 -i9s23 -g -i9sgd r @5,2 -9 @5,2 e @6g,3 -12 @3c,3 @6r,6 @n,9 9 f @10,3 -1g 15 -i8dvw r -i8e31 d @8,2 -m @g,2 p 12 16 @s,2 @2,1 \
f @h,2 c @h,1 e @h,2 -n 15 -i9sgc @p,2 e f @1c,3 -1g @1c,7 @1n,5 @5,3 -a @5,2 8 9 13 e p 17 -gh6q6 -38 -gh6xb d @7m,1 5 p 17 -i8ea6 b -i8ehb e @5,2 5 \
@5,1 d e @7s,3 -z @7s,1 e @5,2 5 @7x,2 p 14 -i8eog -2 -i8evl d @5,2 5 @5,1 e 13 e @84,2 -1g @2,1 j s -i9sun b @2,1 i e s @u,2 -l @8r,4 s @r,2 c @w,7 9 13 \
f @1x,3 -1u @1s,2 @1x,4 @2g,3 @6,1 -2 @b,7 f @1x,3 -z @11,7 @28,5 e @b,4 d 13 f s @v,2 -1h @v,2 @26,1 5 @8,3 @3g,4 -i9sum @18,4 @29,3 @18,8 @b,3 @18,7 e \
11 @ie,4 @6y,2 -4n @af,9 @73,5 -ib6mj @7q,4 @a7,3 @7q,2 s @a7,5 u @i,2 -h @63,3 @n,2 -ib70t @j8,4 @10,2 -1i @6g,7 @b,3 @o,4 @72,3 s f @10,3 -14 @7,1 t \
@5,2 @n,3 @1b,8 @b,2 t 8 b 13 e @e8,2 -39 @ea,2 t @66,3 j e @b8,2 @ef,3 t -i9t8x b @2,1 j 13 e @k,1 -13 @h,1 u e @bf,2 u @c,1 @2,2 j b 13 f @x,2 -1i @x,2 \
@12,5 f t -i8eoh -l @j,2 t @75,4 e @8,1 4 13 f @i,1 -13 u @16,2 @n,3 @14,2 @n,3 @5,2 c @5,2 v 4 g w 7 h -gmqmd -ae @2,1 z @u6,3 i @sp,2 @8,1 9 7 h @sb,2 \
-11 -gld8p q -glcuh a @8,3 j @8,1 r @so,3 @5,2 w 7 -go56t -2r i @r,1 1i @2,1 10 7 i -gmrex -11 @2,1 11 i z -gmrev @q,3 @8,1 a g w 8 @ov,3 -31 @nz,1 r e \
@q,1 8 -idy6d s h f @9,1 -8 18 @p7,2 @od,2 f @c,1 -a @e,2 8 h @o7,2 -1s -icksp r @5,2 9 @5,1 s @b,3 -7 @nv,2 s @oq,4 -l @e,1 t w 8 i @v,1 -2x @2,1 10 \
@13,3 j @2,1 t @2,1 8 8 i @m,2 -10 @m,2 z -idyyv @15,3 @b,3 -8 @b,4 8 @5,1 u 4 g 11 7 h @k1,2 -74 @k0,2 x -eu631 8 -gldn1 s h y 18 @jb,2 @ka,2 @5,2 a \
@2,1 j y @f,1 -a 19 @n,2 @5,1 j 7 h 13 @j1,1 -2g x -esspd q -gk09d t @8,2 -i @5,1 r h 13 y @7,1 -6 @ji,2 y @a,1 -2 @jt,3 @8,1 -j @8,2 s @2,1 u 11 7 i \
@1r,2 -3o @17,1 t @2,1 9 i @1i,2 j @8,2 @5,2 9 @5,2 7 i 13 -glefj -1y @1c,2 @5,2 b -glett s i @16,2 -8 @15,2 @b,3 @5,2 g 11 8 h e 18 @bq,2 -3v @bq,1 \
@bv,5 s @b,2 @af,1 -i @bq,2 @bv,5 e @34,2 -13 @1r,2 19 @c,2 b @c,2 -ib6ml -a h f @r,3 -q @r,4 -a @5,1 t @12,5 @bx,4 @5,2 f @x,3 -14 @7,2 @x,2 @15,5 @k,6 \
8 h 13 e @2q,1 -3b -ib7f3 @bj,3 -2 @bi,2 @b,3 -k @b,1 v e @4h,2 -ib7td u h 13 f @a,1 -10 @b0,2 f @l,1 @n,2 v @b,3 -l @n,2 f @l,1 @b,3 11 8 i e @2x,1 -3v \
1a -icl71 t @2,1 k @8,2 -b @5,1 u i f @c,2 -9 @2,1 j 1a @2c,1 b @5,2 f @3,1 -a @h,2 8 i 13 @17,1 -1z @1u,2 t @1u,2 13 -iclzj -k @5,1 t i @1o,3 -7 @1o,5 \
@2,1 w @p,2 -m @m,2 2 v j 5 w @1ol,4 @zr,2 -b5 @135,7 p 10 -k2clf -h -k0yf9 s @5,2 -b -k2czp s q @130,3 -13 @135,7 @i,3 -h @i,2 @n,4 t 9 l @10,3 -1h \
@10,1 t @10,5 @1b,5 @b,3 -c @o,2 l @v,3 -14 @7,2 @10,5 @b,3 -i @b,4 @n,2 u k 9 z q @142,2 -34 @2,1 i p -k0ytj b @2,1 i q @147,6 1b -k0z7s b -k0zex e \
-k0z7t 4 z q -ib5tz -14 s @l,1 t -k2ddz i q @14b,2 @n,3 s @i,1 c @2,1 i 9 z l @16,2 -1h @16,2 @1b,5 l @16,3 -j @16,1 f @m,1 3 @8,3 c @8,4 z l @1c,2 -14 \
@1c,1 h @5,2 c @1h,2 l @1c,2 -j @1c,2 @1h,4 j w k b q @158,3 -4d @4p,1 t @158,2 -b @4u,2 @3e,3 @4u,4 -k3r5v @3u,3 q u @i,2 @5h,3 @h4,1 -b u @f,2 b @43,3 \
@k,2 -k3rk5 t b l @x,3 -1i @4r,7 @6,3 @4r,2 u @4r,5 l @10,3 -15 @10,5 @c,2 @b,3 -j @n,3 @5,1 @5e,4 b @4o,3 -35 @34,1 t q @168,2 -k2ds9 u @b,3 -m @b,4 0 \
@b,2 b z l @a,1 -10 @c,2 l @a,1 @c,3 @b,3 -n @2,1 u @b,5 5 w @1tf,4 @29,2 -4n @7s,6 u @b,3 -i @b,1 @2p,4 @g,2 n @7s,3 @2p,4 @83,9 @3c,6 9 o p 10 -ltk5f \
-1i -ls5z9 u @5,2 -c @5,2 @b,3 -i @6,1 v @5,2 -d @b,2 o s @7,2 -16 -ltkjp @n,4 @5,2 @b,3 -i @b,6 v m 9 z n p 1c -k0yti -37 -k0z0n f @7a,1 3 @8,3 c @8,4 n \
@89,6 @5,2 3 @5,2 @b,3 -2 @b,7 z n @8a,2 -1l @93,2 @8f,3 @5,2 n @8a,2 -i @8f,7 9 z o p -ls6dj -1j @2,1 i @5,2 d @5,2 o p 1b -ls6rs -j -lqseh g -ls6rt 3 p \
@3,1 d @2,1 i z o s @j,1 -17 @l,2 @5,2 c @2,1 j o s @g,1 -j @2,1 j @5,2 c @5,2 w @1vc,4 @4t,2 -4l @4y,7 @8l,b n @85,3 -16 @7,1 v @5,2 -d @5,2 @i,3 @8l,2 \
@b,6 b o t @4t,2 -1k @4t,2 @4y,5 @b,3 -j @b,4 -d @5,2 o @5g,3 -17 @c,3 -luypv @c,3 @b,3 @n,2 w @b,2 -e @5,2 m b z n @8w,1 -38 @2,1 v n t @4e,1 -1 @4g,2 \
@4k,2 @e,3 -o @9c,2 n @9c,3 v b z o -ltkxz -11 @2,1 v o @3p,1 0 @2,1 w @b,3 -q @b,3 -ltlc9 1 @2,1 v j 5 11 @je,4 12 1d @zq,1 -87 @17h,4 d @17h,3 @b,2 -o \
@b,7 p 12 1e @a,1 -u -k0zm3 f 15 -jzlfw d -jzln1 e @b,3 -o @b,7 q @110,3 -1i @18h,2 s @x,1 f @8,2 -o @10q,2 s 12 @o,1 -h 15 -k100c t @z,3 @8,1 -p -k100d \
@k8,4 12 1f @9,1 -1h @17,6 f @b,3 -p @b,4 e @u,2 p 12 1g -jzl1n -v @2,1 @c,6 @b,2 @n,3 g @y,5 l @1r,3 -1k @1r,4 f @1r,5 @25,5 @o,1 @e,5 -q @e,1 u k 9 13 \
q @182,3 -3b @1aa,4 4 @18d,4 -jzlu6 -2 -jzm1b e @5,2 5 @5,2 q @18d,d -jzm8g -2 -jzmfl e @5,2 5 @5,2 13 q @185,3 -1i @1b,7 s @1b,b @18g,5 @185,6 s @1b,a 9 \
13 l @2c,3 -1w @11,4 4 @5,1 f @2n,b l @2c,3 -z -jy7v5 @11,3 4 @11,1 f @2n,4 @b,1 f @b,4 e 13 l @2c,3 -1k @16,2 @1b,4 @2n,6 @b,5 f l @2c,3 -10 @16,2 @1b,5 \
@2n,a f 11 @nk,4 @84,2 -4w @19s,6 t t @64,3 @6a,2 @5,2 -b @5,2 q @19s,8 -b @5,2 u @n,6 -k2e6j -a @5,2 b l @v,3 -1j @10,4 @d,3 @1b,a u l @10,3 -16 @7,2 \
@10,2 @c,3 @b,3 -i @b,7 k b 13 q @19w,2 -3c @1a1,3 -k10en c @2,1 i q @19w,3 -l @67,1 f -i8eoh 4 t @3h,2 d @3m,2 -jzm8h 5 13 q @1a0,2 -15 @t,2 u @t,3 j q \
@1a7,6 -k10sx c @2,1 j b 13 l @1c,2 -1j @j,2 t -jzlu7 @o,3 l @19,3 -l @4q,2 @19,1 4 t @3,1 d @2,1 j 13 l @19,2 -16 @l,2 @1e,4 k l @19,2 -l @19,2 u @n,2 \
@5,2 5 11 @p8,4 12 1h @ce,1 -5a @cg,6 f @b,2 @bi,2 @d3,6 f p 12 1i @l,1 -w @2,1 @cs,3 @n,4 1i @n,2 @y,4 f @b,2 n @cp,3 -1m @a,2 u @cp,7 @e,3 -i @e,2 v \
@e,4 -r @e,2 9 o p 12 1j -lqsln -1i @2,1 f 15 -lqszw f -lqt71 f @b,3 -r @2,1 g @b,5 p 12 1k @a,1 -x @c,7 12 @m,2 -lqszx v o s 12 -ls763 -18 @7,1 u @5,2 \
-c @c,2 @b,3 -i @6,1 w @5,2 -d @5,2 m 9 13 n @by,3 -3f @an,7 @c9,5 @b,6 n @by,3 -10 @by,6 @c9,3 -jy7o0 @c9,6 @5,2 13 n @by,3 -1m @v,2 @6r,1 4 @8,3 d @8,4 \
n @bs,3 @6x,3 @c3,a @78,3 9 13 o p 17 -lqte6 -1j -lqtlb f @5,2 4 @5,2 @b,3 -1 -lpf0v f -lqte7 4 o p 14 -lpf80 -l -lpff5 f 14 -lqtsg 4 @5,2 @b,3 -2 @6,1 g \
-lpf81 4 13 o s @p,1 -19 @2,1 j @5,2 e @5,2 o s -lqtsh -l @2,1 j @5,2 e @2,1 k 11 @rk,4 @6b,2 -4r @6b,1 v @5,2 -c @5,2 @b,3 @bv,4 @b,4 n @7,3 -17 @n,7 \
@b,3 -j @6,1 w @b,5 b o t @5t,2 -1l -ls7kd v @69,3 @5,1 w @b,3 -j @6,2 @69,3 @5,2 o @6r,3 -19 @c,4 @n,2 @1b,3 @n,3 x @n,5 m b 13 n @c7,2 -3g @cc,4 d @2,1 \
j n @c4,2 -l @2,1 k @c9,4 k 13 n @k,1 -18 @2,1 w n @by,2 -2 @by,1 k @g,2 b 13 o t @48,1 -11 @4a,2 @4e,2 o t @45,1 -2 @47,2 @4b,2 13 o -ls7yn -q @2,1 x o \
@9,1 -1 @2,1 x v j g w k h q @1me,2 -ay @1me,2 18 -k3r5x b @2,1 i q @2bl,2 @5,1 s h l 18 @vl,2 -7 -k3rk5 u @a,1 -c @8,3 b @8,4 l 19 @4,1 -b @2,1 j @5,2 \
@y,3 k h z q -ickef -2b -k3ryf @14g,6 z @8,1 -m -k3scp t h @14a,3 -7 @14a,7 @h,2 -n @h,1 v w k i q -idy6d -35 -k55qd t @5,2 8 @5,1 u i l @4,1 -9 @6,2 \
@5,2 @b,3 k i @v,2 -1u @v,1 @10,3 8 @10,2 @b,3 -9 @6,2 @b,5 g w m h n @2y,3 -42 @ze,2 @36,6 @8,1 w @8,1 -d n @31,2 -c @36,6 j h o @l,2 @y9,1 -q @y9,2 \
-luypx -d @8,3 c @8,3 -e o 19 @4,1 -b @2,1 i @5,2 c @2,1 j m h @yg,3 -2d @yu,3 @yg,4 @27,2 -o @5,2 h @ya,3 -7 @ya,6 w z -luzif -q @5,1 x w m i n @3h,1 \
-3c @3j,2 @5,2 @3z,4 o @1g,1 -8 @2,1 v o -lwdad 8 @2,1 v m @3o,3 -1v @3j,1 w @5,2 7 @5,1 x i @16,2 -9 -luzwp x @5,2 6 @5,1 y j g 11 @7n,4 @pb,2 -7l \
@1mr,6 u @b,2 @o0,1 @bn,2 @o5,4 -k2ekt u q @1ne,3 -15 @i,2 @q3,3 @5,2 @b,2 @n,2 @i,1 v @n,5 @8h,3 @8,2 -1l @10,6 v @1b,5 @o,3 @cy,3 l @10,3 -17 @10,6 v \
@b,3 -k @6,1 w @n,3 @b,2 k h 13 q @p7,1 -3e @bn,1 v q @1od,2 @bm,1 w 13 q @1mf,2 -k2ez3 @b,3 -1 @b,1 v h 13 l @l,1 -11 @n,2 l @a,1 @c,2 w 13 l @l,1 -n \
@cl,2 @b,5 11 k i q @1oh,2 -44 @1oy,2 1a @1q,2 b @1q,2 -k2e6l -b q @b,1 -c -k3sr1 v i l 1a @a,1 -8 @2,1 k @5,2 c @2,1 j l @f,1 -b @h,2 k i @23,3 -20 \
@1i,1 w q @1os,2 -k2fdd x 13 @1q,2 @5,1 v i @6,2 -7 l @7,2 @1u,1 @e,3 -o @7,1 w g 11 @9z,4 @1v,2 -46 @4d,4 @tt,2 @4o,6 @41,3 -d @5,2 n @4d,3 -18 @4d,6 w \
@4o,4 @n,4 @b,3 @ah,3 @h6,2 -1n @hm,3 -ltlqj @hb,2 x @b,3 -k @hm,3 @b,4 o 19 @7,2 -1a @7,2 -ltlql -d 19 @3,1 d @2,1 k m h @hd,3 -2l @hd,3 @4s,3 x @b,3 -p \
@2,1 x @b,4 y h @h4,3 -14 @2,1 y o -ls8cx -1 @2,1 y 13 @he,2 @5,1 x 11 m i n @4v,2 -3g @50,6 k n @4y,1 @5h,2 x i o 1a @1t,1 -8 @1v,2 @1z,2 o @3,1 8 @2,1 \
x m @4x,3 -22 @6z,3 @5,1 9 @5d,2 i 13 -ltmj3 -7 @1f,2 @5,2 9 -ltmxd y"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block032
