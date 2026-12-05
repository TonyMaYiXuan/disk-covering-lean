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

/-! Deterministic central-range partition subtree with 3507 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block091
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (7 / 16), (3 / 4)], ![(1207 / 1600), (1 / 2), (803571428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨10719, String.intercalate " " [
  "1u 0 3jh 4xs 1 f w 2 1zdbmqmh 2jvmu3nk 0 6wb 9vk 1 t 1s 2 4vck757f 6dp3394w 0 dlz jr4 1 1l 3k 2 9nmdil23 cre66i9s 0 r1b 13i8 1 35 74 2 1x7stch5 @r,1 2 \
17n7vayt 1lf9rta8 1 37 74 0 1i99 270g 2 2epo75xh 36ujjmkg 2 9pxfod2n @o,2 rel 13i8 0 axb fsw 0 1izt @f,2 9trv9zrl @c,1 2 9s8hu537 @3,2 9vb8pufz @3,1 1 1n \
3k 1 39 74 0 1hvz 270g 1 3b 74 2 zatgen5 19xtf1ts 2 18bfzzmz @1c,1 2 4y1gpvw3 @20,2 dz9 jr4 0 5jz 7wg 0 1jd3 270g 0 1jqd @3,2 s55 @1f,2 1k3n @6,2 bal fsw \
2 2ir0z9yh @1u,2 18zo4ob5 @u,2 zu75r6h @10,2 50qd8mkr @x,1 2 9z5obh4x @1o,2 a0p1rbtb @3,2 a62ust6n @3,2 a4jhcyi9 @3,2 21iug4rt @2u,1 1 v 1s 1 1p 3k 1 3d \
74 1 3f 74 1 1r 3k 1 3h 74 1 3j 74 1 6r e8 2 20g31fp5 @3l,2 19nw9czb @1f,2 53f9rd9f @1c,2 2k3h8nat @1o,1 0 79l 9vk 0 2vb 3y8 0 sif @26,2 svp @3,2 1ku7 \
@29,2 ept jr4 0 t8z @9,2 5x9 7wg 0 1 2 3 4 5 6 7 8 9 a b -96vf3 1qk -95h1t i @5,2 4 -96vm9 i @b,3 -6 @b,5 @5,2 9 a c -95hg2 -13 -95hn8 i @5,2 4 @5,2 @b,3 \
-5 @6,1 h @5,2 5 @5,2 8 9 d @v,2 -1t @16,1 h @1b,5 @b,3 -5 @6,2 b e @c,2 @2,1 h f -96vm8 1 -96vtd 9 9 d c -96w0i -1c @1h,3 @5,1 @1h,3 d @1h,4 i c e @c,2 \
@8,1 i g -95hn7 0 -95huc 9 7 8 h a b -95gun -2m @2o,3 i @1d,4 @8,1 1 a b j @f,1 -6 @2,1 i @9,2 @8,3 3 @8,2 f -95h1s 1 -95h8x 9 h @30,3 @1u,4 @3b,9 i c j \
@c,2 @1u,2 @8,1 1 8 h d @1l,3 -1x @2,1 i @2y,3 @14,2 @b,3 -5 @39,7 d b j @a,1 -e @c,3 @1r,3 a @b,3 -6 @y,7 h d c i @1k,1 -1d @1m,3 0 @8,3 5 @2,1 h @3o,2 \
1 @3o,2 d @26,3 -e @40,6 a @b,3 -6 @2,1 j @4b,5 k 6 7 9 a l -95i1h -4l -943o7 h @5,2 5 -95i8n h @b,3 -4 @b,5 @5,2 9 d @7,2 -u @i,2 @n,4 i @b,3 -5 @6,2 \
@b,5 7 h a l -943h1 -1e @v,1 @d,4 @10,2 @b,3 @1b,2 i @5,2 @b,2 i h @10,3 -w @c,3 i @o,2 @2,1 i @13,1 0 @e,3 @q,4 j @e,4 @8,1 0 6 7 m 9 a -9442h -4f @2,1 \
m @5,2 d @2,1 n 9 a -944gr -16 @2,1 n @5,2 d @5,2 m 9 d -95imx -v @2,1 n @l,2 e @5,1 @b,3 @g,1 -15 @2,1 m @5,2 e @n,2 7 m h @16,2 -1e @16,2 @5,2 e @5,2 h \
@1b,6 -92pwb @o,3 m h @16,2 -w @i,2 @1b,3 @n,3 @16,2 @n,3 @1b,5 5 6 n 8 9 o @b7,2 -5w @b7,1 j b p @b7,9 o @bj,3 -f @c,6 a @b,3 @7y,6 @bu,3 o c p @bv,2 \
@2,1 h g -96w7n @73,3 @b,3 -4 @2,1 i @b,3 -96wes @n,3 @c1,2 -e @n,3 @8d,4 @b,3 -5 @n,4 @b,3 8 9 q b p -989zj -25 @2,1 @20,7 @b,2 -6 @2,1 i f -98a6o @20,3 \
q b e @a,1 @2n,5 2 @c,2 @b,3 @n,4 @y,4 9 q @2c,3 -1d @2n,4 1 @2c,2 @2n,5 @b,6 q @2c,3 -f @2c,5 @n,3 @2n,8 @b,2 n 8 h o @cy,3 -2q @4d,7 @b,3 @4o,7 a o \
@cy,3 -g @c,7 @d9,9 @b,2 h o c i @1o,1 -1e @cp,4 @4o,4 @b,2 @21,4 @b,4 o @d1,3 -f @d1,6 a c j @l,1 @dc,7 a 8 h q @2c,3 -28 @20,8 i @4o,2 @b,7 q @2n,j \
@5m,3 h q @2n,4 @70,7 @2n,5 j @7y,4 a q @2c,3 @5b,4 @3a,5 @b,2 @n,8 k 6 n 9 o l p @dg,1 -4q @dw,4 @8,3 @dq,3 r -95i8m 0 -95ifr @k,3 e @a,1 -e @c,7 @b,3 \
-4 @b,7 9 q l p -96wlx -14 @2,1 @o,7 @b,2 -4 @b,3 -96wt2 @b,3 q @1b,d @n,3 j @b,5 n h o @gg,3 -1p @p,8 @b,2 @20,2 @p,6 o @gp,3 @1c,6 -943vb a @b,3 -5 \
@n,7 h q @10,3 -15 @1b,6 a @b,3 @o,8 q @1b,5 @c,6 @b,3 @1y,8 6 n m 9 o @hk,1 -4t s -95imw n -95iu1 @8,3 5 @8,5 9 o -95j17 -1f t -95j16 n -95j8b 9 o @gn,1 \
4 @8,2 o -944nv 9 m 9 q @p,2 -14 @p,2 @5,2 e @5,2 @b,3 4 @b,4 f @15,3 q @v,2 -1g @13,2 @5,2 f @5,2 @b,3 4 @b,7 n m h o @w,2 -1p -9449l a @1c,5 o @iv,1 \
@2e,3 o @d,1 9 h @26,2 -1h t -944gq @26,3 @8,2 5 @2,1 o m h @20,3 -w @20,7 @b,3 5 @b,7 h @20,3 -1h @10,2 @20,4 a q @1b,2 4 @b,1 a @b,3 @g,2 4 5 u 7 8 v a \
b w -awoen -7e @2,1 h -awolt 1 @8,3 4 @2,1 i f -awols 1 -awosx 9 a b x @a,1 -f @c,2 @k,3 @8,2 3 @8,3 2 v a c -awp02 -14 -avams i @5,2 4 -awp78 j @b,3 -5 \
@b,1 j @b,3 @5,2 8 v d @1i,3 -1z @1i,6 a b w -ay2z3 -7 @2,1 @b,3 2 @1t,2 d @1t,6 @n,6 @b,2 -6 @b,7 v d c w @1k,1 -1e @2,1 i @1x,1 1 @8,3 4 @8,2 g -awp77 \
1 -awpec 9 d @23,2 -e @2e,2 c x @h,4 @p,2 7 8 y a b @1b,1 -2i @37,1 k b z @3f,5 1 @e,3 -5 -ava1d j @5,2 3 @j,2 y a c -avafm @3q,2 @3f,6 @b,3 @3q,2 k @5,2 \
3 @5,2 8 y d @19,3 -22 @2,1 j @33,6 @b,2 -7 @b,7 d b 10 @a,1 -g @c,2 @5j,3 @8,2 @24,2 @8,2 2 y @30,3 -15 @1t,5 @2x,1 k @b,3 -6 @1t,3 @24,3 k k u 7 v a l \
-avb11 -4j -avb87 i @5,2 4 @5,1 j @b,3 -4 @b,4 5 @5,2 v d @7,2 -x @i,2 l -awplh @c,3 @b,3 @n,2 j @y,5 7 y @10,3 -1f @d,7 @1b,4 -atwnr @b,5 k y @10,3 -y \
@n,6 k @b,3 -5 @6,2 @b,5 u 7 m v a -avbmh -4n @2,1 n @2,1 f v a -atxgb -k @2,1 n @2,1 f m v d @d,1 -a @2,1 o @5,2 f @m,2 v d -avc0r -17 @2,1 o d @l,1 e \
@5,2 7 m y @g,1 -1f -atx21 12 y @11,3 13 m y @z,5 @y,2 y @o,1 @e,2 14 5 u n 8 v o @9v,3 -5n @9v,3 -ay368 @9v,3 @b,3 -6 @b,5 -ay3dd 9 o b x @a,1 -g @2,1 \
@73,7 @b,2 @n,5 @a6,4 o @a6,6 @9y,4 a @b,3 -6 @2,1 j @b,2 0 @b,2 o @a4,3 -f @c,7 @b,3 @n,5 @y,3 8 v q @2c,3 -2b @2c,6 @ct,6 j @20,3 @b,2 q @2n,5 @n,7 \
@b,2 @n,5 @b,3 v q c w -ay3ki -1f @2n,9 @b,1 -6 @2,1 @20,6 q @2c,3 -g @2c,7 c x @n,2 @b,7 n 8 y o @bg,3 -2w @br,9 @4o,5 @fh,3 a o @br,5 @c,6 b 10 @2o,2 \
@y,4 @b,3 y o c z @1o,1 -1g @1q,2 @fh,3 @8,2 @f0,2 @8,3 o @hm,3 @c9,2 @5,2 3 @5,1 l 8 y q @1u,3 -24 @3v,5 @25,5 @4t,7 b q @1u,3 -h @7g,4 @25,7 @y,7 y q \
@25,6 @46,6 @b,2 @46,5 2 @4t,4 10 @4t,4 @2s,3 @8,2 @2s,2 k @8,2 k u n v o l w @dt,1 -4o @2,1 j @c9,1 0 @8,3 5 @8,2 r -awpsm 0 -avbfb 9 o @ec,2 -e @eh,6 j \
v q @o,3 -x @o,5 -awpzr 9 @b,3 -4 @b,6 a q l x @a,1 -f @c,2 -awpsn 0 @8,3 @1j,2 k @k,5 n y o @eb,2 -1s @eg,3 @g,1 @eg,3 @b,3 @er,7 l y q @i,2 -z @n,5 \
@1b,1 k @b,3 @n,2 l @y,4 l u n m v @du,2 -4s @dy,2 @5,2 e @2,1 p v o @e2,1 -18 @es,2 @5,2 @ex,2 p m v q s -awq6w -y -avbtl a @5,2 f -awqe1 9 q @r,1 5 \
-awq6x p v q @m,1 -19 @o,2 @5,2 f @y,2 n m y @1c,2 -1i @1c,2 @ff,3 @19,2 -k @l,2 @k,2 m y @10,2 @fw,2 p @5,2 @gv,2 p y @15,5 @k,2 11 3 4 12 @1hx,4 13 \
-944v0 -ax -92qhq g @5,2 7 -94526 g @b,3 -3 @b,1 h @5,2 6 @5,2 9 d @7,2 -v @i,1 @c,4 @5,2 @b,3 -3 @b,6 @1hx,4 13 -92qak -1e @10,7 @b,3 @1b,4 @5,1 @b,2 i \
@10,4 -w @7,2 @1b,9 @b,5 @s,2 6 7 14 9 -92qw0 -4l @2,1 10 9 -92raa -k @2,1 11 14 9 d -945gg -7 @2,1 n d @f,1 e @2,1 o 9 d @g,1 -19 @2,1 o @5,2 e @5,2 7 \
14 h @g,1 -1e @2,1 12 h @a,1 -m @2,1 13 14 h @u,2 -8 @u,2 @y,2 @e,2 -l @2,1 12 12 @16c,4 @20,2 -39 @3g,3 p @26,2 @2,1 j @8,1 -2 @e,3 @3u,8 9 q 13 p \
-95jfg -v @2,1 j 15 -94525 -2 -9459a 9 @b,3 -2 @b,3 -95jml @b,3 q 13 e @v,1 -d @18,3 -1 13 e @i,1 6 @2,1 k @v,5 n h @1l,3 -1p @1g,2 @1l,5 @b,3 -4 @6,1 j \
@b,5 h q 13 i @8,1 -x @2,1 k @2h,2 @8,3 7 @1h,4 q @t,4 i 13 j @e,6 6 n 14 9 o @4y,1 -4q @2,1 o @5,2 @57,2 o 9 o -945uq -19 @2,1 o o @48,1 f @5,2 14 9 q \
@g,1 -v 16 -945gf o -945nk 8 @8,2 6 @q,3 q @q,4 @5,2 e @2,1 p n 14 h @5b,2 -1g @1e,3 @6e,3 p h @19,2 -1a @2,1 p @5,2 @6e,2 p 14 h @16,2 -x @2,1 p @5,2 f \
@5,2 h @16,2 -1b @16,2 q @21,3 p 4 12 @vf,4 -atxum -55 13 -atxuk n -aty1q i @8,2 -3 @2,1 o v d @c,2 -f @c,2 13 -avcf0 6 @5,2 d @h,2 @d,2 o @8,1 @v3,4 \
@a,1 -1g @r,2 @5,2 f @2,1 p y @l,2 -g @6,2 @5,2 @b,3 u 7 14 v -atyg0 -4b @2,1 13 v -atyua -m -ask9u 14 @b,3 -9 @b,4 -l @2,1 14 7 14 y -asjvk -s @2,1 15 \
@k,1 -m 14 y @i,1 u @2,1 15 y @9,2 @2,1 15 12 @jr,4 @2d,2 -3j @25,2 @5,2 5 -avcm6 j @b,3 -4 @b,4 @2t,2 j v q @7,2 -y @i,2 @c,3 @5,2 @b,3 -4 @b,6 k n y o \
@2q,1 -1j @3i,2 p @x,1 k @8,2 -4 @3b,3 @r,3 -g @c,2 @r,5 q @f,1 -5 @8,2 q @d,1 l u n 14 v o @2o,1 -50 @2,1 p @2,1 f @3n,3 @3c,2 14 v q @a,1 -8 -avd0g p \
@2,1 f v q @f,3 @4,2 f n @3l,3 -t @2,1 16 y @a,1 -n @2,1 16 @b,3 @4g,2 @b,6 3 4 17 @hk,4 -92rol -bc @2,1 n @5,2 e @2,1 o 9 d 18 -92roj -f -92rvp h @5,2 7 \
@5,2 d @f,1 -3 @8,2 o @8,2 7 h a -91d45 -1e @r,2 @5,2 f @2,1 o @l,3 -f @b,2 d @b,2 @5,2 6 7 19 9 -91dpj -4b @2,1 12 9 -91e3t -m @2,1 12 19 9 -92s9z -6 \
@2,1 12 9 -92so9 -n @b,1 13 7 19 h @l,1 -p @2,1 13 h @a,1 @c,3 @b,3 -7 @2,1 14 @b,4 14 17 @g2,4 @28,2 -3b @2l,7 @b,3 -3 @b,4 8 @5,2 9 q 18 -9468z -v @7,1 \
g @5,2 8 -946g5 h q @n,4 i @b,2 @y,2 i n @10,4 -1h @d,3 @1b,5 @34,1 -2 @8,2 p @8,2 @x,4 -w @1k,6 i @18,7 @v,3 i 6 n 19 9 o @3k,1 -4x @2,1 @4,2 f 9 o \
@3p,2 @2,1 p @2,1 e 19 9 q @43,3 p @5,2 f @5,2 9 q @g,1 -1c @k,2 @5,2 e @2,1 q n 19 h @g,1 -1g @2,1 @43,3 -o @2,1 15 19 h @u,2 -7 @u,2 @2,1 g h @o,1 -o \
@2,1 15 4 17 u 7 v -asko5 -4h @2,1 13 v d @4,1 9 @2,1 p @2,1 g 7 y @4,1 -9 @2,1 15 @5,2 8 @2,1 16 u 7 19 -asl9j -3t -aslnt h 19 v @6,1 w @2,1 15 @8,1 -o \
7 -asl9l f @g,2 1f @8,1 i 17 @cq,4 -atz8l -2e @2,1 p o @1a,2 @5,2 v q @4,1 -f 18 -atz8j p -atzfp j @8,2 -3 @2,1 q n y @4,1 -10 @1l,2 y @c,2 a @2,1 r @2,1 \
g u n @1o,3 -3x @1o,2 v @1p,2 @2,1 16 19 v -atztz -8 @b,1 16 @b,4 17 n @20,2 -t @6,1 j @5,2 y @5,2 2 3 1a 5 6 1b 8 9 1c @228,3 -cz @228,5 -98adt 9 @b,3 \
-5 @b,7 1c @228,3 -g @22v,6 a @22j,7 @b,1 2 @n,2 9 1c @22j,d -98aky -4 @2,1 @256,5 a 1c @228,3 -g @1wx,7 @22j,b 8 9 1d @2c,3 -27 @2c,6 @256,9 @20,3 1d \
@2n,9 @n,3 @2n,9 a 9 1d @2c,3 -1f @2c,3 -98as3 @2n,a @b,2 -98az8 @n,3 e @a,1 -g @2,1 @2n,3 @n,4 @b,2 -5 @b,3 @y,4 1b 8 h 1c @228,3 -2u @26w,7 @22j,4 \
@21,7 1c b j @a,1 -h @228,3 j @229,2 @2,1 i j @r,1 -8 @2,1 i @h,3 -o @t,3 @h,a h 1c @22k,3 -1x @4p,6 a @b,3 -6 @5b,4 @2d,3 1c @22v,7 @n,5 @22v,4 @b,6 8 h \
1d @2o,3 -2a @5c,7 @2z,5 j @5b,5 1d @2z,4 @c,3 j @d,2 @2,1 j @2z,8 -p @h,5 2 @2,1 i j @x,1 -8 @2,1 j h 1d @2o,3 -1z @2o,6 a c i @5a,1 -6 @5c,3 i @c,2 \
@2,1 j i @f,1 -9 @2,1 j 1d @2u,3 -z @2u,3 j @g,1 2 @i,2 @h,2 @28q,4 @17,3 @e,2 @w,3 @f,3 @w,2 k 6 1b 9 1c @24q,3 -5e @243,3 @24q,2 -96x07 @251,9 1 @b,2 \
1c @24q,3 -f @n,5 @251,7 @n,6 9 1d @10,3 -15 @d,7 @1b,b 1d @1b,9 @n,3 @26c,6 @b,3 a 1b h 1c l i @c,1 -1s @26q,6 a @b,3 -5 @2b,6 a 1c @24q,3 -f @24q,6 a l \
j @n,5 @b,1 1 @26c,3 1d @10,3 -17 @10,4 @2n,4 @b,2 @20,8 1d @10,3 -g @2,1 k @1n,5 @1b,5 @b,4 @n,2 6 1b m 9 1c @22m,2 -4y @22r,3 -96x7c f -96xeh @b,4 \
@25d,7 a 9 1c @232,3 @252,7 @b,3 5 @b,7 m 9 1d @16,2 -15 @16,2 @1b,4 a @b,3 4 @b,7 9 1d t -96xlm -1i @248,2 @5,2 f -96xsr @b,3 @1b,5 @b,2 @g,2 1b m h \
@2c,3 -1s @2c,7 @2n,5 @26z,3 @b,3 h @2c,3 @1c,2 @25p,6 @b,3 @280,2 @25p,4 @5,2 m h 1d @v,2 -17 @10,3 @2n,6 @1b,a @2c,3 -1j @10,7 @b,3 @1b,5 g @5,2 5 6 1e \
8 9 1f b p -99ojz -6k @2,1 @jr,8 @9,1 -6 @2,1 j f -99or4 @b,3 1f @jg,3 @e4,2 @hf,6 b e @n,3 @jr,7 1f @jr,9 @jg,1 a @b,3 @j4,2 @b,6 1f @jg,3 -h @jg,5 @n,3 \
@jr,4 @n,3 2 @ke,2 8 9 1g @2c,3 -2a @2c,5 -99oy9 @2n,9 2 @b,2 1g @2c,3 -i @2c,3 @c,2 @2n,7 @n,6 9 1g @2c,3 -1g @20,6 9 c p -99p5e -4 @2,1 @2n,6 1g @2n,g \
@b,6 1e 8 h 1f @j4,3 -2z @j4,4 @21,4 @b,2 -7 @b,7 1f @iy,3 -i @iy,7 j @iy,2 -9 @iy,2 @jf,5 i @h,8 @jf,4 1f @j4,3 -1z @4p,3 i @4q,2 @j4,7 @h,3 -p @jl,4 \
@2k,2 @2,1 k i @2n,1 -a @h,1 k 1f c j @g,1 -11 @2,1 k @j7,b @h,3 @z,4 j @1g,4 @h,4 k 8 h 1g b i @5b,1 -2x @80,6 b @b,3 -7 @5o,5 @b,2 1g b j @a,1 -j @3n,a \
@36,3 @h,3 -q @t,3 @h,4 k @44,5 h 1g @36,3 -20 @36,a -9 @2,1 @3n,8 @8t,3 @6t,3 @30,2 -i @3h,4 @t,4 j @t,2 @3h,c @2,1 j @h,3 @2,1 k k 6 1e 9 1f l p -98b6d \
-5k @2,1 @iw,6 @b,3 -4 @2,1 i r -98bdi 1 p @jj,2 @2,1 j 1f @lm,3 -y @m9,6 a l e @o,1 -5 @11,3 e @c,2 @2,1 j e @f,1 -9 @t,2 9 1g @19,3 -1q @j,3 @19,3 \
-98bkn @19,2 k @e,3 -o @e,5 @d,1 a 1g @19,3 -h @19,4 @d,2 @19,7 @h,3 @t,2 k @h,3 0 @2,1 k e @x,1 -a @1a,2 1e h 1f @m7,3 -2e @m7,3 i @3c,2 @2,1 k @h,1 -a \
@ml,7 @e,2 @1f,3 @1e,2 1f @md,3 -h @md,3 j @t,7 @mr,6 @e,2 @t,2 @e,3 h 1g l i @25,1 -18 @2o,3 @19,4 k i @h,2 @3h,3 @h,2 -p @2o,3 @h,a 1g @1f,3 -11 @1f,a \
l j @5a,3 @e,9 6 1e m 9 1f @kk,2 -54 @n1,3 p @6,1 g @2,1 j p @9,1 -a @2,1 k @h,3 -g @l1,2 s e @l7,2 @2,1 k e @h,4 9 1f @n8,2 -22 p @nk,2 @2,1 k t p @9,1 \
-4 @2,1 j @b,2 -a @b,2 @k,3 -g @6,1 @o8,3 g e @p,4 m 9 1g @1u,3 -1q @1u,4 -9 @2,1 j s p -98brs -4 @1o,2 @25,5 1g @20,3 -g @n,2 @20,2 @n,4 @b,2 @n,3 @2b,6 \
1g @23,3 -23 @2,1 k @23,4 j @b,3 -3 @2e,7 1g t e @2f,2 @n,2 @2c,2 @c,3 @b,3 @31,2 @b,6 1e m h @46,3 -2f @46,3 @pc,4 @b,3 @2wc,2 @b,6 h @3r,3 @pc,2 @ro,3 \
g @3w,2 1f @pc,6 @b,2 @5,1 b m h 1g s i @w,1 -19 @31,2 @30,2 @8,3 @61,2 @8,3 1g @tg,4 @1h,3 g @5,1 b h 1g @11,2 -1l @58,5 @5,2 @b,3 5 @b,6 b 1a 5 u 1b 8 \
v 1c @2iz,3 -82 @2ja,9 1h @2dv,2 -azhjj c @4,1 7 f w @f,2 @2,1 j @h,1 -9 1c @2j5,3 @2en,4 @2ez,4 @2jg,c 1c @2j5,3 -1g @2j5,3 -ay3rn 1 -ay3ys @2jg,8 @b,4 \
1c @2j5,3 -g @2js,7 @2jg,4 @2,1 k @n,5 8 v 1d b w @2f,1 -2e @2,1 j @2f,6 w @2g,2 @2,1 j @h,3 -q @h,4 -azhqo 2 @2,1 @h,3 -8 @h,2 1d b x @g,1 -11 @2o,7 \
@b,3 @3r,2 @b,3 3 @2z,3 1d @2o,3 -1h @21,7 @2z,8 2 @b,2 1d @2o,3 -h @c,7 @2z,5 @b,6 1b 8 y 1c @2jz,3 -30 @21,8 @2ka,7 @b,2 b 1c @2jz,3 -i @c,7 @b,3 -8 \
@2,1 k @b,5 y 1c c z @1o,1 -1i @2jf,2 @50,4 b @b,3 -7 @2z,3 @b,4 1c @2k2,3 -h @2ka,3 2 c 10 @i,1 3 @v,4 @2ku,2 b 8 y 1d @29,3 -2i @1x,4 @4a,3 b z @4l,6 \
@1x,3 1d @2k,5 @29,6 @2k,c 1d @2k,4 @58,5 @2k,9 @58,6 @2c,2 @58,2 @37,7 @b,2 @n,6 @b,2 k u 1b v 1c @2lt,3 -54 @2lt,4 1 @2m4,5 -5 @2lk,7 1c @2m4,6 @n,4 a \
@b,3 -6 @n,4 @b,3 v 1d l w -ay45x -19 @2,1 @10,6 @b,3 -5 @b,3 -ay4d2 @o,3 1d @10,3 -h @10,7 l x @n,5 @b,4 1b y 1c l z @n,1 -1v @p,2 @2o4,3 @8,2 @2o4,3 \
@8,1 1 1c @2mw,2 -6 @6,1 @2n1,4 @5,1 m y 1d @l,3 -11 @2,1 l @t,a 1d @t,7 5 @t,2 u 1b m v 1c @2n2,2 -4y -awqe1 @2n7,5 a 1c -awq6x @2n7,4 1c t -awql6 -19 \
-avc7v 9 @5,2 g -awqsb a 1c -avc0r 5 -awql7 p m v 1d @u,2 -z @z,4 g @5,2 @b,3 5 @1a,6 b v 1d @10,2 -1l @10,2 @15,5 1d @13,1 @15,2 q 1b m y @1u,2 -1l @2,1 \
q 1c @2o1,3 q y @1o,2 -1b @2,1 q @5,2 g @5,2 @3o,3 @l,1 -11 @n,2 @5,2 g @5,2 y @16,2 -1b @2,1 r 1d @2op,2 @5,2 5 u 1e 8 v 1f @fm,3 -6s @fm,9 -azhxt -9 \
@2,1 k @h,3 -r @2,1 k @h,b 1f @fs,3 -12 @z,3 @h,2 @c,1 b @g3,7 @b,4 v 1f @g3,5 @fg,7 w -azi4y -6 @2,1 @b,6 1f @g3,a b @b,3 @bi,8 8 v 1g @2i,3 -2h @1p,4 3 \
@1p,1 a b w -b0w3z @20,2 k @20,5 1g @2c,3 -j @n,6 @2n,4 -8 @n,6 c v 1g @2c,3 -1j @2,1 k g -azic3 @iq,2 b @2n,5 @b,4 -azij8 b 1g c x @a,1 -i @c,3 @iq,6 \
@n,6 @2y,3 1e 8 y 1f @fv,3 -36 @kg,7 @g6,7 @2c,4 1f b 10 @2o,3 @fv,5 c @b,3 -9 @b,4 @y,2 b y 1f @fv,3 -1j @4d,6 @g6,b b 1f @fv,3 -i @n,8 @g6,8 @b,2 8 y \
1g @2c,3 -2l @4d,4 @4o,4 @b,2 @4o,5 @b,3 1g @2c,3 -k @n,8 @b,2 @n,7 c y 1g @2c,3 -1k @2n,9 @4m,1 -7 @2,1 l @b,5 1g @2c,3 -j @2,1 l -ay3ro @ld,5 @8,3 3 k \
u 1e v 1f @h1,3 -50 @h1,5 -ay4k7 @hc,a @b,2 1f @h1,3 -h @ho,6 b @b,3 -6 @n,6 b v 1g @10,3 -1a @1b,h b 1g @10,3 -i @2,1 l @c,5 @1b,8 2 @y,2 1e y 1f l z \
@c,1 -1y @j1,6 b @b,3 @p,2 @10,4 @b,2 1f l @1b,2 @hv,2 @5,2 @i0,3 y 1g @o,3 -12 @o,2 -ay4d3 2 @8,3 4 @8,4 1g @o,2 -8 @6,1 n @t,3 @5,2 u 1e m v 1f @he,2 \
-54 @hj,3 -ay4rc @hu,3 @b,3 4 @hp,2 @i5,5 v 1f @hu,9 b 1f @gh,1 4 @gj,2 m v 1g @10,2 -10 -ay4yh @15,3 h @5,2 @b,3 @15,4 @1g,2 @b,1 @4z,3 t -ay55m -1m \
@15,3 @5,1 h -ay5cr a 1g @1b,2 5 @1g,4 h @1g,2 1e m y 1f @ib,1 -1z @2,1 r @5,2 f @5,2 y @1u,2 -1c @1u,2 @5,2 g @1z,3 y 1g @j5,2 -ay4rd r @5,2 @j5,2 r y \
1g @n,4 @5,2 @n,2 s 11 3 1a 12 @23l,4 @32h,3 -cf @32h,4 -1 -95jtq 8 @32s,8 @b,2 @n,3 @32k,2 -d @c,5 @33f,3 @b,2 -3 @32v,3 @n,4 9 1d @10,3 -15 @10,7 @b,3 \
@o,8 @n,2 @10,2 -e @c,7 @1b,b @23l,3 13 i @c,1 -1s @34k,4 @20,4 @b,2 @p,6 @b,2 @n,2 @33k,2 -e @346,3 -1 13 j @i,1 7 @36a,4 0 @k,2 h 1d @x,3 -17 @1x,8 \
@b,2 @3v,5 0 @2k,4 @10,2 @2k,6 @10,1 a @b,3 -4 @2,1 l @y,4 a 6 1b 14 9 1c @34h,2 -56 -945nk 9 16 -95k0v g -95k80 @b,4 5 @b,3 @5,1 g @5,2 9 1c 1i -945up \
-1j -9461u 8 @5,2 h @5,2 1c -945uq 6 @8,2 p @8,1 9 14 9 1d @13,2 -15 @13,2 @18,5 @b,3 @18,4 @b,3 a 9 1d 1i -95kf5 -1k @v,2 @5,2 g -95kma @b,3 @16,1 5 \
@b,4 @1j,2 9 1b 14 h 1c -945gg -1s @26,2 p @13,1 a @8,2 5 @2,1 q h @20,2 -1c @2,1 q @5,2 @35s,3 14 h 1d @o,2 -x @1r,4 h @5,2 @b,3 @22,2 a @3a,4 a h @1r,3 \
-1m @1m,1 a @5,2 g @5,2 1d @13,1 5 @2,1 r 12 @1q6,4 13 p -96xzw -47 @5k,3 p @4y,2 @2,1 k @50,1 -b @e,3 -2 @2,1 @e,4 0 @2,1 j p @f,1 -a @2,1 k @w,2 @8d,2 \
-z @6r,6 a 13 e @r,1 @8o,7 a 9 1g @16,3 -17 @2,1 k 15 p -96y71 -1 @2,1 k p -96ye6 @16,3 @h,3 -n @h,b @2,1 k @z,2 @1c,2 -z @i,3 e @2j,3 l @2j,3 @1q,3 @e,4 \
@u,1 0 @w,2 e @u,1 -b @h,1 l @1qc,3 @91,3 -2g @2l,8 @ak,7 @9c,3 @n,2 @91,2 -f @91,7 @b,3 @n,7 a h 1g 13 i @1t,1 -19 @d,7 @b,3 @26,4 @b,4 @n,2 @10,2 -g \
@1b,9 @4j,3 @b,5 b 6 1e 14 9 1f @78,2 -5d @8z,2 16 p @95,2 @2,1 k p @9,1 -b @2,1 k @h,3 -f @h,3 @9l,5 1f @95,2 -1l @9g,2 @9a,3 @5,2 @b,3 5 @b,6 a 14 9 1g \
@1c,3 -17 @1c,6 l 16 p -96ylb -4 @b,1 l @1n,5 @n,2 @1n,3 @9h,4 @1n,3 1g 1i p @18,1 -1m @2,1 k p @1b,1 -b @2,1 l @b,3 -4 @2,1 l @b,4 k @n,2 @9,1 -f @1z,7 \
1e 14 h @30,3 -1v @1d,7 @b,3 @au,4 @3b,4 h @30,3 @au,2 @11,6 @b,2 @cw,3 @b5,3 @cw,2 a 14 h @2o,3 -18 @1b,4 i @5,2 @b,3 5 @4m,4 @b,2 @6t,3 @16,2 -1o @16,2 \
@1b,5 @b,3 @4m,2 @b,3 i @5,2 1a 12 @1d3,4 @3ea,2 -5x @3fe,4 7 @5,2 @b,3 @3fp,8 v 1d 13 w -awqzg -z @a,1 l @a,1 -1 @8,3 6 @2,1 l -awr6m -1 @h,2 @e,1 -5 \
@o,2 13 @d,2 @5,1 l @1bx,3 @d,2 -1l @d,3 @16,4 @b,3 @o,2 l @b,4 l y @10,3 -11 @c,6 k @1b,5 m @3ir,4 m u 1b 14 v 1c -avd0g -56 @3gg,2 @5,2 g @2,1 q v 1c \
-avdeq -1c @2,1 q @2,1 f 14 v 1d @d,1 -9 @2,1 r @5,2 f @5,2 v 1d @g,1 -1d @2,1 r @5,2 f @5,2 1b 14 y @g,1 -1l @2,1 @3gv,3 @3hk,2 17 @b,3 -a @2,1 18 y \
@l,1 -o @2,1 18 12 @z6,4",
  "@3v,3 -3s @3v,2 15 -awr6l 0 -awrdq a @b,3 -4 @b,4 -1 @b,1 b @n,2 @9,1 -g @39,3 @49,2 @4k,1 l v 1g @o,3 -10 @o,7 @z,8 @1a,3 @n,2 @z,2 @u,2 @5,2 7 @5,2 \
@yi,3 @8,2 -1p @4a,3 @5l,4 @b,2 @58,5 @b,3 @u6,3 @7,2 -12 @v,1 @n,4 @5,2 @b,3 @58,4 @b,3 @y0,3 14 v 1f @3o,1 -5e -awrkw r @5,2 @4o,2 s v 1f @3u,1 -1e \
@4j,2 @5,2 g @5,2 14 v 1g @l,1 -10 @2,1 s @5,2 f @2,1 t v 1g @g,1 -1f -awrz6 s @5,2 @n,2 s 1e 14 y @16,2 -1p @16,2 @6i,2 @53,2 -n @2,1 19 14 y 1g @5f,3 \
@e,2 h @5h,4 1a 3 1a 17 @wb,4 18 p -9468z -c6 @2,1 k -946g5 -3 @8,3 8 @8,2 1j -946g4 -3 -946n9 @k,3 @9,1 -c @h,1 @3jd,3 @3jo,2 i 9 1d @o,3 -x @o,4 -2 @o,2 \
@b,3 -1 @b,7 @n,2 e @a,1 -d @2,1 l @1j,3 @8,2 @1j,2 l @1j,5 @vt,3 @1g,2 -1s @3ky,4 @1l,3 @b,2 @3l9,6 @3kc,2 j h 1d @7,2 -y @28,3 i @16,4 @8,1 -2 @e,3 -4 \
@l,2 @11,4 j 6 1b 19 9 1c -92s9z -54 -946uf q @5,2 e @2,1 q 9 1c -92so9 -1d @3k5,2 @5,2 f @5,2 19 9 1d 1k -946ue -x -9471j 9 @5,2 h @5,2 1d @w,1 6 @y,2 9 \
1d 1l -9478o -1d -92svd 8 @5,2 i -947ft 9 1d @x,1 6 -9478p q 1b 19 h @1i,2 -1j @1i,2 @5,2 g @5,2 h @1i,2 -1e @1i,2 @2,1 g 19 h 1d @3li,2 @19,2 @5,2 @k,2 r \
h @13,2 -1f @k,2 @5,2 g @2,1 r 17 @t2,4 18 p -95ktf -49 @5l,9 @b,1 -1 @2,1 k 1j -95l0k @b,3 @n,2 @5l,5 @n,6 e @n,2 @5o,6 @lr,3 @10,3 -17 @2,1 l @10,3 \
-95l7p @1b,6 l 1j p @c,2 @2,1 l @e,1 -c @q,2 @13,2 -d @f,3 @13,4 @1e,4 @11,7 @sb,3 @6a,3 -1v @7o,5 @6i,4 m @2b,5 @k,2 @2m,2 @6g,2 @6l,5 h 1g 18 i @18,1 -y \
@2z,6 a @b,3 -2 @2,1 @z,6 @n,2 j @l,1 -e @1b,2 @7t,2 @8,3 @1j,3 @8,2 6 1e 19 9 1f @6y,2 -5a @73,7 @b,3 6 @b,4 i @5,2 9 1f @74,2 -1o @74,2 @79,5 1f @77,1 6 \
@8,2 r @8,2 19 9 1g @s,2 -16 @x,3 -95leu @x,2 a @b,3 5 @6,2 @18,6 1g @v,2 -1p @18,4 j @5,2 @b,3 6 @b,7 1e 19 h 1f @81,1 -1w @2,1 r @5,2 g @2,1 s h 1f \
@7w,1 -1g @1z,1 r @5,2 @83,2 s 19 h 1g @g,1 -z @1l,2 s @1w,3 @a7,3 s h 1g @o,1 -1h @2,1 s @5,2 g @2,1 t 1a 17 @pk,4 @3st,2 -5r @3st,2 @5,2 8 @5,2 1c \
-atz8l -4 @3sm,2 v 1d 18 -avdsz -g @c,1 k @5,2 7 @5,2 @b,2 @n,1 -4 @b,7 @p8,3 @s,1 -1m @3tg,3 h y 1d @4,1 b @8,2 @5,2 h @2,1 s u 1b @3tg,3 -4u @2,1 17 v \
-au089 -p @2,1 18 @3tr,4 @b,4 -o @b,2 @n,2 y @a,1 -v -asl9j 19 -aslnt -p @8,3 10 @2,1 1a y @i,1 -q @b,1 @2z,3 @nt,3 @22,2 -3v -ave05 @27,3 8 @5,2 @b,3 \
@2i,5 @b,2 @nh,3 @7,2 -11 @n,6 l @b,3 -5 @6,2 @b,5 @n5,3 -avdt1 -1p @2,1 s 1f @2x,3 t y 1g @9,1 -h @2,1 t @5,2 h @2,1 u u 1e 19 v 1f @2c,1 -52 -aveef s \
@4,1 g @3b,4 19 19 v 1g @c,1 -8 @2,1 t @2,1 h v 1g @2v,2 -avesp u @4,1 g @w,2 @39,2 -w @39,5 @2,1 1c 19 y @o,1 -a @b,1 1c @b,5 1 2 1m 4 5 1n 7 8 1o a b \
-cnvyn -ho -cmhld k @5,2 3 -cnw5t k a b -cmhe7 -6 @b,1 l @b,2 2 @5,2 1o a c -cmhzm -15 -cmi6s k @5,2 3 @5,2 @b,3 -5 @b,4 4 @5,2 8 1o d @v,2 -24 @16,2 \
@1b,4 l @b,3 -6 @b,7 1o d @1b,6 -cnwk2 @1b,2 l @b,3 -6 @6,2 @1m,4 l 7 8 1p @2c,3 -2n @2c,4 3 @5,2 @2n,7 @5,1 @2n,2 m 1p a -cmhzo -16 @2,1 o @5,2 f @5,2 8 \
1p @20,3 -1m @z,5 @2b,6 @u,2 @3m,4 m 1p @20,3 -16 @20,7 d @13,1 -5 @15,2 k 1n 7 1o a -cmil3 -46 l -cmil1 o -cl47r k a -cl40n -5 @a,1 o 1o d @c,2 -f -cmis7 \
k @5,2 4 @5,2 d @f,1 -4 @h,2 7 1p @o,2 -x @2,1 o @2,1 g 1p @f,2 9 @f,2 @2,1 h 1n 7 m 1o -cl4m1 -3l @2,1 13 1o -cl50b -k @2,1 14 m 1o -cmj6h -b @b,1 14 \
@b,4 15 7 m @9,1 -t @6,1 k @5,2 u @5,2 5 1n n 8 1o o b 1q -awoen -4x @39,1 k @3k,1 1 @8,3 3 @8,1 j @8,1 2 o @63,4 @43,6 1o o @5y,2 @3s,4 @63,2 -cnwr8 l \
@b,3 @63,2 m @6e,5 8 1o q b 1q -ay2z3 -27 @19,2 f -cnw5s 2 -cnwcx b @b,3 -8 -cpaj3 k @b,5 q @1i,2 -i @1i,1 m b @e,1 2 @5,1 n 1o q @17,2 -17 @1i,2 @1n,4 m \
@b,3 -6 @b,7 n 8 1p @2o,3 -2r @11,3 @6g,2 @5,2 @b,3 -7 @17,2 @b,5 1p o @6m,2 -17 @2o,6 m o @6p,1 -6 @2,1 p 8 1p @26,3 -1o @15,6 n @b,3 @15,7 n 1p @26,3 \
-18 @15,5 @26,1 n @b,3 -7 @b,1 n @1g,4 n k 1n n 1o o @7j,2 -4x @7o,6 l @b,3 -5 @6,2 @b,5 1o q @7,2 -11 @c,3 -cnx5h @c,3 @b,3 @n,7 m n 1p @85,2 -1l @2,1 q \
@5,2 g @5,2 1p q @4,1 -h @6,2 @5,2 @b,3 1n n @8c,3 -4f @2,1 15 1o -cmjkr @8c,3 @8n,4 @2,1 16 @b,2 -l @2,1 16 n m 1p @8j,1 -v @2,1 17 @k,1 -m m 1p @i,1 v \
@2,1 17 @j,2 4 5 1r 7 8 1s a -edoy9 -64 @2,1 o @5,2 g @5,2 1s a -edpjo -l @2,1 p @2,1 g 8 1s d b -edoy7 -10 -edp5d m b -ef3in 2 @5,1 n d @o,1 -7 @2,1 p 1s \
d @q,5 h 7 8 1t @d,1 -1i @2,1 15 1t @a,1 5 @2,1 16 8 1t @r,2 -13 @r,2 @2,1 h @e,4 17 k 1r 7 1s @ca,1 -3p @2,1 16 @5,2 8 -edq53 17 7 @3,1 -8 @2,1 1f 1r 7 \
-cl4m3 -2l @bo,2 1f @33,1 m @8,2 d @2,1 1h 5 1r n 8 1s o @2a,2 -4r @2f,4 3 -ef3pt n o -ef3ip -7 @2,1 p 1s o @2f,6 8 1s q @l,2 -11 @l,2 @35,3 @5,1 o q @o,1 \
-8 @2,1 q 1s q @q,2 -ef444 @4,2 h n 8 1t o @2q,1 -1l @g,2 @2u,6 18 8 1t @u,2 -14 @e,2 @2,1 @e,5 19 k 1r n 1s @2w,1 -3t @33,2 @5,2 9 @2,1 18 n @3,1 -9 @2,1 \
1i 1r n m -edqqh -2o @36,2 @5,2 v -edr4r n n -edqqj d @2,1 1j 11 1m 4 12 @hl,3 -cl5em -ac @2,1 15 @5,2 9 @5,2 7 1p @4,1 -9 @2,1 16 @5,2 @b,2 17 1n 7 14 \
-cl600 -3u -ask9u j @5,2 w -cl6ea j 7 -cl602 e @2,1 1g 12 @ao,4 @o,1 -22 @2,1 p @2,1 h 1o q @y,3 @4,2 h n @1b,4 17 @1b,4 19 1n n @16,2 -3y @16,1 k @1b,4 l \
n @19,1 d @2,1 1i 4 12 1r 7 @n,1 -35 @2,1 1g @2,1 10 1r @1r,2 -1a @2,1 1h @2,1 11 @h,2 n @d,1 -r @2,1 1j @5,2 11 @2,1 1k 1r @10,2 -2w @2,1 1k @2,1 12 1m 4 \
@2x,3 -asko5 -9a @2,1 1f @5,2 z @2,1 1g 1n @4qd,2 -2t @2,1 1g @2,1 z @k,2 n 1o @e,1 -l @2,1 18 1o -cl6sl a @2,1 18 n @3,1 -9 @2,1 1j 1n n @m,1 -2x @2,1 1j \
@5,2 10 @2,1 1k 4 17 1r @g,1 -37 @2,1 2l 1r @a,1 -1g @2,1 2n @b,3 -q @2,1 2o 1r -cl7e1 -1h @2,1 2r 2 1m 1a 5 1n 1b 8 1o 1c @j2,3 -d2 @io,1 j f -cpaq8 3 \
@j2,1 a @jd,7 @b,1 2 -cpaxd b 1c @j8,2 @jd,5 3 -cpaq9 n @z,2 @gw,3 @ix,2 @j2,5 @b,3 @jd,2 @h7,6 8 1o 1d @1c,3 -2b @1c,4 3 @1c,2 @b,3 -9 @b,1 l @1n,5 1d \
@1i,2 -j @1i,2 @1n,6 1d c -cpb4i @1n,4 @5,1 4 @5,2 1d @ij,3 @1i,2 @b,2 @1n,3 1b 8 1p @2o,3 -2x @jk,3 @11,2 @5,2 1c @jq,2 -8 @b,7 @n,2 @2z,7 @1c,2 n @b,3 \
@1c,4 @2z,5 1p @2c,3 -2e @2c,6 o @b,3 @1b,6 @b,2 @n,2 @v,2 -19 @10,6 o @b,3 -8 @6,2 @b,5 k 1n 1b 1o 1c @ke,2 -53 @kj,5 -cnxcn m @b,3 -6 @ke,2 @ku,4 m 1o \
1d @7,2 -12 @i,2 @n,4 n @b,3 -7 @6,2 @b,5 1b 1p 1c @ko,1 -1o -cnx5j q @5,2 h @2,1 r 1p 1d @9,1 -h @2,1 r @5,2 h @5,2 1n 1b @kv,3 -4l @kb,2 @kv,4 17 @1o,3 \
@a,1 -c -cnxqx r @2,1 g @e,4 18 1b @l1,3 -x @2,1 18 1p @a,1 -m @2,1 19 @b,3 -d @2,1 19 @b,4 @9e,3 1e 8 1o 1f @7g,3 -6m @7r,9 @2u0,2 -cqp3j @b,6 1f @7r,b \
1f @7r,3 -cpbbo @7r,4 @5,1 n @b,3 @54,4 @7r,2 @b,1 o 8 1o 1g @1c,3 -2e @1c,6 c @b,3 -9 @b,1 l -cqpap 3 1g b @6,1 -9 @6j,2 @5,2 @6o,3 @w,2 @14,2 -19 @1f,2 \
@19,5 @b,3 -8 @6,2 @b,4 p 1e 8 1p @2l,3 -33 @11,3 @vc,2 @5,1 p @b,3 @1c,2 p @b,5 @n,2 @w,2 -1a @2l,5 @5,2 1f @80,4 p @b,4 @uh,3 1g @v,2 -2j @10,3 @2c,1 \
@10,3 @b,3 @1b,5 @2n,2 p @n,2 @v,2 -1b @27,2 @2c,5 1g -cpb4k -8 @2,1 s k 1n 1e 1o 1f @82,2 -4m @87,7 @b,3 @8i,7 @3u,3 l -cpbpx -14 @c,3 @5,1 5 -cpbx3 n 1g \
@n,4 o @b,2 @n,3 1e 1p 1f @8n,1 -1r @8p,2 @5,2 @8u,2 s 1p 1g @95,3 t @5,2 @b,2 t 1n 1e m 1o 1f @8q,1 -4s @2,1 s @8u,3 -cny57 -l @2,1 18 m 1o 1g @a,1 -b \
@e,8 19 1e m 1p @a,1 -z @2,1 1a @8x,5 @b,3 -d @2,1 1b 1p @l,1 -m @2,1 1b 1a 5 1r 1b 8 1s 1c @qt,2 -84 @qy,4 @ro,2 o 1c @qy,5 1c @qw,1 @qy,2 r @2,1 @ro,3 \
1d b -egi33 -13 @l,2 @5,2 @ro,2 p 1d @q,2 -egi35 r @h,2 @q,6 1b 8 1t @16,2 -1o @2,1 r @ra,3 @d,1 6 @ra,2 8 1t @u,2 -15 @e,3 i @e,3 @2,1 1b k 1r 1b @rj,2 \
-3y @rj,2 1s -ef4pj a @5,1 1a 1b @3,1 -a @2,1 1l @h,2 @rj,2 -2s @rj,2 @5,2 x @5,1 o 1b @ro,3 1m 5 1r 1e 8 1s 1f @2g,2 -58 -egia9 p @2l,3 @5,1 q 1f @2j,1 \
-9 @2,1 s @h,2 @1o,1 -m @2,1 s @2,1 i 8 1s 1g @l,2 -15 @l,2 @i,1 2 1g @3,1 h @n,3 1g -egiok -l @2,1 s @2,1 i 1e 8 1t @d,1 -1s @2,1 1a @2r,2 7 @2r,2 @b,3 \
-17 @2,1 1b @b,4 1d k 1r 1e @2x,2 -44 @2,1 1a @5,2 b @2,1 1c 1e @3,1 -b @2,1 1o @h,2 @2x,2 -2w @2x,1 p m -ef5ax y @5,1 q 1e @30,1 c @2,1 1q 11 1m 1a 12 \
@j3,4 -cmjz2 -b9 @2,1 r 1c @rs,1 g @5,2 1o 1d @4,1 -g @6,2 @5,2 h @2,1 s 1b 1p @4,1 -12 @tm,2 @5,2 a @2,1 1a @z,2 14 1o @tn,1 -43 @2,1 18 @tp,1 -n @8,2 \
-cmkkg y @8,1 19 1o @9,1 -o @2,1 1a @k,2 @9,1 -w @6,1 m @5,2 z @5,2 12 @bu,4 @13,1 -2u @1g,2 @5,2 @1l,2 t 1o 1g -cnyji -h @2,1 t 1g @b,4 1e @1r,2 -15 @2,1 \
@21,3 c @2,1 1c @z,2 @1o,3 -4a @2,1 1b 1o -cmkyq -p @1d,1 @27,3 @9,1 -b @2,1 1c @b,3 @2,1 1c @n,2 @9,1 -z @h,1 n @5,2 11 @b,1 o 1a 12 1r 1b -edrj2 -48 \
@2,1 1l @5,2 12 @2,1 1o @b,2 @vk,1 -31 @2,1 1n -eds4i 14 @k,2 1e @d,1 -s @2,1 1p @2,1 13 @8,2 @d,1 -1f @2,1 1r @2,1 15 1m 1a 17 @4z,3 @ug,1 -a5 @2,1 19 \
@5,2 b @2,1 1a 1b @3,1 -a @2,1 1m @h,2 @ur,1 -31 19 -cl7dz 1l -cl7s9 l @8,2 g @2,1 1o @w,2 1e @r,2 -2a @2,1 1c 1o -cmld1 c @5,1 1d 1e @3,1 -c @2,1 1q @h,2 \
@u,2 -37 @u,1 m @5,2 13 @5,2 1e @z,3 1s 1a @wc,3 -3o @2,1 2t @wc,2 -1j @2,1 2w @b,2 @10,2 -r @2,1 1t -edsx1 16 @e,2 -1m @2,1 33"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block091
