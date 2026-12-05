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

/-! Deterministic central-range partition subtree with 3072 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block068
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (3 / 8), (174107142857 / 250000000000)], ![(1207 / 1600), (7 / 16), (361607142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9414, String.intercalate " " [
  "1u 0 3jh 4xs 1 d w 2 9235cnkr cre66i9s 0 6wb 9vk 1 p 1s 2 8z0egy7z @9,2 dlz jr4 1 1d 3k 0 r1b 13i8 0 rel 13i8 1 2r 74 2 1swr6k6h 2jvmu3nk 1 1f 3k 1 2t \
74 1 2v 74 0 dz9 jr4 0 5jz 7wg 1 2p 74 2 8xh113jl @13,2 s55 13i8 2 4kky46gr 6dp3394w 2 2aobf1wh 36ujjmkg 2 14ybcka5 1lf9rta8 0 bal fsw 1 r 1s 1 1h 3k 1 \
2x 74 1 2z 74 1 1j 3k 1 31 74 1 33 74 2 14a37vlz @r,1 2 4hw1lfs3 @10,2 29bv5ok5 @10,2 94e7iflb @1c,2 1k3n 270g 2 1tzil995 @23,1 2 97gye4y3 @9,2 1jqd 270g \
0 79l 9vk 0 2vb 3y8 0 sif @2r,2 svp @3,2 1ly1 @f,2 1lkr @3,2 1l7h @3,2 1ku7 @3,2 ept jr4 0 t8z @i,2 2bz 35s 0 1mol @c,2 5x9 7wg 0 1n1v @6,2 1nf5 270g 1 \
5p e8 1 5r e8 1 5n e8 1 5t e8 1 5v e8 1 5x e8 1 5z e8 1 63 e8 1 65 e8 1 67 e8 1 61 e8 2 w2j8bf5 19xtf1ts 0 1 2 3 4 5 6 7 -99it1 1a7 8 @3,1 z @2,1 t 7 9 \
-9848l -7 @2,1 t 9 @9,1 7 a @6,2 @2,1 i 6 7 b -98513 -2y -985fd i @5,2 i @5,2 @b,3 5 @6,1 h b 9 @6,1 j @2,1 t 9 @9,1 -b @2,1 t 5 6 c @1f,2 -2x @1f,2 @5,2 \
@2,2 s c @1f,2 -7 d @c,2 @2,1 i @8,2 -a e @8,4 6 c b -99jlj @1n,2 h @5,2 j -99jzt i c @1i,3 4 @2,1 u @1i,2 -c @2,1 u b 9 @i,1 -b @2,1 @b,3 @1t,2 u 4 5 f \
7 g h -azbsl -3s @2,1 i @5,2 c @5,2 g a @4,1 -c @6,2 a i -azbsj c -azc6t j @5,2 -1 @5,2 7 j h @8,2 -18 -axxmd @d,6 @b,3 -7 @b,6 k j @10,3 -v @10,7 @b,3 \
-7 @b,7 f 7 b g -azcl3 -3i @2,1 u g -axyex -c @2,1 u @b,3 -c @b,3 -azczd -c @2,1 v 7 b j -axy0n -p @2,1 u j @n,3 v b j @l,1 -d a @c,1 v @5,1 j @e,2 -v a \
@f,2 @2,1 j 5 f c g d -b0qd1 -3l i -b0qcz i @1t,2 d @1z,2 -8 @24,3 @b,1 0 @5,2 g e @7,2 -v -b0qr9 @c,4 @5,2 @b,3 -8 @b,7 c @10,4 -19 @10,7 @1b,5 k @42,6 \
@10,3 -w @c,3 @5,1 -1 @1b,5 @42,4 @b,3 k f c @3r,3 -3k @3r,7 b g -b0r5j -c e @c,2 @3f,2 @e,2 -u e @3,1 u @2,1 j c b j d @e,1 -18 @2,1 i @5,2 c @40,3 d \
@m,2 @2,1 i d @41,1 @7,2 i b j @13,2 -v @i,2 @5,2 @n,4 @16,2 -v @16,2 @5,2 c @2,1 k 3 4 k 6 7 8 -96r98 -90 @2,1 t 8 -985to 7 @2,1 t 7 9 @9,1 -6 h @3,1 u \
@2,1 i 9 @c,1 -c a @8,3 j 6 7 l -96rum -33 -96s8w h @5,2 k @5,2 7 l 9 @7,1 6 @2,1 v 9 -95dog -e @2,1 v @b,3 -b @b,3 @l,1 -d @2,1 u k 6 c @1o,2 -2x @1o,2 \
@5,2 @2,2 u c 9 d @5,1 -8 @2,1 j @5,2 b m -985tm j -96rgc i 9 e @9,1 -t @e,2 e @c,2 b -9860s i @5,2 1 @5,2 6 c l -986f2 -3m @28,3 8 @6,1 @8,2 u 8 -986tc \
-d @2,1 v c @23,3 -p @2,1 u @23,4 v l 9 @l,1 -a @n,2 @b,4 w 4 k @cn,4 -axyt8 -3s @2,1 i @5,2 c m -axyt6 i -axz0c j g a @9,1 -u @9,4 i a @6,2 -6 @6,2 @5,2 \
1 @5,2 7 j h @8,2 -17 -awkfw @d,3 0 @x,2 @b,3 -6 @b,5 @5,1 j j @10,3 -v @10,7 @1b,5 j @y,5 f 7 l g -axzem -3o -awku6 v g -awl8g -d @2,1 v @b,3 -b @2,1 v \
g -axzsw -e @2,1 w 7 l j @l,1 -p @2,1 w j @l,1 -e @2,1 w l j @l,1 -c a @c,2 @5,1 j @e,2 -x a @f,2 @2,1 j k @ct,4 @1r,2 -3m @27,3 -azddm @27,3 @b,3 @3i,4 \
@b,1 @27,3 g e @7,2 -u -azdks @n,4 @5,2 @b,3 -7 @2u,3 @n,2 @b,1 @cw,4 @10,2 -19 @37,7 @1b,5 @b,6 j @10,3 -w @7,1 k @10,5 @1b,7 n @c,2 @2,1 g @8,1 4 f c \
@3x,3 -3q @2,1 w @3x,5 l g e @49,3 j @5,2 c @5,2 g e @g,1 -w @2,1 j @5,2 c @2,1 k c l j d @h,1 -19 @j,2 @5,2 @2,2 j j d @48,1 @o,3 @5,2 d @5,2 l @16,3 -v \
@1b,4 @n,4 @16,2 -x @16,2 @5,2 @n,3 2 3 o 5 6 p 8 -9axdh -92 @2,1 t @5,2 @2,2 t p 9 q @n3,1 -8 @7,1 j @5,2 b @ni,3 r @9,1 -a @2,1 i r i -9axdf b -99j79 j \
@5,2 0 @5,2 6 p @nm,2 -3i @nm,1 h b -9ay5z k @nr,2 p @ng,3 4 @ng,3 @a,1 -c @2,1 @nr,8 @9,1 -b @b,2 5 6 s @1y,2 -2z @25,3 -9cbxx 9 @2,1 t s 9 t @a,1 -9 \
@25,2 t @1u,3 -9axrp k @5,2 -1 @5,2 9 u @f,1 -v @2,1 k u @c,2 a @h,4 0 @5,1 j 6 s @26,2 -3k 8 -9ayk9 i @2,1 u @8,2 -a @8,2 j @8,2 s b 9 @a,1 -r @2,1 \
@26,6 @b,3 -b @2,1 v 9 @l,1 -c u @c,1 v @5,1 k o 5 f p g q @kd,2 -4i @lt,4 @ki,3 @b,3 -9 @6,2 @b,5 g r @mr,4 k i -b24xf @c,3 @b,3 @n,4 @b,4 p j @10,3 -1a \
@n4,7 @b,3 -8 v -b0qr8 k -b0qyd a @8,2 -b @8,5 j @16,3 -15 @1t,7 r i n @1i,2 @2,1 g @o,2 4 @o,1 b @b,3 -c @b,4 5 @z,2 f p @my,3 -3w q @3,1 u @2,1 j g \
-b0rjt -u q @nd,2 @ls,2 b g r @d,1 -v @f,2 @5,2 b @2,1 k g r @l,1 -v @2,1 j @5,2 c @5,2 p b j q @mr,1 -1a @o,2 q w -azcl2 c -azcs7 a w -b0r5i 9 @5,2 j \
@1c,2 -14 @1c,2 q x -azczc c -azd6h a @5,2 9 @5,2 b @1i,3 -16 @1i,2 r @u,2 c -b0rcn @z,4 @5,2 j r x -b0rjs -15 @u,3 @5,1 a -b0rqx a r @10,2 2 @b,4 @15,3 \
5 f s g t @5e,2 -3z -b25bp @5j,4 @5,2 @b,3 @5u,5 0 @b,2 g u @7,2 -w @n,4 @c,3 @b,3 -9 @y,6 l s j @10,3 -1c @6u,5 @d,2 t i n @p,2 @5d,1 f @5d,5 @b,3 -b \
@2,1 @5o,6 j @1c,3 -16 v -b25bo k -b25it a @8,2 -b @8,2 l @8,2 u @u,3 -j @2,1 f @c,2 @u,2 b @b,3 -c @15,3 @b,2 @n,1 b f s b g t @4n,1 -3z @4p,2 @5,2 \
@6c,4 t @6c,4 @5,2 @6c,2 k b g u -b25pz -w @2,1 k @5,2 b @5,2 g u @n,2 -b2649 k @5,2 b @4x,2 k @58,2 s b j t @5t,2 -1m @5y,4 a @5,2 @b,3 2 @69,6 @n,3 \
@w,2 -16 @w,2 @69,5 @b,3 2 @b,7 b j u @v,2 -16 @10,3 -b25py @10,3 @b,3 1 @6,2 @1b,6 u @1b,a @b,3 @1b,8 3 o k 6 p 8 -99ke4 -9k q @u2,2 @5,1 j @8,2 -b r \
@3,1 @8,2 k p 9 @f,2 -s @tq,2 k @tq,2 q @6,2 -7 @u1,6 j 9 r m -99ke2 -u @c,3 @5,1 1 -99kl8 j @b,3 -8 @i,2 @b,3 @5,2 6 p @uj,3 -3o @uj,7 l 8 -99kzi @u7,2 \
v @b,5 p @uj,3 -q @c,2 9 @c,2 q @uv,2 @5,1 k @e,3 -u r @f,2 @2,1 j @h,2 -w r @u,2 @h,2 k 6 s 8 t @2z,1 -3k @39,2 @5,2 b @3e,3 @3a,2 -a -9ayyk j @5,2 b \
@5,1 k s 9 t @2h,2 -t @2s,2 @2x,5 @b,3 -8 @b,7 9 u @3k,3 @c,4 0 @5,1 k @b,3 @n,5 @b,3 6 s @39,3 -3q @2,1 v 8 -99lds -d @2,1 @3k,4 -9 @2,1 u @b,2 -c @b,2 \
s l 9 @a,1 -r t @36,3 k 9 t @37,2 @2,1 j @5,2 c @3q,4 @k,1 -u u @18,2 @2,1 k 9 u @k,2 @10,1 k @5,2 b @5,1 l o k @l8,4 @su,2 -4k @ug,6 j @b,3 -7 @6,2 \
@tg,5 g r @7,2 -v @c,3 -b0ry2 @n,3 @b,3 -8 @6,1 k @b,2 @n,3 p @10,4 -1a @10,6 k q @ub,3 -7 @2,1 f y -azdkr 4 -axz7g a @b,3 -a @um,2 @b,3 -azdrw a j r m z \
@b,1 -16 @d,6 9 @b,3 -9 @z,5 @o,2 r @10,3 -h @10,7 @b,3 -b @2,1 h @b,5 f p l g q -azdz2 -42 @2,1 k q @vp,2 @5,1 j g q @vp,4 @5,2 @v1,4 g r @g,1 -v @n,2 \
@5,2 @n,2 k g r -azedc -x @2,1 k @5,2 c @5,2 p l j @16,2 -1a 10 -azdz1 j -axzlq a q 10 -axzel 3 @6,1 9 @5,2 b @5,2 @1f,3 -16 @vy,2 q 11 -axzsv c -ay000 a \
@5,2 a @5,2 l j r @10,2 -16 -aze66 a @5,2 a @5,2 @b,3 2 @1b,2 @5,2 b @b,1 9 j r @v,2 -16 @v,1 9 11 -azedb b @5,2 @b,3 3 @1b,7 k @m5,4 @6b,2 -41 @6g,5 \
-b0s58 j @b,3 -7 @4e,2 j @4p,3 @8,1 -a y -b0s57 k @8,2 g u @a,2 -15 @o,2 @7k,3 @5,1 k u m 12 @7,1 -9 @2,1 g @o,2 4 -b0scc a @b,3 -a @b,4 5 @b,2 s j t m z \
@c,1 -1n @6a,8 @b,2 @p,4 @b,4 t @6m,3 -i @n,4 5 @6x,4 @l,1 -b @2,1 @6x,6 j u @10,3 -17 @1p,5 @1b,5 @o,4 @2b,4 u @10,3 -i @2n,5 @1b,5 @2n,5 @n,2 b f s l g \
t @7e,1 -44 @7g,2 t @5k,2 c @60,7 g t @7k,1 -17 @7m,2 t @5p,2 c -azekg a @5u,3 @5,1 9 l g u -b0sji -15 10 -b0sjh k -b0sqm a u @6r,3 @12,3 @b,1 @6r,3 g u \
@s,2 -17 @x,6 a @b,3 2 @b,4 a @5,2 s l j @23,3 -1m @23,7 @b,3 3 @b,7 j @29,3 @1c,5 @11,3 @b,3 3 @b,7 l j @2c,3 @9e,8 @b,3 @1b,9 @2n,8 @10,3 @b,3 @1b,5 \
@2y,3 1 2 13 4 5 14 7 15 h i -cqjcj -bc -cp56d j @5,2 -1 @5,2 @b,3 -7 @b,6 k 15 a @7,2 -w -cqjqt @c,4 @5,1 k @b,3 -7 @b,7 7 16 h i -cp4s3 -18 @10,7 @b,3 \
@1b,2 k i 17 @6,1 -2 @2,1 g @8,1 4 16 @13,3 -x @f,3 18 @r,2 @2,1 g v -cqjqs 4 -cp5dh a a i 17 @a,1 -h @2,1 f v -cp56c 5 @c,2 @b,3 -c @n,4 @b,3 14 7 b 15 \
h -cp5kn -3w @2,1 i @5,2 d @5,2 15 h -cp5yx -u @2,1 i @5,2 d @2,1 j b 15 a @g,1 -w -cqk53 i @5,2 @n,2 j 15 a @g,1 -v @i,2 @5,2 @n,2 i 7 b 16 @16,2 -18 \
@j,2 @1b,5 16 @1b,b 16 @16,2 -x w -cp5km j -cp5rr a a @6,2 3 @6,2 @5,2 9 @5,2 16 @1f,2 -15 @1k,5 x -cp5yw j -cp661 a 5 14 c 15 d @47,2 -41 @55,2 @5,2 -2 \
@5,2 d i 19 @5m,2 @41,3 @3q,2 -cqjxx a @b,3 @41,5 4 @b,2 15 e i 1a -azbsj -16 @d,7 i 1a @17t,2 -crxwz @z,6 e @10,3 -i @n,8 19 @l,1 @n,2 @b,5 b c 16 d \
@6d,3 -1k @20,8 @b,2 @61,6 @b,2 d @6d,3 @1c,5 @n,4 @6o,7 @1c,3 16 e @10,3 -18 @o,8 @1b,a e @1b,j @b,3 14 c b 15 d @7a,1 -3y @2,1 j d w -cqk52 d @5t,1 9 \
@5,2 9 -cqkc7 a 15 @6n,2 -14 -cqkjd j @5,2 c @5y,5 b 15 e @m,2 -16 @m,2 @r,5 @b,3 3 @b,7 15 e x -cqkjc -15 -cqkqh a @5,2 9 @5,2 @b,3 3 @16,2 @b,5 c b 16 \
d @7w,2 -1k @81,3 @11,4 @b,3 @8c,4 @b,2 @8c,3 @85,3 -15 @11,3 @5,1 9 @5,1 b @b,3 2 @6,2 @b,4 a @4x,3 @v,2 -18 @16,1 b @2n,8 2 @b,7 16 @2n,4 @2c,7 e @16,2 \
@2n,5 a @5,2 4 5 1b 7 1c h i 1d @ec,1 -4t -egcc3 g -egcqd 4 @8,3 -2 @8,2 v -egcqc 5 -egcxh a h i 1e @a,1 -i @k,3 5 @8,3 @k,8 1c a i 1d @7g,2 -ehqwj @d,6 \
@b,3 -c @b,4 4 @b,1 b a @18,6 @n,6 1e @l,1 @n,5 @b,3 7 1f h i 1g @n,1 -1k @1x,5 @8,2 @1x,7 b h i 1h @2h,7 @8,2 -3 @2,1 h @16,5 1f a @x,3 -19 @x,7 i 1g \
@1s,1 -d @b,7 a @10,3 -j @c,4 6 @2h,3 @b,2 @n,5 @b,2 b 1b 7 b 1c h -egd4n -41 @2,1 j @5,2 e @2,1 i 1c h -eeyyh -u -egdix i @5,2 e @5,1 j b 1c a w -egd4m \
-y -egdbr @5,3 9 @5,2 @6,3 3 @6,1 b @b,5 1c a @s,1 -15 x -egdiw j -egdq1 a @8,2 3 @8,4 b 7 b 1f @1o,2 -1k @1t,3 -eeyk7 @1t,2 j 1f @1o,2 -v @2,1 j @1t,3 \
@5,2 b 1f @1i,3 -z @1i,4 8 @5,2 @1t,8 @b,3 1f @1l,2 -16 @1l,5 a @10,1 3 @a,1 k 5 1b c 1c d @74,3 -3y @4p,1 f v -ehras @4y,4 @b,2 -d @6s,3 @b,2 -ehrhx b d \
@74,3 -j @2,1 h @n,4 @7f,4 @n,2 @b,4 @n,1 a 1c e @8q,4 1i @11,2 @2,1 9 @g,2 -4 @g,2 i 1d 1j @fn,3 9 1j @f,1 7 @h,3 1d @ft,1 -4 @k,1 g @k,1 -5 e i 1e @x,2 \
@1o,2 9 @5,2 @l,4 @12,3 b i 1e @x,2 @1u,2 a @5,2 6 @5,2 @1j,5 c 1f d @7y,3 -1l @9s,6 @89,5 @3b,5 @b,2 d i 1h @3b,5 @n,5 1h 1k @a,1 -e @1d,2 @1y,2 @e,5 1f \
e i 1g @2a,2 -1a @g,2 @5,2 @1y,7 @1k,3 @2a,2 @x,3 @3h,4 a v 1g @i,1 -5 @2,1 h @k,1 -6 e i 1h @3h,4 @12,9 @1z,4 @12,b @1j,4 1b c b 1c d @7i,2 -43 @7n,7 \
@b,3 @7y,2 @a2,5 @n,3 @7w,2 -16 @9p,2 @5,2 9 @81,2 @b,3 3 @b,7 b 1c e w -ehrp2 -19 @10,3 @5,1 9 -ehrw7 b @b,3 @1b,4 @b,4 1c e @1b,a @b,3 @1b,2 b @b,4 a c \
b 1f @2c,3 -1l @2c,7 @2n,5 @al,7 @2n,5 @11,6 @b,3 4 @2n,8 1f e @v,2 -1a @2c,5 @10,2 @b,3 @dp,7 @n,3 @v,2 -17 @1b,6 @2n,b b 13 4 k @10w,4 m -cp6d6 -9u \
-cnrzw j @5,2 0 @5,1 i h m -cnrsq -6 @b,6 @xc,3 @7,2 -w -cp6kc @c,4 @5,2 @b,3 @n,6 @b,2 7 16 @10,3 -18 @d,1 k @5,2 -1 @5,2 @b,3 -7 @b,7 16 @10,3 -x @c,3 \
@5,1 -1 @10,1 k @b,3 @n,4 @b,2 @5,1 l 14 7 l 15 -cnse6 -3s @2,1 w 15 -cnssg -d @2,1 w l 15 a @a,1 -d @2,1 k @5,2 d @2,1 @2n,3 @g,1 -x @2,1 k @5,2 d @2,1 \
j 7 l 16 @g,1 -18 h @10,2 @q,2 16 @k,3 x l 16 @x,2 -e @12,6 @2e,3 @i,3 j @5,2 e @5,2 k @ze,4 @2c,2 -3t @2n,2 @2s,5 @b,3 -7 @b,3 19 @c,2 @2,1 g @8,1 4 15 \
e m 1a -axyt6 -w @a,2 y -cp6kb 3 -cp6rg a m 1a @1lm,2 @b,4 4 @b,2 e @x,3 -h @c,7 @b,3 -b @b,7 @z5,3 @1r,2 -1k @1r,3 18 @5v,2 @j,7 d m 17 @16,4 @23,2 @8,3 \
@2b,2 h @k,5 16 e @x,3 -18 @1r,8 @b,2 @2e,a @18,5 @c,4 b @b,3 -c @1b,7 14 c l 15 d -cp6ym -43 @2,1 j @55,2 @7,2 k 15 @62,2 @69,3 @5,2 @69,3 l 15 e @g,1 \
-w 10 -cp6yl j -cp75q a @8,2 3 @8,2 k @8,2 15 e -cp7cw -17 @2,1 k @5,2 d 11 -cp7cv k -cp7k0 a c l 16 @1f,2 -1k @1f,2 @1k,3 @6r,3 @1k,9 k l 16 e @1a,2 -y \
@1a,2 @5,2 a @1n,3 @6,2 4 -cnsla @b,6 16 @7j,2 -18 @1l,3 -cnszk b @8,2 3 11 -cnssf @8,2 a 4 k @xe,4 m -eezcq -4u -eezjw k @5,2 -1 @5,2 @b,3 -7 @6,1 l \
@b,5 1c a @7,2 -y @n,3 -egdx6 @c,2 l @b,3 @n,2 @b,6 @w8,3 @d,2 -1a @10,7 @b,3 -6 @b,4 -2 @5,2 1f @10,3 -z @n,6 @1b,6 @n,5 m 1b 7 l 1c h -eezy6 -3w @2,1 k \
@2,1 e 1c -ef0cg -e -edls0 y l 1c a @a,1 -f @e,2 @5,2 e @5,2 1c a @i,1 -y @2,1 k @2,1 e 7 l 1f @d,1 -p @2,1 y 1f @u,1 @w,4 1f @w,5 @v,2 1f @1a,2 @2,1 z k \
@t8,4 m 1d @87,1 -3g @3e,1 g @23,1 4 @8,3 -1 @8,1 h y -ege4b 4 -eezr0 a d m 1e @a,1 -h @k,3 5 @8,3 -2 @k,6 @ll,3 @x,3 -19 @l,2 @d,2 5 -egebg a @b,3 -b \
@b,7 e @10,3 -i @10,5 @c,1 b @b,3 -c @b,7 @se,3 @5s,2 -1m @4m,3 1g @5y,2 @j,2 @2m,2 d @50,4 m m 1h @28,4 @2g,2 1f e @o,3 -10 @2i,7 @b,3 @1i,5 @25,5 @x,2 \
@25,3 @3d,3 @15,4 i -ege4c 4 1b c l 1c d @4u,1 -3x @2,1 j @5,2 @5u,4 d @50,1 -x @5u,2 @5,2 e @5,2 l 1c e 10 -eezy5 -z -ef05a b 10 -egeil a @5,1 a @r,2 3 \
@8,2 l @8,2 1c @p,2 -18 @r,2 @5,2 @2,2 l c l 1f @1f,2 -1b @1f,2 @1k,5 1f @1k,5 @2,1 f l 1f @d,2 -g @f,2 @5,2 f @k,3 @11,2 @7y,2 l @5,2 f @p,2 2 13 o 5 14 \
p 15 q @1ht,3 -9z @1ht,3 -cryb8 @1eu,4 @1i4,6 @b,2 -cryid b q @1ht,3 -j @1ht,4 @1jf,5 @9,1 -c @b,3 @y,4 15 r @10,3 -17 @d,5 @10,1 @1b,4 @o,6 @b,2 r @1b,7 \
@1n,4 @1b,5 @1y,3 6 @n,2 p 16 q i 18 @c,1 -1m @20,6 b @b,3 @p,6 @20,2 q i 17 1l -cqjcj @1d,2 a @5,2 6 @2,1 a @t,2 -5 @t,3 17 1m @f,1 -d @h,2 @5,2 6 @5,2 \
v 17 @12o,2 @2,1 g 17 @l,1 -6 @2,1 g 16 r @1i,3 -1o 1n @1u,2 @2,1 9 @1l,2 -4 @2l,3 18 1o @13,4 @5,2 @13,4 18 @i,2 @2,1 g 18 @l,1 -6 @2,1 g r i 17 @10,2 \
-z @10,2 @5,2 7 @1r,4 @m,1 -5 @o,2 @1r,2 @2e,2 g i 17 @16,2 -t @1b,8 @n,2 @1b,3 17 @19,1 -5 @1b,2 14 p b 15 q @1h1,2 -4h @1jt,4 a @5,2 @b,3 @1hh,2 @1j3,5 \
@n,3 @1h1,2 -16 @1k4,4 a @5,2 @b,3 2 @6,1 b @1hs,5 b 15 r w -crypi -17 @10,3 @5,1 a -crywn a @b,3 @1b,4 @b,4 15 r @1lf,a @b,3 3 @b,6 b p b 16 @2c,3 -1m \
@2c,7 @2n,5 b w 17 @c,2 @2,1 g @8,1 -6 16 @2f,3 @1f,7 b @2q,a b b 16 r @13,2 -19 @13,3 18 @2g,1 @13,3 18 @14,2 @2,1 h r @1f,3 -e @c,2 17 @c,4 @b,3 -7 \
@b,7 16 @2x,3 -1n @1i,3 18 @1j,2 @2,1 g @8,1 -5 r x 17 @1x,2 @2,1 h @9,1 -6 @8,3 @h,2 h 17 @9,2 @2,1 g 5 14 s 15 t @bj,3 -4n @aw,7 i 1a @2vc,2 -ctchf \
@bi,6 t @bj,3 -k @bu,b 1p @9n,3 a @e,2 @7p,2 b 15 u @13,3 -18 @13,7 @1e,5 f v -ctcvo 6 -ctd2t b u i 19 @a,1 -k 1q @22,2 @5,1 a v 19 @8y,4 19 @8y,4 @k,3 \
-t 1r @18,2 @k,4 @10,1 @k,8 s 16 t i 18 1s @15,1 -24 @28,2 @5,2 @bj,6 @av,2 h @bj,5 i 18 @2v,2 -s @i,2 @5,2 @n,8 @c6,3 @1d,3 t i 17 @16,2 -10 @1b,8 @bj,a \
i 17 @16,2 @c6,3 @1b,6 @n,a 16 u i 18 @3s,2 -1q @38,2 @5,2 @di,4 @2n,c @3v,2 -t @n,2 @5,2 7 @40,3 @n,9 h u i 17 @16,2 -11 @16,2 @5,2 @2n,g @1b,6 1t \
-crxwy 6 -cry43 b 1t -ctche -1 @5,1 c @t,3 -g @1h,2 @t,2 @1h,3 14 s b 15 t @d8,2 -4k @d8,1 b @5,2 9 @5,2 @b,3 1 @b,3 19 @c,2 @2,1 h 19 @9,1 -6 @2,1 g 15 \
t x -crz3s -1m @cf,3 @5,1 a -crzax a t x 19 @aj,7 19 @f,2 @2,1 g 19 @i,1 @aj,2 h @93,3 @1f,2 -1p @1q,7 u @1l,3 1 @1l,7 @b,3 -6 @2,1 g @b,4 h 15 u @1r,2 \
-1n @19,1 b x 1a @39z,2 @8,1 h 1a -b0rqx -6 @b,1 g u @1u,3 -e @1u,5 @2,1 h @b,3 -7 @n,2 @b,4 g s b 16 t @ep,3 -24 @1k,2 18 @1k,2 @ed,3 @b,2 -7 @b,4 -5 \
@26,2 t w 17 @a,1 -e @c,2 @f0,7 @n,4 17 @n,4 16 t @ev,3 -1n @43,2 18 @ee,4 x 18 @21,2 @b,6 h t @f1,3 -f @f1,6 h @b,3 @n,2 g @b,5 b 16 u @2c,3 -1q @2c,7 \
@2n,5 h @2y,3 @4i,2 u @2c,3 -f @c,2 @2c,2 @c,3 @b,3 -8 @b,7 16 u @2c,3 -1n @4o,2 18 @4o,5 @2n,3 @4o,2 @b,5 u x 17 @a,1 -f @c,2 @2n,7 @n,3 g 17 @l,1 -5 \
@n,2 o 5 1b p 1c q i 1d @rq,2 -5l @rq,2 1l @1q0,5 @1u2,2 @1ql,3 1d @re,2 -ehrhx h i 1d 1m @l,1 -u @s1,3 @1q6,2 -ej5gz @1up,7 @n,2 -5 @n,1 g q i 1e @16,2 \
-10 @16,2 @5,2 @1us,4 1e @1qv,2 @1b,2 1e @1rx,2 @1b,3 1e @16,2 -u @n,2 @5,2 @1y,4 @n,4 g @n,2 @1b,3 1c r i 1d @s5,2 -1q @20,2 1n @1y,1 6 @2,1 @2n,4 @20,8 \
i 1d @sa,4 9 1o @l,1 7 1t -ej5gy a -ej5o3 b v 1d @dc,1 -f -ej5v8 @q,6 r i 1e @19,2 -11 @19,2 @5,2 @3e,2 @23,c i 1e 1o @17,2 -u @17,2 @5,2 -1 @5,2 @1k,2 \
-4 @1k,6 1e @1i,1 -f @w,7 p 1f q i 1g @47,2 -24 @4c,4 @3p,4 @1w8,2 @4c,3 1g @4c,5 1g @4c,4 9 @5n,3 @n,d q i 1h @16,2 -11 @5n,8 1h @o,4 @20,2 i 1h @13,2 \
@1x1,3 @5k,6 @k,5 1h @2l,3 h 1f r i 1g 1n @i,1 -1t @38,3 -ehr3n c @8,2 -5 @2n,f @49,3 -v @o,2 @5,2 -2 @41,1 c @b,3 -5 @b,1 @4k,4 @5,2 @z,3 @4c,2 @z,6 r i \
1h @1i,2 @2z,3 @5,2 @2f,e i 1h @5l,2 -v @2d,4 b 1o 1t -ehqwi @1k,2 @1v,4 @5,2 @w,3 @1k,3 @w,2 @1k,3 1b p b 1c q w 1d @uy,1 -4m -ehrp2 g -ehrw7 -5 @8,3 9 \
@8,2 1d @gj,2 @b,1 h q @1wz,2 -e @1zb,2 w 1e @1x5,2 @h,2 1e @q,2 @2,1 g 1c q x -ehs3c -1n @1wo,3 1d @v8,2 @8,1 h -ehsah -6 @e,3 @210,4 @5,1 a @b,1 a b 1c \
r @1l,3 -1a @14,1 h @1l,5 @b,3 -8 @b,7 r @1r,3 -e @1r,6 h @b,3 @n,3 @b,2 @n,3 1c r @1x,3 -1o @1x,2 1d @fh,2 @1p,1 h @b,3 -8 @b,7 r x 1e @a,1 -e @2k,4 \
@8,3 @2s,3 1e @9,2 @k,2 p b 1f @3u,3 -25 @3u,3 1g @3u,3 h @1r,2 @e,3 @211,4 @23o,4 1f q @211,6 @19,2 @5,2 @b,3 @211,5 a @22c,4 r @19,3 -1c @19,2 1g @31,4 \
@b,3 @3c,3 @b,2 @3n,3 r w 1h @a,1 -f @1w,3 -5 @8,3 @24,5 1f r @1o,2 -17 @2s,1 b x 1g @33,4 @32,2 @e,3 @1w,4 @5v,3 b 5 1b s 1c t i 1d @wn,2 -4g @tf,2 a \
@tf,2 1s @8m,2 -4 @ev,7 @g7,7 @ue,2 -ej62d @gx,3 1p @u,2 -u @u9,3 @5,1 @u9,3 @b,2 @ba,2 @z,i t i 1e @1o,3 -11 @p,7 @1z,c @gm,3 @10,2 1e @y,1 @bm,4 1e \
@1o,3 -v @d4,2 @d9,5 @1z,c @z,4 h @z,2 -6 @2,1 h 1c u i 1d 1q @2v,2 -1s @2v,2 @5,2 -2 @5,2 @b,2 @30,j @nj,3 @y8,3 @3z,7 b @b,2 @z,3 @2b,6 @z,3 -g @20,2 \
@3z,5 u i 1e @1o,3 -12 @p,7 @1z,5 @10,7 @30,2 @10,3 @3z,3 @1z,3 1e @1o,3 @3z,2 @2n,6 @1z,8 @3z,e s 1f t i 1g @5p,3 -27 @1q,7 @b,3 @40,7 c v 1g @21,4 \
@j9,7 @60,8 @1q,3 @60,5 @30,7 @z,6 @30,4 t i 1h @1o,3 @40,2 @1o,6 @1z,4 @k9,5 @10,3 @ip,2 -g @jl,9 @1o,3 -w @7z,c @1z,7 1h @1z,3 i @jo,5 1f u i 1g @5p,3 \
-1t @20,7 @7z,a @30,c i 1g @5p,3 @20,8 @7z,c @z,2 @60,3 @z,2 @60,3 u i 1h @1o,3 -13 @4z,6 @1z,4 -6 @b,7 @30,5 h 1h @1z,5 1h @1z,j @z,e 1b s b 1c t @lj,3 \
-4p @nf,4 @my,3 w 1d @11y,2 -ej69i @lu,6 t @lj,3 @hv,3 @lj,5 w 1e @l,1 @lu,5 @ii,3 1c t @lu,5 g @lj,2 -5 @lu,d t @lm,3 -f @lm,4 @n,4 @b,2 @n,3 @lx,5 b 1c \
u @2c,3 -1s @2c,3 @13n,2 -ej6gn @oh,3 @2n,5 @b,4 u @2c,3 -f @c,2 1e @a,1 @2n,6 @n,3 @b,3 @n,2 1c u x 1d -crz3s @oh,a @b,1 -8 -ej6ns h 1d @13y,2 @b,2 u \
@2n,8",
  "@n,4 1e @l,1 -7 @b,7 s b 1f t @mv,3 -27 @n6,c i @b,5 t @n6,6 1h @r5,5 @b,2 @5b,3 @b,2 @n,2 i 1f t @n7,3 -1p @qi,5 @nf,4 i 1g @1y,4 t @nd,2 -f @6,1 c \
@pp,3 @5,2 b 1f u w 1g @3w,1 -1d @3y,2 @p3,5 @b,3 -8 @b,3 @47,1 -5 @4w,4 @28,7 @1x,3 w 1h @n,4 @2j,5 1f u @20,3 -1q @20,7 @b,3 @6w,2 @b,5 i u x 1h @a,1 -g \
@c,2 @2v,3 @8,2 @2v,3 @8,2 13 o k @24h,4 @2n5,3 -a8 -cqkxm @2k4,3 @2ng,7 @b,1 g y -cql4r @2kf,3 q m 19 @a,1 -h @c,3 @2ng,6 @9,1 -b @y,3 @n,4 15 r @10,3 \
-17 @10,5 -cqlbw @1b,a @b,2 r @10,3 -i @10,5 @n,3 @1b,8 @b,2 p 16 q m 18 @c,1 -1m @2mr,7 @b,3 @p,4 @b,4 q @2ne,3 -i @n,8 17 @n,8 b 16 r @10,3 -19 @30,7 \
@1b,7 @20,3 b r @10,3 -j @10,7 m 17 1o @a,1 -c @2,1 b @5,2 6 @2,1 a @t,2 -5 @2p6,3 p l 15 q @2mj,2 -46 @2mz,7 @b,3 3 @b,7 15 q @2mx,2 -17 @2oi,2 @5,2 a \
@5,2 @b,3 3 @b,7 l 15 r @v,2 -17 @10,3 -cqlj1 a -cqlq6 a @b,3 @1b,4 @b,1 b @1b,3 r @v,2 -18 @10,4 b @5,2 @b,3 @1b,8 p l 16 @2c,3 -1m @2c,6 b @2n,a b 16 \
@2c,3 @1c,5 @2n,6 4 @2pn,2 @2n,6 16 @2c,3 -18 @10,7 @2n,7 @1b,5 @2c,3 -19 @v,1 b @10,5 @b,3 4 @1m,6 b k @225,4 @97,3 -49 @9i,b 1p @c,2 @65,5 @e,2 t @9a,3 \
-j 1s @6z,2 @f,4 -6 @7d,2 m 19 @r,2 @7p,2 a @5,2 @71,6 @w,2 15 u m 1a 1q -b0ry2 -18 @2,1 a 1q @j,2 -crzi2 b y 1a -azdkr -6 @m,1 h 1a -azdrw -7 @p,1 h m 1a \
1r @l,1 -s @2,1 b 1r @l,1 @n,2 a y 1a -b0s57 -5 @n,1 g @n,2 @1t,2 h u m 19 @16,2 -10 @1p,2 @5,2 7 @1u,3 19 @2c,2 @1b,2 19 @m,1 @o,3 m 19 @16,2 -s @16,2 \
@1b,4 b @n,a @238,4 m 18 @3j,2 -25 @a8,2 @5,2 @37,8 m 18 @3o,9 b y 18 @17,4 18 @1u,4 t m 17 @10,2 @2i,3 @5,2 @2i,4 17 @o,4 @n,2 m 17 @13,2 @bx,3 @18,6 \
@k,5 17 @18,4 16 u m 18 @3m,2 -1r @k,2 @52,3 @19,3 @1x,2 @4f,2 @1x,6 m 18 1r @g,1 -t @3r,3 @1w,5 @n,7 @5p,2 i u m 17 @16,2 -11 @52,8 @20,2 @o,3 @20,5 m 17 \
@1b,3 @i,2 @1b,6 @n,a 14 s l 15 t @cz,2 -4q @da,2 @df,5 @b,3 3 @b,4 b @5,2 15 t 11 -cqlxb @c3,4 @5,1 b -cqm4g a t @df,6 @b,1 @as,3 l 15 u @v,2 -18 @10,3 \
1a @4gi,2 @8,1 h 1a -aze66 -6 @b,1 h u 10 19 @a,1 -f @c,2 19 @a,1 @c,3 @b,3 -7 @b,7 15 u @1d,2 -1q @1o,1 b 11 1a @4hb,2 @8,1 h 1a -azekg -6 @b,1 h @h,3 -f \
@h,3 19 @20,2 @2,1 i 19 @9,1 -7 @h,2 s l 16 @36,3 -25 @dy,3 18 @3i,2 @1j,2 @1i,2 t @gz,a 16 @39,3 @gz,8 @3k,5 @en,5 b l 16 u @19,3 -1a @19,2 18 @33,5 @b,2 \
@33,3 @b,5 u 10 17 @a,1 -e @c,2 17 @a,1 -7 @2,1 i @b,3 @n,3 @b,2 @n,3 16 @3q,4 @1z,3 18 @5k,2 @3q,2 @36,1 -6 @e,3 2 @22,3 @5x,3 b o k @20k,4 @31n,3 -57 \
@2zi,7 @31y,a b q @31n,3 -j @n,8 @31y,7 @n,3 1c r m 1d 1n @8w,1 -1a @8y,2 1n @h,1 7 -ehshm a @j,2 -6 @j,2 m 1d @o4,4 a 1o @f,1 @h,4 -ehsor -5 @h,2 r m 1e \
@a,1 @1n,a @o,2 -c @o,2 @s,2 @1q,5 p 1f q @32k,3 -1o @24,7 @b,3 -d @32b,2 @32,7 @32n,2 @1f,7 b @b,3 @n,2 @b,5 c 1f r @10,3 -1c @1b,9 @22,3 @b,6 r @1b,a c \
@b,3 -e @1y,6 c 1b p l 1c q @33c,2 -4c -egepq a @5,2 a @5,1 @ou,3 @6,1 3 @6,2 @b,4 a 1c q 11 -ef0cf -18 -ef0jk a 11 -egewv a @5,1 b q -ef0cg 3 @8,2 l @8,2 \
l 1c r @s,2 -1a @18,7 @b,3 @18,7 @6b,3 @v,2 -19 -egf40 b @18,3 @5,2 @b,3 3 @b,7 p l 1f q -egeim -1o @y,2 l @1e,2 q -eezy6 4 @a,1 @e,3 @3ct,4 @5,2 @34v,2 l \
l 1f @1r,3 -11 @1r,7 r @r,1 4 @11,4 b 1f r -egeww -1a @1l,2 m @1w,3 @34,2 @a,1 m k @1rb,4 m 1d @kw,2 -47 @l1,3 @8a,5 1d @kh,2 @8d,1 i 1d @wi,1 -7 @53,1 i \
m 1d @kz,2 -u @l4,3 @l,1 6 @2,1 b @n,7 @js,2 -ehsvw i t m 1e @16,2 -11 @16,2 @1b,6 @9l,4 m 1e @10,2 @99,3 @5,2 @h,6 @z,1 b 1c u m 1d @kn,2 -1b @ks,3 @j,3 \
@1o,c m 1d @kn,2 @2b,2 a 1r @n,c -6 @n,1 h u m 1e @16,2 -12 @j,2 @1b,4 @1u,6 m 1e @10,2 @2b,3 @15,6 1e @i,1 @15,3 @k,1 -6 s 1f t @a4,3 -1r @2,1 @bf,6 m 1g \
@34,2 -d @t,2 @ci,3 @s,1 @e,3 t m 1h @a,1 -k @q,6 @ai,3 @9,1 -e @b,4 6 @n,2 1f u m 1g @2d,2 -1d @13,7 @1v,1 c m 1g @2a,2 @1h,2 @2f,7 @2w,4 u @1k,5 h @c,2 \
@19,2 @1k,8 @b,2 @n,2 1b s l 1c t @8f,2 -4f @8s,3 -eht31 @8s,3 @b,3 @au,9 t @au,a @b,3 @au,5 b @5,2 l 1c u 10 1d @k9,1 -1c @19,1 i -ehta6 -7 @8,3 b @8,1 h \
1d @kj,2 @b,1 i u @1q,2 -f @1v,5 @b,1 @7n,3 @1k,6 -ehthb @1k,3 @b,3 @1k,8 s l 1f @2l,3 -1r @11,1 c @2l,5 @2w,5 @b,6 1f @2l,3 -1a @2w,6 c t @bs,1 @bu,3 l \
1f u @p,2 -12 @u,3 @41,4 @b,3 @15,7 c 1f @26,3 -1b @10,2 @15,5 u @15,2 @d7,4 c"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block068
