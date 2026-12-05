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

/-! Deterministic central-range partition subtree with 3651 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block071
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (7 / 16), (361607142857 / 500000000000)], ![(1207 / 1600), (1 / 2), (3 / 4)]⟩

private def payload : CompactData.Payload :=
  ⟨11160, String.intercalate " " [
  "1x 0 3jh 4xs 1 f w 2 9ee4vgzt cre66i9s 0 6wb 9vk 1 t 1s 2 1v29zybt 2jvmu3nk 0 dlz jr4 1 1l 3k 0 r1b 13i8 1 35 74 2 99s0jwyn @o,1 1 37 74 0 rel 13i8 0 \
1izt 270g 2 4n9umx5f 6dp3394w 2 9curfmbf @f,1 2 2c0rof8t 36ujjmkg 2 4ot82rtt @9,1 1 1n 3k 1 39 74 1 3b 74 0 dz9 jr4 0 5jz 7wg 0 1jd3 270g 0 1jqd @3,2 s55 \
@13,2 1k3n @6,2 bal fsw 1 6b e8 1 6f e8 1 6d e8 1 6h e8 1 6j e8 1 6l e8 1 6n e8 2 2dd7xsl5 @1l,2 4pyr5nu3 @1l,1 0 axb fsw 2 1w51eneh @2r,1 2 4ri4liih \
@23,2 9i8kh3or @23,2 9jrxwyd5 @39,2 1i99 270g 1 v 1s 1 1p 3k 1 3d 74 1 3f 74 1 1r 3k 1 3h 74 1 3j 74 1 6p e8 1 6r e8 1 6t e8 1 6v e8 0 79l 9vk 0 2vb 3y8 \
0 sif @2l,2 1ku7 @19,2 69 e8 0 1l7h @2r,2 svp @c,2 1lkr @6,2 1ly1 @3,2 ept jr4 0 t8z @c,2 2bz 35s 0 1mol @c,2 5x9 7wg 0 1n1v @6,2 1 2 3 4 5 6 7 8 9 a \
-99ls1 1mk -99lz7 j @5,2 2 @5,1 i @b,3 -7 -987er @b,6 8 b @7,2 -u @n,6 j @b,3 -8 @b,7 7 c @10,3 -1d @10,5 @5,2 9 a d -9877l -8 @2,1 h e -987eq 3 -987lv \
@b,3 @10,2 @2,1 g @b,4 a c @1c,3 -15 @17,1 k @5,2 1 @5,2 b @o,b @b,7 -99lz6 4 -99m6b 9 6 7 f 8 -99mdh -47 9 -987t1 w @2,1 l 8 9 -9887b -z @2,1 l @5,2 c \
@5,2 @k,3 -u b @k,2 @5,1 l 8 b @k,2 -99mrr l @5,2 @k,3 7 f c @13,2 -1d @13,2 9 g -987t0 c -98805 @5,6 c @19,2 -18 @1e,3 h -9887a c -988ef @5,5 a f c \
@1i,2 -15 g -99mdg l @r,1 a b @x,2 2 @6,2 @5,2 b @5,2 c @1r,2 -19 @u,2 l @u,2 b @6,2 2 @6,2 @15,5 5 6 i 8 @57,3 -41 @5p,3 -9b0ch @5p,3 @b,3 @60,8 8 k \
@i,2 -u -9b0jn @n,4 @5,2 @b,3 @n,2 @5,3 1 @b,1 k i c @v,3 -1f @5o,7 j @5d,5 h @5d,2 3 @5d,1 @5o,4 -9 @b,7 c @17,3 @6n,4 @1c,2 @5,2 k @z,d @i,1 @z,5 @6n,2 \
a 6 i f 8 j @5z,1 -4a @61,2 @5,2 b @2,1 m 8 j @64,1 -10 @2,1 m @5,2 b @5,2 f 8 k @g,1 -v @i,2 @5,2 @n,4 k @n,4 @5,2 @n,3 i f c j @5s,2 -1f -99mkl a @5,2 \
c @5,2 @b,3 @5x,4 @5,1 b @b,2 c j @5k,2 -19 @6u,3 -99mrq @5p,3 @b,3 @60,8 f c k @v,2 -16 @1b,7 @b,3 2 @b,7 c k @16,2 -1a -99myv a @1b,3 @5,2 @b,3 @1b,4 \
@b,4 4 5 l 7 m 9 a n -azerl -56 @2,1 g e -azeyq 4 -azf5v @b,4 -8 @b,7 9 a o @a,1 -h @2,1 h @c,2 3 @c,1 a @b,3 -9 @b,7 m b a n -b0tc1 -16 @2,1 @10,5 a \
@b,3 -9 @2,1 h e -b0tj6 @o,3 b @10,3 -i @1b,9 @n,5 @y,4 7 p 9 a q @n,1 -1p @p,4 @1c,4 @b,2 -a @b,7 9 a r @1c,6 @n,4 @b,2 -a s @c,2 @2,1 b e r @f,1 -7 \
@2,1 h r @i,1 -7 @2,1 i p b @1k,8 @29,2 @b,3 @27,1 -a t @x,5 @w,2 @2z,4 r u @1o,3 b @5,2 6 @1f,c h a r @10,2 -r @i,2 @5,2 7 @2,1 a @n,5 i @n,5 l 7 f m 9 \
g -azfd0 -4u -azfk5 a @5,2 b @5,2 @b,3 3 @b,7 m 9 h -azfra -1a -ay1dz a @5,2 c -azfyf 9 9 h -ay16u 3 @b,5 @5,2 f m b @v,2 -17 @10,4 c @5,2 @b,3 2 @b,7 m \
b @1b,3 @16,1 @1b,5 a @b,3 2 @b,7 7 f p @2c,3 -1o -ay0zp @2n,8 -ay0sk 3 @b,4 c @5,2 p @2c,3 @2n,4 @5,1 b @5,2 @2n,5 b @b,5 f p @2n,8 @1b,2 b b g r @2o,2 \
@2,1 i r @a,1 -7 @1c,1 h @b,3 -6 @b,5 @2,1 i p @2o,3 -1t @4a,6 a b h r @1o,2 @2,1 i @e,1 -8 h r @f,2 @2,1 i r @9,1 -7 @2,1 i 5 l i m j @am,3 -4s @am,5 \
-b0tqb @b8,4 @aa,2 g @b,2 4 @b,1 a j @am,3 -i @b9,6 b @b,3 -a @b,4 @n,3 m k @10,3 -17 @d,7 @c8,8 @b,3 k @10,3 -j @n,8 @c8,6 @b,3 b i p j @ad,3 -1r v @f,2 \
@2,1 b e q @9v,4 q @9v,5 @k,2 -r w @3,1 i @k,4 @12,1 -7 @2,1 @k,5 i j a r v @a9,1 -11 @j,2 @5,2 @b3,8 @ag,5 i a r @16,2 -s @n,2 @5,2 6 @1b,3 @n,a p k \
@2h,4 x @1x,b @32,1 -7 @2,1 i @k,3 -s y @k,c -6 @2,1 h k a r @13,2 @2h,3 @5,2 7 @1u,4 @o,4 @2h,7 @16,2 @2h,3 @5,2 @n,8 i r @1v,4 l i f m j @9h,2 -4y \
@9m,3 -b0txg @ax,3 @b,3 @dk,5 @c9,4 j @c9,a @b,3 @c9,8 f m k @16,2 -17 -b0u4l @1b,3 c @5,1 b @b,3 2 o @17,2 @aj,2 @8,2 -6 o @f,2 @2,1 h m k @11,2 -1s \
@16,3 -b0ubq @16,3 k h o @c,1 3 @2,1 h o @a,1 -7 @2,1 i @b,3 -6 @au,2 @b,2 -8 @b,2 i f p j g q @2q,1 -29 @c5,2 q @c5,3 h @b,3 -5 @2,1 h @b,4 i j @cs,3 -g \
@cs,7 @d3,8 -8 @d3,3 j h q @d4,2 @1q,2 q @1q,4 @b,3 @21,3 @b,2 @2c,3 j @d7,3 -f @2o,2 r @2o,5 @b,2 @n,3 @b,5 f p k @2c,3 -1r @2c,7 g q @4a,2 @2,1 @2y,5 i \
k @2n,j @fq,4 k @2c,3 -1u @2n,a -5 @2b,2 @2n,5 k @2n,5 @2c,3 @n,2 @2y,4 @2n,5 @b,3 3 4 z @16e,4 10 -988lk -b7 -96u8a i @5,2 3 -988sq i @b,3 -6 @b,6 j 8 b \
@7,2 -v @7,2 @n,5 @b,3 -7 @b,7 7 c @10,3 -1d @10,1 j 10 11 @6,1 2 @2,1 h 12 -96u89 2 -96ufe 9 9 10 d -96u14 -f @2,1 @c,6 10 d @16,2 @b,6 a c b @10,3 -15 \
@10,3 -988sp @o,4 @b,2 -7 @b,5 -988zu a b @10,3 -g @1n,7 @1b,4 @n,4 3 @b,2 6 7 13 8 9 -96umk -4d @2,1 l @5,2 c @2,1 m 8 9 -96v0u -11 @2,1 l @5,2 c @2,1 m \
13 8 b -98970 -u @2,1 l b @n,2 14 -9896z m -96uto 9 8 b @j,1 -1a @q,2 @5,2 d 15 -96v0t l -96v7y a 7 13 c @1c,2 -1n 14 -96umj @p,3 9 @6,2 3 @6,1 a @5,2 c \
@b,2 c @1l,2 -1a @v,4 9 9 @6,2 4 -95gni @5,3 d @b,2 13 c b @s,2 -15 @x,6 a @b,3 @18,2 @1d,3 d @18,3 b @v,2 -1b @v,2 @10,5 @b,3 4 @b,7 z @17k,4 @6i,2 -42 \
@6q,2 10 -99n60 @7i,3 @b,3 @76,6 @4s,2 j @5f,1 9 8 k @l,2 -14 @f,3 @q,2 -99nd6 j @b,3 -7 @l,5 10 16 @9,1 -6 @2,1 @6b,6 i c @80,4 -1p @6p,7 @70,b j @6p,3 \
-h @n,8 @70,8 @1n,2 c k @8b,9 @1b,4 @29,2 @20,4 @o,3 k @1b,8 @c,2 @1b,4 -8 @2,1 i @y,5 6 i 13 8 j @7m,1 -4g @2,1 m j @7m,2 c -989e4 9 @5,2 d @5,2 8 j \
-989la -1b @2,1 m j @58,2 c @7p,2 15 -989l9 d -989se 9 13 8 k @x,1 -14 @z,2 k @z,9 a 8 k @p,2 -1c @p,1 @u,6 @b,3 3 @6,2 @b,4 a i 13 c @20,3 -1p @7u,3 \
@16,3 a j @92,6 @b,4 c @26,3 -1c @26,4 @2b,3 @b,3 3 @b,3 @95,6 @2c,3 -15 @2c,7 @b,3 3 @6,2 @1b,6 @2n,f @3s,5 @2o,3 @8,1 i 4 z @19h,4 10 n -ay1l4 -5q @2,1 \
h 12 -ay1s9 2 -ay1ze @b,4 -7 @b,6 a 9 10 o @a,1 -g @c,7 @b,3 @n,8 m b 10 n -azg5k -16 @o,8 @b,2 -7 @2,1 @b,6 b @10,3 -h @2,1 i @1b,7 @l,1 -8 @2,1 @b,6 7 \
p 9 10 q @n,1 -1o @1c,8 @b,2 -8 @10,7 9 10 r @2n,6 3 -awney a @b,3 @n,2 @b,4 @n,2 p b @10,3 -18 @20,8 @1b,7 @o,3 b @10,3 @2n,9 @1b,4 @n,6 l 7 13 m 9 14 \
-ay26j -4j -ay2do @5,3 d @5,2 @6,3 4 -awnt8 @b,6 m 9 15 -awo0d -1b -awo7i 9 15 -ay2kt d @5,2 @b,3 4 @6,1 a @5,2 c @5,2 13 m b @v,2 -16 @1b,7 @b,3 4 @6,1 \
a @5,2 c @5,2 m b @16,2 -1c -ay2ry @1b,4 @5,1 a @b,3 3 @1b,3 @b,4 7 13 p 9 14 -awnm3 -1p @2c,1 @11,4 @5,2 @b,3 @2n,2 a @5,2 @b,3 p @2c,3 -1c @2n,3 @5,1 \
@2n,2 a @2n,c p @2c,3 -17 @2c,7 @2n,4 @1m,5 @b,1 b p b @v,2 -1e @2c,7 @b,3 @1b,4 @49,3 a z @17w,4 @91,3 -4c @8e,3 -azgcp @9c,a @b,1 3 -azgju @i9,3 @91,2 \
-i @91,4 @6e,3 @9c,5 @n,6 m k @10,3 -17 @1b,5 @d,2 @b,3 @a0,4 @o,2 n @c,2 @2,1 i k @13,3 -10 @f,5 o @f,4 @e,3 -q @e,3 o @f,2 @2,1 i @h,2 -8 @h,2 i p j 10 \
q @i,1 -29 @bd,7 @b,3 @1o,4 q @2o,2 @2,1 i @e,1 -8 j @9r,a @a2,3 @o,1 -9 w @c,2 @5,1 c @e,2 -9 @e,2 p k @16,3 -19 @16,4 @21,4 q @17,2 @2,1 @1y,4 -r @h,9 \
@2i,3 @oa,3 @1f,2 -11 x @j,2 @1f,3 r @1g,2 @2,1 j @11,2 10 r y @1x,2 @f,2 @2,1 7 12 r @12,4 r @12,2 @1j,2 l i 13 @m0,3 @7i,1 -56 @7y,3 -azgqz @al,3 @b,3 \
@al,9 j @al,a @b,3 4 @6,2 @5,2 c @5,1 b 13 @mc,3 @16,1 -18 n @w,2 @2,1 i 14 n @9,1 -5 @2,1 i n -azgy4 -8 @2,1 i k 14 o @1g,1 -f @2,1 i @k,1 -8 14 o @1z,2 \
@2,1 j o @k,2 @v,2 m k @1d,2 -1w @1i,3 n -azh59 d @8,1 i n @9,1 -8 @2,1 j @h,3 -f @1z,4 @2a,3 i 13 p @30,3 -1r @30,4 @3b,2 @nb,3 @6,1 3 @b4,2 @b9,6 @30,3 \
-1e @11,7 @3b,8 @b,2 b 13 p k @v,2 -19 @1b,3 q @2o,2 @2w,4 @e,3 @4p,5 @1p,2 b p @2f,3 -1f @y,2 @1e,5 @b,3 @1e,8 2 3 17 5 6 18 8 19 @21r,2 -ag @233,2 \
@23j,4 k @b,3 -9 @b,7 8 1a @7,2 -v @246,3 -9cewx @c,3 @b,3 @n,2 l @246,4 l 18 c @10,3 -1h @1b,9 @22w,3 @2,1 @22w,6 @b,7 -9b0jm @b,3 c @1c,3 -16 @z,6 l 1a \
@o,3 -a @o,5 -9b0qr b @z,9 @b,1 a 6 18 f 8 19 -9b0xx -4e @2,1 m 19 -99mdh c @5,2 8 19 @23j,4 @5,2 @246,5 1a @g,1 -v @i,2 @5,2 @n,4 1a -9b1c7 -10 @2,1 m \
@5,2 c @5,2 18 f c 19 @22f,2 -1h @22k,6 b @b,3 1 @b,4 d @5,2 c 19 @22f,2 -1b @22v,4 d @5,2 @b,3 2 @236,7 f c 1a g -9b0xw -16 -9b151 a @5,2 c @5,1 b @b,3 \
@1b,4 @5,1 d @g,2 c 1a @1b,6 -9b1c6 @1b,3 @b,3 @1b,5 @b,3 5 6 1b 8 1c @6j,2 -48 @6d,3 @6o,2 -9cf43 k @b,3 @7b,4 @b,3 l 8 1d @7,2 -w @7,2 @5,2 1 @5,2 @b,3 \
-a @b,4 @n,3 1b c 1c @67,2 -1j @1b,5 @5,2 1c @6c,c @1m,2 @8,2 l @8,2 c @19,3 -18 @14,1 m @1k,4 m @1k,4 @l,5 @t,3 @e,2 6 1b f 8 1c @65,1 -47 @67,2 @5,2 \
@6c,4 1c @6c,3 n @5,2 b @5,2 f 8 -9cfid -w 1d @i,1 y @5,1 n 8 1d @d,1 -11 @2,1 o @5,2 @k,3 1b f c @13,2 -1j @2,1 n 1c @5l,4 @5f,7 1c @5a,2 -1b -9b1jb \
@5f,4 @5,2 @b,3 @5f,4 @b,3 b f c @1o,2 -18 @15,2 1d @6q,5 @5,5 c 1d @p,2 -1c @p,2 @1x,1 d @8,3 c @1d,6 b 17 5 l 18 m 19 a n -b27wh -5k @2,1 @1x4,8 @9,1 \
-9 @b,6 b 19 @1wt,3 -k @1wt,7 a o @l,1 -a @2,1 i @b,5 m 1a @10,3 -19 @d,3 -b283m 4 -b28ar @1b,8 @b,3 b 1a @10,3 -k @c,4 5 @1yf,4 @n,9 18 p 19 @1ve,3 -1t \
@20,3 @1vb,2 4 @1u0,2 @1vv,9 @1vu,2 @h,b 19 a r 1e @h,1 -12 @1v0,2 @5,2 @1xm,2 c @1v5,b a r 1f @g,1 -t @i,2 @5,2 @n,e p 1a a q @2n,1 -1s @4n,4 @30,2 b \
@b,3 @4b,2 @3b,5 @3n,3 r 1g @15,1 -l @17,2 @5,2 @1z,g @x,1 -t 1h @35,2 @5,1 @k,c l 18 f m 19 @1vu,2 -52 @1wd,7 @b,3 2 @b,7 m 19 @1w2,2 -1c -b0uiv b @5,2 \
c @5,2 19 h o @7,1 2 @2,1 @1vw,6 @h,2 -5 o @i,1 a @2,1 i f m 1a @14,2 -1q @19,3 -b28hw d @5,2 @b,3 @1k,2 b @1k,6 1a @1k,a @b,3 2 @19,5 @1h,3 @e,2 18 f p \
19 @1uk,3 -1u @1uk,3 @13,1 -7 @2,1 @1uv,8 @b,4 19 g r @a,1 -g @c,2 @1uv,7 @n,4 r @n,4 p 19 @1uk,3 -1v @1x7,7 h q @1w,1 -6 @2,1 j q @1z,1 @1u8,3 19 @1uk,3 \
-g @1x7,7 h r @n,2 @1xi,9 1a @2c,3 -1s @2n,8 @1z,2 @3x,2 1a @26,3 2 @26,6 j @2h,c 1a @26,3 -1v @5t,2 @26,2 -7 @4c,4 -6 @8,2 b @2,1 j 1a @23,3 -h @2q,2 r \
@2q,4 @2e,4 @b,5 @n,2 5 l 1b m 1c @dd,3 -50 @cq,7 @b,3 @ec,4 @b,4 1c @dd,3 -l @c,7 @ez,7 @ao,2 @b,2 @ka,3 n -b3mgx -1a @o,6 c @b,3 -a @2,1 @bc,4 @o,2 1d \
@1b,5 @c,6 a o @n,2 @1b,7 1b p 1c @cd,3 -1w @p,8 @co,4 @p,6 1c @c1,3 -m @2,1 j @1z,3 @bs,1 c @b,3 -b @n,6 c p 1d @10,3 -1c @d,7 @b,3 @o,8 1d @1b,5 @n,7 \
@b,2 -c @1m,4 @b,3 l 1b f m 1c @bp,2 -4p -b28p1 b @5,2 c @5,2 @b,3 1 @bu,3 @c5,2 @b,2 m 1c @6z,2 -1d @bu,3 -b28w6 d @5,2 @b,3 1 @c5,4 @b,3 f m 1d @v,2 \
-19 @1b,7 @b,3 2 @b,6 c m 1d @16,2 -1d -b293b a @1b,3 @5,1 b @b,3 2 @1m,5 @b,2 1b f p 1c @a4,2 -1w @2c,4 @e6,2 c @b,3 @2n,2 c @eh,4 c p @2c,3 -1e @2c,7 \
@b,3 @1c,4 @b,3 c f p @2c,3 -1c @27,2 @2c,5 @b,3 @1b,4 @3y,4 p 1d @1b,6 @3y,3 @pv,3 @1b,9 3 17 z @13h,4 @1z2,2 -b8 @1z8,2 @1zd,4 k @b,2 @1z5,2 -8 @1x5,3 \
-99nd5 2 -99nka a @b,3 @1xg,4 @b,1 3 @b,2 8 1a @u,2 -15 @z,3 -9b1qg @z,3 @b,2 @z,7 @o,3 @z,b @145,3 @1yt,3 -1s @2,1 i @1o,3 @1z4,9 @p,4 @n,2 d @a,1 -i \
@1zg,6 a @b,3 @n,6 @b,2 c 1a @10,3 -17 @1b,4 @20,4 @b,2 @2b,2 @b,6 @n,2 @1b,6 @c,2 d @d,2 @13,1 i @e,3 -p @21,6 b 6 18 13 8 19 14 -99nrf -4l @1wr,3 @5,1 \
d -99nyk 9 @b,2 @1x2,5 @b,2 @20o,3 19 @1x2,9 a @b,3 2 @b,7 13 8 1a @v,2 -15 @16,2 @1b,4 a @b,3 2 @6,2 @5,2 e @g,2 8 1a 15 -99o5p @1b,2 9 @5,2 e -99ocu a \
@b,2 @1b,5 @b,1 @1b,3 18 13 c @2c,3 -1r @1ze,4 @1zp,3 @b,3 2 @b,3 d @c,2 @2,1 i @f,2 -8 @2,1 j c @2i,3 -1w @2i,4 e @1n,2 @b,2 d @1zw,2 @2,1 i @1h,2 -8 \
@2,1 i @b,3 -4 @b,7 13 c @2u,3 -1p @4g,6 @35,3 @1m,2 3 @1o,6 i 14 d @i,1 -5 @1z,8 @36,3 @1z,5 @36,3 @b,2 @1z,9 j @b,3 -5 @1z,7 z @17e,4 @a4,2 -4s @a4,2 \
@a9,3 -9b1xm k @b,2 16 @7,1 -9 @89,8 @a,1 -8 @8,2 l @b5,3 1d @a,2 -16 @r,2 @w,4 l @b,3 -9 12 -9b1xl k @81,2 @t,3 @e,2 @17q,3 @9a,3 -1k @9l,9 @k,1 @aw,7 b \
@n,2 @97,2 -j @n,8 @b,2 @a8,5 4 @b,2 c 1d @10,3 -18 @2,1 @o,5 @2jx,3 @1v,2 @b,3 @25,1 3 -9b24q b @n,2 d @a,1 -k @n,8 @b,2 @n,4 @1b,4 6 1b 13 8 1c -99nrg \
-4o @2,1 n 1c @6d,2 c @9c,4 @6i,3 8 1c @8w,2 -1d @97,2 @9c,5 @b,3 2 @b,7 13 8 1d -9b2bw -17 @2,1 o 1d @15,6 -9b2bv @ah,2 @52,3 @p,2 -1e @u,7 @b,3 @15,2 b \
@b,5 1b 13 c @26,3 -1u @26,6 b @b,3 2 @2d,3 @2,1 j @8,2 -5 @7,2 c @29,3 @1f,8 @b,2 @8f,c @i,1 -5 @2,1 @b,6 13 c @2r,3 -1r @1l,2 @1q,5 @b,3 @dj,7 b c \
@2r,3 -1f @1n,6 b @32,b 17 z @1an,4 @1zk,3 -5n @1w9,3 n @1v7,4 @1zn,2 @1yr,3 10 n -b0uq0 -q @2,1 @h,c @z,2 @204,6 @1zq,a 10 o @z,2 1f @1x7,5 @k,2 -9 @k,6 \
j m 1a @1l,3 -1r @1l,4 -b0ux5 @1l,7 j @h,3 -r @h,6 @2,1 j n -b0v4a @1k,3 @z,2 @1l,2 -11 @i,3 @22,4 j @1i,5 @h,3 @z,4 o @1g,3 @h,5 i @1c2,3 @20b,3 -2c 1e \
@2m,5 @20e,2 @2m,2 j @20e,4 i 10 q @34,2 @20w,2 c @5,2 6 @n,5 -8 @211,7 19 10 r @16,2 -12 @j,2 @5,2 7 @o,3 @20n,2 @1b,3 @20n,3 @2f,3 r @16,2 -s @217,9 j \
@j,2 p 1a 10 q @2w,1 -1a 1g @2e,e j @k,3 -s @2,1 j @239,5 @h,6 1a @239,3 -12 @12,6 @1l,2 @2t,2 @1l,3 10 r @x,1 @238,2 @274,3 4 @b,1 b l 18 13 m 19 @21h,3 \
-4s @21h,6 j @b,3 -6 @218,2 @b,4 i @n,2 @21k,2 -f @n,2 @21k,3 @c,2 @b,3 @22f,3 @b,4 j m 19 @21q,3 -1w @2,1 i n -azhce @21q,2 i @b,3 -5 @b,5 @2,1 j @n,2 o \
@a,1 -g -ay2kt j @22c,2 @8,3 d @2,1 j o @i,1 -9 @22l,2 13 m 1a @29,3 -1r @2k,a @24c,7 j @n,2 @29,2 -g @29,7 @2k,c 1a @29,3 -1x @29,7 @2k,b @n,2 @2k,3 \
@2c,5 @n,3 @b,2 @n,2 j @m,2 18 13 p 19 @23e,3 -1v @4u,2 @1m,2 @8,3 @26a,3 @8,2 @h,2 @6,1 @250,4 @d,2 @b,1 b p 19 @23m,4 a 15 @3w,2 @23b,2 @b,3 3 @23x,4 e \
@g,2 13 p 1a @v,2 -1a @v,2 @10,5 @b,3 3 @b,7 p 1a @16,2 -1f @2d,1 @1b,3 e @5,1 b @b,3 @1b,4 @b,4 z @1c2,4 @dv,3 -4l @cw,3 @cv,2 @dr,1 b @b,3 -9 @9p,3 \
@b,4 @n,2 @dj,2 -k @c,5 o @d,2 @dx,5 @af,4 @q,4 m 1d @13,3 -1a @d,7 10 n -b29ag -8 @2,1 @1p,3 4 @b,2 @n,2 @10,2 -l @n,4 @c,3 @b,3 @21,2 @n,6 @1c5,3 @c4,3 \
-1x @1c,5 @b5,2 @b,3 @2q,5 @p,3 @n,2 @bs,2 @2q,4 @2jz,3 c @b,3 -a @n,5 @y,2 p 1d @10,3 -1b @2n,6 c @b,3 @o,6 @b,2 @n,2 @10,2 @2n,9 @de,3 @n,7 l 1b 13 m \
1c 14 n -b0vbf -4y @2,1 @d3,5 j 14 @8,1 -5 n -b0vik a @2,1 j @k,2 @ar,4 @8t,4 @h,1 @74,3 m 1c @a7,3 -1f @ai,c j @b,5 @n,2 @9,1 -h @7b,2 @7g,5 13 m 1d \
@17,2 -1a @1l,1 b @5,2 e @5,2 @b,3 2 @b,7 m 1d 15 -b0vpp -1g @19,2 a @2,1 k @8,2 -6 -b0vwu @p9,3 @6,1 3 @1e,3 @5,1 e @b,2 1b 13 p 1c @9q,2 -1x @9v,7 @b,3 \
@a6,5 e @a6,3 @2f,3 -1g @2f,7 @b,3 2 @6,1 c @2q,6 p @2f,3 -1c @10,3 @2f,3 @s7,3 @16,1 2 @b,1 c @4d,4 c p 1d @v,2 -1h @2c,5 @5,2 @b,3 @2n,2 @1b,6 1 2 1i 4 \
5 1j 7 1k 9 a 1l 1m -azerl -db @3x4,2 1m -cqmbl 7 @2,1 a e 1l @3wm,2 -cp7ya i -cp85f -7 a 1l @4a6,2 @4aw,2 a s @k,3 b @k,4 -cqmiq h 1l @3vc,2 @n,1 i 9 a \
1n @13,2 -10 @j,2 @5,2 6 @o,3 @15,1 @i,2 b a 1n @10,2 -b @c,2 @15,6 1n @13,1 @15,2 @1p,2 -8 1k b a 1l @4ai,2 -19 @4an,3 @2b,8 @m,2 @1r,3 -cqmpv i a 1l \
@4ai,2 -s @n,2 t @1q,5 @n,a @1x,3 @16,2 -11 @j,2 @1b,4 @1x,6 h 1n @m,1 @1b,4 1n @16,2 -s @i,2 @5,2 @2k,9 @n,5 7 1o 9 a 1p @i,1 -29 @2,1 h @3l,2 4 @3l,3 \
1p @3g,2 -a @2u,2 @10,2 e @v,1 @e,3 9 a 1q -cp7r5 -j @2,1 i @q,6 1q @4a,3 @b,6 1o @13,3 @2m,2 -1b @2r,8 @23,2 @1y,1 @h,3 @2g,2 @v,2 c @3w,4 c @h,5 @1c,4 \
-k @1c,3 @c,1 5 @1n,4 @o,2 -c @o,2 @2d,5 @q,2 1j 7 f 1k 9 g -cp8ck -4j -cp8jp a g 1l -ay0sk c @8,1 h @8,1 -7 @e,3 3 @6,1 b @5,2 b @5,2 1k 9 h -cp8qu -1b \
-cp8xz a @5,2 c @5,2 @b,3 3 @6,1 b @5,2 b @5,2 f 1k b g 1l -azfd0 -19 -cqmx0 h 1l -ay0zp -7 @11,1 i @b,3 -6 @b,1 i 1l @3z5,2 -cqn45 i @1i,3 -f @1n,3 @e,1 \
c @b,1 a 1k @17,3 @1n,4 1l -ay16u c @8,1 i @8,1 -7 @e,3 @1q,2 @21,5 b 7 f 1o @2r,3 -1r @2r,7 @32,b 1o @2r,3 -1c @2r,4 @32,6 4 @32,8 1o @v,3 -1b @2f,5 \
@5,2 @b,3 @1b,5 @b,3 1o @v,3 -1d @1b,6 b @2n,5 @b,6 5 1j i 1k j a 1l @4b3,2 -4j @b1,2 v @b1,f a 1l w @bo,2 @4b8,3 @70,2 -cs0w1 @n,c j a 1n @16,2 -12 \
@16,2 @5,2 @b1,e a 1n @16,2 -t @i,2 @1b,3 @n,5 -6 @n,7 1k k a 1l @4b9,2 @2gm,2 b x @1y,1 @20,e a 1l @4be,6 @l,1 6 @2,1 c e 1l @2dq,2 -cs136 @n,6 k a 1n \
@16,2 -12 @16,2 x @3b,5 @2n,9 @3a,3 @16,2 -u @16,2 @1b,6 @n,a i 1o j a 1p @3v,2 -2c @40,8 @cx,6 @3p,2 @i2,3 @3u,4 @cx,6 j a 1q @u,2 @cy,2 b @cm,4 5 @w,3 \
@en,6 @b,4 1o k a 1p @2y,2 -1c @r,2 @33,3 @1q,4 -6 @1q,4 @2s,2 -b @3f,2 y @3k,5 @h,4 k a 1q @u,2 -l @ec,6 @1q,5 @r,2 @eq,7 @e,2 c 1j i f 1k j @d1,3 -4o \
@d1,4 -7 @d1,2 @b,3 -7 @b,7 j g 1n @a,1 -f @c,2 @9,1 -7 @8,3 c @8,4 1k j h 1l -azfra -1d -cqnba j 1l @4pr,2 @ai,1 i @b,3 -6 @b,1 i 1l @2et,2 -cqnif i j h \
@9,1 -f @b4,3 @5,1 c @b,1 @fh,3 k @1u,3 -1b @25,a @fh,5 @b,3 k @1x,3 -g @2,1 j @25,b k @25,5 @1u,6 @25,a j k @20,2 -g @20,2 @25,5 i f 1o j @eg,2 -1u \
@18,1 c @5,2 b @5,2 @b,3 2 @eg,1 @b,3 @hb,2 b 1o j @el,6 @11,2 @5,2 @b,3 @el,7 c f 1o k @v,2 -1d @1b,4 @10,3 @b,3 3 @6,2 @b,4 c 1o @2c,3 -1e @2c,4 d @5,2 \
@b,3 @1b,4 @b,4 4 5 1r 7 1s 9 a 1t @o5,1 -5n -egfb5 i e -egfia 4 -egfpf c a 1t @7t,2 @b,4 5 @b,1 b 9 a 1u @a,1 -k @2,1 j @n,6 @b,2 @n,8 1s b @10,3 -1d \
-ehtvl @o,7 @1b,3 @b,1 i e -ehu2q @o,3 b a 1u @a,1 @1b,a @b,1 @n,2 @b,6 7 1v 9 a 1w @n,1 -1u @p,2 -egfib 5 @8,3 -1 @8,3 4 9 a @6,1 -8 @6,1 n @5,2 -1 @5,1 \
o 1v b @l,3 -13 @t,6 @1d,1 @t,4 5 b @o,2 -9 @o,2 @t,4 p 1r 7 f 1s 9 g -egfwk -4f -egg3p b @5,2 b @5,1 c 9 -egfwl 3 @2,1 n 1s 9 -eggav -12 h -eggau n \
-egghz b 9 -ef1qf 4 @a,1 n f 1s @r,3 -12 @w,4 c @5,2 b @u,1 4 @w,3 b @u,2 -12 @u,2 @5,2 c @5,2 b @x,1 @z,3 7 f 1v @1l,2 -1i @p,2 9 -ef1c5 f @5,2 1v @1i,2 \
-12 @2,1 n @2,1 g f 1v @19,2 -g @f,2 @5,2 g @k,3 @13,2 -13 @2,1 o @2,1 g 5 1r i 1s j @5s,3 -3v @5s,5 -ehu9v @6e,4 @5g,4 @b,3 c j @5s,3 -l @6f,6 @63,8 \
@n,4 1s k @10,3 -1f @d,7 @1b,b k @10,3 -m @n,8 @1b,a i 1v j @6d,3 -1x @e,2 @62,1 6 @6l,4 @8,2 -ehu2r 5 j a @6,1 @6l,4 @d,2 @6l,2 1v k @l,3 -14 @2,1 k \
@l,2 @t,7 6 k @o,2 -a @6,1 p @t,3 @5,1 q 1r i f 1s j @6d,2 -4k @79,2 g -ehuh0 @7e,3 @b,3 3 @b,3 @6t,3 c 1s j @6j,2 -1f @6j,1 c @6o,5 j @6o,4 f 1s k @10,2 \
-12 -ehuo5",
  "@15,3 c @5,1 b @b,3 @15,3 -ehuh1 @4q,3 @x,2 -13 @12,3 -ehuva @12,2 c k @10,1 3 @2,1 p i f 1v j @6z,1 -1l @71,2 @5,2 @76,2 o 1v @1l,2 @76,5 f 1v k @7q,2 \
@19,1 o @5,2 @8a,2 @3z,3 @g,1 -14 @13,2 @k,2 1i 4 z @192,4 10 1l -ay1l4 -ao -cp954 i 12 -cnurt 3 -cnuyy a @b,3 -9 @b,3 -cp9c9 @b,3 9 10 1n @a,1 -h @n,8 \
@b,2 -8 @b,7 1k b @10,3 -19 @10,5 -cp9je @1b,a @b,1 b b @10,3 -i @c,7 @b,3 @n,8 7 1o 9 10 1p -cnuko -1r @2,1 i -cnuru 3 @8,2 @k,1 1 @2,1 j @8,2 9 10 @e,1 \
-7 @6,1 l 10 1q @6,1 1 @2,1 @e,3 1o b @o,3 -10 @o,2 @38,5 @b,3 @1l,2 @b,4 @28,4 1q @a,1 -j @1b,4 @8,3 @1j,3 -cp9ca 4 1j 7 13 1k 9 14 -cnv63 -4g -cnvd8 a \
@5,2 d @5,2 9 -cnv64 4 @2,1 n 1k 9 -cnvke -14 15 -cnvkd n -cnvri a @8,2 5 @2,1 m @w,2 b @r,2 -z @r,1 b 14 -cp9qj c -cp9xo b @b,3 3 @b,4 @17,3 1k b @10,2 \
-1e @10,2 @5,2 d @5,1 b b @13,1 4 @2,1 n 7 13 1o @1r,2 -1h @1r,2 @5,2 f @5,2 1o @1w,3 @j,2 9 -cmgzy f @5,1 o @n,2 b @g,1 -11 @i,2 @5,2 @n,2 o 1o @16,2 \
@n,3 @5,2 @n,3 z @138,4 @6j,3 -4b @67,8 @6u,a j @6u,j 4 @7s,2 1k k 10 1l @466,2 -1a @2,1 b -cqnpk 7 @1e,7 @465,5 @e,3 -cqnwp @e,3 k 10 1n @a,1 @63,3 @1h,7 \
@b,1 -a @2,1 @b,3 @1h,2 b i 1o j @74,3 -1u @p,8 @b,2 -a @b,4 @p,3 j @7f,6 @77,1 @7f,6 k @8,2 1o k @u,3 -11 @15,6 c @b,2 @1s,1 -b @l,2 @b,5 k @x,3 -k @8c,4 \
@15,8 1j i 13 1k j @78,2 -4k @7j,2 @7d,3 @5,1 a @b,3 4 @b,4 @7z,3 1k j 15 -cpa4t -1f @7j,2 @5,2 d -cpaby b j @7u,2 3 @b,5 @5,2 13 1k k @v,2 -1b @1b,6 b \
@b,3 3 @b,7 1k k @1b,3 @16,1 a @5,2 e @5,2 @b,3 4 @1h,2 @1m,5 i 13 1o j -cp9qk -1u @2,1 o j @8i,2 @5,2 1o j @8b,1 -15 @8d,2 @5,2 @95,5 @1o,3 -11 @1z,8 \
@r,1 4 @2,1 p 1o k -cpa4u -16 @2,1 p k @t,2 @5,2 4 z @wn,4 10 -ef24o -5g -ef2bu m @5,2 1 @5,2 @b,3 -7 @6,1 n @5,2 0 @5,2 1s b 10 -eggp4 -12 @c,3 @5,1 @n,3 \
b @n,6 @b,1 @n,2 o @vb,3 @d,2 -1j @10,7 9 -ef24q -7 @8,2 o @8,2 1v @x,3 -13 @k,4 @18,2 n @18,5 o @v,4 o 1r 7 13 1s 9 -ef2q4 -4o @2,1 o @2,1 f 1s -ef34e -h \
-edojy 14 @e,2 b @a,1 -f @e,3 g @e,3 @2,1 13 7 13 1v @a,1 -u -edo5o 14 1v @o,1 @q,4 @b,2 @p,2 @b,2 @11,3 15 z @tb,4 @2z,2 -3y -eggwa @3f,4 @5,2 @b,3 -8 \
@27,3 @3f,2 @b,1 o 1s k @7,2 -13 @n,6 o @b,3 -8 @6,2 @n,5 @rz,3 @8,2 -1l @10,5 @5,2 j @3d,2 @1b,2 p @b,4 @nu,3 @7,2 -15 @10,4 @1b,7 @n,5 @b,1 p 1r i 13 1s \
j @30,1 -4t @3r,5 j @3s,3 o @2,1 g @h,2 k -eghak -e @2,1 p @2,1 @r7,3 @h,3 p @h,2 i @40,3 -w @2,1 15 @40,3 @2,1 16 @b,3 -g @2,1 16 @b,2 -i @2,1 17 2 1i 17 \
5 1j 18 1k 19 a 1l @3xu,2 -av @3vv,2 1e @1hq,b @3vg,2 -cs1ab i a 1l @3xz,6 @n,f 19 a 1n @16,2 -13 @j,2 @1b,6 1n @m,1 @o,3 1n @m,1 @1id,5 @16,2 @1id,3 \
@1b,6 @n,4 j @n,3 @1b,2 1k 1a a 1l @3yi,2 -1u @3yn,3 @20,e j a 1l @3yl,2 -u @n,2 1h @1ln,6 @n,3 j @2n,5 1a a 1n @16,2 -14 @16,2 @n,2 e @i,1 5 @f,1 b a 1n \
@1ht,3 i @b,4 c 18 1o 19 a 1p @3a,2 -1w @1b,2 @s,5 @1hc,2 a 1p @9,1 -c @s,7 19 a 1q @a,1 -l @c,3 @1hz,4 @b,3 @n,2 j @y,5 1o 1a @10,3 -1e @d,5 @10,2 @1b,5 \
@b,6 1a @10,3 -m @n,8 @1b,8 @b,2 1j 18 f 1k 19 g 1l -b0txg -4s @1h5,6 j @b,3 -7 -cs1hg j 1l @3w3,2 @1hg,2 19 @1hg,5 @1jl,5 @i,1 @1hg,2 @1ho,3 1k 19 @1h5,3 \
-1e @1jl,3 @42d,2 @1h5,2 @1hg,b 19 @1hg,9 c f 1k 1a @1u,3 -1c @1c,1 i @1u,3 -cs1ol @25,7 @8,1 -7 1a g @6,1 2 @6,1 c @5,2 c @5,2 @w,2 h 1l @3n9,2 @1l,7 h \
-cs1vq -7 -cs22v c 1a @1l,2 2 @1l,2 @b,2 @1q,3 18 f 1o 19 @1hf,2 -1x @1hv,6 c @b,3 2 @b,7 @n,2 @11,2 -1f @11,3 @2r,4 @b,3 3 @1i6,6 c f 1o @2i,3 -1e @10,3 \
@2i,4 1a @1b,6 @b,1 d @1b,3 @2c,3 -1g @1b,4 @10,3 @2n,7 @b,4 5 1j 1b 1k 1c a 1l -b27wh -4t -ctfgh @8y,6 @b,3 -c @b,1 j e -ctfnm @b,3 1c a 1n @a,1 @7y,2 \
@n,7 @b,2 @n,4 @b,4 1k 1d @10,3 -1d @10,5 -ctfur @1b,a @b,1 d 1d @10,3 -n @1y,3 @c,1 6 @1b,9 @b,2 @y,2 1b 1o 1c @aa,3 -20 @al,9 @20,6 @10,3 1c @aa,3 -n \
@n,4 @1c,4 @b,2 -d @2,1 k @y,4 d 1o 1d @10,3 -1g @2,1 @d,6 @b,3 -d @20,5 @b,2 1d a 1q @a,1 -o @1n,6 d @b,3 @n,4 @b,4 1j 1b f 1k 1c @69,2 -4y @97,4 d @5,1 \
b @b,3 @9i,5 @b,3 @n,2 @8w,2 -1e @97,1 b @5,2 d @9c,2 @b,3 2 @6,2 @9c,3 @5,2 f 1k 1d @v,2 -1d @10,3 -ctg1w @10,2 c @b,3 1 @1b,6 @5z,3 @v,2 -1f @10,4 @1b,3 \
@b,3 1 @6,1 d @b,5 1b f 1o @2c,3 -21 @w,1 d @9c,5 @2n,5 @b,5 d @n,2 @w,2 @9c,4 @2n,6 @bz,6 @9c,2 d f 1o @2c,3 -1g @2c,6 d @b,3 @3y,3 -cs1hh @5w,3 @s,2 -14 \
@2k,6 d 1d -cs1vr 2 @2,1 q 17 5 1r 18 1s 19 a 1t @6s,1 -5t @1kv,9 @hq,2 -ej8g1 @b,5 d 19 @1kk,3 -n @1jd,2 @1kv,7 @l,1 -d @2,1 @b,5 d 1s 1a @10,3 -1g @10,3 \
-ej8n6 6 @1b,5 @o,2 @b,4 -ej8ub @jo,3 @10,2 -n @10,4 @n,4 @1b,5 -ej8n7 5 18 1v 19 @1l2,3 -1n @1la,5 @1kw,4 19 @6,2 -b @6,2 @b,5 1v 1a a @y,1 -15 @1lj,3 \
@5,1 @c,3 1a @1lu,4 q @b,5 1r 18 f 1s 19 @1ke,2 -4o @1kp,6 c 19 -ehuh1 3 @1jd,2 @h,2 @1kh,2 -13 -ehv2f @1km,4 @5,2 19 -ehuvb 3 @2,1 p f 1s 1a @u,2 -14 \
@u,1 d @z,5 1a @z,3 p @h,2 @m,1 -14 @o,2 @5,2 f @5,2 18 f 1v @1i,2 -1o @j,2 @5,2 g @5,2 @b,2 @1kv,2 @j,2 @2,1 g f 1v @13,2 -h @2,1 q @2,1 @8,3 @d,1 -f \
@2,1 q @h,2 5 1r 1b 1s 1c @5a,3 -45 @4y,3 @5a,4 @5l,5 @b,6 1c @3t,2 -n @57,1 @49,3 0 @5,1 q 1s 1d @o,3 -15 @5m,3 6 a -ekn0h -1 @f,2 1d @l,2 -b @6,2 @4o,3 \
@5,1 r 1b 1v @13,3 -1r @8,2 @d,4 q @b,3 @5z,2 @b,5 r 1v @10,3 -17 @n,6 s @b,3 -d @6,2 @b,5 1r 1b f 1s 1c g -ej91g -4v @50,2 -ej91h c 1c @3q,2 @5,1 q @e,2 \
@3o,1 -15 @3s,2 @5,2 @4x,2 q f 1s 1d @g,1 -15 @i,2 @5,2 @n,4 1d -ej9fr -15 @2,1 q 1d @n,2 @5,1 r 1b f 1v @16,2 -1s @50,3 g 1v @4z,3 16 f 1v @u,1 -h @2,1 \
17 1v @o,1 @b,2 17 1i 17 z @10n,4 10 1l -azg5k -bc -cqnpk i @1gn,2 4 -cqo3u @1h1,3 @b,1 @1gb,4 @b,4 @n,2 @1gn,2 -k @c,5 @1gy,9 @n,4 1k 1a @10,3 -1c @d,7 \
@1b,5 k @b,2 3 @b,1 @4b8,3 @10,2 -l @c,7 @1b,a @yk,4 @1gt,3 -1y @p,3 @1h4,7 @p,6 @b,2 @n,2 1q @1c,2 @1gw,3 @1h4,3 @8,1 1 @v,2 @8,2 1o 1a @u,3 -13 @1u,4 \
@2h,4 @15,4 @b,5 @2h,3 @x,2 -m @c,2 -cqnwq 5 @8,3 0 @2,1 l @8,1 4 1j 18 13 1k 19 @1eu,2 -4p @1ez,3 -cqoaz @1ez,3 @b,3 @1gy,2 c @1gy,6 19 @1gi,2 -1g @1gn,7 \
@b,3 @1gy,7 c 13 1k 1a @16,2 -1d -cqoi4 c @1b,3 @5,1 @3iv,3 @6,1 @1b,4 @b,3 @x2,3 @v,2 -1h @10,3 -cqop9 @1i9,2 @3iv,3 @b,1 3 @16,2 @1ik,4 b 18 13 1o @2c,3 \
-1y @2c,6 c 19 -cp9qk 3 @1hm,3 19 @1hm,4 @5,2 g @5,2 @t,2 1a @o,2 -13 @1u,5 @5,2 1a @1if,5 1a @t,4 @5,2 @t,3 z @vw,4 10 1l @3ki,2 @80,9 @3gh,2 -cs2a0 \
@5j,6 @n,2 @7p,2 @5j,3 @c,5 @b,2 @l,1 -b @b,7 1k 1d @10,3 -1e @10,3 -cs2h5 @o,4 @1b,4 j @b,3 -cs2oa @3hs,3 @10,2 -l @c,3 @10,1 5 @1b,6 @y,4 @b,3 @vw,3 \
@7v,3 -21 @20,8 @1qf,3 @b,6 d @n,2 @2m,2 @7v,1 o @5,2 1 @5,1 p 1o 1d @o,2 @1b,1 @95,3 @8a,2 10 @7,1 @f,3 @e,2 @97,2 @6,2 @b,4 q 1j 1b 13 1k 1c @55,2 -4v \
@7a,2 @5,2 e @74,2 @b,3 3 @b,7 @n,2 @7a,2 -1i -cqowe @7f,4 @5,1 @48n,3 @6,1 @7f,4 @b,4 13 1k 1d @v,2 -1e @10,7 @b,3 @1b,2 @6w,3 @1b,4 1d @v,2 -1j @v,2 \
@10,5 1d -cqopa 3 @2,1 q 1b 13 1o 1c -cqob0 -1p @2,1 q @5,2 f @5,2 @b,2 @7e,1 -17 @j,2 @5,2 @7l,2 q @n,2 1d @g,1 -14 @i,2 @5,2 g @2,1 r @b,2 @l,1 -18 @n,2 \
@5,2 g @2,1 r 17 z @tq,4 @1k7,2 -5y @1kn,3 -ehv9k @1kn,3 @b,3 -9 @1ky,6 @ox,3 @i,2 -14 @n,5 -ehvgq @43n,3 @6,1 -a @i,2 @y,4 p @sh,3 @v,2 -1o @d,3 @1ln,3 q \
@b,3 @o,2 q @b,5 1v 1a @7,2 -16 @c,3 @10,1 @c,3 1a -eggp6 -a @2,1 @s8,3 13 1s 19 -eghak -48 @1ly,3 g @8,2 -eghou -h @2,1 p @2,1 @1mf,3 1a @1mf,3 q @h,3 1a \
@d,1 -i @2,1 r @h,2 @z,2 1v @d,1 -z @2,1 17 @1m4,5 @b,3 -g @2,1 18 1v @p,3 18 z @qz,4 @22,2 -49 @3d,1 @27,4 @5,2 @b,3 -a @b,7 1s 1d @7,2 -15 @40,2 @45,4 q \
@b,3 @n,5 @b,2 @qk,4 @8,2 -1t @3d,1 r @10,4 r 1c -ehv9m -b @2,1 @qe,3 @c,2 -g @c,2 @9,1 0 1d @3,1 h @e,2 1r 1b 13 1s 1c @2l,1 -4e -ehvv0 q @2,1 h 1s @2p,3 \
17 @e,2 @9,1 -f @2,1 18 1s -ehw9a -i @2,1 18 @q,2 @3c,2 -11 @3c,6 1a @b,2 @l,1 -h @b,1 @4s,2 -i"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block071
