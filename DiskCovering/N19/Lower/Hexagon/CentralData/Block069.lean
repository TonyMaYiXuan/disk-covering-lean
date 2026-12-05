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

/-! Deterministic central-range partition subtree with 1692 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block069
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (3 / 8), (361607142857 / 500000000000)], ![(1207 / 1600), (7 / 16), (3 / 4)]⟩

private def payload : CompactData.Payload :=
  ⟨5241, "1j 0 3jh 4xs 1 d w 2 9ee4vgzt cre66i9s 0 6wb 9vk 1 p 1s 2 1v29zybt 2jvmu3nk 0 dlz jr4 1 1d 3k 0 r1b 13i8 0 rel 13i8 1 2p 74 1 2r 74 2 9curfmbf \
@u,1 1 1f 3k 1 2t 74 1 2v 74 2 99s0jwyn @16,2 dz9 jr4 0 5jz 7wg 0 s55 13i8 2 2dd7xsl5 36ujjmkg 2 4ri4liih 6dp3394w 2 4pyr5nu3 @3,1 1 r 1s 1 1h 3k 1 2x 74 \
1 2z 74 1 1j 3k 1 31 74 1 33 74 2 2c0rof8t @u,2 4ot82rtt @r,1 0 1jqd 270g 0 bal fsw 2 4n9umx5f @9,2 1k3n @9,2 1jd3 @3,2 1izt 270g 2 1w51eneh @2r,1 2 \
9i8kh3or @1x,1 2 9jrxwyd5 @20,2 79l 9vk 0 2vb 3y8 0 sif @2x,2 svp @3,2 ept jr4 0 t8z @6,2 5x9 7wg 0 1ku7 @10,2 1l7h @3,2 1lkr @3,2 1ly1 @3,2 2bz 35s 0 \
1mol @6,2 1n1v @3,2 1 2 3 4 5 6 7 8 -95e2r 1dz @2,1 u 8 -96sn7 7 @2,1 u 7 9 @9,1 -7 a @3,1 v @2,1 j 9 b @4,1 -c @6,2 @5,2 c @5,2 6 7 c -95eo5 -38 -95f2f \
h @5,2 l @5,1 g 7 c 9 @7,1 8 @2,1 v 9 -940hz -e @2,1 v @b,3 -a @2,1 w 9 @l,1 -f @2,1 w 5 6 d @1r,2 -2z e @3,1 v @2,1 j @8,2 -c f @8,4 d 9 @f,2 -q @7,2 \
@5,2 c g -96sn5 j -95e9v i 9 @l,2 -u @9,2 k -96sub h f @6,2 -6 @6,1 i @5,2 2 @5,2 6 d c 8 -96t8l -3r @26,2 8 @1t,1 -e @2,1 v @b,3 -9 @2,1 v 8 -96tmv -f \
@2,1 w d @2i,3 -p @2i,4 @n,2 w c 9 @l,1 -b @2,1 @b,6 4 5 h 7 i a -awlmr -3t @2,1 j @5,2 d @5,2 i b @4,1 -d g -awlmp j -awltv @8,3 -5 @8,5 7 @o,3 -18 @t,5 \
@f,3 -av79f j j b @7,2 -v @m,2 @5,2 1 @z,3 @6,2 -5 @b,6 j h 7 c i -awm85 -3t -av7np w i -av81z -f @2,1 w @b,3 -b @2,1 w i -awmmf -e @b,2 7 c j @l,1 -o \
@2,1 x j @n,5 j @n,4 @b,2 @n,2 x 5 h d i e @1l,2 -35 @1q,3 -ay075 2 @5,2 @b,3 -6 @21,7 i f @i,2 @2o,4 @n,2 -ay0eb @b,4 @n,4 @b,4 d j @10,3 -19 @v,2 @3c,5 \
@1b,5 @b,5 j j @10,3 -w @c,3 @5,1 @c,3 f @n,6 @b,4 h d @3o,3 -3v @3o,5 @2,1 w c i f @3d,3 k @5,2 d @5,2 @h,2 -z f @3,1 x @2,1 k d @3x,3 -19 @2,1 x j @a,1 \
-f @e,2 c j @r,2 -c @w,4 e @5,2 j @u,2 -z @u,2 @5,2 d @2,1 l 3 4 k 6 7 8 -940wa -9m @2,1 v 8 -95fgq 7 @2,1 v 7 9 @9,1 -7 @2,1 w 9 @b,2 b @6,2 @2,1 j 6 7 \
l -941ho -3c -941vy f @5,2 n @5,1 g @b,3 9 @6,2 l 9 @c,2 @2,1 w @9,2 -g @2,1 x k 6 d @1f,2 -2z e @3,1 w @2,1 j 8 f @4,1 -c @2,1 k @5,2 c @5,2 d 9 @i,2 -r \
@i,2 e @1p,1 d @5,2 9 @n,3 m -95fgo k -95fnu h f @6,2 -5 @6,1 i @5,2 2 @5,2 6 d l 8 -95g24 -3w @1v,2 8 @1v,4 @b,3 -a @2,1 x 8 -95gge @b,2 w d @2i,3 -o \
@2,1 x @2i,5 l 9 @n,4 @b,5 4 k h 7 i -av8ga -3t @2,1 x i b @4,1 6 @2,1 k @5,2 d @2,1 j 7 j a @5,1 -q @c,2 a -attvu @c,2 k j @i,2 -e @n,4 e @5,2 h 7 l \
-av91o -3g -atuvi h l i @6,1 m @2,1 x i -av9fy -g @b,1 y 7 l -atuh8 -o @h,3 j @f,1 n @8,1 x j @9,1 @h,3 k @b5,4 @16,1 -35 m -awn0o k -av8ne @8,3 -5 m \
-av8g8 @8,3 i f @f,2 -v @7,2 @5,2 2 -awn7u @b,4 -5 @b,5 @5,2 d j @x,2 -19 @x,5 @8,2 -4 @8,5 j f @7,2 -w @7,1 j @u,5 @b,3 @15,4 @5,1 @b,2 j h d @36,3 -40 \
@36,5 @2,1 y @b,3 -b @2,1 y @b,4 x d @3c,3 -o @c,2 j @3t,4 @b,3 @n,3 @b,3 @y,2 2 3 n 5 6 o 8 p @k2,1 -8p -9877n j @5,2 c @5,2 8 q @4,1 -b @6,2 q g -9877l \
c @ka,3 @5,1 2 -987er i o 9 p @ki,2 -1a @kn,7 @b,3 -7 @6,1 j @5,2 1 @b,2 9 @10,3 -u @10,5 @5,2 q @ll,6 @b,4 6 o @la,3 -3s @la,4 -e @2,1 v c 8 -987t1 \
@ll,2 w @ll,5 o @la,3 -p p @d,2 @2,1 k 9 @d,1 -z p @le,1 x @5,1 k c 9 q @d,1 -v @f,2 @5,2 d @k,3 q @l,2 @2,1 l @5,2 c @n,2 5 6 r 8 s @3m,1 -3m @25,2 k \
@3g,2 s @6,2 -7 @6,1 j @5,2 1 @5,2 8 t @33,3 @i,2 g -99ls1 @43,3 @b,3 -6 @b,7 r 9 @10,3 -1b @d,3 @4r,3 j @1b,b 9 @10,3 -v @c,4 @1b,6 @n,5 @y,3 6 r @43,3 \
-3v @2,1 w 8 -9887b -f s @44,2 @36,2 @e,3 -u t @f,2 @2,1 l @h,2 -z t @3,1 w @2,1 l r c 9 s @3z,1 -1b @g,1 k @5,2 c @2,1 l 9 @10,2 @46,2 k @5,2 d @4t,4 \
@13,2 -u @n,2 @5,2 c u -987t0 l -98805 9 9 t @j,1 -18 @19,2 @5,2 c v -96tmu l -96ttz 9 n 5 h o i p @lg,2 -4v @mr,1 @ll,4 @5,2 @b,3 -7 @b,7 i q @nu,3 @c,3 \
-azerl @c,3 @b,3 @n,4 w @o,2 @2,1 h @8,1 2 o @13,4 -1a @1e,a @na,4 x @r,3 g y -ay0ea 3 -awm0z a j q g z @b,1 -16 @d,2 @r,1 3 @8,3 @1c,3 @l,3 -ay0lf 9 q \
@x,3 -g @x,5 @c,1 a @b,3 -9 @n,6 a h o c i p -ay0sl -47 @2,1 k p @od,2 @5,2 i p @nh,4 @5,2 @nh,2 k c i q @g,1 -v @i,2 @5,2 @n,4 q -ay16v -y @2,1 k q @n,2 \
@5,2 o c j @16,2 -1a @on,2 @1b,3 @os,3 @1b,4 l @1b,4 l c j @16,2 -x u -ay0sk l -ay0zp 9 q @6,2 4 -awmf9 a @5,2 b @b,2 j @1f,2 -19 @1f,1 l @1k,3 v -awmme \
l -awmtj a 5 h r i s @5p,2 -43 @53,3 10 @5v,2 @2,1 h y -azeyq 2 @3k,2 s g w @a,1 @47,7 9 @b,3 -8 @2,1 @4i,6 i t @10,3 -15 @d,3 @10,1 3 -azf5v a @b,3 -9 \
@1b,4 @b,2 9 t @1b,4 @n,5 @5i,3 @b,2 @n,7 a r j s @6j,3 -1n @5w,7 g z @p,5 @b,4 s @6j,3 -h @2n,4 4 @2n,3 @6u,a j t @10,3 -16 @20,4 @o,4 @1b,6 @20,4 t g x \
@a,1 -h @1n,7 @b,3 @n,6 @b,1 b h r c i s @67,1 -4a @5w,2 k @5w,1 a s @6,2 3 @6,2 @67,5 i s @65,1 -18 v -ay16u k -ay1dz a s @6,2 3 @6,2 @5,2 b @5,1 9 c i \
t @s,2 -15 @x,3 -azfd0 b -azfk5 a @b,3 @18,2 9 @b,2 c @18,3 t @v,2 -19 @10,6 a @b,3 @1b,7 a r c j @29,3 -1n @29,6 @2k,b a j @2c,3 @1c,2 9 @5,2 c @2n,6 \
@8v,2 @1c,5 c j @2c,3 -17 @10,7 @2n,5 @b,3 @2n,2 a j @2c,3 -1a @2n,f @1m,3 3 n k @pt,4 @xn,1 -a8 -96u16 k @5,2 c @xs,5 8 q @c,1 -t m -96u14 k -96u8a h q \
@6,2 @y1,2 h @5,2 3 @b,2 o 9 p @s,2 -19 @d,3 @5,1 3 @5,2 @b,3 @yp,5 @b,3 9 @10,3 -u @c,3 @5,1 @z1,3 q @n,6 @b,4 6 o @z1,3 -3y @z1,5 @2,1 x l 8 -96umk -9 \
@b,1 w @b,2 -f @b,2 o @z1,3 -p @z1,3 @n,5 9 q @zd,3 l @5,2 d @2,1 k @h,2 -10 q @i,2 @2,1 l k @pq,4 @1u,2 -3n @35,2 @3a,4 i @b,3 -6 @6,2 @b,5 8 t @2x,3 \
@c,3 -988lk @3x,3 @b,3 @n,8 r 9 @10,3 -1b @d,7 @1b,4 @3l,4 @b,3 9 @10,3 -v @7,1 j @3x,3 @5,2 @1b,7 11 @o,2 @2,1 g 12 -96u89 2 -96ufe a 6 r @43,3 -4a s \
@3s,2 @5,1 k 8 -96v0u -10 s @3d,4 l 8 t @d,1 -u @2,1 l @5,2 c @5,2 8 t @l,2 @2,1 l @5,2 c @5,2 r l 9 @13,2 -1b @j,2 @5,2 c @4q,2 9 @16,2 -11 @16,2 @5,2 d \
@1b,3 9 @1b,8 13 -96umj m -96uto 9 9 t @j,1 -1a @1e,3 @q,2 14 -95ggd l -95gni 9 n k @q8,4 @116,2 -4w @12b,2 @5,2 3 @5,2 @b,3 -6 @6,1 @11m,4 @b,2 i q \
@133,3 @n,7 @b,3 @n,7 j o j @10,3 -1b @12m,5 @1b,5 @12m,2 @o,6 j @10,3 -x @10,7 @1b,5 k @5,2 1 @5,2 h o l i p -av91o -43 -awnm4 l @5,2 d @2,1 k @134,2 \
-10 @13f,4 q @f,1 -b @h,2 @5,2 d @5,2 i q -awo0e -11 @2,1 l q @l,1 e @5,2 o l j @10,2 -1b @2,1 @15,5 l @13m,2 -11 @2,1 z l j @15,6 @f,1 e @5,2 j @10,2 \
-12 @2,1 m @15,3 @2,1 l k @oq,4 m -ay1l4 -3v @31,3 @5,1 2 -ay1sa j @b,3 @4c,4 w @c,2 @2,1 h @8,1 2 i t m 10 @8,1 -w @a,2 12 -ay1s9 2 -ay1ze 9 @b,3 -7 \
@b,6 a t @x,3 -g @c,5 -awney a @b,3 -8 @2,1 i @y,5 r j s m z @4o,1 -1m @2,1 @1m,3 @8,3 2 @8,3 3 s m x @5a,2 @h,5 @8,2 @h,3 12 -awn7t @1e,3 j t m z @1e,1 \
-16 @1r,3 @d,4 @b,3 @1r,2 @22,3 3 @b,1 9 t m x @2e,2 @10,1 i @n,6 @b,2 @2e,4 @b,4 h r l i s @50,1 -4g @52,2 @5,2 @57,3 i s @6c,4 @5,2 d @2,1 m l i t 13 \
-awnm3 -w -awnt8 9 13 -ay26j c @5,1 a @b,3 3 @6,2 @5,2 @b,2 9 i t @s,1 -1b 14 -awo0d m -awo7i 9 @8,2 4 @8,4 a r l j @1o,2 -1n @2,1 m @5,2 @85,2 m j @1o,2 \
-12 @1o,2 s @85,4 l j @1i,3 -x @1i,6 a t @r,1 4 @8,2 m @8,2 j @1i,2 -1c @w,2 @5,2 @2p,3 1 2 15 4 5 16 7 17 a g -cmem9 -bb -cmetf i g -cnt6p 1 @5,2 @b,3 \
-5 @6,1 j @5,2 0 @5,2 17 b @i,2 -w @c,3 @n,2 -cntdv i @b,3 @n,4 @5,1 @n,2 k 7 18 @10,3 -19 @10,6 k a -cmemb -6 @8,2 k @d,2 18 @x,3 -x @18,5 @5,2 b @i,2 \
-6 @q,2 @18,5 16 7 c 17 -cmf7p -3x @2,1 x 17 -cmflz -e @2,1 x @b,3 -d @2,1 y @b,2 -f @2,1 y 7 c 18 @a,1 -p @c,2 18 @c,2 -cl11j y @b,3 -e @2,1 z @b,3 @n,2 \
5 16 d 17 e @1l,2 -3b @34,1 @39,5 j @b,3 -6 @b,7 17 f @3w,3 @c,7 @b,3 @n,7 k d 18 @10,3 -1b @8,2 @31,3 @5,2 @1b,4 @3c,5 @b,2 18 @10,3 -y @n,4 @10,3 @b,3 \
-7 @6,1 l @n,5 16 d c 17 e @30,1 -3z -cnts5 k @2,1 e @3r,5 c 17 f @a,1 -d @e,2 @5,2 e @5,2 17 f -cnu6f -z @2,1 k f @l,1 e @5,1 l d @43,3 -1b @43,7 c 18 \
@z,4 l f @f,1 @z,3 18 @u,2 -z @2,1 k @2,1 f 4 5 19 7 1a a -edm6b -42 g -edm69 k -edmdf j @8,2 -5 @2,1 k 1a b @c,2 -f @c,1 k @5,2 0 @5,2 @b,3 -5 @b,7 7 1b \
@u,2 -1a @u,2 @5,2 f @5,2 1b b @4,1 -f @1d,4 l @8,2 -6 @e,2 19 7 c 1a -edmrp -3g @2,1 z 1a @74,1 -g -edn5z z @b,3 -e @b,3 @9,1 -f @b,2 7 c @9,1 -p @6,1 k \
c 1b @6,1 k @2,1 10 @8,1 -g 5 19 d 1a e g -ef0qp -2i @27,3 @5,1 @27,2 l @b,3 -6 @b,7 1a f @7,2 -z -ef0xv @c,4 @5,1 l @b,3 -7 @6,2 @b,5 d 1b e @2s,2 -1b \
@1b,9 @b,1 @1b,2 l @5,2 -1 @5,1 m 1b @10,3 -10 @c,3 @5,1 -1 @10,1 m @1b,4 @i,2 @b,3 @5,2 19 d @3f,3 -44 @3f,7 c 1a f @3r,3 @3c,2 f @e,4 10 d @3o,3 -r \
@3o,2 1b @c,4 @b,3 -f @b,6 11 15 4 @d0,3 17 a -cl1fu -9p @2,1 j @5,2 e @2,1 k 17 b -cmg0a -e @2,1 k @5,2 e @5,2 7 18 @f,1 -q @2,1 z 18 b @4,1 5 @c,1 l \
@5,2 @s,2 l 16 7 l -cl218 -3k -cl2fi i l 17 @6,1 n @2,1 y @8,1 -g @e,3 a @6,1 j @5,2 m @5,2 @ax,3 17 @1e,2 -2d m -cmg08 l -cmg7e i @8,2 -4 @8,2 k @8,1 \
@de,3 @7,2 -x @7,2 @5,2 2 @5,2 @b,3 -6 @6,1 k @5,2 1 @b,2 @de,3 @x,1 -1a @29,2 @5,2 @2,2 l 18 @o,3 -f @o,6 k f @f,1 -5 @1j,4 @22,3 l 17 -cmglo -45 @2d,1 \
z 17 @2p,2 @2,1 z @b,3 -c @2,1 z 17 -cmgzy -h @2,1 10 d l 18 @l,1 -q @2,1 10 @k,1 -h l 18 @i,1 n @2,1 10 18 @9,2 @2,1 11 4 @af,3 1a @48,1 -43 @4l,2 1a \
@4l,3 @4g,2 -ednka f 7 1b @6,1 -6 @6,1 11 1b @3,1 5 @2,1 10 19 @4f,3 -32 @4f,7 7 -cl21a c @8,2 16 @8,1 k k @an,4 @r,1 -2j @2,1 l @5,2 f @5,2 1a @4,2 -f \
@6,2 @5,2 @2,2 m d @1f,2 -s @1k,3 @a,2 6 @h,2 @2,1 g 19 d l -edo5o -34 @1n,3 1a @6g,2 @8,1 11 -edojy -h @e,3 b @e,1 l @5,2 n @b,1 k 2 15 n 5 16 o 17 p g \
1c -ay075 -8n -cp7r5 g @hs,1 3 @8,3 1 @8,1 h y -cp7ya 3 -cntkz 9 p g 1d @ia,1 -g @2,1 h @k,3 1d @i,1 0 @k,3 -cntdu @k,2 a 17 q @x,3 -17 @x,5 -cp85f a \
@b,3 -9 @b,7 q @10,3 -h @1k,6 a @b,3 @n,8 o 18 p g 1e @1v,1 -1m @1x,5 1e @1x,2 @8,1 i @8,2 p @ks,6 1f @kt,2 @m,4 18 q @o,3 -y @2l,4 4 @1l,3 @b,2 -a @1w,6 \
b q g 1f @a,1 -i @2,1 i @38,4 b @b,3 -b @b,7 16 o c 17 p @km,1 -4c @ko,2 @5,2 @ls,4 p @ls,3 l @5,2 d @5,2 c 17 q u -cnts4 -x -cntz9 a u -cp8ck b @5,2 q \
@r,1 3 @d,2 l @8,2 17 q @p,1 -1a v -cnu6e l -cnudj a @8,2 4 @z,2 o c 18 @1i,2 -1c @mg,2 @1n,4 l 18 @1i,2 -10 @1n,3 @nf,4 c 18 @1c,2 -y @1c,5 @8,2 4 @q,3 \
@19,2 @q,2 m @5,2 @q,3 5 16 r 17 s @6d,3 -41 @5q,6 b @b,3 @4g,6 @b,2 s @6d,3 @4g,2 @c,3 4 @7b,3 @b,2 @n,5 @b,3 17 t g 1c -azerl -18 @o,8 @b,2 -a -cqmbl \
@b,6 t @1b,5 i @1y,6 1d @l,1 -b @2,1 @b,3 @n,3 r 18 s @6s,3 -1o @2n,8 @73,7 @p,3 s @73,7 @c,2 @7q,3 @b,2 @n,7 b 18 t @10,3 -1a @d,7 @b,3 @7r,4 @2n,6 \
@1b,8 @3a,3 @1b,a 16 r c 17 s @7m,2 -4f -cp8jp @7r,4 @5,2 @b,3 3 @82,5 @b,1 b 17 s @7s,2 -1a @7s,2 v -cp8qu b @5,2 @b,3 4 @b,3 @5,1 @b,3 c 17 t @v,2 -18 \
@1b,6 b @b,3 3 @b,7 17 t @16,2 -1b -cp8xz @1b,3 c @5,2 @b,3 @1b,4 @1m,2 @b,1 b r c 18 s @8p,2 -1p @2c,1 b @ae,5 @b,3 4 @2n,3 @5,1 @b,2 b 18 s @8t,1 -1b \
@29,2 m @2k,3 @ah,3 m c 18 @23,3 -10 @1y,2 @2e,9 @1d,5 @b,2 18 t @10,2 -1c @10,1 b @3p,4 b t @15,2 @8,2 @1d,3 n 5 19 o 1a p @sa,2 -58 @tq,3 1g @f5,1 -1 \
@8,1 i @8,1 4 @e,3 @u4,8 1a q @l,3 -10 @l,4 g 1g @6c,1 -1 -egfb5 @8,3 q @t,6 1h @u,2 @m,4 o 1b @19,3 -1e @u8,2 @ud,5 @1k,5 @b,6 1b @13,3 -11 @c,4 @1w,2 m \
@1e,5 @n,5 n 19 o c 1a p -ef1c5 -48 @2,1 l @5,2 f @5,2 1a p @u4,1 -10 @2,1 l @2,1 f c 1a q @d,1 -e @f,2 @5,2 @k,4 q -ef1qf -10 @2,1 l @5,2 f @2,1 m o c \
1b @g,1 -1e @2,1 11 @v7,5 c 1b @u,2 -g @2,1 m @y,2 1b @o,1 @e,2 12 5 19 r 1a s @41,3 -3o @41,1 h y -egfia 4 -ef14z b @b,3 -b @4c,2 @b,3 -egfpf b s g 1h \
@a,1 -j @4o,4 @8,3 0 @8,2 -egfib 4 1a t @u,3 -10 @15,4 5 @u,1 a @15,b t @x,3 -i @c,7 @b,3 -c @2,1 j @b,5 r 1b s g @b,1 -1r @4q,2 @5,2 @4v,3 s @51,2 -8 \
@b,7 1b t @7,2 -12 @26,1 n g 1i @d,2 @16,2 @2e,2 @e,3 @q,6 @b,1 o 19 r c 1a s @49,1 -4b @57,2 @5,2 @5c,2 m 1a s @4h,1 -11 @57,2 @5,2 @5c,3 c 1a t u \
-egfwk -11 -ef1j9 b @5,2 b -egg3p c t @r,1 3 -egfwl m 1a t @t,3 n @5,2 e @5,2 r c 1b @1c,2 -1g @5u,7 @2,1 12 c 1b @x,2 @68,2 n @5,2 @1v,2 @2z,3 @g,1 -12 \
@x,2 @1u,2 15 n k @tk,4 m -cnuko -a4 @zm,3 @5,1 @zm,3 p @yl,2 -5 @b,6 k 17 q @7,2 -y -cnuru @c,4 @5,1 k @b,3 @109,4 @5,1 1 @b,2 @se,3 @10,2 -1c @zy,7 \
@1b,5 @b,6 18 @10,3 -z @7,1 l @10,3 @c,2 q @11k,4 @b,5 l 16 o @10d,3 -49 @zt,2 @10d,5 l 17 q @10p,3 l @5,2 f @5,2 17 q @g,1 -12 @2,1 m @2,1 e o @10p,3 -q \
@10p,3 @w,3 11 @b,3 -d @b,4 -g @17,2 k @pz,4 @1u,2 -3h @35,2 m 1c @1r5,2 @8,1 i @8,1 2 @e,3 -6 @e,3 @3o,3 l 17 t @l,3 -z @l,2 12 -cnurt 3 -cnuyy a m 1c \
-ay1l4 -9 @b,7 t m 1d @a,1 -h @18,3 3 @8,3 1 @8,4 @p8,3 @1d,2 -1e @1i,7 @1t,4 @46,5 @b,2 18 t @7,2 -10 @7,2 m 1e @13,3 j @2j,2 @e,3 @2j,2 @q,5 m 16 r l \
17 s -cnv64 -4c @2,1 m s @3t,1 e @5,2 17 s @3u,1 -13 @4l,2 @5,2 f @5,2 @39,3 @g,1 -y @i,2 @5,2 @n,4 t -cnvke -12 @2,1 m t @59,2 @5,1 n r l 18 @16,2 -1f \
@163,3 e @53,4 @5e,3 @x,2 -d @12,3 @6a,2 @5,1 n 18 @x,2 @1p,3 @1o,2 n k @lb,4 m -ednk8 -4d -ednre k @5,2 1 @5,1 l p -ednka @16l,2 m 1a q @c,2 -f @c,2 \
@5,2 0 @5,1 m @b,3 -7 @6,2 @b,5 @kt,3 @s,1 -1e @u,2 @5,2 @166,3 1b q @16h,3 m @5,2 g @5,2 19 o l 1a -edo5o -3t @2,1 12 1a @18v,2 -edojy 11 @b,3 -e @b,3 \
@16a,2 @2,1 12 o @167,2 -s @6,1 l l 1b @6,1 o @2,1 13 @8,1 -i k @j8,4 m -ef24o -2n @24,3 @5,1 @2w,3 @b,3 -6 @2q,3 @b,3 @eu,3 @7,2 -11 -ef2bu @n,3 0 @5,2 \
@b,3 -6 @b,6 n @i2,3 @3a,2 -1h @1b,6 m s @47,4 1b @u,3 @47,2 @h,4 @15,3 -ef24q -7 @2,1 @hn,3 @33,3 -3w @33,7 l 1a -ef2q4 @3e,2 13 @b,5 r @39,3 -t @2,1 14 \
@39,2 @8,3 p @k,2 1b @k,3 14"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block069
