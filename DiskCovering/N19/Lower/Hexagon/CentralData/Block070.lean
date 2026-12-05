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

/-! Deterministic central-range partition subtree with 4039 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block070
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (7 / 16), (174107142857 / 250000000000)], ![(1207 / 1600), (1 / 2), (361607142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨12312, String.intercalate " " [
  "1t 0 3jh 4xs 1 f w 2 9235cnkr cre66i9s 0 6wb 9vk 1 t 1s 2 8z0egy7z @9,2 dlz jr4 1 1l 3k 0 r1b 13i8 0 rel 13i8 1 35 74 2 8xh113jl @i,1 1 37 74 2 \
1swr6k6h 2jvmu3nk 1 1n 3k 1 39 74 1 3b 74 0 dz9 jr4 0 5jz 7wg 0 s55 13i8 2 14a37vlz 1lf9rta8 0 bal fsw 2 29bv5ok5 36ujjmkg 2 4hw1lfs3 6dp3394w 2 4kky46gr \
@3,2 14ybcka5 @f,1 2 2aobf1wh @c,2 97gye4y3 @1c,1 2 94e7iflb @1x,2 1jqd 270g 0 1k3n 270g 1 6d e8 1 6f e8 2 1tzil995 @1o,2 6h e8 1 6j e8 1 v 1s 1 1p 3k 1 \
3d 74 1 3f 74 1 1r 3k 1 3h 74 1 3j 74 0 79l 9vk 0 2vb 3y8 0 sif @33,2 1ku7 @1f,2 1l7h @1f,2 69 e8 1 6b e8 0 svp @f,2 1lkr @f,2 1ly1 270g 2 w2j8bf5 \
19xtf1ts 1 6l e8 1 6n e8 0 ept jr4 0 t8z @l,2 2bz 35s 0 1mol @o,2 5x9 7wg 0 1n1v @6,2 1nf5 @19,2 6p e8 1 6r e8 0 1 2 3 4 5 6 7 8 -9cbxx 1ie @2,1 t @5,2 a \
@5,2 7 9 @5,2 -9 @2,1 k a b -9cbxv a -9axrp k @5,2 0 @5,2 9 c @f,1 -v @h,2 c @h,3 -9ccc5 l @5,2 -1 @5,1 k 6 7 d -9ccqf -3m 8 -9ayk9 j @2,1 u d 8 @9,1 -a \
@2,1 u 8 -9cd4p -b @2,1 v 7 d 9 -9ay5z -t @2,1 v 9 @l,1 -b a @3,1 v @2,1 k d 9 @o,1 -v @2,1 @e,4 c @e,4 5 6 e 8 -9dqid -3n @2,1 u @5,2 9 @5,2 e 9 f @2q,4 \
f @29,9 l 9 g @m,1 -v @2,1 k g b -9dqib @h,4 @5,1 @h,3 6 e @2q,2 -3o @2f,2 k @2,1 u d -9drav -a @8,4 v e @29,3 -u @29,3 @2z,2 f @29,2 @5,1 l @2n,7 @e,2 g \
@3,1 w @v,2 4 5 h 7 i a b -b24xf -4s -b25bp l b -b3jhv -1 @5,1 k @b,3 -9 @b,7 i c @7,2 -v -b3jw5 k @5,2 0 @5,2 @b,3 @n,2 @b,3 -1 @b,1 m 7 j @10,3 -1e k \
-b25bo l -b25it @8,3 -b @8,5 a b l @a,1 -k @2,1 g @c,2 5 @c,1 b @b,3 -c @b,7 j @1i,3 -17 @15,6 @8,1 @15,5 b c @u,3 -l @15,9 @l,1 -c @2,1 @b,3 6 @b,2 h 7 \
d i a -b25pz -41 @2,1 k @5,2 b @5,2 i a -b2649 -v @2,1 k a m -b2648 b -b0rqx b @5,2 a -b26bd a d i c @m,1 -16 @o,2 @5,2 @t,4 c @t,4 c @o,2 c @o,2 @t,4 b \
7 d j a n -b25py -1p -b25x3 b @5,2 a @5,1 a @b,3 1 -b0rcn @b,6 j a m -b0rjs -16 @1u,1 @11,4 @1z,2 @b,3 1 @25,5 @g,2 d j c @v,2 -17 @v,2 @10,4 b @b,3 1 \
@1m,4 9 @5,2 j @2c,3 -16 @2c,7 @b,3 1 @6,2 @b,5 5 h e i f @5b,2 -45 @7c,6 l @b,3 -a @6,2 @7c,4 l i g @7,2 -w @c,3 -b4y2b @7o,3 @b,3 -b @6,2 @n,5 e j \
@10,3 -1f k -b3jw4 @6m,3 @8,2 -c @8,2 m -b3k39 b f @6j,3 -m @6j,3 @c,1 @6j,3 @6u,7 @b,2 @n,2 j @1i,3 -18 @1i,4 -2 @1t,4 @o,2 -a @o,7 @b,3 -d @b,4 7 @b,2 \
h e d i f -b3kaf -44 @2,1 l f @70,2 @5,1 k i f @70,3 l f @7t,3 @4o,4 @5,3 d i g @m,1 -17 @t,2 @5,2 @t,2 l i g -b3kop -w @2,1 l g m -b3koo @o,2 b @8,1 b e \
d j f @5z,2 -1g @6f,3 -b3kae @6f,3 @b,3 @6f,5 @b,3 j @1r,3 -17 @64,7 @b,3 @6f,8 d j g @16,2 -19 -b3khj b @1b,3 @5,2 @b,3 @1b,4 @b,4 j g @1b,6 @2e,1 @10,3 \
@b,3 @1b,8 3 4 o 6 7 8 a -9ayyk -9w @2,1 k a p -9ayyi a -99kl8 j @5,2 1 -9az5o k 8 c @f,1 -u @h,2 c @h,3 @c,2 @h,4 j 7 9 @u,3 -1d @u,1 @d,3 0 @i,2 @b,3 \
-9 @b,4 1 @1a,2 9 @10,3 -v @10,7 @b,3 -8 @b,4 @y,3 6 7 q 8 -9azjy -3s -99kzi v 8 -99lds -c @2,1 v @b,3 -9 @2,1 v 8 -9azy8 @b,3 7 q 9 a @m,1 -s @2,1 k \
@5,2 c @5,2 9 a @h,1 -x @2,1 k @5,2 c @2,1 l q 9 @g,2 -v @10,1 k @5,2 @n,4 @g,2 @n,2 l c r -99ldr b -99lkw a @5,5 o 6 e 8 f @3y,1 -3z -9cdj0 k f @2k,2 b \
@2v,2 p -9cdiy @4h,4 g @f,1 -u @h,2 g @c,2 @h,2 k @h,3 -9cdq4 k e 9 @u,3 -1f @3u,6 @15,4 -9 @3u,6 l 9 @10,3 -w @7,2 @5,2 @c,3 g @i,2 -a @b,7 6 e @46,3 \
-3u @46,5 @2,1 v q 8 -9ce4e @4h,2 w @b,2 -d @2,1 w e q 9 f @b,1 -t @2,1 l @5,2 b @5,2 9 f @3u,2 @j,1 l f @3u,6 -9azy7 @5,3 q 9 g @m,1 -15 @o,2 @5,2 @t,4 \
g @r,1 @t,3 g @o,2 c -9b05c @t,4 @5,2 4 o @ow,4 p -b0ry2 -54 -b0s58 k p -b26ii 0 s -b0s57 k -b0scc a a p t @f,1 -i @2,1 g @c,2 4 @c,2 @b,3 -a @b,6 b i c \
@x,2 -17 @a,2 l @l,3 @8,1 -a s -b26pn @15,3 c p t @a,1 -j @2,1 h @15,7 @l,2 @2,1 @15,3 5 @b,2 7 j a p u @1h,1 -1o @1j,7 @b,3 -b @b,4 @p,3 a p l @a,1 -j \
@2,1 @1c,7 @b,2 @2h,5 5 @28,3 @2,1 h j c @1e,8 @13,3 p u @23,9 c @13,3 -k v @1f,2 @2,1 a @f,2 -5 @16,5 p l @r,1 -s w @h,5 l @i,2 @2,1 g @k,2 -6 @k,2 h 7 \
q i a x -b0sjh -4n -b0sqm @5,3 a @5,2 @6,3 2 @b,4 b @5,2 i a r -b0sxr -18 -azekg @5,3 b -b0t4w a a r -azedb 2 @b,7 q i c @v,2 -16 @10,7 @b,3 1 @6,1 b \
@1m,4 b i c @1b,3 @v,2 @10,5 @b,3 2 @b,7 7 q j @17,3 -1o @1c,7 a x l -azdz1 2 @2,1 h l -aze66 -7 @2,1 h x l @i,1 -6 @2,1 h l @l,1 @b,3 j @2o,3 -1p @2o,5 \
@5,2 @b,3 3 @b,3 l @6,1 b @2,1 h l @9,1 -7 @2,1 h q j @2u,3 -1p @2u,4 @35,5 @1i,2 2 @1i,5 @2,1 @1t,9 -6 @b,2 j @36,3 -1q @36,6 b c r l @3i,2 @1o,7 @b,3 \
-6 @2,1 h l @l,1 -6 @b,2 o @st,4 @am,2 -4o @am,3 -b26ws @au,6 l @8,2 f @au,5 g @c,2 5 @k,3 @au,6 @b,4 i g @bz,4 @x,3 b p -b3l2y -b @8,5 g @u,3 -k @u,6 b \
@b,3 -b @b,7 e j f @aa,3 -1r @co,3 @e,2 @al,5 @p,2 @b,4 @2h,4 @a4,2 -k y @d,2 @2,1 b @a4,3 -6 @2,1 h @a4,5 @ao,4 z @1m,2 @k,4 @10,1 @k,8 j g @1i,3 -1p \
@2i,8 @1t,9 b g @19,3 -l @c,5 @3i,3 @2,1 @1n,4 -t @e,9 i h e q i f @7k,2 -4r @9i,3 -b273x b -b27b2 a @b,3 @au,4 @b,2 @c5,3 f @au,a @b,3 @au,5 c @c5,4 g \
@v,2 -17 @16,2 @1b,4 b @b,3 1 @6,2 @1m,5 i g r -b27i7 @1b,4 @5,1 b -b27pc b g @16,2 1 @8u,2 @b,3 @g,2 e q j @2c,3 -1q @c5,6 b f @a1,3 1 @a1,7 @ac,c @2o,3 \
@ac,8 f @ac,4 @a1,4 -7 @2,1 i @b,3 -7 @2,1 i @b,5 q j @30,3 @1z,4 @3b,6 @cb,9 i x l @i,1 -7 @2,1 i @b,5 j @3c,3 -1r @3c,3 @1z,4 g @1o,3 1 @1o,7 @1z,b 2 3 \
10 5 6 11 @1fp,2 -ak @1fu,3 -9f52t a @2,1 v 11 9 12 @a,1 -b @2,1 l 12 @1fd,3 -9dqwl @1fd,4 @5,1 m 9 13 @f,1 -w @h,2 13 @h,4 m @8,1 -1 6 11 @1fj,2 -35 8 \
-9drp5 @1fj,3 @1fr,4 @8,1 l @2,1 v 11 d 9 @a,1 -v @2,1 @1fd,3 -a @k,3 @b,2 -a @b,3 @l,1 -a @2,1 w 5 6 14 @29,2 -38 @29,2 @5,2 b @5,2 14 9 @4,1 -b 15 @7,2 \
@2,1 l @8,2 -a 16 @3,1 w @8,2 6 14 d -9f5vb -37 @1q,2 @5,2 m -9f69l l 14 @1i,3 -1 @2,1 w @1i,2 -b @1i,2 d 9 @i,1 -a @2,1 @b,3 @1t,3 10 5 h 11 i 12 @18n,2 \
-4h @18s,4 0 -b4ygl @43,3 @6,1 @18s,4 @193,2 @b,1 m i 13 @7,2 -x @7,2 @c,5 @b,3 -b @b,6 n 11 j @10,3 -1i @10,5 @5,2 12 @17z,3 -b @17z,7 @h,2 -d @8,2 n \
@8,2 j @19,3 -19 @14,2 @5,2 -2 @5,2 @b,3 @1ae,3 @l,2 c @t,3 @e,2 h 11 d i 12 -b3kaf -3v @17z,2 @5,2 @184,4 12 @184,4 @5,2 c @5,2 d i -b4yuv -x 13 @i,1 w \
@5,1 @38,3 @k,4 @5,2 @k,3 11 d j 12 @16u,2 -1i @16u,2 @18,2 @8,3 b @17i,4 @5,3 j 12 @172,2 -18 -b3kvt @177,3 b @5,2 @b,3 @177,4 @17i,2 @b,2 d j @1r,2 -19 \
@2,1 m 13 @10,4 c @18c,6 13 @p,2 -17 @15,4 @u,2 c @b,3 0 @1g,7 5 h 14 i 15 @3x,2 -4b @5p,3 -b6cmr @60,3 @b,3 -c @4r,4 @60,3 i 16 @i,2 -y @7,2 -b6cmt -1 \
@8,3 a @k,3 @v,3 n 14 j @x,3 -1j @5o,7 @18,5 o @b,4 o j 16 @7,2 -z @10,7 @b,3 @n,4 @b,1 @n,3 h 14 @5l,3 -3y 15 @3,1 x @2,1 l i 15 -b4z95 -w @2,1 m 15 \
@1e4,2 @5,2 @k,3 -y @j,2 i @9,1 -a 16 @3,1 x @2,1 n 14 d j @x,2 -1k @x,2 15 n -b4yuu c @4r,2 @8,1 a j @10,2 -x @m,2 15 @4d,4 c @4t,5 d j 16 @m,1 -1a \
@7e,2 @5,2 b @2,1 n j @1f,2 @t,2 m @5,2 c @y,2 3 10 o @g2,3 12 -9cdj0 -a0 @2,1 l 12 @173,2 a -9cdq4 @178,4 @5,2 8 13 @f,1 -v -9ds3g l @5,2 b @5,2 @gk,3 \
@187,3 @o,7 @b,3 -a @b,7 9 13 @7,2 -v @19p,2 @19u,4 l @b,3 @n,7 m 6 11 @18j,3 -3x @2,1 w 8 -9ceio @18u,2 w @b,3 -a @2,1 x @b,3 @2,1 w 11 q 9 12 -9azjy -v \
@d,1 m @5,2 @181,4 12 @181,4 12 @181,9 b q 9 13 @r,1 -17 @t,2 @5,2 b @5,2 9 13 @r,1 -y @1c,1 m @5,2 b @2,1 m o @hz,3 @3m,1 -3u 15 @3,1 v @2,1 m @8,2 -a \
16 @3,1 w @8,2 14 9 15 p -9ds3e -x @31,3 @5,1 @31,3 15 @37,2 -b @6,2 @b,5 9 16 @n,3 -9dsak @c,4 @5,2 @b,3 @n,6 @b,1 n 6 14 @3o,3 -40 @3z,5 @2,1 x q 8 \
-9dsou -a @2,1 x 8 -9dt34 @b,3 14 q 9 @l,1 -w 15 @4c,2 @2,1 n 9 15 @e,1 -z @33,2 @5,2 c @5,2 q 9 @u,1 -x 16 @i,1 y @k,3 @j,2 16 @3,1 y @2,1 n 10 o @jq,4 \
@yz,2 -56 @104,5 @8,2 -a -b3la4 @76,3 t @7,2 @wb,7 @b,3 -b @2,1 @wx,3 6 @s,2 i 13 @u,2 -18 @u,1 m @5,2 0 @5,2 @b,3 -a s -b3la3 @10k,7 @8,1 m -b3lh8 c \
@kb,3 @xt,3 -1u @1i,8 u @1i,3 @b,6 12 @y4,9 @n,3 @b,2 @yr,8 j 13 @10,3 -19 @10,7 @1b,7 @20,1 5 @20,2 13 p l @a,1 -m @n,6 c @b,3 -c @n,4 @3g,2 b h 11 q i \
12 @ui,2 -4d @xy,4 c @5,2 @b,3 @xy,7 b i 12 @xi,2 -19 @xt,2 @xy,5 @b,3 1 @6,1 @y9,3 c @b,2 q i 13 @v,2 -18 @1b,3 -b3lod @1b,3 @b,3 @1b,5 @b,2 b i 13 @v,2 \
-1a @1b,7 @b,3 @1b,2 @b,3 @1b,3 11 q j @2c,3 -1u @2c,7 12 @wz,3 1 @wz,3 @a,1 -6 @2,1 h @h,2 @5,2 @mz,3 @1i,3 @10g,5 @2t,4 @z3,7 -6 @2,1 h r l @i,1 -6 \
@2,1 @z3,8 @2u,3 -1s @17,1 c @1t,5 @35,b j @35,e 2 l @7,2 @2,1 i @8,2 -7 @5,1 c @l0,3 i 15 @8w,2 -4f @9f,7 @b,3 @97,3 n @77,1 @9f,4 @e,2 i 16 p -b4zne -y \
@7,1 n @5,2 0 -b4zuk @do,3 @6,1 @i,2 @b,4 @n,2 @nq,3 @8d,3 -1k @7q,5 @16,3 @b,2 @81,2 i @8o,5 15 @8d,3 -n @c,7 @8o,9 @b,2 j 16 @26,2 -1b @2e,4 c @1r,2 -c \
@1w,2 16 @r,3 @a2,5 @r,3 @b,3 -d @1d,4 @b,3 h 14 q i 15 -b3loe -4h @2,1 m 15 @8f,3 -b3lvi b @5,5 i 15 @54,6 -b3m2n b -b3m9s b @b,3 @89,4 @b,1 @9k,5 16 \
@13,1 -19 @2,1 n @5,2 b @5,2 i 16 -b3m2o -z @2,1 n 16 @o,3 @z,2 @5,4 c 14 q j @1u,3 -1w @6y,3 @5,1 b @1u,1 c 15 @74,2 0 @7k,3 @b,2 @5,2 j @1u,3 -1b @a3,6 \
c @b,3 0 @6,2 @bp,6 j 16 @v,2 -1b @16,2 @1b,5 @b,3 1 @3g,6 @52,3 @27,2 -1c @10,3 @2h,4 16 @3g,4 @b,4 @5,2 1 2 17 4 5 18 7 19 a b 1a -b24xf -ct -ctchf f k \
-ctcvo 6 -ctd2t b @b,3 -c @b,7 a b 1b @a,1 -l 1c @3,1 g @2,1 a k 1b @g,1 -4 @2,1 g 1b @j,1 -5 -cryid g @k,3 -t 1d @3,1 h @k,5 -5 @2,1 h @k,2 -6 @2,1 h 19 \
c @1i,3 -1p @15,2 @1i,4 @24,3 @2c8,2 @b,6 b c @1t,4 v @1t,d @2,1 @1t,5 w @k,3 b @1t,8 @k,3 7 1e a b 1f @2y,2 -26 @15,2 @5,2 6 @1a,3 1f @1a,4 1f @31,1 \
@33,4 1f @31,2 -t @i,2 @5,2 @n,8 h 1f @36,4 a b 1g @16,2 -12 @1b,3 1h -ctche 6 -cry43 c @8,1 -1 k 1g -cryb8 -4 @2,1 g 1g @1e,5 1g @19,2 -u @2m,2 @1e,6 1g \
@1e,4 @n,2 -6 @2,1 h 1e c b 1f @3v,2 -1r @k,2 @5,2 @p,2 b @2q,7 @40,5 1f @3y,2 @2q,3 @5,2 @2q,b @n,3 c b 1g @16,2 @2q,3 @1b,6 @20,4 g 1g @o,3 h b 1g \
@16,2 @2n,2 @1b,5 @n,c 18 7 d 19 a n -ctd9y -4n 1a @2no,2 -crywn g @8,2 -6 1a @2ev,2 @8,2 a n 1b -crypi -f @2,1 g 1b @a,1 -5 @k,3 1b @l,1 -7 @b,1 h @b,2 \
-6 @2,1 h 19 a m 1a -b0rjs -1n -crz3s g 1a -b0rqx -6 -crzax h @b,3 -7 @b,1 h @b,5 a m 1b @a,1 -f @n,2 1b @a,1 @n,4 @b,2 @n,3 @b,5 d 19 c @29,2 -1q @29,3 \
-ctdh3 h @8,2 -7 @5,1 b c @23,3 1 @2,1 h 1b @a,1 -6 @h,3 @2e,3 @2,1 g @b,2 -5 @b,2 19 c m 1a -b2648 -1o @2e,4 -5 @1g,1 g @b,3 -6 -ctdo8 g 1a -b26bd @b,3 \
c @2e,5 @23,6 m 1b @l,1 -7 @2,1 @b,6 7 d 1e a n 1f @42,1 -27 @4f,2 1f @4f,5 @b,2 @4f,3 @b,2 @4f,3 a n 1g @52,3 h 1g @c,4 @b,3 @n,3 @b,5 1e a m 1f @1z,1 \
@2o,2 h 1f @21,5 @b,2 @4f,2 g @b,2 @2o,2 h a m 1g @a,1 -g @n,2 1g @c,4 @b,3 -8 @b,7 d 1e c n 1f @4b,1 -1s @4o,2 @2c,5 @b,3 @4o,2 h 1f @4z,4 c @2n,5 g \
@2c,2 @3a,2 @2n,3 @n,4 1g @n,2 @2n,3 c @2c,3 -1p @2n,4 @20,4 @2n,4 @2y,6 c @2n,e @n,3 @b,2 @n,3 5 18 e 19 f @h7,3 -4v -cur1v h @jb,7 @2sr,2 @b,1 g k \
-curg4 @b,3 f b 1b @a,1 -l y @hi,5 @bj,2 @gv,2 b @c4,3 @h,2 -u @14,5 @e,5 19 g @19,3 -1q @19,5 -curn9 @1k,4 -c @b,6 c @ii,3 @a,1 -n @13,3 @1w,3 @jd,3 \
@9,1 -e @b,5 @n,2 e 1e f b 1f @27,2 -1t @dr,2 @5,2 @f7,e b 1f z @2g,3 b z @n,2 @5,1 @n,b h f b 1g @16,2 -14 @1b,6 @fu,e @16,2 -v @1b,5 @n,7 h @n,2 @jv,2 \
i 1e @20,3 @m,1 -1t 1i @32,2 @1x,d @k,3 @18,2 @3l,3 7 1f @4k,2 @e,2 @k5,3 @x,2 -14 @1o,2 @5,2 @2z,2 @1o,9 @2b,5 1j @13,3 a @5,2 7 @1p,3 1g @19,1 -3 @n,7 \
18 e d 19 f @fg,2 -4q @fg,2 @5,2 a @5,2 f @fl,5 @fa,6 @fl,c f @fl,4 @fa,5 -ctdvd @fl,6 h @b,2 -6 @b,1 h f @fa,3 -g @fa,3 @a,1 @c,3 @fl,7 @9,1 @y,2 @hz,3 \
@k8,3 -1r @2b,3 -curue @2b,3 @b,3 1 @1x,2 @ia,4 @e,1 @ia,2 c 19 g m @11,1 -18 @1o,2 b @1c,3 @8,1 @1h,2 b g @1i,3 1 @1t,i e d 1e f @eg,3 -2a @eg,7 @er,8 \
@3u,3 f @eg,3 -g @eg,5 @2,1 i @b,3 -8 @b,4 @n,3 1e f m 1f @1o,1 -1p @1q,2 @he,7 @21,4 1f @21,4 f m 1g @4h,2 @er,9 @n,4 1g @2z,2 @b,1 i d 1e @jq,3 @1n,1 \
-1t @2n,i g @2n,g i @b,5 1e g @2c,3 -1q @2c,4 @4o,2 i @2n,8 @b,3 g @2c,3 -h @2,1 i @2c,3 @n,3 @b,2 -8 @b,7 4 5 1k 7 1l a b 1m @vn,3 -5y @vn,1 b @5,2 -1 \
@vs,2 @b,2 -ekk1e -6 -ej5o3 c @5,2 -1 @5,1 b k 1m @vz,1 -f -ej5v8 h 1m @ve,2 -ej62d h b 1m 1d @u,2 -v -ctcoj c @z,3 @5,1 b @b,2 @u,1 -5 -ekk8j @z,3 -2 \
@5,2 k 1m @bj,1 -g @z,4 -5 @z,2 a b 1n 1c 1h -ej5gy -13 @1o,4 -2 @5,2 @b,3 -5 @b,3 @5,1 @b,3 k 1n @y,1 @10,3 1n @y,1 @10,3 b 1n @1o,3 -v @2i,2 @2n,3 \
@1o,2 @1z,4 @b,5 @z,d 1l c b 1m v @2v,2 -1t @30,4 -2 @5,2 v @30,4 @1c,6 @30,4 -ekkfo h 1m @el,2 @3z,4 w @3z,7 @z,3 w @z,j -ekkmt h c b 1n @1o,3 -13 @p,7 \
@b,3 -6 @4z,4 @10,4 1n @y,1 @10,3 @3z,7 @1o,3 -w @o,7 @b,3 @z,f @1x,1 @1z,3 7 1o a b 1p @5p,3 -29 @5p,7 @60,c 1p @51,3 i 1p @1z,1 @7z,4 1p @60,9 @o,2 \
@b,2 @z,5 @7a,4 @z,a i a b 1q @1o,3 -14 @1z,h d k 1q @70,4 1q @40,5 1q @1o,3 -w @z,7 @1z,7 @5,1 @7z,4 @z,9 i 1o c b 1p @5p,3 -1w @4q,7 @7z,4 @30,5 @51,3 \
@30,a b 1p @60,6 -ekk1f -2 w @3,1 7 @2,1 a k 1p @5p,1 -3 @5r,2 @q,2 @2q,3 c b 1q @1f,3 @3q,4 @4f,3 d @7q,4 @b,2 @x,1 -1 @2o,3 -4 @1n,2 @2o,2 @1n,4 1q \
@1f,2 -x @2,1 b @5,2 6 @5,2 k 1q @1k,2 @3b,7 1k 7 d 1l a n 1m @yr,1 -4t -ej69i h 1m @zg,2 -ej6gn h @b,3 -8 @b,4 -5 @b,2 a n 1n @a,1 -f @c,2 1n @a,1 @n,4 \
@b,2 -7 @b,6 i 1l a m 1m @k0,1 -1q -ej6ns h 1m @k2,2 -ej6ux h @b,3 -8 @b,1 i @b,2 -6 @b,2 a m 1n @a,1 -f @n,2 1n @a,1 -6 -ehsah i @b,3 @n,2 @b,3 @y,3 d \
1l c @2c,3 -1u @1p,1 i @2n,7 @kp,2 @2y,6 i c @2c,3 -g @2c,4 @2z,3 @b,3 @3a,3 @b,5 1l c @2c,3 -1p @2n,4 @2c,2 i @2n,5 @2y,6 c @2c,3 -g @2z,2 @2n,3 @n,3 \
@2n,a 7 d 1o a n 1p @1o,1 -2a @1q,2 1p @21,5 @b,2 @21,2 i @b,2 @2o,3 a n 1q @2o,4 1q @n,5 @b,2 @n,3 @b,2 @n,3 1o a m 1p @1o,1 -1r @21,2 1p @4m,1 @4o,4 \
@b,2 @5b,3 1p @2c,3 h a m 1q -ehs3c -f @2,1 i @m,2 m 1q @i,1 9 @k,2 1q @v,4 d 1o c @29,3 -1w @29,7 @2k,b c @2k,a i @b,3 -9 @2k,4 @b,3 1o c @29,3 -1s \
@29,6 @2k,b i c @2c,3 @58,3 @b,2 m @5,1 a @5,1 c 5 1k e 1l f b 1m @12q,2 -4n @141,2 y @bt,2 7 @oi,b @kj,7 b 1m @131,3 @12w,2 z @bw,3 a @n,3 @dg,3 @n,5 f \
b 1n y @h,1 -14 @j,2 @5,2 @e4,4 @jv,2 @o,3 @jv,5 b 1n @16,2 -w @d2,2 @1b,4 b @n,3 -4 @n,6 i 1l g b 1m 1i @1y,1 -1v @13d,3 @p,5 @20,2 @p,3 @20,4 i b 1m \
@138,2 -w @13d,3 -elylv 7 @2,1 @2n,c g b 1n @16,2 -15 @16,2 @1b,6 @2n,c @16,2 -w @2,1 b 1j @n,2 @5,2 @n,a i e 1o f b 1p @3v,2 -2d @40,6 b @i4,3 @2o,2 i \
1p @o,1 -6 @2o,3 1p @3v,2 @h7,3 @5,2 @ir,a @1d,4 f b 1q @16,2 -16 @o,2 @1b,6 @hv,2 @1b,3 1q @o,2 @ii,4 @16,2 -y @1b,6 @n,a @1b,2 1o g b 1p @3v,2 -1x \
@40,8 @20,a b 1p @3v,2 @2n,3 @40,3 @n,3 @m,2 @h,1 c g b 1q @10,2 -o @15,8 @i,3 d b 1q @u,2 -g @z,4 @2b,4 @2a,2 @h,2 1k e d 1l f @hp,3 -4f -ekkty h 1m \
@12e,2 @i0,6 @b,4 -6 -ekl13 i f n 1n @a,1 -g @c,2 @i0,7 @9,1 -8 @2,1 i 1n @l,1 @n,3 1l f @kn,8 @i0,5 @122,2 -ekl88 @kn,5 i f @i0,5 @hp,6 @i0,5 @ib,3 \
@kn,5 g @2c,3 -1v @1p,2 @2c,5 @b,3 @20,3 @b,5 g @2c,3 -h @2c,7 @2n,8 -5 @2,1 h 1l g @2c,3 -1r @2c,3 @14e,2 -eklfd @2n,8 @b,4 g m 1n @a,1 -g @2,1 @2n,5 \
@kn,3 @9,1 @n,3 1n @l,1 @n,3 e d 1o f @hs,3 -2d @kn,6 @i3,3 @21,3 @b,6 f @hs,3 -h @hs,2 @b,2 n 1q @i,1 9 @8,4 1o f @hm,3 -1a @hx,h j f @hp,2 -h @hp,2 \
@hu,4 d d 1o g @1u,3 -1f @1u,3 @3v,3 i n @24,2 @5,1 c g @6,2 1 @6,1 d @5,2 a @5,2 1o g @1i,3 -1b @2,1 j @j3,3 @3i,1 a @3f,1 c g @1f,2 2 @1k,3 @b,2 @1k,2 \
17 4 o @29t,4 p 1a 1c -b0ry2 -ao @40b,2 1c -crzi2 7 @2,1 a s 1a @3qc,2 -crzp7 h 1a @3ps,2 -cqlbw h p 1a 1d @l,1 -s @n,2 1d @l,1 6 @2,1 b @n,9 -crzwc h a \
p 1b @16,2 -11 @j,2 @5,2 @o,2 a s 1b @m,1 -5 -cql4r h 1b @19,1 -7 @1b,3 1b @16,2 -s @i,2 @5,2 @1y,4 @n,3 @1b,2 1b @19,1 @1b,3 19 c p 1a @43f,2 -1q @20,2 \
v @20,f p 1a @43l,2 @2n,3 w @n,f c p 1b @16,2 @2n,3 @1b,4 @20,c p 1b @16,2 -t @n,2 @1b,6 @n,2 @1b,3 @n,5 7 1e a p 1f @3v,2 -27 @18,2 @5b,6 1f @3y,1 @40,3 \
1f @3y,1 @5b,4 1f @3v,2 @1d,2 @40,7 1f @20,4 @n,5 a p 1g @5b,4 a 1c -cqkxm @o,4 1g @1b,4 1g @1b,5 1g @1b,9 b @n,3 -6 @2,1 i @n,2 @5y,2 i 1e c p 1f @3v,2 \
-1s @p,2 @5,2 @p,4 @20,2 @3d,3 1f @3d,3 i p 1f @3v,2 -u @40,8 @2n,6 @40,4 c p 1g @16,2 -12 @5b,6 @20,3 @o,4 @2n,4 i p 1g @16,2 -v @1b,4 @2n,5 @1y,3 i 1g \
@1b,4 18 7 q 19 a x 1a -azdz1 -4u -cqlj1 h 1a -aze66 -6 -cqlq6 h x 1a -b0sjh -7 @b,7 a x 1b @a,1 -f @c,2 1b @a,1 @n,4 @b,2 @n,3 @b,5 19 a r 1a -azedb -1q \
-cqlxb h 1a -azekg -6 -cqm4g h @b,3 -6 @b,4 -7 @b,2 a r 1b @a,1 -e @c,2 1b @a,1 @c,2 i @b,3 -7 @b,4 @y,3 q 19 c @2c,3 -1q -cs03h h 1a @3vm,2 @2n,5 -6 \
@b,4 -6 -cs0am h c x 1b @a,1 -f @c,2 @2n,7 @9,1 -7 @b,3 @l,1 @n,2 i 19 c @2c,3 -1r @2n,9 @3w9,2 -cs0hr i @2n,4 i c @2c,3 -g @2,1 i @2n,a @b,6 7 q 1e a x \
1f @4b,1 -29 @2,1 i 1f @1z,1 @2o,2 i @b,3 @4o,3 @b,2 @5b,5 1g @5b,3 i 1g @n,5 @b,2 @n,3 @b,2 @n,3 1e a r 1f @1o,1 @2o,2 i 1f @21,5 @b,2 @4o,3 @b,2 @2z,3 \
a r 1g @a,1 -f @n,2 @m,2 @8,3 b @8,2 1g @v,4 q 1e c @29,3 -1t @2k,9 @4l,4 @2k,4 i c @29,3 -g @2k,4 @58,4 1g @n,2 @2v,7 1e c @29,3 -1s @2k,c @b,6 c @2k,6 \
@2c,5 @b,3 @n,3 @b,5 o @2bq,4 p 1a y @hw,1 -4y -b26ii a y @hy,7 @bz,3 @hy,2 -7 @da,3 1a @4bi,2 @49y,2 b z -cte2i 6 @2,1 @il,c f p 1b @16,2 @da,3 @1b,6 \
@il,c @16,2 -t @16,2 z @n,2 @1b,3 @il,4 i @l8,6 g p 1a 1i @1y,1 -1s @20,2 1i @20,6 -b26pn -5 -cte9n @l8,8 1j @2n,4 1j @n,b -b26ws -6 -ctegs h g p 1b \
@16,2 -13 @j,2 @5,2 7 @20,7 @2n,5 i p 1b @16,2 -u @i,2 @1b,6 1b @19,1 @1b,2 @2n,6 e 1e f p 1f @3v,2 -2a @il,2 @5,2 @il,8 i @hy,2 @5b,4 1f @3v,2 @il,3 \
@40,3 @il,c i f p 1g @16,2 -13 @5b,8 @il,4",
  "@hy,6 p 1g @1b,b @n,9 i 1e g p 1f @3v,2 -1u @40,3 @60,5 @20,4 @2n,8 @40,b 1f @40,2 @n,4 @1c,3 g p 1g @16,2 -14 @1b,5 @20,d p 1g @16,2 -v @1b,4 @5y,4 \
@n,7 @1y,3 18 e q 19 f @ia,3 -4y @ch,1 i @il,3 @hn,2 @l8,4 @il,7 f @il,7 @ia,3 @il,4 @j8,3 @b,5 19 f @ia,3 -1r @ia,3 @3hf,2 -cs0ow @il,4 -6 @b,1 h @b,2 -6 \
@b,1 i f r 1b @a,1 -g @n,2 @il,7 @9,1 @j8,3 1b @l,1 @y,2 i q 19 g @2c,3 -1s @2c,7 @l8,a i g @2c,3 -g @kx,7 @l8,5 i @b,2 @3l,3 19 g @2c,3 -1s @2n,6 i @l8,7 \
@b,4 g @2n,7 @a,1 @2z,2 h @b,3 @3a,2 @2n,6 e q 1e f @id,3 -2b @id,3 @21,5 @io,6 @b,4 f @id,3 @2o,2 i 1g @c,2 @io,6 @b,5 @n,2 1e f @id,3 -1t @id,4 @nw,4 1f \
@4o,4 @b,4 i f @id,3 @nw,3 @id,4 j r 1g @l,1 -8 @b,1 j @lb,7 g @2c,3 -1u @1p,2 @2c,2 @7y,4 @2n,4 @b,3 @5b,5 @2n,7 @n,4 @2n,b g @2c,3 -1t @2c,3 @4d,4 @2n,5 \
j @b,5 g @2c,3 @5b,3 1g @5b,2 @lb,4 @3a,4 @a,2 4 o @2fk,4 p 1m @zq,2 -5k @2,1 b 1c -ehshm 6 @2,1 b s 1m @zv,2 -ehsor h 1m @x8,2 -ehsvw i p 1m @zq,2 @x8,3 \
1d -ej722 7 @2,1 a @n,5 i @n,2 -7 @n,2 a p 1n @16,2 -12 @2,1 a @5,2 7 @1b,3 1n @m,1 @o,3 @l,1 -7 p 1n 1d @d,1 -d @13,1 b @5,2 @k,6 -6 @k,2 1n @l,1 @1v,3 \
1l c p 1m @zn,2 -1u @113,3 @1x,3 @2k,3 @dx,2 @2k,9 @zs,6 @n,8 -ej797 h 1m @f7,2 @n,2 c p 1n @16,2 -13 @j,2 @5,2 6 @o,3 @2k,5 @20,5 p 1n @16,2 -v @3q,2 \
@1b,6 1n @19,1 @1b,2 @n,6 7 1o a p 1p @3s,2 -2b @38,2 @3x,6 @3c,2 @k,1 c p 1p @3u,3 @4e,2 @3u,6 @1t,2 @h,2 a p 1q @a,1 -l @2,1 i @c,2 5 @t,3 @b,2 -e @2,1 \
j @b,5 1o @16,3 v @c,1 -1e @30,3 @16,2 @2d,3 @16,4 p 1p @2p,2 -e @c,2 @2u,6 @h,4 @1c,3 @u,2 -m @20,2 @2,1 8 @f,2 6 @1q,4 @o,1 -f @2,1 @1q,3 @b,3 1k 7 q 1l \
a x 1m @vm,1 -4j -eht31 i 1m @vo,2 -ehta6 i @b,3 -7 @b,7 a x @9,1 -f @6,1 b @5,2 b @5,2 1l a r -ehthb -1a -ehtog b @5,2 b @5,2 @b,3 3 -egf40 @b,6 q 1l c \
@1c,3 -1c @1n,i c @1n,9 c 1l c @17,2 -1b @1n,3 1m @zr,2 @8,1 i @8,1 -7 @e,3 3 @6,1 @5,3 a @5,2 7 q 1o @2r,3 -1t @14,7 @b,3 2 -egepq @1k,3 @32,3 1o a r \
-egewv -1b @2r,1 @11,4 @5,2 @b,3 @32,2 c @5,2 @b,3 q 1o @v,3 -1e @16,2 @5,2 a @5,2 @6,3 3 @b,4 @1m,3 1o @16,3 -1c @2c,7 @2n,4 @1m,4 @4d,2 c o @24n,4 p 1m \
@t8,2 -4r @td,3 @bj,7 -6 @a8,2 @bj,3 -ej7gc @c6,3 @t8,2 @c6,3 z @c6,9 @n,3 -7 @n,1 j f p 1n @16,2 -15 @2,1 c @5,2 @c6,5 @bj,5 @m,1 @1b,4 1n @16,2 @c6,2 \
@1b,7 @n,5 @m,2 1l g p 1m @t5,2 -1e @1x,2 1i @1x,c @2k,5 1j @l,1 -w @t5,1 c 1j @1w,3 c @n,b g p 1n @16,2 @2k,2 @1b,7 @1w,2 @i,1 @f7,3 @10,2 @bq,2 @15,3 \
@h,8 e 1o f p 1p @3g,2 -1w @k,2 @j,2 @h,2 @bs,4 1p @37,2 @co,3 @e,5 @v,1 d f @c7,3 -n @2,1 i @c,2 7 @ci,9 @n,4 1o g p 1p @b,1 -1g @d,6 @1e,3 @1d,3 @z,4 \
@b,2 g @1b,5 @10,6 @1b,8 @n,3 1k e q 1l f x 1m @o4,1 -4n @bv,4 -6 @c6,4 @b,1 -8 -ej7nh i 1m @oh,2 @b,2 f @9b,2 -g @9g,3 @e,1 @c6,4 f @c1,3 -1c @93,1 j \
@c1,2 @c9,7 -6 f @9h,2 2 @9x,4 @9m,3 q 1l g @1i,3 -1e @1i,5 -ej7um @1t,4 -7 @b,2 @8,1 -6 g @1l,2 2 @6,1 @1q,4 @5,2 1l g r -ej81r @b6,4 @5,1 b -ej88w c g \
@1k,6 @b,2 @5,2 e q 1o @2r,3 -1w @c7,7 @b,3 2 @6,1 d @ct,4 d 1o @2l,3 -1d @2l,7 @b,3 @f5,5 @b,2 d q 1o @2c,3 -1g @42,5 @2c,1 d @2n,4 @b,7 1o @2c,3 @1b,8 \
@b,3 @1b,3 -ehthc c 2 17 10 5 18 11 19 12 @3nn,3 -az @3nn,4 7 @3ny,5 @3pi,5 @b,3 12 @3ny,8 @n,4 @b,2 @n,7 c 19 13 b 1a -b4y2b -1b -cw5mb @3ob,6 @b,3 -d \
@b,1 g k -cw60k @o,3 13 b 1b @a,1 -o @1b,6 c @b,3 -e @y,4 @b,3 11 1e 12 @3m2,3 @2i9,2 @1p,6 @b,3 @3py,5 @b,3 12 b 1g @a,1 -o 1r @3n9,3 b @f,2 -4 1g @g,2 \
@2,1 i @h,3 @2iq,2 @t,6 1e 13 @16,3 -1c @26,8 1f @26,9 13 @1h,4 @n,8 @b,2 @24,7 d 18 11 d 19 12 @3k9,2 -4d -cus1j c @5,2 a @5,1 b @b,3 1 @b,7 @n,2 @3kp,3 \
-ctdvd c m -cus8o a -cusft b @b,3 1 @b,5 @5,2 d 19 13 @v,2 -1b @v,2 @5,2 b @5,2 @b,3 @1b,2 @b,5 @65,3 @v,2 -19 @16,2 @5,2 b @5,1 c @b,3 0 @6,2 @1m,4 c 11 \
d 1e @2c,3 -1v @3ik,2 c @3n4,5 @14,2 12 @3ie,3 0 @3ie,7 @h,2 -8 @8,2 @p,2 i @z,2 @3ib,3 -1r @3ho,2 @3im,6 @3il,2 @3nr,2 12 @3i5,3 @3nr,2 @3ig,7 @h,3 c d \
1e @30,3 -1d @4b,6 c @3b,5 @b,6 @n,2 @3b,3 @4m,6 @3b,3 @4m,6 @3po,2 c 5 18 14 19 15 b @6z,1 -4m @9s,2 o -cw67p c @8,2 -e -cw60l o 15 @9m,3 -c @7g,3 @a9,4 \
@h,3 @p,5 19 16 @a,2 -1c @r,2 @5,2 -2 @5,1 p @b,3 -d @b,7 14 1e 15 @8p,3 -1l @8p,7 @90,7 @1k,3 d 15 b 1g @a,1 -p @n,4 8 @90,4 @9,1 -f @b,6 d 1e @1o,3 -1e \
@x,2 p @29,1 d @8,2 -f @22,4 @r,2 @d7,2 @1e,3 @r,3 @h,2 -g @h,1 q 18 14 d 19 15 @4u,2 -43 @8a,3 -cw6eu @8a,3 @b,3 0 @5a,7 @n,2 @8l,4 @4z,4 @5,2 @b,3 @8l,5 \
@b,3 d 19 16 @16,2 -1d -cw6lz c -cw6ev b @8,3 c @13,2 @8,2 @h,2 @p,2 -y @p,1 d m -cw6t4 @6f,2 d @b,3 -1 @b,3 @15,4 14 d 1e @26,3 -1y @26,6 d @2h,a @n,3 \
@w,2 -1a @2h,a 1 @2h,8 1e 16 @v,2 -1e @10,3 @3s,3 d @b,3 @1b,4 @b,4 @n,2 @v,2 -1b @10,6 @2n,4 @3s,2 @2n,3 @2y,3 10 5 1k 11 1l 12 b 1m @h8,2 -5v @h8,2 1r \
-elylv @2y9,4 1m @42x,2 -elz04 @32u,8 @hg,2 1s @i,1 h @k,3 @h,1 -3 1m @7k,2 -elz79 i 12 b 1n @10,2 -16 @g,2 @15,6 @2ze,a b 1n @f,1 -x @14,2 @12,2 8 @z,1 c \
1l 13 @1i,3 -1e @d,7 @b,3 -f @b,1 i @b,2 7 @b,1 d 13 @10,3 -p @n,6 d @b,3 -g @n,4 @b,3 11 1o 12 b 1p @27,2 -1y @2c,8 @2x8,5 1p @v,3 @16,4 @b,2 12 b 1q \
@1i,3 i @n,2 @c,3 @b,3 -h @b,7 1o 13 @10,3 -1g @1v,7 @1b,8 9 @2t,4 @10,2 -q @n,5 @1b,7 j @y,5 1k 11 d 1l 12 @2w2,3 -4j @2wd,f @2vq,3 12 @2wd,6 @2s6,2 \
@2rt,4 c 1l 12 @2vt,3 -19 @2vh,2 @2vt,2 -5 @2w4,d 12 @2rx,2 -h @6,1 d @2sd,4 d d 1l 13 n -elzee -1f @17,2 @5,2 a -elzlj d @b,3 0 @2tg,3 @b,4 @n,2 @v,2 -1a \
@2t8,2 @5,2 b @5,2 @b,3 1 @1b,7 11 d 1o 12 @2j,2 -1z @2uh,7 @b,3 @2us,2 c @2us,6 @2c,3 @1c,5 @11,3 @b,3 @1c,8 @63,3 @v,2 -1g @2c,5 @5,2 @b,3 @2n,2 e @1b,6 \
@2c,3 -1b @2n,6 d @2n,a e 5 1k 14 1l 15 @9y,3 -4y @7g,8 1m @i6,2 -end6b @b,5 c 15 @a9,d @l,1 @a9,7 e 1l 16 @10,3 -1g @f,1 h k -endkk @8g,3 b @n,2 @8,2 q \
-endrp d 16 @x,3 -r @1k,4 @k,5 -h -endkl r 14 1o 15 @9j,3 -1o @1g,4 @j,4 @b,2 @ai,4 @b,4 15 @9j,3 -r @9j,6 e @b5,6 -elz05 9 1o 16 @1g,2 -15 @7,1 r @5,2 -3 \
@5,2 16 b @i,1 -e @b,7 1k 14 d 1l 15 @5k,2 -4a @7w,2 @81,5 @b,3 0 @b,4 b @8c,3 15 m -elzso @5p,4 @5,1 b -elzzt d @b,3 0 @5p,3 @b,4 d 1l 16 @v,2 -1g @v,1 \
@9n,3 @10,3 @b,3 @1b,3 -elzef b @k,2 @s,2 -z @s,2 @x,5 @b,3 1 @6,2 -elzsp a 14 d 1o @26,3 -1o @2h,6 e @2h,4 @86,2 @16,1 a @k,2 @7n,2 -z @7n,2 @10,2 @93,3 \
@b,3 @83,2 e -ekl89 a d 1o 16 @p,1 -15 @2,1 o @5,2 @w,2 o @b,2 @1m,1 -z @2,1 o @5,2 e @2,1 p 17 10 o @15n,4 p 1a 1r -b26ii -av @2g5,2 1r @2g5,f p 1a \
@2gr,2 @h,1 h s @e,1 6 @e,2 b @e,1 i 12 p 1b @x,2 @2b8,3 @5,2 @2gj,5 @m,1 -6 @2fw,3 @m,1 @12,4 1b 1s @2cj,4 @5,2 @n,6 @1p,3 @n,4 i 19 13 p 1a -b3l2y -1t \
@1r,5 @d,1 c @b,3 -d -cusmy i @b,4 b 13 p 1b @l,1 -m @n,8 1b @l,1 -d @b,1 @n,5 @16q,4 p 1f @2j,2 -1w @2o,8 @2ek,2 @2o,3 1f @21,2 @2f7,4 @2j,2 @2dw,2 c \
@5,2 @2f7,7 @n,5 @3z,4 1g @16,2 -15 @1b,8 1g @2fv,4 @2f7,7 @1b,4 @3z,7 @n,3 @1b,2 1g @1y,4 1e 13 p 1f @h,1 -1v @31,7 @b,3 @3c,2 @3n,3 7 @b,2 13 p 1g @a,1 \
-o @n,4 @c,3 @b,3 -e @b,7 18 11 q 19 12 x 1a -b273x -4k -ctenx @2gi,8 @5xr,2 @b,1 h 1a @5y1,2 -ctev2 i 12 x 1b @a,1 -h @2dk,4 @2dv,5 @b,1 -7 @y,2 1b @l,1 \
@2dv,4 12 @2dv,5 @2g7,6 @2dv,8 @b,3 12 @2dk,3 -h @2dv,6 @2gi,9 @b,3 q 19 13 x @1m,1 -1u @29,2 c @1o,1 h @8,2 @2e,2 c @e,3 1 @20,2 b @2n,2 @e,4 b @t,2 r 1a \
@5rt,2 -ctf27 i 1a -b27pc @1i,4 @8,1 -7 -ctf9c c 13 r 1b @7,1 1 @1z,8 @h,4 11 q 1e 12 @2cq,3 -1w @2cq,7 x 1f @3u,2 @2dc,6 j 12 @2cq,3 @4h,3 @2cq,5 @2d1,6 \
@a,2 1e 12 @2cn,3 -1c @2cy,4 @1s,4 @2cy,5 @2cx,2 12 r @6,1 2 @6,1 c @5,2 b @5,2 q 1e @3l,3 -1d @3r,2 @5,2 @3n,2 @3w,5 @1f,1 @b,3 @4c,2 @19w,3 @v,2 -1c \
@v,1 b @36,2 c @10,2 @b,3 1 @6,1 d @1b,5 o @19w,4 @d1,3 -4p @cg,1 h s -cusu3 @dc,6 -c @b,5 -cut18 c 15 @d1,3 -n @do,6 @dc,5 @b,3 @y,4 19 16 @10,3 -1c \
@10,4 7 @10,1 b @1b,8 @b,2 c 16 @10,3 -o @10,5 @c,1 d @b,3 -e @b,4 @n,3 @1aw,3 p 1f @c,1 -1z @20,4 @bd,4 @b,2 @fz,7 d 15 @bp,3 -p @2,1 j @c,5 p 1g @1c,5 \
@y,4 1e 16 @10,3 -1e @1p,5 @1b,5 @o,2 j @2n,7 @10,2 -p @c,3 @db,6 @n,7 @1m,2 18 14 q 19 15 @69,2 -4p @6p,7 @b,3 1 @b,7 @n,2 @6k,2 -1c @9q,2 @6p,3 @5,2 \
@b,3 1 @b,4 b @5,2 q 19 16 x -cut8d @80,4 @5,1 c -cutfi c 16 @1b,6 @b,2 @1b,3 16 @v,2 -1d @1b,7 @b,3 @1b,5 @b,2 d 14 q 1e @2c,3 -20 @2c,4 @11,3 @2n,5 d \
@2n,4 @1bh,3 @1c,7 @2c,2 d @2n,4 @an,3 @1c,4 q 1e @2c,3 -1f @1b,7 @2n,5 @1b,7 @2n,e 2 @2n,7 10 o @1bh,4 p 1m @l8,2 -60 @ld,3 -eklmi 7 @2,1 @27a,6 j @297,5 \
p 1m @l8,2 @27a,2 b 1s @n,5 -ekltn @265,2 d 12 p 1n 1r -ej722 -o @d,1 c @2,1 6 @23r,5 p 1n @9,1 -e @2,1 @24p,5 @14c,3 p 1m @16,1 -1f @d,3 @13,1 6 -ekm0s d \
@b,3 @o,4 @b,1 7 @b,1 @lx,3 @10,2 @1d,2 j @c,3 @1b,9 @n,3 @1b8,4 @26e,3 -1z @26e,6 d p 1p @n,1 -f @10,3 @2b,4 12 @26e,3 -o @26e,6 d p 1q @n,2 @y,4 8 \
@280,3 13 @10,3 -1i @20,6 @1b,8 @20,4 13 @10,3 -p @1n,6 e @b,3 -g @b,2 -eklto 8 1k 11 q 1l 12 @22s,2 -4f @25k,7 @b,3 @25v,7 @1bm,3 @25f,2 -1d @25q,2 \
@25v,4 d @b,3 2 @b,7 q 1l 13 @24j,3 @v,2 x -ekm7x @1b,3 @b,3 @1b,5 c @276,3 13 @1b,7 c @5,2 @b,3 @1b,2 d @1b,5 11 q 1o @2c,3 -20 @1c,3 @2c,4 @2n,5 d \
-ej7ni b @k,2 @t,2 -11 @284,4 @19,3 12 -ej81s 3 @2,1 o q 1o @23,3 -15 @12,7 13 @x,1 2 @2,1 o @h,2 @z,3 @1s,2 @r,1 b 13 @3,1 f @2,1 p o @19k,4 @8a,3 -4p \
@7n,7 @8l,a @ii,3 @8a,2 @5y,4 @n,5 @b,2 @6l,8 1l 16 p 1m @hi,1 -1h -em06y @o,7 @b,2 -f @b,3 -em0e3 8 @b,2 16 p 1n @a,1 -q @10,6 e p @a,1 -g @76,1 @19n,4 \
@84,3 -1p @1u,8 @8f,5 @7s,2 15 p @6,1 -d @s,2 @5,2 -3 @5,1 s 1o 16 @7,2 -16 @c,3 @19,1 -2 @5,2 @b,3 @n,2 s @n,5 1k 14 q 1l 15 @7a,2 -4k -ekmf2 c @5,2 c \
@5,1 d @b,3 1 @7q,5 @b,2 @n,2 @57,2 -1e @74,3 -ekmm7 @74,3 @b,3 @7f,8 q 1l 16 @v,2 -1h @v,2 @1b,5 16 -ekm7y 1 @2,1 p @h,2 @10,2 -12 -ekmtc d -ekmm8 c 16 \
@3,1 e @2,1 p 14 q 1o 15 @k,1 -1p @2,1 o 15 @71,1 f @r,2 @b,2 @6t,1 -12 @6v,2 @5,2 @70,3 q 1o @19,2 -16 @i,2 @5,2 @n,2 @b,3 @14,1 -13 @2,1 q @2,1 f"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block070
