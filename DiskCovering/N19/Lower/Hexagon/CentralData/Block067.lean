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

/-! Deterministic central-range partition subtree with 804 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block067
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (3 / 8), (174107142857 / 250000000000)], ![(87 / 128), (1 / 2), (3 / 4)]⟩

private def payload : CompactData.Payload :=
  ⟨2559, "1d 1 7 g 2 4m4bk155 6dp3394w 0 367 4xs 1 d w 2 9235cnkr cre66i9s 0 65r 9vk 1 p 1s 1 r 1s 0 6j1 9vk 2 8z0egy7z @f,2 d8p jr4 1 1d 3k 1 1f 3k 2 \
4kky46gr @10,2 cvf jr4 0 qo1 13i8 2 2aobf1wh 36ujjmkg 1 1h 3k 2 1swr6k6h 2jvmu3nk 1 1j 3k 2 9ee4vgzt @x,1 2 1v29zybt @9,1 2 2dd7xsl5 @i,1 0 2i1 3y8 2 \
9curfmbf @c,2 4ri4liih @10,2 qar 13i8 1 2z 74 1 31 74 1 33 74 1 2x 74 2 4pyr5nu3 @i,1 1 f w 1 t 1s 1 v 1s 1 1l 3k 1 1n 3k 1 1p 3k 1 1r 3k 1 35 74 1 37 74 \
2 99s0jwyn @1f,1 1 39 74 1 3b 74 0 56p 7wg 1 3d 74 1 3f 74 1 3h 74 1 3j 74 0 1 2 3 4 5 -42pa1 y8 -5twu1 2w 5 -41cao -1b 6 -5r5a8 2y -5sjuo 1z 4 5 -45iex \
-2m -5vbeh 2w 5 -445fk -19 7 -5tyf4 2z @2,1 22 3 4 8 6 9 -7jpth -4q -7ic1l v @5,2 13 -7jqm1 w 6 9 a -7ib91 7 b -99it1 1j @2,1 10 a @i,1 -1m b -98515 1k \
-99jll 10 9 a @o,1 -1i c @f,1 1k -9axdh @h,3 -1n c @f,1 1l @h,2 8 6 d e -5r5a4 -6s -7gy9o 1k e -5prb4 -q -7gyv4 1l @b,3 -f -7icu4 1k e -5r5vk -p -7idfk \
1l 6 d a @l,1 -1c b -985to 1l @2,1 11 a @o,1 -1q b -96ruo 1m -986f4 11 d a @r,1 -1j c @f,1 1m f @6,1 11 -99ke4 t a c @l,1 -2j @2,1 11 c g -986f2 m -986tc \
g @5,2 l @5,1 h 4 8 7 9 -7l4dx -6z e -5sj21 x @39,1 1k 9 -7miyd -g e -5txmh y -7l56h 1k 7 9 a @i,1 -1g h @2y,1 @30,2 11 a @l,1 -1n h -9ay61 1l i -9ay5z \
12 -9ayk9 h @k,3 -21 j -9cbxx 1l @2,1 12 a @x,1 -1n j @i,2 1l @i,1 i @5,2 k @5,2 8 7 d e -5sjuk -7f -7jrek 1k e -5skg0 @3f,2 1m d e -5tyf0 -f -7l5z0 1l \
@b,2 -o -7js00 1l 7 d a h @34,1 -1f @o,1 12 h @3a,2 k @3a,1 u @5,2 8 @5,2 a h @y,1 -2k @2,1 12 h g -99kzi @3a,3 @5,3 -99lds h d a j @x,1 -21 @2,1 13 j f \
@4,1 @z,4 @5,1 9 -9ayyk t a j @z,2 @1o,1 13 j @u,2 k @u,1 i @5,2 m f -7idts h @8,1 v 2 3 k 5 -41don -is 6 -5ps3r 32 l -5r6o3 20 -5r79j t 5 -400i6 -4d 6 m \
-5oex6 33 -5ofim s m -5pthm 1a -5pu32 s k 5 -42s93 -3e 7 l -5sl8j 32 @o,1 u @5,2 19 -5sltz v 5 -41f2m -4g 7 m -5r822 35 @o,2 m -5smmi 1c n -4013i u \
-5r8ni 1n 3 k 8 6 l e -5ps3n -76 -7gznn 1m e -5oe4n -s -7flon 1m @b,3 -f @b,3 -5psp3 -r -7h093 1m 6 l a b -7fl37 -1a @2,1 10 b -96sn7 n f @6,1 11 @5,1 u \
a b -7e747 -2n @x,1 11 b -95eo7 n o -96t8l 11 -95f2f g l a c @14,1 -1y @2,1 11 c @r,2 m @r,2 f @9,1 8 -9877n u a c @u,1 -2o @2,1 12 c @u,2 n -96tmv g \
@5,2 m @5,2 8 6 m e @3s,1 -7p -7fmh6 1n e -5n0y6 -u -7e8i6 1n m e @3y,1 -d c @c,2 @2,1 12 e @49,1 -1w c @f,1 1o -7fn2m 12 6 m a b -7e7wq -2b @2,1 11 b f \
@4,1 n -95fgq v @5,2 7 @5,2 a b -7ctxq -2r @r,1 12 b p -941ho n -941vy f p -95g24 @5,2 g m a @1f,2 -1y q @1g,2 @2,1 v c @x,2 -8 @12,3 @9,1 8 -96u16 v a \
@1r,2 -2s p -7e8i4 13 -7e8we f c @10,2 8 -95gge g p f @c,1 n @8,1 w f @f,1 -g @b,1 w k 8 7 l e @77,1 -7x -7ie83 1m e @6m,1 -r h @5d,1 1n @2,1 12 l e \
@6s,1 -1g j @f,2 @2,1 13 @h,2 -1t j -7ietj 1n @2,1 13 7 l a h @4s,1 -2h @g,1 @ac,3 @6,1 m @4y,2 @53,3 r @6,1 v @2,1 k a h o -7h091 -38 -7fm2v g @5,2 m \
-7h0nb h h o f -7flol 6 @5a,1 u f @f,1 -e @5d,1 v o f @i,1 -8 -987t1 v f @l,1 -f @b,1 w l a j q @1j,1 -2w @2,1 u @5,2 9 @5,2 j f @4,1 -8 s @1r,2 @1l,2 \
@8,2 -b t -99ls3 v @2,1 k a j @1o,2 -39 @13,1 g o -7ieth n @1t,2 j @1i,3 5 @1i,4 -e -9887b w @b,3 -9 @b,7 8 7 @76,3 -8s h @76,2 -7h11m 13 e @am,1 -1w h \
@74,1 @76,2 13 m e @ax,1 -1g j @f,1 1o @2,1 14 @h,2 -1x j p -7h1n0 1p -7fngu g @5,2 o -7h21a g 7 m a h @6s,2 -2x @6s,2 @5,2 8 @5,2 h @6s,2 -8 u @6t,2 \
@2,1 k @8,2 -c r @6,1 w @8,2 a h p -7fn2k -3d @17,3 @5,1 n @5,2 h @71,3 7 @71,4 -f @71,2 p f @i,1 -9 -96umk w f @l,1 @b,3 m a j q @2e,1 -2w @2,1 v @5,2 9 \
@5,2 j f s @1m,1 -9 @7,1 k s @1m,1 c v -96u14 k -96u8a i f t @c,1 -t @e,2 t v -988lk c @c,1 h @5,2 3 @h,2 a j @23,2 -3x q @1j,1 h @2,1 v p q @3j,1 -7 \
@2,1 w @b,2 -g @2,1 x j @26,3 -q @26,5 -96v0u @2h,4 -8 @b,6 x 1 2 w 4 5 -46wzd -hw -5y4jd 2y 5 -45k00 -18 x -5vczk 31 -5wrk0 24 4 5 -49q49 -2o -5zj3t 2z \
5 -48d4w -17 y @c,1 33 -5y64g 28 w 4 8 x @ma,2 -5c e -5vc6x z -7mjqx 1k 9 -7nxit -f e -5wqrd 10 @8,2 x 9 a @i,1 -1k z @lw,1 1m -9dqid @ly,4 z i -9ccqf 1m \
-9cd4p i @5,2 l @5,2 9 a @x,1 -23 10 @l,1 @n,2 13 a @10,1 -1o 10 @i,2 1n @i,1 j i -9drav l -9drp5 j 8 x @ma,3 -7n @ma,3 -5tz0g -o -7l6kg 1n d e -5vczg -f \
-7mkjg 1m e -5vdkw -n @b,2 x d a z @m,1 -1k @2,1 13 z @lh,2 l @lh,1 u f @9,1 @lm,2 u a z @lk,1 -2l @lm,2 z g -9azjy l @lh,2 i @lh,2 g f -7jrzy -9 @b,1 v \
f -7jse8 -d -9azy8 v d a 10 @x,1 -2y @1l,1 14 10 @13,2 k -9cdj0 @18,3 a @5,1 v a 10 g -7l6ke -2n @r,1 j @20,1 m 10 @13,3 k @13,4 -c @13,2 g f @k,1 -9 \
-9ce4e @b,5 w 4 8 y 9 -7pc39 -8a @4x,3 -7nybd 1l @8,2 -e -7pcvt 11 y @4f,3 -2 11 -9f52t 1m @2,1 14 a @i,1 -1o 11 @4a,2 1n @4a,1 k @4f,4 k 9 a @u,1 -26 12 \
@l,1 1n -9gjn9 16 @n,2 -1q 12 -9f5vd 1p @2,1 16 8 y d e -5wrjw -7c -7nz3w @4l,4 -7ml4w 1o @b,3 -e @b,1 1n e -5ws5c -n -7nzpc 1p y d a 11 @3m,1 -1o @2,1 \
15 11 f @4,1 j @3j,2 @5,2 b -9ds3g v a 11 @3j,1 -2o @10,1 16 11 @3a,3 k @3a,3 -7l6yo -c -9ceio w g @8,1 -9 @8,2 j @8,2 d a 12 @1j,1 -32 @2,1 17 12 @18,3 \
@13,2 f @9,1 @18,2 w a 12 @16,1 -2p @2,1 @h,2 g -9dsou k @x,4 x @8,2 -9 -9dt34 k 2 w k 5 -45ldz -iz x l -5tzsz 34 -5u0ef v l -5vedf 1b @5,1 w 5 -4487i \
-4j x @qv,2 37 n -41fny @qv,3 m -5u16y -9 @8,3 -5sn7y 1p k 5 -46zyf -58 y @u,2 35 -5veyv x l -5wsxv 1d -5wtjb y 5 -45mry -4o y m -5vfre 39 n -42u8e w \
-5u1se 1p @8,2 -9 n -448su x @8,1 1q w k 8 x @m1,3 -7z z -7jssj 1o @2,1 13 e @sz,1 -1u z @lz,1 1o -7jtdz 14 l e @2f,1 -1h 10 @h,2 -7l7cz 14 e @2g,1 -1v \
10 @f,1 1p @2,1 15 x l a z @kt,2 -2n @ky,3 @m,1 a @2,1 v z @kq,2 -a 13 @kq,4 f 14 @kz,2 @f,1 l 14 @9,1 b 15 -99ls1 k -99lz7 j a z @kz,2 -3u -7if7r h @5,2 \
o @5,2 z o f @7,1 5 -99mdh @l4,8 @b,1 -8 @b,3 @l,1 -d -99mrr w l a 10 @1u,2 -30 @1u,2 @5,2 b @5,2 10 f 16 @5,1 @1r,3 16 15 -9b0ch b @1p,2 @5,2 2 @5,2 f \
17 @f,1 -u @h,2 17 @h,3 -9b0jn @h,4 @5,2 a 10 o -7jtdx -3w @1l,1 i @5,2 o q -7jts7 i @2,1 w 10 @23,3 -t @23,1 w @23,2 -e @23,1 x o f @l,1 -9 -9b0xx x \
@b,4 w 8 x m e @6y,1 -93 z 18 @n5,1 1p -7ifm2 v @5,2 a @5,2 e z @78,1 -2t @2,1 15 z @n5,2 l @n5,2 p -7ig7g p @5,1 h @w,3 -1y 10 @w,4 w 18 @9,1 a -7ju6i w \
e 10 @u,1 -2v @7y,1 16 10 @r,2 l -7iglq h @w,3 @5,2 x m a z q @t,1 -35 13 @lo,1 w @2,1 l @8,2 -b 14 @mh,2 @5,1 l z f @f,2 -u @m5,2 13 @m5,3 -988sq i \
@m5,3 @5,2 f @o,2 -u v -7h11k l -7h18q i 14 @f,2 -6 @k,7 a z @mh,3 -3z @mh,3 @2t,1 -f @2,1 w @ms,7 @b,4 z p f @a,1 -r 13 @mi,1 x -98970 l f @d,1 -10 13 \
@ml,2 @2,1 l @h,3 -t 14 @f,1 w @2,1 m @h,2 -11 14 @h,2 -989la m m @7h,3 @2v,1 -3m 16 @44,2 @30,2 q @44,1 -b 17 @6,1 x @8,2 @7n,3 v -7ifm0 -w @2p,2 @5,2 4 \
-7ift6 i 16 v -99n60 -7 @2u,3 @5,1 @2u,2 @7t,3 @i,2 -u @i,2 @n,5 17 @n,3 -99nd6 j @n,3 @5,1 i a 10 p q @5b,1 -41 @2,1 @36,5 x @b,3 -7 @b,3 @5p,1 -f @2,1 \
x 10 @30,3 -s 16 @2y,1 @3h,2 @30,4 16 @2y,1 @30,3 p f @r,1 -t 17 @h,2 -99nrg m f 17 @i,2 @2,1 m 17 @i,1 b @k,2 k 8 y l e @f1,1 -93 11 @dj,1 1p @2,1 15 \
@dl,3 11 -7l7yf 1p @2,1 17 l e @fd,1 -1k 12 -7mlxf 1q @2,1 17 e @fo,1 -1x 12 @f,1 1r -7mmiv 17 y l a 11 q @w,1 -2v @2,1 w @5,2 a @5,2 11 f 19 @c3,2 @7,1 \
l 19 @bm,9 k f 1a @f,1 -u @h,2 1a 15 -9cewx @h,2 k -9cewz 2 a 11 @bv,2 -3f @bv,5 o -7l7yd -7 @8,4 x 11 @bs,3 -u @bs,1 w f @a,1 -d -9b1c7 @c3,8 @b,1 -e \
@b,2 l a 12 @29,2 -33 @2e,3 @2y,1 c @2,1 w 12 f @9,1 -c 1b @1p,1 x @2,1 m f @c,1 -b 1c @8,4 a 12 @1r,2 -3h -7l8cn j @5,2 p @5,2 12 o f @7,1 2 -9cfid \
@1i,3 @1t,5 @b,1 -8 @b,3 @l,1 -d -9cfwn x 8 y m e @km,1 -9f 11 @cv,2 1q @cv,2 @5,2 b @d0,3 11 @cy,1 @d0,2 17 11 p -7jurw k @d0,3 @5,1 r -7jv66 h m e \
@kj,1 -21 12 18 @10,1 1s -7l8qy w @5,2 c @5,1 x e 12 @kt,1 -2y @2,1 18 12 @r,2 l @r,1 i p -7l9cc @w,2 i y m @62,3 @1k,1 -3e 19 @ag,2 @5,1 @ao,3 -a 1a \
@1v,2 @2,1 m @68,3 @9w,2 -x @9w,1 j @5,2 3 @5,2 19 @a1,4 @ao,3 4 @a6,2 f 1a v -7ju6g -v @n,3 @5,1 4 -7judm j 1a v -9b1qg -8 @ao,3 @5,1 @ao,2 k a 11 @ad,3 \
-45 @2,1 x @ad,5 p q @2j,1 -7 @2,1 @b,5 y 11 @a7,3 -u 19 @a5,1 y @2,1 n f 19 @e,1 -12 @2,1 m 19 @a5,1 c -99o5q m p f 1a @l,2 @2,1 n 1a @l,1 b @n,3 1a \
@n,4 1a @l,1 @n,2 n @6l,3 q @4e,1 -3r 1b @3g,1 @3q,2 m @8,2 -b 1c @6,1 y @5,1 m 12 f 1b @2y,2 -y @2y,2 @33,5 1b @33,3 -9b1xm @33,4 @5,1 k f 1c @3q,3 @i,1 \
k @5,2 3 @5,2 1c @i,2 -9 @i,2 @n,4 @97,3 @3f,3 -48 @3f,3 @5w,1 -f @2,1 y @3q,5 y @b,5 12 p f @a,1 -v 1b @31,1 z @33,3 1b @31,1 -13 @2,1 n 1b @33,4 @k,4 \
1c -9b2bw z @2,1 o f 1c @y,1 -13 @2,1 n 1c @k,2 -9b2q6 o"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block067
