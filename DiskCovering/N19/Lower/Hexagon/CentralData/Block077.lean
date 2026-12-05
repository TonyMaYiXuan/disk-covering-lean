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

/-! Deterministic central-range partition subtree with 1343 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block077
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 4), (174107142857 / 250000000000)], ![(723 / 800), (3 / 8), (3 / 4)]⟩

private def payload : CompactData.Payload :=
  ⟨4197, "1k 0 21p 2gw 1 5 g 2 4m4bk155 6dp3394w 0 3wr 4xs 1 9 w 2 9235cnkr cre66i9s 0 1iz 1z4 1 h 1s 2 8z0egy7z @9,2 f33 jr4 1 z 3k 0 fgd jr4 2 4kky46gr \
@u,1 1 j 1s 1 11 3k 1 13 3k 0 tzj 13i8 0 uct @3,2 uq3 @3,2 v3d @3,2 805 9vk 0 ftn jr4 0 38l 3y8 0 19b 1kw 0 vtx @f,2 w77 13i8 2 9ee4vgzt @1i,1 2 1v29zybt \
2jvmu3nk 2 2dd7xsl5 36ujjmkg 1 b w 1 l 1s 1 15 3k 2 1swr6k6h @f,1 1 17 3k 1 2d 74 1 2f 74 2 8xh113jl @u,2 2aobf1wh @r,2 n 1s 1 19 3k 1 2h 74 1 2j 74 1 1b \
3k 1 2l 74 1 2n 74 0 1nsf 270g 2 14ybcka5 1lf9rta8 0 wkh @1u,2 9curfmbf @3c,2 ut zk 0 8df 9vk 0 gk7 jr4 0 gxh @3,2 8qp @9,2 har @6,2 ho1 @3,2 1 2 3 4 5 6 \
7 8 9 -ckx2t 18d -edj79 1p 9 -ckxvd -q @2,1 1q 8 9 @9,1 -x a @3,1 1q @2,1 x @e,2 -1n -edjzt 1r 7 8 b @a,1 -13 @2,1 1r b @a,1 -q @2,1 1s 8 b @o,2 -10 @o,2 \
@5,2 v @5,2 @h,2 @t,2 1t 6 7 c 9 -ckynw -66 @2,1 1r 9 -ckz9c -t @2,1 1s @b,3 -w @2,1 1s @b,4 1t 7 c b @a,1 -12 @2,1 1t b @c,3 1u c b -edksc -10 @2,1 1v \
@b,4 1v 5 6 d 8 9 e @1o,1 -6n @1q,2 @5,2 t @2,1 y 9 e @2p,3 x e @3,1 u @2,1 y 8 9 f @g,1 -1v g @o,2 @2,1 w f h @4,1 -3 @6,2 @5,2 2 @5,2 9 f @p,1 -2j @2,1 \
z @5,2 t @5,2 d 8 b @1f,2 -25 @1k,4 @3f,2 y b @1f,2 -1o @j,2 @5,2 v @1k,3 b f i @h,1 -1z @o,2 @5,2 @1c,3 f j @4,1 -2 @b,2 j -g65bp 2 @2,1 x b @1i,2 -2l \
@1n,4 @z,2 10 6 d @49,3 -7a @3m,1 @49,3 -s @49,2 c 9 f @4l,2 @c,1 y f @3,1 u @2,1 10 9 f @g,1 -1s @2,1 10 @5,2 u -edlds 10 d @4l,3 -25 @2,1 1u @4l,2 -s \
@c,1 1w c b @u,2 @4x,2 z @5,2 w @z,2 b f @g,1 -1s @u,2 @2,1 w 4 5 k 7 8 l @2k,1 -76 @2,1 1u l @29,1 -r @2,1 1v 8 l @77,2 -14 @3s,2 @5,2 x @2y,2 @h,2 \
@3w,2 1w 7 8 m @a,1 -15 @2,1 1w m @t,3 1y 8 m a @a,1 -18 @2,1 y @5,2 z @2,2 @h,2 -1p -g6649 1y k 7 c l @23,1 -6j @2,1 1w l @2m,1 -u @2,1 1x @b,3 -13 @2,1 \
1x l @2b,1 -u @2,1 1y 7 c m @a,1 -14 @2,1 1z m @c,3 20 @b,3 -17 @2,1 20 @b,4 21 5 k d 8 l @6g,2 -7e @1v,2 e @2m,2 @5,2 l @6l,7 x @5,2 8 l f n @h,1 -23 \
@l,2 @5,2 @6a,2 y f @3,1 -2 o @3,1 10 @w,3 @6d,2 -2n @2s,1 10 f @3,1 x @5,2 d 8 m @1f,2 -29 @3a,2 @5,2 @3f,4 e @h,1 @3g,2 z @l,2 8 m @16,2 -18 p @i,3 10 \
@8,2 -1 @2,1 11 m @16,2 -1r @2,1 11 @5,2 10 @5,2 k d @3x,3 -7q @3x,4 -t @2,1 1z c l @6p,2 @3x,2 10 @5,2 y @2,1 11 @h,2 -1u @42,2 d @43,3 -18 -g66ws 21 \
@43,4 22 c m @9,1 @b,2 22 @b,3 -g67i8 23 3 4 q 6 7 r -cl01v -ie -aseiv x r 9 @6,1 z @2,1 1t 9 @9,1 -v @2,1 1u 7 r b @a,1 -11 @2,1 1w -cl0nb -w @8,3 x \
@8,2 b @9,2 @2,1 1y 6 7 s -asfbe -6o -asfwu x @5,2 10 @5,1 y 7 s -cl1fu x @6,2 @5,2 @b,2 z q 6 d @1l,3 -4r @2,1 1v 9 @z,1 -v @2,1 1v @b,3 -w @b,6 1w d \
@1o,3 -15 @2,1 1x @1o,2 @c,2 1y @b,3 -10 -edm6b 1y @1z,4 1z 6 d s 9 @1v,1 -6t @2,1 1x @1m,1 -z s 9 @1s,1 12 @2,1 1y 9 @9,1 -y @2,1 1y d s b @a,1 -14 @2,1 \
20 -cl21a -z @8,3 11 @8,2 b @9,1 -y @2,1 21 4 q k 7 r l @1k,1 -79 @2,1 1y @1h,1 -x @8,3 @3r,2 1z l @1s,3 20 7 r m @a,1 -13 @2,1 22 @9,1 -y r m @2a,1 w \
@2,1 22 -edmrr -x k @3x,3 -51 @1b,1 11 @3x,3 @5,2 @b,3 11 @6,1 13 @b,4 14 q k d r l @w,1 -5e @2,1 20 @1i,2 -x @2,1 22 @b,3 -14 @2,1 21 @1t,3 @1c,1 22 d \
@1l,3 -16 @2,1 23 m @n,2 @c,1 25 @b,3 -18 @2,1 25 m @1x,2 @2,1 26 k d @1j,2 -7d @1o,3 l @3l,3 24 @8,1 -10 d s -ednka @1x,2 15 @5,2 @27,2 17 2 3 t 5 6 u 8 \
9 v @jz,2 -hm @j2,2 @5,2 3 @ih,2 v @k4,7 3 @ao,1 w 9 v w -edjzr -2k -edke1 j @5,2 g @5,1 k @b,3 a @b,7 8 9 x g y @w,1 -2h @2,1 i @5,2 @ce,2 i g z -eexrp \
-f 10 -eexrn i -edjlh k @c6,2 -6 10 -g65bn @8,2 l x h y @a,1 -16 @o,2 @5,2 @t,3 h @l,2 -e @l,3 -g65px @t,4 @e,2 9 x @1s,2 -32 @1x,3 g @6,1 h @2,1 w @8,1 \
-c @e,3 9 @26,2 w @c,2 g -g6647 x @8,1 -d u 8 b v i @10,1 -2v @fm,2 @5,2 @3f,3 v @m2,2 -2 @fk,2 @m7,6 @3f,3 -2m @w,1 l w @11,1 f @5,2 v @6,2 @3q,2 @b,4 \
-g66ih m 8 b x @2s,3 -2n @2x,4 @fh,2 i i @2p,2 -f @6,2 @5,2 @b,2 j x j @i,2 -l @c,2 @b,2 j @f,2 @22,2 @k,3 g @5,2 b x @1g,2 -35 @1g,1 @1l,3 g @5,2 @b,3 a \
@b,6 m 6 u c 9 v @fu,1 -82 g @n6,2 @2,1 x @8,2 -3 h @gk,2 @8,2 9 v @l5,1 -2p @nb,2 v @3,1 @2,2 10 c 9 x @r,2 -1x @j,2 @5,2 3 @5,2 x @u,2 -3 @hd,2 @5,2 \
@b,2 y 9 x 11 -edldq -2q -edls0 j @5,2 i @5,2 x @13,1 b @8,2 12 @8,1 k u c b @1u,2 -2v i @1u,3 y @8,2 -2 @ig,2 b @1s,2 -1t @2,1 11 @5,2 w @2,1 12 c b x \
@o,2 -22 @o,2 @5,2 @1o,3 x j @u,3 z @5,2 2 @is,1 10 b @1o,2 -2t @u,2 @5,2 @z,2 13 5 6 12 8 9 13 g 14 @95,2 -84 @8x,2 @5,2 -3 -eey5x l @b,2 @8n,1 -7 @8n,1 \
l @5,2 -3 @5,2 g 15 @i,2 -z @i,2 @n,5 @b,2 @n,6 -2 @5,2 13 h @10,3 -17 @10,7 @1b,5 m @b,5 h @10,3 -10 @n,6 m @1b,5 @n,3 -4 @5,2 9 13 @ag,3 -3p @a2,2 \
@ch,2 -d @2,1 x w g -eeyk7 -h @b,4 -c @78,1 x 13 w h @a,1 -o @c,2 h @n,2 @c,1 y @b,3 @n,3 h @9,1 @n,2 y 8 9 16 g 17 @37,2 -3i @3c,3 -egcc3 @3c,3 @b,2 \
@3c,9 g 18 @i,2 @3z,4 19 @o,2 @2,1 h -egcqd 5 @e,2 -g7jw3 -8 @2r,3 @5,1 @32,3 16 h @13,3 -19 @3r,7 @1e,5 @b,5 m h @10,3 -11 @10,7 @b,2 @n,5 @b,4 9 16 \
@3r,3 -3r @3r,3 -eeyyh @3f,4 g 18 @43,2 @2,1 j 18 @f,1 e @2,1 j g 18 @i,1 -v @2,1 j @k,1 f 16 @40,3 -q @2,1 y @40,2 @w,2 z w h @r,2 -i @r,2 @e2,2 @4e,5 \
12 8 b 13 i @6s,3 -41 @2q,7 14 @df,1 -7 @h3,4 m i @6p,3 @2y,4 @70,c @b,3 13 j @x,2 @yv,2 i @5,2 @ej,3 j @o,3 -f @j,1 n @7o,5 15 @1j,4 j @d,2 b 13 w i \
@2i,1 -3t @2y,2 @2x,2 @8,3 @i6,2 y i @2s,4 13 @f7,2 -p @f7,2 w @37,2 @h,2 z @g,2 8 b 16 i @5v,3 -2q @9a,6 n @b,3 @6u,2 @1x,5 n i @5v,3 -12 @c,7 @b,3 @n,4 \
-hyrg3 @38,2 n 16 j @10,3 -1a @o,7 @1b,5 o @o,2 -5 @5,2 j 18 @7,2 -13 @10,4 @n,2 o @b,3 @1b,5 -4 -hyrud o b 16 @3f,3 -3w @3f,6 z @b,3 -j @39,2 @b,5 16 \
@3l,3 -r @2,1 10 @4a,3 @3t,4 10 @7q,2 @k,2 10 6 12 c @fh,4 @g4,1 -9c @2,1 @g8,2 e g 15 @4,1 4 @8,2 @5,2 @zy,2 j 13 @im,2 -n @ir,3 @h,a 9 13 @ik,2 -3a \
@ik,2 @ix,4 k @b,3 a @6,1 l @5,2 h @5,2 c @d8,4 @u,1 -2k 1a -edksa j -edkzg l @8,2 -6 @14,2 g 18 @c,2 -f @c,2 1a -eezcq -2 @5,2 @b,2 -g66wq -6 @b,3 @5,1 \
@b,2 @cw,4 @s,1 -19 @iw,1 j 17 @3,1 f @2,1 k h 18 @4,1 -g @l,2 k -g673w m @8,2 -7 @e,2 9 16 11 g @22,1 -3c @2,1 y @24,1 -d @8,3 i @8,2 g @9,2 @2,1 y @k,2 \
@9,1 -p @2q,3 h @h,2 -g67i6 10 @8,1 -e @l3,3 13 @ky,2 -33 @18,1 z i @3,1 4 @5,2 13 j @4,1 -4 @ky,2 @5,2 3 @l3,3 @3u,3 -2u @3u,4 @45,2 l 13 @n2,3 @19,1 14 \
@8,1 m c @9q,4 @r,1 -2r @2h,2 @2z,2 i @2p,2 @1c,2 k @5,2 g @5,2 16 @1c,2 -o @1h,4 @g,2 10 b 16 @14,2 -2v @14,2 @5,2 i -g67wg m @b,3 a @6,1 n @b,4 n t 5 k \
u 8 l v @19h,2 -9t @tp,2 @19m,5 v @19k,2 @189,2 y @5,2 @b,2 z @tp,4 -2o @rt,4 @tp,3 v -g6649 b @18k,2 8 l @1am,3 -26 @p,2 n @sz,2 @v,2 @uz,2 g x @13,2 \
@v8,2 z @18,6 @t1,3 -2p @dp,3 @18,3 n @b,3 b @6,2 @b,5 u 8 m v @1an,2 -32 @w,2 @5,2 1 @1as,2 v -hyrg5 -1 @2,1 12 @23,3 @1as,3 @5,2 @1as,2 12 8 m x @o,2 \
-2b @j,1 10 p @3,1 1 @2,1 11 x 1b @4,1 -2 @6,2 @5,2 2 @5,2 m @1cv,2 -2t @2,1 13 @1d0,3 -hys8p 13 k u c l @sv,2 -7z @5c,1 11 v @3,1 y @5,2 l @sv,2 @1bh,2 \
12 @2,1 z c l x @d,1 -15 n @3,1 12 @i,2 @8,2 -2 @7,2 l @sj,2 -1v @sj,2 x -g67i8 z @2,1 13 u c m @16,2 -2f @q,4 m @d,1 @1c1,2 25 c m @x,2 @ap,2 13 @5,2 11 \
@2,1 14 @h,2 -1x @2,1 26 5 k 12 8 l 13 n @jt,2 -7z @5d,2 @jy,4 j n @jn,2 -g @6,2 @5,2 g @3b,1 j 13 o @4,1 -l @2,1 z o 15 @4,1 3 @c,2 @2,1 h l @jj,3 -2r \
@5j,4 @yv,2 n @b,3 @z6,2 o w -hys8n @5u,2 o 8 l 16 n 17 @u,1 -2x @hf,2 k @id,3 @8,1 -7 @16,2 @j7,3 @c,1 -g @hr,2 @ij,3 @5,1 p 18 @f,1 -8 @h,2 16 o @o,2 \
-m @1u,4 o @f,2 @22,2 k @5,2 @2j,2 k l 16 @1u,2 -3b @25,3 n @26,2 @1x,1 11 @i3,2 16 @23,2 @28,5 g -hysmx p @79,3 13 @74,2 -3b @79,4 @6y,3 13 @79,4 12 \
@79,4 12 m 13 @w,2 -2u @39,6 p 13 @7d,1 b @2,1 15 8 m 16 @10,2 -2f @10,2 @5,2 @2e,2 11 16 @15,9 13 m @26,3 -2w @21,1 q @15,3 @5,2 16 @15,4 k 12 c @6b,3 \
@6p,1 -8a @dx,2 @5,2 @fj,2 11 13 @3,1 -3 @71,2 l 13 @70,1 -1w @2,1 14 @5,2 @83,2 15 c @5e,3 @h,1 -2a @o,2 @t,5 16 o @u,3 12 @5,2 @b,2 13 l 16 @s,1 -2z \
@u,2 @5,2 @z,2 16 12 c m @1i,2 -2n @1i,2 @5,2 @8o,2 15 @8o,2 -1y @2,1 28 c m 16 @a,1 -1b -hyt18 16 16 @3,1 11 @2,1 17 m @10,2 -1z @10,2 @a4,2 3 t q 6 u r \
9 v -cl01v -jo @2,1 10 @5,2 w @5,2 @1jv,2 -1v @2,1 1x r 9 @1hq,2 -x -edm6b 12 x @3,1 v @5,2 9 x @g,1 -1x @2,1 12 @5,2 w @2,1 13 u r b @h,2 -2b @2,1 11 \
@2,1 x @1kl,3 -edmrr 20 r b @x,2 @1km,2 @12,3 y @5,2 b @x,2 -1y @i,1 13 @2,1 y 6 u @1km,3 -70 @1km,3 @1k2,3 20 @b,3 -w @2,1 1z @b,5 u @1kp,3 -17 @2,1 21 \
@1kp,2 -z @2,1 23 @b,3 -z -ednka 22 @b,4 24 q 6 12 r @qu,3 @1s,1 -77 @1w,2 @5,2 4 @2,1 z 13 @3,1 -4 h @3,1 @5,2 z 9 13 @27,1 -2w @27,2 @28,2 w @5,2 r \
@q0,3 @h,1 -20 @j,2 @w,5 16 @u,2 -4 @2,1 10 @5,2 @b,2 10 9 16 1c -edmrp -2y -edn5z k @5,2 k @5,1 l 16 @13,1 b @2,1 15 12 r b @1m,2 -2i @1q,2 @5,2 @40,2 \
14 b @1o,2 -1z @2,1 14 @41,3 @o,2 r @nr,3 @h,1 -26 @52,2 @5,2 @1i,2 11 16 @1s,2 -g68ar 16 b @1c,2 -20 @o,2 @5,2 @t,2 16 6 12 s 9 13 @3z,1 -8e @2,1 13 \
@5,2 x @2,1 14 @4r,2 -22 @1p4,2 s 9 16 @53,2 @4g,1 @v,2 @3,1 w @2,1 16 9 16 @g,1 -23 @1ly,2 @5,2 x @2,1 16 12 s b @g,1 -2i @2,1 24 @53,4 26 s b @u,2 -11 \
@u,2 @1mq,2 b -edo5q -z @2,1 27 t q k u @1og,3 -88 @1pp,2 l @29,1 @1og,2 23 @1or,5 23 @b,4 25 u @1og,3 -1b @2,1 26 @1og,4 28 r m @3d,1 -19 @2,1 27 @b,4 \
2a k u @1om,3 -7n @1q,1 25 l @1on,2 @2,1 27 s l @9,1 -14 @2,1 27 @b,4 28 u @1ov,2 -1b @27,1 19 @5,2 13 @5,1 1a q k 12 r l @5m,2 -5x @2,1 15 @1g,1 10 \
@23,4 27 r l 16 @a,1 -16 @57,2 @2,1 11 @e,3 -g68w7 28 12 @26,3 -1h @2,1 29 @26,3 @c,1 2c @b,3 -1b @2,1 2b m @9,1 @b,2 2e k 12 @26,3 -7z @2,1 28 l @1t,1 \
-10 @2,1 2a @b,3 -15 @2,1 2a @b,4 2c 12 s m @a,1 -1g @2,1 2d @9,1 -12 @8,3 @52,2 2f @8,1 -11 1 2 1d 4 5 1e 7 8 1f @ms,1 -k2 @2,1 1z 1f @px,1 -r @2,1 21 8 \
1f @268,2 -1c @22d,3 11 @e,4 22 7 8 1g @17w,3 23 1g @a,1 -s @2,1 25 @b,3 -1h @iq,1 24 @b,4 26 1e 7 c 1f @qx,1 -71 @2,1 22 1f @q2,1 -v @2,1 24 c 1f @ge,1 \
-1c @2,1 23 @b,4 25 7 c 1g @a,1 -16 @2,1 26 @gf,1 -w @8,3 r @2,1 28 @8,2 5 1e d 8 1f @1rv,2 -64 @ts,2 @5,2 11 @2c,4 @tr,2 23 8 1f @1p4,2 -1d @mc,2 f \
@kz,2 @l7,2 @h,2 -1s @2,1 24 d 8 1g @a,1 -1c @2,1 25 @2i,2 -r @kw,1 27 @b,3 -1i @2,1 26 1g @9,1 @b,2 29 1e d @2i,3 -7a @2,1 24 @2i,2 @sd,2 26 @b,3 -1d \
@2h,2 1f @so,3 27 d @2l,3 -1b @2,1 29 @2t,5 t @2,1 2a @8,1 -v 4 5 1h 7 8 1i @1i,1 -64 @2,1 27 1i @1v,1 -t @2,1 29 @b,3 -1m @2,1 28 @b,2 -s @1v,1 2a 7 8 \
1j @a,1 -1b @2,1 2b @9,1 -t @8,3 l @2,1 2e @8,2 1h 7 c @1e,1 -5c @1e,1 1e c @l5,1 q @5,1 1g 7 @6,2 14 @6,1 1i @b,4 1k 5 1h d @1i,3 -74 @2,1 29 1i @z,1 \
@1i,2 2c @b,3 -1o @1h,2 @b,4 2e d 8 -jrdkl -1h @6,1 1n @5,2 m -jred5 1p 1h d @17,2 -5k @17,1 1h @5,2 s -hytmo 1k @b,3 12 @6,1 1n @5,2 r @5,1 1p 1d 4 q 1e \
7 r @bj,1 -jf @g3,2 @5,2 @iu,2 18 @b,3 12 @6,1 1a r @aw,1 v @5,1 1b 1e @23p,3 -5f @21n,4 z @21n,2 7 -ednke 18 @2,1 27 q 1e d r 1f @v,1 -4x @2,1 27 @s,1 \
-y @8,3 @mn,2 29 @8,2 d @16,2 11 @6,1 1d @5,2 w @c4,1 1f 1e @22y,3 -5o @dy,4 10 @5,1 1b d @19,1 15 @2,1 2e 4 q 1h 7 @q,2 -4t @v,4 v @v,2 7 -g68av 1a @2,1 \
2c 1h @20,2 -4i @2,1 2b -g69ou 2v q 1h @1l,3 -3f @l,1 1i @i,1 w d @3,1 2s -hyufb 2j 1h @1c,2 -4q @l,1 2i @2,1 30 2 1d t 5 1e u 8 1f @13w,2 -it @9p,2 @5,2 \
11 @5,2 1f @13w,2 @9t,2 @vm,2 12 8 1f x @d,1 -1e @v3,2 @5,2 @k,2 14 1f x @g,1 -1t @2,1 14 @k,2 u @a4,3 @cx,2 28 @a4,2 -q @89,2 @b,3 -1l @6d,1 2a @af,4 2c \
1e u @a4,3 -7k @2,1 27 @a4,4 29 @b,3 -1e @6e,1 28 @b,2 -t @2,1 2a u c 1g @a,1 -1g @2,1 2c @6q,1 -v @8,3 u @2,1 2e @8,2 5 1e @2f,3 13 @1k,1 -6r @2a,2 @5,2 \
@cr,2 15 @b,2 @1o,1 -1u @xc,2 @15y,2 8 1f 16 @d,1 -1g @24,1 16 16 @3,1 12 @5,2 @b,2 @g,1 -1v @2,1 @4,2 14 12 8 1g @d,1 -1n @2,1 2b @2z,4 2e @b,5 2e 1g \
@9d,1 -q @2,1 2g 1e 12 c 1f @22,1 -7x @2,1 2a @2o,4 2c @b,3 @2n,3 1f @2g,1 -t @2,1 2f 12 @2r,3 -1n @2,1 2g @2z,3 -jrf5o w @5,1 1o t 5 1h u @b7,3 -7b \
@1h,2 @b6,2 8 1i @6,1 p @2,1 2f @1m,1 -r u @b7,2 v @6,1 1r @5,2 o @5,1 1u 1h u @aw,2 -5v @12,1 1m @5,2 t @b1,2 u -hyt1c 11 -jrf5s 2l 5 1h 12 @p,2 -6a \
@u,4 q @u,2 12 8 -ljzp1 t @6,1 1x -ljzp5 p @k,2 @24,2 -48 @x,1 1s @5,2 v @5,1 1v 12 @10,1 z @2,1 2v 1d t q 1e u r 1f @92,1 -js @mr,2 @94,1 @b3,3 @6,1 y \
@2,1 2d @8,2 u @9i,2 z @6,1 1h @5,2 y @5,1 1k 1e @p1,3 -5z @ay,1 1d s -g69oq 12 @5,1 1f u @9n,1 14 @2,1 2k q 1e 12 @13,3 -5i @2,1 2f @1b,3 -hyuf7 11 @5,1 \
1j 12 @6,2 x @6,1 1m @b,3 -hyv0n 1p @q,2 @13,2 -6c @13,1 1g @5,2 16 -g6aa6 @n,2 @16,1 13 @2,1 2t t q 1h u @bd,1 -5y @bd,1 2l @2,1 2x 1h @1o,2 -28 @2,1 2q \
@2,1 36 q 1h 12 @d,1 -3w @2,1 2u @2,1 34 1h -hyvta -2c @2,1 6i"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block077
