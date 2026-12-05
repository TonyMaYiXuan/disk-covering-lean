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

/-! Deterministic central-range partition subtree with 3332 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block043
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), (1 / 8), (267857142857 / 500000000000)], ![(3131 / 3200), (3 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨10158, String.intercalate " " [
  "1i 0 4nb 4xs 1 5 w 2 76epz5rz cre66i9s 0 93z 9vk 1 9 1s 2 vj5iyvt 1lf9rta8 0 pz sg 1 h 3k 2 1du3gt55 2jvmu3nk 0 1099 13i8 2 73bz3gf7 @o,2 zvz @6,2 \
74vcjb3l @6,1 1 j 3k 1 11 74 1 13 74 2 71slnlqt @i,2 iel jr4 0 10mj 13i8 0 7ed 7wg 1 x 74 1 z 74 2 p2l2sft 19xtf1ts 2 3oa3va8r 6dp3394w 2 q5chhih @6,2 \
1sziur43 36ujjmkg 2 wvlsc85 @1r,1 2 7fmym9u9 @x,1 2 7e3l6f5v @3,2 7h6c24in @1f,2 b 1s 1 l 3k 1 15 74 1 17 74 1 n 3k 1 19 74 1 1b 74 2 6vn3w71b @r,2 \
7bsj0n5b @3,2 qoq6u1t @19,1 0 21sz 270g 0 2269 270g 2 xjtx0wb @1c,2 3qz0e0xf @1o,1 0 1w9 1z4 0 irv jr4 0 11d3 @2c,2 11qd @3,2 j55 @9,2 123n @6,2 12gx \
@3,2 22jj @x,2 ezd fsw 0 23a3 @6,2 1 2 3 4 5 6 7 8 -qxcm3 sh -qxd0d 1e 8 -spyqj -t @5,2 7 @6,2 -m 9 @7,1 1f @2,1 p @8,2 -1k @8,2 1g -spz4t p a 6 7 b \
-qxden -1a @2,1 p @5,2 -4 @2,1 q 7 9 @4,1 4 @b,2 @5,2 @b,3 6 7 c -qxdsw -1c -qxe02 p @5,2 -4 @5,2 @b,3 6 @b,6 q 5 6 d @1m,2 -5s b @1u,6 -1j @8,3 @1u,2 \
@h,3 -1c 9 @7,1 @23,3 8 9 @2c,2 @2,1 o @b,2 s @2e,4 d @29,2 -19 @2e,6 p d @2e,3 e @2a,2 @2,1 b 9 f @4,1 -f @6,2 f -spzj3 e g -spzj2 b -qxdlr r 6 d @2a,2 \
-2d @2f,4 -3 @5,2 @b,3 5 @2l,2 @2q,5 4 5 h @4l,3 -5f i @2a,3 q 8 i @9,1 -1l @2a,2 @b,2 @2a,3 7 8 j @2v,2 @2,1 p j @c,2 k @o,2 @2,1 a @e,3 -1x -uikuz q j \
l @r,3 a @5,2 f @2,1 b a h 7 i @2k,1 -1k k @2v,2 @2m,1 b i l @6,1 -g @6,2 l @3,1 f @2v,3 -spzq7 q 7 j k @a,1 -w @a,5 k @6,2 -b @6,1 r @5,2 -g @5,2 j l \
@7,2 -17 @c,7 @b,3 -c @b,7 h @6i,3 @43,2 @3s,6 7 c -spzxc 5 j @7,2 @2,1 r c j @9,1 -v @2,1 q @b,2 0 -sq04i r 5 h d @43,3 -6r @3r,2 @43,3 e @44,2 @3a,2 \
@e,3 -1w @e,3 @3k,2 @3r,2 b @5,2 @j,2 b d @49,3 -1o e @4a,1 p @2,1 a j @e,2 @4t,2 a e m -spz4s f -spzbx s @5,2 -h @5,1 r 8 j @l,1 -2o f @q,5 f @g,2 j \
@g,2 @l,4 s @b,3 -d @w,7 a h d i e @4r,1 -2a @3t,2 a @7w,2 @82,3 @44,8 i @5j,3 -16 @c,6 q @b,3 @5e,8 d j @10,3 -x @j,2 @d,5 @b,3 @o,5 -h @5,1 s j @10,3 \
@62,8 @b,3 @62,9 d @5r,2 -2d i @5p,2 @65,3 i @66,1 @5r,2 r @b,2 @5r,2 q d @63,3 -m @c,2 j @a,1 @63,3 @b,3 -w @b,7 n 3 4 o 6 7 b -p4s9x -6a k @3,1 q @2,1 \
b b l @4,1 -f @6,2 @5,2 f -qxeed b 7 9 @i,2 -7 @7,2 k p -qxeeb g -p4sh1 q @5,2 -f -qxelh q 9 l @7,2 -16 @c,7 @b,3 -a @6,2 @b,5 6 7 q -p4svb -2h -p4t9l p \
@5,2 -2 @5,1 o @b,3 7 9 @c,2 @2,1 s q 9 @9,1 -v -qxezr s @b,2 @k,2 r o 6 d b e @23,1 -3q @23,2 e @1b,2 f @1r,1 p @5,2 -e @1g,2 b f @7,2 -15 @c,5 @28,2 \
@b,3 -b @23,7 d 9 @10,3 -x @d,4 @10,2 p @b,3 @2r,8 9 @1b,4 @c,7 @1b,5 r @3e,6 d @3e,3 b @33,3 r q b @9,1 -t @33,1 r @b,2 @33,3 d q 9 @a,1 -l @c,2 @3f,2 \
-1 -qxfe1 r @b,3 -u @b,3 @9,1 -2 @2,1 s 4 o h 7 i @5p,3 -3a @1z,7 @b,3 @2m,8 i @60,4 @c,7 @60,b 7 j @10,3 -w @1b,c @3a,3 -g @5,2 j @10,3 -17 @n,6 r @b,3 \
@3x,5 @n,3 h 7 q i @30,1 -2h @32,2 i @3p,2 @32,2 @b,3 @73,2 r i @9,1 @3o,2 s 7 q j @40,3 s j @3p,4 @b,3 -w @b,4 @n,3 o @e9,4 @1l,2 -3w @2o,7 @6l,a r i \
@6a,3 @2o,2 @2d,6 @6l,8 @b,3 d j @7w,5 @d,6 @b,3 @o,4 -sq0ir @b,2 s j @10,3 -18 @c,7 f @6,2 @n,6 -sq0px r h d @3o,3 -2i @31,2 @3o,5 @b,3 @3c,3 @b,4 r d \
@3z,8 @n,4 @b,2 -x @b,5 f @3,1 t @2,1 b 3 4 r 6 7 b k -p4tnx -6w @2,1 b k s -p4tnv g -p4u25 p @5,2 -e @5,2 b l @7,2 -15 @c,4 -d @5,2 @b,3 -9 @n,6 q 7 9 \
@10,3 -w @10,7 @b,3 @o,2 q @b,5 9 @10,3 -16 @c,7 @1b,5 @b,6 6 7 t -p4ugf -2l b -nc8q9 p @2,1 s t b @9,1 -u @2,1 s @b,2 -3 -p4uup s 7 t 9 @a,1 -k @c,2 9 \
@a,1 @c,2 t @b,3 -v @2,1 t @b,4 s r @fk,4 @1i,2 -3t @39,7 @b,3 @39,8 b f @2l,a @b,3 @n,8 d 9 @10,3 -x @o,6 q @b,3 -a @b,7 9 @10,3 -17 @c,7 @b,3 @n,4 \
-qxfsb @b,3 6 d @3o,3 -2l @2,1 r b @2z,1 -2 @31,2 @3z,7 @3n,4 d @3o,3 -l @3z,c @b,3 @y,2 t 4 r @ft,4 @1r,2 -3c @3d,7 @6l,a q i @6a,3 @2p,5 -f @5,1 r @b,3 \
@2p,8 7 j k @8,2 @40,2 r @5,2 @o,2 q @b,3 -9 -qxg6l @b,3 -g @5,2 j l @7,2 -18 @n,5 @c,2 @b,3 -a @n,7 h 7 t i @30,1 -2m @32,2 i @40,5 @b,2 @7c,3 @b,2 \
@3o,3 7 t j @40,3 t j @3p,4 @b,3 -w l @c,2 -qxgkv b @e,2 -e l @3,1 u @2,1 b r @fz,4 @37,2 -4a @37,7 e @27,3 @2i,6 q i f @7,2 @45,2 @c,6 @b,3 @2u,5 @35,3 \
d j @10,3 -y @d,7 @1b,4 @3i,6 s j @10,3 -18 @3u,7 @1b,b h d @3u,3 -2n @3u,4 @3i,4 @b,2 -w f @3i,3 c @e,2 -f f @f,2 @2,1 c d t j e @g,1 -x @g,2 e @3,1 h \
@5,2 j e @44,2 @j,2 @5,2 h -qxgz5 c t j f @g,1 -18 @i,2 @5,2 @n,4 @16,2 -e @i,2 f @3,1 @n,3 2 3 u 5 6 v @160,2 -fy b -spz4t @18j,3 8 b @18s,2 @160,2 @b,2 \
@11i,2 o v @18m,3 -1d @11v,2 @18m,3 w @129,5 @e,2 @129,3 9 x @r,3 b @5,2 @129,3 a 6 v @191,2 -1j w @192,2 @18p,2 b x @18v,4 x @160,5 -qxdlr q v 9 w @a,1 \
-y @a,4 r w @zb,4 @109,3 -f @5,2 9 x @7,2 -15 @zn,7 @b,3 @n,8 6 v @15v,2 -2c @160,7 @b,3 4 9 @160,3 q c 9 @9,1 -u @160,2 @b,2 0 @10m,2 5 6 y @43,3 -6n \
@43,5 z @3r,5 b -srdaz -1v @2,1 o b 10 @a,1 t @c,2 @5,2 @3r,2 a y @49,3 -1o -uikuz o 9 @u,2 @i,3 z @14w,2 e @15c,4 -g @5,2 8 9 @13,1 -2n 10 @o,2 @2,1 b 9 \
10 @g,2 i @l,7 @b,3 -c @168,7 a 6 y b z @4o,1 -2b @4o,5 z @41,3 @54,2 @41,5 b 10 @4o,3 @i,2 @c,5 @b,3 @4o,8 y 9 @10,3 -y @5c,7 @1b,4 @b,7 9 @10,3 @178,7 \
r @1b,5 @b,6 6 y @5z,3 b @5o,5 b @5o,4 @b,2 @5o,2 q y c 9 @a,1 -n @60,4 1 @169,2 @b,3 @6b,4 @9,1 @b,3 u 5 h v @1by,3 -6c @4s,2 i @a1,2 @5g,3 w @1bd,4 \
@4k,5 r 8 i @l,1 -2n x @5g,4 i x @1bd,4 q @5g,5 @b,3 @5g,5 @b,3 v 8 j w @t,1 -2h @v,2 @5,2 @1d5,2 b j @1l,3 @1cd,5 @p,3 w m -uil98 @10,4 @5,1 @6g,3 8 j \
@1u,2 -2q @u,2 x 11 -uikuy e -uil23 s @5,2 -h @5,2 j x @p,2 -9 @p,2 @u,5 @b,3 -d -uilgd @b,4 @5,2 a h v i @c1,3 -2b @6q,7 @b,3 @1ca,8 i @c1,3 @1ca,8 \
@cc,5 s @n,5 v j @10,3 @7o,5 @d,3 @dn,5 @z,6 j @1b,5 @10,6 @b,3 -d @b,7 h v c i @1dm,2 @1dd,6 r @b,3 @1d1,3 i @1d1,4 v @1dd,3 @7r,2 @1do,e @7r,2 r 5 h y \
8 i z @55,1 -6w @1ie,2 @5,2 @66,3 i @d7,3 @66,8 @b,3 @1ij,4 @66,5 i @dg,2 -2p @u,2 @5,2 e @63,2 a @63,2 i @dd,3 -8 @6x,4 @do,5 @63,2 @12,5 @63,2 y 8 j z \
@w,2 -2j @74,7 @b,3 -e @7f,8 z @w,2 -8 @74,6 r @b,3 @7f,8 8 j 10 @v,2 -2q @10,4 -i @5,2 @b,3 -d @b,6 t j @2c,3 -9 @10,7 @2n,4 @8q,9 y i @es,3 @8q,2 @74,5 \
s @b,3 @6s,8 i @es,3 @7f,8 @b,3 @n,8 y j @10,3 -z @d,7 z g -uilni @o,4 @5,1 @b,2 @2o,3 @7,2 -18 @c,6 @1b,3 @n,2 -uilun t @b,3 @5,1 s h y @8q,5 q @8f,2 \
@7s,3 @8q,8 @fu,3 y @8q,5 q @8f,5 @8q,9 10 @c,2 @2,1 c n 3 u o 6 v b w @1a6,2 -6o @1ip,7 @b,3 @1fg,8 b x @1ip,a @b,3 @1k0,5 @y,2 @qf,4 @8,2 -y @o,6 r \
@b,3 @1ko,7 r 9 @10,3 @1he,7 r @b,3 -c @1k0,8 v @1js,3 @1g3,3 @1js,2 @1jg,4 b @1jg,4 @b,5 v @1js,3 -m @1ni,3 @1cg,4 @b,3 @1nt,4 @b,4 o @of,4 @1l,2 -3s \
@3c,7 @b,3 @2o,8 b 10 @2o,4 @2d,6 @b,3 @n,8 y 9 @10,3 -z @o,6 r @b,3 @3c,7 @oi,3 @1he,7 @c,3 10 @1fy,2 @n,4 @5,1 @b,3 6 y @3o,3 @3z,4 @3c,5 @3z,6 @b,4 y \
@3z,5 @1nr,3 -1 z @1g4,2 @1fs,2 @e,3 -16 10 @f,2 @2,1 c 9 10 @d,1 -c @2,1 c @5,2 @1ge,2 c u o @l6,4 @29,2 -3q @70,c @1jf,6 i @6p,3 @31,8 x @31,a v j w \
@8,2 @8b,2 @1js,5 r @b,3 -b -sq0px s @5,2 -h @5,2 j @10,3 -18 @c,4 @1k4,3 @b,3 @n,8 h v @1kf,f x @c,2 @2,1 b @e,2 -c x @43,3 c v q j w @e,1 -z @42,2 @5,2 \
g @5,2 j w @47,3 b @5,2 h @o,2 q j @13,2 -19 @i,2 x -sq147 g @2,1 c j @16,2 @4u,3 @5,2 g @5,2 o @h9,4 @2f,2 -4a @1na,7 @b,3 -c @31,2 @36,4 @h9,3 @7,2 -17 \
@c,7 @7u,4 @3i,7 y j @10,3 -z @46,7 @b,3 @4t,9 @10,3 @4t,7 @1b,4 -d @6,1 t @4t,6 y q i z @4u,3 c @5,2 @40,3 i @8m,2 -d @38,2 @5,2 @3d,3 q i @8p,2 -17 \
@53,2 10 @40,4 i @8u,7 @n,3 y q j z @h,1 -z @2,1 b @5,2 h @5,2 j @16,2 @o,3 z -sq1ih h @2,1 c q j @16,2 -19 @16,2 @1b,5 j 10 @g,1 -c @i,2 @5,2 g 12 \
-sq1ig c -sq1pl f 3 u r @ik,4 @1ep,2 -7d @1lw,7 @b,3 @1lj,8 b x @1mu,9 q @b,3 -b @b,7 v 9 @10,3 @1mu,4 @1iu,3 r w @6,2 @o,2 @1e2,6 9 x @1g0,4 @1gn,6 @b,3 \
@1ep,7 q 6 v @1mu,5 @1mj,5 @1mu,6 t @b,4 t v @1mj,3 -m @1mj,7 t 9 x @1ji,3 c @5,2 g @5,2 9 x @1eu,4 @5,2 h @5,2 r @iw,4 @30,2 -47 @1mi,7 z @30,4 @2o,6 b \
10 @7,2 @4b,2 @1mh,5 r @b,3 -b @2v,2 @n,3 @5,2 y 9 @10,3 @1j0,2 @d,6 @b,3 @3o,2 @4m,4 @4b,3 @10,3 -17 @1ip,7 @1b,5 @b,5 s 6 y @40,3 -2m z @3p,2 @3a,2 \
@43,2 -f z @1ip,4 t b 10 @d,1 -16 @f,2 @5,2 @3u,3 b 10 @3u,4 @5,2 g @2,1 d y t 9 @13,2 -z @j,2 z -qxgkv g @1ip,2 9 @16,2 @o,2 d @5,2 @o,2 c t 9 10 @g,1 \
-17 @i,2 @5,2 @n,2 d 9 @1b,6 @1jc,4 u r @jq,4 @2s,2 -3t @38,7 @b,3 @1qd,8 i @86,4 @n,7 @b,3 @3v,7 @jq,4 @1o6,a @9h,4 @4e,2 @1o6,6 @10,3 -19 @c,7 @1b,5 \
@b,6 h v t i w @1o7,3 c w @1mq,4 i w @5a,2 @41,2 @5,2 @8j,3 t i x @1nd,4 @5,2 @n,4 @96,6 @41,4 v t j @16,2 -y @j,2 @1b,5 j w @h,1 @1o1,3 @5,2 @1oo,5 \
@1b,a j @16,2 @n,3 @5,2 i @5,2 r @k8,4 @2x,2 -4d @1rv,7 @ah,4 @4b,7 i @8v,3 @1s6,2 @3p,6 @96,9 13 -qxg6k r -qxgdp e y j @13,3 -1d @r,7 @1e,5 @b,4 @r,2 s \
@r,2 j @16,3 -1n @a,5 s 14 @9,1 -u @2,1 e @b,2 e @b,2 10 s 15 @a,1 -p @c,7 @b,3 -u -sq1wr @b,6 h y t i @9y,2 -31 @3z,2 @5,2 @5f,4 z @44,4 @5,2 @4r,4 i \
@9y,2 @4r,3 @5,2 h 16 -qxgku c -qxgrz e i @a1,2 -r 17 -qxgz4 c -qxh69 e @8,2 3 @8,5 y t j @1f,2 -1d @1k,5 @x,5 j @1i,2 -r @1n,5 @u,4 f t j 10 @m,2 -1o \
@m,2 @5,2 -2 @5,2 @b,3 3 @6,1 f @b,5 j 10 @v,2 -s @1p,2 @5,2 -1 @22,3 @6,2 3 @b,4 -2 @1b,2 1 2 18 4 5 19 7 8 1a -uikuz -fw k @30x,2 @1dj,2 1a @31b,2 \
@2xp,2 b k @2wn,b 1a l @1d8,3 a @5,2 @2ws,2 a 1a l @1e7,a @b,3 @1kd,2 @1e7,5 r 7 8 1b @1o,2 -2g @v,2 @5,2 g @5,2 1b @1o,3 @10,2 @p,6 k @6,2 -b @1bi,4 -i \
@5,2 8 1b @1u,2 -2r @1z,3 @1ci,2 f @1dy,7 1b l @1ld,8 @u,2 @b,3 @1cn,2 t @15,5 a 19 7 1a @33e,3 @1cn,5 @1ap,2 r @33p,b 1a @33p,8 @n,2 s @33p,5 @1ca,5 r 7 \
1b @10,3 -w @o,7 @b,3 @o,7 @2o,3 @7,2 @1cn,4 @5,1 -i @1b,5 @1y,2 @1cy,3 @b,3 19 7 c 1a @1ld,4 1a @1kq,5 @b,2 -x @b,6 s 7 c 1b @2z1,4 1b @c,4 @b,3 -y @2,1 \
s @b,5 5 19 d 8 1a @1l6,2 -71 @1ke,2 @5,2 @76,4 @34h,3 @66,4 @7u,4 e @1rj,4 @1ja,6 8 1a @s,2 @1rj,2 a f @66,a 1a f @1rj,9 r @b,3 -c @1it,7 d 8 1b @1mc,3 \
-2i @1ju,7 @b,3 @1k5,7 s 1b @26,3 @1lg,7 s @b,3 @7i,8 8 1b @2c,3 -2s @10,7 @b,3 @1b,2 t @1b,6 @2c,3 @1b,8 @b,3 @1b,7 t a 19 d 1a @365,3 -2c @8i,7 @37r,5 \
@7i,6 1a @27a,3 @7i,5 @c,3 @36g,5 @b,6 d 1b @10,3 @1u6,2 @1kt,6 e @6,2 @o,4 @1kt,4 1b f @1lg,7 -i @1la,2 @b,3 @1lg,5 @b,3 19 d @8i,3 -2e @8i,7 @8t,b d \
@8i,3 @1lg,2 @8i,6 @8t,4 -uim1s @b,6 4 5 1c 7 8 1d k @4y,2 -6j @5e,7 @b,3 -c @b,7 1d @f1,3 @5e,5 @53,3 @b,3 @81,5 @b,3 8 1d @f7,3 -2u @80,7 @b,3 @6p,5 -j \
@5,2 1d @f7,3 @1b,8 @fi,a t 7 8 1e @2c,3 @1us,2 @11,6 k 11 -wb6ze @1c,4 @5,1 @b,3 1e @2n,5 @11,6 @b,3 @1c,8 8 1e @2c,3 -2w @10,7 l @1b,3 -wb76j u @b,3 \
@5,1 t 1e @2n,5 @10,3 -j @5,1 u @2n,8 @b,3 a 1c 7 1d k @6y,2 -2d @1t1,2 @fw,5 @b,3 -b @7w,2 @7e,5 1d l @7,2 -19 @c,7 @b,3 -c @b,7 7 1e @10,3 -x @8e,4 -j \
@5,2 @b,3 @o,2 @8p,6 1e @10,3 -1a @c,7 @1b,5 @y,5 u 1c 7 c 1d @8e,1 -2f @8p,2 1d @8p,5 @b,2 -z @8p,2 @b,2 @1ug,2 s 7 c 1e @a,1 -n @2,1 t 1e @n,2 -uim8y t \
@b,3 -10 @n,2 1e @9,1 1 @b,2 5 1c d 8 1d @fp,3 -7b @g0,e @5d,1 @b,3 1d @g0,8 @6d,3 @g0,a @9b,3 @fp,3 -2v @fp,7 f @7z,8 @6t,2 1d @g0,5 @6d,5 t @g0,b d 8 \
1e e @w,2 -2k @11,6 @2n,3 @80,3 @1c,6 1e @2n,5 @7p,6 @2n,7 -wb7do @b,3 8 1e @2c,3 -2x @90,7 @b,3 -e @b,6 u 1e @2n,7 @10,1 @2c,3 f @6,2 @1b,2 u @5,2 -k \
-wb7kt @9b,3 d 1d @h1,3 -2c @7d,6 @hc,5 @7o,7 1d @h1,3 @80,8 @b,3 @80,8 d 1e @10,3 -z @8,2 @d,5 @b,3 @i0,8 1e @1b,e @n,2 @y,6 1c d c 1d @8b,1 -2f @90,5 \
@8d,1 @9b,3 @9,1 @9b,4 f @c,3 b f @3,1 h @5,2 d @96,3 @ii,3 @96,5 @9h,7 @o,2 @c,2 c @s,2 n 18 4 o @vr,4 @1v6,2 -6i @1vn,7 k @3ef,4 @1pu,4 @5,2 1a @3iq,3 \
@3f2,7 r l @n,8 @1pu,2 @vr,3 @8,2 -x @1qu,7 @1b,4 @b,7 1b @10,3 -19 @c,7 @1b,4 @b,7 19 7 q 1a @1vy,4 1a @1vy,5 @b,2 @3fq,3 @b,3 l @3fq,4 7 q 1b @f,2 k \
-sq147 t @1qh,2 1b @1qg,2 k @i,4 q 1b l @1qe,3 b @5,2 @1r1,2 c 1b @10,2 @1wc,3 l -sq1ih i @2,1 b o @ri,4 @26,2 -4d @3io,7 @b,3 @2m,5 @b,3 1a @3jb,3 \
@1ue,5 @2y,3 @3jm,4 @b,7 @ri,3 @20i,3 @d,6 t @b,3 @1wd,2 @1v2,3 -i @5,2 1b @10,3 @4k,8 @1b,a @ri,3 @49,3 -2j e @4a,2 @3f,2 1a e @1ub,4 @5,2 @1zm,2 b q 1a \
f @1zm,2 @3s,2 f @1uy,4 1a @249,2 @n,3 @5,2 @1uy,2 b d q 1b e @h,1 -y @o,2 @5,2 @o,3 1b @1b,3 @1uz,2 e @1vm,5 1b @16,2 -1a @1b,7 1b f @g,1 -b @16,2 @5,2 \
@58,3 4 o @nf,4 @2v,2 -3s @30,7 @8i,b 1d @87,3 -1a @4a,7 @8i,a @nf,4 @59,4 @o,6 @1b,5 @b,6 1e @10,3 -1b @c,6 u l p -uimn7 @5w,2 u @5,2 -j @5,2 1c 7 q 1d \
@91,2 -2k @39,2 @5,2 i @5,2 1d k @1z0,3 b @5,2 @3e,2 c q 1d @94,2 -1b @41,2 @99,5 1d @94,2 @n,3 @99,4 c 7 q 1e @16,2 @5c,2 @1b,5 c 1e @1b,7 j @5,2 q 1e \
@1b,4 @ak,3 @1y,3 1e @16,2 @5c,3 @5,2 @n,3 o @jf,4 @38,2 -4j @99,i 1d @8y,3 @5b,8 @b,3 @40,5 @b,3 @jf,3 @5b,6 @d,4 e @4o,7 -i -uimud @m3,3 @7,2 -1c @50,5 \
@c,2 @b,3 -c @6,2 @b,5 1c d q 1d @97,2 @5b,3 @5,2 @40,3 1d @97,2 @40,3 @5,2 @5b,5 @97,2 @40,3 @5,2 @n,4 @97,2 @n,3 @9c,4 c d q 1e @16,2 @269,2 @an,3 \
@4o,4 @16,2 @4o,3 @5,2 @5b,5 @16,2 -1c @an,4 i -uin8n b 1e @an,4 c @1b,5 18 4 r @kh,4 @1pa,2 -76 @1we,7 @b,3 @1wp,2 @1qb,5 r 1a @3ne,3 @1ve,7 @3np,6 @b,5 \
@kh,4 @1wp,4 @d,6 @1b,8 -h @5,2 1b @10,3 -1a @n,7 @1b,8 @n,2 t 19 7 t 1a -qxgkv -2o k @3,1 @3kk,3 1a k @1vz,3 b k @1uo,4 t 1a l @g,1 -19 @i,2 @5,2 @1r7,3 \
1a @3on,2 @1r7,3 l @n,4 7 t 1b @16,2 @3la,2 b @5,2 j @5,2 1b @16,2 @o,3 @5,2 j @2,1 b t 1b @16,2 -1a @1b,4 i @5,2 1b @16,2 @1b,8 r @l5,4 @2u,2 -4g @1wm,7 \
@b,3 @1zz,8 1a @3oh,3 @58,8 @3os,5 @3x,6 @l5,3 @58,7 @4x,3 @3q3,5 s s -sq1wr @1b,3 1b @10,3 @58,4 @c,4 f @6,2 @1y,2 t @5,2 @58,4 d t 1a @3p5,2 -2p @3pa,4 \
@3d,3 1a e @3d,4 @5,2 @5b,5 @3p5,2 @40,3 @5,2 @n,4 @3p5,2 @3pa,5 @n,3 d t 1b @16,2 @21x,3 @1b,5 1b @1b,b 1b @1b,a 1b @1b,9 d 4 r @l8,4 @3e,2 -3v @33,3 \
@41,4 k @39,2 @41,2 @3e,3 -i @5,2 1d @8y,3 -1b @3q,7 l @41,8 -sq2b1 @l8,4 @8,2 -y @8,2 @10,3 @5,2 @1b,4 @b,4 @o,3 1e @10,3 -1c @c,7 @1b,4 @6,1 u @y,4 \
@l8,3 t 1d @97,2 -2q @39,2 @5,2 @3e,3 1d @9c,9 c @2o,3 @g,1 -1c @9c,4 @9z,2 @l8,3 @9c,6 @n,3 7 t 1e @16,2 @5c,3 k -sq2pb j @2,1 @l8,3 @1b,a 1e @16,2 -1d \
@i,2 l @n,5 @16,2 -d @1b,5 -sq33l c r @l8,4 @2x,2 -4o @4d,7 @b,3 @3d,2 @b,6 1d @91,3 -1b @c,7 @9c,4 @4y,6 @14n,4 @8,2 -z @4d,7 @1b,8 @b,3 1e @10,3 @5b,2 \
@n,5 @1b,6 @5b,7 d t 1d @97,2 @5b,3 @5,2 @3d,3 1d @9c,7 @5b,5 @97,2 @5b,3 f @40,4 1d @9c,7 @n,3 d t 1e e @h,1 -z @j,2 @5,2 @4o,4 @16,2 @4o,3 e @4m,1 \
@4o,3 t 1e @16,2 @5b,3 @1b,5 1e f @g,1 -d @i,2 @5,2 k @5,2 2 18 u 5 19 v 8 1a w @1dx,2 -h9 @1od,7 @b,3 @3fi,8 1a @3p2,3 @3fi,8 @b,3 @3gt,9 1a @3p8,3 -2r \
@1b,7 @b,3 @1b,9 @3p8,3 @1go,8 @3pj,8 @b,3 v 8 1b @2c,3 @3jg,5 @2n,8 @1wp,7 @2c,3 @1oo,8 @2n,8 @b,3 8 1b @2c,3 @1rb,2 @10,5 t x @1fd,3 @1gz,4 @b,3 1b \
@2n,g @1y0,8 v 1a @3qk,3 @1y0,2 @1x2,6 w @1wp,7 @1oz,2 @40,3 @3i5,a @b,3 @1ep,8 v 1b @10,3 @1fd,2 @d,6 @b,3 @o,8 1b @10,3 @1pz,2 @c,6 @1b,b 19 v @1y0,8 \
@3it,4 @1y0,7 @b,2 s v c 1b -uim1s -o @1xp,4 1 w @3j5,4 @e,3 -1a @e,3 x @r,3 b x @1g3,4 5 19 y 8 1a @3q2,3 -7h @7y,7 @3qd,5 @6x,6 1a @3qd,a s @3qd,5 \
@1ox,7 1a @3q2,3 -2t @279,7 @b,3 @6x,8 @n,2 @1b,a @3qd,5 @268,6 y 8 1b z @w,2 -2l @11,7 @b,3 @1nm,2 @b,4 @5,2 1b @2n,5 @2c,6 @b,3 -e @1nm,3 @1qk,4 8 1b \
10 @v,2 -2u @1px,6 t @b,3 @1ox,7 t @n,2 @v,2 -7 @1b,7 10 @1os,2 @1b,2 @1p8,6 a 19 y 1a @3re,3 -2b @1xa,4 @25y,3 @3rp,4 @7m,7 1a @3rp,4 @n,6 t @b,3 -e \
@n,7 y 1b @10,3 @9k,8 @1b,b 1b @10,3 @9k,8 @3t0,8 @b,2 u 19 y @99,3 @1ox,2 @99,3 2 z @8x,3 b c 1a @c,1 -18 @e,3 @3se,2 @8x,2 c 10 @8v,1 g @8x,2 y @9f,3 \
@1pi,2 r 1b z @b,1 2 @d,2 @5,2 @9f,3 c 1b 10 @9x,3 c @2,1 g @8,2 @k,4 @12,4 c u 5 1c v 8 1d w @5m,2 -73 @24a,7 @b,3 @1wa,8 1d @gx,e @7d,7 u 8 1d @gm,3 \
-2w @10,7 @gx,4 @1b,8 @gx,5 @8d,6 x @1wa,4 @7d,6 v 8 1e @2c,3 -2m @8e,4 -k @5,2 @b,3 @1xm,9 w @w,2 @1c,4 @1ym,2 @1xb,2 @b,3 -e @6,2 @b,5 8 1e @2c,3 -2y \
@1b,7 @2n,5 @1b,7 @2c,3 -7 @v,1 @1zx,4 @10,2 @b,3 @1b,2 v @1yx,4 v a 1c v 1d @hy,3 -2d @i9,c @1wz,6 1d @hy,3 @1xm,8 @i9,5 @n,6 v 1e @jk,8 @d,3 @1b,7 \
-wb7ry @b,3 1e @10,3 -1b @10,7 x @i,2 @n,8 1c v @1yx,7 w @1xt,4 @5,2 @94,4 @h,2 -1b @h,3 @iv,2 @91,3 @j0,5 v @1ys,3 @1zl,3 1e @u,2 @i,3 @z,4 c @h,3 -1c \
@291,3 @u,2 @1g,3 @jz,6 1c y 8 1d @h1,3 -7s @8d,7 @hc,5 @6c,6 1d z @61,3 @8d,7 @b,3 @7c,9 1d @h1,3 @269,8 @hc,a u @n,2 @8n,3 @10,7 @hc,4 @b,7 y 8 1e \
@2c,3 -2o @11,7 @b,3 -f @6,1 v @2n,5 1e @2n,4 @11,7 @2n,c 1e @2c,3 -2z @1b,7 @b,3 @1b,7 v @n,2 @1b,a @2n,b a 1c y 1d @id,3 @28w,7 @io,6 @9z,7 @id,3 @9z,2 \
@c,6 10 @8j,2 @jz,2 @8o,6 y 1e z @8,2 -10 @8,1 v @5,2 -k @5,2 @b,3 -e -wb7z3 @o,4 @5,1 @2o,3 @7,2 -1b @c,6 @1b,5 @i,2 @y,3 @5,2 1c y @9z,7 @j3,b @h,2 -1a \
@j5,2 r @j5,2 1d @iy,2 -a @93,2 @5,2 @k,3 y @28u,7 @12,4 c @12,6 1e @10,2 @a3,2 c -wb868 h @8,2 @k,4 @12,5 n 18 u o @yf,4 @1t2,2 -6v @3zz,7 @b,3 @3zz,5 \
@b,3 1a @43t,3 @23m,5 @c,3 @45f,4 @1vb,7 @yf,3 @8,2 @40m,2 @1v1,6 @1b,5 @3zz,5 @yf,3 @1vo,a @1b,5 @b,5 u 19 v q 1a w @1ud,3 c @5,2 @24d,4 @44m,4 c w \
@23p,5 1a @44h,2 @28x,3 @5,2 @n,2 c 1a x @1ud,4 @5,2 @n,3 v q 1b @16,2 @1ud,3 @1b,4 c 1b @16,2 @o,2 @1b,7 1b @16,2 @20z,3 @1b,5 1b @1b,4 c @1b,5 o @u6,4 \
@2x,2 -4g @4o,7 @45x,5 @4o,6 1a @44b,3 @5b,2 @44b,6 @45x,5 @4b,6 @u6,3 @5b,a z @1zo,4 @1zz,5 u 1b 10 @7,2 @5b,4 @c,4 @b,3 -d @1zo,4 @20b,2 t 19 y q 1a \
@44h,2 -2j @38,2 @5,2 @43z,3 1a @44h,2 @3d,3 @44m,6 1a @44h,2 @290,3",
  "@5,2 @5b,4 @44m,7 @n,3 y q 1b @16,2 -10 @1b,4 @29o,4 @16,2 @1z1,3 @1b,6 1b @16,2 @5b,3 @1b,5 @b,2 @n,4 @1b,5 u o @pi,4 @3w,2 -3x @9c,9 @28d,9 1d x @7,2 \
@290,2 @24p,6 @b,3 @23p,8 @pi,3 @8,2 -z @d,7 @1b,4 @b,7 1e @10,3 -1c @7,1 v @c,5 @b,3 @5c,2 @b,5 v 1c v q 1d @97,2 -2l @9c,7 1d @9c,7 @2dp,3 q 1d @9c,a 1d \
@97,2 @24c,3 @5,2 @n,2 c v q 1e @16,2 @5c,3 w -uin8n @24d,2 c 1e @1b,9 c q 1e x @g,1 -1c @i,2 @5,2 h @n,3 @1b,4 c x -uinmx i @2,1 c o @ku,4 @2x,2 -4n \
@8e,6 u @b,3 @8p,5 @3o,3 1d @91,3 -1b @n,7 @9c,8 @40,3 @ku,3 @8,2 -11 @4d,7 @b,3 -e @b,7 1e @10,3 @5b,2 @10,6 @1b,5 @n,3 -k @5b,3 y q 1d @97,2 @2ab,3 z \
@40,4 1d @an,7 @2ab,5 @97,2 @40,3 10 @40,4 @b,2 @9c,6 @40,3 y q 1e @16,2 -11 @j,2 @1b,5 1e z @h,1 -b @j,2 @5,2 @o,3 q 1e @16,2 -1d @1b,4 @n,4 10 @n,4 @5,2 \
@n,3 18 u r @lb,4 @1z4,2 -79 @24s,7 @45p,b 1a @45p,d @1zr,3 @243,4 @40o,4 f @le,3 @b,2 -1e @20i,7 @b,3 @1vu,8 1b @13,3 @1vu,6 13 -sq2b0 t -sq2i5 e @e,3 -p \
@1v9,7 19 v t 1a @45q,2 @259,3 @5,2 @24m,4 @45v,7 @259,5 @45q,2 @23y,3 @5,2 @n,4 @45v,4 d @476,4 d v t 1b @16,2 -z @1b,7 1b @1b,7 @1vx,4 1b @16,2 -1b \
@41d,4 f x -sq2pb 3 @1up,2 1b @19,2 @1vc,3 @479,4 d r @lk,4 @30,2 -4k @455,6 1f @44i,9 @k,3 -p @3y,2 @51,3 @8,2 -v @46,3 @h,2 1a 10 s 1f @b,1 -1o @u,6 f \
@b,3 -v @b,3 @o,1 @b,3 10 s 1g @a,1 -q @c,4 f @56,2 @b,3 @n,5 @b,2 f @mn,3 @1m,2 -1f @5s,4 @1u,3 -w @8,5 @h,3 -r @20m,7 1b 10 @6q,3 @t,6 1h @u,2 @2,1 f \
@1q,5 @k,3 -q @7m,6 u 19 y t 1a @46b,2 -2p @46b,5 z @45k,7 -3 @5,2 1a @46h,2 -s @46h,5 @8,2 @47j,5 f @q5,3 @p,2 -1p @46p,6 f @46p,5 e 16 -sq2pa @b,3 @n,2 \
@46p,7 @46e,3 @46p,b y t 1b @26,3 -1f @26,3 @11,1 @26,3 z @7f,3 d 1b @4ak,4 d @5,2 i @22r,3 1b 10 @o,2 -1b -sq2wf @t,4 @5,2 10 @88,5 @1o,3 -d @1j,2 17 \
-sq33k @1z,4 @x,1 3 @z,2 u r @on,4 @4j,2 -40 @5k,7 @b,3 -c @b,7 1d @c7,3 @274,7 u @b,3 @n,8 @on,3 @8,2 -10 @1b,a @27s,8 1e @10,3 -1d @7,1 v @5,2 -j @5,2 \
@1b,a @on,3 t 1d w @3d,1 -2r @3f,2 @5,2 @27s,4 @ci,4 d w @3c,1 @4d,2 d t 1d @ca,2 @274,2 d @5,2 i @n,3 @cf,3 @3w,2 x @27r,4 v t 1e @16,2 @28f,3 @1b,5 1e \
@16,2 @o,3 @5,2 @o,2 d t 1e @16,2 -1e @i,2 @5,2 @n,4 @16,2 @n,2 d @1b,5 r @on,4 @2x,2 -4r @3p,7 @b,3 @3d,8 1d @am,3 @40,2 @c,6 @b,3 -d @4b,7 @on,3 @8,2 \
-11 @d,7 @1b,5 v s -uio17 @b,3 1e @1b,7 @c,1 @1b,5 @6,1 @1b,4 @n,3 w 1c y t 1d @9j,2 @5b,3 @5,2 @5b,4 z @40,4 @5,2 @2cf,4 1d @9d,2 -1c @i,2 @5,2 @5b,2 d \
@b,2 @n,4 @5,2 @4n,3 y t 1e @16,2 -11 @1b,7 1e @1b,4 d @n,2 t 1e @13,2 -12 @13,2 @j,2 @8,2 @d,1 -1 @h,4"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block043
