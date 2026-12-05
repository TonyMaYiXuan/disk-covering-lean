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

/-! Deterministic central-range partition subtree with 3765 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block095
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), 0, (642857142857 / 1000000000000)], ![(481 / 400), (1 / 2), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11682, String.intercalate " " [
  "3l 1 1 4 2 3 4 0 9d 8w 1 1 8 2 27zewb7t 36ujjmkg 0 2ez 2gw 1 1 g 0 4nb 4xs 1 1 w 2 49tc17q3 6dp3394w 0 93z 9vk 1 1 1s 2 8dh6b0qn cre66i9s 0 pz sg 1 1 \
3k 2 22llutuh @x,1 2 uge49t5 19xtf1ts 1 3 3k 0 iel jr4 2 1qr8d615 2jvmu3nk 2 8mpey4sx @o,1 2 13lv36xt 1lf9rta8 1 3 1s 1 5 3k 1 7 3k 0 7ed 7wg 0 1w9 1z4 0 \
irv jr4 0 11qd 13i8 0 j55 @6,2 123n @6,2 12gx @3,2 11d3 13i8 1 3 w 1 5 1s 1 9 3k 1 b 3k 0 1099 @i,2 10mj @i,2 7 1s 1 d 3k 0 zvz @9,2 f 3k 0 50l 4xs 0 9uj \
9vk 0 jif jr4 0 7rn 7wg 0 137h @u,2 3z5 3y8 0 13kr @6,2 13y1 @3,2 a7t @l,2 k8z @l,2 km9 jr4 2 4m4bk155 @3r,1 2 9235cnkr @2x,2 8z0egy7z @3,2 4kky46gr @9,2 \
9ee4vgzt @6,1 1 3 g 1 5 w 1 9 1s 1 h 3k 1 j @2c,3 1s 1 l 3k 1 n 3k 1 19 74 1 1b 74 1 7 w 1 d 1s 1 p 3k 1 1d 74 1 1f 74 1 r 3k 1 1h 74 1 1j 74 1 f 1s 1 t \
3k 1 1l 74 1 1n 74 1 v 3k 1 1p 74 1 1r 74 0 2s9 2gw 0 5dv 4xs 0 al3 9vk 0 kzj jr4 0 lct @3,2 ayd @9,2 5r5 @f,2 gb e8 2 a95loijf @30,2 1zdbmqmh @66,2 \
2ir0z9yh @6l,2 algl7byh @9,2 57njpymh @39,1 1 3 8 1 5 g 1 9 w 1 h 1s 1 x 3k 1 1t 74 1 1v 74 1 z 3k 1 1x 74 1 1z 74 1 j 1s 1 11 3k 1 21 74 1 13 @3x,3 w 1 \
l 1s 1 15 3k 1 17 @43,3 1s 1 19 3k 1 1b @7u,3 g 1 d w 1 p 1s 1 1d 3k 1 1f 3k 1 r 1s 1 1h 3k 1 1j 3k 1 f w 1 t 1s 1 v 1s 0 1 2 3 4 5 6 7 8 9 a b c d e f \
-g5yz9 12z -g5zrt 15 @5,2 -h @5,2 e f -hyl3p -1 @6,1 16 @5,2 @b,2 16 g d -g60kd -1e @2,1 1v d -g61cx -r @2,1 1w c d h @j,2 -3x @o,7 @b,3 -2 -hylw9 17 \
@5,2 -i @5,2 @z,8 -q @z,2 b c i @1o,3 -32 @p,4 -j @5,1 18 @1z,4 @6,2 @5,2 -k @5,1 19 g i @10,2 -hymot 1x i @1z,3 1y c i @1o,3 -45 @o,4 @z,3 @1z,5 19 @z,7 \
@x,1 @z,5 -q -hynhd 1z j a b k d -edg11 -63 -g625h 1x d -edgtl -t @2,1 1y k d @9,1 -1m @b,5 -g62y1 1y b k i @a,1 -n @2,1 1z i @a,1 @c,2 20 @b,3 -1q @2,1 \
20 @b,4 21 a b l -edhm5 -6c -ediep 13 @5,2 e @5,1 14 b l i @7,1 1e -g63ql 22 @9,1 -x @8,3 d @8,1 23 -g64j5 -x 9 a m c d n @2r,2 -am @51,1 @4v,6 @b,3 -3 \
@3i,7 @56,3 -1d @37,1 @56,3 -p @65,4 o @j,2 -41 @5u,6 18 @b,3 -4 @46,4 @z,2 19 g d @46,3 1w @z,3 @46,1 1x m c i @1o,3 -39 @4v,6 1a n f -jr785 @1z,2 19 \
@5,2 @b,3 @56,3 @1z,2 1x i @y,1 @10,2 1z c i o @j,2 -4a @o,7 @b,3 @1z,2 1b f p @6,1 -l @2,1 y -jr80p d @12,4 o @3,1 1y @2,1 q @15,2 -1f @6b,4 m @60,3 -65 \
@2,1 1y @60,4 1z @b,3 -1n @b,3 @9,1 -s @5z,2 m @60,3 -q @60,6 22 @b,3 -1r -hyo9x @b,3 @n,2 22 a m l d @5s,1 -6f @2,1 20 @60,1 -v @8,3 e @60,1 21 @8,2 m l \
i @7,1 1c @69,3 -w @8,3 @6h,2 24 i @i,1 -w @b,1 25 8 9 q b c r @ag,3 -b9 @3i,2 @3h,2 -l @5,2 e @6,2 @9s,2 1b @5,2 -m @5,2 g r @5m,2 e @3,1 1z @3k,2 r \
@3i,1 -1h @2,1 21 c r h @m,2 -4e @12,7 h f s @13,2 @2,1 z @4k,1 c @8,3 -m @8,3 d @18,4 h @3,1 20 @18,4 -1g @18,2 b c t e f u @o,1 -3e @2,1 10 @y,3 @8,2 \
-n @8,3 d e f v @1f,3 @9,3 @8,3 -o @8,3 e g t @2l,2 -1f @1d,2 e -jr8t9 1c @2,1 q t @2q,3 24 c t h @19,3 -4p @10,5 @1h,7 h @19,3 -3 @2,1 11 @19,2 @8,3 -p \
@h,3 f g t h @1a,1 -1f @1c,2 @5,2 1d @2,1 r @1h,3 -jr9lt 24 j q b k r @6t,1 -6g @6t,1 22 r @6r,1 -u @2,1 24 k r @9,1 -1v @2,1 23 @b,4 25 b k t @a,1 -p \
@2,1 25 t -hyp2h -u @2,1 27 @b,3 -20 @2,1 26 @b,4 28 q b l r @70,1 -6s @2,1 25 r @ds,2 @72,1 26 @b,3 -1v @2,1 26 r @dv,2 @2,1 27 b l t @a,1 -n @2,1 28 t \
@c,3 2a @b,3 -21 -hypv1 2a @b,2 -y @2,1 2b 9 q m c r @ca,3 -e7 @3f,1 1b f w @6j,6 n @6s,3 -4 @4l,5 @8,2 @4l,2 @h,2 e g r n @dv,3 q @5,2 1a @44,2 @73,4 22 \
c r o @19,3 -4k @19,4 @1h,8 o @1h,5 @19,3 @1h,7 f g r @d7,2 @1h,2 r o @1f,1 @1h,8 m c t n @6v,3 -3l @7v,4 @8,3 @83,4 f n @6v,3 -4 -ljtcl @9,3 @73,4 @8,3 \
g g t n @73,3 r @5,2 @73,4 @71,1 @73,2 25 c t o @19,3 -4v @19,4 @8,3 @10,2 @8b,2 f o f v @7,1 -5 @9,3 g @8,3 -r @2,1 12 -lju55 g g t @2u,2 @1h,2 s @5,2 \
@a1,2 s @1h,4 26 j q m @89,3 -6k @89,4 -s @7m,1 @8k,4 -1w @2,1 24 r @9,1 @b,2 25 m @89,3 -s @2,1 27 @89,2 -t @89,2 @b,3 -21 -jraed @b,5 2a q m @89,3 -6w \
@89,6 28 @b,3 -1w @2,1 27 @b,2 @fx,2 28 m l t @87,1 -q @89,2 -hyqnl -x @8,3 a @2,1 2b @8,2 7 x 9 a y c d z @gf,2 -jt @mp,6 19 @b,3 -5 @fo,4 @l1,4 @m1,2 \
@l1,2 @m1,6 c d 10 @r6,4 @l1,3 @z,3 10 @6,2 @z,4 11 @10,2 @2,1 x @8,1 e @12,4 10 @13,2 @7u,2 d @l1,3 1y y c i z @v,2 -3f @v,3 12 @v,3 @lw,3 z @m5,3 -5 \
@9,4 @md,7 e g i z @2f,3 q @5,2 18 @1f,2 @mg,5 c i 10 @19,3 -4e @10,5 @8,2 @10,5 10 @19,3 -6 @al,5 @8,2 @al,6 i @2r,2 @1h,2 r 10 @7k,1 17 @7m,2 @1h,4 20 \
j a y @nm,3 -68 @tl,2 @nm,5 @b,3 -1o @71,1 @b,3 -r @b,2 y k i @a,1 -t @gt,2 @nm,3 @7b,1 23 @b,3 -1t @b,3 @9,1 -r @b,2 a y l @n6,2 -6i @np,2 d @nq,2 @2,1 \
23 @b,3 -1o @b,4 -u @7m,1 23 y @nv,3 -s @nv,3 @a,1 -v @gt,3 @b,2 -1t @h4,2 @b,4 27 9 a 13 c d 14 f 15 @6s,1 -dj @6b,3 d f 15 @6v,2 @8,4 14 @6s,3 -7 @4o,5 \
@70,5 @47,3 d 14 @47,4 @5,2 15 @2,1 s @73,5 c d 16 @19,3 -4a @s,3 e @8,3 @10,3 15 @81,2 @b,1 y 16 @1c,3 -15 @c,2 @dn,3 @c,2 @b,3 -1j @b,6 z g d 16 @1j,1 \
-2b @1q,2 @5,2 16 @5x,2 d 16 @1r,3 s @5,2 17 @5,2 13 c i 14 @7l,7 e @8,3 @i6,3 12 @9,2 @1a,2 14 @7g,3 -16 @c,2 p @1m,3 @7z,4 -1n @b,4 g @1x,3 i @3i,2 -2d \
@1s,2 14 @3,1 18 @7u,3 14 @1x,4 @5,2 18 @2,1 t c i 16 @1o,3 -5d @1o,4 @2y,3 @b,3 -1l @27,2 @b,2 @1c,3 16 @1o,3 -18 @1o,6 @1z,5 @hc,1 @b,6 g i @3p,2 @1z,2 \
t @5,2 @9t,2 t i @3r,2 @kf,2 t 16 @hj,1 19 @2,1 t j a 13 k d @8z,1 -74 @wy,2 @9o,4 21 @b,3 -1p @b,4 -q @9c,1 21 13 @9o,3 -w @i8,2 @9o,4 24 @b,3 -1u @i8,2 \
@b,4 25 a 13 @9o,3 -6m @13w,2 d @8z,1 @9o,2 24 @b,3 -1p @xq,2 @b,5 13 @9o,3 -u @hd,1 @9o,3 @c,2 27 l i @9,1 -1u @2,1 26 @b,4 28 x 9 q y c r z @ok,3 -cc \
@dq,5 @8,2 @dq,5 z @ok,3 @e7,2 @ma,4 @8,2 @nr,2 @h,2 g g r z @47,1 -1e @n5,2 @5,2 @os,2 s @os,3 @48,1 23 c r 10 @19,3 -4q @10,5 @8,2 @10,3 w @5h,4 10 \
@1c,3 -17 @om,2 s @c,3 11 f s @9,1 -1q @b,4 h @64,3 @fs,3 -2e @1l,2 @5,2 @1q,4 @1o,1 @1q,3 y c t z f u @u,1 -3s @pt,4 @8,3 @q1,5 z @ot,3 -6 @p1,2 @ot,1 h \
@p1,7 h g t @33,2 @p1,3 @5,2 @qi,2 @p1,5 27 c t 10 @19,3 -51 @19,2 @10,3 @8,2 -q @18,4 10 @19,3 -8 @19,3 i @8,3 -s @8,4 g t @2u,2 @1h,2 @5,3 1d -ljuxp t \
@1h,5 j q y @q7,3 -6o @yf,2 @q7,4 26 @b,3 -1x @b,6 27 y k t @q5,1 -v @2,1 29 @q7,5 @b,3 -23 @b,4 -s -jrb6x 2b q y @q7,3 -71 @7z,1 28 @q7,4 2a l r @9,1 \
-1y @b,2 @py,1 -v y @q7,3 1h @2,1 2c @qf,7 2d @8,1 -w 9 q 13 c r 14 @6y,3 -cu @3y,2 @6y,2 @dd,2 11 f w @9,1 -1p @b,4 @6x,3 14 @6y,3 -19 @4d,2 @79,e @4a,1 \
12 g r @f7,2 -2f @fc,4 @79,2 t @79,4 24 c r 16 @1i,3 -4v @e8,2 @1i,2 @84,2 @1t,4 @16,3 @b,2 i @16,1 10 16 @1t,5 @6e,2 i @8,3 @6e,2 @8,3 g r @ev,2 -1d \
@f0,4 @1n,7 25 13 c t 14 @77,3 -41 @77,3 i @8,3 @8f,2 @8,3 14 @7f,f j g t @30,2 -1e @7a,2 @2,1 1d @7c,2 -o @2,1 28 c t 16 @16,3 -58 @16,3 j @8,3 @x,5 16 \
@16,3 -a @2,1 13 @h,3 @8,2 -t -ncfh1 @h,2 k g t 16 @1a,1 @1e,2 u @1e,4 -n -ljvq9 29 j q 13 @8f,3 -6s @7s,1 26 @8f,2 @gp,2 27 k r @9,1 -1z @yl,2 @b,2 -q \
@83,1 28 13 @8f,3 -y @2,1 2a t @a,1 @8f,2 2d @b,3 -26 @2,1 2b @b,2 -r @2,1 2e q 13 @8f,3 -77 @2,1 29 @8f,2 @8,3 c @yt,3 -u 13 l -jrbzh 1f @6,1 1j @5,2 9 \
@5,1 1l 6 17 8 9 18 b c 19 e f 1a @8k,1 -h7 @1b3,5 @8,2 @1b3,2 @8,3 e f 1b @3h,1 -2 @3y,2 @h,3 @8,2 @130,6 19 @1cw,2 -1g @h7,2 @5,2 1f @5,2 @ld,2 -1i \
@dz,3 19 h @19,3 @dz,2 @nd,3 f 1a @10,4 @8,2 h @19,3 @15y,2 @19,3 @1h,a @1cw,2 @1h,3 @5,2 1g @1h,6 28 b c 1c e f 1d @gy,3 @67,2 f @8,3 @6o,2 @8,2 g e f \
1e @7,1 -3 @9,3 h @8,3 -u @2,1 14 @gy,3 1c @2u,2 -1h @b7,2 @6o,1 1i 1c @1d,1 -r @2,1 2b c 1c h @16,3 -5e @x,5 @8,2 @x,5 h f @2v,2 @6,1 1l @5,2 -v @5,1 1n \
g 1c @13,1 -1h @2,1 2b @15,3 @7t,1 2c j 18 b k 19 @7t,1 -6z @76,2 19 @7i,1 -v @2,1 2b @b,3 @76,2 @b,3 @1ey,2 2c b k 1c @a,1 -r @2,1 2e 1c @a,1 -w @7i,1 \
2g @b,3 -2d @2,1 2f 1c @9,1 -v @2,1 2h 18 b l 19 @7j,1 -7e @fr,3 -z @8,3 8 @2,1 2e @8,1 -y b @7o,2 1q @6,1 1i @5,2 7 @7y,2 9 18 m c 19 n @61,3 -dl @5s,5 \
@69,4 @k8,3 n @61,3 @1aq,2 @lh,3 @8,3 @bw,4 h g 19 @1c7,5 @3m,1 1g @66,2 -q @2,1 29 c 19 o @16,3 @ct,2 @x,4 @8,2 @x,5 o @16,3 @n3,2 @58,2 i @8,3 -t @lm,5 \
19 @1c4,5 @1e,6 2a m c 1c n @5y,3 @fm,2 @5y,3 @5s,2 -u @5,1 1m n f @du,1 -6 @5y,2 @5,2 @63,6 -1g @63,4 -q @63,1 2d c 1c o @j,2 -5m @o,7 @b,3 -7 @6,1 1p \
@5,2 -x @5,2 @z,5 2c 1c @x,1 @z,2 2f j 18 m k 19 @62,1 -74 @dx,2 @6r,3 @e8,3 @b,2 -28 @2,1 2c @b,4 2e m @6r,3 -u @2,1 2g @6q,2 @8,3 3 @2,1 2h @8,1 -u 18 \
m @6o,3 -51 @2,1 2f @6w,3 @6i,1 8 @6i,2 m @6,2 1p @6,1 1m @5,2 6 -jrcs1 1n 8 9 1f b c 1g e @2j,2 -bg @3t,2 @5,2 -w @2z,2 @b,3 @a1,2 @2z,3 -y @5,1 1q g 1g \
@2x,1 -1i @2,1 2e 1g @2x,1 -s @2,1 2h c 1g h @j,2 -5u @j,1 1o @3n,5 @b,3 -5 -ncg9l 1q @5,2 -z @5,1 1r @z,5 2g @z,4 2i b c 1h @1o,3 -4c @p,6 1s @b,3 @10,2 \
1u @5,2 -12 @5,1 1v g 1h @y,1 -1k -nch25 2l @x,1 -t c 1h @1l,3 -3q @r,2 @5,2 -10 @5,1 1t @1w,5 1v @5,2 -13 @5,1 1x g 1h @u,1 @w,2 2m -nchup -t j 1f b k \
1g @4u,1 -52 @2,1 2j @4w,1 -w k -ljwit 1 @5,1 1o b @6,2 1u -ljxbd 1s @5,2 -2 @5,1 1u 1f @br,3 -5g @4t,2 @5,2 4 @5,1 1p b -jrbzl 21 -ljy41 1u 9 1f m c 1g \
@8p,3 -e2 @4r,5 @38,2 @90,4 @2i,4 @3e,3 @43,5 2h @43,2 @f3,2 2j c 1g @8p,3 -63 @42,4 @z,2 1r @90,4 @3c,2 @3h,4 1u @z,4 @36,1 2i @8z,2 m c 1h @1l,3 -23 \
@4o,7 n f -p51lh @1w,2 1x @5,2 -14 @5,1 1y g @42,2 @40,1 1w c 1h @1f,3 -3z @d,1 1w @i,2 @t,2 1x o @6,2 -8 @6,1 1z -p51ll -15 @q,2 g @q,1 1x j 1f m @47,2 \
-57 @47,1 1q @5,2 0 @4h,2 @b,3 1t @6,1 1x k -ncin9 -3 @5,1 1z 1f @9l,3 -5o @4i,1 1r @4h,1 4 m @4i,1 3u @2,1 1z 17 x 9 18 y c 19 z @ew,3 -np @su,5 @f4,6 i \
z @ew,3 -7 @rx,5 @2m,1 @e6,3 g 19 @3w,1 -1f @2,1 28 @ey,2 -p @3z,1 2b c @1n3,3 @10,2 -5f @fv,5 @8,2 @fv,2 @z,3 10 @10,2 -8 @ec,6 1o @15,3 @e1,2 2a @15,4 \
2c y c 1c z @k,2 -4a @p,7 @b,3 @4b,2 @6c,3 -x @b3,3 @m3,4 2e @f1,4 2g c 1c @1o,3 -5v @j,1 @7z,3 -w @t,2 @b,3 -9 @u,2 @7b,4 1s @g0,4 @5g,1 @z,3 @1z,2 2i j \
18 y @fp,3 -7b @2,1 2d 19 @a5,1 -t @2,1 2f @b,3 -2a @mq,2 @a,2 y @fp,3 1i @5v,1 @at,2 -u @60,2 2 @5v,1 1r 18 y @5v,2 -56 @u2,4 8 @60,1 1m @b,3 1p @ao,2 \
@5,2 5 @6b,2 9 18 13 c 19 14 @29,2 -ev @3o,4 @5i,2 1n @b,3 -a @az,4 @30,3 @4o,5 2b 19 @2n,1 -o @jo,3 19 16 @j,2 -5o @fq,4 @4n,2 1p @b,3 -b @3o,4 @4n,4 \
@z,4 2c @z,2 @yj,2 2e 13 c 1c @1o,3 -4l @4d,7 @b,3 @10,2 @b2,3 @bo,4 @4o,4 2f @4o,2 @1z,2 2j c 1c @1o,3 -65 @db,4 @z,2 1t @1z,5 1v @b2,2 -11 @bd,2 g 1c \
@x,1 -1h @2,1 2h @b3,1 -n j 18 13 @59,3 -4y @4v,1 2f @zr,2 @8,3 4 @8,1 2h @53,1 -s 13 @59,2 1h @fw,4 @5e,2 1v @t,2 @4y,2 -5c @fw,4 @5e,2 1p 13 @bf,1 1o \
@bc,2 x 9 1f y c 1g @8m,3 -b7 @fm,6 1t @b,3 @7y,2 @i4,3 @2b,4 1g @29,1 @ey,2 2j @2b,1 -q c 1g @8j,3 -3s @3v,6 1v 10 @32,2 -a @ex,4 @j0,2 @ex,3 -1i @t,1 \
1v y c 1h z @e,2 -2c @e,2 @fg,4 1z z @et,1 -a @2,1 v @o,2 i @o,1 20 c 1h 10 @a,1 -47 @c,2 @2,1 1q g -p536l 1g @e,1 22 j 1f y @3k,2 -5e @jg,2 @f9,4 1w y \
-ncind 1t @2,1 1y 1f y @3h,1 -3s @2,1 1y @2,1 40 9 1f 13 c 1g @6j,3 -dl @gs,7 14 @6,2 @5v,2 @gs,2 -14 @1x,2 h @1j,1 1y c 1g 16 @f,2 -41 @2k,4 @33,2 1z 16 \
@l,1 -c @2k,4 k @2k,2 13 c 1h @a,1 -2n @2,1 2n @2i,2 1j @c,1 25 @b,3 -4j @2,1 2p -p536p 1n j 1f 13 @hj,2 -3f @hj,2 @2i,1 -1 @2,1 3u 1f @2f,1 -1t @2,1 6a \
5 6 1i 7 8 1j a b 1k -edj79 -16b -ckxvd 12 @5,2 h -edjzt 13 @b,3 1i @6,1 14 @5,2 g @5,1 15 a b -ckyo0 -4p @2,1 1k b 1l -edksc 2o -ckz9c 14 @5,2 i @5,1 15 \
1j a m @p,2 -60 @10,2 @5,2 i @z,2 @b,3 1h @6,1 16 1k -g65bp @15,2 17 a m 1l -ckynw -4s @v,1 13 @10,2 j @15,2 m @6,2 1l -edlds 16 @1b,3 @5,1 17 8 1j q b \
@w,2 -42 @w,2 @5,2 f @5,1 18 @b,3 1o -g6649 1a @5,2 d @5,1 1b q @2c,3 -52 @11,4 h @5,1 18 @b,3 1t @6,1 19 @5,2 g @5,1 1b 1j q m @v,2 -6u @v,1 19 @5,2 e \
@10,2 @b,3 1n @6,1 1c @1b,4 1e q @2c,3 -56 @10,4 @1b,2 1a m -g66ww 1s @2,2 7 8 1m a b -cl01z -gj @2,1 1n @5,2 2r @2,1 1o a -asfbi -42 -cl1fy 4j 1m a m \
@a,1 -39 @2,1 1p @5,2 2s @2,1 1q a @f,1 -43 @2,1 4m 8 1m q @u,2 -11 @d,2 b -edm6f 35 @2,1 1r q @g,1 -4b @2,1 51 1m q m @a,1 -3v @2,1 1s @5,2 37 @2,1 1v \
@h,2 -4f -ednke 57 1i 7 x 1j a y @5j,2 -hy @5j,4 @6z,2 17 y @6,2 1f @4o,2 @5u,3 @4n,2 a y @32,2 -4w @6p,2 @5,2 k @4n,2 @b,3 1j @4o,2 @65,3 @3n,2 1j a 13 \
@v,2 -6e @10,4 h @4n,2 @b,3 1e @4o,2 @1b,4 1c a @70,3 -50 @6p,2 @5,2 l @15,2 @b,3 1i @4o,2 1l -g66ws @1m,2 1b x 1j q @2c,3 -4o @5j,4 @5u,2 1d y 1k -hyrg5 \
1m @6,1 1f @5,2 @5u,2 1h q y @w,2 -5b @w,2 @5m,1 i y @3,1 34 @2,1 1v 1j q 13 @m,2 -5x @6g,2 @5,2 f @w,2 @b,3 1l -hys8p 1j @12,3 @5,1 1k q 13 @s,1 -5h \
@2,1 1w @5,2 36 @2,1 20 7 x 1m a y @5p,1 -hh @2,1 1r y @58,1 2u @2,1 1t @69,2 -46 @2,1 4q 1m a 13 @f,1 -3e @c,1 1u 13 @h,3 1w @h,2 -48 @5r,1 4v x 1m q \
@u,2 -1d @d,2 -g68av 39 q @d,1 -2k @2,1 5d 1m q @r,2 -45 @2,1 1z @e,1 3c @e,4 5m 6 1i @b3,3 @as,4 -er @2w,4 b @2w,2 b @6,2 1x @6,1 1i @5,2 9 @2w,2 18 b \
@2p,1 -5l @9h,2 @5,2 3i @3v,3 18 m @j,2 -6h @4h,2 @z,3 @o,1 1i m -hyrg9 1w @2,1 1v 18 @aa,2 -44 @o,2 -hyt1c 3l 8 1j 1f b @e,1 -1e @g,2 -jrdkp 3z 1f @d,1 \
-2j @2,1 68 @e,2 m @a,1 -5r @2,1 1z @2,1 44 @e,4 6l 17 8 1m 18 @2z,1 -it @2z,1 5j 18 @2x,1 -2t @2,1 5t @b,2 @9,1 -4s @2,1 5r @b,2 -2u @2,1 63 8 1m 1f \
@a,1 -18 @2,1 6p 1f @a,1 -3b -g69ou 77 @b,3 -6a -hyufb 75 @8,1 -3g 1i 17 x 1j 18 @7g,3 -i1 @3d,2 @26,1 c y @3,1 3h @1x,2 18 @7a,2 -48 @2,1 1z @1y,1 3q \
@n,2 13 @f,1 -50 @2,1 @2c,2 3l 18 @c,1 -28 @2,1 5y x 1j 1f @a,1 -1x @2,1 6g @2o,2 -2l -jrf5s 72 @b,3 -6l -ljzp5 6w @8,1 -2o 17 x @2l,3 -dh @2,1 61 @2l,2 \
-2x @21,1 6g @b,3 -5b @2,1 6e @b,2 -30 @b,1 6w x 1m @2i,1 -1s -hyvta 44 1m -jrgjr 12 @5,1 4o 4 5 1n 7 1o 9 a 1p c d 1q @2f9,3 -1ex @2f9,3 @2ex,5 @b,2 \
@2ex,2 y @b,5 1q @2f9,3 -17 @c,2 @2f9,5 @b,3 @2cb,3 @b,2 @2dn,4 d 1q @2fk,2 @1gz,2 1q @3,1 15 @1wo,2 d 1q @2dn,3 t @5,2 @2bv,2 t c d 1r @1o,3 -58 @1z,4 \
@11,2 @1z,6 @b,6 1r @1o,3 @2dn,2 @1o,6 @1z,4 -ljtcl @b,3 @1zf,2 z g d 1r @1s,1 -2c @1u,2 @5,2 @1yp,2 t d 1r @1z,4 1r -jr9lt 17 @2dn,2 1p c i 1q @2fc,3 \
-4n @2fn,4 @1d,4 @b,2 -1m @1d,2 @b,2 @1d,3 1q f p @20h,4 @2fc,2 @298,3 @b,3 @22x,3 @b,5 g i @3u,2 @2fn,3 @5,2 @2hm,2 t i 1q @20o,3 u @5,2 @2fn,3 c i 1r f \
12 @z,1 -5j @1o,6 @2re,3 @9,1 @2gz,3 @b,5 1r @1o,3 -1a @2hb,4 @22s,3 @1z,7 @178,2 @2,1 11 g i @3u,2 @2bi,2 u @5,2 @2hm,2 u i @3u,2 -1f @1z,2 @5,2 @1z,2 u \
j a 1p @2hb,3 -79 @2,1 21 d @1zo,2 @2,1 22 @b,3 -1q @b,4 -p @2qy,2 1p @2hb,3 -z -jraed @2hm,3 @c,2 25 k i @9,1 -1v @2,1 25 @b,2 @y,2 27 a 1p @2hb,3 -6r \
-hypv1 @2hb,3 -t @3et,2 l d @9,1 -1q @2ha,2 @b,4 26 1p @2hb,3 -y @2,1 27 @2hb,3 -hyqnl 29 @b,3 -1v @29c,2 i @9,1 -t @2,1 2a 9 a 1s c d 1t @8d,3 -ei @8d,4 \
@4e,2 @8o,4 -1k @50,2 @8o,4 z 1t f 11 @4p,4 @8d,5 @b,3 @7b,3 @b,2 i @8o,4 1t @ah,2 @8p,2 z @5,2 -5 @5,2 1t @3,1 6 11 @4w,2 @2,1 10 d 1t @4r,1 -2f @4t,2 \
@5,2 @2mm,2 v c d 1u f 15 1v @1y,1 -5g @2,1 @1s1,2 j @2b,4 z f 15 1w @a,1 @ad,2 f @5,2 j @5,2 @h,2 3 @h,2 1u @26,3 -1b @26,5 @76,3 @b,2 @7t,2 y @27j,3 \
@2,1 z g d 1u @2h,4 10 @5,2 -6 @5,2 1u @2f,2 6 @6,2 @5,2 @b,3 d 1u @2k,3 v @5,2 @2k,3 1s c i 1t @97,3 -4x @97,4 @1p,4 @b,2 -1o @b,3 @1p,3 10 1t @97,3 -1c \
@97,4 @c,3 @b,3 @2cl,3 @b,4 @9i,3 @4i,2 @9i,3 1t -ljuxp 18 @2,1 v i @4f,2 @bh,2 v @5,2 @9i,2 v c i 1u @1o,3 -5s @11,2 @1ir,3 @11,2 @b,3 @au,2 @1z,5 11 1u \
@1o,3 -1e @1zv,2 @1o,5 @b,3 -1r @1z,4 l @1z,4 1u @1s,1 -2e @2b7,2 @5,2 @1z,4 @3u,2 @bh,2 v -ljvq9 19 j a 1s k d 1t @as,1 -6i @2,1 u @aj,1 17 @b6,2 -o \
@32f,3 d 1u @c,1 -1r @c,1 v @2,1 18 @e,4 24 1s @b9,3 -13 @b9,4 -o -jrb6x 27 @b,3 -1x @2ch,2 i @9,1 @b,2 29 a 1s @b9,3 -6x @b9,4 -s @am,1 27 @b,3 -1s \
@2sj,2 d @9,1 @b,2 28 1s @b9,3 -12 @2by,3 -t @8,3 d -jrbzh @3ar,2 -t 1o 9 q 1p c r 1q @2i9,3 -bd @2i9,6 @2ik,8 @4y,4 1q @2ic,3 @8y,2 @2hj,4 @8,2 @24q,4 k \
g r @hs,2 @2t6,2 t 1q @4f,1 1b @4m,2 @2ik,2 @3ez,3 c r 1r @1c,3 -52 @1c,4 @5n,4 @b,2 @5n,3 @b,2 k @b,2 1r @1f,3 -1d @1f,4 @8,3 @1pv,4 k g r 1r @2hb,4 \
@5,2 @1n,2 v @1n,3 @61,1 27 1p c t 1q @2il,3 -4a @t,3 @2it,8 k @1oj,3 -b @1lb,6 1o g @2jw,2 @1b,2 28 t @1k1,3 2a c t 1r @x,3 -5g @2j9,3 l f u @6,1 @2jh,4 \
l @1kc,3 -c @1p5,4 -v @5,2 @15,5 29 @15,2 -m @1ry,2 j q 1p @2je,3 -6y @2,1 28 @2je,4 29 @b,3 @3ia,2 29 r @9,1 @b,2 2b 1p @2je,3 -12 @256,2 @2je,2 @c,2 2e \
@b,3 -28 -ljwit @1ph,2 -r q 1p @2je,3 -4y @2rs,3 -u @8,3 b @7g,1 @2c1,2 -t @1p4,3 1d @1pf,2 @5,2 a @5,1 @7q,3 1s c r 1t @5s,3 -e1 @5g,2 @63,4 12 @b,3 -1t \
@5r,4 1t @5s,3 -c @3b,1 @9,2 l f s @6,1 -s @8,3 m g r @dy,2 @3k,2 v @2,1 1a r @3k,1 -l @2,1 28 c r 1u @16,3 -5a @x,5 w @x,6 1u @16,3 -e @58,5 @8,2 @58,3 \
@4x,1 n g r @dd,2 @1e,4 1b @1e,2 -k @2op,2 1s c t @21e,3 @1q6,2 @5p,3 -u @5,2 @b,3 -e @1vt,4 @60,2 1r @60,3 -1f -nch25 2a @60,2 @2e,2 2c c t @1mu,3 -5p \
@o,7 @b,3 -f @1o6,4 @1s5,2 1t g t @x,1 @z,2 2c @z,4 2e j q 1s @6o,3 -75 @2ik,2 @6o,4 2d @b,3 -24 @6c,1 2b @b,2 -p @6n,2 1s k t @a,1 -17 @1qw,2 -ljxbd -q \
@1mt,2 7 @1vw,2 q 1s @67,2 -54 @67,1 1l @5,2 c @6h,2 @b,3 @6n,2 1q @6n,4 1s 7 1x 9 a 1y c d 1z f 15 20 @59,1 -mo @n3,2 @5,2 @n8,6 @ml,2 f 15 21 @np,3 e \
@5,2 k @h,3 @f,1 @h,2 10 1z f 11 @u,2 @d5,2 @ol,2 k @nh,4 @ns,3 @r,2 @m4,2 @e,8 g d 1z @qc,9 10 1z @nv,7 -5 @5j,1 10 d 1z @nv,4 @5,2 @nv,2 w c d",
  "22 f 15 23 @1c,1 -5n @1g,2 @5,2 @2c,5 4 @2t,4 24 @pq,3 f @5,2 @h,7 10 22 f 11 @u,2 @m8,2 @2f,5 @gc,2 @2t,3 @r,2 @my,2 @e,5 @md,2 @2t,3 22 @2o,2 @zu,2 \
@qo,3 @2i,2 11 22 11 @4,1 5 @6,2 @5,2 @b,3 d 22 @2m,1 -2g @2o,2 @5,2 @2t,2 x 1y c i 1z @oe,3 @2mr,2 @op,3 @1s,4 @b,2 @k2,3 @b,4 11 1z @oe,3 -1f @ba,2 \
@oe,2 @c,2 12 f p @9,1 -1t @b,4 @2c,2 12 g i 1z @1t,1 -2f @2,1 w @5,2 @op,2 w i @4o,2 @qo,2 w @op,2 c i 22 @1l,3 -54 @y,1 @1l,3 @pn,3 f 12 @9,1 -1r @b,4 m \
@b,2 22 @1l,3 -1h @1l,4 @c,2 @1w,4 -1u @b,2 @d0,3 i 22 @d0,3 w @5,2 @23b,2 w i 22 @1p,1 -1f @2,1 @1t,2 1a j a 1y k d 1z @ax,1 -6o @2,1 w @qi,4 -n @az,1 25 \
k d 22 @a,1 -1t @2,1 x @e,3 @c,1 -m @2,1 26 1y @q7,3 -17 @32d,2 @q7,4 2a @b,3 -1z @bj,1 28 @b,2 @11,2 2b a 1y @q7,3 -73 @11f,2 @q7,4 29 @b,3 -1t @bk,1 28 \
@b,2 -r @11f,2 1y l i @a,1 -16 @2,1 2c @bw,1 -s @8,3 e @j2,2 @8,2 9 a 25 c d 26 f 15 27 @4k,1 -dd @2,1 g @5,2 @c2,4 @40,1 5 @6l,3 15 28 @b6,4 @5,2 @99,5 \
@h,3 26 f 11 @u,2 -1g @z,2 @4n,1 @8v,6 f 11 @r,2 -1q @c,1 @e,5 @5c,2 @99,3 26 15 @4y,1 -2d @8t,2 @5,2 @8y,3 26 @98,3 w d 26 @vs,3 x 26 @5b,1 16 @2,1 y c d \
29 f 15 2a @1a,1 -5w @21,2 @5,2 k @1f,2 @2n,7 2b @b0,2 @c,2 2b @3,1 j @h,4 6 @h,2 29 f 11 2a @7j,3 @i8,2 @29,3 n @88,3 11 @9,1 -1s @88,2 @b,3 @7o,1 11 g d \
29 @2f,2 @y7,2 @2k,3 -4 @5,2 29 @2k,3 x d 29 @7u,3 x @5,2 17 @2k,2 25 c i 26 @9g,3 -5j @9g,6 12 @b,3 @b0,3 @b,3 @1j,1 12 26 @9g,3 -1j @mg,4 @8,3 @mo,6 i \
@49,2 -1d @1p,2 @5,2 @bh,2 y i @1m,1 -1g @u2,2 c i 29 @1c,3 -5c @1c,3 @t,2 @1c,2 @b,3 @ar,4 o 29 @1c,3 -j @1c,3 o @1k,7 p g i @39,2 @b8,2 y @m9,1 19 @1h,2 \
-i @3cx,3 a @ao,3 26 @9z,1 -6v @ao,3 18 @ao,4 27 k d 29 @1cf,3 z @af,1 @e,5 28 25 k i @a,1 -1b @2,1 2a @ar,4 2c @b,3 -22 @2,1 2c @b,2 -m @mo,1 2d a 25 l \
@10n,2 -7b @2,1 29 @ar,2 -q @2,1 2b @b,3 -1w @110,2 @b,3 @al,1 2d 25 @mv,2 -1b @ti,2 @5,2 e @n5,2 1x 9 q 1y c r 1z @rz,3 -cy @rq,3 m @8,3 @3i,4 m 1z @pz,4 \
@r9,5 1q g r @gp,2 @3t,2 x @s1,6 2a c r 22 @10,3 @6x,2 @6a,4 @18,6 n 22 @13,2 -h @r7,4 @2kb,2 1s g @36e,2 -1e @4y,1 29 @15,2 -j @y6,2 1y c t @1x,3 -4w \
@p,7 @b,3 -g @2fh,3 -p51lh @2io,2 1v @s7,5 2d @s7,3 -nchup 2g c t @1o,3 -60 @2vo,3 @o,1 @sv,2 1v 22 @6,2 -i @2ds,4 @2hc,2 1x @z,3 @2kb,3 @w,1 -k j q 1y k \
r @5o,1 -4w @5q,2 @ss,2 @h3,2 2f @b,3 -27 @zf,2 @5y,1 -n 1y @ss,2 14 @2fq,3 -ncin9 6 @2fq,2 q 1y @5h,2 -5b @2oi,4 @sx,2 1r 1y l -ljy3x 1b @6,1 1v -ljy41 a \
9 q 25 c r 26 @2g,2 -dq @2mr,4 @5c,2 1r @b,3 @2g,2 @2r,5 1u g r @2e,1 @4f,2 2a @4f,3 @2j,1 2d c r 29 @o,2 -5t @o,4 @4e,2 1u 29 @6,2 -k @2mr,4 @4e,2 1w \
@z,5 2b r @x,1 -i @2,1 2e 25 c t 26 @k,2 -59 @44,7 @b,3 @10,2 @2hh,3 -10 -p52e1 20 @4f,5 2g @x,1 -j c t @1l,3 -3u @l,4 -z @l,1 1y @b,3 -l @r,2 @2on,3 @5,1 \
22 @2hw,2 -1h @2i8,2 j q 25 @4x,3 -53 @2,1 2g @4m,1 -o @4r,2 9 @4w,2 25 @6,2 13 @2i2,2 @52,3 -ncjft 21 q 25 @4r,2 -5j @4r,1 1t @5,2 d @4w,2 25 @4x,1 1a \
@2,1 2b 1n 17 1o 9 18 1p c 19 @10j,3 -ju @2wh,6 1r @b,3 @17n,2 @2r5,6 @2st,4 @8h,2 @2st,4 2f c 19 @5w,3 -5w @2th,6 1s @6,3 -d @34g,4 @z,2 1u g 19 @42,3 2e \
@z,2 @18m,2 2h 1p c 1c @1o,3 -4x @2pm,4 @52,2 1v 1q @41,2 @10,2 @2pm,3 @2n9,2 1z @2pm,4 1w c 1c 1r @d,2 -3v @5v,4 @2qf,2 1x @b,3 @dh,2 20 -p51ll -13 \
@2po,4 1y j 18 1p @9k,2 -54 @12c,2 @5,2 4 @5,1 1t @b,3 1g @34j,4 1 @5,1 20 @n,2 @9q,2 -5k @12c,2 @5,2 7 @5,1 1u 1p @4r,1 1n @2,1 24 9 18 1s c 19 @3b,3 -ek \
@3g,7 @8z,3 @1y,2 @8t,3 @32,2 1w @3r,5 @c8,2 -l c 19 @3i,3 @3c9,2 @l,6 @dy,3 @e3,2 @3n,3 @2u5,2 @3n,3 -1g @3n,2 1s c 1c @1f,3 -2q @8n,4 @46,2 20 1t @3j,1 \
-h @2,1 x @o,2 l @2t9,3 1c @16,3 -44 @8u,1 21 @2rr,2 @2,1 1k @8y,2 1l @h,1 23 j 18 @2ww,3 -5b @2ww,2 @3r,2 @42,2 1y 1s -ncind 1e @2,1 24 @h,2 @3j,1 -3o \
@3l,2 @2,1 3m 1o 9 1f 1p c 1g 1q @14,1 -at @2,1 w @2,1 1n @18,2 1i @18,2 c 1g 1r @a,1 -4b @21,2 @e,4 1m @2sg,2 1p @2sh,3 -2y -qxnq1 2q -p536p 1q c @5,1 \
-2k @5,1 4n j 1f 1p @1n,1 -3i @2,1 23 @2,1 41 @2sj,3 -nck8h 6q 9 1f 1s c 1g @u,1 -fl @p,1 2n @p,1 @1v,3 @8,1 -2f @8,1 @2tj,2 1t 1s @13,2 -11 @6,1 4u @5,2 \
-2t @5,1 52 j 1f @13,1 -3n -p54rt 6j @12,1 -1t 17 1x 9 18 1y c 19 1z @42,2 -jm @58,4 @8d,2 1y @b,3 -j @dc,4 -12 @4i,2 @4v,2 @dc,2 1z c 19 @j5,3 @3dp,2 \
@n,3 @du,2 20 22 @21,1 -k @2,1 z @3f,2 m @n,1 21 1y c 1c @2x5,2 -32 @2,1 y @2,1 1l @f,2 1p @2wa,3 1c @9,1 -4g @2g,1 2l @2r,2 j 18 1y @5j,2 -3b @9a,2 @2m,1 \
4 @2,1 3g 18 @3r,1 -1j @2p,1 63 9 18 25 c 19 @gk,3 -e6 @6p,3 -12 @2,1 1h @19,2 1o @19,1 24 c 19 29 @a,1 -4a @2,1 10 @1c,1 1i @e,2 1r -p53z5 27 @1o,3 @a,1 \
-3f @4n,3 1w @49,2 -2h @5,1 4q j 18 25 @1m,1 -3e @2,1 2a @4c,1 3n 18 @1o,1 @1q,2 6l 1x 9 1f 1y @n,2 -d4 @n,1 4o @5,2 -2n @5,1 4w @b,3 -1a -qxpb5 5b c \
-sq9uh -33 @5,1 5l j 1f @y,1 -3u @2,1 73 -p56cx -1u 9 1f 25 @l,2 -ap @g,1 54 @5,2 -2x @5,1 5e 25 @r,2 -1l @6,1 5x -sq9up -3i j -qxqw9 26 @q,1 62 5 1n 1i 7 \
1o 1j a 1p @2m3,2 -176 @2wv,4 i @2r7,2 @b,3 1c @2q7,2 @2iq,2 @2ro,2 1f a 1p @2r2,2 -55 @2r2,4 @2rd,2 @n,2 @6,2 1h @6,1 1d @5,2 j -g67i8 1f 1j a 1s @10,2 \
-6w @2rc,3 @10,1 j @2nj,2 @b,2 @6,1 1a @2mq,4 h @2mq,2 a 1s @v,2 -5a @10,1 1c @5,2 m @10,1 1d @2x4,2 1g @2,1 21 1o 1j q 1p @q,2 -3z @q,2 @5,2 f @2ra,2 \
@b,3 1j @6,1 1n -hyrg9 d q 1p @q,1 -40 @2r8,2 1p -hyt1c 39 @2,1 24 1j q @1r,3 -6h @l,1 1l @w,4 1n 1s -jrdkp 1j @2,1 25 q 1s @m,1 -45 @2,1 25 @2,1 3d 7 1o \
1m a 1p -edm6f -gk @2,1 1x @5,2 2w @2,1 20 a -ednke -4c @2,1 51 1m a 1s @a,1 -3m @2,1 21 @5,2 2y -g68av 25 @h,2 -4h @2,1 58 @z,2 q @a,1 -1s @2,1 5k @2rm,2 \
-2m @2,1 5w @b,3 -4k @2,1 5v @b,2 -2o -g69ou 69 1i 7 1x 1j a 1y @2b,2 -lf @2b,1 1g @5,2 i @3h,2 @b,3 19 @2oe,2 @4i,4 1m a 1y @4d,2 -5h @5d,2 @5,2 n @5,1 \
1h 1y @2t,1 @2nx,2 25 1j a 25 @p,2 -5z @2vm,4 j @3q,2 @b,2 -jrdkl 18 @6,1 1o @5,2 @1g,2 1q a 25 1l -hyt18 -5p @10,1 1j @x,1 n @3v,2 2z @2,1 2b 1x 1j q 1y \
@4b,1 -4s @4d,2 @2,1 3a q @d,1 -20 @2,1 5t 1j q @a,2 -4v @2,1 2b -ljzp5 3f q -jrf5s -20 @2,1 67 7 1x @2f,3 @3f,1 -i9 @44,2 @2,1 32 @46,2 -2d @2,1 5h 1m a \
@a,2 -3y @2,1 2b -hyufb 36 a @3v,1 -2f @2,1 5u @t,2 @49,2 -2f @c,1 69 q @a,1 -2r @2,1 6t 1m q @9,1 -5b @2,1 6t -hyvta -2w 1n 1i 17 1o 1j 18 1p @1u,1 -de \
@2a,3 3q @2ry,2 -29 @1w,1 6b @e,2 @9,1 -5m @27,1 68 @b,2 -2b @b,1 6u @q,2 @9,1 -2o -lk1a8 4r 1j -ncltl h @5,1 5f 17 1o @2rp,3 -fr @1e,1 6v @1e,1 -35 \
@2rg,2 1a @5,1 47 1o -jrgjy 5q @2,1 6q 1i 17 1x 1j 18 @y,1 -jy @2,1 6q @v,1 -2e @10,2 t @5,1 4w 1x -nclts 4k @2,1 6q @k,2 @x,2 -cf @x,1 4v @u,1 1l -lk2oe \
aw 3 4 2c 6 2d 8 9 2e b c 2f @41f,3 -175 @rf,4 @40j,3 e @g7,1 -5 @2,1 t @iw,2 f @3f3,3 2f h @i,2 -45 @oe,4 -15 @j1,2 h @l,1 -6 @2,1 u @3fq,4 20 b c 2g \
@a,1 -2a @2,1 2s @fx,1 1f @8,3 -2i @2,1 2u @8,1 1i j 2e b @iq,2 -3l @3f0,3 -5 @2,1 4a 2e @iq,1 -24 @2,1 6n 9 2e m c 2f n @r,1 -f3 @1d,2 @2,1 1t @i9,2 1e \
@3io,2 c 2f @9,1 -4f @2,1 @np,2 1g m @1f,3 -f @go,1 2w @9,1 1m @gt,2 -2q @hu,2 j 2e @1c,1 -3o @2,1 6f @1e,3 @ie,1 73 8 9 2h b @k,2 -bw @j1,2 @hi,3 @ie,2 \
@b,3 -e @hi,1 5f @5,2 -3h @5,1 5p j @ib,1 -49 @hl,1 5b 9 2h m @d,2 -bc @o,1 53 @5,2 -36 @i,1 5c m @ib,2 -m @6,1 60 @ib,1 -3v @ib,2 1t @q,1 60 2d x 9 2e y \
@2m,3 -oj @2,1 2r @v,1 1k @8,3 -2j @y,1 2t @8,1 1o y @14,2 -m @ph,4 -2y @ph,3 @2r,2 -3t @1u,1 6u @2o,1 -25 9 @3sd,3 @g,1 -9v @r5,2 @5,2 -2r @q,2 @b,3 -u \
@6,1 5b @5,2 -39 @1z,1 5k j 2e @u,1 -3z @2,1 7e @20,1 -27 x 9 2h @1i,3 -6h @h,1 5m @2l,2 -3j @kw,3 -w -qxqwh 4n 9 2h 13 @7,1 -7h @2,1 2b @2,1 5g @b,1 5k 6 \
2i 8 9 2j @9,1 -bq @2,1 8j @b,1 58 9 -uivz5 -96 @5,1 e7 8 9 -wbi3l -y -j1t -36h -wbi41 3aa 2i x @f,2 -bv -sqd0x cs @5,2 -79 -j1t -33y -fw1 0 2c 6 1i 2d 8 \
1j 2e @bh,1 2g1 @a8,1 7b @be,1 -32 @bd,2 7 @a8,1 4q 8 @a6,1 6u @2,1 5z 2d 8 @a8,2 -d9 @a8,1 4p @a8,1 u @a8,1 de @w,2 x @aw,2 -ia @o,1 5d @l,1 6 -p57y8 cl \
2d @f,1 -6v -p72 -30n -m8e 0 4 2c 1n 2d 1o 9 2e 1p @3g,2 2ee @42,1 51 @5,2 -30 @3g,1 5a 1p @3m,2 -12 @6,1 5u @30,1 -3l @67,2 1x @47,1 5x 9 2e @v5,3 -c6 \
@f,1 5j @k,2 -3b @k,3 -1d @k,2 4x @k,1 6t 1o 9 2h @a,1 -97 @37,1 8m @3r,1 5l @3c,2 -8u @5,1 dd 2d 1x 9 2e 1y @g,1 -nf @2,1 @k,2 4v @d,1 @1b,3 @6,1 -87 \
@l,1 87 @8,1 5w 1x @r,2 -3a -j1t -32y @4h,1 384 1n 2i 1o @5,1 c @2,1 3f -fw1 -3bv @4e,3 1n 1i 2d @3c,1 318 -m80 -318 -ncosu 3b8 1i -qxu2o 7 -p72 -3bf \
@3e,2 2 3 2k 5 6 7 8 2l a b -8zul7 1jv @2,1 1q b -asgpn 2y @2,1 1s 2m a -77b1e -2q -8zx5u 4y -8zyjt -37 2l a m @d,1 -20 @2,1 1t @5,2 2z @2,1 1v 2m a @i,1 \
@k,2 53 @k,1 -38 8 2l q @10,2 c @2,1 1u @5,2 3e -cl2u3 1x 2m q @j,1 -2t @2,1 5n -asko9 -3l 2l q @10,2 -2o @2,1 1y m @i,1 3h @2,1 21 2m -asjaa -2u @h,1 28 \
7 x 2l a y @h,1 -d1 @1j,2 @5,2 31 @o,2 @1o,3 -2p @2,1 5a @1o,1 -3a 2l a 13 @d,1 -2d @2,1 1z 13 @11,1 33 @2,1 23 @28,4 @16,1 5h @16,1 -3c x 2l q y @e,1 -8 \
@2,1 22 @2,1 3l 2m -cl5eq -o @f,1 2e 2l q @u,2 -37 @2,1 26 @2,1 3r @e,2 -k @e,1 2m 6 17 8 2l 18 @c,1 -8y @2,1 64 @e,2 -u @e,1 2k @b,3 -3p -edoyj 6h @b,2 \
-r @b,1 2u 8 2l 1f @a,1 8 @2,1 7u -cl5ex -v @8,3 -1z @2,1 8n @8,1 -p 17 x @u,2 @8,1 -h9 @2,1 6w @a,1 -m @8,3 -1h @2,1 7i @8,1 -g x 2l -g6b2z 31 -edrjd 99 \
@5,2 -2s @5,1 9a 5 6 2n 7 8 2o -77dtc -1gi -77f7b 1l 2o -8zzxs 2b @5,1 1p 8 -8zzxz 59 @2,1 4b 7 8 -5euha -c1 -77glq 44 8 @3,1 7d @2,1 4n 2n 7 x @o,2 -b9 \
@o,1 1u @5,2 2j @5,1 1z x @r,1 5h @2,1 50 7 x @m,1 -d8 @o,2 -902q6 82 6 2n 17 @19,2 -n -asm2f 55 @2,1 bo 17 @d,1 -bx @2,1 j7 @e,2 @9,1 -d7 -cl86v j5 @b,2 \
-cq -103y -2vy 2k @3f8,4 2l a 1p @42,1 1yr @5n,2 @5,2 36 @2,1 27 2m a @5q,1 @5s,2 5r @4a,1 -3g 2l a 1s @d,1 -2t @f,2 @5,2 3b @2,1 2d @4r,2 -2r @h,1 2h 1o \
2l q @a,1 -v @41,1 69 @c,2 -f @c,1 2x 2l q @9,1 -3z @2,1 6r @4c,1 -9 7 1x 2l a 1y @m,1 -di @y,2 @d,1 3g @o,2 -9 @o,1 2r 2l a 25 @c,1 -3h @c,1 2m @2,1 3m \
@e,2 -2 -cl6sp 33 @t,2 @13,2 -1t @2,1 7f @13,1 -2 @8,3 -1i @5c,1 8h @5c,1 8 @1jw,3 @5y,3 -ba @2,1 8e @j,1 -a @5s,2 -23 @g,1 9e @e,2 @6,1 2o -ujt -354 \
-hyx7t 3af 17 1x @9,2 -ab @f,1 8r @9,1 -1w -rzd -36z 5 1n 2n 7 1o @4r,1 280 @4g,1 50 1o @3,1 8c @2,1 69 7 1o @5a,1 -fd @2,1 5g @4o,1 9e 2n 7 1x @d,1 -8l \
@2,1 66 @50,1 ac 7 @c,1 -b7 -asoum i9 @z,2 17 @a,1 -2d -xbr -33o -claz2 39n -xce -39n 3 2k @s2,4 @1q,2 2yj @1q,1 96 -g6b3d -2o -rzd -351 2d @1v,1 3a1 -rzd \
-3a1 -rzd 0 -xce 0 -s0e 0 1 2 2p 4 5 2q 7 2r 9 a 2s c d 2t f 15 2u @sw,1 1rc @25k,2 @5,2 @25p,7 11 f 15 2v @a,1 @27x,3 @5,2 @h,2 h @h,3 @25g,2 2t @25s,3 \
-1k @25s,3 @22e,2 @c,2 @b,3 @24k,3 @b,4 12 g d 2t @25y,2 @2fl,2 12 @263,5 2t @263,3 y d 2t @24a,3 z @262,2 c d 2w f 15 2x @13,1 -57 @29u,4 15 @24f,3 @2b,3 \
2y @2fu,3 @e,5 @1w,3 2w @1x,3 -1m @1x,4 p @28,5 @255,4 q g d 2w @20,2 @269,2 12 @24,2 2w @vs,1 16 @2,1 z d 2w @285,3 @22,3 2s c i 2t @264,3 -4x @25v,5 \
@8,2 @25v,5 2t @xs,2 -l @1ro,3 @x5,1 @1x1,2 1t g i 2t @1vs,3 z @266,5 @vu,1 2b c i 2w @10,3 -5n @10,3 q @8,3 -u @8,3 r 2w @13,2 -m @1xa,4 @2tv,2 1v g i \
@17,3 29 @1qb,2 -h @2,1 2c j a 2s k d -ljwit -73 @2h9,2 @26u,2 -l @2hk,3 @b,2 -1y @26t,2 d @yc,1 -l @2,1 2b 2s @26u,3 -1h @2,1 2d @9,1 -m @8,3 b @2ts,3 -l \
a 2s @26o,3 -55 @2h6,3 -q @8,3 g @2,1 2e @8,1 -p 2s @1w0,2 10 @1rc,3 @5,1 f @1rc,2 9 a 2z c d 30 f 15 31 @4pr,2 @64,6 @5s,4 15 @80,4 @b,4 12 30 @64,3 -1o \
@64,4 @8,3 -t @3m,1 @45,3 g d 30 @3l,1 -1d @4u,2 @5,2 17 @2,1 10 d 30 @8b,3 10 @3v,1 18 c d 32 @1f,3 -5h @1f,4 q @2cn,3 @b,2 -1u @16,1 @b,5 13 32 f 11 \
@a,1 -1r @1i,3 s @8,3 -v @2,1 13 @8,2 g d 32 @5d,3 11 @7y,2 d @1i,1 -f @2,1 29 2z c i 30 @5z,2 -5a @27h,4 @64,2 1u @b,3 -n -p52e1 @15f,3 -x @5,1 1x @6f,5 \
2a @6f,2 -g @23e,2 c i 32 @j,2 -5y @j,1 @1uo,3 -w @o,2 @b,3 -q @6,1 @1on,3 -y @5,2 @z,4 -p536l 2c @z,2 @1z,2 2f j a 2z @73,3 -7c @73,4 -k @2dl,2 @b,3 -20 \
@286,2 @b,2 -j @2,1 2f 2z @15y,2 -1n @27t,2 @5,2 b -ncjft 1y a 2z @6m,2 @4rd,2 1r @5,2 h -ljywh 1t @b,3 y @6,1 @4nv,2 f 2r 9 q 2s c r 2t @27,2 -d0 @3m,4 \
@22x,2 1v @b,3 @a1,2 @1s3,3 @2n,2 1y @270,3 @2be,3 @a0,2 c @am,4 -3p @l,7 @b,3 -o @3j,4 @26w,2 21 @w,5 @1z3,2 -h 2s c t @1i,3 -37 @1ta,4 @m,3 2t -p51ll -o \
@1qs,2 @18h,2 o @18h,3 t @19,3 @1ya,2 23 @1rl,2 2w @3,1 1e -qxnq1 12 @k,2 q -p53z5 25 j q 2s @3w,2 @1yd,2 @224,3 9 @41,1 20 2s -ncind 11 @2,1 2b q 2s \
@3q,1 -3n @2,1 2c -nck8h 3a 9 q 2z c r @74,3 -d4 @2m,4 @28x,2 20 @b,3 -p @28s,2 @1vl,4 24 @1m,2 @214,2 21 c r @6y,3 -3z @2o,2 @2t,4 23 32 @29,1 -s @29,6 \
23 2z c t 30 @d,1 -3k @d,2 @2,1 1f @f,2 1v @f,1 29 c t @9,1 -4h @2,1 2j -p536p 20 j q @6x,3 -39 @2r,1 @1za,2 8 -p54rt 36 q 2z @2o,1 -1a @2o,1 2j @2,1 3i 7 \
33 9 a 34 c d 35 f 15 @1v,1 -my @bh,2 @gk,2 @8,3 @cv,3 @25,1 s 35 @9e,4 @9p,3 -v @ai,2 g d 35 @d6,3 @bg,2 17 @bg,4 2c c d 36 @10,3 -5s @10,3 t @u,5 36 \
@6,2 -s @76,2 @au,4 1y g d @aj,3 2a @12,2 -e @bi,2 34 c i @1u,3 -5q @be,2 @c7,4 1z @b,3 -r @4l,6 22 g i @y,1 -1f @2,1 2f @44,1 -f c i @1l,3 -3v @l,4 @5z,2 \
22 36 f -qxnpx -u @5u,2 @5,2 @212,2 25 @5z,3 @5c,2 j a 34 @by,3 -55 @4s,1 @2jt,2 -j @4x,2 d @bp,2 34 @6,2 q @6,1 22 @c0,4 25 a 34 @bp,2 -5n @bp,1 1w @5,2 \
i @5,1 20 34 @5f,1 w @5d,1 2k 9 a 37 c d 38 @1z,2 -ev @30,4 @40,2 1y @b,3 @24,2 @ae,3 @3b,2 21 g d @30,3 2c @40,2 -d @2na,3 d 39 @j,2 -66 @o,3 @2s,1 @o,3 \
39 @6,2 @4u,2 22 @5,2 @3e,2 25 @z,3 -1g @3z,3 -d 37 c i 38 @h,2 -3r @91,2 @5,2 @4l,2 25 38 @8e,1 -x @2,1 15 @3u,2 s @o,1 26 c i @19,3 -47 @i,1 26 @271,2 \
@2,1 19 @h,2 20 @h,1 2a j a 37 @3s,2 -5g @2io,2 @5,2 e @3x,2 37 @94,1 m @2,1 2m a 37 l -nck8d -3p @3x,1 24 @3u,1 j @2,1 31 33 9 q 34 c r @6m,3 -ct @5q,2 \
@1c,1 -12 35 @3,1 1b @2,1 14 @1y,4 27 c r 36 @a,1 -4b @c,2 @2,1 1c @1v,4 2b 34 @b4,3 -41 @26p,2 -qxpb5 @237,3 -2g @5,1 4z j q 34 @b4,1 -3f @1y,1 2k @2,1 \
3d q @1s,1 -19 @2,1 6m 9 q 37 c r @s,1 -fm @by,2 @u,3 @8,2 -2c @12,3 2b 37 @13,2 -22 @6,1 58 @5,2 -2q @1fi,2 j q @13,1 -3m @2,1 6h -p56cx -18 2q 17 2r 9 \
18 2s c 19 @v,1 -hv @2,1 2k @270,3 @8,2 -2d @2,1 2m @8,1 21 2s @1gi,2 -1i @10,1 4y @1ox,3 @5,1 57 j 18 @13,1 -3k @2,1 6e @15,1 -1i 9 18 2z @g,2 -9q @g,1 \
@1mr,3 -2l @5,1 52 2z @1w,2 -1t @6,1 5i @5,2 -32 @1he,2 @1hc,2 -3t @t,1 5j 2r 9 1f 2s @e,2 -8t @1p7,2 @5,2 @1mp,2 61 -sq9up -1z -qxqwh 5h 9 1f 2z @7,1 -6z \
@2,1 2q -uivz5 4g @b,1 6f 17 33 9 18 34 @p,2 -kp @p,1 5d @5,2 -2w @5,1 5o @b,3 -28 @6,1 69 @27z,4 2i @1l,1 6k 9 18 @44,3 -co @f,1 62 @f,1 -3b @16,1 3r \
@16,1 6e 33 9 1f @7,1 -58 @2,1 7w -sqd0x 5y @1ik,2 -7c -j1t -30x 5 2q 1i 7 2r 1j a 2s @21d,2 24a @259,2 @5,2 k @21i,2 2s -jrdkp 16 @2,1 2c a 2s @25e,3 2c \
-jrf5s 33 1j a 2z @l,2 -48 -jred5 1s @5,2 m @5,1 1v 2z @o,1 14 -ljzp5 2k a @223,2 -4c @2,1 2j @q,1 39 2r 1j q @d,1 -38 @2,1 65 @21q,2 -22 @2,1 6s @b,3 -5p \
@1yl,3 -25 7 2r 1m a -hyufb -dr @2,1 5t @21h,2 -2h @2,1 6a @b,3 -4j @2,1 6b @b,2 -2l @2,1 6x @n,2 -jrgjr -3e -hyvta 4h @5,2 1u @5,1 5c 1i 7 @2c,3 34 @21,1 \
-l9 @1b,1 2l @2,1 35 a @1m,1 -1t @21i,3 a @9,1 -4x @2,1 69 @b,2 -1u @1r,1 72 @q,2 -ncltl -4l @1ph,2 @5,2 1c -ncneo 63 7 33 @1r,3 -gz @1d,1 70 @1d,1 -2s \
@1i,2 26 -jrhxq 51 33 -jrgjy 3x -lk2oe 6y 2q 1i 17 2r @t,2 -fu @y,1 5r -nclts z -p57y8 9l 17 @g,1 -4j -p72 -33u @h,2 @9,1 35o -m80 -35o -p72 0 4 5 3a 7 3b \
9 a 3c c d 3d @e6,2 271 @et,4 @ff,2 24 @b,3 @rv,2 26 @it,3 -qxoih 27 @it,4 26 c d 3e @d,2 -43 @d,1 @i,3 -10 @i,2 3e @f5,3 17 g -qxpb1 u @od,2 3c c i 3d \
@b,1 -49 @d,2 @fk,2 @81,1 @fy,3 @6,1 -28 @89,1 @cr,2 2b j a 3c k -p54rp -3c @fk,1 29 @b7,1 f @2,1 2w a 3c @di,1 -11 @2,1 2y @91,1 3a 9 a 3f c d 3g @1p,2 \
-eo @1p,1 2a @ff,2 @2,1 16 @1o,2 27 @1o,1 2d c d 3h @a,1 -4i @2,1 1a @1f,1 17 @1f,1 2c 3f @9u,2 -2d @2ij,3 @5,1 -2i @20v,2 j a 3f @1j,1 -3j @2,1 2z @ai,1 \
35 a @1i,1 -10 @2,1 73 3b 9 q 3c @n,2 -gk @n,1 56 @5,2 -2m @5,1 5h @b,3 @y,2 5y @5,2 -35 @5,1 6e @bf,2 -40 @u,1 67 9 q @1l,3 -bo @dd,2 @5,2 -30 -sqbfl 6b \
3f @bl,1 -33 @b7,1 38 @n,2 34 -qxshd 6o 7 3i 9 a 3j c d @l,1 -oc @2,1 2k @s,1 2j @s,2 -2e @2kw,2 3j @6,2 -2u @y,1 5t c -uivyx -2v @5,1 69 @y,2 -3w @y,1 61 \
9 a 3k @i,2 -b2 @d,1 5s @i,2 -2r @5,1 6a 3k @6,2 -3i @6,1 6u @1o,1 -3g j -sqd0p 33 @q,1 6l 3i 9 q 3j @b,1 -d8 @2,1 3b @2,1 3m @df,1 6v @20g,2 -6v @5,1 cd \
3a 17 3b 9 18 @e,1 -im @2,1 7e @b,1 6h @g,2 -78 @5,1 c9 3b @6,2 -4c -j1t -370 -wbi41 3bh 17 3i @9,2 -5p -j1t -35s @9,1 3b0 -fw1 -3b0 5 3a 1i 7 3b 1j a \
@9p,1 2ou @2,1 73 @9r,1 -1y 1j -p57y1 1r @ap,1 60 @9l,1 2d 7 3b 1m -lk2o7 -4i @aj,1 5e @a0,1 22 -p72 -371 1i 7 3i @g,1 33n @2,1 6b -m80 -39y @a3,2 -m8e 0 \
2p 4 2c 2q 2d 2r @fx,2 2xy @22,1 d0 @1s,2 -6p -j1t -349 @1s,1 3bt 2d @3,1 -2m -fw1 -397 -fw1 @r,3 -fwu 0 2 2p 2k @1jh,4 2l a -edoyj 2hm @2,1 6t -edrjd 5 \
2l a -g6b2z -11 @2,1 7o @8,1 f @h,2 @6,1 u @6,1 9d 2l -hyx7f -1m @5,1 77 7 33 @l,3 -h3 @2,1 8o @a,1 u @f,3 -g6dnt 81 33 -hyx7t -2 -rzd -3a6 2q 17 @6,1 3bu \
-rzd -3bu -rzd 0 5 2q 2n 7 2r -asm2f 2vs -cl86v 89 @2,1 7r 7 -asoum -8r -103y -331 2n 7 -edubb 3ag -xbr -3ag -103y @1m0,3 2k @de,4 @1d,2 395 -ujt -395 \
@12,2 @2,6 @1mk,4"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block095
