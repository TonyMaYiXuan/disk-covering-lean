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

/-! Deterministic central-range partition subtree with 3083 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block004
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 8), (267857142857 / 500000000000)], ![(723 / 800), (1 / 4), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9495, String.intercalate " " [
  "2a 0 21p 2gw 1 3 g 0 3wr 4xs 1 5 w 2 76epz5rz cre66i9s 0 1iz 1z4 1 9 1s 2 vj5iyvt 1lf9rta8 2 3oa3va8r 6dp3394w 1 b 1s 2 7fmym9u9 @i,2 805 9vk 2 \
73bz3gf7 @6,1 2 q5chhih 19xtf1ts 0 38l 3y8 1 7 w 1 d 1s 1 f 1s 0 fgd jr4 0 ftn jr4 1 p 3k 1 r 3k 2 7h6c24in @u,1 1 t 3k 1 v 3k 2 wvlsc85 @1i,1 0 wkh 13i8 \
0 w77 @3,2 ut zk 0 8df 9vk 0 gk7 jr4 0 gxh jr4 1 h 3k 1 j 3k 2 1du3gt55 2jvmu3nk 1 n 3k 1 l 3k 0 y1l @u,2 xob 13i8 1 1b 74 0 8qp @x,2 har @x,2 ho1 jr4 2 \
74vcjb3l @2r,2 zip @l,2 ys5 @3,2 713 7wg 1 11 74 1 13 74 0 yev @x,2 x 74 1 z 74 2 7e3l6f5v @2i,2 19 74 2 71slnlqt @6,2 15 74 1 17 74 2 1sziur43 36ujjmkg \
0 6nt 7wg 1 1h 74 1 1j 74 0 wxr @10,2 1f 74 1 1d 74 1 1r 74 1 1l 74 1 1n 74 1 1p 74 2 3qz0e0xf @50,1 2 p2l2sft @4o,1 2 qoq6u1t @3,2 xjtx0wb @5c,2 \
7bsj0n5b @50,2 7a95ksgx @3,2 78ps4xsj @2l,2 e8t fsw 0 1xqx 270g 0 dvj @6,2 1y47 @6,2 1yhh @3,2 1yur 270g 1 3j e8 0 1 2 3 4 5 -gba5e 9y 6 -i2hpe 1p 7 \
-i2hp9 y -i2ihu 1s 8 5 -g9xd5 -1c -i14x5 27 5 -g8k6p -i -hzrqp 2h 4 5 9 -gcopu -5j -ge3aa z 9 7 -i3w9p x @o,1 1z 7 -i5au5 -y -i3x2a 25 8 5 -gbbxl -1j 9 \
-i2jhl 2e @2,1 19 5 -g9yr5 -1p 9 -i16b5 2j a -i16b1 1a -i173l 14 3 4 b 6 7 -jtp99 -8h -jsbhe 20 7 -jv3tp -10 -jtq1u 25 6 7 -lmbdp -y -lkxlu 27 @5,2 -12 c \
-lkxlr 28 -lky02 15 8 b 6 -jsch5 -2m @2,1 17 6 d -ljk11 1d -ljkmh 13 @5,2 4 @5,1 14 b 6 -jqzap -2s a -jqzal 19 -jr035 14 6 @6,2 b @6,2 a -ljlf1 6 -ljm7l \
15 4 b 9 @1o,2 -95 -jv4ma 26 7 -jwie5 -10 @5,1 27 9 7 -lnpy5 -11 c -lmc67 2b @1o,1 16 @8,2 -2c @8,2 2e -lmcki 16 8 b 9 d -jtr1h -2n -jsd2h 13 @5,2 6 \
-jtrmx 14 9 d -lkylh 7 -lkz6x 16 d -lmd5x 4 e @c,1 16 @8,1 1d b 9 a -jsdv1 -46 @1x,3 -jtsfh 7 -jsenl 14 9 @23,2 a e @c,1 16 @26,1 1e a e @k,1 -19 -lkzzh \
1d e @i,1 -7 @b,2 2 f 4 5 g 7 -ge3a5 -f8 -gcpia 1z 7 -gfhul -w -ge42q 25 g @5g,2 -14 -i5bmq 26 7 -i6pel -y @5,2 8 5 -gcqi1 -1g g -i3y21 2f d -i3y1x 1a \
-i3ynd 14 5 g -gbdbl -2r @2,1 1b g a -i2kvh 18 @5p,2 a -i3zfx 9 -i2lo1 14 4 5 h @1c,2 -8u -gfin6 25 7 -ggwf1 -x @5,1 27 h 7 -i83z1 -17 -i6q76 2b @5,2 -13 \
-i84rm 2d 8 5 h -ge52h -1h -gfjmx 1c h d -i5cmd 14 -i5d7t 16 d -i6r6t 7 @5,2 5 h a -gcrvx -2t -gcsoh 13 a -ge6gd b @5,1 14 h @1o,2 3 -i408h 15 a -i5e0d 9 \
i @6,2 @2,1 1c f 4 b g 7 -jxwyl -au c -jwj6n 2b -jv50i 15 @8,2 -29 @8,2 2d -jwjky 16 g 7 e @a,1 -2c -lp4il 17 c -lnqqn 17 -lnr4y 17 @b,3 -2e -lqj31 17 c \
-lp5b3 19 e @o,1 19 @e,1 1a 8 b g d -jv5lx -3z -jv67d 16 d -jwk6d 5 @5,1 17 g d e @c,1 4 @6a,1 1b e @a,1 -4 -lmdrd 1d d e @i,1 -19 -lnrqd @b,3 -3 @b,1 1c \
b g @6g,2 -46 j @5z,1 16 -jtt81 1d a j @9,1 -16 -jv6zx 1c j @9,1 -6 @b,2 g a e @c,1 -17 @6m,1 1e e @a,1 -7 k @6n,2 -ll0s1 p a e @o,1 -1x l @71,2 -lmejx o \
e l @i,1 -u @2,1 p l @i,2 m -ll0rz p -ll169 m 4 b h 7 -jzbj1 -ce c -jxxr3 2d -jxy5e 18 7 -k0q3h -2c c -jzcbj 2f @8,2 h 7 e @i,1 -2j n @3m,1 18 @2,1 m \
@3o,2 o e @g,1 19 -lp5pe 1b 7 e @r,1 -3t o -lrxnh 18 @2,1 n c e @x,1 p -lqjvj 1a @k,2 0 @k,1 @48,3 h @43,2 -3y j -jwkrt 17 @2,1 1b d j -jxyqt -16 @2,1 1b \
@b,2 -3 @b,2 h @46,3 -1a @46,1 1c e @c,2 n -lnsbt 1c @2,1 p d e @o,1 -1y o -lp6at 1c @2,1 o e o @i,1 -q @2,1 o o @i,1 o p -lnsbr p -lnsq1 n b h a j @3y,1 \
-5h @4o,3 -jv7sh -6 n @4p,2 @5,1 p a j -jwlkd -1v o @f,2 @5,1 p @h,2 -t o @3,1 @h,3 h a e n @g,1 -1z @2,1 p n @4v,1 p q @4y,2 @5,2 e @13,2 -1i m -jv7sf p \
-jttm9 m n @51,2 3 @51,2 m -lmfcf 3 -lmfqp n a e o @1d,1 -2l r @1g,2 @2,2 o q -lnt4d -1 @2,1 p @5,2 0 @5,2 e o @13,2 -1i -jv86p n @5,2 2 @5,2 o @13,2 2 \
@13,2 @5,4 o 1 s 3 4 t 6 7 -ndixp -hi c -nc55r 2c -nc5k2 16 7 u @hw,1 -2e @b,1 19 c -ndjq7 15 @b,1 17 6 7 v @a,1 -27 w -p4qhp 19 @2,1 j c -p4ra7 n @f,1 \
18 7 v x @f,1 -2j -nexi5 k x -p6525 p y -p6523 l -p4qvx 1b @k,2 -n v @l,1 19 -p4roi 1c 8 t 6 d -nc65h -41 @iq,1 16 @5,2 2 u @6,1 17 -nc6qx 1d 6 d v @a,1 \
-13 @2,1 1e v @a,1 -6 @2,1 1f @b,3 -1e @2,1 1d @b,2 -5 @b,2 t 6 @h5,2 -49 u @h5,3 1f a u @9,1 -1b @2,1 1e u @9,1 -8 @b,2 6 a v @a,1 -12 -nc7jh 1g v @c,2 \
w @3,1 1g @2,1 n a v @c,1 -21 x @3,1 1f @2,1 n v x @d,1 -u @f,2 @5,2 t -nc8c1 o 4 t 9 7 u @k3,1 -c5 @3c,1 @43,3 16 -ndk4i 18 7 u @eg,1 -2h z @c,1 18 \
-ngc2l m c -neyan n u @kk,1 19 @h,1 1b 9 7 v 10 @g,1 -3q y -nexi3 l -nexwd 1b 10 @47,2 -m -p65gd 1b @5,2 -q @5,1 1c c v @19,1 -n @4f,1 1c v @v,1 -2 @4f,2 \
7 v z @u,2 -3z @u,2 y -ngc2j -q @5,2 z y -p7jmj @z,4 @5,1 @z,5 @1u,1 -m -p65un @z,3 -1 z @10,2 @2,1 n 8 t 9 d u @mb,1 -4o @4s,1 1c u @m6,1 -4 @5f,2 d u \
@g7,1 -1c -ndkpx 1d @b,3 z @c,2 @2,1 n 9 @5i,3 -1t 10 @5u,2 -p4s9x m @5l,2 -q 10 @3,1 1e @i,2 d v z @v,1 -21 @2,1 n z @i,1 q 11 @3,1 n @2,1 p v @13,2 -1f \
@l,2 z p -nc6qv r -nc755 o p -p4svb 0 -p4t9l n t 9 @6c,3 -5j @5j,1 @6c,3 -7 10 @6d,2 @2,1 o a u @gs,1 -1z z @f,2 @2,1 o u z @60,3 o @5,2 r m -nc8bz o \
-ljmlt m 9 a v 10 @k,1 -2f @6m,2 @5,2 s 11 @s,2 @2,1 p v @19,2 -1j @6p,2 10 @s,2 s -nc8q9 n @5,2 1 @5,2 a v @1i,2 -2p 12 @x,2 @2,1 q z @x,2 2 @6,2 @5,2 \
-2 13 @6,2 @2,1 b v z @v,2 -1u @v,1 m @5,2 2 @10,2 @b,3 5 @1b,7 3 4 14 6 7 15 @c1,2 -cp y -p4qhn @bk,3 w @6,2 -l @6,1 1c y -qxcm3 -r @5,2 c 15 @bw,2 @2,1 \
1d 15 @6f,1 -3 @2,1 1e 7 15 x @82,2 -43 @u,2 @87,3 @5,2 x @u,2 -l -qxd0d @z,4 @5,2 @z,3 -m @8i,2 @z,2 -1 x @3,1 1d @2,1 m 6 7 16 w @n,2 -4f @s,4 -s @5,1 \
1d @b,3 @13,2 1d @5,2 -t @5,1 1e c 16 @13,2 w -qxden 1e @2,1 l 16 w @12,1 -n @14,2 @5,2 t 17 -p4rog l -p4rvm p 7 16 @23,3 -5k @10,4 @1b,3 @b,3 -m @16,2 y \
-spyqj @1b,5 x @17,1 -l @19,2 x 18 @4,1 s @2,1 p @5,2 -3 @5,2 16 @2o,2 -1c @1f,2 m @1f,2 x 17 -qxdsw 4 -qxe02 p @5,2 -3 @5,2 8 14 6 d 15 @9s,1 -5f w \
@96,1 1f @9v,2 15 @95,1 -r w @fh,2 @9v,3 15 x @d,1 -24 @f,2 @5,2 t 19 @6,2 @9v,2 15 x @9v,3 m x @9q,2 t @9v,4 -1 @9v,1 o 6 d 16 @1c,2 -2f 1a @s,4 w 18 \
@4,1 4 @ay,2 @5,2 -4 @5,2 16 w @t,2 -1g @y,7 @b,3 6 @6,2 @5,2 -2 @5,1 p d 16 x @16,2 -2v @v,2 @5,2 @10,3 x @16,2 3 1b @7,2 @2,1 c 18 1c @4,1 -f @2,1 b \
@5,2 f -qxeed b 16 @2i,3 -1r @19,4 @1k,3 @b,3 @1k,8 14 6 a 15 w @a7,1 -5n @ap,2 @5,2 u 19 @av,4 15 @iv,2 -1k @bm,1 n w @a6,2 u @ab,4 0 @5,1 o a 15 @j4,2 \
-2s 1d @r,4 x @x,2 3 @2,1 r @5,2 -4 @5,2 15 x @s,2 -1k @x,7 @b,3 6 @6,2 @b,5 6 a 16 w 1a @ds,3 r @5,2 @11,2 q w 18 @4,1 4 1e -p4tnx r @2,1 c 18 1f @4,1 \
-g @6,2 @5,2 f @5,2 16 @2i,3 -1w @1a,4 -1 @5,2 @b,3 8 @b,7 a @5b,3 @19,1 -2w 1b @1l,2 @y,2 1a 1c @6,1 @19,3 1c @19,4 x 18 1b @5,1 -8 @7,2 1b 1g -p4tnv f \
-p4u25 p @5,2 -d @5,2 18 1c @7,2 -15 @c,7 @b,3 -a @b,7 16 @3o,3 -2l @3o,7 x m -p4ugf 7 18 @7,1 p @2,1 s m 18 @9,1 -t @2,1 r @b,2 -3 -p4uup s 4 14 9 7 15 \
@n1,3 -ei @n1,7 10 @cg,4 1c y -qyr6j @eu,2 1d c 15 @mb,1 -m 10 @c5,1 1d @2,1 m @w,2 @dr,4 @5,2 r @cc,5 7 15 @nd,3 -5h @16,1 1d @5,2 -r -p7k0t 1c z @16,2 \
-n @e2,3 @5,1 -s -qyrkt 1e c 15 z @1c,1 -l @2,1 m z @1c,1 r 19 @1f,2 @2,1 o 15 @nv,2 -1b 17 -p668w n @1c,1 o z @dj,2 3 @6,2 @5,2 -2 @do,2 9 7 16 @2o,3 \
-5a @1d,5 @f4,2 10 @fa,2 -n 18 @7,2 @2,1 p @8,2 -1i @8,3 -spz4t p c @u,2 @1k,1 -19 1a @1p,4 10 @fj,2 4 @fo,4 -4 @fo,3 10 @1n,2 -1b @3a,2 @fg,5 @b,3 @fr,8 \
7 16 @3f,3 -5o @3a,2 @5,2 -t 1a @6,1 1f @2,1 o z @1x,2 -1c 18 @9,2 @1x,2 y 18 @i,1 -1j @b,1 o @b,2 s @b,1 o c 16 z @26,2 -18 @26,2 @5,2 -2 @5,2 z @26,2 3 \
1h @27,2 @2,1 b 18 13 @4,1 -e @6,2 @5,2 e 1i -spzj2 b -qxdlr r 16 @4f,3 -2c @2c,7 @4q,4 @6,1 q @b,4 q 8 14 9 d 15 10 @f2,1 -5g 1d @h0,3 q 10 @hy,2 2 @6,2 \
@5,2 -3 @i3,3 10 @f0,2 -1f @h0,7 @b,3 5 @h0,8 15 z @16,2 -2t @v,2 @5,2 -2 @5,2 z @16,2 3 1h @7,2 @h0,2 19 13 @4,1 -e @h0,2 @5,2 e @b,2 15 z @h0,9 p @b,3 \
4 @hb,7 9 d 16 10 @ig,2 -2j 1j @ia,3 b 1a 1k @1a,4 @5,2 f @5,2 10 18 @i,2 -8 @7,2 1j 1l -qxeeb f -p4sh1 p @5,2 -e @5,1 q 18 1k @7,2 -14 @c,6 p @b,3 -a \
-qxelh @b,4 @5,1 q 16 @3o,3 -2g @24,7 @3z,4 18 @2m,2 @2,1 r p 18 @9,1 -t @2,1 r @b,2 @48,2 r d @76,3 @3v,2 -3n @23,2 1h @1b,2 e @1y,2 @1r,5 1a 13 @7,2 \
-13 @23,7 @b,3 -b @1y,2 @23,4 p z 18 @10,3 -y @d,7 @b,3 @o,7 q 18 @10,3 -15 @c,7 @b,3 -c @b,7 16 @5i,3 -2g 1a @33,3 q p 1a @9,1 -s @2,1 q @b,2 @3n,2 r z \
@3f,3 -n -qxezr @3f,3 @c,3 p 18 @9,1 -t @2,1 q @b,3 -qxfe1 r 14 9 a 15 10 @mg,2 -6f @l4,2 @5,2 -3 @jt,2 10 @ml,3 1j @c,2 @ji,2 19 1k @6,1 -f @6,2 1k @3,1 \
e @iy,2 c -nc7xp @9n,3 @it,2 -2k @y5,7 @b,3 @mx,8 a @9n,3 @13,1 -2t 1h @1c,4 1d @zk,2 -e @6,1 b 13 @lc,2 @1c,4 o z 19 1h @a,1 -y @1m,5 1h @kv,4 o @5,2 -c \
@5,2 19 13 @7,2 -13 @l7,7 @b,3 @n,5 @b,3 15 @10p,3 -2j @2k,6 o z m 19 @111,2 @la,2 19 @la,2 @ll,3 19 @9,1 -s @b,4 -2 @ll,1 r 9 a @az,3 1j @2a,1 -3a @1c,2 \
b @1c,2 1j @n5,a 1a 1k @7,2 -14 @c,6 o @b,3 -9 @b,4 -e @5,2 @bn,3 @8,2 -x @10,7 @1b,5 q @o,5 18 @1b,8 @c,2 q @b,3 @p3,9 10 m 1a @p4,2 @2z,1 s 1a @3a,3 r \
m 1a @3a,3 @b,4 @3a,2 10 @p7,3 -l @c,2 18 @a,1 @p7,3 @pi,5 @b,6 a @c8,4 @1l,2 -3q @1q,7 @69,5 @3z,7 @5y,3 @3z,7 @69,6 @b,6 @ce,3 @8,2 -y @3o,6 q @b,3 -b \
@b,7 18 @10,3 @t2,2 @c,6 @b,3 @n,8 16 z @3o,3 @3z,2 r 1a @2z,1 @6y,2 s @b,3 @3c,3 @b,2 @3c,3 z @3o,3 -m @3z,f @y,3 s f 4 t g 7 u k -lp4il -jw @2,1 m k \
@1fw,2 n -nexwd 1a @5,2 -o -ngcgt 1a c u -lnqqn -m -neyan 1b u -lnr4y -2 -neyoy 1c 7 u l @r,1 -3w @1sn,2 l @t,3 @o,1 1b y -nhqmz -p @5,2 c u -lp5b3 -m \
-ngcv3 @t,3 -1 l @u,2 @2,1 n g 7 v @1l,3 -4j @s,3 @5,1 @s,2 1c k @u4,2 -o @u4,2 @1hm,3 @5,2 @1hm,3 -l k @ty,1 1b -p7kf3 n v k @12,1 -n @14,2 k -p668y p \
@tx,3 -p66g2 o 7 v l @1y,2 -5d @16,2 @5,2 -q @5,2 l y -p8y6z @1b,2 1d @5,2 -r -p8yl9 1d c v l @2d,1 -l @2,1 n l @1c,1 o 11 @1f,2 @5,2 v @2l,2 -1a 17 \
-neyow n -neyw2 o l @1i,2 1 @1i,2 17 -p7ktc -1 @5,1 p 8 t g @1j7,3 -5d k @1j8,2 @1id,2 u k -lkz6x -r -lmdrd o k -ndlbd q @2,1 n d u l -lnrqd -1z @2,1 o l \
-nezad p 1m @3,1 n @2,1 o u l @o,1 -1e @q,2 l p -ndlbb p -ndlpl n @5,2 1 @5,1 o g d v @1f,2 -2k 12 @1g,2 @2,1 p k @1jt,2 1 @qo,2 @5,2 -2 -p66ud p v k \
@t,2 -1e @s0,1 @y,3 0 @y,2 k @ky,2 3 @oc,4 @1k4,2 o d v l 12 @1w,1 -2r @23,2 @5,2 -1 @5,2 l 11 @14,1 1 1n @17,2 @2,1 b 11 1o @4,1 -d @2,1 c @5,2 d @5,2 v \
@2i,3 -1q @1f,2 @1k,5 l @1f,2 2 @1k,3 -p67fr @1k,2 p t g a u k -lkzzh -5l @2,1 o k 1m @lk,2 @1kk,2 @5,2 -2 @k8,2 u @22t,2 -1j @1x8,2 @1le,2 n k @in,2 4 \
@1ks,8 u l 1p @11,1 -2n @2,1 p 1p -lmejx 0 @1yb,2 l 1m -ndm3x 1 @2,1 p @5,2 -1 1o @6,2 @2,1 c u l @19,2 -1u @1yh,3 @1ym,4 l @1e,7 @1l6,3 g a v k @1m5,2 \
-2k @27,2 @5,2 -2 1q @1lz,3 c k 11 1r @5,1 -a @7,2 @5,2 d @mx,2 11 @i,2 -d @6,2 1q @e3,2 d @ml,2 @fj,3 @5,2 v @30,3 @ls,7 @3b,4 @1ms,2 @oc,4 11 @6,2 \
@ik,2 a @62,3 1n @1a,1 -3i @2w,1 d 1n @3,2 1g -ndm3v @o7,3 12 @3a,2 -11 @3a,2 1o @c,2 @1o,2 o @5,2 -c -ndmi5 @6n,3 1n @1w,2 -z @d,3 @og,2 @5,2 @b,3 @or,8 \
11 1o @7,2 -12 @c,6 p @b,3 @h7,2 @b,6 v @4l,3 @2z,4 12 @30,2 @2,1 q 12 @oa,2 @2,1 q l m 11 @a,1 @h1,2 q @33,2 @c,2 r m 11 @9,1 -q @b,5 @ln,2 4 t h 7 u n \
y -lqj2z -e4 -lp4wt 1b @5,2 -o -lqjh9 1b n @g7,3 -nhr19 @e9,3 @5,3 @gc,7 -lp5pe 0 n -ngd9e 1b @2,1 o 7 u o y -lrxnf -4n @x,1 1c @5,2 -p @5,2 o y -nj57f \
-q @x,1 1d @5,3 -nj5lp 1d c u -lqjvj -l o -nhrfj 1a @2,1 o u o @16,1 -n @2,1 o o @16,2 17 -nhrts n -ngdgi p h 7 v @23,3 -5e @11,5 @5,2 n @g7,2 -q @g7,1 \
1e y -pacrf -s @5,2 c v n @2d,1 -k @1a,1 n n @ga,2 o @gf,3 -p8yzj -1 @2,1 o v n 17 -ngd9c -1a @gd,2 @5,2 0 @1j,1 o n @gd,2 1 -p7l0i @gi,4 @5,1 p 7 v \
@2u,3 -5i @1o,1 1e @5,2 -r @2u,1 1e o @1o,2 @i0,2 @1t,4 -pad5p 1f c v @33,2 -k 12 @34,2 @1w,2 @1r,3 1 @2,1 n @5,2 0 @1w,3 @1r,3 -1a @3a,2 @3f,2 -1 @5,2 \
@1r,3 0 @1r,2 17 -p8zds @1w,3 8 t h d u n @hs,1 -5d @2,1 n n @hs,2 p @hs,2 @5,2 0 @hx,3 n @2d1,2 -1e -lme5l @5,3 1 -lnsq1 o n p -nezvr @hy,3 @5,2 0 \
-nf0a1 o d u o 1p -lp6at -2n @2e3,2 @5,2 0 @5,2 o 1m -ngdut 0 @2,1 @5,4 1s @6,2 @2,1 @q,3 @19,2 -1q @2ef,2 @1e,5 @19,3 1 @19,2 p -ngeg7 @5,3 h d v n \
@i4,2 -2o 1t @2b,2 @2,1 c 12 @12,1 -c 1u @8,2 @5,1 c n 11 1t @i0,1 -b @i2,2 1t 1l -p66ub d -p671h p @5,2 -d @5,2 11 1u @7,2 -12 @c,3 -p7ler @c,3 @b,3 -c \
@b,7 v @3f,3 -2f @21,3 @3f,3 p n p 11 @iw,1 1 @2,1 q 11 @14n,2 -p67u1 q @b,3 -q @2,1 p 11 @9,1 @b,3 d v o 12 1v @2b,1 -3h @2d,2 @5,2 c 1l -ngdur c -nge1x \
p 12 @3y,2 -11 @b,2 1s @c,5 @5,2 -c @5,2 o 11 1v @25,2 -11 @2a,5 -p7llx p @b,3 @2l,6 @b,2 11 1s @7,2 -12 @7,2 @c,4 q @b,3 @6,3 @5,2 -e @5,2 v @33,3 -2f \
12 @39,2 @2,1 q p 12 @5d,1 -q @2,1 p @b,2 @3h,3 o @36,3 -o @36,4 0 @3h,4 -p7m07 -q @2,1 @b,6 t h a u n @lm,2 -6c @lm,2 @lr,3 1u @6,2 @2,1 c n 1m 1t @ib,1 \
-c @io,2 @5,2 d @ii,2 1m 1u @4,1 -d @ix,3 @ig,1 o 1u @6,2 -b @6,2 @5,5 u @2jg,3 -2j @m7,1 @2jl,6 n m -ndmwf 3 1m @hs,2 @hj,2 m 1m @9,1 -o @2,1 p 1m \
-ndnap -2 @2,1 q a @9t,3 1v @1z,1 -3e -lnt4d c @5,2 d @5,2 1p 1s @4,1 -c @6,2 1s 1g -lnt4b d -lmey5 o @5,2 -c -lntil @ab,3 1v @1z,2 -10 @24,3 -nf0ob \
@kv,2 o @b,2 @6,1 @2f,4 @5,4 1m 1s @7,2 -11 -nf12l @c,4 @5,2 @b,3 -c @6,1 p @5,4 o u @2mn,3 -2i 1p @2mo,2 @2,1 q m 1p @9,1 -o @2,1 q @b,2 -2 @2,1 p o \
@33,3 -n @2,1 q @33,5 @b,3 -p @b,7 h a @bt,3 1t @2m,2 -3e @4q,4 @nh,3 @b,3 @51,5 @2x,3 12 @5d,3 -11 @n,7 @b,3 @6,3 @n,5 @cn,3 @nc,2 -10 @15z,4 @o4,3 @b,3 \
@ns,2 @b,5 @ct,3 @7,2 @1d6,5 @n,3 @b,3 @n,4 -p688b @16x,2 q v @oa,3 @30,1 -2k @32,2 @oa,4 r @b,3 -q @b,3 @3d,3 r n @oa,3 -n @oa,3 @15b,3 @ol,5 1u @c,2 \
@2,1 d @e,2 -f 1u @f,2 @2,1 d a @db,4 @5o,2 -3w @6r,6 p @b,3 @3i,4 @5,4 12 @6g,3 -12 @6r,4 @6l,3 @6r,a @dq,4 @32,2 -11 @37,4 -c -p68ml @1b,3 @6,2 @3i,5 \
@b,1 q 11 1s @7,2 -13 @i,2 @n,5 @b,3 @6,3 @5,5 v o @3u,3 -2j @3u,5 1v @78,2 @2,1 d @e,3 -12 1s @f,2 @2,1 d 12 1s @d,1 -e @2,1 c @5,2 e @k,2 o m 11 1v \
@42,1 -11 @44,2 @5,2 d @49,3 1v @45,1 -e @47,2 @5,2 e @2,1 c m 11 1s @g,1 -13 -p690v d @5,2 e @5,2 @b,2 @n,3 c @5,2 e 1w -p4uuo d -p4v1t d f 4 14 g 7 15 \
@18s,3 -f1 @17h,5 @5,2 k @1zh,2 -o @1zm,3 -r05qz -s 19 @6,2 @1zm,2 c 15 @194,2 -19 1d @17q,4 k @235,2 2 @1z5,2 19 -qyrz3 -2 @2,1 p 15 k @17t,2 -1b @17o,2 \
@5,2 -2 @5,2 k @1yi,2 2 @1yy,4 @23d,3 7 15 @19g,3 -5l @1u,1 1e @5,2 @t4,3 l @1u,2 -q @1u,2 1f -r0659 o @8,2 -1h 19 @6,1 1g @2,1 n c 15 l @20,2 -18 @2,1 p \
@5,2 -2 @25,2 l @20,2 2 1n @3,1 o @2,1 c 19 1o @4,1 -d @2,1 b @5,2 d @b,2 15 @1a7,3 -1m @2e,3 @ry,1 @2e,3 l 17 -qysdc @2e,4 @5,1 -2 19 @6,2 @2,2 g 7 16 k \
@1z,2 -66 @23n,5 @27,3 @8,5 k y 18 @a,1 -1d -srdaz @23n,4 1r @23o,2 @2,1 b @e,3 -1u @e,3 1q @f,1 t @2,1 b 1q @f,1 d @h,2 c 16 k 1a @2c,1 -1j 1r @23w,2 \
@2m,2 1a 1q @4,1 -e @2n,2 @5,2 d 1i -qyrz2 b -qys67 q k 18 1r @a,1 -y @a,3 -qxdlr q 1r @24c,2 -c @6,2 @5,2 -f -spzq7 q 18 1q @i,2 -14 @c,3 @5,1 -f @x,2 \
@b,2 @n,2 @i,2 @n,4 r 16 @66,3 @254,5 @66,3 @6h,4 18 @250,2 @257,3 18 @9,1 -t -spzxc q @b,2 0 @b,2 7 16 l y 1a @3d,1 -6j @2,1 o 1a @68,1 s 1n @6j,2 @2,1 \
c @e,3 -1u @e,4 t 1o @e,3 b l @46,3 -1q @46,3 @r,2 t @d,2 1n 1x -srdp8 d -spzbx r @5,2 -g @5,2 y 18 -r1kbf -2l -ssrvf o 18 @10,2 t 1x -r0658 b -r06cd r \
1o @l,2 -e -srdwd @q,3 -f @5,2 c 16 l 1a @7s,2 -2a @50,2 1n @3v,2 e @3v,2 @40,5 1a 1o @7,2 -13 @c,7 @b,3 -d @6,1 r @b,5 l 18 @10,3 -10 @d,7 @b,2 @4v,1 -d \
@4v,2 @50,5 18 @10,3 -15 @n,7 @b,2 @n,8 q 16 @9f,3 -2b 1a @9a,3 q 17 1a @9,1 -s @2,1 p 1a -qyski 1 @2,1 @9z,3 18 @a,1 -o @5o,4 1 -sq04i p @b,3 @5z,4 @n,2 \
@b,1 q 8 14 g d 15 k @29z,2 -67 1r @29t,4 1d 1q @28j,2 @zm,2 @5,2 e @z1,2 b @25p,2 k 19 @l,2 -y 1l -p4s9v @a,3 1r @6,2 -b @26a,4 -d @5,2 19 1q @c,2 \
@26m,7 q @b,2 @25b,8 @fc,3 @1it,2 -2f @2b4,7 @b,3 3 19 @25m,5 19 @9,1 -r @25m,2 @b,2 @k,2 q d @er,3 @1kk,2 -3k @2g,3 @yw,2 1n @6,2 @26,4 @12a,4 1d 1o \
@7,2 -13 @12m,7 @b,3 @zp,2 q @5,2 -e @5,2 l 19 1n @2e,2 -10 @2b8,4 -d @5,2 @b,3 @28s,2 @2bj,6 19 1o @2a3,3 @n,7 @b,3 @28s,8 15 l p 1d @28t,2 @2y,2 1d \
@2y,4 p 1d -p67fr -r @13l,2 @b,5 l @3l,3 @28v,2 @3l,6 p 19 @9,1 -r @b,5 -qxfe1 q g d @fl,3 1r @1m,2 -3d @2e,7 @b,3 @22,8 1a @5v,3 -14 @2p,7 @b,3 @3c,8 \
@g9,3 @8,2 -z @10,7 @1b,b 18 @10,3 @2cs,2 r @5,2 -f @c,2 @1b,5 @n,3 @b,2 @gc,3 @2ck,3 -2h @2c8,2 @2ck,4 q p 1a @9,1 -s @3d,2 @b,2 0 @3d,2 k @2ck,3 @2cv,4 \
@a,1 @2ck,3 @2cv,7 @9,1 @n,2 r d @ei,4 @1l,2 -3q @2d,7 @b,3 @3z,9 @6d,3 @3z,2 @c,6 @b,3 @45,2 @2z,5 r @eo,3 @7z,4 @1b,b @3n,6 18 @10,3 @3z,7 r @1b,7 \
-sq0ir @3z,4 l @3o,3 -2g @3o,3 @31,3 @3z,8 @b,2 1o @c,2 @2,1 c l @3r,3 -10 1n @43,2 @2,1 c 18 1n @e,1 -c @g,2 @5,2 f @5,2 p 18 1o @g,1 -16 @2,1 d @5,2 e \
@n,3 @13,2 @n,3 @5,2 @n,3 14 g a @fe,3 1r @117,2 -6t @1sl,7 @b,3 @1qk,8 1d @1t8,3 @2fb,8 @b,3 @n,8 @g2,3 @292,4 @o,6 @b,3 @13g,5 @b,3 19 @1b,e @292,8 15 \
k m 1d @2j7,2 @292,2 1d @2d1,5 1d @9,1 -r @b,4 @134,3 k @2gn,3 @13g,2 r 19 @13g,5 @b,2 @n,3 @b,5 a @gk,4 @1l,2 -3m @31,7 @1uj,5 @2c,6 1d @1u8,3 @2o,8 \
@1uj,5 @b,5 @gn,4 @17f,7 @d,3 @b,3 @3z,9 @10,3 @2ec,2 @3o,3 @1b,8 @3z,7 l @3o,3 @3z,4 @2ce,3 @3z,4 @1vd,3 @b,2 @3c,3 l @3z,8 -1 1n @171,3 c m 19 1o @d,1 \
-14 @137,2 @5,2 e @5,2 @b,2 @12p,4 @5,2 f @5,2 g a @h2,4 @21,2 -3r @73,a @2hg,9 @6s,3 @34,5 @2t,3 @73,b @h2,3 @8,2 -z @d,7 @b,2 -qxfsb @o,4 @5,1 @2hg,4 \
1q @7,2 @2hg,4 @c,4 @b,3 -b -qxg6l",
  "@b,4 @5,1 @h2,3 @2hg,a @2lf,5 1q @c,2 @3m,2 @e,2 -f 1q @2gx,2 @170,2 k m 18 1r @e,1 -10 @g,2 @5,2 f @2,1 c @b,2 @17j,4 @5,2 @47,2 d m 18 @13,2 -16 @i,2 \
@5,2 g @n,3 @16,2 @4u,3 @5,2 g @5,2 a @hw,4 @3d,2 -44 @3i,7 @b,2 @3i,9 1a 1o @7,2 @4t,4 @c,4 @b,3 -c @3d,2 @3i,4 @wk,4 @8,2 -10 @3v,7 @b,3 @o,5 -f @5,2 18 \
@10,3 -15 @n,5 1y -qxg6k q -qxgdp e @e,3 -p @q,5 @e,2 r @e,1 @kp,3 m 1a 1n @3c,1 -2y @3e,2 @5,2 @46,3 @b,2 @46,4 @5,2 @46,4 1a @8v,2 @46,2 @90,3 f 1z \
-p4uge c -p4unj e @e,2 @j,1 -s @l,2 @93,3 @1bs,5 l m 18 @1c,2 -1d @1h,3 -qxgkv f 1z -qxgku d @u,1 d @e,2 @p,1 -r @4y,2 @5,2 g @u,5 m 18 1o @1g,2 -1j @m,2 \
@r,2 -1 @5,2 @b,2 @6,1 2 -qxgrz e @b,3 @5,1 d @n,2 @v,2 -r @v,2 @5,2 0 @5,2 @b,3 2 @6,1 e 1w -qxgz4 -1 @b,2 4 14 h 7 15 @251,3 -fv 1d -p8yl9 1f @2,1 n \
@23b,2 -1g @8,4 o n y -r1kbf -1f @1bv,4 o @8,2 @1c3,5 o c 15 n @1c3,3 1t @25m,3 c 1d -p8yzj -d 1u @23r,2 @2,1 c n 19 1t -qyrz3 -a -r06jj b 1t @12n,2 d \
@143,3 -r06ji @12s,2 r 19 1u @f,1 -13 @9,2 @19l,3 1u @6,2 @14c,2 @k,3 -e -r06qn q 15 @26g,3 -2b @24k,3 @1cr,2 @5,2 n @13c,2 1 19 -qyski q @131,2 17 19 \
@13c,4 @b,2 @13c,2 q 7 15 @26p,3 -6f @39,3 -pad5p @8,3 -1h 1d @6,1 1g @8,2 o y 19 @3a,1 -1g @2,1 o 19 -r1kpp t 1v @3,1 n @2,1 c @e,3 -1t @2,1 n @e,3 1s \
@3,1 o @e,2 c 15 o 1d 1v @3h,1 -1j @3j,2 @5,2 d @2,1 b 1d 1s @4,1 -c @b,2 @5,2 c 1i -p8yzi c -p8z6n q o 19 1v @38,2 -11 @38,2 @3x,3 @5,1 r @b,3 @3j,2 r \
@b,4 q 19 1s @7,2 -13 @c,7 @b,3 -d @y,7 15 o @28q,2 -2b 1d @47,2 @28y,4 -r @8,2 q -p8zky p o 17 19 -r06xs -p @2,1 @49,5 @4k,3 @9,1 -r @b,3 -r074y 1 @2,1 p \
h 7 16 n y 1a @3o,1 -6e @44,2 1a 1t @1cg,4 @5,2 d @5,2 @h,3 @47,3 1a 1u @a,1 u @c,2 1u @1cd,2 d @1cd,2 @5,2 -g @5,2 n @1cy,3 -2i 1t @1cz,2 @2,1 b 18 1t \
@h,2 i @m,4 -f @5,2 @b,2 @1d4,6 -g @5,2 @w,3 -2m 1u @w,5 @1i,3 j @1i,6 s @b,2 @w,5 -sss9o @w,3 c 16 n 1a @9g,3 -29 @9g,6 q @b,3 @1dj,4 @b,4 1a @9j,3 \
@1e6,4 @58,4 @b,3 @66,7 r n 18 1t @6u,3 @10,7 @b,2 -sre3i @1dj,4 @5,1 -g @5,1 s 18 @10,3 -15 @10,7 @b,2 @i,1 -e -srean @n,3 -f @5,2 16 n @1dy,3 -2c @1dy,6 \
@1e9,4 -t @2,1 q @b,4 @bh,3 @1e9,4 p @1dy,5 @1e9,4 -srehs @1e9,4 1u @c,2 @2,1 c 7 16 o @6l,3 -70 @72,3 @b4,2 t @aq,2 1v 1x -r1kpo @6l,2 q @5,2 @5z,3 y 1a \
-r2yvv -2l @2,1 n 1a @bd,2 u @f,2 c -r1kwt r 1s @6,2 -e @6,2 @5,2 -g @5,2 o y 18 1v @1d,1 -2k @2,1 c 1v @6g,1 c @2,2 @b,2 @k,2 @6i,4 @p,3 s @b,2 @6d,1 \
@1kd,2 s @6i,3 -sssgt @7e,3 1s @x,1 -2n @1r,1 b 1s -su6fv d @2,1 b @b,2 @u,2 k @1o,6 s @b,2 @z,2 @u,1 @z,6 c 16 @39,3 @5e,2 -29 @d0,h r 1a @cp,3 -14 @c,7 \
@b,3 @n,8 o 18 @10,3 -12 @d,7 @b,2 @6u,3 s @7h,3 @6u,2 18 @1b,7 -r1l3y -g @5,1 s @b,2 @7h,5 -sssny @n,2 s 16 o 17 1a @dh,1 -2c @dj,2 @76,2 2 @du,3 @b,2 -s \
@b,3 @ds,1 2 1s @dv,2 @2,1 c o 17 18 @d,1 -11 @79,1 p 18 1v @r,3 c 1v @7a,1 e @7c,2 @h,3 -16 1s @7r,2 @2,1 c 18 @x,2 -a @x,2 1s -sreoy e @2,1 c 8 14 h d \
@m3,3 @2lh,3 -6k @1iv,7 @b,3 @2ik,4 @b,3 q 1d @2lh,3 @1ji,4 @2ls,6 @2j7,3 @2ik,4 @5,2 @mx,3 @1al,2 -11 @1bj,7 @b,3 @1cu,8 19 1u 1l -qysyr @1cu,4 @5,1 @c,3 \
@b,3 @n,4 @b,4 15 n @1j7,3 -2g @1j7,3 @2mh,4 @1ji,7 @2jb,4 n @1j7,3 -o @1j7,3 @1fi,2 1t @1f8,2 @1ba,3 @e,2 -14 1u @f,2 @1b7,2 19 1u @1b7,4 @5,2 e @5,2 d \
@ml,4 @38,2 -3y @2m8,7 @b,3 @2m8,8 1d @2mk,3 -13 @c,7 @2mv,a r @n6,3 @38,2 -12 -qyt5x @3d,4 @5,1 r @b,3 -d @b,6 @n6,3 @4b,3 @i,2 @c,5 @b,3 @n,2 @b,3 -f \
@5,2 15 o @4b,9 1v @41,2 @2,1 d p 1d -p7m07 -13 1s @2nq,2 @2,1 d 1d 1s @d,1 -d @f,2 @5,2 d @2,2 o p 19 1v @45,1 -12 @1fj,2 @5,2 d @2,2 @b,2 @4c,4 @5,2 \
@4c,3 p 19 1s -qytk7 -14 @2,1 d @5,2 d @2,2 @b,2 @g,1 -d 20 -qxfe0 d -qxfl5 d 1s @6,2 1 @6,2 @5,2 -1 @5,1 e h d @ll,4 @7t,2 -49 @1iu,3 @30,2 @5,2 @b,3 \
@1j5,4 @b,4 1a @7y,3 @1js,4 @3n,4 @b,3 @n,6 @b,2 @ll,3 @9k,4 @1b,8 -sq0ir @1kg,6 -sq0px r 18 @1b,d @n,2 @i,2 @n,5 16 n p 1a 1t @1l4,3 c @5,2 @1jt,3 @b,2 \
@4a,4 @5,2 @1kg,4 1a @94,2 -15 @i,2 @5,2 @n,2 d @b,2 @99,7 @44,2 c @44,2 n p 18 @19,2 -1e @1e,7 @b,2 @r,3 d @5,2 @r,3 @56,3 p 18 @1c,2 -1j 21 -qxezq c \
-qxf6v e 1u @6,2 1 @6,1 d 21 -sq146 -1 @b,2 @k,2 @s,2 -q @5s,7 @b,3 @63,2 @18,3 -2 @5,2 d @k6,4 @3z,2 -4i @92,7 @a0,5 @b,6 1a @a0,5 @an,6 @b,3 @6,3 @5,5 \
@k6,3 @bb,4 @10,4 22 -qyt5w r -qytd1 e @e,2 @5d,1 -r 22 -sq0pw s -sq0x1 d @8,2 -t @8,4 e 18 @19,3 -1k @r,2 s @r,1 d @8,2 @i,2 @8,3 e @h,2 @r,1 -s @r,5 1l \
23 @10,2 @2,1 d @b,2 e @b,2 16 o p 1a @av,2 -2u @a8,1 c @5,2 e 21 -qytk6 @4r,3 @e,2 @5a,1 -q @5a,5 1v @ag,a p 1a 1s @s,2 -1j -qytrb @x,3 -1 @5,1 d @b,3 1 \
@6,2 @b,4 e @n,2 @5o,4 e 20 -qytyg @10,2 @br,8 @b,3 e o @ma,3 @6p,2 -1g @24,2 @11,3 @6u,2 @b,2 @6v,1 1 -sq1bb e @5,2 -2 @5,2 @n,2 @11,2 -p @2c,7 @2n,7 \
-sq1ig @2n,4 18 @2c,3 -1k @2n,9 @1b,a @2c,3 @1b,4 @2c,4 @b,2 @16,1 1 -sq1pl e @5,2 -2 @5,2 14 h a @nz,4 @1hh,2 -79 @2wn,7 @2wy,8 @1qu,4 @2wy,7 @2ta,4 @b,3 \
@6,2 q @2wy,4 p @nz,3 @1qu,4 @1ix,6 @b,2 @1ix,3 p @5,2 @o,2 @nz,3 @1ix,a @b,3 @1i9,2 @b,3 -d @1hx,3 -p4u99 @qp,3 @1qm,3 -2x 1t @2xe,4 1d 1t @1kz,4 @5,2 \
@1pt,3 m 1d @2xw,2 -13 @1gm,2 @5,2 @1qg,3 @b,2 @n,3 d @5,2 @2ts,2 d n m 19 @16,2 @2ug,3 @5,2 @1r4,4 @1b,9 d m 19 @16,2 -15 @i,2 1u @1h9,2 e @1h9,3 @5,1 0 \
@5,2 @h,2 @1i0,2 @1hv,5 1u @1gv,4 @1h6,3 @1gv,3 a @pe,4 @4n,2 -4e @2y8,7 @2yj,5 @53,4 @b,2 1d @2y8,3 -14 @7,2 @c,3 1y -p68mk p -p68tp d @e,3 -p @9,2 q \
@9,2 @8,2 -q @8,5 @pn,3 @4w,2 -1e 1y -p4u24 @4w,3 @8,2 -r @54,5 @h,2 24 @1n2,2 @2,1 e @c,2 c @1nd,2 @b,3 -r @2,1 d @b,2 d @1na,2 19 1s 1g 25 @1h,1 -1h \
@d,7 @b,3 @o,2 @z,3 @b,3 @n,2 @10,2 -q @c,7 @1b,8 e @b,2 15 o m 1d @305,2 @1ol,2 @30a,3 e @1ny,4 d @e,2 @54,7 1v @6,2 1 @1ma,7 m 1d 1s @s,2 -1h @61,3 \
-p690u @61,3 @b,3 1 @b,7 @n,2 @1na,a @b,3 @1b,8 o m 19 1v @11,2 -1e @7d,4 @1om,2 e @b,3 @1c,4 -qxgku @7o,4 @2c,3 @1c,8 @2n,c 19 @2c,3 -1i @10,7 @b,2 @6,1 \
1 @1px,6 e @n,2 @v,2 -s @1pm,3 @8r,3 e @2n,7 -qxgz4 @1b,3 h a @t8,4 @7b,2 -4a @ck,5 @5,2 @b,3 @1v4,6 @1ue,5 1a @da,3 -1i @1v2,5 1g 26 @9,1 -s @6p,7 @k,2 \
27 @8c,3 @6q,6 @b,3 @n,8 @tw,3 @9i,4 @1j,4 1g 28 @m,8 e @k,2 23 @8a,8 e @b,3 @n,2 @1k,6 18 1u @10,3 -1j @8y,8 @1b,a @n,2 @1b,k e 16 n m 1a @fa,2 -2z @9g,5 \
1t @6,2 2 @67,7 @k,2 @9r,4 c @5i,2 1t @1vq,6 @ev,4 m 1a @fs,3 @74,5 @8f,3 @b,2 @74,8 @5n,3 @8f,a @g6,7 @74,4 n m 18 1t @w,2 -1e @w,2 @85,5 @b,3 @8g,8 @n,2 \
@8g,6 @1y2,4 @b,2 @6,1 2 -qxh69 @b,4 @5,2 m 18 @2c,3 -1k @1b,4 0 @5,2 @b,3 @1zo,2 @1m,6 @n,2 @v,2 -r @v,1 @2c,4 @5,2 @b,3 @1b,8 a @ww,4 @8s,3 -4l @8g,8 \
@93,9 e @n,2 @8s,2 @6j,2 @93,g @t9,3 @10,3 @7u,2 @1b,9 @gs,8 @n,2 @1b,9 e @1b,5 @b,6 @y8,3 @8v,3 -1g @8j,8 @b,2 -t @b,4 @1c,3 @n,2 @96,7 @1z,4 @96,a 18 1s \
@10,3 -1k @o,8 @ah,4 @o,6 @n,2 @10,2 @ke,5 @2n,4 @b,2 -t 29 @c,2 @2,1 6 @e,2 8 @ak,3 o m 1a 1v @6c,2 -30 @6s,7 @b,3 @6s,8 @n,2 @9f,6 @94,4 @b,2 @6s,3 @b,3 \
@83,4 1a @hj,3 -1j @1b,7 @hu,b @n,2 @83,a @b,3 1 @83,7 o m 18 @2c,3 -1g @11,7 @b,3 @aq,9 @2c,3 @1c,8 @2n,5 @aq,8 @2c,3 -1l @10,7 @2n,b @n,2 @v,2 -s @10,4 \
@2n,6 @1b,8"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block004
