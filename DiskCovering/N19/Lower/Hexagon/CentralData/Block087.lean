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

/-! Deterministic central-range partition subtree with 3303 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block087
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (3 / 8), (174107142857 / 250000000000)], ![(723 / 800), (1 / 2), (3 / 4)]⟩

private def payload : CompactData.Payload :=
  ⟨10200, String.intercalate " " [
  "2p 0 21p 2gw 1 7 g 2 4m4bk155 6dp3394w 0 3wr 4xs 1 d w 2 9235cnkr cre66i9s 0 1iz 1z4 1 p 1s 2 8z0egy7z @9,2 f33 jr4 1 1d 3k 0 tzj 13i8 1 2p 74 2 \
8xh113jl @f,2 1nsf 270g 2 14a37vlz 1lf9rta8 0 c15 fsw 1 2r 74 0 uct 13i8 0 1oiz 270g 0 1ow9 @i,2 1swr6k6h 2jvmu3nk 2 4hw1lfs3 @1o,1 1 1f 3k 1 2t 74 1 5n \
e8 1 2v 74 1 5p e8 1 5r e8 2 29bv5ok5 36ujjmkg 0 fgd jr4 0 uq3 @13,2 v3d @3,2 1p9j @16,2 1pmt @16,2 4kky46gr @13,1 2 14ybcka5 @1r,1 2 2aobf1wh @o,1 1 r \
1s 1 1h 3k 1 2x 74 1 5t e8 1 5v e8 1 2z 74 1 5x e8 1 5z e8 2 w2j8bf5 19xtf1ts 1 1j 3k 1 31 74 1 61 e8 1 63 e8 1 33 74 1 65 e8 1 67 e8 2 94e7iflb @3f,1 2 \
1tzil995 @2u,1 0 805 9vk 0 ftn jr4 0 19b 1kw 0 vtx @29,2 38l 3y8 0 w77 @6,2 wkh 13i8 2 9ee4vgzt @r,2 1v29zybt @3l,2 9curfmbf @6,2 99s0jwyn @3,2 2dd7xsl5 \
@2i,1 2 4ri4liih @3u,2 f w 1 t 1s 1 1l 3k 1 35 74 1 69 e8 1 6b e8 1 37 74 1 6d e8 1 6f e8 1 1n 3k 1 39 74 1 6h e8 1 6j e8 1 3b 74 1 6l e8 1 6n e8 1 v 1s \
1 1p 3k 1 3d 74 1 3f 74 1 1r 3k 1 3h 74 1 3j 74 0 ut zk 0 8df 9vk 0 gk7 jr4 0 gxh @3,2 8qp @9,2 1 2 3 4 5 6 7 8 9 a b c d e -egcc3 1np @2,1 g -egcqd 6 \
@8,3 -3 @8,2 f -egcqc 6 -egcxh a c d g -g7jw3 -i @2,1 g -g7kad 6 @8,3 -3 @8,4 b h @u,3 -10 @u,6 b @b,3 -e @b,7 h @x,3 -j @2,1 h f -g7kac 5 -g7khh b @b,3 \
-e @b,6 c a i c d @b,1 -1m @1j,1 m d j @1r,3 h @8,1 5 @e,3 -7 -g65px m @5,2 -3 @j,2 i h @l,3 -11 @l,3 6 @t,6 @1c,5 h d k @a,1 -k @k,5 @8,2 @1d,4 6 9 a l \
b c -eeyk7 -3u -egd4n j c -g6647 f @2,1 j b c -eeyyh -w @2,1 k c -g66ih e @2,1 k l b h m -egd4m -11 -egdbr b @5,2 9 @5,2 h -g7kon 3 @2,1 k b h @t,2 \
-egdix k h @t,4 a l i @1c,2 -1b @2,1 k @1h,5 i @1c,2 -w @j,2 @2,1 f l i h @d,1 -i @13,2 @5,2 f @5,2 i @13,2 @k,3 @5,2 f @5,2 8 9 n b o d e -ehqwj -47 \
@5m,1 h @5m,2 5 @5x,4 p @c,1 -e @2,1 a @2,1 7 @60,5 o @5p,3 @41,3 @4d,2 6 @60,4 -g8ygj -e @2,1 @b,6 b q d e r @z,1 -1c @13,2 @5,2 7 @2,1 9 f -ehras -4 \
@16,1 c d e s @1k,3 9 @5,2 @h,2 a @h,3 -ehrhx c q d g r @1b,1 -l @2,1 a @2,1 7 @1f,4 c d g s @a,1 -f @e,2 @5,2 7 @5,2 f -g8yus -4 @h,2 n i o @6y,3 -1o \
@2l,8 @b,2 @8l,5 @b,3 o @79,e @1q,5 i q d j @1k,1 -1e @3i,4 7 @18,4 @22,3 h @1x,2 @b,3 q d k @a,1 @4g,7 c @b,3 @n,4 @b,4 9 n l b o @7v,2 -48 @80,7 o m \
-g7kom 3 -g7kvr c @5,2 8 @5,1 b b o t -egdiw -17 -egdq1 b @5,2 9 @5,2 o -g7l2x 4 @2,1 k l b q @95,a q @15,9 c b q @10,2 -18 @15,6 c q t -g7l2w 3 -g7la1 b \
@5,2 9 @5,1 c n l i o @8w,1 -1o @8y,2 @5,2 @93,4 o @93,2 @1u,2 @5,2 f @1z,3 i @1o,3 -12 @2o,2 @5,2 9 @1o,2 q @b4,4 i q @m,1 @t,3 @5,2 @t,2 l 7 8 u a v \
@e4,3 -4u @e4,5 @5,1 n c d -hyrg3 -8 @6,2 @5,2 -4 -hyrud o v h @i,2 -13 @6j,1 n @er,4 n h @n,3 @i,1 @n,6 a w @10,3 -1b @d,7 @1b,4 @6,2 @5,2 -5 @5,1 p w \
@10,3 -14 @c,4 @n,3 @b,3 -9 @i,2 @n,5 u a l v @d4,1 -3z @2,1 z v @3v,1 -c @2,1 z l v @dl,3 @e5,2 -hys8n f @e,4 10 a l w @c,1 -s @c,1 10 w @a,1 -d @2,1 11 \
l w @9,1 -k @b,4 -c -hysmx 10 8 u n v o d x @3b,1 -3v @2,1 i @a1,3 @8,2 -4 @8,4 @2g,3 @2a,2 @2l,5 p v q @l,3 -14 @t,6 @9h,1 -4 @2,1 @8,2 7 q @o,2 -a \
@33,3 y @u,2 @2,1 h @8,1 7 n w @14,3 -1d @3u,7 @1k,5 @3u,3 @1k,3 w @13,3 -15 @46,7 @b,3 @n,8 u n l v @8j,2 -41 @8o,3 @47,2 @2,1 @b,3 @3n,1 -x @2,1 l \
@3p,1 f l v @8a,2 -j @2,1 l q @k,5 @8a,2 -x @8a,2 @k,1 g n @4l,3 -u @2,1 11 w @a,1 @4l,2 @4w,6 @b,3 -d @2,1 12 6 7 z @pw,4 10 -eezcq -9o -edkzg l @5,2 -2 \
-eezjw m c 10 -g66wq -7 -g673w l @5,2 -2 @5,1 m b h @i,2 -10 @i,1 @n,3 -1 @5,2 h @n,4 m @n,5 a i @10,3 -1b @d,7 c -g66ws -7 @8,2 k @8,1 n i @x,3 -12 @k,6 \
n @b,3 -8 @6,2 @5,2 -3 @5,2 9 a 11 b -edldq -40 -g67i6 z b -edls0 -e @2,1 z 11 b -eezy6 -g @b,5 -g67wg 10 a 11 i @a,1 -r @2,1 10 i @n,3 10 @b,3 -h @b,3 \
@l,1 @n,3 z @mt,4 @34,2 -3p @3r,2 10 -egdx6 @3w,2 n o @21,4 @2c,6 b q @i,2 -11 @n,3 e @o,2 @2,1 h -ege4c 5 q 10 -g7lh6 @3z,4 @5,1 @q,3 n i @13,3 -1d \
@34,4 @3z,3 @b,3 @o,2 @3f,6 i q @42,4 n @10,5 @b,3 @42,4 @b,4 9 n 11 b o @3s,1 -43 @2,1 l @37,1 f b -ef0cg @37,3 11 b q @c,1 -h @e,2 q @f,2 @2,1 l b q \
@i,1 -z @2,1 l @k,1 f n @43,3 -s @2,1 11 @43,4 11 @b,3 -i @b,7 7 z @hb,4 @6p,1 -4c @2,1 k @5,2 g @5,2 v h @4,1 -g @70,4 o @8,2 -8 @2,1 l a w @l,2 -p @l,2 \
@2,1 h w @f,2 4 @8,2 @5,2 @2,2 l u a 11 @1n,1 -3i @1k,1 n 11 v @6,1 @1x,2 11 @1u,2 @e,3 a @e,3 @d,2 @5,1 o z @fb,4 @1p,2 -2v @4s,6 o o @1u,2 @8,2 l @8,2 \
v @4p,3 -14 @7,2 @k,5 @50,5 @b,5 p n w @x,2 -1f @27,2 @5,2 @2c,3 w q @4,1 -h -hyt18 m q @3,1 g @5,2 u @2i,4 -3k @2i,4 @8,3 j @8,3 -d @2l,3 9 @2l,2 @5,2 j \
@5,2 5 6 12 8 9 13 b 14 d e 15 @u1,1 -9h @u3,2 @5,2 @u8,4 e @u9,2 @2,1 h @ub,1 -5 d e 16 @d,1 -f @f,2 @5,2 @k,b 14 d g 15 @uv,4 @5,2 @uh,6 -g8z1x c d g \
16 @uy,4 @5,2 @h,8 b 17 d e 18 @1e,1 -1d @1g,2 @5,2 @1l,8 i e @1m,1 -6 @2,1 h d e 19 @g,1 -w 1a -ehqwi a -ehr3n c @8,2 -5 @q,5 -3 @2b,2 @q,4 i 17 d g 18 \
@1q,1 -13 @1s,2 @5,2 @1x,5 -3 @2e,4 19 @a,1 -g @2,1 b @5,2 @2e,8 13 i 14 @vt,3 -1q @vt,6 c d j @34,2 @v,2 @yl,2 8 @e,2 6 @s,2 14 @vw,3 @44,2 @q,7 @b,2 \
@p,2 i @n,5 @2f,3 j @2a,2 @xj,2 @zo,4 @r,2 @2c,3 j @2c,4 a @2c,4 b @2c,5 17 @19,3 -m @19,4 @t,4 @1k,7 @b,3 9 13 l b 14 m -ehrp2 -4b @wm,3 @5,1 9 -ehrw7 c \
14 @ut,2 2 @wm,3 -g8z92 @uy,2 b b 14 @xr,9 c 14 @wm,a l b 17 @16,2 -1d @16,1 @1b,6 17 @16,2 2 -g8zg7 @1b,4 @5,2 b 17 t -ehs3c @xx,4 @5,1 9 -ehsah c 17 \
@1b,4 c t -g8znc @1b,3 13 l i @2c,3 -1r @yy,4 @xa,3 14 @xa,2 @8,2 k @8,2 i 14 @ow,1 -18 @10,2 l @2b,2 @8,2 @108,2 l l i @20,3 -13 @3b,4 8 @20,2 @b,3 \
@108,4 @2b,3 d i @20,3 -1a @20,3 @5,1 a @5,2 17 @13,1 3 @15,2 8 9 1b b 1c d e 1d -ej5gz -4d @2,1 a @5,2 7 @5,2 @bu,6 @9j,2 -5 @a9,4 1e 1a -ej5gy -w \
-ej5o3 c @5,2 -2 @5,2 1e @r,1 -5 @2,1 b f e -ej5v8 @t,8 1c d g 1d @ac,2 -gad0z a @5,2 7 @5,2 f g @ad,2 @2,1 h @6z,1 -5 d g 1e @d,1 -g @2,1 b @5,2 @k,b b \
1f d e 1g @1n,1 -1e @1x,2 a @1x,2 @8,2 @1x,2 a @1x,3 -3 @2,1 h e -ej62d @2q,5 1h @o,2 -x @o,2 @l,1 -1 1h @3g,6 @q,7 @2,1 h 1f d g 1g @1w,1 -14 @23,2 @5,2 \
@23,5 -gadf8 -3 @2,1 @2n,5 1h @2n,4 @5,2 @k,9 -gadmd -5 1b i 1c d j @3p,2 -1s @bd,2 @3u,3 @e6,8 j @3r,6 @4b,5 @h,4 1c @bu,5 @de,3 8 @bu,4 @s,2 @b,7 i 1f \
d j @2p,2 -1g @2u,8 @29,2 @1n,4 @2r,9 b @h,2 -4 @2o,1 d 1f @1c,3 -n @2,1 @d6,5 d @b,3 -h @b,3 @n,1 @b,3 9 1b l b 1c m e @c2,1 -4e @2,1 h @c4,1 -5 @8,3 9 \
@8,3 -6 1c @a1,3 @cc,8 1c @c7,2 -19 @c7,2 @cc,5 1c @c7,2 3 -g8zuh @cc,4 @5,2 l b 1f @19,3 -1e @1h,6 -ej69i @1h,2 i e @1i,2 @2,1 i 1f @1f,2 -g @1k,6 d b \
1f @1k,4 @dw,3 a @1k,2 1f @1f,2 2 @1f,1 d @1k,5 1b l i @2l,3 -1t @w,2 @2l,5 @b,3 @f8,2 @b,6 i @2l,3 -19 @ex,5 @11,2 1c -g8znd 3 @2,1 m l @26,4 -14 @26,7 \
@b,3 @15,7 d i @26,3 -1a @3q,6 d 1f @15,3 l 12 8 u 13 v 14 @17k,3 -56 @1i1,6 c @b,3 @jn,6 @b,2 14 d y -i060j -m @2,1 i @17t,2 @8,3 -4 @8,2 -i06et 7 v 17 \
@u,3 -14 @ks,8 @b,2 -h @b,4 @8y,3 17 @x,3 -n @x,3 8 @8,3 -5 @8,4 13 w 14 d @8,1 -1g @188,3 @1k,2 @5,2 14 @19x,4 q @b,2 @18u,2 q w 17 @7,2 -15 @v,1 @n,4 \
@5,1 q @b,3 -b @i,1 r @n,3 @b,2 u 13 l v @jm,2 -44 @196,2 14 -hys8n g @18m,3 @jg,2 @18m,5 l v 17 @i,1 -k -g8z93 m 17 @196,5 @iv,2 @k,2 m 17 @19r,2 @2,1 m \
13 @18y,3 -1g @199,6 12 l w @u,2 -l @2,1 m @1i,2 @e,5 8 u 1b v 1c @47,3 -42 @47,7 @4i,a d 1c @4a,3 -o @2,1 j @5f,2 @5n,7 8 v 1f d x @cl,1 -15 @cy,8 @b,2 \
@cy,4 @15,4 1f @15,5 @5n,5 -i1kkz -4 @2,1 @8,3 1b w 1c @4k,2 -1i @4k,2 @4p,4 r @b,3 -b @6,2 @b,5 w 1f @7,2 -17 @c,3 @10,1 @c,3 @b,3 @n,8 u 1b l v 1c \
@51,1 -48 @2,1 l 1c -i06t3 g @2,1 m v 1c @51,1 -y @b1,2 1c @5o,2 @53,2 l v 1f @l,1 -16 @5q,2 1f @n,5 @aj,2 @n,3 1f -i077d g @2,1 m 1b l w @g,1 -1j @2,1 \
13 @5q,7 @9,1 -k @2,1 12 w @l,1 -c @2,1 13 6 12 z @11t,4 @1ab,3 -a4 @2,1 i @1ab,2 @1aj,5 @8,3 @h,2 -g7lh6 -8 -g7loc n 10 g @6,1 -3 @2,1 i @8,1 6 b 17 \
@o,3 -12 @1b7,2 1i -ege4b 6 -egebg b @b,3 -d @b,7 @n,2 @x,2 -k @x,4 @15,8 @zb,3 @1l,2 -1f @15t,3 @f,2 @d,1 o @1w,4 @1b4,6 o i 17 @7,2 -14 @i,2 @c,3 @5,2 \
@b,3 -9 @b,4 @y,2 p 9 13 11 b 14 -eezy6 -46 -egeim l 14 @1bd,5 14 @1bd,5 g 11 b 17 @i,1 -h @k,2 17 -g7m2m f @2,1 m b 17 @k,4 17 @1by,2 @2,1 m 13 @1bp,3 \
-1f @1bp,6 12 11 i 17 @1c1,2 @u,2 @y,2 @e,2 -d @e,2 z @ut,4 @47,3 -3v @56,2 @47,2 5 @47,1 c 10 e -ehshm -e @2,1 @b,3 @4i,3 @n,2 @4i,9 -g901m @5n,6 1f \
@u,3 -13 @u,3 -ehsor @u,2 @15,8 @b,2 -ehsvw c @n,2 @x,2 -l @2,1 i 1i -g7lob 6 -g7lvg c @b,3 -f @2,1 j 1i -g908r @b,3 @rz,3 @4q,2 -1t @56,7 @b,3 @56,2 p \
@56,5 i 1f 10 @y,1 -15 @c,3 @2d,2 @5,2 @b,2 @n,5 @b,4 9 1b 11 b 1c @57,1 -49 @59,2 1c @59,5 1c -egeww -z @2,1 m 1c -g7mgw f @2,1 m 11 b 1f 1j -egeil -13 \
-egepq c @5,2 a @5,2 1f @r,1 3 @t,3 1f @t,4 1f @t,3 n 1b 11 i @1c,2 -1h @5r,5 @d,1 -d @2,1 @65,3 @x,2 @65,4 g @e,5 12 z @mw,4 @2r,2 -4o @9i,5 @1fb,2 @b,2 \
-hyt16 -9 @6,2 @5,2 @b,3 v @97,3 @3p,4 @41,4 @b,2 @i,1 -a -hyt8c q @5,2 -4 @5,2 @lw,3 -hyt18 -1h @1ft,2 @5,2 @1fy,3 w 17 @4,1 -g @6,2 @5,2 @b,2 n u 13 \
@1g1,3 -3n @2,1 12 v @8x,5 @b,2 -j @2,1 13 @b,4 13 @n,2 -hytmm -v @6,1 q @5,2 j -hyu0w q z @k8,4 @27,2 -32 @27,1 @1oq,3 -4 @5,2 @b,2 @2c,6 -3 @5,2 v \
@6d,3 -16 @6d,6 q @b,2 @n,9 @j8,3 @2h,1 -1j @2o,2 @5,2 h @2o,2 w 1f @4,1 @1j8,2 n @5,2 @b,3 u 1b 11 v @5b,1 -3q @2a,1 @2o,6 @b,3 -j @b,3 @5o,2 @2o,1 14 \
@n,2 @9,1 -x @6,1 r @5,2 k @2z,2 4 5 1k 7 8 1l a 1m @23z,3 -b8 @1z6,7 c -hyrg5 -9 @2,1 k 1m @23t,3 -g @h,7 @244,5 @1zs,3 @b,3 a 1n @u,2 -1d @u,2 @5,2 h \
@5,2 1n @4,2 -h @2,1 l @5,2 g @5,2 1l a l 1m @pg,1 -3e @pw,2 @k5,2 @8,3 @r6,2 @8,3 a l @6,1 8 @6,1 q @5,2 @ll,2 p 8 1l n 1m @225,3 -32 @1v,7 @22g,5 @b,5 \
q 1m @7,3 -17 @c,7 @22g,5 @5,3 -6 @tf,2 n 1n o @2b,1 -1g @2d,2 @5,2 @2k,2 l 1n q @2t,4 @5,2 @b,3 1l n @2l,3 -3g @2,1 12 @21m,2 @8,3 h @8,3 -c n @2t,7 h \
@5,2 7 8 1o a 1p @10,1 -3l @2,1 12 @5,2 3 @2,1 13 a 1q @4,1 -3 @6,2 @5,2 3 -jrdkl 13 1o @3u,3 -2x @3u,6 r a -hys8p 9 @2,1 17 8 1o n @10,2 -2j @p,2 1p \
@3,1 4 @5,2 n 1q @4,1 -4 @2,1 15 @5,2 @15,2 15 1o @26,3 -30 @10,2 @15,4 s n @15,2 -jred5 19 1k 7 z @7t,3 -g66ws -8o @2,1 12 @5,2 3 @2,1 13 a 1n @4,1 -4 \
@6,2 1n @9i,1 3 @2,1 14 1l @1v1,3 -32 @9e,1 p @1v1,4 p a -g67i8 @2,2 18 z @6b,3 @n,1 -2e @2,1 12 @5,2 4 @2,1 13 n @10,2 -4 @10,2 @5,2 @b,2 14 1l @1tg,3 \
-33 @15,3 @d1,2 @d6,2 n -hytmo a @2,1 19 7 z 1o a @n,1 -2x @2,1 17 @5,2 12 @2,1 18 1o @1m,2 -20 @j,1 18 @2,1 13 z 1o n @d,1 -1d @2,1 19 @j,2 1o @c,1 -s \
@2,1 2e 5 1k 12 8 1l 13 1m @11h,3 -8t @11h,6 r @11s,7 @86,3 r 1m @11h,3 @8i,4 @n,4 17 d -jrdkj @11s,2 s @5,2 @8i,2 s 13 1n 14 @5v,1 -1i @5f,1 l 14 @3,1 h \
@2,1 m 1n 17 @4,1 -h @6,2 @5,2 @b,3 1l 13 @8a,3 -3j @8a,4 @8i,5 13 @8,2 13 @67,2 7 @6c,3 -jred3 @8i,2 s 8 1l 1b 1m @yn,3 -38 @y0,7 1c @26,3 -jrdyt @26,4 \
@5,2 1m @yn,3 -18 @n,6 s 1f @i,2 -c @i,1 t @n,5 1b 1n 1c @2b,1 -1k @2d,2 @5,2 @2i,2 n 1n 1f @2t,4 @2,1 i 1l 1b l 1m @xu,1 -30 @2c,1 14 @2q,4 @8,1 h @2f,1 \
14 -jrerd -c 1b @2l,2 7 @6,1 s @5,2 i @5,1 t 12 8 1o @9y,3 -3y @2,1 14 @a3,4 15 13 @3,1 -5 @2,1 19 @h,2 @q,2 -1w @3g,2 @9p,1 h 13 @3,1 12 @2,1 1a 8 1o 1b \
@r,2 -2p @r,2 @5,2 5 @2,1 16 1b @w,3 1b @h,2 @m,1 -1y @2,1 1b @5,2 @t,2 1c 1k 12 z @7b,3 @7p,1 -96 @92,2 @5,2 5 @5,2 @ai,3 -5 @9i,4 @b,2 15 @n,2 @9d,2 \
-35 @jf,2 @mj,4 r 13 @8h,1 9 @2,1 1b z @5n,3 @n,1 -2j @15,4 6 @u,2 1b @10,2 -6 @2,1 16 -jrf5o 6 @k,2 @x,2 -22 @km,6 s 1b @12,3 1c 12 z 1o 13 @p,1 -37 \
@2,1 1b @r,1 @a0,5 2g z 1o 1b @c,1 -1f @c,1 1d @2,1 13 @e,4 2j 3 4 1r 6 7 1s @2i6,4 -edm6b -lm @2,1 k @2,1 g b h @4,1 5 @8,2 @5,2 f @2,1 l a i @4,1 -p \
@2,1 10 @5,2 @g,2 10 9 a 1t -edmrp -2z -edn5z k @5,2 l @5,1 l @b,3 b @6,2 @b,5 1s @2fu,4 @u,1 -2o 1u -edm69 k -edmdf m @8,2 -6 @1f,2 b q @c,2 -g @c,2 1u \
-ef0qp -1 @5,2 q -g68ar -6 @2,1 l n i @o,2 -r @7,2 @2,1 g i @f,2 6 @8,2 @5,2 g @2,1 m 9 n 1t b @1q,1 -3n @2,1 11 @1s,1 -g @8,3 l @8,3 -f n @26,2 a @6,1 m \
1t -g68w5 @2b,2 n 7 1s u a v @1f,1 -3c @2,1 11 v @15,1 5 @2,1 12 a @3,1 -5 w @3,1 17 @2,1 13 u a -edmrr -34 @2,1 16 @5,2 z -g68w7 17 1s u n @r,2 -29 @r,2 \
@w,4 13 n @u,2 -5 @6,2 @5,2 @b,2 14 u n @1s,2 -37 @1s,1 o @5,2 k -g69af o n @13,1 b @2,1 19 6 7 1v 9 a b -ednka -8s @2,1 11 @5,2 5 @5,2 a @3,1 -4 @2,1 16 \
9 a -cl21a -24 -edo5q 17 a @3,1 x @5,2 1v 9 n @o,2 -24 @2,1 12 @5,2 6 @5,2 n @3,1 -6 i @3,1 18 @2,1 14 9 n @p,1 -39 1w -edo5o 18 -edojy l @8,2 c @2,1 19 \
7 1v u @1i,2 -2q @2,1 17 @5,2 10 @t,2 u @g,1 -27 @2,1 29 1v u @16,2 -11 @c,2 @5,2 @h,2 1a u @10,2 -29 @2,1 1a @2,1 11 1r 6 12 1s @1c3,4 @6t,2 -7x @6t,1 n \
@6y,3 -ef0xv m @b,2 -g68ap -7 -g68hv n @5,2 -1 @5,2 b 17 @i,2 -13 @i,1 @n,5 n @b,2 @n,9 @1bc,3 @4y,1 -1f @7j,2 @5,2 h @7j,2 i @68,2 -h @2,1 n @5,2 @7u,4 \
13 @7m,3 -3q @2,1 12 @9s,2 -g @2,1 12 1t b -ef1c5 -g @5p,1 @b,3 -f @b,2 @n,2 @9,1 -t @5y,1 @68,3 m @5,2 1s @19o,4 @27,2 -2u @2c,6 o @b,2 @27,1 -8 @2c,6 o \
b 1f 1u -egfb5 -14 @i,2 @5,2 @n,3 @b,2 @n,3 o 1u -g7mv5 -2 @5,1 p @18i,3 @d,2 -1i @d,3 @5,1 @d,3 1c @2s,1 -8 @35,3 @u,3 -g @c,2 @u,5 1f @f,1 -9 @2,1 o 9 \
1b @30,3 -3u @2m,1 13 b -ef1qf -g @2p,1 @3m,3 @3b,3 @b,5 14 @n,2 i @a,1 -v @2,1 14 @9,1 -g @8,3 m @2,1 15 @8,2 12 1s u 13 @ag,2 -3n @aa,2 @5,2 @ct,2 13 \
@ag,3 @al,2 14 @al,4 15 u @4i,3 -39 @ag,2 @4i,4 o 13 @al,3 1a 1s @156,4 @o,1 -2d @60,2 @6a,2 v @2s,2 @19,2 o @8,2 1b @16,2 @ep,2 15 @5,2 6 -hyuf7 16 u 1b \
@16,2 -3c @16,1 p @5,2 n @5,2 1b @19,1 a @2,1 1d 6 12 1v @8z,3 @9g,1 -9a @2,1 13 b 17 @b4,3 @9s,2 g 13 @b4,2 -6 @b4,2 @5,2 @d,2 14 9 13 @b7,2 -3c @b7,1 m \
@5,2 o @5,2 13 @bc,3 1a 1v @78,4 @o,1 -28 @2,1 o @13,2 b 1f @4,1 7 -ef24q n -g69oq h 1b i @4,1 -7 @2,1 15 @5,2 6 @2,1 16 9 1b @16,2 -3f @16,1 n @5,2 p \
@5,2 1b @19,1 b -g6aa6 1c 12 1v u 13 @n,1 -30 @2,1 1b @5,2 10 @2,1 1c u @1u,2 -2b @2,1 1c @l,1 11 1v u 1b @d,1 -13 @2,1 1d @5,2 @k,2 1e u @13,2 -2d @i,1 \
1e @2,1 12 4 1r 1k 7 1s 1l @hg,2 -9m @hf,2 @5,2 11 @2,1 18 1l @4a,2 -24 @2,1 18 @2,1 12 @k,2 @5j,2 -17 @2,1 19 @5,2 @k,2 1a 1l @gs,2 -26 @67,2 @2,1 13 7 \
1s 1o @d,1 -1o @2,1 2e 1o @a,1 -x @2,1 2g @b,2 @5v,1 -1d @2,1 2g @b,4 2j 1k 7 1v 1l @42,1 -8g @2b,1 2c 1l @2a,1 -10 @2,1 2e @b,2 @9,1 -17 @2,1 2f @b,2 \
-11 @2,1 2h 7 1v @9,1 -1n @2p,1 1g @5,2 19 @5,1 1j 1r 1k @29,3 13 @1n,1 -6p @2,1 1b @5,2 11 @1j,1 1c @b,2 @1i,1 -28 @2,1 1c @29,2 @k,2 1b @d,1 -19 @2,1 \
1d @2,1 12 @8,2 @d,1 -w @2,1 1e -hyv0n 14 12 @2f,3 -1w @2,1 2j @2f,3 @c,1 2m @b,3 -1g @2,1 2n @8,1 -y 1k 12 @2c,3 -6b @2,1 2h 1l @1z,1 -11 @2,1 2k @b,3 \
-19 @2,1 2k @b,4 2n @n,2 @9,1 -1v @6,1 1m 1v -hyvt6 @61,2 1q 2 3 1x 5 6 1y 8 9 1z b 20 d e 21 @2gf,2 -ls @2gf,4 21 @2gf,e i d e 22 @g,1 -y @2jk,2 @5,2 \
@n,8 i @n,2 -6 @n,2 20 d g 21 @20c,3 b @5,2 @2e8,6 -gadmd c d g 22 @2e8,4 @5,2 @2e8,8 b 23 d e 24 @1h,1 -1f -ekk1f a @5,2 @1o,2 @2ld,5 @1o,4 @2b,5 25 \
@l,1 -y @2,1 b @5,2 7 @s,2 @2b,8 @n,3 23 d g 24 @1n,1 -16 @1p,2 @5,2 @2b,7 d d g 25 -gbrlf -h @2,1 b 25 @h,2 @5,2 @h,5 1z @3c,3 j @37,2 -1v @w,2 @j,2 \
@h,2 8 @39,3 j @39,5 @e,4 7 @v,2 20 @2h3,3 -o @2h3,4 @q,2 @2he,9 @b,3 @2i,3 j @2d,2 -1i @13,3 8 @13,5 d j @2e,2 @r,7 23 @1e,m 9 1z l b 20 @2h3,3 -4i @2,1 \
i e -ej6gn @2h3,3 @b,3 -8 @b,2 @a,2 20 m -gadti @2v7,4 @5,1 a -gae0n c b 20 @2h6,2 -1a -ehsah d t -ej6ns @2iv,3 20 @2iv,7 a @2iv,4 23 @19,3 -1g @19,3 -5 \
m @2iu,2 @5,1 d 23 @19,2 1 @19,1 d @5,2 9 @5,2 b 23 @19,2 -1a -ej6ux c @5,2 a @5,1 d 23 t -gae7s @2ip,2 c @5,2 a -gaeex d 1z l i 20 @2h4,2 -1w @2h9,3 \
@11,2 @5,2 @b,3 @2hk,4 @b,4 i @2f,3 -1b @2jq,6 d 20 @2ip,6 @26,3 -15 @26,7 @b,3 2 @6,2 -gadtj a i 23 @x,2 -y @12,3 @23,1 @12,3 23 @10,1 2 -gae7t n 8 9 26 \
b 27 d e 28 @9o,1 -4l @9q,2 @5,2 @9v,2 b f e -ekkfo -3 @2,1 i @9u,2 d e 29 @d,1 -h @f,2 @5,2 @k,4 @j,2 -ekkmt d 27 d g 28 @7e,1 -p @9n,2 @5,2 @9s,8 d g \
29 @a9,4 @g,2 f -gbrzo @7a,3 b 2a d e 2b @18,1 -1h @1a,2 @5,2 @1f,8 d e 2c @1w,3 c @2,1 6 @e,2 8 @e,2 2a d g @1s,3 i @19,2 9 -gbs6t d @b,3 @1m,2 @b,3 8 \
@b,2 26 i 27 @9v,3 -1y @e,3 @98,3 e @b,3 -i @2,1 j @29,5 27 d k @1c,2 @9v,4 9 @a6,4 @n,5 @y,4 i 2a @10,3 -1j @1p,6 @1b,a @b,2 2a @10,3 -q @n,2 -gbrzp 9 \
@8,3 -5 @k,2 @8,2 9 26 l b 27 @9j,2 -49 @9j,2 @9o,5 27 @77,5 @9o,6 27 @9j,2 -1b @9j,2 @9o,5 27 @7g,2 1 @9j,2 @9o,5 l b 2a m -ekkty -1h @1b,3 @5,1 a \
-ekl13 d 2a @az,6 -gbsdy @cd,2 @62,3 @1b,a 2a @1b,9 e 26 l i @2c,3 -1z @2c,6 e 27 @9p,1 1 @2,1 n i @26,3 -y @v,2 @9j,1 a 27 @3,1 f @9o,2 l i @1x,3 -16 \
@r,2 @1x,2 @w,3 2a @w,3 o i 2a @m,1 -z @o,2 @5,2 g @5,2 1y 8 u 1z v 20 @2m0,3 -5l @g6,5 @2mb,5 -i @2,1 @6b,5 @ii,3 @2m3,2 -p @2,1 @2ng,2 8 @2l8,3 -i1kz9 \
r v 23 @r,3 @kq,2 @72,6 @12,5 i -gadf9 9 23 @r,2 -c @r,2 @w,4 s 1z w 20 @8,2 -1l @2mh,5 @d,2 @b,3 -c @1np,2 @5,2 -6 @5,2 w @10,3 -18 @i,2 @n,5 @1b,5 @b,6 \
u 1z l v 20 -g8z93 -4c @2mh,2 20 @2mh,5 @fg,2 @2mh,2 n @2mg,2 l v 23 @4f,1 -k @5d,2 23 @i,1 f -i1ldj n v @ey,2 @k,5 1z @2mn,3 -z @2my,3 @a,1 -b @2mn,2 l \
w @o,1 -l @b,1 14 @2my,4 14 8 u 26 v 27 @3s,3 -4a @43,2 @3s,1 8 d x @a5,4 @40,2 27 @40,6 -i2z5f @2p,2 t v 2a d @i,1 -18 @i,1 s @5,2 -5 @as,1 s 2a @i,2 -d \
@i,2 @n,4 s 26 w @10,3 -1n @3p,6",
  "t @b,3 @o,4 @4n,2 @5,2 w @10,3 -19 @10,6 t 2a @n,6 @b,1 @n,2 u u 26 l v @9g,2 -4g @43,2 27 @3d,1 @43,2 o v @9d,2 @8p,3 -i1lrt g l v @94,2 @4n,2 o @j,2 \
v @e,1 -b @e,1 14 26 @46,3 -10 @2,1 14 w @a,1 @46,2 15 @b,3 -m @2,1 15 @b,2 @n,2 15 6 1y z @x2,4 @2kl,3 -ao @2kl,7 @2kw,b @n,2 @2kl,2 -m @2kl,5 -g90fw d \
@2kw,5 i -g908s 7 b 23 @x,3 -14 @x,4 7 @18,4 -ej722 -f @b,1 j @18,4 d @n,2 @x,2 -n @18,2 @x,1 @2n9,5 @8,3 7 @uq,3 @2ei,2 -1j @8,1 @2en,4 @5,2 @b,3 -a \
@2fl,3 @b,3 q i 23 @2ly,3 @n,6 q @b,3 -a @6,2 @b,5 9 1z 11 b 20 1j -eht31 -4e @2lb,3 @5,1 b -ehta6 c 20 @2lb,2 -g90n2 n b 20 -egeww -10 @2lb,2 20 -g7mgw g \
@2m4,4 23 @o,2 -14 @o,1 d @5,2 a @5,2 23 @r,1 2 @t,3 23 -ehthc -10 @2,1 n 23 @t,2 -g911c n 1z 11 i @1c,2 -1k @2,1 n @2lq,4 -e @2,1 @2sk,3 @x,2 -i @x,2 \
@2,1 @2m4,5 13 z @qe,4 @4p,3 -42 @2,1 @50,5 d @b,3 -g @2,1 j 1i -ej797 @b,3 @n,2 g -gaem2 -o @4s,4 @8,3 -3 @2,1 @8,3 b 2a @u,3 -15 @u,5 -ej7gc @15,4 -f \
@b,7 @n,2 @x,2 -p @2,1 k -gaet8 7 10 @14,2 @5,1 q @p2,3 @4z,2 -1m @1a,1 r @d,2 -4 @5,2 @b,3 -b @b,3 @5,1 @b,2 s i 2a @i,2 -17 @n,4 @10,2 r @b,3 -c @i,2 \
@y,4 s 9 26 11 b 27 @54,2 -4j @59,7 27 @48,1 @62,4 27 @57,1 -11 @2,1 o 27 @57,1 f @2,1 o 11 b 2a -eht32 -15 -ej7ni o 2a @l,1 f @2,1 o b 2a @n,4 2a @n,3 p \
26 11 i @16,2 -1n @j,2 @5i,3 @d,1 -e @2,1 14 11 i @5v,3 14 @b,4 15 1y z @lq,4 @36,2 -52 @9d,4 @2oy,2 r @b,2 -i07lm -b -hyt8c r @5,2 @2ob,2 @lb,3 @i,2 -18 \
@3y,4 @9d,2 r @b,2 @n,2 -i07ss @n,3 -4 @5,1 @l2,4 -hyt18 -1m -i07lo n @5,2 @2on,2 o w 23 @9,1 -h @2,1 o @5,2 h @5,2 u 1z @2on,3 -3u -hytmm 14 @2on,2 -e \
-hyu0w 15 11 v @2n,1 -k @b,1 15 @b,5 @n,2 @9,1 -y @24c,4 l @24c,2 z @jk,4 @27,2 -39 @5n,3 @6a,4 @b,2 @27,1 -c @27,2 @2c,4 @je,3 @65,2 -19 @6a,6 t @b,2 \
@i,1 -d @i,2 -i1m64 -4 @jb,3 @2e,1 -w @2g,2 @2k,2 w 2a @4,1 8 @2,1 p @8,2 u 26 @2f,3 -39 -i0872 15 v @54,2 @24,1 16 @2q,4 @b,1 16 -i08lc -e @k,2 @6,1 6 \
@e,1 t @5,2 l @b,1 u 5 6 2d 8 9 2e b 2f d e @zc,1 -ao @2,1 i @ze,5 d e -elylv -h @2,1 @b,3 9 @b,2 2f @ze,3 @x2,3 @zp,d @b,3 b 2g @10,3 -1i @10,7 @1b,7 \
-elz04 @b,2 e 2g d g -gd65v -r @2,1 @10,5 e @b,3 -i @2,1 j -gd6k5 9 2e i 2f @zb,3 -1o @zb,7 @zm,6 @z2,2 2f @og,2 -e @og,2 @5,2 -4 @5,2 i 2g d @14,1 -17 \
@c,3 @5,1 @c,3 2g @n,4 t @b,2 @p8,2 t 9 2e l b 2f @yk,2 -4e @yk,1 e @5,2 9 @5,2 2f @wn,2 1 -gbsl3 @yp,4 @5,1 e b 2f t -ekl88 -1c @yp,3 @5,1 a -eklfd d 2f \
@19o,3 @xu,2 -gbss9 a l b 2g @13,2 -15 @zs,2 @zx,4 e 2g -gbsdz 1 @2,1 n b 2g @x,2 -y @x,2 -ekl89 a 2g @u,1 f @2,1 o 2e l i 2f @k,1 -1o @m,2 @5,2 f @2,1 o \
i 2f @pr,3 o @5,2 @z9,2 o l i @19,2 -17 @i,2 @5,2 @n,4 @16,2 -z @16,2 @2,1 g 8 9 2h b 2i @5y,3 -48 @2,1 j @5y,3 -elz79 d d @8,1 -i -elz05 s 2i @45,2 -e \
@5p,1 @4l,4 @5,2 b 2j @i,2 -16 @i,2 d -end6b -4 @5,2 2j @n,9 t 2h i @10,3 -1r @8,2 @5a,3 @5,2 @1b,4 @5l,5 @b,2 i @10,3 -18 @n,4 @10,3 @b,3 -f @6,1 u @n,4 \
u 9 2h l b 2i -ekktz -4i -elzef o 2i @3e,1 e @2,1 p b 2i @4p,1 -10 @2,1 p 2i @3h,1 e @2,1 p l b 2j @l,1 -17 @2,1 p 2j -gd6yf e @2,1 p b 2j @n,2 -elzsp p \
-gd7cp f 2h l i @13,2 -13 @13,2 @4n,2 i @x,1 -b @2,1 14 l i @r,1 -j @2,1 14 @b,4 15 2d 8 u 2e v @9a,3 -5f @32,3 @xv,3 t 2f @wf,2 -e -i2zjp @wv,4 @5,2 v \
@9a,3 -18 @n,7 2g @n,4 u @x7,3 @5,2 2e w @10,3 -1r @xf,2 @d,4 @1m,3 @6,1 -f @b,1 v -i2z5h -6 w @x,3 -g @x,6 v 2g @f,1 -f @2,1 p u 2e l v @32,1 -3r -i2zxz \
14 @xm,4 15 @b,3 -l @b,3 @34,2 @b,2 2e @xm,3 -12 @xm,2 @xl,2 l @h,1 k @5,1 u 8 u 2h v @6j,3 -3e @2p,1 @5w,3 -6 @5,2 2i @2u,6 -i4dpv @1x,3 v @6j,3 -1a \
@6e,1 v @n,3 @5,2 2j -i4dpx -g @2,1 q 2h w 2i @2e,1 -z @7,1 p @5,2 g @2,1 q w @i,4 p @2,1 h u 2h @2i,3 -36 @21,1 16 @2i,2 -c -i30c9 16 @2t,5 16 @8,1 -b 2h \
@2i,2 2 @6,1 v @5,2 l @5,1 w 6 2d z @ik,4 @sn,3 -a6 @sy,d -ej798 7 @k,2 @rh,2 @rn,2 @rs,5 b 2g 10 -eklmi -16 @i,1 r @5,2 -2 @5,2 @b,2 @i,1 -d @i,1 s 10 \
-gbt6i @n,2 s @hk,3 @d,2 -1p @10,7 @1b,5 @mi,3 @o,3 i @10,3 -18 @c,7 @1b,5 t @n5,3 @5,1 u 9 2e 11 b 2f @sk,1 -4o @sm,2 2f -gaf7i f @2,1 p b 2f @sk,1 -12 \
-ej81s o 2f @ms,1 @yi,2 p 11 b 2g @l,1 -17 @2,1 p @m,2 b 2g @i,1 -d @2,1 p -gafls g 2e 11 i @d,1 -11 @2,1 15 @sp,2 -d @2,1 16 @b,3 -k @2,1 16 i @l,1 @t0,2 \
17 z @fq,4 @3p,2 -4d -eklto @3u,4 @5,2 @b,2 @3p,1 @2j,4 @5,1 -4 -gbtdo t b 2j @i,2 -18 @i,1 t @5,2 -3 @5,1 s @b,2 @n,2 @i,1 @4h,4 @n,2 @fk,3 @8,2 -1s \
@10,5 @5,2 @b,2 @3u,5 @b,3 u i @10,3 -19 @v,2 @1n,4 u 2j -gbt6k -e @2,1 q 9 2h 11 b 2i @3m,1 -3z @3o,3 g b @3n,2 @30,1 15 11 b -ekm7y -i -gbtry 15 @b,4 16 \
@q,2 @3l,2 -13 @2,1 17 @3l,3 @2,1 17 @b,3 -j @b,2 @a,2 2d z @eq,4 @28,2 -4d @t7,5 @2d,2 2f @t2,1 -c @2,1 p v @6j,3 -g @c,2 -gaem4 -4 2g @c,1 g @2,1 q \
@eb,3 @5,1 -y @l,2 @2,1 i w @3,1 8 @2,1 18 u 2e @t4,3 -3d @st,1 17 @t4,2 11 -i1mri m @sy,2 @e,2 @b,1 5 @6,2 @5,2 n @5,1 v z @db,4 @1g,1 -3i @2,1 @16,2 h v \
@3v,2 a @3v,2 -i30qk h 2h @1f,2 -9 @1f,2 w @9,1 a @5,1 19 u 2h @1c,2 -3h -i1n5s u @5,2 o @5,1 v 2h -i1mrk 4 @2,1 1k 1x 5 1k 1y 8 1l 1z 1m 20 @37f,2 -ci \
-i06et @1f3,4 @5,2 20 @37f,2 -d @37k,3 -jss4z @37k,2 u 1m @1jq,3 -1a @n,5 @1f8,2 23 -jss51 -c @2,1 n 1z 1n 20 -jrdkl -u @37w,2 @37q,2 1n @f,2 6 @2,1 o \
@2,1 h 1l 1z @37q,3 -32 @37q,3 -b @8,3 i @8,1 15 @37y,2 1z @373,2 6 @37t,2 @5,2 j @5,1 u 8 1l 26 1m @1hk,3 -3h @jd,3 @1u,3 u 27 @1b,1 -d @1u,2 1m 2a \
-i1kl1 -g @2,1 o 2a @1m,2 @1q,2 26 1n @4,1 -v @2,1 15 @5,2 7 @2,1 17 1l 26 l -jssxj -35 @1i,3 @5,1 k -jstbt u 26 @1o,2 5 @b,1 v -jssxl j 1y 8 1o 1z @38n,2 \
-3h @38n,2 1p @2z,2 @5,1 17 1z -ljzp1 -6 @2,1 1d @h,2 -jred5 -20 @2,1 1d @2,1 13 8 1o 26 @k,1 -1h @2,1 1e @h,1 12 @8,2 @d,1 -n @2,1 1g -lk0hl 13 1k 1y z \
@5h,3 -hyt18 -8c @37q,2 1m -i07lo 6 -jrf5o 17 1z @3,1 -7 @2,1 1e @h,2 -hytmo -25 @2,1 1e @5,2 11 @2,1 1f z @3t,3 @o,1 -2q @o,2 @5,2 8 @5,1 18 26 @3,1 -8 \
@2,1 1g @h,2 @m,1 -27 -jrfr4 1g @2,1 13 1y z 1o @d,1 -24 @2,1 2j 1o @a,1 -s @2,1 2n @b,3 -1j @2,1 2n @b,4 2r 5 1k 2d 8 1l 2e 1m 2f @l4,1 -a7 @nr,2 -ju6ph \
h 1m @5,1 8 @5,1 16 2e 1n @4,1 -8 @4p,2 @4,1 @n,3 @4m,2 -21 @4m,1 w @4r,4 w 2e @4m,1 3 @2,1 1h 8 1l 2h @x,2 -2t @p,1 17 1m @m5,1 9 @5,2 2h @3,1 -9 @2,1 1i \
@h,2 l -ju7hz -23 @u,1 x -ju7i1 l @2,1 11 2d 8 1o 2e @1i,1 -2e @j,1 1h -lle9h 13 1o @16,1 -n @4o,1 2o 8 1o @b,1 -1m @b,1 2o 1o @o,1 -m @b,1 2s 1k 2d z \
@2q,3 @41,1 -93 @36,1 19 -jstq4 8 2e @3c1,2 @5,1 1i @e,2 @3c,1 -29 @2,1 1i @2,1 14 z 1l 2h @d,1 -1e @2,1 1k @2,1 12 1l -jsubk -r @2,1 2q 2d @46,3 -2g \
-lk1a4 2s @n,1 -t z @5,1 19 -lk1vk 25 3 1x 1r 6 1y 1s @1oc,4 @2zx,2 -lx -egfib @302,4 @5,2 @b,2 -g7mv5 -9 @2z8,5 -g7n2b p b 23 @30p,3 @n,6 p @b,2 @n,2 \
@i,2 @n,4 q @1n9,3 @8,2 -1l @10,4 @31p,2 p 20 -g7mv7 -9 @2,1 o i @u,3 -h @p,2 @u,5 23 @h,4 9 1z 1t b -egfwl -3x @30e,4 -f @30e,2 @b,3 -h -g7ngl 14 b \
-eggav @30p,2 15 @n,2 @30h,2 -w @30p,3 -f 1t i @i,1 n @30p,4 1s @1ll,4 @2p,2 -30 @2p,2 1u -ehtvl -2 @5,1 q @b,2 @1v,1 -a @20,3 -g91fl @20,3 b 2a @i,2 -16 \
@i,2 @5,2 -1 -ehu2r q @b,2 @i,1 @n,7 r @1ko,3 @10,2 -1o @8,2 @30,5 27 @2y,1 -a @2,1 p i @u,3 @3h,2 r @u,5 2a @h,2 -g91fn p 9 26 @36,3 -41 @2o,1 15 @36,3 \
-g7nuv 15 @3h,5 @b,3 -f @b,2 @n,2 @39,2 -y @2,1 16 @9,1 @346,3 @6,1 o @2,1 17 @8,2 1y 1s @1j9,4 -g68ar -40 @1h,1 n -hyuf7 i v @54,2 7 @54,2 @8,1 h 1z w \
@4,1 -6 @32w,2 @5,2 7 @2,1 17 u 1z @32w,2 -3f @4j,1 q @331,4 r 1z -g68w7 9 -hyv0n 1f 1s @1hl,4 @11,1 -2j @37,2 @13,2 v @5,1 8 @x,2 26 @3,1 -7 @2,1 1g u 26 \
1t -hyv0l -2b @x,2 @5,2 p -hyvev s 26 @10,1 8 @2,1 1i 6 1y 1v @9e,4 -ef24q -9w @2,1 o 20 -g69oq g @2,1 @92,3 @9,1 -h @b,2 23 @32z,2 @b,2 1z @32w,2 -w \
@32w,2 @5,2 7 @2,1 17 9 1z 1w -g6aa4 -3i -edojy o @5,2 p -g6aoe o 1z -g6aa6 @331,2 1e 1v @7e,4 @14,1 -2d @2,1 p 27 @16,4 b 2a -eggp6 -h @2,1 q 2a @b,2 \
-g7o96 q 26 @1c,2 -z @2,1 18 i @9,1 8 @5,2 9 26 @1c,2 -3m @1c,1 p @5,2 r @5,2 26 @1f,1 a @2,1 1h 1y 1v u 1z @n,1 -3d @2,1 1f @5,2 11 @2,1 1h u @20,2 -2g \
@317,2 @2,1 13 1v u 26 @d,1 -15 @f,2 -hyvt6 12 u @10,2 -10 @31j,2 @2,1 14 1r 6 2d 1s @11i,4 @98,2 -92 @98,1 r @a0,3 @5,2 @b,2 @8e,1 -b -g91mr @8j,4 @5,2 b \
2g @i,2 -17 @n,4 @a0,2 r @b,2 @n,8 @119,4 @96,1 -1r @2,1 q @5,2 h @5,2 i 2g @4,1 -h @6,2 @5,2 @b,3 9 2e 1t b -ehuh1 -46 -g9211 16 @9o,4 17 @b,3 -i @b,1 17 \
b -ehuvb -g -g92fb 18 @n,2 @9d,1 -11 @h,1 r 1t @e,1 p @5,1 t 1s @zr,4 1u -ej8g1 -3a @27,1 s @5,2 @2z,2 s @b,2 -gag01 -c @27,1 t -gag03 -2 b 2j @f,2 -g \
-ej8n7 @k,4 @5,1 t 2j @f,1 -d @2,1 r @zi,3 @28,1 -11 @7,2 @2e,2 i @5,1 a @2,1 19 9 2h @26,3 -3k @26,6 19 1t b -ej91h -j @b,1 19 @8,1 -g @k,2 @6,1 5 @6,1 u \
@5,2 q @5,2 2d 1s @yc,3 @18,1 -4i -i08zn 18 @5,2 9 @5,1 19 2e @3,1 -9 @2,1 1i u 2e @ad,2 -2d @ad,1 t @aa,1 p 2e @3,1 12 @2,1 1k 1s @x6,3 @r,1 -2r @m,1 1a \
-i1nk3 a 2h @5,1 11 @2,1 1m u 2h -i09l3 -2i @2,1 1m @2,1 13 6 2d 1v @6z,4 @98,1 -93 @9a,2 @8y,1 h b 2g @6,1 9 @2,1 r @8,2 2e @9a,2 -9 @2,1 19 @5,2 9 @2,1 \
1a 9 2e 1w -g7ouk -3r @9a,1 r @5,2 r -g7p8u r 2e @8b,1 9 -g7oum 1k 1v @5b,4 @11,1 -2k -ehv9m s @1b,3 @5,1 b -g92tm 19 2h @13,2 -a @2,1 1b @8,1 a 9 2h \
@10,2 -2k @10,1 s @5,2 t @5,1 t 2h @13,1 8 @2,1 1n 2d 1v u 2e @9w,1 -3t @2,1 1k @2,1 13 u -hywem -10 @2,1 2r 1v u 2h @a,1 -18 @2,1 1o @2,1 15 @e,2 -12 \
@2,1 2w 1x 1r 1k 1y 1s 1l 1z @f3,1 -bv @2,1 1f @2,1 13 1l @4e,1 @3ay,2 2l @e,2 @fj,2 -1b @2,1 1i @e,4 -w @2,1 2p @t,2 @3bd,2 -26 @2,1 2r @3bd,2 1s -jrgjn \
1b -jrh53 1w 1k 1y @3b7,3 -6w @1n,1 2o @3b7,2 -12 @2,1 2s @b,2 @9,1 -1c @2,1 2t @1v,1 -13 @k,2 @6,1 q @6,1 1u -hyvta 1i 1r 1k 2d 1s 1l @12,1 -65 @2,1 2q \
@1z,4 2u @b,3 -1g @2,1 2v @1f,1 -x @k,2 @6,1 g @6,1 22 -jrgjr 1h @t,2 @13,2 -5i @13,2 1v -jrhxm 1n @5,1 20 2d @19,1 o -jrhxq 3x 1 2 2k 4 5 2l 7 8 2m a \
@yu,1 -qv @yw,2 @2,1 12 2m @4j8,2 -o @2,1 18 @ye,1 14 8 2m @12g,2 -1j @48w,2 @4j6,2 2m @c,1 -o @2,1 2e 7 8 2n @a,1 -1u @2,1 2g 2n @a,1 -q @2,1 2j @b,3 -1q \
@2,1 2j @a,2 2l 7 z 2m @z6,1 -5s @2,1 2f 2m @y4,1 -u @2,1 2i @b,3 -1k @tm,1 2i @b,4 @n,3 @9,1 -1v @6,1 1r @5,2 y @ty,1 1v 5 2l 12 8 2m @4aw,2 -7r @4a0,2 \
@20,6 2i 8 2m -ljzp1 -1m @2,1 2h @b,4 @q,3 @9,1 -24 @w8,1 1x @5,2 v @5,1 21 @c,2 z 2m @1b,1 -68 @2,1 2k @vb,3 @5,1 11 @1i,2 12 @6,2 m @6,1 1z -jrf5s 12 4 \
5 2o 7 @w,2 -72 @17,1 @11,3 s @11,2 7 -ljzp5 q @2,1 2y 2o 7 @n,1 -4j @2,1 2x -lk1a8 32 5 2o 12 @d,1 -4a @2,1 30 -ncltl 2z 2o @c,1 -1n @2,1 6q 2k 4 1r 2l 7 \
1s @7z,1 -ju @6n,1 1l @5,2 14 @5,1 1o 7 -hyufb w @2,1 2w 2l @3lm,3 -4y @3iz,2 -g69ou 19 7 @3,1 2s @6g,1 35 @w,2 12 @r,2 -6g @r,1 1s @7a,2 17 @5,1 1w 12 \
@7b,1 u @2,1 3b @h,2 @m,1 -5f @2,1 38 @2,1 30 4 1r 2o @d,1 -4a @2,1 6m 2o @a,1 -2h @2,1 7f @b,3 -4x @2,1 7p @7o,1 -2r 2 2k 1x 5 2l 1y @4s,3 -is @2,1 2l \
@4s,3 @115,3 @b,2 -1q @2,1 2p @8,1 -o 1y @3u,2 e @6,1 25 @3a,1 z @t,2 @4j,2 -4j @4j,1 1y @105,2 15 @5,1 24 1y @3k,1 k @2,1 3g 5 2l 2d 8 -nclth -75 @r,2 \
@5,2 13 -ncmm1 2c 2d @x,1 9 @2,1 3m @h,2 @m,1 -52 @2,1 3l @2,1 2z 1x 5 2o @d,1 -5p @2,1 6t @4o,2 -1q @2,1 7o 5 -p57y1 -5h -ncneo 5x 2k 1x 1r 2l 1y @2u,1 \
-gj @2,1 3f @2,1 2z @8,2 @38,1 -29 @2,1 3s @34,1 3f @h,2 -lk2o7 -49 @2,1 7h 2l @9,1 -2h @2,1 7p @t,2 @9,1 -5t @6,1 5b -ncosu 2i"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block087
