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

/-! Deterministic central-range partition subtree with 1266 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block011
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (1 / 4), (267857142857 / 500000000000)], ![(1109 / 1280), (5 / 16), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨3921, "15 1 9 w 2 76epz5rz cre66i9s 0 8df 9vk 1 h 1s 2 vj5iyvt 1lf9rta8 0 gk7 jr4 1 x 3k 2 1du3gt55 2jvmu3nk 2 73bz3gf7 @l,1 2 74vcjb3l @3,1 1 z 3k 0 \
gxh jr4 0 y1l 13i8 0 xob 13i8 1 1t 74 1 1v 74 1 1x 74 1 1z 74 2 3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 0 wxr @o,2 6nt 7wg 2 wvlsc85 @1i,1 2 1sziur43 \
36ujjmkg 2 7fmym9u9 @1c,2 7e3l6f5v @3,2 7h6c24in @3,2 3qz0e0xf @r,2 qoq6u1t @r,2 1w9t 270g 2 xjtx0wb @26,2 1vwj 270g 1 j 1s 1 11 3k 1 13 3k 1 21 74 1 23 \
74 1 25 74 1 27 74 2 7bsj0n5b @36,2 2p9 35s 0 1 2 3 4 5 6 7 -lrxnf rs -lry1p 1d @5,2 -q @5,2 6 7 -nj57f -r -nj5lp 1d 7 -nkjrv -q @5,1 1e 8 5 -lryfz -l 6 \
-nhrfj 1a -nj5zz o 5 6 -lqk9u -m @2,1 o 6 9 -nhrts n -nhs0y p @5,2 0 @5,1 o 4 5 a 7 -ltc7v -5e @1e,3 @5,1 -q -ltcm5 1e a @19,2 -t @19,2 @5,2 -r -nkk65 1f \
@1e,3 -k a @1c,1 @1e,4 a @1c,1 -l 9 -lryu8 o -lqkgy p a @1c,2 -2 @1h,3 -nj6e8 -1 @5,1 q 3 4 b @2l,3 -5l @17,5 @5,2 6 7 -pbrbv -s c -pad5p 1f @2,1 o @8,2 \
-1g @8,2 1g @2,1 n 8 b 6 d @31,1 -17 @2,1 o d @1q,1 0 @1s,2 6 c -p8yzj -1 e @3,1 o -padjz c c @3,1 -c f @3,1 @8,3 b @3i,3 -1l @3i,4 @21,3 6 9 -p8zds -1 \
-p8zky p @5,3 c @6,2 @2,2 4 b @3l,3 -6b @3g,2 @5,2 -s @5,1 1g a @26,2 -u c -pbrq5 1g @2,1 @2e,5 @8,3 n 8 b a @29,2 -16 @2,1 n @5,2 1 @2e,2 a @26,2 -1 g \
@26,4 c h @2f,2 @6,2 @5,2 @g,2 c b @4i,3 -1k @4i,5 -nj6le q a 9 -pady8 -2 @2c,2 q @2k,3 @8,1 -q c -pae5e q @2,1 o i 2 3 j 5 6 k -lp6at -63 @2,1 o k \
-lqkv9 1 @2,1 o 6 l -ngdut -1 e @3,1 p @2,1 c l f @4,1 -c -nhsf9 c @5,2 c @5,1 d 5 6 m -lp6w7 -1q -lp7ah o @5,2 1 @5,2 6 m -ngeg7 0 l -nf0a1 p -ngeuh p \
@8,2 -p l @6,2 @2,2 j 5 a @1l,2 -3e @1l,2 @5,2 0 h @6,2 @2,1 d a l g @1e,1 -d @1l,2 g n -nhsf7 c -nge1x p @5,2 -d -nhsmd q l h @f,1 -11 @h,2 h @h,3 @c,1 \
@h,3 -c @5,2 5 a @23,2 -2f @23,1 p m -lqlgn 1 k @29,2 @8,2 a m l @24,1 -q @2,1 p @26,2 0 @2e,3 l -nht0n -o @2,1 @b,6 3 j b 6 d e n -ngdur -3i @1z,3 @5,1 \
-d @5,1 q @b,3 @6,2 @b,5 p d f @7,2 -11 @2m,5 @5,2 @b,3 @t,3 @b,5 6 c e n -p7ler -11 -p7llx p @5,2 -d @5,2 @b,3 @6,2 q @b,5 c f n -p8zz7 -12 @c,3 @5,1 -e \
@5,2 @b,3 @n,4 @b,4 b 6 m d @3b,1 -2f @3d,2 d @3d,5 @b,2 -p @b,6 q 6 m c -p7m07 -q @2,1 q c -p7meh 0 e -p67u1 q @5,1 c @e,3 -13 @e,3 f @f,2 @2,1 d @5,2 d \
@h,2 j b a d @67,3 -3v @67,6 p @b,3 @6d,3 @b,5 d @6d,3 -12 @c,6 q @b,3 -e @n,7 a c g @3l,3 -p906d @3a,4 @5,2 @b,3 -d @b,7 c h @n,a @b,3 @n,7 r b a @3x,3 \
-2g @3x,4 1 @48,4 @7j,1 -p @7l,2 @48,3 h @a5,3 d a @3x,3 -12 g @3,1 p @2,1 d c g @3t,1 -d @3x,2 @5,2 @40,2 d m c h -p90kn -13 @2,1 d @5,2 c @5,2 c h @g,1 \
-c @i,2 @5,2 @n,3 2 3 o 5 6 k e -lnt4d -6q p -lnt4b d -lntil o e @6,2 -c @6,2 @5,2 -b @5,2 k f @7,2 -11 @c,7 @b,3 @n,2 p @5,5 6 l e p -nf0ob -12 -nf12l o \
@5,2 -b @5,2 @b,3 -c @6,1 p @5,5 l f @7,2 -11 @n,4 @c,3 @b,3 @n,4 -ngf8r @5,3 5 6 q k -lntwv -2j @2,1 p k -lmfqp -2 @2,1 q @b,3 -o @2,1 q k -lnub5 -2 \
@2,1 q 6 q l -nf1gv -o @2,1 q l -ndnap -2 e @3,1 q @2,1 d @e,3 -11 f @3,1 p @2,1 d l f -nf1v5 -e @2,1 d @5,2 d @2,2 o 5 a k g p -lp7or -3t @3o,3 @5,1 \
@3o,3 @b,3 @4b,4 @b,4 k h @7,2 -10 -lp831 @c,4 @5,2 @b,3 -c @b,7 a l g @38,2 @4b,2 @3d,4 -ngfn1 p @b,3 -d @b,7 l h @7,2 -11 @7,2 @c,5 @b,3 -d @b,7 5 a \
@4b,5 @40,3 -1 g @3,1 p @2,1 e q k -lp8hb -11 @2,1 p @e,3 h @4f,2 @2,1 d a q l g @3z,1 -12 @41,2 @5,2 c @2,1 e l g @3z,1 -f @2,1 e @5,2 c @5,2 q l h @n,2 \
-ngg1b d @5,2 d @5,2 l h @4t,4 h r -nf1v4 d -nf229 c @5,2 1 @5,1 d 3 o @i5,4 @72,2 -49 @7p,7 @80,8 @3u,3 d @7p,3 @4c,6 @80,d 6 c e p -p688b -12 -p68ml q \
@5,2 -d @5,1 p @b,3 -c @b,6 q c f @7,2 -13 @i,2 p -p7msr -d s -p68mk q -p68tp d f @9,2 -p @9,4 c p t @9,1 -q @2,1 d @b,2 d @k,2 b 6 q d e @3r,1 -2w @4g,2 \
@5,2 @2,2 d d @94,2 -f @94,2 @5,2 e r -ndnao d -ndnht c q d @9a,2 -1f @l,2 @5,2 @q,4 @9a,2 @59,3 f @4m,3 @o,1 d @5,2 0 @4m,2 6 q c e -p690v -1f u -p690u \
d -p697z d e @6,2 1 @6,1 c @5,2 0 @b,2 c e r -p4uuo -r -p4v1t d @5,2 0 @5,2 @b,3 1 @b,3 -p69f4 @b,3 q c f @v,2 -1g @v,2 @10,5 @b,3 @6,3 @1b,6 f @v,2 \
@1b,4 @5,1 1 -p69m9 @b,4 @6,2 @1b,4 @5,2 o @l2,4 @62,2 -4b @au,a @6i,5 @ac,2 q d @aj,3 -12 @au,b s -ngfn0 q -ngfu5 d @8,2 -q @8,5 a c g @6a,2 -1g @6j,5 \
@8,2 -q s -p7n70 @8,3 g @6j,b @b,7 @n,1 @b,3 c h p v @1h,1 -1g @d,5 -p7ne5 d @b,3 @o,6 @b,2 h @10,9 @c,1 e @b,3 -r @b,4 e @n,2 b a q @cj,3 -2y @7c,2 g u \
-nf1gu d -nf1nz c @5,2 1 @5,1 d d g @7b,2 -r @c2,7 @b,3 @7m,3 @5,5 q d h @v,2 -1f @10,3 -ngg1a @10,3 @b,3 0 @6,2 @b,2 @5,3 @dd,4 @1b,2 @10,6 @b,3 @1h,3 \
@b,5 a q c g @7u,a @b,3 @6,2 @9a,3 @7u,4 g @7u,3 @7j,7 @b,3 @7u,8 q c h @v,2 -1h @1b,3 -p7nla @15,3 @b,3 @95,4 @b,3 d c h @1b,7 @15,3 @b,3 @16,3 @5,4 e 1 \
2 w 4 5 x @194,2 -fg -ltcm5 1d 7 -luqsb @199,2 1f x @15j,2 -u @15o,3 -nlycb @199,5 x @19a,2 -ltd0f p x -nkkkf m @2,1 o 5 x @19a,2 -l -lrz1e p @5,2 0 @5,2 \
x @14s,2 -3 -nj6le @14x,3 0 @14x,2 4 5 y @1i,2 -5k -lur6l 1f @5,2 -r @5,2 y @1i,2 -u -nlyql @1n,4 @5,1 1g 8 5 y @1l,1 @1n,3 y @1n,5 y 9 -ltdeo -k @1n,3 \
@5,1 0 -ltdlu q y 9 -nkkyo -4 @1i,2 @5,2 -1 -nkl5u q w 4 b x @18,2 -5s @18j,2 @5,2 -t @5,1 1h x 7 -pd5wb -v @18g,2 1h @18g,2 @8,2 @18o,3 @8,3 8 b x d \
@1o,1 -16 @1q,2 @5,2 1 @2,1 n x c z @18p,2 -pbs4f d z @3,1 b @5,2 c 10 @4,1 -c @2,1 @5,3 c @2,2 b @3u,3 -1k @27,3 @18r,4 x @18j,2 -3 @18j,2 r @18j,2 \
@18r,5 @8,3 4 b @40,3 -6g @3v,1 1h @2n,3 @5,2 y @2f,2 -w c -pd6al 1i @2,1 n 7 -pekgr -1h @8,4 o 8 b y @2n,9 o y c 11 @25,1 @2n,2 @5,3 @2n,4 12 @2n,2 \
-pd6ov d @5,2 b @5,2 b @4u,3 @2n,4 @4u,3 r y 9 -pbsio -4 @2n,6 @8,1 -q c -pbspu r @2,1 p i 2 w j 5 x @19j,2 -64 z @19j,3 c k -lrzfp -b 10 @3,1 o @2,1 d x \
l z -nhsf9 -e @197,4 q z @12p,a l 10 n -nj6zn -11 @c,3 @5,1 @c,3 @b,3 @n,4 @b,3 q 5 x @19v,2 -2f k -lqlux p @2,2 @8,2 -o @8,5 x @19s,3 -r @19s,3 -nhtex 1 \
@2,1 @1a3,4 @12i,3 @b,5 j 5 y @2o,2 -3h 11 @2o,4 @2w,3 12 @8,4 y l 11 @21,3 -nj76t p @21,3 @5,1 q @b,5 @2c,4 @5,2 l 12 @7,2 -12 @c,7 @b,3 @n,5 @5,2 r 5 y \
m -ls013 @2z,7 @8,1 @2z,4 -ls0fd p y @2z,4 -nj7l3 @2z,8 @9,1 -p @b,3 -nj7zd 1 @2,1 p w j b x d @57,3 -3m @1ek,4 @4k,3 @5i,7 @4v,4 d @57,3 @18u,4 @2j,4 \
@b,3 -f @b,1 r @2j,5 x c z @17r,2 -14 @17w,3 -paejn @17w,3 @b,3 @6,2 @b,6 c 10 @7,2 -13 @7,2 @c,3 -paeqt r @b,3 -f @b,7 b x @18j,3 -2g @18j,3 @3d,2 z \
@3e,2 @2,1 d @e,3 -12 @e,5 10 @e,4 x m c z -p90kn -14 @188,2 @5,2 d @2,2 c z -p90yx -c @2,1 d z 13 -p90yw d -p7mll d @5,2 -1 -p9161 e m c 10 @m,1 -1h \
@o,2 @5,2 @t,4 10 @t,4 10 @t,3 @o,1 @t,3 0 @5,2 j b y d @7d,3 -4c @42,2 @6v,5 @7o,b d @7o,m @dx,3 @42,2 -14 @42,1 @4u,4 @47,2 @b,3 @6,3 @4n,3 @5,1 s c 12 \
@n,4 @4u,6 @b,3 @i,3 @5,5 b y m d @85,1 -2g @87,2 d 11 @8j,3 @5,3 c @2,1 e @h,3 -13 @h,3 12 @h,2 @8p,1 e @5,2 c @5,1 d y m c 11 @4b,1 -15 -paf53 d @5,2 d \
@5,2 c 11 @4i,2 @4f,4 e 11 @59,4 @4l,6 m c 12 @p,1 -1h @2,1 e @5,2 c @w,3 12 @j,2 -c @u,2 13 -pafjc @o,3 @b,3 @68,3 @b,2 @5,3 2 w o 5 x k z @19l,2 -75 \
@19q,7 @b,3 @1a1,2 p @5,5 k 10 @7,2 -11 @c,3 -lqm97 @c,3 @b,3 -d @b,7 x l z @yo,2 -13 @z7,7 @b,3 @zp,3 @5,5 l 10 p -nhtt7 @zu,4 @5,1 @n,2 q @b,3 -e @n,3 \
@5,1 @n,3 5 x @1aa,3 -2j z @1ab,2 @2,1 e k z -lnub5 -e -lp8vl d @5,2 c @5,1 @1au,4 -12 10 @3,1 q @2,1 d k 10 @d,1 @k,2 e @5,2 @k,3 x q l z -ngg1b -14 \
@1a8,2 @5,2 @wy,3 d -ngg8f d l z @wy,6 -nggfk @ws,2 c @b,3 @6,3 @b,4 d @2x,3 @x,1 -1f @z,2 10 @10,5 @y3,3 @15,3 10 @p,2 -r -nggmp @15,4 @5,1 c @b,3 0 \
@b,6 d o 5 y k 11 @4z,2 -49 @54,5 -lqmnh q @b,3 -e @6,1 @b,6 k 12 @7,2 -11 @c,6 p @b,3 -d @n,7 @kn,3 @4z,2 -15 -nhu7h @54,3 -c @5,1 p @b,3 -d @b,4 @5,3 l \
12 @62,3 @c,7 @b,3 -e @y,6 q 5 y q k 11 @5e,1 -2k @60,2 @5,2 c @5l,3 11 @5l,4 11 r -lp8vk c -lp92p d @5,2 1 @5,2 @2u,3 -lqn1r -1f @2,1 e @5,2 c @2,1 d k \
12 @r,1 -d @6y,2 12 @t,a y q l 11 @5g,1 -1h @5f,5 11 @5g,4 @13z,4 @5l,3 11 @5l,9 d @b,3 -1 @b,7 @3l,3 u -nhulq -1f @6l,3 @5,1 0 -nhusv d @b,3 @6r,3 @b,5 \
l 12 @1b,a @b,3 @6w,5 @5,2 e w o @nq,4 @b8,2 -4f @bo,6 q @b,3 -e @1av,a r @8,2 d @bj,3 -1g @i,6 @8,1 @1bd,6 10 p 14 @a,1 -r @2,1 d @c,2 e @k,3 @b,2 -q \
@b,4 d @b,2 x c z @1ak,3 -1h @1a8,8 @b,2 @1a8,8 z @1ak,b @b,b c 10 p v @1n,1 -1h -p91d7 @o,7 @b,2 -q @b,4 @1m,3 10 p t @a,1 -s @n,6 e @b,3 -r @n,7 b x q \
d z @6x,2 -2y @cn,7 @b,3 @62,4 @7d,4 d @e3,8 @1aq,3 @b,3 @6,3 @e3,6 @dy,4 -1g @1b,7 @b,3 @1b,5 @5,2 e d @e9,8 @77,3 @e9,b x q c z @1al,2 -1h -p7nsf \
@1aq,4 @5,2 @b,3 @6,2 e @b,5 c z @1b1,6 -p7nzk @1aq,3 @b,3 @1b1,4 @b,4 q c 10 @v,2 -1i @10,7 @b,3 @6,3 @1g,5 @gl,3 @v,1 -r -p7o6p @10,4 @5,1 e @b,3 @6,2 \
@b,6 o @sk,4 @8y,2 -4f s -nhu7g @8y,2 e @8,2 -r @8,2 r -nhuel @h,3 @96,6 @c,1 @8v,2 e @b,8 e @n,2 d @fs,3 -1g @15,3 @a,2 @ab,4 @15,4 12 @u,5 c @u,4 @15,c \
@tk,3 @8p,3 -1i @82,3 -p91rg @90,6 @8d,4 @b,2 -p91yl @2h,3 @8p,6 @n,5 @b,8 @n,1 e c 12 @1b,9 @d,2 @1b,a e 12 @10,3 -t @2,1 e @1n,5 @1b,b b y q @hd,4 \
@ab,8 @ho,5 @90,7 @ho,8 @g2,3 @ho,5 e @95,5 @y8,3 @h8,2 @ab,4 @hd,3 e @b,3 -1 @b,4 1 @ho,2 @hd,4 @ho,j y q c 11 @8k,2 -1j @90,7 @b,3 @90,5 1 @ab,3 11 \
@90,7 1 @5,2 @b,3 @8v,3 @95,5 q c 12 u -p925q @ab,4 @5,1 0 -p92cv @2n,3 @6,1 -1 @b,7 c 12 @v,2 -s @10,6 e @b,3 -1 t @7,2 @e,4 -e @8,5"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block011
