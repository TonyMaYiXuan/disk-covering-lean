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

/-! Deterministic central-range partition subtree with 3456 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block020
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1109 / 1280), (1 / 4), (117857142857 / 200000000000)], ![(723 / 800), (5 / 16), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨10551, "1p 1 9 w 2 1x7stch5 36ujjmkg 0 8qp 9vk 1 h 1s 2 y821pkh 1lf9rta8 0 har jr4 1 x 3k 0 yev 13i8 1 1t 74 2 r83w6l5 19xtf1ts 0 1wn3 270g 2 7l0rnr7l \
cre66i9s 0 1x0d 270g 1 3n e8 1 1v 74 1 3p e8 1 3r e8 0 ys5 13i8 0 dvj fsw 1 3l e8 0 1xqx @u,2 7jhe7wj7 @u,1 2 3tnwwrm3 6dp3394w 2 7mk53lvz @6,2 1j7wiaih \
2jvmu3nk 1 z 3k 1 1x 74 1 3t e8 1 3v e8 1 1z 74 1 3x e8 1 3z e8 0 ho1 jr4 0 713 7wg 0 1y47 270g 0 1yhh @3,2 zip @1l,2 1yur @6,2 e8t fsw 2 7rxy539b @1c,2 \
7qekp8kx @3,2 ywa6e8n @33,1 2 1kanwzl5 @1i,1 2 3wctfiar @1r,2 1yk92pth @3l,1 2 rrhlj4h @30,1 1 j 1s 1 11 3k 1 21 74 1 41 e8 1 43 e8 1 23 74 1 45 e8 1 47 \
e8 1 13 3k 1 25 74 1 49 e8 1 4b e8 1 27 74 1 4d e8 1 4f e8 0 1 2 3 4 5 6 7 8 9 a -p4v8z 18d @2,1 e b -p4vn8 c -p4vud d @b,3 -q @b,7 8 9 c @a,1 -p @c,4 d \
@n,3 @b,2 -q d @3,1 @2,2 7 @e,2 6 @e,2 7 e 9 a f @c,1 -1i @e,2 @5,2 7 @j,4 5 @j,1 @h,3 g @1l,3 6 @5,2 7 -p69tf @10,6 e 9 c @u,2 @1r,2 6 @5,2 8 @5,2 @i,5 \
9 c @z,3 @u,2 @z,a 6 h 8 9 i @e,1 -1g j @2s,2 @y,6 e 9 i @2q,2 -r @v,2 @2v,3 @2x,7 8 9 k @u,2 @1x,3 @5,2 @1x,5 7 @1x,3 k @z,8 -qxhdf @z,6 h e 9 i @2s,2 \
-1j @3w,9 @1z,5 @2s,2 -r l -p69te 6 -p4vg3 e g @11,1 -6 l -qxhde @8,3 @n,2 -7 @42,4 k @10,2 -q @1j,2 f @3,2 @1o,6 @h,3 @x,2 -r @x,3 -qxhkj @15,7 @8,2 b \
-qxhro @15,3 5 6 m 7 8 n -p4w1i -33 -p4w8n d @5,2 0 @5,2 @b,3 2 @b,7 7 8 o -p4wfs -s -p4wmx d @5,2 0 @5,2 @b,3 2 @b,6 e m 7 e @v,2 -1i @10,7 @b,3 @1b,9 e \
@1b,a @b,3 @1b,5 1 @5,2 6 m h @2c,3 -1g @11,6 e @b,3 1 @6,2 @1c,5 h @2c,3 -t @27,2 @2n,a @b,6 m h @v,3 -1j @1b,7 @b,3 @1b,7 e h @v,3 @1b,2 @3n,6 @b,3 \
@2i,2 @1b,5 e 4 5 p 7 q 9 a r @9y,1 -4l @a0,2 @5,2 @a5,2 @9o,7 a s @a,1 -r @e,2 @5,2 @am,4 -p6a7o @8p,3 q 9 c @u,2 @b4,3 @z,3 @8c,2 7 @84,1 d @84,5 9 c \
@x,2 -q @f,3 -p6a0j d s @6,2 -6 @6,2 @5,2 -7 @5,1 e @1b,2 @q,3 7 t 9 a u @s,1 -1i @s,5 u @n,5 @s,7 -8 -p6aet e 9 a v @d,2 -r @i,6 d @b,3 @1l,5 @5,3 @1l,3 \
a @u,1 d @w,2 t 9 c @1f,3 -14 @1f,7 @1q,a @x,4 @1q,3 c @1q,5 @1f,6 @1q,8 @2j,4 c @u,2 @2,1 e c @x,1 -1 @z,2 p h q 9 i r @m,2 -1v @cr,2 @r,3 @4s,2 r @bx,2 \
-6 @b,3 @5,1 -7 @c2,1 @53,5 e 9 i @4v,3 @1v,5 @1k,3 s @o,4 @t,5 @cv,6 q 9 k @1c,3 -q @j,6 @1n,5 @b,7 @u,3 -qxhyt e 9 k @1c,3 -s @1c,7 @1n,e @t,2 h t 9 i \
@4v,3 -1k @4v,7 u @1o,b i @4d,2 @y,1 e i @2m,1 0 @1u,3 i @51,3 -15 @3h,7 v @1u,b @z,6 @5a,1 @z,3 t 9 k @1o,3 -15 @1o,7 @1z,a @2u,3 -8 k @v,2 @2,1 f 9 k \
@1l,3 -17 @l,7 @b,3 @w,2 d @w,6 k @3r,2 @1w,2 @z,2 @1w,3 5 p m 7 q @e0,2 -3i @eg,7 @b,3 @eg,2 @b,6 7 q @eg,7 @gs,3 @b,3 @eg,8 m 7 t @fr,6 a @16,2 @2,1 e \
a @9,1 -1 @16,2 t n c @a,1 -d @c,2 @9,1 0 @8,3 0 @8,2 c @k,3 f 7 t @1a,2 -17 @1q,3 a @1l,2 @2,1 e a @9,1 -1 @1l,2 @h,3 -d @1w,3 c @1x,2 @h,2 c @9,1 @22,3 \
p m h @33,3 -1w @iu,7 @b,3 @kh,4 -qxi5y @hu,4 @3e,5 @iu,6 @b,3 @j5,a t n i @11,1 -1k @2,1 f i @39,4 @b,3 -e @19,1 @b,6 t n k @3k,2 @c,1 e k @3l,2 @n,3 k \
@9,1 @n,2 @b,4 -qxid3 e h @3n,7 i @3n,4 i @3n,3 f @3n,5 d o k @h,4 k @h,4 3 4 w 6 x 8 9 y @sq,2 -4x @q3,1 6 j @3,1 8 @5,2 @sv,6 y d @qq,2 @r2,2 @5,2 \
@r7,4 @89,1 @kn,3 8 9 z @u,2 @rp,3 @5,2 @i,6 @bj,3 z @u,2 -s @z,9 7 @h,2 x e 9 y @sk,2 -1l @sp,8 @j,3 d 9 y @sp,j @16,2 e 9 z @10,2 @25,2 6 @5,2 @34,4 \
@1o,4 9 z @x,2 @25,3 @5,2 @25,8 6 10 8 9 11 @31,2 -1i @36,4 @11,9 11 @36,4 6 @5,2 @h,2 @11,6 8 9 12 @u,2 @4n,3 @45,7 @z,4 12 @u,2 -t @45,4 @1g,5 8 @h,2 \
10 @1i,3 @2v,2 -1m @45,b @h,3 @2v,2 @10,3 @5,2 @10,8 @1i,3 @u,2 @1z,2 @3z,5 @1z,8 @z,f w 6 m x @up,3 -36 @bv,4 @a8,3 @xn,5 @b,6 x @v0,l e m x @v,3 -1l \
@10,3 @cv,3 d @6,3 @1b,4 @b,2 @b7,2 x @v,3 -u @10,7 @xn,5 @5,3 @ez,3 6 m 10 8 @w,2 -1h @11,4 -1 @11,2 @b,3 2 @6,2 @1c,5 10 @2n,8 @11,3 8 o -qxik8 @1c,4 \
@5,1 0 -qxird e m 10 @v,3 -1m @10,7 @6,3 1 @6,1 f @1m,5 10 @v,3 @1b,4 @10,4 @6,3 2 @6,2 @b,5 4 w p x q 9 y @pw,3 -4s @lo,7 @b,3 @pe,d 9 y @q7,5 @m6,6 \
@b,3 @nd,5 -8 @t,7 q 9 z @1c,3 -r @1n,8 @cr,c 9 z @rr,r x t 9 y @ph,3 -1l @k,7 @b,3 @38,f @pe,3 @1o,5 @2x,3 @pp,5 @t,b t 9 z @1c,3 @2i,8 @rf,8 @15,2 f \
@3b,7 @1c,3 -t @rc,a @6,2 f @4v,9 f p 10 q 9 11 @4m,2 -1j @i,2 7 @4u,4 -7 @e0,9 @4g,3 @1g,2 @15,6 @6b,8 @33,8 q 9 12 @16,2 @ec,3 @5,2 @ec,7 f 9 12 s @a,1 \
-u @1v,5 @8,2 @6p,5 @3e,6 10 t 9 11 @3y,3 -1m @5w,c @2b,5 @49,7 11 @49,8 @i,3 @xh,c @49,4 t 9 12 @5w,e @1n,e 12 @1c,3 -u @i,7 @5w,g w p m x q @df,2 -37 \
@g7,7 @b,3 @dv,2 @gi,7 @to,a e q @dq,2 @x2,4 @f6,5 x t @v,2 -1l @10,7 @b,3 @1b,9 t @f6,a @b,3 1 @f6,7 p m 10 @2c,3 -1j @g7,6 f @2n,b 10 @2c,3 -t @11,7 \
@b,3 @gi,8 m 10 @2c,3 -1n @2n,a @j4,9 @2n,4 @10,7 @b,3 @1b,8 2 3 13 @1sh,4 14 a -ncapn -81 -p4wu3 f 15 -ncb3w b -ncbb1 d 14 a @9,1 -p d @3,1 e @2,1 7 \
@e,2 5 @e,2 8 14 c @a,1 -o @e,2 @c,2 c @q,3 c @o,2 -p @o,2 @5,2 7 @t,3 -p4x8c @t,3 7 e 14 a f @c,1 -1i @e,2 @5,2 @j,8 14 a g @10,3 6 @5,2 8 @h,7 e 14 c \
@u,2 @1i,3 @5,2 @i,6 -p4xfh @1z,3 @u,2 -q @c,2 @z,8 @h,2 6 h 8 14 i @c,1 -1g @2u,3 @e,1 c @e,1 e 14 i @2p,2 @v,2 6 @5,2 @v,8 8 14 k @3n,3 f @t,4 d 14 k \
@t,4 @3n,8 6 @h,2 h @1c,3 @2j,2 -1k @2o,d i @2o,f e 14 k @3n,c @1i,3 14 k @u,2 -r @z,9 @h,3 5 6 16 7 8 17 -ncbi6 -39 -ncbpb d @5,2 1 @5,2 @b,3 2 @b,7 7 8 \
18 -ncbwg -u -ncc3l d @5,2 1 @5,2 @b,3 2 @b,4 @5,3 16 7 e @v,2 -1j @10,7 @b,3 @1b,4 -p4xmm @b,2 e 7 e @v,2 -v @1b,7 @b,3 3 @b,7 6 16 h @2c,3 -1g @11,6 \
@2n,3 @6,1 2 -p4xtr e @5,2 0 @5,2 h @2c,3 @1c,7 e @2n,5 @1h,3 0 @5,2 16 h @v,3 -1k @v,1 @1b,4 @5,2 @b,3 3 @b,7 h @v,3 @3y,4 -p4y0w @2n,5 @6,1 @2n,4 @b,2 \
-p4y81 d 13 @1s2,4 14 a r @5q,1 -4o @5s,2 @5,2 @7d,9 a s @7d,2 19 -p4wu2 7 -p4x17 e @8,2 -6 @k,7 q 14 c @x,2 @7g,3 @12,b c @12,7 d @8,2 -5 @8,2 6 @1a,2 \
@n,2 -8 @n,2 7 t 14 a u @f,2 -1j @f,2 @5,2 -7 @5,2 @b,3 -6 @y,2 @5,5 @v,5 14 a v @d,2 -q @t,7 @b,3 @t,d t 14 c @1c,3 -p @j,6 @1n,4 @10,3 @1n,b c @1n,q \
@1rt,4 14 i @4d,2 @gk,3 @4i,9 @de,3 @4a,2 -r @5k,e e q 14 k @x,2 @di,3 @12,7 @d0,5 @12,3 @c,2 @5,2 @h,8 h t 14 i @3g,3 -1k @5e,m @2e,3 @3g,3 -r @3r,h \
@72,6 t 14 k @1c,3 @4l,8 u @3b,2 @3j,5 @1k,6 k @19,3 -s @1k,c @b,6 @t,5 5 p 16 7 q @dl,2 -3a @dl,7 q @dl,7 @ca,3 7 q @dl,4 @cf,3 @ca,3 @b,3 @g8,4 @cl,3 e \
16 7 t @dl,4 @10,6 @b,3 @1b,2 @dl,5 e 7 t @ew,6 @10,4 t @6,2 2 @dg,2 @dl,4 e p 16 h @2c,3 -1i @fx,7 @2n,8 @g8,4 q @w,2 @2n,4 @5,1 0 @11,2 @b,3 @1c,2 @b,3 \
@ex,3 16 h @2n,5 @2c,6 @b,3 @6,3 @5,5 h @2c,3 -v @2c,7 @2n,5 @1b,5 e 3 13 @1o5,4 14 y @6o,1 -4m @og,6 e 14 y @ob,2 @9h,3 @p9,9 e 8 14 z @fz,3 @t,7 @b,2 \
-r @tm,6 @a7,3 e x @19,3 @o2,2 -1l @p6,b @h,3 @o7,7 @q6,7 e @1f,3 @u,2 @c6,3 @p6,9 @h,3 @u,2 -s @p6,b @1nk,4 14 11 @e8,3 @2r,3 d @v,3 @b,2 @u,2 @b,6 8 14 \
12 @1n,3 g @n,6 @b,2 -t @n,4 e @b,2 10 @10,3 @27,2 -1n @2c,d 11 @2c,e f @1c,3 @u,2 @3t,3 @h,2 @1f,5 @e,2 @r,2 @1r,2 7 -qxiyj @e,6 w 6 16 x @pd,3 -3c \
@95,7 @b,3 @od,7 e x 8 @9g,4 @o2,6 @b,3 3 @85,4 @9r,3 16 x @16,3 -1l @10,7 @b,3 @ar,8 x @v,3 @9g,2 @10,6 @po,4 @9r,7 6 16 10 @2c,3 @c3,8 @2n,5 @b,6 10 \
@2n,4 @1c,7 @2n,c 10 @v,3 -1n @bs,7 @2n,8 @b,3 10 @2n,g @b,5 f 13 @1mq,4 14 y @lk,2 -4w @lp,4 @a1,8 14 y @lp,7 @6s,5 @mo,5 z @mo,e @ai,3 @u,2 @86,3 @mo,7 \
7 @ch,3 t 14 y @kq,2 -1m @kq,5 @ky,3 @22,9 @kv,r t 14 z @16,2 @2w,2 8 @5,2 @2w,5 @2e,5 v @2e,2 @1v,5 v @9s,1 -6 @2,1 @1v,6 p 10 q 14 11 @3d,2 -1j @3i,9 \
@31,3 @h,2 @3d,2 @as,3 s @at,2 @11,4 @h,3 q 14 12 r @b,1 -r @d,2 @2,1 9 @de,7 @r,2 -t @t,3 8 15 -qxjcs @e,2 f 10 t 14 11 u @c,1 -1o @e,2 @5,2 @1c,5 @dh,5 \
@2p,2 -s @c,2 @5,2 @h,4 @10,1 @1t,3 t 14 12 @u,2 @1t,4 @1f,3 e -qxjjx @1t,3 @r,2 @1t,2 @e,7 f w p 16 x @mm,3 -3d @mx,f @dh,4 @mx,4 @9j,7 @mx,a @dh,3 \
@mm,3 -1m @1b,7 @pk,5 @1b,7 @mx,5 @1b,6 @mx,5 f @b,5 p 16 10 @2c,3 -1j @1c,6 f @pk,a f 10 @2c,3 -w @11,7 @b,3 @c6,8 16 10 @2c,3 -1o @10,7 @2n,8 @1b,4 \
@2n,a f @2n,b 1 2 1a 4 5 1b 7 1c 9 a 1d @2np,2 -b6 @2t6,7 @b,3 @2t6,9 a @2t6,4 @2uz,2 @2t6,3 9 a 1e @2ot,4 @2uy,6 @b,3 @2wo,9 @z,2 -8 @z,4 0 @z,2 1c 9 c \
@1o,3 @10,8 @b,3 @10,9 @2v5,a 9 c @1z,l d @z,8 @1z,3 7 1f 9 a 1g @l,2 -1x @11,7 @b,3 @w,3 @2yv,6 @3z,7 @11,3 9 a 1h l -p7odu @2ss,4 @5,1 @o,3 @b,3 @4y,4 \
@5,1 @4y,b @z,3 1f 9 c @1o,3 @2ts,5 @u,3 @b,3 @2z4,g @1z,4 c @1o,3 -16 @2y,3 @1o,4 @b,3 @3z,4 @1z,5 @z,a 1b h 1c 9 i @5p,3 @40,8 1d @1yc,b @2vt,7 -1 \
@20t,3 i @5p,3 @21,4 @4t,4 1e @224,b @z,2 -8 @z,1 f @z,4 @7z,3 k @1o,3 @2ws,7 @1z,d @2vw,a 9 k @1o,3 -16 @o,7 @b,3 @z,j h 1f 9 i @5p,3 -1z @7z,9 @2zs,k 9 \
i @60,d -qyvxu @z,4 @5,4 @z,b 1f 9 k @1o,3 @30,2 @22c,6 @b,3 @29c,9 @3z,c @1o,3 @30u,4 @1o,4 @1z,5 f @5,2 @z,e 5 1b m 7 1c n a -p6aly -3j @2,1 @2ze,6 \
@b,3 -e @2,1 f a -p6at3 -1 @2,1 e 1c n c @a,1 -d @n,2 @2zh,5 @b,3 @n,2 e c @n,3 f 7 1c @2zn,3 -18 @2,1 f @2zn,5 @b,3 -e @b,7 1c @2zt,3 -d @2zt,7 @b,3 \
@n,2 @b,6 m 7 1f @2c,3 -1y @2n,3 @1n,1 0 @2c,2 @2n,5 @b,6 1f @2n,7 @2c,4 @2n,c 1f o a -p6b08 -17 @2,1 @32a,6 @b,3 -d @b,3 -p6b7d -1 @2,1 f 1f o c @a,1 -e \
@c,2 @2n,7 @b,3 f c @n,4 1b m h 1c n i @2o,2 @30i,2 @315,2 @30t,4 @b,2 @30t,3 i @2o,2 @256,2 1c @315,3 @31g,4 @a,1 @c,3 @31g,7 @b,4 h 1c @31b,3 -17 \
@31b,7 @b,3 @4o,3 @b,2 @2c,3 1c @31h,3 -d -qxik8 @31h,3 @2o,4 k @9,1 -e @b,5 @27s,3 h 1f @2c,3 -1z @2c,7 @2n,b 1f @2n,n 1f o i @5b,2 @1p,2 @2c,5 @b,3 \
@20,2 f i @4o,2 @20,1 @5b,3 @2c,4 f k @a,1 @c,3 @b,3 -f @b,7 4 5 1i 7 1j 9 a 1k @dl,2 -53 @le,5 -p7okz e @b,3 @6,3 @5,5 @mo,d 1l @ep,3 @o,7 @b,3 @z,a \
-p7os4 -7 @2,1 @z,6 1j 9 c @1o,3 @10,8 @1z,c @mo,c @1z,n c @1z,4 @qn,6 1m 9 a 1n @l,2 -1y @q,7 @b,3 @30,f -p7oz9 0 @2,1 e 9 a 1o @20,a @b,3 @z,j 1m 9 c \
@1o,3 @10,8 @1z,c @30,6 @1z,5 c @1z,n @z,a 1i h 1j 9 i @5p,3 @40,8 1k @jq,3 -qyw4z @k1,4 @5,2 @mo,d @60,d @z,b @21,2 -qywc4 @z,5 f 1j 9 k @1o,3 -17 @p,7 \
@1z,5 @lp,4 @5,2 @mo,d @1o,3 @z,8 @1z,5 @z,8 @1x,1 @1z,3 @qn,6 1m 9 i @5p,3 -1z @60,9 @30,g @51,2 -qywj9 f 9 i @5p,3 -17 @60,9 @z,e f @z,4 @7z,3 k @1o,3 \
@30,8 @1z,5 @30,d @y,1 @10,3 9 k @1o,3 @z,7 f @b,3 @u,3 @z,f f 5 1i m 7 1j @np,3 -3l @qc,7 @qn,b 1j @o0,8 @on,4 @o0,7 @b,3 7 1j @o0,7 @ie,1 0 @2,1 @o0,4 \
@no,3 @b,5 1j @np,b @ob,7 @n,4 m 7 1m @qn,d -p7p6e -e @2,1 @b,6 1m @2c,b n c @n,3 f @qn,6 1m @2c,3 -18 @20,2 @qc,5 @2n,b 1m @2n,e -f @b,4 @n,3 1i m h 1j \
@o0,5 f @np,2 @2x4,3 @b,3 -f @b,7 1j @np,a f @b,3 @n,3 @b,2 @n,3 h 1j @np,3 -18 @np,7 @o0,5 e @b,2 @q0,3 1j @o0,8 @c,3 @qn,7 @b,3 f m h 1m @2c,3 -20 \
@qn,9 @4o,2 -qywqe @b,5 f 1m @2c,8 @qn,5 @l,1 @n,3 @2y,5 h 1m @2n,e @q0,3 @2n,5 1m @2n,m 1a 4 w 1b x 1c 9 y @172,3 -55 @17d,c @361,7 y @gq,3 f @fq,2 9 y \
@16z,3 @3ct,8 @17a,c @w,5 y @x,1 @1a8,3 1c 9 z @1l,3 @18a,8 @199,c @3em,6 @1t,5 @38q,6 @1t,c @t,4 x 1f 9 y @16n,3 @3hx,8 @18x,c @2o,a 9 y @16y,8 @1u,3 \
@18x,c @z,a 1f 9 z @1o,3 @10,2 @2u,6 @b,3 @6,3 @5,5 b z @m9,4 @5j,3 z @1l,3 @5j,4 @18u,g @w,5 z @m6,3 f 1b 10 1c 9 11 @5a,3 -1z @1n,7 @5l,f f 9 11 @5a,3 \
@3eb,7 @7e,6 @3f4,a @78,3 12 @1c,3 @6f,8 @1n,h 12 @1n,a @78,4 @4e,4 -sq3hu @1n,8 10 1f 9 11 @4y,3 -1n @78,c @2i,b 9 11 @4v,3 @1o,2 @56,i @t,4 1f 9 12 1g \
@22,2 @3b,4 @27,4 @b,3 @2i,6 -sq3oz @1n,7 12 1h @d,2 @3b,4 @i,4 @b,3 @6,3 @t,6 -sq3w4 @t,3 w 1b m x 1c @3j9,3 @g3,3 y @3f1,2 @h1,2 @g2,2 @e,3 @3i1,9 1c \
@3fe,a @b,3 @3i1,2 f @5,2 @gl,3 m x 1f @19,3 -1m @19,2 y @ka,5 @b,2 @hy,2 @b,6 1f @1i,2 -e @1n,8 1f o y @1o,2 @hb,2 @17m,2 @8,3 0 @8,3 0 1f @3ju,9 f 1b m \
10 @2u,3 @3l6,2 @3ju,6 @35,b @n,2 @35,9 f @35,c 10 @2i,3 -1o @1b,7 @b,3 @41n,7 @8k,3 @v,2 -u @10,4 @1b,3 @2n,b 4 w 1i x 1j 9 y @10h,3 -4x @vj,7 @12r,c \
@fj,7 @10s,4 y @10h,3 -18 @z,7 @12r,c y @wt,3 @z,6 1j 9 z @12r,n @fm,4 f @fm,4 e 9 z @1z,e @ys,9 z @1z,4 @z,5 x 1m 9 y @10h,3 -21 @q,7 @12r,c @30,6 \
@10s,5 y @10h,3 @20,8 @12r,a f @z,5 e @z,4 f 1m 9 z @1o,3 @10,8 @b,3 @30,f @10,4 9 z @1o,3 -19 @1z,a @z,5 @2y,4 @w,1 -6 @w,2 e @w,2 1i 10 1j 9 11 @5m,3 \
-20 @5x,j @h6,6 @5g,3 -u @3g,7 @5r,c @2q,2 @1ab,4 12 1k @h6,3 @g2,7 @b,3 @gd,a -6 -sq439 e 9 12 1l @h6,3 @i,7 @b,3 @t,7 g @h6,3 @t,1 f 10 1m 9 11 @4y,3 \
-1o @59,j @4a,2 @72,3 11 @4s,3 @3b,2 @53,g @3b,4 @6w,4 12 1n @2i,a @b,3 @2d,3 -sq3hv -8 @2f,2 8 @2f,2 9 12 1o @f,2 -v @q,7 1o @l,1 -7 @2,1 7 @n,5 w 1i m \
x 1j @ij,3 -38 @10h,2 @ij,2 @13r,4 @iu,4 @b,3 @h1,3 1j @iu,4 f n z @g2,2 @h,2 @g,2 x 1j @ix,6 y @1qv,5 @b,2 @10v,3 @j0,2 1j @g8,5 @445,7 1m @1o,3 -1n \
@1o,6 f n y -qywqe -f @2,1 @1z,6 1m @1z,6 @e,1 @2l,3 x 1m @1w,5 e @1w,2 @1i,4 @1w,7 1m @1w,9 f 1i m 10 @39,3 @4l8,7 f @b,3 @22,4 -sq4ae @5,3 @n,2 @jl,a \
@38,a @kw,3 @2l,3 -1p @2l,4 @15z,5 @16,4 @5,3 -sq4hj @8z,3 @1b,a @2n,5 g @m7,5 2 1a 13 @2mb,4 14 a 1d @2vz,2 -86 @2x1,7 @b,3 @3kk,9 a @2xd,2 @2,1 f \
-p4xfh -1 14 a 1e @3kn,7 @l,3 @b,3 @3kn,9 @w,2 -9 @w,2 a @x,2 @2vi,2 1c 14 c @1l,3 -15 @1w,j c @1w,7 c @1w,8 @w,3 @1w,5 @304,7 @w,4 e @3ei,2 @1w,3 7 1f \
14 a 1g @l,2 -1y @1m,7 @b,3 @11,9 @3t,4 e @2x,5 14 a 1h @2w,a @b,3 @3t3,9 @4s,5 @z,5 1f 14 c @1o,3 @10,2 @1z,i @3w,5 @30,5 14 c @1o,3 -16 @1z,h @3z,c \
@2m5,3 14 i @5m,3 @40,2 @5x,b @355,b 14 i @5j,3 @35y,5 @7q,8 @t,7 i @6q,6 1c 14 k @1f,3 @3sg,2 @8c,6 @b,3 @2s,5 @1q,9 k @7k,n @t,4 h 1f 14 i @54,3 -1l \
@k,7 @b,3 @4g,9 @2l,4 e i @5f,5 i @5f,e @3k,e @z,5 1f 14 k @1o,3 @10,8 @7e,7 -qxiyi @3n,a @1i,3 @5d,2 f @i,5 @b,2 @6,3 @b,3 -8 @5,2 15 k @5d,6 5 1b 16 7 \
1c @32b,2 -3b @32g,3 a @354,2 @2,1 e a @9,1 -1 @32m,2 @h,3 -d @3v4,8 1c @3sh,7 @3uy,3 @b,3 @3v4,8 16 7 1f @1c,3 -1k @2,1 f @1c,4 @1n,4 -d @1n,7 @n,2 c \
@c,4 @b,2 @8,3 @27,2 f c @k,4 7 1f 18 a @1h,1 -1a @2,1 f @1j,1 -1 @8,3 1 @8,2 a @9,2 @34w,2 @k,2 @9,1 -e @390,7 1b 16 h @36,3 @3yl,7 e @b,3 @3vy,9 @3h,5 \
@3wy,6 @3h,5 @3ac,7 h 1f @3ac,7 @10,3 @b,3 @3yk,9 @2c,3 @1b,7 e @b,3 @1b,8 13 @2gz,4 14 a 1k @7c,2 -4t @7u,3 -p6bei @7c,3 @b,3 @85,4 @b,4 @hi,d 1l @j,2 \
@gi,4 @5,1 -6 -p6bln e @b,3 @b3,4 @5,2 @b,2 @hi,b 1j 14 c @1o,3 @a4,4 @1z,g @hi,c @1o,3 @z,6 @1z,c f @hi,8 0 @b9,2 7 1m 14 a 1n @l,2 -1z @w,2 @11,5 @b,3 \
@36,3 @30,7 -p6bss -8 @2,1 @30,5 e 14 a 1o @3z,3 @o,7 @b,3 @6,3 @20,6 @z,4 @4y,6 1m 14 c @1o,3 -16 @p,7 @b,3 @10,7 @3z,3 @10,2 @3z,9 @1o,3 @z,7 @1z,6 f \
@z,9 @2y,2 @z,5 @2gz,3 14 i @5p,3 -20 @f0,3 @60,7 @51,4 @fg,4 @i3,8 @51,2 @i3,3 @5p,3 -17 @6o,7 @b,2 @u,1 @h3,6 -qxj5n @i3,c 1j 14 k 1k @k,2 @70,4 @p,4 \
@b,3 -6 @6,2 @10,6 @ha,6 0 14 k @1l,3 -t @g,1 @i6,4 @l,2 @b,3 @6,2 @b,6 15 k -qxjcs -8 @2,1 f k @1w,3 g h 1m 14 i @5m,3 -22 @4n,7 @b,2 @w,4 @16,5 @2x,4 \
@11,2 @lz,7 @5m,3 -17 @6w,7 @b,2 @z,b @5x,2 @z,7 1m 14 k @1o,3 -17 @p,7 @1z,c @30,8 @3ry,2 14 k @1o,3 @z,7 @7w,3 @4v,b @x,1 -7 @z,3 @x,1 @z,3 5 1i 16 7 \
1j @kg,3 -3r @kr,6 f @b,3 -e @b,7 @n,2 @kj,2 @c,3 @kj,5 @b,5 e @b,2 @3pn,3 7 1j @ku,6 @km,2 -2 @3pi,3 @b,2 -e @kx,7 @n,2 @9,1 -d @ia,3 c @le,4 @g,2 16 7 \
1m @23,3 -1l @mu,7 @2e,b @n,2 @2e,f @n8,7 1m @2e,8 @23,3 @2e,b @n,2 @29,2 @c,2 g @nv,3 @2h,7 1i 16 h 1j 17 i @2i,3 f @p0,3 @8,2 @p0,3 @8,2 @h,2 @nn,a \
@3r,3 @mc,8 @b,3 @6,2 @3u1,5 f 16 h 1m @19,3 -1n @19,3 0 @8,3 0 @8,2 i @5n,4 @k,2 @3k,2 @1k,3 -qxjr2 @1k,4 1m @1k,a @b,3 @nw,8 1a 13 @2e8,4 14 y @ze,3 \
@nx,4 @11f,l y @11f,5 f @zp,7 @w2,a @t,4 1c 14 z 1d @e,2 @10j,4 @ww,4 1d @46z,6 @46f,4 z @16,3 @fd,5 -8 @5,2 1e @l,1 -7 @44s,7 x 1f 14 y 1g @k,2 -1m \
@1c,7 @b,3 @c3,9 @26,3 f 14 y @yq,3 @1i,2 @dk,6 @z1,4 @dv,8 @du,2 @1o,2 1f 14 z @1c,3 -r @1c,7 1g @2z,5 @2c,2 @46p,3 z @1h,5 @2z,6 1h @2z,7 @e1,2 @2cq,3 \
14 11 @41,2 -1l @f,2 @5,2 @48b,6 @17,3 11 @3v,2 @49p,3 @5,2 @47z,5 6 @11,2 @z,2 12 @u,2 @49a,3 @4al,3 @48s,6 @w,4 @48s,8 10 1f 14 11 @2v,2 @4al,2 7 @5,2 \
@1t,7 f @h,2 @2p,2 -u @e,2 @5,2 @10,5 @2a,3 @z,2 12 @u,2 @1t,4 @f,3 f @w,3 12 @w,4 @e,8 w 1b 16 x @zy,3 -3e @yn,7 @b,3 @yy,2 f @b,5 x @109,a e @109,c x \
@zy,3 @4lf,8 @b,3 @6,2 f @cd,2 @co,3 x @zy,3 @499,7 @12w,4 @1b,5 @b,3 1b 16 10 @2c,3 @4pe,2 @11,5 @2n,3 @6,1 @2n,4 @b,2 -qxjy7 f @n,2 @1c,a @2n,8 @4al,5 \
1f @v,2 -1p @10,7 @b,3 2 @6,2 @1b,6 @2n,d -qxk5c @gk,4 @5,4 13 @295,4 14 y @sn,3 -51 @ad,7 @sy,c @b7,2 @6n,3 y @sv,8 @aj,3 @sv,8 @b,3 @t,5 1j 14 z @1c,3 \
-s @cj,7 1k @bd,8 @c0,3 @1h,c @n,3 @96,6 x 1m 14 y @rq,3 -1n @s1,j @2z,6 @rk,3 -u @vj,6 @tu,4 @1o,3 @t,a 1m 14 z @1c,3 @2c,8 1n @ec,9 14 z 1o @cw,4 @5,2 \
@cg,8 @272,3 14 11 @3v,2 -1m @f,2 @5,2 @d0,a @3p,2 @d0,3 @5,2 @h,8 @z,2 12 @u,2 @4p0,7 @ef,3 @e,2 @v,3 @2w,3 @cx,3 10 1m 14 11 @2m,2 -1p @p,2 @5,2 @e9,7 \
@1q,3 @2m,2 @du,3 @2r,4 @h,6 @z,2 @1c,2 @1p,2 @1c,6 @1n,a g w 1i 16 x @qv,3 -3g @cy,7 @b,2 @ph,2 @am,7 x @qv,3 @am,8 @r6,8 @ek,5 1m @v,2 -1o @10,7 @b,3 \
@1b,9 @qm,3 @1b,4 @bm,3 @qx,3 @6,1 @4mi,4 @5,1 0 -qxkch f 1i 16 10 @2c,3 -1n @11,7 @2n,5 g @d9,6 1j @w,2 @1c,5 @11,3 @b,3 2 @6,2 @b,5 16 10 @2c,3 -1q \
@2n,a @ek,9 @2c,3 -w @10,4 1 @5,2 @b,3 @6,3 -qxk5d 1"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block020
