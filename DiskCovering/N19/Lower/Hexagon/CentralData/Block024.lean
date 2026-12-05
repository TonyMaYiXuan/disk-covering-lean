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

/-! Deterministic central-range partition subtree with 3105 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block024
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1109 / 1280), (5 / 16), (117857142857 / 200000000000)], ![(723 / 800), (3 / 8), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9498, String.intercalate " " [
  "1p 1 b w 2 1x7stch5 36ujjmkg 0 8qp 9vk 1 l 1s 2 y821pkh 1lf9rta8 0 har jr4 1 15 3k 0 yev 13i8 1 29 74 2 r83w6l5 19xtf1ts 0 1wn3 270g 1 4h e8 2 \
7jhe7wj7 cre66i9s 2 7l0rnr7l @3,1 1 4j e8 0 1x0d @f,2 2b 74 1 4l e8 1 4n e8 0 ys5 13i8 0 dvj fsw 0 1xqx 270g 2 3tnwwrm3 6dp3394w 2 7mk53lvz @x,2 1j7wiaih \
2jvmu3nk 1 17 3k 1 2d 74 1 4p e8 1 4r e8 1 2f 74 1 4t e8 1 4v e8 0 ho1 jr4 0 713 7wg 0 1y47 270g 0 1yhh @3,2 zip @1f,2 1yur @6,2 e8t fsw 2 7rxy539b @1c,2 \
7qekp8kx @3,2 rrhlj4h @2o,1 2 ywa6e8n @36,1 2 1kanwzl5 @1l,1 2 3wctfiar @1u,2 1yk92pth @3o,1 1 n 1s 1 19 3k 1 2h 74 1 4x e8 1 4z e8 1 2j 74 1 51 e8 1 53 \
e8 1 1b 3k 1 2l 74 1 55 e8 1 57 e8 1 2n 74 1 59 e8 1 5b e8 0 1 2 3 4 5 6 7 8 9 a b c -p7odu 1ee -p7okz e @5,2 -7 @5,2 @b,3 @6,3 @5,5 d a -p7os4 -7 @2,1 e \
a -p7oz9 0 @2,1 e 9 a @j,3 -16 @o,6 f @6,3 -8 @z,f 1 @z,2 8 9 f @1o,3 -17 @1z,j f @10,4 f @1z,3 f 9 @1o,4 @z,8 @6,6 @2a,5 @z,a e 7 g 9 a h @l,2 -1z @l,2 \
c -p92ya @v,3 @b,3 @30,2 @b,3 @5,3 @3z,d i @j,2 @3z,4 @z,2 -p935f e @b,3 @20,4 @b,4 @z,b g 9 f @1o,3 @30,2 @1o,6 @1z,c @30,a 9 f @1z,n @z,7 @5y,3 6 j 8 9 \
k @5p,3 -20 @60,9 -qyvxu -7 -qyw4z e @5,4 f d k @12,2 -qywc4 e k @21,2 -qywj9 e 9 k @60,5 f @2u,5 @u,3 -8 @u,2 @5,5 @z,a f 8 9 l @1o,3 -18 @p,7 @b,3 \
@10,9 l @y,1 @10,2 f l @y,1 @1z,4 l @1o,3 @z,8 @2t,5 @5,6 @z,a f j g 9 k @5p,3 -21 @60,9 @20,5 -r0aia @11,4 @30,4 f @3z,7 @5p,3 @9z,4 @60,6 @u,4 @5,3 \
-r0apf @3z,c g 9 l @1o,3 @30,2 @p,4 @5,2 @b,3 @5t,3 @b,2 @3z,8 e @30,2 1 @3z,4 @1o,3 @3z,4 @o,2 @1o,2 @b,3 @2y,5 @b,3 @3z,b 5 6 m 7 8 n a -p7p6e -3m @2,1 \
e a -p7pdj 0 @2,1 e @b,3 -d @b,7 8 n f @a,1 -e @c,2 f @n,5 @b,9 f 7 8 o a -p6b08 -18 @2,1 f a -p6b7d -1 @2,1 f o a -p7pko -e @2,1 e @b,2 0 @2,1 e 8 o f \
@l,1 -e @2,1 e f @c,3 f o f @n,4 @b,4 e m 7 g @2c,3 -1z @2n,i g @2n,n g @2c,3 -18 @2,1 f a -p7prt -1 @2,1 @2n,8 @9,1 0 @b,2 g @2c,3 -f @n,2 @2c,2 @3a,4 \
@2n,6 @n,4 6 m j 8 n k @1o,1 -21 -qywqe f k @1q,2 -qywxj e @b,3 -e @b,1 e @b,4 f 8 n l @a,1 -f @n,2 l @a,1 @n,4 @b,2 @n,3 @b,4 f j 8 o k @5b,2 -qxik8 f k \
@21,2 -qxird f o k @21,2 -qyx4o e @b,2 0 @b,2 8 o l @l,1 -f @n,2 l @a,1 @c,3 o l @l,1 -f @2,1 @b,3 @y,3 m j g @2n,m g @2n,a f @b,5 @2n,3 1 @y,2 j g @2c,3 \
-18 @1p,2 @2c,4 e @2n,5 f k @4o,2 -qyxbt e g @2c,3 @2z,3 @2n,c @l,1 @n,2 f 4 5 p 7 q 9 a r @dl,2 -58 @dl,2 @dq,5 @b,3 @6,3 @lp,7 -p93ck -6 @2,1 @mo,8 s \
@ep,3 @j,1 @nn,4 @o,2 @b,3 -8 @b,4 @5,3 @z,3 -7 @z,3 -p93jp 0 @2,1 f q 9 f @1o,3 -18 @1z,h f d f @10,4 @mo,7 @1z,8 @1o,3 @1z,c @z,6 @1x,1 1 @2,1 e 7 t 9 \
a u @l,2 -1z @20,7 @b,3 @3z,f @30,3 e 9 a v @20,a @b,3 @3z,g @20,3 t 9 f @1o,3 @3z,7 @b,4 @v,2 @3z,d @4z,4 9 @1o,4 @z,2 @1z,e @qn,5 @2y,4 @z,5 p j q 9 k \
@5p,3 -22 @12,7 r @jl,5 @jq,6 k @21,2 -r0awk @lp,3 @kp,4 k @5p,3 @21,5 @7z,5 @z,6 @mo,5 @z,5 @21,2 -r0b3p f q 9 l @1o,3 -19 @1o,7 @1z,8 @10,4 l @y,1 \
@10,3 @mo,7 @1o,3 -18 @z,7 @1z,8 @mo,5 @z,3 @qn,7 t 9 k @5p,3 -21 @3z,7 u @3z,f f @30,5 9 k @5p,3 -19 @3z,6 f v @u,4 @qn,8 @3z,6 1 @z,1 e t 9 l @1o,3 \
@3z,8 @1z,5 g @1z,6 @2z,2 @1t,3 l @1i,3 -u @t,7 @1t,5 @b,5 g @t,5 5 p m 7 q @nd,3 -38 @nd,6 f @b,3 @n1,3 @no,5 q @nd,b @b,3 -f @2,1 f @nz,5 7 q @nd,3 -17 \
@nd,7 @b,3 @nc,3 @b,4 e q @nd,b @nz,7 @b,4 m 7 t @2c,3 -21 @1p,2 @qb,7 -p93qu -e @2,1 @b,6 t @2c,5 @2n,3 1 @qb,4 @n,3 @b,6 7 t @qb,8 @2c,3 @qb,5 @b,6 t \
@2c,b @b,b p m j q @nd,3 -23 @no,6 f @b,3 @nc,3 @b,5 q @nd,3 -g @no,c @b,6 j q @no,5 e @nd,4 @qb,8 @b,4 q @nd,b @b,b m j t @2c,3 -22 @q0,4 @pd,3 n k \
@4o,2 -r0bau @b,6 t @qb,c @k,1 -f @2h,3 t @26,3 -t @2h,f 1 @q5,2 t o @25,2 @h,3 @5,1 @m,3 3 4 w 6 x 8 9 y @168,3 -4x @159,7 @18i,5 @16j,7 y @12k,4 y \
@fw,5 y @16j,e @17i,9 @z,4 f @z,2 @18i,5 z @1o,3 -19 @18i,a @1z,9 @z,2 @u,2 9 z @1i,3 -v @i,4 @n,3 @1t,c @t,4 x g 9 y @15w,3 -1n @15w,7 @186,c @2o,2 -6 \
@3n,9 @15w,3 @2n,4 @h8,4 @167,c @3n,a g 9 z @1o,3 @10,5 @1z,b @5,2 g @3n,7 @1i,3 @3n,4 @180,7 @18z,6 @1t,3 @t,4 6 10 8 9 11 @51,3 @3o,4 @5c,l 11 @5c,5 g \
@75,h @4g,2 @6z,4 12 b c -sq3hu -v -sq3oz f @5,2 -8 @5,1 g b -sq3hv -8 @2,1 7 d -sq3w4 9 -sq439 f 9 12 e @a,1 -v @c,2 @5,2 7 @h,6 g 10 g 9 11 @47,3 -1p \
@4i,c @m1,4 @2t,9 @4i,a g i -r0aib -8 @2,1 7 @n,2 9 @5z,4 12 h @20,2 -sri2b 7 @5,2 8 @5,2 @2h,7 i @a,1 -w @2,1 8 @5,2 7 @h,6 g w 6 m x 8 n y @e7,1 -3a \
@e9,2 y @e9,5 @b,2 @ek,3 @b,4 e 8 n @17i,2 @h,3 @5,1 -1 @5,2 x 8 o y -qxik8 -t @16v,2 y @16k,4 @b,3 @176,3 @b,2 @17i,5 @9,1 -e @15c,3 @eq,2 @b,2 m x g \
@1o,3 -1o @1z,8 @1y,2 @170,4 @6,1 @b,5 @5,3 x g o y @12,1 -u @i2,2 @i1,2 @fz,5 g @1f,5 @b,5 6 m 10 @2x,3 -1o @14,7 8 n -sq4ae 0 -sq4hj g @5,2 -1 @5,1 f \
10 @2l,3 -t @11,4 @37,2 g 8 o -sq4oo @1c,4 @5,2 -sq4vt f m 10 @2f,3 -1p @48,6 g @16,3 @1b,2 f @1b,4 @82,3 @16,2 -u @2c,7 g @16,2 1 @16,2 @1b,5 4 w p x q \
9 y @yh,3 -51 @ys,f @u0,6 @8s,3 y @yb,3 -v @za,7 @ym,c @ut,4 q 9 z @1c,3 @vn,8 @1n,h z @1n,8 @i,3 s @af,5 @n,1 9 @1h,2 x t 9 y @xn,3 -1o @xy,c f @s,1 -7 \
@s,2 8 @xv,3 y @xk,3 @1f,2 g @19,2 v @1a,2 @1c,7 t 9 z u @b,1 -v @d,2 @5,2 @i,2 8 @12,4 g 9 z @u,2 -w @c,2 @z,9 g p 10 q 9 11 r @d,1 -1p @f,2 @5,2 @11,6 \
@3i,1 @eq,3 @37,2 @11,2 7 @5,2 8 @11,7 q 9 12 r @da,3 7 @5,2 @dr,4 -srigk @da,3 9 12 s @h,4 @e,4 h @g5,3 t 9 11 @2s,2 -1q @2x,9 @3f,3 9 11 @2s,2 @3e,3 \
@2x,4 @h,6 t 9 12 @1e,3 f @1c,3 -srinp @fh,3 @b,9 w p m x q @ab,2 -3a @br,7 @b,3 @am,3 @5,5 x q @ag,3 @t2,7 @b,3 @tu,4 @5,4 m x t @uk,2 @br,2 g @5,2 \
@10,3 t @1b,6 @b,4 x @ud,3 @1b,8 @b,3 @1b,7 g p m 10 @2c,3 -1q @2c,7 q @cy,5 @d3,6 @2n,5 @d8,3 -1 @5,2 q @cy,5 @5,4 g m 10 @2c,3 -1r @2n,9 @1b,5 -sriuu \
@1b,4 @2n,5 @gv,4 @2n,4 @16,4 @5,2 -1 @5,2 2 3 13 @2dt,4 14 a b 15 -p6bei -8c -p6bln e @5,2 -6 @5,2 @b,3 -7 @b,4 @5,3 16 a -p6bss -8 @2,1 f a -p6bzx -1 \
@2,1 f 14 a @j,3 -16 @o,7 @6,5 f @z,g 8 14 f @1o,3 -17 @p,7 @1z,a f 16 f @10,4 f @1z,5 f @j,3 @z,2 @o,6 @25,6 @z,a e @z,2 0 @z,2 7 g 14 a h @l,2 -20 \
@30,7 @b,3 @11,5 @4a,3 @3z,d i @2z,a @b,3 @20,9 @z,a g 14 f @1o,3 @30,8 @1z,8 @4z,4 @30,2 -7 @30,7 14 f @1z,5 @z,6 @b,3 -8 @5y,8 @z,a 6 j 8 14 k @5p,3 \
-21 @1q,7 b 15 -qxiyi -7 -qxj5n f @5,4 e 16 k @31,2 -qxjcs f k @12,2 -qxjjx f 14 k @u,3 -18 @1q,7 e @z,l 8 14 l @1o,3 -18 @p,7 @1z,c l @y,1 @10,2 g @x,1 \
-1 14 l @1l,3 -t @l,7 @1w,8 -8 @5,2 @w,8 j g 14 k @5j,3 -1n @2u,7 h @3t,n @5j,3 @3t,8 i @z,l g 14 l @1o,3 @3t,5 @2m,3 @1z,8 @2x,b 14 l @1l,3 @3t,5 @l,3 \
@1w,8 @w,4 @t,1 -7 @t,1 e 5 6 17 7 8 18 a -p4xmm -3d @2,1 f a -p4xtr -1 @2,1 f 18 a -p6c72 -e @2,1 @b,6 8 18 f @l,1 -e @n,2 f @n,5 f @n,4 @b,4 g 7 8 19 a \
-p4y0w -1b @2,1 f a -p4y81 -1 @2,1 g @b,3 -e @b,6 f 8 19 f @c,4 f @c,4 @b,b 17 7 g @2c,3 -21 @2c,3 -p6ce7 0 @2,1 @2n,4 -f @b,7 g @2c,3 @c,3 f @n,5 @b,4 g \
@b,2 -1 @b,2 7 @2c,4 -1a @2c,7 19 a -p6clc -e @2,1 @2y,6 g @2c,3 -f @2c,6 @b,3 @l,1 -f @2,1 g @2n,5 6 17 j 8 18 k @4m,1 -22 @4o,2 k @4b,1 0 @4o,3 k @21,2 \
-qxjr2 g @b,2 @5b,5 @9,1 -e -qxjy7 e @5,2 1 @5,2 j 8 19 @1m,1 -v @26,3 @5,1 0 @4n,4 @6,1 1 @6,1 e 19 -qxk5c @5,2 f 17 j g @1c,3 -1o @1c,3 @3d,2 @11,1 \
@1n,4 -e @b,1 f @b,4 g g @1i,2 -f @h,3 @5,1 0 @5,2 j g @1n,4 @1c,6 g @6,3 -qxkch @b,4 @5,1 f 13 @2be,4 14 a r 15 -p7pyy -4y @bh,3 @5,1 @bh,3 @b,3 @ia,4 \
@5,3 @ja,c 14 a s @j,2 -17 -p7q63 @z,4 @5,1 e @b,3 @6,3 @5,4 @z,c q 14 f @1o,3 @ja,4 @1o,4 @b,3 @ja,4 @24,4 @ja,5 @o8,8 @1z,5 @1o,6 @b,3 @z,6 @1z,3 @p7,a \
7 t 14 a u @l,2 -21 @30,7 @b,3 @w,3 @16,3 @30,4 -p7qd8 -8 @2,1 @30,3 @m9,4 a v @j,2 -18 @z,6 f @b,3 @u,3 @1a,5 @z,3 -7 @2,1 e a -p7qkd 0 @2,1 f t 14 f \
@1o,3 @10,2 @30,6 @b,3 @10,7 @30,3 @1z,4 @o8,7 @1z,8 @t,3 @b,3 @5y,9 @z,6 @1z,4 p j q 14 k @5p,3 -23 @7z,9 -qyxiy @hk,4 @5,3 @jg,4 -7 @jg,4 -1 @kf,4 \
@5p,3 @kf,4 @60,6 @u,1 @ie,3 @z,3 -qyxq3 f @kf,b q 14 l @1o,3 -19 @p,4 @u,3 r @jj,6 @24,4 @jj,2 -8 @1t,3 l @1i,3 -u @1i,7 @1t,c @t,4 j t 14 k @5d,3 -1o \
@5d,7 u @v,3 @q,2 @2o,7 @4p,2 -qyxx8 @o2,8 @5d,3 -19 @7n,9 @z,e g k @5m,1 -1 -qyy4d g t 14 l @1o,3 -1a @p,7 @1z,c @x,1 @3n,5 @1i,3 -u @d,1 g @n,5 @b,3 \
@o,3 @b,4 g @t,3 @1n,1 f 5 p 17 7 q @l1,3 -3e @l1,4 @ke,3 @nz,7 @b,4 q @no,7 @n,5 @b,7 @ln,3 7 q @l1,3 -1b @ke,2 a -p6csh -1 @2,1 @lc,8 @b,3 g q @l1,5 f \
f @c,4 @lc,7 @y,4 17 7 t @2c,3 -22 @nz,a @2n,8 t @no,b @2n,c t @2n,j 0 @b,2 t @2n,6 @b,2 @8,3 1 @8,3 -1 p 17 j q @m6,5 @lv,3 @lk,3 @nt,6 @8,1 -1 q @nl,4 \
@m3,7 q @ln,2 -v @ls,7 @b,3 @m3,8 17 j t @1k,6 @y,1 0 @8,3 0 @1h,4 t @1h,b t @1h,4 f @5,2 0 @5,2 @b,3 @1c,3 @5,5 3 13 @295,4 14 y @11k,3 -52 @11v,h @dn,7 \
y @11h,3 @dn,4 @11s,c @t,8 8 14 z @1c,3 @u,3 -qxiyj -7 b @3,1 8 @2,1 7 @l,2 7 @1e,3 z e @a,1 -u @e,2 @5,2 7 @5,2 @h,5 x g 14 y @10h,3 -1o @10s,f @2q,a \
@10e,3 @2q,5 @t,2 g @b,3 @gd,4 @t,9 g 14 z h @26,4 @5,2 @26,5 8 @2n,4 i @a,1 -v @c,2 @5,2 @34,5 @h,3 6 10 8 14 11 @3j,2 -1o @f,2 @3o,4 @37,6 @h,2 @3o,4 7 \
@5,2 @h,7 g 8 14 12 @h,3 @2c,3 f @c,2 @b,3 @1t,2 @b,6 10 g 14 11 @2j,2 -1q @2l,6 @r,4 11 @2l,4 @e,5 @14z,2 @3h,3 @1h,7 @c,3 @1h,4 -sq52z @b,5 g w 6 17 x \
@yv,3 -3h @9o,7 @b,3 @9z,5 @5,3 x 8 @9j,2 -w @z6,3 @9z,4 @b,3 @9z,8 17 x @yj,3 -1p @1b,7 @b,3 @ba,7 g x @yj,3 -w @ba,7 @yu,5 @1b,6 6 17 10 @2c,3 -1o \
@2n,c @1h,3 @10h,3 10 @2n,4 @1c,6 g 8 -qxk5d 1 @2,1 g 17 10 @p,3 -1c @u,4 @2h,8 @15,7 @2h,8 @26,3 g @15,4 13 @23t,4 14 y @qw,3 -4r @qw,7 @b,3 @a1,3 \
-qyxiz -7 @8f,6 y @r4,c @l,1 -8 @2,1 @a3,6 q 14 z r @6u,2 @d,2 @5,2 8 @5,1 @a4,6 14 z @u,2 -u @c,2 @5,2 @h,2 @9k,6 x t 14 y @pn,3 -1q @op,2 @1i,2 u @m,3 \
7 @ow,2 @13,4 y v @13,4 @5,2 @13,4 @h,1 7 @r0,4 z @u,2 @22,3 @5,2 7 @i,4 @22,5 @u,2 @h,3 @e,4 @ag,3 p 10 q 14 11 @2v,2 -1q @2g,6 @ax,5 @9,1 -w @2,1 g \
@ai,5 q 14 12 @ah,1 @aj,2 @c,6 @b,3 -w @b,3 -sq5h8 @au,3 10 t @10,3 -1r @2,1 @su,3 @d,3 @1b,7 @b,4 t @10,5 f @10,2 h -sq5od @cg,3 @9,1 -x @1b,2 -sq5h9 g \
w p 17 x @n7,3 -31 @9f,7 @ni,a g x @n7,3 @8a,8 @b,3 @9l,3 @5,5 17 x @n1,3 -1q @10,7 @b,3 @p7,4 @dd,5 @n1,3 @1b,2 @10,6 @b,3 @1b,8 p 17 10 @2c,3 -1r @ax,6 \
g q -qxjr3 0 @2,1 g 10 @26,3 -h @q,2 @aj,1 0 q @3,1 h @bt,4 @1x,3 @bt,2 @28,7 @u,1 1 -sq5vj f 10 t @m,1 -g @o,2 @5,2 @t,3 1 2 1a 4 5 1b 7 1c 9 a 1d \
@3b1,2 -be @3hu,7 @b,3 @3i5,9 @3n4,a 9 a 1e @3g4,a @b,3 @3i5,9 @3i4,2 @w,2 e @w,2 1c 9 @1l,4 @3d2,2 @1w,b @3l1,7 @3k1,4 f @3j2,4 e 9 f @1w,a @b,4 -9 @b,7 \
@1w,2 -7 @1t,2 7 1f 9 a 1g c -pahiq -1m @k,3 @5,1 @1j,3 @b,3 @1u,4 @5,4 @2r,3 @3no,4 1h -pahir -t @2,1 7 @5,2 7 @2,2 d -pahx0 8 @1c,2 1f 9 @10,4 -v @1b,d \
@r,1 -7 @18,2 @r,3 9 f @13,2 -u @18,9 9 @h,2 1b j 1c 9 k @44,3 -1p @44,7 1d @3fo,f 9 k @3y,3 -u @t,7 1e @2lo,c -6 @t,2 1c 9 l @1c,3 -w @3ht,7 @1n,a @u,6 \
9 l @1c,3 @2lo,3 @2ko,2 1e @3,1 6 @2gd,7 j 1f 9 k @41,3 -1o @41,4 1g -r1p2r 7 @2,2 @m,5 9 k @41,2 -v @2,1 8 1h @f,1 6 @2,1 @13,6 1f 9 l @u,2 -w @u,2 @z,4 \
@i,6 9 l @u,2 -v @e,2 @5,2 @h,8 5 1b m 7 1c @3gz,3 -39 @3gc,2 a -p93xz 1 @2,1 @3ha,6 @b,6 1c @3gz,3 -f @c,2 f @n,5 @3ha,6 @b,4 7 1c @3ha,a f o a -p9454 \
-f @2,1 @b,6 1c @3gz,3 -g @3ha,9 @l,1 -e @2,1 @3k8,6 m 7 1f @2c,3 -21 @2n,8 @1z,2 @5,1 f 1f @6,2 -1 @6,2 @5,2 0 @5,2 7 1f @1u,3 -t @17,2 a -p94c9 0 @2,1 \
@25,4 @1i,3 @b,2 1 @2,1 e 1f @1u,3 @2h,2 e f @c,3 f o @a,2 @5,2 1b m j 1c @3gb,3 -1p @3gb,3 @20,2 -r0bhz e @2in,2 -e @5,1 f 1c @2it,3 @6,2 @5,2 0 @5,2 j \
1c @3ga,5 @464,5 f o -r0bp4 -f @8,2 @302,2 @42,3 @h,1 -g @2j7,3 @e,1 @3ic,5 1f @14,2 -1o @19,7 @b,3 @1k,2 @2ki,4 @5,2 j 1f @v,2 -u -r0bw9 @1e,3 1 @5,2 \
@b,3 -1 @b,4 0 @5,1 g 4 5 1i 7 1j 9 a 1k @99,1 -4y @dc,2 @5,2 @ep,8 9 a 1l @f6,4 @5,2 @h,6 -pai45 f 1j 9 f @u,2 @aa,2 @z,8 @eg,3 9 f @u,2 @ex,3 @z,7 9 \
@z,2 7 1m 9 a @b,1 -1n @2,1 f @d,2 g @d,2 @b,3 @t,2 e @b,5 1m 9 @cb,2 -w @c,7 @b,3 @n,7 g 1i j 1j 9 k @27,2 -1r @cm,2 1k @cm,5 -r1ph0 @d3,5 @27,2 @d3,3 \
@g,2 @e,2 h -r1po5 @38,3 l @cz,3 e @c,3 @cu,4 @ct,3 @b,4 @n,2 j 1m 9 k @10,1 -1o @d,6 g @b,3 @z,2 f @b,2 g @b,2 1m @10,3 -x @n,8 @1m,4 @n,6 5 1i m 7 1j \
@aq,2 -3a @av,7 @b,3 @b6,7 g 7 1j @a8,2 -u @ad,4 @ai,3 @b,3 -2 @6,1 g @5,2 @bg,3 m 7 1m n -paiba -1n @10,3 @5,1 0 -paiif f @b,3 @1b,4 @b,3 g 7 1m @1b,a \
@b,3 @1b,8 1i m j 1j @9t,2 -1r @9y,4 @a9,3 @b,3 @bt,7 g j 1j @a9,7 @9y,3 @b,3 @a9,8 m j 1m n -r1pva -1p @1b,3 @5,1 -1 -r1q2f g @b,3 @1b,4 @5,1 0 @b,2 j \
1m @1b,4 @ck,4 @15,2 @b,3 @1b,2 @b,5 g 1a 4 w 1b x 1c 9 y 1d @ls,1 -57 @329,2 @5,2 @348,7 f 9 y @mb,2 @32t,3 @5,2 @32t,8 1c 9 z @u,2 @357,3 @z,9 g 9 z \
@u,2 @h,3 @z,9 g x 1f 9 y @m8,2 -1p @md,d y @9j,5 @b,1 @9u,3 1f 9 z @a6,5 @c,3 g @b,b 1b 10 1c 9 11 @2d,2 -1r @2f,6 @ay,4 11 @2e,3 @q8,3 @s,3 1c @35q,3 \
-x @35q,6 g @b,b 10 1f 9 11 @1q,1 -1r @an,3 @23,5 @b,2 @b9,2 @b,6 1f 9 12 -sswmr -x @2,1 @1b,8 @b,9 w 1b m x @kg,3 -3c @8y,7 @kr,5 @j7,6 x @k7,3 @33e,4 \
@k7,4 @b,3 @34v,3 @ki,6 x @k7,3 @8y,2 @9y,6 @ki,5 @b,6 x @ki,8 @8n,3 @ki,5 @8y,6 1b m 10 @2c,3 -1s @2c,7 1c @35w,2 0 -srj1z @361,4 @5,2 @n,2 @2n,7 @2h,3 \
1c @361,6 -srj94 @361,3 m 10 @2c,3 @cw,5 @1b,3 1f @16,5 -sriuv 0 @k,2 @13,2 -e @29,4 @2e,3 1f -srj95 0 @2,1 f 4 w 1i x 1j @8v,3 -4q @ip,6 g @b,3 @j0,6 \
@he,2 1j @8v,3 @i1,6 @96,7 @i1,3 @n,3 x 1m @10,3 -1q @o,4 i @jp,2 @1b,5 @o,6 1m @10,3 -y @c,7 9 @1l,2 -r1ph1 x 1i 10 1j @8m,3 -1d @j,5 @8x,9 @1h,3 @2h,3 \
@8j,1 -y -ssx11 w @5,2 -h @5,1 x 10 1m @17,2 -1b @17,1 w @5,2 -h @1c,2 1m @i,2 -j @i,2 @n,5 w 1i m x @hv,3 -2x @98,6 g @b,3 -2 @b,7 x @i6,5 @5d,6 @i6,5 \
@7x,6 m x @hv,3 @6l,4 @hv,4 @b,3 @1b,2 h -r1pvb -1 x @hs,3 @6l,5 @x,3 @i3,6 -r0bp5 0 1i m 10 @26,3 -1d @7r,7 1j @7m,1 -1 @2,1 g @h,2 @13,5 @s,2 1j @7j,2 \
@2,1 @8n,3 1m @1m,1 -1c @2,1 g 1m -ssxfb e @2,1 g @b,2 @l,1 -d @2,1 g 1m @n,4 2 1a 13 @1ee,4 14 a 1d @2ed,2 -82 @2jv,7 @b,3 @2l5,9 @2n4,6 @2k6,4 14 a 1e \
@2l5,a @b,3 @2r3,a @z,9 1c 14 @1o,4 @2gh,8 @1z,c @2m5,a 14 @1o,4 @z,8 @b,3 @z,j 7 1f 14 a 1g @l,2 -22 @q,7 @b,3 @3z,l 1h @2q3,6 -p94je @o,3 @b,3 @z,4 \
@b,4 @z,b 1f 14 @1o,4 @30,5 @u,2 g @1z,8 @b,3 @30,6 @z,2 14 @1l,4 -u @1l,7 @1w,c @v,2 @t,1 g @1ft,3 14 k @5g,3 -1q @1h,7 @b,2 @2l8,6 @2kf,8 14 k @5a,3 \
@1p,4 @5l,6 @2m1,c @1vv,2 1c 14 l @1c,3 -v @1c,7 1d @1yl,5 @1wj,4 14 l @16,3 @n,2 @2mp,6 1e @n,6 8 @24,2 j 1f 14 k @4g,3 @2q6,5 @4r,5 @2z,g @4o,d @o,4 \
-r0c3f -8 @1l,5 1f 14 l 1g @1ya,3 7 @5,2 @1yd,5 @i,3 14 l 1h @h,2 @u,1 8 @5,2 @1z8,6 @37,2 5 1b 17 7 1c 18 a -p7qri -3g @2,1 @2mg,8 @9,1 -e @b,3 -p7qyn 0 \
@2,1 f @n,2 f @a,1 -g @2,1 @2mg,5 g @b,3 -f @n,2 @2mg,6 1c @2m5,3 -1a @2os,7 @b,3 @2og,3 @b,5 @n,2 @2m8,2 -g @c,2 @b,2 19 @2mf,2 @2ou,4 1f @23,3 -1n \
@23,4 -1 @2,1 g @b,3 @1r,3 @2e,4 g @n,2 @2d,2 @2k,2 @5,2 1 @5,2 7 1f @1r,3 -w @1r,7 19 a -p7r5s -f @2,1 @b,6 @n,2 @9,1 -g @2oz,3 @5,1 @1z,3 1b 17 j 1c 18 \
-qyybi @1za,4 @5,1 1 -qyyin @42,3 @6,1 @1za,4 @b,2 @5,2 j 1c @20l,a @b,3 @2bc,5 @20l,4 j 1f @v,2 -1p @16,2 @15,3 @5,1 @2z,3 @6,3 @b,6 j 1f @1b,6 -qyyps \
@15,2 @2n,3 @2ct,4 @b,4 f 13 @1fk,4 14 a 1k @8r,2 -53 @8w,5 -p94qj f @b,3 @dk,6 @b,2 @gf,d 1l @j,2 -18 @j,2 @t,3 @5,1 g @b,3 -9 @6,2 @b,5 16 -p94xo @ej,2 \
f 1j 14 @1i,4 -v @1t,f @g9,4 @fd,3 @k2,3 @1c,3 -u @1c,7 1l -p94jf -9 @2,1 8 @1h,2 8 @jq,3 1m 14 a 1n @k,2 -1o @2c,4 @1i,3 @b,3 @v,2 f @s,1 -7 @s,3 -p954t \
@32,3 1o @a,1 -u @14,2 @5,2 7 @19,5 @h,2 1m 14 f 1n @b,1 -w @d,2 @5,2 @i,8 14 f @z,f @1ht,3 14 k @3g,3 -1r @3g,2 @1y,2 1k @de,1 7 @dg,2 @ds,6 k @37,2 -v \
@z,2 1l @h,5 -r0cho @ds,3 1j 14 l @u,2 -w @d,2 @z,9 @hh,3 @9,1 @eq,2 @2bn,4 @b,2 j 1m 14 k @2s,2 -1q @2x,3 @1c,9 14 k @1s,2 @u,3 @b,1 g -r0cot g @t,2 \
@16,2 @1m,2 @c,4 @1h,5 @b,2 g @n,5 5 1i 17 7 1j @dd,3 -3h @dd,2 @dc,2 @d4,5 @e,2 @6,1 @fz,3 @df,6 1j @cn,2 -w -p7rcx @cs,4 @5,1 g @b,3 -1 @b,7 17 7 1m \
@v,2 -1p @10,3 -p95by @10,2 g @b,3 @f7,2 @1b,7 1m @v,2 -v @10,6 f @b,3 0 @1b,7 1i 17 j 1j @cn,2 -1t @cn,2 @cs,5 @b,3 @d3,5 @ep,3 j 1j @cn,2 -w -qyywx g \
@cs,3 @5,1 f @b,3 0 @b,4 @5,3 17 j 1m @fp,3 @10,6 @2n,3 @6,1 -1 @1m,7 j 1m @1b,7 @10,3 @b,3 @1b,8 1a 13 @1ie,4 14 y @p5,2 -5b @ly,2 @5,2 @m3,8 14 y @oz,2 \
@n1,3 @5,2 @n1,8 @z,2 z @h,3 @8b,6 @b,3 @2jy,6 @b,2 x 1f 14 y @o2,2 @2kn,2 @2nu,5 @r,4 y @9d,2 @12,7 @q,2 @13,4 @c,3 h @az,3 @1p,a @1hz,3 @2m1,9 @1c,3 \
@2m1,8 @t5,4 @2n1,5 @2lq,2 14 @5,1 -h @5,1 x 10 1f @r,3 -1c @r,2 -qyxx9 @z,4 -g @1a,2 @8,1 h @h,2 @o,4 @5,5 w 1b 17 x 1c @2j0,2 -33 @2k1,3 @lx,4 @b,3 \
@6,2 @b,5 g x @m3,5 @2l2,6 @b,3 @2mo,a @ls,3 -1r @7e,7 @b,3 @7p,3 -qyybj 1 x @lp,3 @2lf,3 @lp,5 1f @2ll,2 -qyypt h 1b 17 10 @23,3 -1d @1y,2 @s,1 0 1c \
-sq5vj g @2,1 h @e,2 @m,1 -h @2ld,2 @5,2 @2me,2 @2m9,3 1f @l,1 -1d @2,1 h 1f @n,3 @1ly,3 @2m3,2 @19,1 g -sq69t h 13 @1ft,4 @6p,3 -4h @el,3 @70,7 @ew,4 \
@b,4 @n,2 z @a,1 -x @c,6 h @b,6 @5c,2 x 1m @x,3 -1c @ft,5 @18,9 @g4,3 h @n,2 @9,1 -y -r0chp x @5,2 -h @5,2 @1fk,3 @8,2 -1e @17,1 @d,4 @5,2 @b,2 -srjnf \
@6o,4 @5,4 10 @10,3 -1d @v,1 y @10,5 @b,2 @i,1 -i -srk1p y @5,5 w 1i 17 x @ep,3 -34 @f0,8 @53,2 @2,1 g x @ej,3 -g @d3,2 @4g,1 0 1j @4j,2 @5u,2 17 x @ea,3 \
-1d @r,1 h @q,2 1m @3,1 f @5b,2 x 1m @j,1 @56,3",
  "@5,2 @q,3 1i 17 10 @1c,2 -1e @1c,2 @5r,3 @d,1 1 @5o,1 x @e,2 @b,1 -x @b,1 w @b,5"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block024
