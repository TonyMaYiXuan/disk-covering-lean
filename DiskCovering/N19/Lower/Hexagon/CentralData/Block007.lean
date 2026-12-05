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

/-! Deterministic central-range partition subtree with 3676 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block007
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (3 / 16), (117857142857 / 200000000000)], ![(723 / 800), (1 / 4), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11223, String.intercalate " " [
  "1t 2 7v0p0sm3 cre66i9s 0 ut zk 1 7 w 2 1x7stch5 36ujjmkg 0 8df 9vk 1 d 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 1 p 3k 0 wxr 13i8 0 6nt 7wg 1 1f 74 2 3tnwwrm3 \
6dp3394w 1 r 3k 1 1j 74 1 1h 74 2 r83w6l5 19xtf1ts 0 gxh jr4 0 xob 13i8 1 1d 74 0 y1l 13i8 2 7rxy539b @1r,1 2 1kanwzl5 2jvmu3nk 2 7qekp8kx @6,1 1 f 1s 1 \
t 3k 1 1l 74 1 1n 74 1 v 3k 1 1p 74 1 1r 74 2 7l0rnr7l @2l,2 1vwj 270g 0 1w9t 270g 2 7mk53lvz @13,2 1j7wiaih @13,1 0 2p9 35s 2 ywa6e8n @2l,1 2 3wctfiar \
@26,1 2 1yk92pth @30,2 8qp 9vk 0 har jr4 0 yev @2r,2 ys5 @3,2 ho1 @9,2 713 7wg 0 zip @9,2 1yhh @19,2 e8t fsw 0 1yur @6,2 1xqx @3,2 dvj @9,2 1wn3 @6,2 \
1x0d @3,2 1y47 270g 1 3j e8 1 3h e8 2 40l3e3nt @1l,2 3z1py8zf @3,2 1zwpc35t @1o,1 2 zkib2wt @1x,2 1mg6qdqh @39,2 85sb3rcr @2c,2 82pk81zz @3,2 7xbr6kmn \
@2r,2 1 2 3 4 5 6 7 8 9 -ljn05 wt @2,1 q @5,2 -1 @5,2 8 a @4,1 1 @2,1 r @5,2 -2 b @c,2 -nc94l d 7 8 c -ljnsn -1z -ljo6x m @5,2 3 @5,2 @b,3 6 @b,7 6 7 d \
@19,2 -2n @1e,3 -ll1kl -1 e @3,1 q @2,1 d d a f @18,1 -c @1a,2 @5,2 d @2,2 a e @4,1 -e g -nc94j d -nc9it n e @6,2 -a @6,1 o @5,2 -b @5,2 7 d @1j,2 -2n \
@1o,6 n @b,3 5 @6,2 c a @c,2 -nc9x3 q a @9,1 -3 @2,1 r 5 6 h 8 i j @25,1 -3b @1j,1 c j @3,1 @1u,2 c i b @1s,2 @6,2 @5,2 @1r,3 @1x,3 8 k @l,2 -y @a,5 j \
@6,2 -9 @27,6 n k b @7,2 -12 @c,7 @b,3 @n,5 -c @5,1 p h @4i,3 -2o @2j,3 @2g,1 2 i @6,1 o @2g,2 8 c k @a,1 -m @2,1 s k @a,1 -4 -ncabd s @b,3 -q @2,1 r k \
@9,1 @b,3 6 h d i f @1c,2 -3j @1n,2 @4b,5 @b,3 @4m,8 i @37,3 @2f,5 @24,2 o @59,b d k @10,3 -z @d,7 @1b,8 @33,3 k @10,3 -13 @n,7 @1b,5 p @1m,5 h d c i \
@2z,1 -2n @31,2 @3o,2 @31,2 r @b,3 -p @b,3 @9,1 -3 @b,2 d @3z,5 @3o,3 @c,2 @3z,9 @n,3 4 5 l 7 8 9 -ljol9 -6s @2,1 r @5,2 -2 @5,2 8 a @4,1 2 @6,2 a b @c,3 \
d @5,2 e @5,2 7 8 m -jr39b -23 -jr3nl l m -ljpdr 4 @5,1 m 8 @6,2 7 -ljps1 n @5,2 3 @5,2 l 7 d @1c,2 -2o f @17,2 @y,2 9 @12,2 -e @6,2 @5,2 @19,3 d a @i,2 \
-c @7,2 @5,2 e n -ljol7 d -ljozh n a @7,3 -11 @7,2 @5,2 -a @5,2 @b,3 -9 @b,7 7 d @1v,2 -2r @20,4 4 @5,1 m @b,3 6 @b,3 a @c,2 @2,1 r a @9,1 -4 @2,1 s 5 l \
@b2,4 @1t,1 -3c @1y,2 @5,2 @20,2 c i @3p,2 -e @24,5 b @1s,4 o @5,2 -b @5,2 8 k j @8,2 -z @d,7 @b,3 @o,8 k @10,3 -13 @c,7 @1b,7 -ncapn @b,3 h @53,3 -2s \
@2s,3 i @54,2 @2,1 s i @9,1 -5 @2s,2 8 m k @a,1 -l @2,1 t k @c,4 @b,3 -q @b,6 t l @be,4 @1k,2 -3m @1v,7 @b,3 @2i,8 i @5a,3 @2i,8 @5l,5 @2i,6 d k @10,3 \
@3t,4 @d,4 f @6,2 @o,6 -ncb3x o k e @7,2 @1b,4 @c,4 @b,3 -9 @6,2 @b,5 h d @3o,3 -2s @3o,6 t @b,3 @3c,3 @3z,5 d @3o,3 -m @3o,7 @3z,4 -ncbi7 s @b,2 @7e,2 t \
3 4 o 6 7 p 9 @kf,2 -97 @kh,2 @kk,3 g -ll1kj d -ll1yt n 9 r @9,1 -10 @9,5 r @6,2 -a @6,2 @5,5 p a q @e1,2 -10 @eh,7 @b,3 @eh,2 @gq,6 a r @7,2 -11 @c,4 \
@h,3 @b,3 @lo,9 p c -ll2d3 -2n 9 @iv,2 @ip,2 c 9 @9,1 -o @2,1 q @b,2 @lg,3 p c a @eo,1 -n @eq,2 @ls,3 @fo,3 @b,2 @fo,3 a @f1,4 6 7 s 9 t @2t,2 -3h @2t,1 \
o g -lmg4z -b @5,2 @b,3 @6,3 @b,5 9 u @7,2 -11 @c,5 -lmgj9 o @b,3 @n,6 @b,2 s a t @3w,4 n g -ndnoz @2y,3 @b,3 @39,4 @b,4 a u @7,2 @kb,4 @c,2 -ndo39 o \
@b,3 @n,6 @b,2 7 s @3o,3 -2n @3o,3 -ll2rd -3 @2,1 @3z,6 r @b,4 q s @3z,7 @3o,4 c a u @40,3 e @5,2 d @2,2 a u @g,1 -g @2,1 e @5,2 d @5,2 o 6 h p i @6m,3 \
-3t @6x,c @m1,6 i @6m,3 @nc,7 p @b,3 @t,2 @m1,5 p p k @10,3 @7l,2 @d,6 @b,3 @o,8 k @10,3 @nc,2 p g -p4v8z @1b,5 @6,1 @n,4 @b,4 h p @n1,3 -2o @n1,7 @nc,9 \
r @c,2 @3i,2 p @n4,3 -10 q @rf,2 @41,2 @n7,2 -g q @i,4 c k r @d,1 -13 @f,2 @5,2 f @k,3 @g,2 @4l,2 d @5,2 f @5,2 6 h s i @7a,3 -3z @2b,3 @6n,1 @2b,3 t \
@7g,4 @b,6 i @7a,3 -13 @75,1 @c,4 @5,2 @b,3 @7g,2 @b,6 s k t @3h,2 @4k,4 @3m,2 -p4vn9 p @b,3 -b @6,2 @b,3 v -p4vn8 p -p4vud d k u @a,2 -1g @a,3 -nc9px c \
g w @17,1 -o @b,1 d @b,2 c @l,1 c u g x @a,1 -n @c,6 d @b,3 -p @b,7 h s c i t @3u,1 -31 @3w,2 @5,2 e @5,2 i t @41,4 @5,2 @41,3 c i @94,2 @4o,3 @5,2 e y \
-nc9x2 e -nca47 @e,3 @j,1 -s @l,2 @5,2 e z -ncabc e -ncaih c s c k @1c,2 -1e @r,2 @1h,3 @u,2 d @u,1 d k @1f,2 -t @r,2 @5,2 @u,3 d @u,1 d c k u @m,2 -1g \
@1g,2 @5,2 1 @r,2 u y -p4w1i @6,3 @5,3 -p4w8n @n,3 @v,2 -s @1p,2 @5,2 1 @10,2 @b,3 2 @b,7 4 o l @jh,4 @qm,1 -7l @qm,5 q @se,a 9 r @t1,a @b,3 @n,8 p a \
@10,3 @ng,2 @d,6 @1b,5 @of,6 a @10,3 -12 @c,7 @b,3 @t,2 @ng,3 @uc,4 p m 9 @ud,2 @ng,2 9 @mt,3 r @b,3 -n @u7,2 @b,2 @mt,2 r p @uj,3 @ng,2 s @uj,2 @rf,4 \
@b,2 -o @b,7 l @jt,4 @1q,2 -3i @21,4 @1q,3 @b,3 @21,4 @3z,5 u n -ll35n @3z,4 @5,1 @h,3 @b,3 @n,4 @5,1 @2z,3 s a t @2w,2 -10 @o,3 @31,3 o @b,3 @3c,5 @qs,3 \
a u @7,2 -12 @r4,4 -a @5,2 @b,3 @6,3 @n,5 7 s @3z,5 @3o,6 @3z,4 u @c,2 @2,1 e @e,2 -i u @3g,2 @2,1 d @3u,4 -10 t @3v,2 @2,1 d @3x,2 -i t @re,2 @i,2 m a \
@x,2 -12 @x,2 @5,2 e @rx,1 e a @10,2 -i @2,1 e @5,2 e @2,2 o l @k5,4 @48,2 -3u @3d,7 q @3d,a i r @3d,3 @c,7 @b,3 @us,8 p k @10,3 -10 @d,6 p @1b,4 @6,2 \
@5,2 -c @5,2 k @10,3 -14 @c,4 @1b,6 @n,5 @y,3 h p @vs,3 -2t @w3,4 @12j,3 @b,3 -p @4m,2 s @3m,1 d @e,2 -h r @4o,3 e p m k q @4p,2 @g,2 q @3,1 f @47,2 \
@w4,2 -i q @4r,2 -ncbwh d m k r @d,1 -14 @f,2 @5,2 @k,4 @13,2 -i @i,1 e r @3,1 f @n,2 l @kb,4 @2c,2 -41 @2s,7 @83,4 @3f,7 i @7s,3 -13 @n,7 @83,5 p n 10 \
@o,2 @2,1 e 11 -ncb3w b -ncbb1 d s k @16,3 -1e @16,7 @1h,7 x @16,2 @u,6 c k u n w @b,1 -1g @d,7 @b,3 -o @1i,7 u @10,3 -n @c,7 @b,3 -p @2,1 f @b,5 h s m i \
@9j,2 -36 @4x,2 t @4d,4 i @9k,2 @94,3 @5,2 e @4i,2 m i u @g,1 -13 @i,2 @5,2 e 12 -ncbi6 e -ncbpb c i @9p,2 -u @l,2 u @53,2 13 -ncbwg e -ncc3l c s m k \
@1c,2 -1e @r,2 @1h,3 @u,5 k @6d,2 @u,3 @5,2 @5x,2 e m k u @j,2 -14 @j,2 @5,2 2 @5,2 @b,3 3 @b,4 1 @5,1 d k @1o,2 -u @1o,5 u @6,2 3 @6,2 @5,2 2 @5,2 2 3 \
14 5 6 15 8 16 @1lk,3 -9u @w4,7 @b,3 @1hi,8 16 @1lk,3 @1i5,5 @rw,3 @b,3 @n,8 8 17 @10,3 -y @o,7 @1b,a p 17 @10,3 -14 @1b,9 @qu,1 @n,4 @w4,4 15 8 c 16 \
@p9,1 -2p @vd,2 16 @1mh,4 @b,3 @1it,3 @b,2 @1j4,3 8 c 17 @1nf,4 17 @c,4 @b,3 -s b @wc,4 @e,2 @rq,2 s 6 15 d 16 @1lw,3 -3o @34,7 @1m7,5 @2r,6 16 @1lw,3 \
@2r,2 @c,6 e @yv,a d 17 f @8,2 @1ni,2 @d,3 -d @5,2 @b,3 -a @vm,1 q @b,3 @vr,2 17 @10,3 -14 @vy,5 @5,2 @1b,4 @n,6 q 15 d @42,a t @b,3 -r @v4,2 @z9,2 d 16 \
e @v6,4 @5,2 @v6,3 d c 17 @zo,2 -z @j,2 @5,2 @zv,3 17 @h,2 @o,3 @5,2 @vu,4 17 @16,2 -15 @i,2 e -p4w1j g @2,1 d 17 @1b,a 5 6 18 8 19 j @2j,2 @153,2 @3m,5 \
q @b,3 @3m,2 @b,4 @2z,2 19 @7d,3 -15 @c,7 @7o,4 @3m,4 -e @5,2 8 1a @10,3 -z @d,7 @1b,5 @4a,6 1a @10,3 -16 @c,7 @b,3 @4x,2 @158,3 @y,3 18 8 c 19 @3b,1 -2q \
j @3,1 @yd,2 d 19 @3a,2 j @82,2 @3v,3 19 @8g,2 @3v,2 c b @3v,4 19 b @3v,4 @5,2 g @5,2 8 c 1a j @h,1 -z @2,1 c @5,2 @o,3 1a @16,2 @o,3 j -p4wft g @2,1 d c \
1a @16,2 -16 @i,2 @1b,5 1a b @g,1 -g @i,2 @5,2 @n,3 6 18 d 19 @8g,3 -47 @8g,7 @8r,a q 19 @8g,3 @3u,8 @8r,7 1b @c,2 @2,1 e @13v,5 d 1a @16,3 -1d @u,7 \
@1h,7 1c @4p,2 @u,4 d @u,2 1a e g 1d @b,1 -1j @17,7 @b,3 -r @o,7 e @10,3 @16c,2 @c,6 @b,3 @n,8 18 @5o,3 f @46,1 -34 @48,2 @5,2 @5o,4 @a6,6 @50,5 19 @a1,2 \
@50,3 @a6,3 @144,2 d -p4w8n d 19 e @j,1 -t z -p4wfs d -p4wmx d e @6,2 3 @6,2 @5,2 0 @5,2 @60,3 @1i,2 -1d @1n,5 @10,5 1a @1l,2 -t @1l,2 @1q,3 @15,5 c 1a e \
@m,2 -1k @m,1 @5,3 -1 @5,2 @6,3 2 @b,4 0 @12,3 @1u,3 -t @1u,7 @25,5 @5,3 -1 @5,2 14 5 l @ln,4 @xm,2 -7t @1se,7 j @6,2 -8 @b,4 @rq,3 16 b @wb,3 @xm,7 @b,3 \
@xm,2 @sd,6 @ln,3 @8,2 -z @d,7 @b,3 @o,8 17 @10,3 -15 @c,7 @1b,b 15 8 m 16 @rv,1 -2u @1t2,2 16 @1t2,5 @b,2 -r @qm,1 @b,5 u 8 m 17 @a,1 -m @c,2 17 @y9,2 \
@pv,1 t @b,3 -s @2,1 u 17 @9,1 -5 @2,1 u l @lk,4 @1l,2 -3r @10n,7 @1wd,4 @21,7 16 @1w2,3 @10a,5 @c,3 @b,3 @xi,7 q @j0,3 @11l,4 @o,6 @1b,b 17 @10,3 @3z,8 \
@1xo,5 @1b,6 15 d m 16 @2z,1 -2u @3o,5 @3c,3 16 @153,2 @40,2 e @5,2 @w6,3 16 @153,2 @w6,2 d @w4,2 g @10j,2 d m 17 @h,2 -z @wu,2 @5,2 g @5,2 @46,2 -h \
@v5,2 @v9,2 e m 17 @13,2 -16 @18,4 @k,4 @13,2 @11r,3 @18,4 e 5 l @lk,4 @2j,2 -3v @7l,i 19 @7a,3 -16 @36,2 @5,2 -d @5,2 @8w,c 1a @8w,5 @o,6 @1b,5 @b,3 -e \
@5,1 r 1a @10,3 -17 @1b,9 -p4wu3 @68,2 r @5,2 @b,3 18 8 m 19 @36,1 -2v @4x,2 19 @30,1 @89,2 u m 19 b @a,1 -t @3k,2 @5,2 h @5,2 @h,2 -i b @i,2 @3m,2 8 m \
1a j @e,1 @16l,2 e @5,2 @4a,2 e 1a @l,2 j @l,4 m 1a @10,2 -17 @15,7 1a @13,2 -h @5x,2 @5,2 h @n,2 l @l8,4 @2q,2 -4b @2v,4 @8f,8 @36,6 19 @84,3 @4t,8 e n \
1b @9r,2 @14b,2 @9,1 b @8,3 -d @3o,1 @14j,5 e @h3,3 @3z,2 @16o,2 q @44,5 @b,3 @1k,4 1c @c,2 @u,2 -p4x8d b 1a e n 1d @8,1 -17 @a,2 @i,1 c @8,3 @i,2 e 11 \
-p4x8c c @15v,2 e @u,3 -n @1o,3 @c,2 -p4xfh d @b,3 -r @b,6 e 18 d m 19 @9j,2 -39 @9o,6 e 19 @9m,2 @94,3 @5,2 @94,3 m 19 @9m,2 @4x,2 @9r,5 e 19 @9r,a d m \
1a @16,2 -11 @j,2 @5,2 @5l,4 @16,2 @5l,3 @5,2 @5l,3 m 1a @16,2 -18 @1b,4 h 12 -p4xmm d -ncbpb e 1a @19,2 -v @q,2 @5,2 @q,3 3 14 o 6 15 p 16 @q0,3 -aa \
@13s,3 @10q,4 @b,3 @wr,5 @101,3 16 @v0,3 @10d,8 @20j,4 @r3,5 @pe,2 q @pe,2 p 17 @b,3 -1e @rj,7 @6,3 @r,4 1e @sd,9 17 @19,3 -1i @14,5 g 1f @9,1 -q @l,7 r \
@x,3 @rg,5 @s3,4 @b,2 @rg,8 15 p c 16 @21w,2 -33 @xj,2 @5,2 @11m,3 16 @21z,2 @rg,3 @5,2 @rn,2 e c 16 @12q,2 @xr,2 e r @pc,2 @1xe,2 @1vn,3 @ph,3 16 @225,2 \
@1xj,3 r @1vc,2 f @1vh,7 p c 17 q @rb,1 -1e @rb,5 @8,2 3 @8,5 17 @1o,2 -t @1xk,5 q @q9,2 @1wk,2 @qp,3 1 @qe,1 c c 17 @1x,3 -1i @s,2 @1xk,5 @b,3 3 @b,4 \
@28,3 17 r @rp,3 @10,4 @rp,3 @b,3 @tu,8 6 15 s 16 @238,3 -4h @233,5 g 1g @226,9 t g 1h @5d,a @b,2 @60,8 16 u @10,3 -1h @23h,8 @1b,4 @o,6 u @10,3 @c,8 \
@1b,b s 17 t @7p,3 -1e @p,8 @80,a t @7p,3 @1c,5 @zg,4 @80,a 17 u @10,3 -1i @1b,i u @9b,5 @3a,3 @1b,6 @n,7 e 15 s c 16 t @66,2 -33 @24h,3 @6m,3 d @b,3 \
@yb,2 @b,6 16 t @7s,2 @6m,4 @5,1 0 @5,2 t @7x,b 16 @25h,3 -1h @7m,7 @b,3 @1b,2 @a5,7 u @v,2 @25s,2 @7m,6 @b,3 2 @7x,7 s c 17 @2c,3 -1e @11,7 @2n,5 @99,7 \
@2c,3 -s @11,7 @2n,4 @b,4 @2n,2 d c 17 @2c,3 -1j @ak,6 @2n,c 17 @2c,3 @129,2 @11y,3 @2n,b @1b,3 o 6 18 p 19 q g 1i @5q,1 -4c @6q,8 @b,2 @6q,8 @19b,4 \
@ao,9 @b,2 @n,8 19 r @10,3 @18s,5 @7e,4 @b,2 @8p,8 r @1b,a e @b,3 -s @2,1 f @b,5 p 1a q @19t,3 -1f @1c,8 @1a4,a @1b4,4 @1a4,b -s -qxhdf @1c,3 @1bf,4 r \
@10,3 -1k @1b,b @o,1 @2n,8 1c @a,1 -p @10,7 @b,3 @1b,4 -qxhro @1bf,4 p c 19 q @6a,2 -34 @6f,7 @b,3 @ha,8 19 @ia,3 @18z,8 @b,3 @ha,7 e c 19 @ia,3 @1aa,2 \
@10,5 @kt,4 @81,8 19 @ia,3 @9c,8 @il,b p c 1a @2c,3 @ao,8 @2n,b 1a @2n,5 @1bb,6 @2n,a d c 1a @2n,g @1d8,6 1a @l8,4 @3n,7 @b,3 @ao,2 @az,6 6 18 s 19 t \
@91,3 -4o @9c,i t @91,3 @io,2 @91,6 @b,3 @7c,8 19 u @10,3 @80,2 @o,7 1i 1j @1c,3 6 @5,2 8 @u,1 6 @h,2 7 @iu,4 1b 1k @1i,2 @d,2 1k @3,1 @i,8 g 1b 1j @a,1 \
@1o,2 6 @5,2 @h,2 7 @8i,2 6 @1g,2 s 1a t g 1d @c,1 -1g @27,6 e @b,3 @97,2 e @97,4 e t @9j,3 -q @9j,6 e @b,3 -t @b,5 -qxhyt e 1a u g 1d @27,2 -1l @1q,2 \
@5,2 7 @1v,7 g 1d @27,2 @1i,2 7 @5,2 @h,5 7 @10,2 u g 1c @u,2 @1o,2 @3b,5 @z,4 @i,2 g 1c @z,4 @3b,8 @z,3 18 s c 19 @jj,3 -35 @ju,c @1ks,6 19 @jj,3 @7v,5 \
@i8,3 @ju,5 @7v,6 c 19 @jj,3 @1m3,5 @mh,8 @96,6 19 @ju,5 @1b,6 @ju,5 @1b,6 s c 1a @2c,3 -1g @1c,7 @2n,a e 1a @2c,3 -u @11,6 e @2n,c 1a @2c,3 -1l @2c,7 u \
y -qxi5y @1b,4 @5,1 0 -qxid3 @6n,3 @1b,a @2n,a e 14 o l @14n,4 @1a9,2 -7x @1ew,7 @b,3 @1kr,9 @2l1,8 @c,3 @2l1,5 q n 1h @2hm,9 p 17 @16,3 @1ay,4 @1h,7 \
@u,4 1e @1bs,2 @2gb,7 17 r n 1f @b,1 -1i @17,4 @1at,2 c @b,3 @2gz,8 r @10,3 @2hm,5 @n,2 d @b,3 -q @1d3,6 d 15 p m 16 @2me,2 -37 @2mj,4 @1k8,3 16 q @19t,4 \
@5,2 @1b4,4 16 @2mh,2 -15 @i,2 @5,2 @n,2 e 16 @2mh,2 @2mm,7 e p m 17 @16,2 @1b4,3 @1b,5 17 @1b,b 17 @16,2 -16 @2hy,4 d r @2ha,4 d @5,2 0 @5,2 17 @1f,2 \
@2i9,3 @5,2 g @2h4,2 d -ncc3l e l @13q,4 n 1g @3f,1 -4l @42,6 c @b,3 @2lz,8 t @67,3 @4d,7 c @b,3 @50,8 16 u @10,3 @5o,2 @d,6 @b,3 @o,2 @z,6 u @1b,a d n \
1h @5m,1 @5o,8 s 17 t @6p,3 -1e @p,8 @b,2 @p,8 t n 1e @1i4,3 @70,8 @1c,5 -p4x8c @n,2 e 17 u n 1f @b,1 -1j @o,8 @b,2 @o,5 @b,3 u @10,3 -o @1jr,5 @1jf,3 \
@1b,7 @b,3 15 s m 16 @2ob,2 -38 @2ob,5 t @6d,7 @2nn,3 16 @1t8,2 -v @2nn,4 d @8,2 3 @8,4 c m 16 @2oh,3 -1i @u,7 @2os,5 @7i,6 16 @2ok,3 -u @13,2 @5,2 1 \
@5,2 @b,3 @2oq,2 @b,6 s m 17 @26,3 -1e @2pt,7 @2h,b 17 t @w,2 -v @11,7 @b,3 @2q7,2 @b,6 m 17 @2c,3 -1j @2n,e -p4xmm @1b,4 @2c,3 @1b,8 @2ri,5 @b,6 o l \
@13k,4 n 1i @7h,1 -4e @94,8 @b,2 @7s,5 @6h,3 q n 1b @6h,3 @c,6 @b,3 @n,2 @1qj,5 e 19 r n 1i @b,1 -1k @7s,8 @b,2 @7s,8 r @1b,7 @7s,5 @1b,8 @1r7,2 p 1a q \
@1s8,3 -1f @p,8 @b,2 @1rw,8 @1td,4 @1c,9 @1sj,a 1a r @10,3 -1l @1b,i r @1b,5 @2c,3 d @1tu,e p m 19 @ha,2 -3a @gs,5 @8,2 3 @8,5 19 @hg,2 @1rz,2 e @5,2 \
@1rz,2 d m 19 @hd,3 -17 @1si,2 @9v,5 @ho,5 e @7j,2 @b,2 @5h,3 @bb,7 r @7g,a p m 1a q @y,2 -1f @y,6 d q @6,2 4 @8s,4 0 -p4xtr e 1a @28,9 e m 1a r @j,2 -18 \
@o,7 @b,3 3 @6,2 @z,6 @20,3 @9r,5 0 @ju,2 r 13 -p4y0w @2b,2 e @5,2 0 -p4y81 e l @12n,4 @84,3 -4r @7h,7 @b,3 @55,7 d t @8f,j @63,3 19 u @9q,5 @o,7 @1b,9 e \
u @10,3 -p @c,7 @b,3 @n,8 s 1a t @84,3 -1g @p,8 @b,2 -s @b,4 @20,3 t @9q,a @22k,4 @n,7 @vi,3 @10,3 -1m @1b,a @2n,a @10,2 @2n,5 @10,3 @1b,b 18 s m 19 \
@hg,3 -3b @g5,7 t @6p,3 @b,5 @6p,1 d 19 @hr,5 e @6p,5 @hr,c 19 u @v,2 -1k @v,2 @7p,5 @b,3 @80,2 @1b,7 @hr,5 @1b,6 u @80,4 d @5,2 1 @80,2 s m 1a @2c,3 -1h \
@91,7 @2n,4 @9c,8 t @w,2 -w @91,7 @b,3 3 @6,2 @b,5 m 1a @2c,3 -1m @10,7 @2n,5 @1b,7 @2c,3 -v @v,1 @2c,6 @2n,4 @b,7 1 2 1l 4 5 1m 7 8 9 -jr41x -hl @2,1 s \
@5,2 -2 @5,2 8 a @4,1 2 @6,2 a b @c,3 e @5,2 e @2,2 7 8 1n -jr4uf -29 -jr58p m @5,2 5 @5,2 @b,3 8 @b,7 1m 7 d @1c,2 -2o f @17,2 @2,1 d 9 @12,2 -f @14,2 \
@17,3 1o -jr41v e -jr4g5 n d a @l,2 -z @l,2 f 1o -ljq6b f @d,2 @5,2 -a @5,2 a e @7,2 -11 @7,1 m @5,2 -9 @c,2 @b,3 -8 -ljqkl @n,4 @5,2 7 d @21,2 -2v @26,7 \
@b,3 @2h,4 a @c,2 @2,1 t a @9,1 -6 @2,1 t 5 1m @4ri,4 @1z,1 -3c @21,2 j -ljq6d f @2,1 d i b @4,1 -f @1h,2 d @1s,2 b @6,2 -7 @1s,7 8 k @r,2 -y @l,3 @a,2 j \
@l,9 o k @x,3 -14 @7,2 @x,5 @b,3 @30,2 @b,6 h @56,3 -2w @2p,3 i @2p,4 @2o,2 8 1n k @34,2 -ljqyv u k @a,1 -7 @2,1 u 1n k @9,1 -q @b,4 -6 -ljrd5 t 1m \
@4rc,4 @1c,2 -3n @1h,7 @b,3 @1s,8 i @54,3 -13 @c,7 @5f,5 @b,3 -b @5,2 d k @10,3 -z @d,7 @1b,8 @b,2 p k @10,3 @3q,5 @n,3 @1b,8 @4d,3 h d @3l,3 -2x @31,1 t \
i @6a,4 1n i @9,1 -p @b,5 @3c,1 u d @3o,3 -m @3o,3 @a,1 @c,3 @3z,5 t @b,5 4 5 1p 7 8 9 -hyjil -7c -jr5n1 s 9 @3,1 -1 @2,1 t 8 a @4,1 1 @2,1 u @5,2 -2 \
@b,2 7 8 1q -hykb3 -20 -hykpd m @5,2 6 @5,1 l 8 1q -jr6fj a @b,3 @5,1 6 -jr6tt m 1p 7 d @16,2 -2p @v,2 9 e @11,3 e @5,2 f @5,2 d a @5,2 -c @7,2 @5,2 @c,3 \
a @i,2 -f @2,1 d @5,2 g 1r -jr5mz e -jr619 n 7 d @1g,2 -30 @1r,2 @5,2 7 @1l,2 @b,3 9 @6,2 @1w,5 5 1p h 8 i @z,1 -2j j @2y,2 @17,2 i b @4,1 -g @1j,2 @5,2 \
g @5,2 8 k @i,2 -b @i,2 @5,2 h @5,2 k @n,3 @1v,5 b @6,2 -7 @6,1 o @5,2 -a @b,2 h @3r,3 -31 @1v,7 @b,3 b @b,4 5 @5,1 o 1p @9e,4 @1a,1 -2u @3l,5 @1f,4 o i \
e @7,2 -14 @1g,6 o @b,3 -8 @b,7 d k @v,3 -10 @d,7 @b,3 @2f,2 n 1r -ljrrf -9 @5,2 k @1b,7 @c,1 @1b,5 @6,1 @32,4 @b,4 h @4x,3 -32 @2r,3 i @33,2 @2,1 u i \
@9,1 -7 @2,1 u d 1q k @a,1 -l @2,1 v k @c,3 v @b,3 -q @b,4 -8 @2,1 w 1l 4 o 1m @4gu,4 @ii,2 -9i @i5,3 @5,1 @ht,2 m q @b3,3 @ig,4 @i4,3 9 r @7,2 -12 @c,7 \
@b,3 -9 @g3,4 @5,3 p a @10,3 -10 @d,7 @1b,4 @gr,7 a @1b,4 @c,7 @1b,b 7 p 1n 9 @gs,2 @gm,2 9 @d1,3 s @b,3 -n @2,1 s @b,4 t p @jy,3 @d1,2 @jy,5 u 1n a \
@do,4 @b,3 @h0,3 @4gx,4 @1l,2 -3j @jp,7 @b,3 @2o,8 9 u @2o,7 @2d,3 @b,3 @6,2 @fp,6 s a @10,3 -11 @o,7 @b,3 @o,8 a @1b,8 @c,3 @1b,b 7 @3o,3 @2z,1 -2w @2,1 \
@3o,6 @b,3 -o @3c,2 9 @3a,1 -5 @2,1 s s @3o,3 @3z,4 @h0,5 a u @40,3 e @5,2 f @5,2 @h,2 -j u @46,2 @2,1 e o 1m @4gi,4 @1v,2 -3w @20,7 @b,3 @2b,8 i @6m,3 \
@l9,2 @6x,b @n,6 p k @88,5 @1b,b p @kx,5 k @10,3 @l9,2 @c,5 p @1b,8 @b,3 h p @ky,3 -2y @km,2 i @3m,5 @b,2 @km,3 @b,2 @49,2 @88,3 @l9,e r @c,2 @46,2 @e,2 \
-k @e,2 1m @4fu,4 @1o,2 -3p @2r,7 @70,b i @6p,3 @pb,7 @70,8 10 @2s,2 @vl,2 @8,1 a s k @8e,5 o 1o -nccar @1e,5 @6,1 @45,4 @5,1 @pe,4 u @7,2 @45,4 w @d,2 \
@2,1 e 1s -ljqkk b -ljqrp c u 1o x @a,1 -m @2,1 f -nccp1 a @8,3 @k,2 f 1s -nccp0 a -nccw5 d h s 1n i t @3i,1 -3b @3k,2 @5,2 @7v,2 f @4f,2 @3p,3 1n i \
@3z,2 @4r,2 @8c,3 g @5,2 i @8a,2 @i,2 f @5,2 f @2,2 s 1n k @10,2 -12 @15,4 @o,3 k @8w,2 -j @8y,2 @5,2 g @5,2 1n k @16,2 -15 @1n,2 @9n,4 f k @1b,a 4 o 1p \
@hz,4 @lh,1 -7v @lm,2 @5,2 @lm,5 n 9 r @7,2 -12 @kn,3 @5,1 @kn,3 @b,3 @lm,2 @b,6 p a q @lm,4 @d,6 @b,3 @lm,4 @b,4 a @10,3 -13 @c,6 o @1b,b 7 p @qu,3 \
@lm,3 9 @lm,4 @qs,2 @kz,2 u p 1q a @lm,3 u a @ly,4 @b,3 -p @lm,2 @b,2 @n,2 v 1p @hk,4 @1f,2 -3m @1k,7 @b,3 @1v,5 @5,3 9 u @3t,a @b,3 @2i,8 s a @10,3 \
@3t,8 @1b,5 @os,6 a u @7,2 @3t,2 @c,6 @b,3 @n,6 -ljs5p o 7 s @3o,3 -31 @2,1 t @3o,2 @3c,4 @b,2 -n @b,7 s @3o,3 -m @3z,6 v @3z,5 @b,3 -6 @n,2 @t6,3 p i \
@67,3 -3j @s4,7 @b,3 @2p,8 i @6i,7 @sg,4 r @2p,7 -9 @2p,2 p k q @8,2 -11 @32,6 p @b,3 -8 @j,2 @3d,5 k @10,3 -14 @c,7 @1b,4 @t,2 @5,2 -b @5,2 h p @ta,3 \
-33 @71,2 @ta,2 @71,3 @b,3 @3d,3 @tl,4 v p @ta,3 @40,2 @tl,8 -ljsjz -q @2,1 @b,5 w 1p @h8,4 @1l,2 -3s @5q,7 @b,3 @2o,7 p i @6d,3 @2o,8 @6o,4 @n,7 s k \
@10,3 -12 @31,4 @1b,e k @10,3 -15 @3o,7 @1b,5 @3z,7 s @3z,4",
  "@31,1 @3o,6 1q i @9,1 -p @3c,2 @b,5 s @3o,3 -n @3o,4 -6 -ljsy9 @3z,4 -r @2,1 w k @9,1 -7 @2,1 w 2 1l 14 5 1m @489,4 @jx,2 -9d @18o,7 @b,3 @18o,8 16 \
@1d1,8 @n,3 @1d1,8 @kk,3 8 17 @10,3 @1am,7 p @1b,8 @b,3 17 @10,3 -15 @c,7 @b,3 @q0,7 p 15 8 1n 16 @pd,3 t 16 @oq,5 @b,2 @1dy,3 @b,2 -7 @2,1 v 8 1n 17 @a,1 \
-l @c,2 17 @n,3 v @b,3 -s @b,7 1m @489,4 @1l,2 -3t @rq,7 @1da,b 16 @1cz,3 @2o,2 @n,6 @1da,5 @b,3 -c @5,2 d 17 @10,3 @tc,2 @31,6 f @p7,4 q @5,2 @o,3 17 e \
@7,2 @1b,4 @c,4 @b,3 -8 @oy,1 @b,4 @5,1 q 15 d @3o,3 -2z @3o,4 @3z,6 -r @b,4 @tc,2 u d @3o,3 @tc,2 v @3z,d @n,2 v 5 1m @47c,4 @2k,2 @11l,2 @32,6 j @22,3 \
@rw,7 19 b @7,2 -16 @2p,7 @b,3 @2p,8 8 1a @10,3 -z @d,7 @b,3 -9 @6,2 @b,5 1a @10,3 -17 @n,7 @b,3 @n,2 r @5,2 -d @b,2 18 8 1n 19 @30,1 -30 @3d,2 19 @3d,5 \
@b,2 -t @b,6 w 8 1n 1a @40,2 -ncd3b v 1a @c,4 @b,2 @9,1 -u @2,1 w @b,3 -ncdhl w 1m @46i,4 @1l,2 -3z @21,7 @6o,4 @2o,7 19 @6d,3 @2o,2 @c,5 @6o,4 @n,8 d 1a \
@10,3 -10 @d,4 @31,2 r @1b,8 @b,3 1a @10,3 -18 @10,7 @1b,5 @3z,5 r 18 d @3o,3 -31 @3c,2 @3z,7 e @40,2 @c,1 e e @3,1 h @5,2 @h,2 -j @3i,1 v d @3u,3 @45,2 w \
1a @a,1 @3u,3 @45,7 @b,4 14 5 1p @g5,4 @vm,1 -7p @vm,5 j @1in,6 @o4,4 16 @1iz,3 -15 @c,7 b @1g8,a @g2,3 @8,2 -z @d,7 @b,3 -7 @ji,7 17 @10,3 -16 @lg,7 \
@1b,4 @n,7 15 @1ka,3 -34 @1k5,2 1q 16 @6,1 4 @nm,2 16 @jz,4 8 1q 17 @a,1 -k @c,2 @b,2 @8,3 4 @k7,2 17 @nv,5 @ft,4 @1c,2 -3v @2f,7 @b,3 @1s,2 @23,6 16 \
@1jn,3 @mk,2 @mw,6 @b,3 @n7,8 @ft,3 @8,2 -10 @d,7 @b,3 @n8,8 17 @10,3 @3q,2 @c,6 @1b,5 @b,5 @ft,3 @3l,3 -35 @2,1 w @3l,2 @1kh,3 @b,3 @n8,2 @3w,5 w d 1q 17 \
@a,1 -m @nk,2 @3o,3 @nk,2 @b,3 -s @b,3 @nv,4 5 1p @ft,4 @1m,2 -3k @2p,4 @22,3 @6f,b 19 @64,3 -17 @2e,7 @b,3 @2p,8 @ft,3 @40,4 @d,6 @b,3 @o,2 @vz,3 -c @5,2 \
1a @10,3 -18 @c,7 @1b,5 @b,5 r 18 8 1q 19 @30,1 -37 @32,2 19 @3d,3 x @b,3 -t @b,3 @3d,4 8 1q 1a @a,1 -l @2,1 x 1a @a,1 -8 @2,1 y @b,3 -v @b,4 @y,3 1p \
@ft,4 @1l,2 -42 @21,7 @6o,5 @b,6 19 @6d,3 @3z,8 @b,3 @zo,2 @n,3 @b,3 @ft,3 @8,2 -11 @31,7 @b,3 @o,2 @zb,3 @3z,4 @10,3 @3z,8 e 1r -ncdvv @1y,2 r @5,2 -d \
@3z,3 d @3z,5 x @3o,2 @3c,2 @3z,9 @vi,2 @7z,3 @3o,2 @7z,2 @3o,5 @3z,9 @n,2 x 1l 14 o 1m @3fc,4 @np,2 -ab @rj,7 @i3,3 @1fq,8 16 @i4,3 @qj,5 @1jv,5 @ik,3 \
@kt,6 p 17 @10,3 -11 @d,4 -b @5,2 @1b,4 @jj,7 17 @10,3 @l6,7 q @1b,5 @b,6 15 p @rj,3 -30 q @1k8,4 @rm,2 @1fd,2 @rx,3 @1kk,2 @ry,2 e @5,2 @1fv,3 @h,3 r \
@i,2 @1f5,2 p 1n 17 @x,2 -11 @g,2 @5,2 g @kj,2 @s1,2 @12,2 @sc,3 @x,2 -s @c,2 r @3,1 @h,2 f 17 @10,2 @1ga,3 @5,2 g @kj,1 f 1m @3di,4 @2f,2 -4a @3i,7 @b,3 \
-a @2v,3 1h @2w,2 @1jv,3 b 16 u 1o 1g @4x,2 @1kh,2 @a,2 @8,3 @1kp,4 -nccp0 b @1k5,2 u @u,3 -n @u,4 @12,6 @k,5 s 17 @1l,3 -1f @1l,3 1f @1l,6 @1mi,4 @e,3 1e \
@e,6 17 u @o,3 -17 @a,3 c @8,3 -d @2,1 g @1z,7 @u,2 @1z,6 @12,5 @k,4 e 15 s 1n 16 @1le,2 -3e @1lj,5 @4m,2 16 @1le,2 @4m,3 @1lj,6 16 u @g,1 -15 @59,2 @5,2 \
@5q,3 16 @67,2 @1m6,3 @5,2 h @59,1 e s 1n 17 t @h,1 -12 @j,2 @5,2 @qx,3 17 @1mu,3 @j,2 t @3,1 @o,2 f @n,2 @16,2 -17 @1b,4 @n,4 u @g,1 @n,3 @5,2 @n,3 o 1m \
@39o,4 @4b,2 -44 @95,7 @a3,b 19 @a3,m p 1a @be,5 @1b,b @um,6 1a @7,3 @v9,2 @c,6 @6,3 @8j,2 @v9,7 p 1n 19 q @37,1 -32 @39,2 @5,2 i @uy,3 q @5c,2 @3e,2 @2,1 \
i @k,2 @ad,2 @vi,3 @5,2 @vi,4 r @3y,4 @5,2 @3y,3 p 1n 1a @13,2 @59,3 @18,5 @vj,2 @n,2 @vu,3 @10,2 -v @6w,2 @15,4 f @h,2 @1o,2 x 1m @34u,4 @2i,2 -43 @2n,3 \
1i @8p,3 @8x,3 @bk,5 r 1o 1b @e,6 19 u @o,3 -18 @9d,2 @91,3 @w,4 @9l,5 e u @u,3 -o @k,5 @12,4 @8,2 c s 1a @1i,3 -13 @1i,3 1d @1w,8 -p4yf7 @1w,2 s @5,2 -e \
@5,2 1a u @l,3 -19 @11,4 @8,3 -e @i,1 @8,3 u 1o 1c @7,1 -b @9,4 @w,2 -d -p4yth s 18 s 1n 19 @9p,2 -33 @9u,6 f 19 @9p,2 @9u,9 19 @9p,2 -18 @9u,6 f 19 @9u,7 \
i @b5,4 1a @16,2 -13 @j,2 @1b,5 1a @16,2 @5g,2 f @74,3 1a @13,2 @5z,3 @18,5 1a @18,9 f 14 o 1p @mh,4 @og,2 -89 @u7,7 @1p1,5 @b,6 16 @pf,3 @1l2,8 @1p1,b \
@mh,3 @qj,4 @r7,6 @1b,a @mh,3 @ru,a @b,3 @ru,8 15 p 1q 16 @pj,1 -36 @q8,2 @y7,3 @xv,3 @b,2 @xv,3 16 @ui,4 p @yi,7 @c,4 @yi,a x 1p @ln,4 @1l,2 -3z @1q,6 p \
@b,3 @21,8 16 @1oq,3 @2o,2 @c,6 @b,3 @11z,2 @b,6 @l2,3 @8,2 @1qc,2 @tv,6 @1b,b 17 @1b,d @ud,1 @n,4 @5,1 @vg,3 15 s @3z,5 v @3o,2 @u7,3 @3z,8 @b,3 s @3o,3 \
-o @u7,2 @3o,5 @b,3 @v5,3 @b,2 @ui,3 o 1p @j2,4 @1x,2 -3r @22,7 @6,3 @2p,8 19 @6d,3 @x7,5 @6o,5 @2p,3 @5,3 @3n,3 @j2,3 @8,2 @40,2 @d,5 r @b,3 @o,5 -d \
-ncea5 s 1a @7,3 -1a @n,5 @c,1 r @1b,4 @6,2 @b,5 18 p @y7,3 -38 @yi,4 @12h,6 -u @b,4 @3d,3 p @y7,3 @1uc,2 @yi,a -nceof y @b,5 1p @i5,4 @1l,2 -46 @31,7 \
@b,3 @3c,6 @21,2 19 @6d,3 -19 @c,7 @6o,4 @2o,7 @hk,3 @8,2 -13 @d,4 @3o,3 @b,3 -a @6,2 @3z,6 @10,3 -1a @c,7 @b,3 @n,8 18 s @3o,3 -39 @3o,7 @3z,4 @3c,1 @b,6 \
s 1q 1a @a,1 -o @3o,7 @b,3 @3z,5 -6 -ncf2p y"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block007
