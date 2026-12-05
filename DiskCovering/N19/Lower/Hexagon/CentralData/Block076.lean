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

/-! Deterministic central-range partition subtree with 3893 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block076
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (1 / 4), (642857142857 / 1000000000000)], ![(723 / 800), (3 / 8), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11934, String.intercalate " " [
  "2d 1 5 g 0 ut zk 1 9 w 2 49tc17q3 6dp3394w 0 8df 9vk 1 h 1s 2 8dh6b0qn cre66i9s 0 gk7 jr4 1 x 3k 2 22llutuh 36ujjmkg 0 wxr 13i8 1 1t 74 2 44fizqcr \
@r,1 2 8bxsv629 @l,1 1 1v 74 0 6nt 7wg 2 uge49t5 19xtf1ts 2 23r4xpur @o,1 2 129ettlh 1lf9rta8 1 z 3k 1 1x 74 1 1z 74 0 gxh jr4 0 xob 13i8 0 y1l 13i8 2 \
1qr8d615 2jvmu3nk 2 8mpey4sx @13,1 2 8o8sdzhb @3,2 13lv36xt @u,2 j 1s 1 11 3k 1 21 74 1 23 74 0 d4z fsw 0 1u25 270g 0 1uff 270g 1 13 3k 1 25 74 2 \
1niy52t5 @13,1 1 27 74 0 1usp @i,2 1v5z @3,2 2p9 35s 2 8l61ia4j @1c,2 4f752p3f @3f,2 8qp 9vk 0 har jr4 0 yev @20,2 ys5 @3,2 ho1 @9,2 713 7wg 0 zip @3f,2 \
b w 1 l 1s 1 15 3k 1 29 74 1 4j e8 2 11l6p4xb @2f,2 2b 74 1 4l e8 1 4n e8 1 17 3k 1 2d 74 1 4p e8 1 4r e8 2 883d9jdb @4c,2 2f 74 1 4t e8 1 4v e8 1 n 1s 1 \
19 3k 1 2h 74 1 4x e8 1 4z e8 1 2j 74 1 51 e8 1 53 e8 1 1b 3k 1 2l 74 1 55 e8 1 57 e8 1 2n 74 1 59 e8 1 5b e8 2 8fs8gsr7 @6i,2 1 2 3 4 5 6 7 8 9 a b c \
-jr783 1cv -jr7md n @5,2 -8 @5,2 @b,3 @6,2 o @5,2 -9 @5,2 a b d -jr80n -n -hymah n @5,2 -8 @5,2 @b,3 -7 @b,5 -jr8ex n 9 a e @v,2 -2d @1b,7 @b,3 @1b,9 e \
@1b,3 @v,2 @10,4 o @b,3 @6,3 @1b,5 8 9 f @2c,3 @1c,7 o @2n,b f @2n,4 @11,4 -9 @5,2 @2n,4 @1n,7 9 f @2c,3 -2g @10,7 @2n,b f @2c,3 -m @2n,h o g 7 8 a b \
-hymot -3a @2,1 f @5,2 g @2,2 a e @4,1 -h h -hymor g -hyn31 n e @6,2 -7 @6,1 o h -jr8t7 -8 @b,2 8 @r,3 -12 -jr8t9 g b @3,2 @2,2 f e @4,1 -h @l,2 @w,2 o \
@8,2 -8 @8,3 -jr97h o 7 8 i -hynhb -3d -hynvl n @5,2 9 @5,1 m @b,3 b @b,3 -jr9lr 8 @5,1 o 6 7 j 9 a k @3c,2 -5h @53,7 @b,3 @3n,3 @b,5 a k @6f,a @b,3 \
@3s,5 @5e,3 9 a l @v,2 -2f @10,6 n @b,3 @7q,9 l @53,a @b,3 @53,8 j 9 f @2c,3 @6f,7 p @2n,5 p @6f,6 @2n,5 @11,6 @2n,5 p @2n,6 f @2c,3 -2h @1b,3 -ljtcj \
@15,3 l @6,5 @5,2 -a @5,2 f @2n,5 @3n,5 p @b,3 @6,3 @5,5 g 7 j a k @77,2 -3b @72,2 @77,4 o k @6,5 @5,3 @6p,2 a l @7,2 -14 @c,7 @b,3 @6,3 @5,5 j f @10,3 \
-13 @8,1 @1b,4 @d,2 @b,3 -7 @o,7 f @10,3 -15 @7,1 p @5,2 -9 @5,2 @1b,a p 7 j i a @8d,1 -3f @2,1 x @8a,1 -a @8,3 9 @8i,1 x a @9,1 -9 @2,1 x j i f @c,1 -o \
@c,1 y -jra01 -a i f @6,1 @k,3 f @k,2 @b,1 y 5 6 m 8 9 @gl,4 -6h @7k,7 @e9,5 @6j,3 @58,3 @gl,4 @6j,8 @b,3 @6j,9 @gl,4 -2i @10,7 e @6e,2 @96,4 @6o,4 n \
@gw,5 @10,6 @e9,5 @6j,6 8 9 @2c,4 @7v,2 @7k,6 b @1c,4 @b,4 -ljtqt q @2c,4 @1c,5 -a @5,2 @2n,5 q @b,5 9 o @2c,3 -2l @10,1 q @10,4 @2n,5 @6,2 @1b,6 @2n,8 \
@10,2 q @2n,8 @b,3 g m 8 n @fv,2 -3d @2,1 f @5,2 h @g0,2 n @g0,6 @7a,2 @8,2 -7 @e,2 8 o @l,2 -f @gq,4 i @5,2 @i,3 -i @6,2 @5,2 @b,3 m 8 @g4,2 -2r @g4,2 \
@g9,3 @74,1 o @b,3 b @6,1 p @5,2 7 @5,2 6 m j 9 n k @30,2 -5s @5s,7 @b,3 @cm,5 -9 @3l,2 n @dx,5 @5s,6 @b,3 @6,2 @4r,7 n @dm,3 -2k @4g,4 @10,3 @dx,4 @4m,2 \
@52,5 n @dx,5 @4g,6 @dx,7 -lju53 @5,3 j 9 o @2c,3 -2j @11,7 @2n,4 @b,6 q @g9,4 @2n,2 @2c,5 q k @17,4 q @5,2 @b,3 9 o @2c,3 -2n @10,7 @2n,8 -b @5,1 r o l \
@v,2 @1b,4 @10,4 @b,3 @1b,6 -ljujd q g m j n @ey,3 -3e @ey,7 @f9,5 @ex,6 n @ey,3 -16 @f9,c @b,6 j o k @7h,1 -14 @8e,4 q @8,2 -8 @82,3 @r,3 -i @c,2 @12,a \
@b,5 q m j @7y,2 -3i @89,2 i n @fo,4 @8,1 -9 @e,3 @8h,5 @8s,2 p p 4 5 q 7 8 a -hyo9x -7o @2,1 x @5,2 -1 @5,2 8 f @4,1 1 @2,1 y @5,2 @b,3 7 8 r -hyp2f -2f \
-g63c9 n @5,2 a -hypgp n @b,3 c @6,2 @b,5 q 7 j @16,2 -2w @1b,3 l @11,3 h @5,2 g @5,2 j @1c,2 -g @1h,6 y 7 j @1h,3 @16,7 @b,3 @1h,7 o 5 q m 8 n @u,1 -2u \
@w,2 @5,2 -2 @5,2 8 o @4,1 2 @2,1 z @5,2 -2 -jraed z m @2i,3 -2h @w,2 @11,5 8 -hyp2h c @2,1 y q m j @10,2 -2e @u,2 n @s,1 @u,3 j o @4,1 1 @2,1 10 @5,2 \
@15,4 @26,3 @15,7 p @2h,5 p r -jrb6v 9 @5,1 q 4 5 s 7 8 -g63ql -81 @2,1 x 8 -hypv1 10 @2,1 x 7 8 -g64j5 -1l @2,1 x @5,2 11 @2,1 y s 7 j a @m,1 -2a @2,1 y \
a @m,1 0 @2,1 y j @3,1 1 @5,2 7 j @m,1 -1m @2,1 z @5,2 10 -hyqnl z 5 s m @1c,2 -27 @j,2 @5,2 12 @5,2 m @1c,2 -1n @o,2 @l,1 12 s m @13,2 -1g @18,4 @k,2 z \
m j @g,1 -1m @13,2 @2,1 13 3 4 t 6 7 u 9 a v @la,2 -dd @ug,7 @b,3 @x3,4 @go,4 a v @nx,a @b,3 @t5,8 9 a w c x @mm,2 @2,1 f @y,1 9 @8,3 -9 @16,1 g @8,2 w c \
y @1d,2 @2,1 @h,4 @8,4 g @e8,1 @z,3 @us,a @b,3 @1n,8 u 9 f v @2j,2 @pl,2 @2o,6 @b,3 @id,3 @5,5 f @2z,5 @11,6 @2z,c f w @i6,4 p c z @2n,4 @8,1 a @e,3 \
@h4,3 @5,5 f @2f,3 @1e,8 w @jg,5 @5,5 g 7 u a v @et,2 -3c @gy,7 @b,3 @wv,8 a w @xi,3 @vw,7 @b,3 @g2,3 @5,5 u f @10,3 @wv,8 @1b,5 @b,6 f @10,3 @n,8 @1b,5 \
@hi,6 7 u i a @gp,1 -3f @2,1 w @xa,5 @b,3 @x9,2 x a @he,2 @x1,2 u @xd,3 -p @xl,2 f @c,4 @b,3 -q @b,7 6 7 10 9 a 11 c x @4y,1 -6n @7q,2 12 -jr7mc 9 -jr7th \
c @b,3 -l @5m,2 12 -ljtqs a @b,2 11 @8d,3 -m @n,3 @c,1 9 -ljtxx d @b,b a 11 @5w,2 -10 @61,7 @b,3 @61,8 9 a 13 @1o,3 -2i @1o,5 @11,1 @1z,a @b,2 13 @1o,5 \
@c,5 @1z,d 13 d x @1p,1 -z @2,1 f @1m,1 9 @8,3 -8 @1u,1 g @8,2 13 @pa,5 d y @26,2 @e,4 10 9 f 11 @9j,3 -2l @by,3 a @8,3 -a @8,4 11 c 14 @9,6 @8,8 f 11 \
@qv,4 @3l,5 q @b,3 @1r,4 @qv,4 9 f 13 @1n,6 @39,6 @b,2 -n @b,7 13 @1l,3 @c,3 @1t,b @39,3 -n @1d,2 @1t,3 @5,1 p @b,3 @6,2 @so,7 7 10 a 11 @so,4 @9s,3 \
@bf,3 @b,3 @af,8 a 13 @af,7 @h,3 @b,3 @bq,7 q 10 f @10,3 -17 @as,7 @b,3 @b3,7 q f @10,3 @tz,7 q @1b,5 q h -ljuxn -a @5,2 7 10 @bf,3 -3h @bf,4 -8 @2,1 \
@bq,9 @b,3 10 @bq,5 x @bf,2 @c,2 @bq,4 @b,8 t 6 m u 9 n @i7,3 -6s @155,7 @b,3 @h4,8 n @ii,5 @y2,6 v @zd,b n @i4,3 -2m @10,7 @if,b n @i4,3 @1b,6 @6e,2 \
@if,4 @6p,6 r u 9 o @2c,3 @1c,5 @10e,3 @2n,5 r @b,5 o @2c,3 @81,5 @1c,3 @2n,4 @17,2 @5,2 -b @5,2 9 o @2c,3 -2p @10,7 @2n,5 @1b,7 @2n,4 @10,7 @2n,b g m u \
n @jg,3 -3g @7e,7 @b,3 @j4,8 n @jg,3 @81,8 @jr,a q u @m2,4 @o,2 @d,3 @8e,2 r @1b,7 @8p,1 @5,3 o @10,3 -18 @c,7 w @6,4 r @9c,4 r m u @124,3 -3k @2,1 z \
@k3,2 @8,3 8 @1i8,3 -9 u @127,2 @9e,2 q i o @e,3 @m,3 6 m 10 9 n 11 @4i,2 -61 @7a,7 @b,3 @7l,9 @fs,3 -m @69,7 @b,3 @4y,8 9 n 13 c 15 @w,1 -2o @fg,5 @8,2 \
@fg,4 b 13 @6a,5 c 16 @6,2 @2,1 h @m,2 n @fu,5 @6i,3 @1k,3 @fu,a r 10 9 o @2l,3 @7u,8 @2w,5 @b,5 s o @iz,4 @7u,7 @iz,4 @6,1 s @95,7 @2f,3 -2q @1b,7 @b,3 \
@1b,4 -ncfgz @1b,4 @2n,a r @m1,4 @1m,6 s g m 10 n @gv,3 -3h @7u,6 q 11 @77,a n 13 @7,2 @7u,8 @b,3 @n,6 -ljvbx r 10 @jh,3 @o,3 @d,6 @1b,4 @6,2 @b,5 o \
@10,3 -19 @c,6 s @b,3 @i,3 @b,5 m 10 @8x,3 -3l @8x,2 n @t9,3 z @b,3 @tk,3 @b,2 @hu,2 z 10 @96,3 @c,2 @96,2 -8 @8,3 7 -ljvq7 10 -ljw4h -8 p 4 t q @y3,4 \
-hyo9x -7w @1a8,2 @5,2 h @1af,2 a w @4,1 -h @8,2 @5,2 @b,2 h u f @i,2 @c,3 @n,3 -jraed h f @n,3 @6,2 w @3,2 @2,2 7 u @188,2 -2w @1ap,7 @b,3 b @18u,7 \
@lp,3 a 11 @11,1 -30 17 -hyo9v h -hyoo5 p 11 @12,1 -8 @14,2 a 13 17 -jraeb -h @c,2 @5,2 -8 @5,2 13 @h,2 @8,2 h -jrasl @o0,4 @a,1 -17 @r,2 @5,2 i @2b,3 \
@l,2 -i @8,2 @5,2 @2b,2 i 7 10 @1v,2 -2y @20,4 @25,3 10 @1ap,2 @26,3 @5,3 -jrbl5 q t q m u @1c1,2 -32 @1bq,2 @5,2 -1 @5,2 u @1c6,7 @b,3 m @3c,3 -2i @11,5 \
@5,2 u @6,2 @1c6,2 q @5,2 9 @1c,1 r q @9i,4 @u,1 -38 @2l,3 i n @2g,2 @14,2 @8,3 @1c,3 0 @2,1 11 @1h,4 10 m @2i,3 -2j @2d,2 @2i,5 @b,3 b @1c,2 @1h,5 4 t s \
7 u @1cv,2 -89 @1bi,2 @5,2 -1 @5,2 u f @1d1,3 z @5,2 @1db,2 10 7 u -g64j5 -2m @1by,2 u @3,1 @1d6,2 10 s @65,3 @h,1 -2d @z,4 @t,3 10 @u,5 @z,6 @s,2 -2m 18 \
-hyqnj 10 -hyr1t o @8,2 c @2,1 11 t s m u @k,1 -2e @m,2 @5,2 @1do,2 10 m @1l,2 -1n @1l,2 @5,2 13 @1q,3 m @1g5,2 -2i n @1ga,3 11 10 -jrbzh 1 @2,1 11 m \
@19,2 -1o @1ew,2 @5,2 @q,2 12 2 3 19 5 6 1a 8 9 1b @1zh,3 -ew @1se,7 @1zs,4 @qp,6 q 1b @1zs,5 @1se,6 @1zs,7 @fy,2 @5,1 r 9 1b @1zh,3 -2o @10,7 @1zs,5 \
@s0,6 1b e @1se,a @b,3 @1se,8 8 9 1c @2c,3 @1wd,2 @11,6 @b,3 @1e1,2 @iw,5 q 1c b @1c,4 @ia,4 @5,2 b -lju55 -9 @2,1 g 9 1c @26,3 -1z @15,7 @b,3 @15,7 r 1c \
@2h,4 @l1,7 e @15,4 g 1a 8 1b @218,2 -2p @223,4 j @1tb,2 1b @218,2 -j @22b,2 @21d,5 8 1c @i,2 -e @2in,3 j 1c @f,2 -3 @k,3 -ljuxp i @2,1 h 1a @21m,3 -2t \
@21m,6 q @b,3 c @r4,3 @b,4 6 1a j 9 1b @1yz,3 -65 @qq,7 @1za,8 @5l,4 @1yz,3 @49,6 @34,2 @1za,4 @xa,8 1b @1yz,3 @o5,8 @b,3 @xa,8 1b @1za,4 @10,7 @1za,4 \
@b,7 j 9 1c @2c,3 @20m,2 @11,6 @2n,5 @b,3 -c @ph,2 1c @2n,4 @11,7 k @5r,3 h 9 1c @26,3 -21 @2h,c s @15,6 @2h,5 @rm,6 @2h,5 @b,3 -c @qm,3 1a j 1b @208,2 \
-3i @6f,2 @5,2 @6r,2 h 1b l @72,2 @6d,2 l @6i,4 j 1c k @5,1 -f @2,1 g @5,2 j @c,2 1c @i,2 @n,8 1a @20a,3 -2u @6u,6 r @20l,5 r i @os,1 @b,3 5 6 1d 8 9 1e \
@b4,3 -62 @48,6 @bf,4 @cr,2 @4j,6 1e @b4,2 -n @9z,2 @5,2 j @b9,3 1e @ay,3 -22 @4d,7 @b9,5 @4d,6 1e @ay,2 @z,3 @5,2 @z,3 8 9 1f @1o,3 -1x @p,7 b -ljtcl -9 \
@vw,2 @1qe,2 t 1f @1w,5 @w,2 9 1f @1i,3 -1o @g,2 @l,2 -d @5,2 e -ncfh1 -a @2,1 g 1f @1i,2 6 @q,3 k g 1d 8 1e @4f,1 -2c @2,1 10 @5,2 -3 @5,2 8 1f @4,1 3 \
@6,2 @5,2 @b,2 11 1d @br,3 -2g @4h,1 s @4m,2 6 @4m,2 8 -ljvq9 d @2,1 y 6 1d j 9 1e @2dt,4 @2r,7 @99,5 s @29,2 @3r,4 @8y,2 @2u,3 @5,2 @3r,2 h 9 1e @8s,3 \
-24 @2x,4 @o,3 l @6,2 @93,4 @b,3 t 1e l @z,4 @5,2 @z,3 @3x,3 k @k,2 -20 @10,7 k @3x,3 h 1f @1o,2 @3x,5 9 1f @1f,3 -1p -ncfv9 @4n,4 @5,2 l @4n,5 @1f,2 7 \
@1f,2 -ncg9l j g 1d j @4n,9 11 j @4i,2 2 @6,2 @4n,6 j @4i,2 -2f @99,5 @y1,1 s j @4l,1 c @2,1 z p 19 5 q @ii,3 @rw,1 -7g @ry,2 @5,2 @25q,2 10 8 1c @4,1 2 \
@se,2 @5,2 -3 @5,2 1a @26v,2 -2k -jrb6x y 8 @3,1 14 @5,2 q @cf,3 @h,1 -2k @z,6 11 j @z,9 12 1a j @s,1 @z,3 @5,2 @z,2 z 5 q 1d 8 @h,1 -2b @2,1 y @5,2 15 \
@vi,2 1d @1i,2 -1k @j,2 @2,1 16 q 1d j @d,1 -1r @f,2 j -ljwit 16 @2,1 z 1d @13,2 @k,2 10 @2,1 17 19 5 s 1a @267,2 -6v @t1,2 @2,1 14 1a @r3,1 -p @2,1 25 s \
1a @261,2 -1l @e,2 @rp,1 15 @e,2 -o @2,1 26 5 s 1d @a,1 -1c @2,1 27 1d @q,3 2a @b,3 -1s @2,1 29 @b,3 -jrcs1 2b 3 19 t 6 1a u 9 1b @1i8,3 -f4 @d4,7 @1ij,a \
s 1b @1ij,5 @im,6 @1ij,c 1b @1i8,3 -2r @1ij,c @az,6 1b @1ij,5 @is,6 @b,3 @1ap,7 s u 9 1c @2c,3 @ml,7 s v @1al,4 @ac,6 1c @2n,5 @jt,6 @2n,5 @b,5 t 9 1c w \
@v,2 -2v @d0,7 @b,3 @cc,6 @ax,2 1c @2n,a s @2n,b g 1a u 1b v @aq,1 -3k @kc,2 @5,2 @kh,3 1b w @4,1 -i @6,2 @5,2 @b,3 u 1c @i,2 -g @7,2 @le,2 1c @f,2 -2 \
@8,4 1a @1j7,3 -2e @ky,6 s u @6,2 a @bv,2 @gn,3 @5,1 @75,3 10 9 1b @1g8,3 -6g @2w,4 @1gj,5 @fj,8 s @n,2 @37,a @1gj,a s 9 1b 13 @v,2 -2u @gj,7 @b,3 -b \
@4d,1 @4i,6 @n,2 @1b,a @b,3 @6,2 t @5t,5 10 9 1c @2c,3 -2t @5j,7 @b,3 @1c,2 @gr,6 @n,2 @1c,4 @11,6 @2n,5 @b,6 9 1c @2c,3 -2x @2c,7 @2n,5 @8g,4 @1b,3 \
@2n,5 t d -ncg9j @10,3 13 @i4,1 -a @2,1 h g 1a 10 1b 11 @60,1 -2s @64,2 @5,2 @6z,4 13 @6z,4 @5,2 @b,2 i 10 1c @i,2 -h @9,3 j 1c @f,2 @6z,2 @h,3 1a 10 \
@6j,2 -2e @6j,1 @6z,3 8 @6t,2 @b,3 @6z,5 @iz,2 t t 6 1d u 9 1e @b7,3 @70,5 @2r,3 @bi,4 @32,7 1e v @mj,3 h @5,2 i @ni,4 @av,3 -25 @o,7 @b,3 @z,2 u @5c,5 \
1e w @z,4 w @lz,2 @3v,2 u 9 1f @1o,3 -22 @p,2 @mk,1 -d v @3,1 j @mp,3 @j,1 7 @2,1 11 9 1f w @a,1 -1r @nr,2 @5,2 @h,2 h @h,5 g 1d u @my,2 -2d @mn,2 @n3,5 \
u @rq,4 @n3,5 12 1d @b3,3 -2h @3z,2 @44,5 u @n1,1 b @2,1 10 6 1d 10 9 1e @8a,3 -62 @2y,6 u @b,3 @3f,2 @b,6 @n,2 @20,1 -n @34,2 @5,2 @39,3 9 1e @7y,3 -26 \
@o,7 @b,3 @z,7 v @n,2 @s,1 -o @2,1 i @y,2 10 9 1f 11 @3e,1 -1n @3g,2 @5,2 @3l,5 8 @42,4 13 @a,1 -1s @c,2 @5,2 @h,7 12 g 1d @r0,3 -2e @42,4 @88,2 12 @vn,3 \
2 -nch25 12 1f @3,1 -3 @2,1 13 @n,2 @3x,2 -2i @3x,1 @3w,2 6 10 @3,1 15 @2,1 11 p 19 t q @h3,3 @oi,1 -7o @q3,4 @1j5,2 11 u @py,2 @1kx,2 12 @5,2 @qe,2 12 \
1a u @or,1 -2l @pf,2 @5,2 @q3,2 10 q @b3,3 @h,1 -2n @u,2 @z,5 10 @pm,1 2 @2,1 10 @h,2 @po,3 @b,2 @t,3 11 t q 1d u @h,1 -2i @j,2 @5,2 @qc,2 10 1d @n,2 \
-ljxbd 27 q 1d @10,2 -1t @2,1 12 @2,1 15 1d @c,1 -j @2,1 29 19 t s 1a u @pi,1 -73 @1hw,2 @q9,5 @pm,1 27 s 1a @1ia,2 -1n @e,3 16 1a @c,1 @e,2 29 t @qc,3 \
-1h @2,1 2b 1d @a,1 @qc,2 2d @b,3 -1u @2,1 2c @b,2 @n,2 2e 1 1g 3 4 1h 6 7 1i 9 a 1j @2lc,3 -n2 @2l0,8 x 1k @2l1,3 8 @2,1 7 @e,5 1j @2lf,3 @2i6,5 @2np,b \
@n,3 a 1j d x @ge,1 -10 @2l4,4 @8,3 @2lc,3 1l -ljujc a -jr8m1 c 1j @2lo,3 -m @c,2 @gv,1 a @8,3 -a @2,1 h @8,1 9 9 a 1m c x 1n @1iq,2 @26,2 @5,2 @29,2 8 \
@1m,2 1 @2n,4 1o @2n,4 @5,2 @h,5 2 @h,2 1m c y @u,2 -o @f,6 @2oj,5 @w,7 7 @2,1 9 @w,5 a 1m @2z,6 @2r,2 9 @2r,1 d @b,3 -l @b,5 -ljuqh d 1m @2u,3 -n @32,7 \
@3m,6 @k,2 1i 9 f 1j @2n3,3 -31 @2ne,a @2qy,5 b @5k,4 @2n6,2 @2t,2 @n,5 e @b,5 h @y,5 f 1j @lx,2 -10 @2nk,6 q @b,3 @1np,3 @5,4 r 9 f 1m @1o,3 -2n @2pd,f \
@1z,3 1m @1z,g @n,6 f 1m d z @4k,3 @6r,2 a @8,3 @6z,2 @45,2 b 1m @y0,5 @25,5 g 7 1i a 1j @2gd,4 @2g2,6 @b,3 @2p2,5 @2pd,3 a 1m @2pp,a 1m @27e,5 @5,5 1i f \
@10,3 @27w,8 1j @28e,5 @5,5 f @10,3 @2qc,4 @27p,3 q @b,3 @278,7 r 7 1i @2pe,3 -3i @2pp,9 1m @2pq,3 h @2,1 g @e,4 y 1i @317,a z @b,5 z @b,5 6 7 1p 9 a 1q \
c x 1r @5b,1 -6w @a2,2 @5,2 @a2,2 @ay,6 c x 1s @8g,2 1t -ljtci 8 -ljtjn d @8,2 -5 @k,7 1q c y @x,2 @bi,3 @5,2 @c0,8 c y @12,3 @c,2 @5,2 @bl,9 1q @bl,8 \
@aq,3 @b,3 @eb,3 @b,5 1q @bd,3 -o @7o,2 @n,6 @bw,4 @b,6 9 a 1u c x 1v @2v,2 -2z @2v,2 @5,2 -5 @5,2 1v @1z,1 -6 @8,2 9 @8,2 @24,2 -b @3n,4 1w @d,2 -n @q,6 \
e @b,3 -6 @b,7 @t,2 -c @a9,2 1u c y @19,2 -p @3f,2 @5,2 @3w,5 3 @3w,4 1w @bf,2 @4y,4 e @8,2 -6 @4g,6 e a 1u @3z,m 1u @3z,5 @c,3 b @3z,d 1p 9 f 1q c z \
@67,2 -33 @hu,8 e c z @64,2 @6q,2 9 @69,a 1q @dm,b @33l,4 @th,1 @dx,7 1q @dx,5 @hu,4 @8,2 @hu,3 @dx,2 1q @dx,6 14 @eb,6 9 f 1u c z @4s,2 -2p @4x,d z \
@4x,3 @c,2 1w @1v,1 8 @2,2 @h,5 1u c 14 @a,1 -p @29,4 c @2k,4 @o,2 -o @2,1 9 @2,1 7 12 -ncfv8 @e,3 f 1u @2n,7 b @gk,8 1u @2i,3 -b @h1,5 @2q,4 @8,2 b g 7 \
1p a 1q h x @2nz,2 @ef,1 @3xt,2 a h x @ew,2 @8,4 1q @34i,5 @f9,5 a 1u @l,3 -16 @2,1 h @a,1 9 @t,5 @8,2 @h,3 @6,1 -b @fr,4 @t,3 1p f @16,3 @2nn,7 r @1h,4 \
@b,7 f @10,3 -17 @c,7 @b,3 @n,7 s 7 1p i a 1q @2ob,3 i @5,2 g @5,2 @gu,2 -q @36a,3 a 1u @36b,3 i @5,2 g @z1,1 @h,5 z 1p i f @a,1 -s @2,1 @h0,3 @2oy,3 \
@b,3 -q @2,1 @hm,3 -7 @zr,1 z 1h 6 m 1i 9 n 1j @2wo,3 -77 @2wo,4 @2ww,7 @vp,3 @2wr,2 @9,4 b @2wz,9 @oy,3 @2yj,7 r @p9,5 @n4,6 9 n 1m @1f,3 -2q @ap,6 e \
@b,3 @b0,8 1m @1l,3 @8g,2 @1t,5 @191,2 @2,1 @1t,2 b n @om,3 @2w5,8 @b,3 @2w5,8 1i 9 o 1j @15m,2 -2s @1i9,6 s @b,3 @307,4 @1h3,4 o @2u,3 @1gy,8 @b,3 @6,3 \
@5,5 9 o 1m @1b,4 @10,6 @b,3 @1i9,5 @1b,4 @2n,5 @10,6 @rk,5 @1gx,3 @2ys,5 1i n @py,3 -3j @8k,7 @q9,4 @b,7 n @py,3 -18 @8w,7 @b,3 @ai,2 s @n,5 1i o @10,3 \
@ai,2 @d,6 @1b,5 @b,5 @2o,3 @7,2 -1a @c,4 @15,2 t @1b,a s m 1i @2yh,3 -3n @9j,2 @2yh,5 i n @9,1 -r @b,6 10 1i i o @a6,3 @2yk,3 @1i0,5 6 m 1p 9 n 1q @7y,3 \
-6c @7e,2 @iy,6 15 @gd,3 @gp,6 1q @81,3 @h1,2 h @5e,1 @89,6 g @8,1 c n @iy,3 @89,7 s @j9,7 @b,4 9 n 1u @1i,3 -2s @1i,3 @ht,4 @1t,7 @b,2 -ncg2d @oq,3 \
@1l,2 -q @1l,4 @1t,9 1u @7f,7 @1i,3 @b,3 @1vn,3 @1nc,2 @7k,3 1p 9 o 1q @1vi,3 @8g,7 @b,3 @8r,9 @2u,3 @d7,2 @11,5 @35,3 @17,4 @1oo,5 9 o 1u @1b,4 @1ln,6 \
@b,3 @6,3 @5,5 o 1u @v,2 @1po,5 @15,3 @b,3 @16,3 @5,3 -ncgnt u g m 1p n @iy,3 -3l @9f,7 @b,3 @84,8 n @iy,3 @9e,7 s @kk,5 @92,6 1p o @10,3 -1b @o,7 @1b,5 \
t @5,5 o @10,3 @a2,5 @1b,8 @n,5 u m 1p @9r,3 -3p @9r,3 @9g,2 @2,1 10 @b,3 @9q,3 @b,5 1p @9u,2 -s @1ro,4 @9z,2 t p 4 1h q @15c,4 @35y,2 -84 -jrasl @36b,4 \
@5,2 @b,3 @6,3 @5,4 q a 1m @7,2 -16 @c,7 @b,3 -9 @6,2 @s,5 @15c,3 -jraed -18 @343,2 @5,2 @36q,3 f 1m @4,1 -h @37m,4 r @8,2 -9 @e,2 7 1i r a -hyp2f -2z \
-jrb6v z -hypgp -a r a @34f,2 @8,2 -jrbl5 -a 1i @34n,5 @5,5 q @ri,4 @18,2 -34 @1y,6 q @b,3 -a @b,6 r a 1u @7,2 -17 @n,7 @b,3 @n,2 r @31,4 r @r6,3 @8,2 \
-1a @d,7 1q @2o,4 f @u,3 -i @h,4 @1h,3 1u @f,1 -a @35,3 1p @2x,3 -30 @2,1 10 @2x,2 @8,3 b @35,3 -9 1p @30,2 8 @37m,4 @35,2 r 1h q @ju,4 @11,1 -39 @4o,4 n \
@4g,2 @38w,2 i @5,2 @397,3 1i @392,2 @3c0,2 @397,3 0 -ljwit 11 m @4f,3 -2k @4f,6 r @b,3 @397,5 @b,2 s q @bc,4 @w,1 -3d @2,1 j @5,2 @3ar,4 @2y,2 @1c,2 \
@2fx,2 i 1p o @4,1 -1 @1pd,2 @5,2 @1k,4 @2u,3 -2l @14,2 @19,5 @b,3 @3am,2 t @b,4 t 4 1h s @98,3 -hypv1 -8l @382,2 @39s,4 10 1i @39n,2 @3ax,2 11 @5,2 0 \
@1q1,2 7 1i @39q,2 -2o -hyr1t p @5,2 c @5,2 1i @39v,4 @w0,3 @10,2 -2f @15,3 @395,3 10 1p f @4,1 -1 @2,1 12 @5,2 @15,2 12 7 1p @10,2 -2p @15,4 d @5,1 q 1p \
@13,1 a -jrcs1 13 1h @mo,3 @3ab,2 -2k @q,2 n @10,4 1i @1b,3 12 m @1u,2 -1p @3ad,2 @r,2 s m 1p @d,1 -1k @2,1 13 @5,2 12 @2,1 14 m 1p @g,1 -1q @2,1 14 @k,2 \
3 4 1x 6 7 1y 9 a 1z c x 20 1t -ll7wy -ek @19r,3 @5,1 @1as,3 @b,3 @6,3 @5,5 12 x @1aw,2 @2,1 g @lq,1 -2 c x 21 @g,2 -n -ll843 @l,4 @5,2 @b,3 -6 @6,1 e \
@b,5 @w,8 1z c y @1i,3 -p @1t,8 -ll7wz -5 @2,1 @1an,6 c y @19,3 -o @1b5,2 @1k,9 @b,2 @s,2 @q,5 a 1z d x 20 @15u,3 8 @2,2 @1ai,4 e d x 21 @1au,3 9 @5,2 7 \
@5,2 @h,2 2 @1az,2 1z @1bb,3 -p @1bb,6 e @1rh,6 @1bx,5 9 a 22 c x 23 @22,2 -31 @3x,7 @b,3 @3x,a -ll8b8 -b @2,1 g -ll8id @4t,3 24 @4t,9 e @b,3 -7 @w,6 e \
@w,6 x @x,1 -3 @2,1 g 22 c y @1l,3 -16 @p,7 @b,3 @10,9 @z,2 @1g9,4 @1i,3 -o @i,7 @b,3 @2p,2 @24,6 @t,3 @1n,1 e a 22 d x 23 @3x,1 -11 @4m,2 @5,2 @58,5 \
@4r,3 d x 24 @1gp,3 8 @5,2 @h,2 @58,6 22 @58,5 @4x,5 e d y @o,2 @1h6,2 9 @17,4 @e,3 1y 9 f 1z c z 20 @rr,1 -37 @1du,2 @5,2 @1dz,7 e c z 21 @vh,3 8 @5,2 \
@h,4 @vm,1 @h,3 1z c 14 @u,2 @vn,2 @1e5,7 e c 14 @r,2 @xu,2 @e,6 @wf,2 f 1z @1eb,3 @3k,2 @7u,7 @b,2 @7u,7 e 1z @1eh,3 -q @1eh,4 @1ep,8 9 f 22 c z 23 \
@1i,1 -2r @2d,2 @5,2 @2i,6 @1p,2 c z 24 @2z,4 @5,2 @h,2",
  "9 @h,5 22 c 14 @u,2 -r @2l,3 @w,3 b @w,3 14 @r,2 @2z,4 @e,3 @2z,4 22 @2z,8 @1mf,4 @b,2 @1qp,5 @2z,3 22 @2z,4 @wk,1 @2z,5 @6,1 -a @8,4 g 7 1y a 1z \
@1gn,3 -3i @1hg,2 @1gn,2 @1gv,8 1z @1gv,9 r a 22 @l,3 -17 @l,4 @t,5 @11,2 b 22 h y @7,1 -c @h,3 b @8,3 -a @8,4 1y f @1c,3 @xa,2 @1c,6 @1n,5 @wy,6 f 22 \
@yl,a @b,3 @n,8 7 1y i a 1z @wk,1 -3m @1h8,2 @5,2 @1hd,4 1z @1he,3 i @wx,1 h i a 22 @d,1 -p @f,2 @5,2 @k,4 22 @i,1 -p @i,1 @k,2 g 1y @1hp,3 -t @1i0,3 @a,1 \
@1hp,3 @1i0,5 @b,6 6 7 25 9 a 26 c x 27 @d7,2 -77 @dc,7 @b,3 @dn,9 @fg,9 h c x 28 @j,2 -14 @o,7 @b,3 @hb,5 @5,3 @z,8 -2 @gf,2 26 c y @1o,3 @gf,2 @1z,b \
@10,7 @fm,4 c y @1i,3 @gf,8 @b,3 @h8,b @gf,3 26 d x 27 @9w,2 -ll8pj 9 @5,2 7 @5,2 @fy,4 e d x 28 @a,1 -n @2,1 8 @5,2 8 @h,7 26 d y @u,2 -q @d,2 @2,1 7 \
@f,2 c @1xc,4 @w,5 @2,2 @b0,5 9 a 29 c x 2a @29,2 -34 @2e,7 @b,3 @kx,i h c x 2b 1t -lmmhe -15 @o,3 @5,1 @o,3 @b,2 @4h,5 @b,1 @5h,8 h @z,5 29 c y @1o,3 -18 \
@1z,a @5h,f @1i,3 @5h,4 @1t,7 @2s,4 @b,4 @5h,6 29 d x 2a @40,1 @5h,3 @5,2 @50,4 -ll93s @5h,5 2b @a,1 -o @c,2 @5,2 @h,6 -ll9ax e 29 d y @u,2 -r @5h,3 8 \
@f,2 @lz,5 @w,5 @e,6 f 25 9 f 26 c z 27 @hj,1 -3b @hn,2 @5,2 7 @ij,7 c z 28 @i4,4 @5,2 @j0,8 26 c 14 @u,2 @j0,4 @ll,5 f c 14 @r,2 @md,4 @j0,7 26 d z @i3,1 \
-11 @i5,2 @ol,6 @b,2 -o @b,7 26 @is,3 @j0,3 -ncgnt @j0,7 @8,2 9 f 29 c z 2a @384,2 @1m,2 @5,2 @2z,7 f c z 2b @23,2 -ndu1f 9 @5,2 @2z,8 29 @23e,3 @2y,2 \
@1kw,3 d @lw,4 @23p,5 @b,4 f 29 @2t,7 -ncgns @51,3 @b,3 -p @b,5 -ncgux @n,3 @2l,2 -r @2l,3 c @1it,3 @5,1 t g 7 25 a 26 @kp,3 -3l @kg,5 @8,2 @kg,5 26 @kx,g \
a 29 @r,3 -18 @a,2 2c -ljvbw b -ljvj1 e @b,3 -n @b,6 d 29 @x,3 -q @2,1 i @15,a 25 f 26 @kz,2 -1d @l4,6 t @b,3 -c @b,7 f 29 @m2,9 t @b,3 @n,2 t h -nch23 \
@1jh,3 7 25 i a 26 @kl,1 -3o @ld,2 @5,2 h @li,3 26 @kr,1 -q @2,1 j @li,2 i a 29 @m2,4 @5,2 @k,4 29 @k,5 h 25 @lr,3 -u @lr,6 10 @b,3 @1uj,2 10 @b,5 1x 6 m \
1y 9 n 1z @1s2,3 -7m @1s2,7 @b,3 @76,5 @b,3 1z @1sd,5 @1u6,8 @8,2 c n 1z @1pq,4 @1r1,3 @1sd,3 @b,3 @1pq,5 @78,2 s 9 n 22 @1i,3 -2u @1vz,3 @1t,7 @1h,3 \
@c6,5 22 @1l,3 -s @1l,4 @1t,9 22 @1rj,8 @8q,2 @b,3 -d @6,2 @b,5 1y 9 o 1z @1sf,2 -2y @1sk,4 @3fb,3 @b,3 @3ag,3 @1sv,6 @35,4 @11,7 @35,4 @1sq,2 @5,5 9 o 22 \
@1b,4 @10,6 @b,3 @1b,7 u o @2n,4 @10,7 @2n,5 @b,6 g m 1y n @va,3 -3n @1sk,7 @b,3 @8w,4 @b,4 n @va,3 @1sv,2 @c,3 @vl,6 @n,2 u @n,5 1y o @10,3 -1c @1b,c u \
@a7,4 @2o,3 @n,4 @c,5 t 22 @6,2 @n,3 -nch25 -b m 1y @1ts,3 -2x @1ts,7 @245,5 @b,5 11 1y @1ty,2 -u @3hn,4 @1u3,2 u 6 m 25 9 n 26 @7s,3 -6n @83,a @h2,8 26 \
@83,7 d @8,3 -c @8,4 n 26 @6r,a @b,3 @5g,8 9 n 29 @1i,3 -2x @16,5 @8,2 @16,5 29 @1f,3 -e @h,5 @70,4 n 29 @1k,9 u @b,3 @9n,7 u 25 9 o 26 @w,2 -32 @81,7 \
@b,3 @8c,9 @2w,5 @2l,5 v @b,3 -e @6,2 @9n,7 29 @v,2 -30 @10,6 v @b,3 -e @b,3 -p51lf @b,3 o @2n,5 @1b,6 @b,3 @1b,7 v g m 25 n @iv,3 -3p @i8,6 u 26 @6,2 -d \
@8c,7 n 29 @7,2 @15v,2 @n,6 @b,3 @n,2 v @8h,3 -nchgd v 25 o @10,3 -1f @10,5 @d,1 u 26 @8v,1 -d @2,1 j o @u,3 -h @c,2 @h,5 29 @h,4 m 25 @93,3 -2y @2cw,3 -7 \
@8,3 9 @2,1 11 @8,2 25 i -nchun 5 @6,1 v @5,2 @98,2 v p 4 1x q @1a9,4 @1yi,2 -8f @204,7 @b,3 @1zs,8 a 22 @7,2 -18 @1za,7 @b,3 @n,7 s @19r,3 @8,2 -1c @8,2 \
@10,5 1z @1zy,2 -ljwit j f @u,3 @20f,2 s 17 -ljwir @u,3 22 @f,1 -b @h,2 7 1y @207,3 -31 @20f,9 @8,2 -9 1y @20f,7 @1yz,2 s q @ro,4 @1d,2 -39 @27,3 @1d,4 \
@b,2 @6,1 -b @1o,7 a 29 @7,2 -19 @c,7 @b,3 @n,6 -ljwx1 t @qu,3 @8,2 -1e @d,7 26 @2m,1 -c @2,1 k f @u,3 -i @c,2 @h,5 29 @h,4 7 25 @2x,3 -34 @2,1 11 @35,5 c \
@35,4 25 r -ljxbb @35,2 s @5,2 @35,2 t 1x q @j6,4 @11,1 -3k @48,2 @21p,2 n @4g,2 1 @8,4 1y @21s,5 @5,2 @d,2 12 m @4c,3 -2m @17,7 1y -ljxbd 8 @2,1 14 q \
@au,4 @o,1 -2p @2e,2 @1b,3 @2m,2 @y,2 @8,3 25 @238,4 13 @1b,4 13 m @2i,3 -2o -ljxpl t @1b,3 @5,1 u 25 @1b,3 15 4 1x s @8z,3 -jrbzh -82 @21s,2 @5,2 2 \
@22r,2 1y @21x,4 11 @5,2 @b,2 12 7 1y @21s,2 -2r -hyr1t r 18 -jrcrz @21x,2 r 1y -jrcs1 9 @20o,2 s @6z,3 @n,1 -2j @u,2 @15,4 12 25 @10,2 -2 @21i,2 @5,2 \
@222,2 13 7 25 @10,2 -2s -jrd69 s @15,3 @5,2 25 @15,3 15 1x s m 1y @n,1 -2s @227,2 @5,2 @22c,2 15 m @1o,2 @22c,2 15 @1q,3 m 25 @d,1 -1m @f,2 25 -ljy3x 13 \
@2,1 16 m @13,2 -1r @2,1 16 @m,2 1g 3 19 1h 6 1a 1i 9 1b @2vz,3 -fn @2lx,7 @2wa,4 @2kx,7 @n,2 @2wa,f @2l8,6 9 1b @2vz,3 -2w @4bw,7 @2wa,5 @1b,7 1m @up,7 \
@wc,3 @b,3 @2nj,7 u 1i 9 1c @2c,3 @4d8,2 @11,6 @2n,a u @n,2 @1c,a 1j -ncg9l -b @45a,2 9 1c @26,3 @464,8 @b,3 @473,8 @n,2 @uj,a 1m @13,1 -c @15,2 g 1a 1i \
1b 1j -ljuxp -2u @4dg,2 @5,2 @4dl,3 1b 1m @4ed,4 @5,2 @b,3 1i 1c @i,2 @4ed,6 @f,2 -1 @8,2 @jk,2 1a 1i @s6,2 -2g @49y,7 @b,3 9 @sh,2 @b,4 u 6 1a 1p 9 1b \
@2sq,3 -6s @xk,7 @b,3 @2rq,7 u @n,2 @46,8 @31,2 @b,3 @yv,5 @s9,3 9 1b @2sq,3 @106,5 @10,3 @b,3 @qj,8 @n,2 @tf,a @2t1,4 @4n,7 1p 9 1c @2c,3 @qk,7 u @b,3 \
@4bn,3 @5,5 @n,2 @w,2 -o @q4,2 @5g,1 -d 1q @4cu,5 1c @23,3 -27 @r,6 @2e,6 @12,7 1u @4dt,3 i @5,2 @4cx,3 g 1a 1p 1b 1q @5n,1 -2v @5p,2 @5,2 @6k,4 1u @6k,3 \
i 1u @61,2 @2,1 i 1p 1c @4,1 -i @2,1 11 @5,2 -1 @4cf,2 @z,2 @6e,7 @2ss,3 @b,3 @6e,4 @ps,1 @6e,2 v 1h 6 1d 1i 9 1e @aa,3 -6w @95,7 1j -ncfh1 -c @2,1 i @h,2 \
@4if,3 @2h,3 9 1e @9v,3 -1r @35,4 @uw,2 v 1m @q,3 h @h,2 @4f3,3 @q,3 1i 9 1f @16,2 -1p @16,2 @4fm,2 @4fk,2 q @4g1,4 @u,2 -1t @e,2 -p51lh @e,3 r @4k0,4 1i \
1e @36,1 -2e @3d,2 @5,2 @3d,3 1i @3,1 @4fx,2 10 @h,2 -ljvq9 -1f @4fk,2 1i -nchup 15 @2,1 12 6 1d 1p 9 1e @6m,3 -6d @2f,6 w 1q @4m3,2 @1j,1 i 1e @4hy,5 1e \
1u @4hy,2 @c,2 1u @3,2 @h,4 9 @4hy,2 1p 9 1f @a,1 @h,2 11 @2c,2 s @c,2 @b,3 -1v @b,4 t @4il,4 1p @2i,2 -2f @2i,2 @2n,4 13 1p @3,1 1 @a,2 @h,2 @2g,1 -1g \
@2i,2 @2m,2 p 19 1h q @e0,3 @tv,1 -6v @ol,2 1b @2qs,4 1i @ov,4 @h,2 -jrb6x -1l @2,1 @b,2 @4ha,2 @ne,1 13 q @89,3 @h,1 -2s @o3,2 @t,4 13 1p @t,5 1p @m,1 \
-1l @o,2 @o4,2 1h q 1d @19,2 -1n @4hj,3 17 @4hj,4 2b q 1d @9,1 -1w -ncin9 2a @b,2 -i @2,1 2d 19 1h s 1a @2pa,2 -7d @mg,3 @4hg,3 -n @57g,2 s 1a @9,1 -1q \
@m7,1 2a @b,4 2d 1h @4hg,3 -1n @c,1 2e @4hf,2 s 1d @6,1 j @2,1 2g -ljywh -n 3 19 1x 6 1a 1y 9 1b @1eb,3 -eb @d4,7 @1em,5 @cd,6 @n,2 @13o,a @b,3 @fm,2 \
@13o,3 @5,3 9 1b @1eb,3 -31 @4pw,7 @1em,5 @dd,6 @n,2 @1b,a @b,3 @14z,2 @4uq,2 -d 1y 9 1c @29,3 -29 @y,7 @2k,7 -p51lf @em,4 1z @em,3 j @5,2 @bf,2 @mb,3 22 \
@j,2 @z,4 @o,3 w @b,3 @9w,3 @8p,1 -e @k,2 @9d,3 @ff,5 1y 1b 1z @8h,1 -2d @ez,2 @5,2 @l7,3 1b 22 @f4,3 @8,3 1y @f7,2 0 @fc,4 @5,2 12 @w,2 @4vo,4 @f1,3 \
@14t,3 1y @9e,1 7 @2,1 13 6 1a 25 9 1b @1ah,3 -69 @2y,7 26 @6,5 @5,5 @n,2 @4i,4 @196,6 26 @2k,1 -e @fk,3 1b 29 @p,2 -28 @u,7 @b,3 -e -p51zp w @5,4 x @n,2 \
@k2,4 w @6n,4 w 29 @15,4 25 9 1c @20,3 -2c @4a,2 @v,5 26 @4g,1 -f @fu,2 @h,2 @4i,3 @kw,2 @5b,3 @1l,3 -1s @1l,2 @50,2 29 @eh,3 j 1c -p52e1 a @2,1 12 g 1a \
25 1b @1a5,2 @dv,2 @k3,2 j 1b @4l,4 25 @4r,5 @5,4 13 @q,2 @4r,2 -2i -nci8x @19p,4 @5,1 w 25 @4w,3 14 1x 6 1d 1y 9 1e 1z @1m,1 -6i @g7,6 @fv,4 1e 22 @a,1 \
-1u @24,4 @e,3 @24,2 1y @ga,3 @e,2 12 @9,1 t @8,3 -u @8,3 u g 1d 1y @1z,1 -1d @26,2 @5,2 14 @4yo,3 @6r,2 @g9,2 14 @g9,2 6 1d 25 9 1e @t,1 -5m @hd,2 1e \
@14,2 @2,1 13 @b,3 -1w @16,4 25 @1f,7 v 9 @5,1 -v @5,1 1y g 1d 25 @1d,1 -1e @1h,2 -p536l 14 1d @1c,1 -c @2,1 2b p 19 1x q 1a 1y @fq,1 -75 @go,2 @5,2 13 \
@2,1 14 @b,2 @go,3 @he,2 15 q 1a 25 @d,1 -1r @f,2 @gc,1 @h,2 @c,1 -h @gn,2 1x q 1d @a,1 -1t @2,1 2c @go,4 2f @b,3 -1z @2,1 2e -ncjft -h 19 1x s 1a @fw,1 \
-59 @2,1 2c @gi,2 -m @2,1 2f @b,3 -1t @gh,2 @b,3 @gc,1 2h 1x s @9,1 -1u @6,1 1w @5,2 k @5,1 1z"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block076
