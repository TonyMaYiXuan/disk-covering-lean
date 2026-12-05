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

/-! Deterministic central-range partition subtree with 2221 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block015
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (5 / 16), (117857142857 / 200000000000)], ![(2653 / 3200), (3 / 8), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6855, "1s 0 3wr 4xs 1 b w 2 1x7stch5 36ujjmkg 0 1iz 1z4 1 l 1s 2 y821pkh 1lf9rta8 0 f33 jr4 1 15 3k 1 17 3k 0 fgd jr4 0 v3d 13i8 2 3tnwwrm3 6dp3394w 2 \
7rxy539b cre66i9s 0 uct @9,2 1kanwzl5 2jvmu3nk 0 uq3 13i8 1 29 74 1 2b 74 2 7qekp8kx @i,1 1 2d 74 1 2f 74 1 n 1s 1 19 3k 1 1b 3k 1 2h 74 1 2j 74 1 2l 74 \
1 2n 74 0 805 9vk 0 ftn jr4 0 19b 1kw 2 r83w6l5 19xtf1ts 0 vtx 13i8 0 38l 3y8 0 w77 @6,2 wkh @1u,2 7l0rnr7l @20,2 1tbl 270g 2 7mk53lvz @6,1 2 1j7wiaih \
@23,1 2 ywa6e8n @2x,2 crp fsw 2 1yk92pth @3c,1 2 3wctfiar @2o,1 0 1s7r 270g 0 1sl1 270g 1 4l e8 1 4n e8 0 1syb @9,2 4h e8 1 4j e8 2 rrhlj4h @1o,1 1 4p e8 \
1 4r e8 1 4t e8 1 4v e8 1 4x e8 1 4z e8 1 51 e8 1 53 e8 1 55 e8 1 57 e8 1 59 e8 1 5b e8 0 1 2 3 4 5 6 -gh16d xe @2,1 1c 6 -gfneh -5 7 @3,1 1d @2,1 s @e,3 \
-1s @2,1 1b 6 -gh1yx -4 8 @3,1 1d @2,1 t 4 5 9 7 -i6u5x -29 -i88qd s 7 a @6,1 l @2,1 o a @9,1 3 @2,1 p 9 7 b -i6uyf -1k -i6vcp m @5,2 6 @5,2 @b,3 -1 @6,1 \
n @b,4 n 5 9 8 @s,1 -2i @15,2 8 @10,2 k @10,2 @15,6 8 b -i89iv @15,2 n @5,2 6 -i89x5 n @b,3 -2 a @c,2 @2,1 q @8,2 -k @8,4 p 3 4 c 6 7 -ge9ml -6m -gfo71 s \
7 d @6,1 l @2,1 p d @9,1 4 @2,1 p 6 7 e -geaf3 -1o -geatd l @5,2 7 @5,1 m @b,3 0 @6,2 @b,5 c 6 8 @s,1 -2f @2,1 t 8 @10,2 l @10,2 @15,6 8 @15,6 -gfozj 8 \
-gfpdt m @b,3 -1 @15,3 @b,1 7 @b,1 n 4 c 9 7 f @24,1 -2w g -i5h6l q @2,1 e f h @9,1 -b @15,1 e h @9,1 b -i6vr1 f 7 a g i -i5h6j -i -i5hkt n @5,2 -9 @5,2 \
@b,3 -b @b,7 a h @7,2 -y @c,3 -i6vqz @c,3 @b,3 -c @6,1 o @b,5 9 7 e f @2b,1 -2q -i5hz3 q f @2e,1 -4 -i5idd q @b,3 -j @b,7 7 e a @a,1 -p @c,2 a @a,1 @c,2 \
r @b,3 -k @b,4 -3 h @o,2 @2,1 f c 9 8 f j @31,1 -3o @33,2 j @31,1 b @1v,2 e -i6w59 o f k @c,1 -y @e,2 k @c,2 b @c,1 @2n,3 -8 @5,2 8 a j @8,2 -16 @2p,5 \
@d,2 @b,3 @30,6 @b,2 a @10,3 -z @1c,2 @c,4 o @b,3 -d @b,7 9 8 @3c,3 -2r @3c,4 -3 @3n,4 @64,1 -k -i6wjj @b,6 8 @3c,3 -q @3c,5 j @3c,4 e a @o,1 -z k @r,2 \
@2,1 f a k @d,1 -h @f,2 @5,2 b @5,2 2 3 l 5 6 -gifqt -8y @2,1 1c 6 -gigjd -3 m @cg,1 1c @ci,2 5 6 -gjub9 -1t @2,1 @e,3 -2 n @3,1 1c @2,1 u l 5 9 m f @t,1 \
-2d -i9nat o @5,2 5 @5,2 m a @4,1 -4 @6,2 @5,2 4 @2,1 p 9 m @be,2 -1j @bs,2 @bx,5 @b,3 -3 a @7,1 o @2,1 p @bx,4 @8,3 q 5 9 n @1c,2 -3a @11,2 -ib1v9 4 n \
@19,2 k @8,2 a @9,2 @2,1 p 9 n b -i9o3b @1e,4 @5,1 6 -i9ohl o @6,3 @1e,7 @8,1 -k a @f,1 p @2,2 3 l c 6 m -gh2rh -6p @2,1 t m d @4,1 l @2,1 p @5,2 4 @5,2 \
6 @bq,3 -1o @c1,2 @c6,5 @6,3 -1 @b,5 d @c7,2 @2,1 p c 6 n @v,1 -36 -gihbx u n @13,2 k @18,3 @9,1 5 @2,1 p 6 n e -gh3jz -1o -gh3y9 @5,3 7 @5,2 @6,3 -2 \
@13,4 q @8,2 -j d @f,2 @2,1 q l c 9 m f o @9t,1 -3q @18,1 f @8f,3 a @8k,3 -i8abf @97,3 f p @f,1 -y @h,2 p @c,2 @ac,4 @5,1 -8 -i8app n m a @u,3 -16 @d,4 \
@9e,3 @b,3 @9p,4 @b,4 a @10,3 @ac,4 @c,2 @10,1 o @b,3 @n,6 @b,2 9 m @a1,3 -2r @a1,3 @2w,1 -3 -i6wxt @ac,4 -j @b,7 m @9y,3 -r o @9y,5 o @e,1 -h @2,1 f \
@5,2 b @5,2 @ai,4 p @k,5 p @k,4 @5,2 @k,2 g c 9 n f q @3m,1 -3r @3o,2 q @28,2 a @28,2 @2d,5 f r @45,4 r @h,4 @2z,3 @h,3 n a @u,3 -18 @u,7 @b,3 -d @b,7 a \
@10,3 -z @c,6 p @b,3 -e @b,7 9 n e f @6t,1 -2s -i8b3z @3u,3 -2 @45,4 @74,2 @b,3 @74,1 -3 -i8bi9 r n e a @a,1 -t @3j,2 r @5,1 f a q @p,1 -i @3g,2 @5,2 \
@45,5 @f,1 -z @i,2 q @k,3 r @45,2 @10,1 g @5,2 b @5,1 f 1 2 s 4 5 t 7 u g @ql,1 -a2 @2,1 e g v -jy1pv b -jy245 o @5,2 -a @5,2 u h @ps,1 -z @2,1 e h @h,6 \
-jzgab @h,3 7 w @u,3 -15 @u,7 @b,3 -d @b,7 w @10,3 -z @10,7 h @6,2 @n,4 @b,4 t 7 b u @s6,1 -2m -jy2if p u @qy,1 -2 -jy2wp q @b,3 -l @b,4 -1 @b,1 p 7 b w \
@a,1 -q @c,2 w @a,1 -1 g -jwoc9 q @5,1 e @e,3 -10 h @3,1 q @2,1 e w h @d,1 -g @f,2 @5,2 c @5,2 5 t 8 u j @3g,1 -3q @3i,2 j @22,2 b -jzgol @27,4 @5,2 u \
@tw,2 @3z,3 k @h,a 8 w @u,3 -15 @d,7 @b,3 -d @6,1 p @5,2 -b @5,2 w @10,3 -10 @n,6 p @b,3 -e @n,7 t 8 @3o,3 -2n @2x,2 @3z,7 @jb,1 -l -jzh2v @3z,5 q 8 \
@3l,3 -s j @3l,5 j @e,1 -f @3g,2 @5,2 @3l,3 b w @u,1 -10 k @3,1 q @2,1 e w k @k,4 @5,2 @k,3 4 5 x 7 y @6v,3 -44 @63,1 p @5,2 -b @5,2 @76,5 @b,6 y @6v,3 \
-11 @c,3 @2w,2 @5,2 @76,5 @b,6 7 z g v -lp99v -15 -lp9o5 p @5,2 -b @5,2 @b,3 -d 10 -lp9o4 p -lp9v9 c @8,2 -o @8,2 q @8,2 z h v -lqnub -1d @i,6 @8,1 -n \
@8,5 h v 11 @a,1 -q @2,1 d @c,2 d @c,1 d @b,3 -p @b,7 x 7 b y g @4f,1 -31 @4h,2 g 12 -jy2ie c -jy2pj d @5,2 1 @5,2 y @8s,2 -s @43,2 g 13 -jwoc8 c -jwojd \
c 13 -jy2wo 2 @5,1 d b y @91,2 -1d @z,2 h @z,4 c @5,2 2 @5,2 y h @p,2 -s -jy33t @u,3 3 @5,2 @b,3 0 @b,4 2 @5,2 7 b z g 12 -lpa2e -1h -lpa9j c @5,2 2 @5,2 \
@b,3 0 @6,1 d @5,2 1 @5,2 z g 13 -lnvw8 -t -lnw3d d 13 -lpago 2 @5,1 c @b,3 0 @b,4 1 @5,2 b z h @v,2 -1e @1b,6 d @b,3 -1 @1b,4 @1m,3 z h @v,2 -s -lpant \
@10,4 @5,2 @b,3 0 @6,1 c @1m,3 @b,2 5 x 8 y @b1,3 -49 @ae,7 @bc,b y @bc,5 @c,6 @bc,5 q @5,2 -c @5,2 8 z j @74,2 -16 10 -lqo8k @74,2 d @8,2 -o @8,3 -lqofp \
d j @71,3 -r @2,1 e @c,2 c @7c,5 -o @7c,3 @b,2 @n,2 z k @x,2 -1e @a,2 q @a,1 @8h,3 @15,3 @8,2 d k @15,5 @u,3 d @c,2 @8h,7 @b,4 x 8 b y @cy,2 @8h,3 j \
@8h,7 @7i,4 j @7i,7 @77,2 d @b,3 -1 @6,2 @7i,5 b y @dj,2 -1d @dj,2 k 12 -jzh2u @15,4 @5,1 1 -jzh9z d y k @15,a @b,3 @15,7 d 8 b z j @6w,2 -1k @71,6 d \
@b,3 @7c,5 @8n,4 j @7c,a @b,3 @7c,8 b z k 12 -lqomu -1f @10,3 @5,1 2 -lqotz d @b,3 @1b,4 @5,1 1 @b,2 z k @1b,7 @10,2 c @b,3 @1b,2 @1m,6 s 4 c @oz,4 \
@19f,2 -7m @16f,3 @1ad,6 -jwoqj -c -jwp4t o @5,2 -9 @5,1 n u @1a2,3 -z @172,4 -a @5,2 h @n,6 -jy3az -a @5,2 7 w @10,3 -15 @10,6 o @1b,4 14 -jwp4s o \
-jwpbx c @8,2 -m @8,5 w @16,3 -1c @16,5 @f,2 p @f,2 h i 15 @f,1 -p @2,1 e @c,2 b @z,3 15 @l,1 -m @2,1 d @b,5 t 7 e u g -i5hz3 -33 @2,1 e g -jwpj3 c @2,1 \
f u g -i43sx -i @2,1 f g -jvbcx c 16 -jvbcw e -jvbk1 c e u h @o,1 -1b @2,1 f h @o,1 b @q,3 @1c5,2 -i @189,2 h 16 -jwpxc c @o,2 @5,2 3 -jwq4h c 7 e w g 17 \
-jwpj2 -1h -jvb5r c @5,2 2 -jwpq7 c @b,3 1 @b,7 w g @1p,2 -t @11,1 b @5,2 3 @16,2 @b,3 1 @1c,3 @5,1 2 @25,3 w h @v,2 -1c @v,2 @5,2 3 @5,2 @b,3 0 @b,7 w \
@2c,3 -u @2c,7 @b,3 0 @b,7 c @sh,4 @6p,2 -45 @6u,5 @132,2 j @5j,2 @6u,6 -jy3p9 o u @1e7,d @i,1 -d @i,2 @5,2 -9 @5,2 8 w @10,3 -16 @76,6 @66,2 14 -jy3p8 \
@6r,3 j @6g,3 -p @6g,4 c @6r,9 @n,1 @6r,2 d w @1i,3 -1d @x,3 -jy3wd @15,6 o @8,1 d k @u,3 -q @2,1 e @u,3 @c,2 @b,3 -n @15,4 c @v,2 t 8 e u j @74,1 -34 \
@76,2 j @4q,2 c @4v,7 u @1g5,2 -u 16 -i5idc f -i5ikh c j @4s,3 @4n,2 @4s,5 e u @1gh,2 -1c @15z,2 k @x,2 b @12,3 -jy43i @12,4 k @10,2 -t @10,2 @5,2 3 @5,2 \
k @10,2 -1 @10,1 d @5,2 2 @5,2 8 e w @23,3 -1j @w,1 d @89,5 @b,3 @79,2 @b,6 w @26,3 -t @26,7 @2h,c w @2c,3 -1d @2c,7 @b,3 @8k,4 @b,4 w @2c,3 -u @2c,4 \
@10,3 @b,3 @1b,8 4 c @ww,4 i 18 @di,1 -4i @2,1 @d9,6 @b,3 -m @dv,7 g i 19 @a,1 -o @n,8 @b,2 @n,2 @7r,6 y h @10,3 -1d @o,6 d i 18 @6z,3 @1b,6 h @10,3 -p \
1a @1o,2 @2,1 7 @f,2 4 @q,3 19 @q,2 1b @12,2 @5,1 8 @e,4 c 7 z g i 1c -lnwaj -1i 1d @3,1 e @2,1 7 14 -lnwos 4 -lnwvx d i 1c 1e @a,1 -n @c,2 @5,2 6 @h,4 5 \
@h,1 c g i 11 @u,2 -p @2,1 8 @5,2 @i,6 11 @j,2 @2,1 e i 11 @x,2 -11 @12,3 1f -lnwai 6 -lnwhn d @5,2 -5 @5,1 c @q,2 -8 @q,2 d @2,2 z h i 1c 1a @q,1 -1s \
@s,2 @5,2 7 @2b,9 1b @2b,2 -lpauz 7 @5,2 6 @5,2 @2b,4 d h i 11 @u,2 -q @1j,2 7 @1o,2 1a @6,2 -6 @1u,4 @5,3 14 11 @1v,2 @2,1 d @1x,2 -1 @2n,4 1b @j,2 -11 \
@2d,2 1f -lpauy @2i,2 d @b,3 -7 @z,3 @b,3 c @z,5 e @z,5 x 7 e y @iy,3 -3j @j9,h d y @iy,3 @hy,4 @j9,7 @hy,2 d 16 19 @ja,2 @lh,2 19 @9,1 -2 @2,1 e e y \
@j4,3 -1r @jf,g 19 @6,2 @2,1 @q,3 @ai,2 -18 @19,3 @da,3 @ji,3 19 @7,1 1 @2,1 @1f,6 @b,3 -b @2,1 d 19 @l,1 @e2,2 e 7 e z g 17 -lnx32 -1w 1c -lmipr d @2,2 \
@8,2 -b 1c -lnxa7 c @2,1 e g 17 11 @a,1 -d @2,1 d 11 @i,1 -1 @2,1 e @b,3 -c @2,1 e 11 @l,1 -1 @n,2 z g 16 1c -lmiww -18 @2,1 e 1c -lmj41 -2 @2,1 e @b,3 \
-b @b,7 g 16 11 @a,1 -d @c,2 11 @n,5 @b,2 @n,3 @b,5 e z h 17 1c @1n,1 -1t @1p,2 @2c,2 @1p,3 @b,3 @20,3 @b,5 h @2c,3 -e @2c,7 @2n,c h 16 1c -lnxhc -19 \
@2,1 @2c,3 -1 @2n,4 @9,1 -c @b,3 -lnxoh -1 @2,1 e h 16 11 @a,1 -e @c,2 @2c,2 @n,4 @b,2 @n,3 11 @n,4 c @155,4 @es,3 -4p @n7,8 @f3,6 @n7,4 j @ep,3 -q 1g \
@d,2 @2,1 @f3,a 1h @12,2 @f3,3 @t,1 @e,3 y k @16,3 -1e @n8,6 @gk,6 @nj,6 k @13,3 -p 1i @13,3 7 @f,2 5 @q,3 19 1j @a,1 -o @1f,2 @5,2 6 @h,7 8 z j i 1c 1g \
@dr,1 -1k @2,1 8 @5,2 @dy,6 1c @fr,5 1c 1h @d,1 -11 @f,2 @5,2 @k,2 8 14 1c -lpb98 4 @2,1 e @n,2 @cs,3 j i 11 1g @dc,2 -14 @dh,5 -lpb23 c @b,3 @er,4 @5,2 \
@b,1 @er,6 @ds,6 i 11 1h @j,2 -12 @j,2 @o,5 @b,3 @6,3 @z,7 @1x,1 -8 @1z,2 @z,4 d z k i 1c 1i @2h,1 -1s @2o,2 @5,2 6 @s,2 7 @s,3 @2r,2 @s,3 1c -lpbgd -1 \
@2,1 @3e,3 1j @l,1 -12 @39,2 @5,2 @q,h k i 11 1i @3h,3 @27,7 @b,3 -7 @b,4 @3s,2 @2i,6 d 11 @y,1 0 @2,1 d i 11 1j @3h,7 @o,3 @b,3 @z,j x 8 e y @sm,3 -3k \
@sm,6 d @sx,4 @gm,5 17 19 @9,1 -c @2,1 e @b,2 -1 @gx,3 @sv,3 -18 18 @gt,2 @g8,2 @8,2 -b @8,5 j @gs,3 -d @gs,7 @h3,b e y @td,3 -1s @22,3 @td,1 @22,3 k \
@1u,3 -1 @1u,7 @b,2 @i,1 -c @2,1 @25,7 k 16 18 @26,2 @ir,2 @20,2 @wi,4 @b,2 @1o,2 @b,5 e k @20,3 -e @je,3 @a,1 -2 @2b,7 @b,6 8 e z j @gm,3 -1x @gx,h \
@4q,3 @jk,4 @gm,3 -2 @gx,5 -b @jv,3 @gx,5 j @gm,3 -18 @gm,7 @gx,b j @gx,7 @n,5 @gx,a e z k @jk,d -lpbni -c @2,1 @b,6 k @jk,5 @2c,6 @b,2 @l,1 -b @n,2 \
@2n,6 k @jk,7 @2n,7 -b @b,4 -2 @2,1 f k @2c,3 -f @2,1 f @2c,2 @c,3 @2n,b 2 s l 5 t m u o -i88qd -ae -i9nat f @1zh,3 a @1oa,3 -k0uur @213,4 p @f,1 -z @2,1 \
e @c,3 @213,2 @5,3 -b -k0v91 p m w @u,3 -17 @u,6 p @b,3 @20g,4 @o,2 @5,2 w @7,3 @1pr,4 @10,3 q @6,3 -f @1pr,3 @1b,4 t m @20s,3 -2n @20s,3 -i89x5 -1 \
-jzhh5 @213,8 @b,4 m @20j,3 -s o @20j,5 o @e,1 -f @2,1 e @5,2 c @2,1 f @k,3 -11 p @k,3 f w p @d,1 -g @f,2 @5,2 b @5,2 5 t n u q @3m,1 -3t @3o,2 @28,3 b \
@28,2 @2d,5 u r @45,2 -ib1v9 f r @c,2 a @h,4 -a @5,2 n w @u,3 -18 @d,7 @b,3 -f @3o,2 @3t,5 w @10,3 -11 @c,6 p @b,3 @n,8 t n b u -i9o3b -2o -k0vnb q @45,7 \
@b,1 -l @b,1 p u -i9ohl 0 -k0w1l q n b w @a,1 -t @3j,2 p @5,1 f w q @45,3 f @5,2 @3l,3 @k,3 -11 @17,2 w r @v,1 @x,2 f r @h,2 @5,2 l 5 x m y @6y,3 -4a \
@6y,6 q @79,a q y @7,3 -11 @79,h q m z o @1vn,2 -18 @1vn,5 v -ls2er @1vv,6 o @1vk,3 -s @1vk,4 e @k,4 -p @k,5 z p @a,2 -1f @a,4 e @i,4 -ls2t0 @i,3 @h,3 -s \
@h,2 r @z,6 @h,3 e x m b y @8m,2 -32 @8m,2 o @1vm,3 @1vh,2 @5,2 2 @5,1 c y o 13 -jzhh4 @1vm,2 d @5,2 2 -jzho9 d @b,3 @1vm,2 c @b,5 b y @97,2 -1e @97,2 p \
@10,2 b @15,6 d y p @15,3 @p,1 @u,6 @b,3 -1 @6,2 @b,5 m b z o @1v0,2 -1l @1v0,2 @1vg,5 @b,3 -1 @b,7 z o 13 -lqp14 -t @1v5,3 @5,1 2 -lqp89 @2h,3 @6,1 -1 \
@b,7 b z p @1wr,3 @10,4 @1wg,2 e @b,3 -2 @1b,8 p @v,2 -s @v,2 @10,5 @b,3 -1 @b,7 5 x n y @7b,3 -4c @ak,4 -c @5,2 @bi,5 @b0,3 @b,3 y @bi,a q @bi,8 @n,2 r \
n z q @6n,2 -19 -ls2t1 r @5,2 -c @5,2 @b,3 -g @6y,2 r -ls305 @76,6 @8,3 z @o,3 -1f @o,1 @n,3 @t,3 @b,3 -f @t,7 -q @8,2 s @8,2 x n b y @cg,2 -32 @bz,1 e q \
@7z,6 -k0vna @6u,4 q @6e,2 -t @6j,7 @b,3 @6u,8 b y r @13,1 -1f @dl,2 r @10,2 c -k0vuf d @8,1 2 y r @m,2 -g @r,3 -k0w1k @r,2 e @b,3 -2 @b,6 d n b z q \
@65,2 -1m @6a,3 -ls37a @6a,3 @b,3 @7w,4 @b,4 z q @6l,a @b,3 @6l,8 b z r @v,2 -1g -ls3ef @10,4 @5,1 e @b,3 -2 @b,6 d z r @1b,6 -ls3lk @10,3 @b,3 @1b,4 \
@b,3 e s l c @ok,4 @1we,2 -7r @1wj,7 @1we,3 @1wj,2 p @1x6,4 p u @2xr,3 -10 @311,9 -jzhvf @n,4 @5,1 -a -jzi9p @ow,4 @v,2 -18 @1w1,4 d @8,2 -n @8,5 o \
@1w1,5 @187,6 @1x6,8 @b,3 w @1d,3 @1x6,5 d @8,2 @15,6 p i 15 @a,1 -q @2,1 @15,8 @9,1 -m @b,6 d t m e u @32n,2 -35 @1w4,2 o @zz,2 b -jy4an @1th,4 @5,2 u o \
16 -i6wxs @1w4,4 @5,1 3 -i6x4x c o 16 -jy4hs @1th,4 @5,1 3 -jy4ox c e u @338,2 @1x9,3 p @15,4 @119,4 @5,2 u p @10,2 -u @10,2 @15,4 d p @10,2 -1 @10,2 \
@15,4 d m e w @26,3 -1k @26,7 @b,3 0 @b,6 d w @26,3 @1vy,2 @26,6 o @1vy,6 @b,2 @128,2 e w @2c,3 -1e @2c,7 @b,3 -1 @b,7 w @2c,3 -u @2c,7 @2n,5 d @b,3 15 \
@h,2 @2,1 e c @t5,4 @7y,2 -4m @35m,9 @83,2 @7y,2 @83,5 u @35b,3 -10 @36m,4 -a @35m,4 @i,1 -e @n,7 n w @10,3 @8q,2 -jzi9o p -jzigt @7l,5 @8,4 q @7l,7 @c,1 \
@1h8,4 @b,2 -n @b,5 @n,2 w @1i,3 -1e @a,2 q @a,1 c @15,5 @8,2 d r @u,3 -r @u,4 d @k,3 @15,7 @b,2 d t n e u @378,2 -36 @36o,2 q @4t,2 c @69,3 -jziny @8q,4 \
q @8q,3 @7l,6 c q @8q,3 @59,7 e u @37t,2 -1d @15,2 r @10,2 b -jziv3 d @15,3 @5,1 c u r @8q,4 d 16 -i8bi8 @8q,3 r @10,2 -2 @63,3 -jzj28 @15,3 n e w @26,3 \
-1l @26,6 d @b,3 @7f,2 @b,6 w @26,3 @7f,8 @b,3 @7f,6 @b7,3 w @2c,3 -1e @2c,6 d @b,3 -2 @b,7 w @2c,3 @1b,4 @2c,4 @b,3 @1b,4 @b,4 l c @xq,4 @1nt,3 -4q \
@1pa,4 @eh,4 @1pl,7 @b,3 o i 19 1k @ga,3 8 @5,2 @1nq,8 i 19 1l @1o7,4 @5,2 @h,8 y p i 18 @71,1 -1f @2,1 @1c,5 d @b,3 -o @b,7 p i 19 1m @z,1 @82,2 7 @5,2 \
6 @5,1 @1qx,3 @1n,5 @t,2 1n @88,2 @e,7 m z o i 1c 1k -lpauz -1l @1lt,2 @5,2 @1mj,j 1l @1mj,3 7 @5,2 7 @q,g o i 11 1k @k,2 -15 @1l9,7 @b,3 @1lk,5 @1mu,2 e \
@1lk,3 -9 @1p1,3 @1mj,6 1l @1mj,a @b,3 @z,b @1mj,7 e z p i 1c 1m @2m,1 -1u -lqpff 7 1m @2p,5 1f -lqpfe @1qv,4 @3k,c 1n @r,1 -12 @2,1 8 @5,2 6 @y,2 @n,3 5 \
@n,7 p i 11 @1c,3 @3h,4 @1c,1 @2i,3 @b,3 @2i,4 @1n,3 @2i,6 @3h,3 @1n,4 11 1n @j,2 -13 @j,2 @o,3 -lqpmj d @b,3 @z,5 -5 @b,2 @z,b x m e y @ld,3 -3l @k2,7 o \
@1nn,3 -1 @1nn,3 @a,1 @d4,2 @1ny,4 -b @2,1 d @b,5 y o @1ny,a e @b,2 @c0,1 -b @2,1 d @b,5 o @1ny,8 @1q9,5 @l,1 -c @2,1 @b,6 e y @md,3 -1t @2b,4 @hf,3 p \
@20,3 0 @20,4 @o5,2 d @2b,5 @2m,6 y p @20,3 -18 @1d,2 18 @dy,1 @e5,2 @2b,4 @1o,3 @b,5 p @20,3 -e @2n,2 19 @n,5 @b,2 @2y,2 e @b,5 m e z o @1nb,3 -1z \
@1nb,3 -lpbun -1 @2,1 @1nm,8 @b,4 o @1nb,3 -e @1nb,3 @n,5 @b,2 @n,3 @b,5 z o @1q9,d -lpc1s -c @2,1 @b,6 o @1q9,d @n,4 @b,4 f e z p @2c,3 -1v @2n,a @1pm,3 \
@b,5 p @2c,3 -f @2n,c f @2n,6 p @2c,3 -19 @2,1 f 1c -lpc8x -1 @2,1 @2n,8 @b,4 p @2c,3 -e @2c,3 @n,5 @2n,6 @b,3 f c @19k,4 @ia,3 -4u @ia,3 @r4,5 @il,6 \
@r4,4 q @i4,3 -r 1o @d,2 @in,2 @f,2 @ii,7 1p @e,7 @t,1 e y r @16,3 -1g @16,4 @r5,3 @1h,5 @rg,6 r @13,3 -s 1q @13,3 8 @13,4 @1h,5 @q,6 e n z q i 1c 1o \
@ff,1 -1n @fm,2 @5,2 @fm,4 -lqpto 6 @fj,2 d @g6,4 1p @d,1 -13 @k,2 @5,2 @k,2 8 @k,2 5 1c -lqq0t d @2,1 e q i 11 1o @eo,2 -16 @eo,1 @f4,6 @b,3 -7 @b,7 14 \
11 @y,1 -8 @2,1 @jk,8 @1f,2 @hq,2 7 1p @o,2 6 @t,6 @gw,3 @r,1 -9 @t,3 @1r,1 0 @1t,2 z r i 1c 1q @t,1 @je,3 @5,2 @2f,8 e @2h,2 i 1c 1r @j5,4 @5,2 5 @k,4 6 \
@h,2 r i 11 @x,2 -s @d,2 @12,4 7 @1r,3 6 @1r,4 -1 @17,2 i 11 @10,2 @44,3 @5,2 @1p,6 @k,2 @1p,2 e x n e y @uv,3 -3m @i8,7 q @i8,g @fx,7 q @fx,m q @fm,3 -f \
@fm,4 @yh,2 @i8,8 @n,4 e y @vv,3 @i8,4 @5,1 2 @w6,4 19 @7,1 -1 @2,1 @2b,7 @8,1 -b 19 @i,2 @2,1 @w,3 @28,j @1w,3 r @28,8 @i5,6 @28,5 @n,3 n e z q @f7,3 \
-21 @i5,f 0 @b,2 q @fi,g @b,3 @n,3 z q @fi,l f q @f7,3 -f @fi,c f @b,5 e z r 17 1c -lqq7y -1v @2,1 @2n,8 @9,1 -b @b,3 -lqqf3 -1 @2,1 e r 17 11 @a,1 -f \
@c,2 @2c,5 @b,3 -c @b,3 @n,4 z r @2c,3 -18 @hu,7 @2n,5 @2y,6 r @2n,8 0 @i5,d"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block015
