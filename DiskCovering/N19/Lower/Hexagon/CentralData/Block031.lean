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

/-! Deterministic central-range partition subtree with 3974 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block031
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (3 / 8), (616071428571 / 1000000000000)], ![(2653 / 3200), (7 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨12099, String.intercalate " " [
  "1n 1 d w 2 40l3e3nt 6dp3394w 0 805 9vk 1 p 1s 2 3z1py8zf @9,2 ftn jr4 1 1d 3k 0 19b 1kw 1 2p 74 2 zkib2wt 1lf9rta8 0 1qqn 270g 2 7xbr6kmn cre66i9s 0 \
1r3x 270g 1 5d e8 1 5f e8 1 2r 74 1 5h e8 1 5j e8 0 vtx 13i8 0 1rh7 270g 0 crp fsw 2 7vsdqpy9 @u,1 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 80ei29zf \
@9,1 1 1f 3k 1 2t 74 1 2v 74 1 5l e8 1 5n e8 1 5p e8 1 5r e8 0 38l 3y8 0 w77 @19,2 1s7r @19,2 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl @2c,2 1mg6qdqh @1c,2 \
82pk81zz @1l,2 108qfrkz @2o,1 2 41qmgzo3 @36,1 2 85sb3rcr @9,2 2195lgi5 @1u,2 439zwuch @9,1 1 r 1s 1 1h 3k 1 2x 74 1 2z 74 1 1j 3k 1 31 74 1 33 74 1 5t \
e8 1 5v e8 1 5x e8 1 5z e8 1 61 e8 1 63 e8 0 1 2 3 4 5 6 7 8 9 a -i6xc3 1eq @2,1 d b -i6xqc c -i6xxh c 9 a -i8bwj -l @2,1 @b,6 8 9 c d @m,1 -q @2,1 8 d \
-jy4w3 6 @2,1 8 b -jy5ac 4 @j,3 -jy5hh e 9 c e @i,1 -10 @x,1 8 e @k,2 -jzjgj @k,9 7 f @1i,3 -1r @1i,6 d @b,3 -n @2,1 e b -i8cas @b,3 f 9 c @a,1 -r g \
@14,1 e @16,5 @13,1 d @e,3 -n h @e,5 -jzjus @e,3 6 i 8 9 j @2j,2 -1n @2j,2 @2o,6 j @z,1 3 @2,1 f j @o,1 -2 @2r,3 j @2m,2 -10 @12,2 @2r,3 @n,5 4 @2,1 e \
@n,4 f 8 9 k d l -jy4w2 -15 -jy537 @5,3 -5 @5,2 @6,3 -7 @b,7 b k @y,1 -9 @10,2 k @y,1 -1 @1n,3 k e @j,2 -12 @j,1 @5,3 -6 @5,2 @6,3 @z,j i f 9 j @44,2 -1t \
@2o,2 @5,2 @5f,6 @2l,2 d @38,4 @4a,2 -11 @f,2 @5,2 @k,4 @4f,2 @k,5 f 9 k g l -jzjgi @35,3 @j,1 -5 @8,3 6 @23,3 @5,1 @32,g @1h,6 @t,3 -jzjnn @11,3 @q,3 \
@4s,3 @q,4 f 5 6 m 7 8 n -i6y4m -3r a -i6ybr d @2,1 e @8,2 -b @7,2 8 n c @7,1 -1 -jy5om e c @a,1 -1 -jy5vr e @b,3 -b @b,7 7 8 o a -i6yiw -1a @2,1 e a \
-i5k5l -1 @2,1 e @b,3 -b @b,3 -i6yq1 -1 @2,1 e 8 o c @a,1 -f -jy62w f c @l,1 -2 -jwrpl e @b,3 -a @b,1 e c @l,1 -2 -jy6a1 f m 7 f @26,2 -1t @26,2 @5,2 4 \
@5,1 c f @2b,e -a @2b,8 f @2b,7 @1d,2 @2,1 @b,4 @2b,8 f @2b,5 @20,3 -1 @20,1 @2b,c 6 m i 8 n j @1o,1 -22 @1q,2 j @1o,1 @21,4 @b,2 @4c,2 f @b,2 -2 @2,1 f \
8 n k @a,1 -f @n,2 k @n,5 @b,2 @4z,3 @b,5 i 8 o j @1o,1 -1a -jwrig e j @4a,1 -1 @4c,3 @b,2 -b @4n,2 j @1z,1 @4n,2 f 8 o k @l,1 -f @n,2 k @n,5 k @n,4 @b,2 \
@n,3 m i f @2c,3 -1u @2n,c @b,6 f @2n,5 f @2c,2 @2z,3 @2n,c f @2n,4 @4d,2 @2c,2 @4o,4 @2n,8 @4o,2 f @2c,3 @5b,3 k @n,5 @2n,6 @n,4 4 5 p 7 q @hg,3 -4u \
@hr,3 @hg,2 -i8chx @hr,4 -m @b,4 d @b,1 c q @hr,4 @hc,2 @cv,2 c -jzk1x @ho,5 @b,7 7 r @10,3 -1e @ir,5 @1b,5 @j2,6 @b,2 r @1b,5 d @10,2 d @1b,c e p i q 9 \
j s @d,1 -1p @dk,2 @5,2 @f1,7 @w,2 @2,1 f 9 j @c,1 -12 t @jx,6 5 @g,2 q 9 k @u,2 -s @z,8 k @10,2 @2,1 f @f6,7 @10,2 -12 @i,2 @5,2 @1m,5 5 k @1m,4 i r \
@1o,3 -1v @2m,4 @2x,4 @b,2 @2x,5 @b,3 r 9 k u @b,1 -t @2,1 9 @5,2 @2v,6 @3f,2 9 k @9,1 -o v @2s,8 e 5 p m 7 q @e1,2 -3e @e6,3 -i8cp2 3 @5,2 q @e6,c \
-jzk92 -a @8,2 d @e3,3 q o @e2,2 @dp,2 @d4,2 f @8,2 -b @8,2 d @dx,2 q @dx,j @b,3 m 7 r @1x,2 -1t -i8cw7 @22,4 @5,1 e r @1r,2 -2 -jzkg7 d @5,2 4 @5,2 7 r \
@1l,2 -w @1l,5 o -i8d3c -a @7,2 r @1f,3 -2 @hy,3 @1q,6 @i,1 -b -jzknc @b,3 @ac,3 p m i q @cp,3 -24 @fc,4 @d0,5 @1n,1 -b @2,1 @d0,5 f q @cp,3 -g @d0,h f i \
q @cp,3 -1b @d0,6 @db,4 -c @d0,4 @2c,3 q @d0,a @db,4 @d0,2 @b,6 m i @43,3 -1v j @3z,2 @62,4 -b @7,1 e r n k @4i,2 @2,1 @2e,3 @6j,5 -b k @i,2 @2,2 i r \
@2b,5 @20,6 o j @4a,1 @fb,5 @b,3 r @20,3 -g @f0,4 @2b,6 @2y,3 @b,5 3 4 w 6 x 8 9 y @sv,3 -5f @ua,j y @r8,4 y @qi,4 9 y @ua,5 @o,6 @ua,c @z,a 8 9 z @k,3 \
-16 @1z,c @vl,6 b z @10,4 z @e1,5 z @1z,g @z,g f x f 9 y @uw,3 -1v @uw,7 g @30,6 @v7,5 @30,4 f @30,4 e 9 y @v2,3 -12 @v2,2 @o,3 @5,2 @b,3 @z,6 @b,1 e \
@3z,a e f 9 z @1o,3 @3z,2 e @p,2 @2p,3 @b,3 -8 @b,7 @30,8 0 @3z,4 @1o,3 -13 @o,5 @1o,2 @b,3 @z,5 @2a,3 @z,5 f @3z,5 6 10 8 9 11 d l -lpcg2 -24 -lpcn7 e \
@5,2 -6 @5,2 @b,3 -7 @6,1 @5,3 -5 @5,2 b 11 -lpcuc -9 @2,1 f 11 -lpd1h -1 @2,1 f 9 11 @u,3 -14 @z,4 @o,3 @6,3 @z,2 @1a,6 @z,5 e @z,5 8 9 12 @1j,3 -17 \
@1z,j 12 @y,1 -8 @10,2 12 @1z,5 12 @1z,8 @z,3 @1z,c @z,2 @2y,3 @z,4 e 10 @30,3 g @l,2 -1w @1p,3 -lqr0i @1p,3 @b,3 @11,4 @b,1 @30,8 @3z,5 e 9 11 h @j,2 \
-13 @o,5 -lqr7n e @b,3 -8 @b,7 @4y,b @30,3 @1o,3 -18 @p,4 @1z,2 e @b,3 @10,4 @30,e @z,3 @1o,3 @3z,4 @2n,4 @1z,9 @5,1 f @z,5 @4y,3 0 @2y,2 w 6 m x 8 n y \
@k1,1 -3u @ke,2 y @i0,5 @b,2 @ke,3 @b,5 8 n z @y1,4 z @c,2 d -jwrbb e @5,1 9 @e,3 -k @q,2 @e,3 @l4,2 x 8 o y -jwrig -1b @104,2 y @104,2 d @zu,2 @2,1 @e,3 \
@i7,1 -k @i9,2 @e,2 -2 e @e,4 8 o z d @s,1 -n @2,1 8 @5,2 7 @5,2 z @x,2 -a @2,1 9 @5,2 6 @5,2 o z @12,2 e @1h,2 @5,1 9 z @13,2 @k,2 8 @5,2 7 @5,2 m x f \
@36,3 @oi,3 @36,2 @nv,4 @b,2 -c @3s,6 f f @33,3 @oi,3 @33,4 e @b,3 @44,3 @3e,6 f @30,3 @oi,3 y @lk,5 @b,2 @lk,3 @b,5 f @2l,3 @m7,3 z @c,2 g @3n,2 @5,1 8 \
@2z,4 @e,4 @16w,5 10 8 n 11 -lpd8m -23 @2,1 e 11 d -lnyvb -1 -lpdfr 8 @5,2 7 @2,1 @h,4 -k @2,1 f 11 @e,1 @g,2 e 8 n 12 @a,1 -f @c,2 12 @s,2 @2,1 f @b,3 \
-d @b,3 @n,3 f 10 8 o 11 d -lnz2g -1b @2,1 8 @5,2 6 @2,1 @g1,3 -lnz9l -a @2,1 8 @5,2 7 @5,2 o 11 e @g,1 -k @n,2 @5,2 7 @5,2 11 e @g,1 -9 @i,2 @5,2 @n,3 8 \
o 12 @16,2 -o @16,2 @1b,5 12 @1b,5 @n,2 o 12 @c,1 -c @2,1 f 12 @9,1 -1 @2,1 f m 10 f @39,3 -1y @39,6 @b,4 -c @b,7 @39,4 -g @39,7 @b,3 @n,3 @3k,6 f o 11 \
-lpdmw -1c @2,1 f 11 -lpdu1 @1p,3 @b,3 -c @b,4 -2 @2,1 f f o 12 @a,1 -f @c,2 @2c,5 @b,3 @n,3 12 @y,2 @n,2 4 w p x q 9 y s @la,2 -53 @ll,2 @lq,5 @b,3 -8 \
@b,7 b y -jzjus -9 @2,1 @np,3 @mp,4 y @14k,2 -13 @13g,2 t @1jv,8 @q,2 @15f,3 y -jzk1x -1 @14v,2 q 9 z @1f,3 -18 @1f,4 @n5,3 @b,3 -7 @1q,8 z @1q,4 @of,7 \
@1l,3 -13 @o,7 @b,3 @2p,9 @z,4 f z @1z,4 x r 9 y @162,2 -1w @15o,2 @167,7 5 @2l,2 e @2,2 9 y @168,2 @3b,2 8 @5,2 @k,2 9 @k,5 @180,3 r 9 z u @35,5 @3r,2 \
@8,3 @3z,2 @23,g e 9 z @1h,d @k,2 @21,3 p 10 q 9 11 s @jp,2 -25 @lo,2 @lt,5 @b,3 -7 @b,7 b 11 -lqres -9 @2,1 @n3,8 t @n3,3 @o,7 @b,3 -8 @z,e -lqrlx -1 \
@2,1 f q 9 12 @1o,3 -18 @1z,j 12 @10,2 @n3,9 @1o,3 -14 @1z,h @n3,3 @1z,4 @z,5 10 r 9 11 u @l,2 -1y @11,7 @b,3 @3z,f @30,4 9 11 v -lqr0j -14 @2,1 8 v @o,2 \
6 @o,2 @8,1 -5 b @n,1 5 @n,2 e @n,2 r 9 12 @1c,3 -19 @2d,7 @b,3 @4n,9 @2o,2 -8 @2,1 e 12 @y,1 0 @1n,3 12 @1i,3 -15 @1i,3 -6 @1q,5 f @8,2 @1q,3 @q,2 f \
@2,2 w p m x q @mp,3 -3w @qh,h f q @n0,a @nb,4 @nn,3 @nb,5 x q @n0,5 @mp,5 e @b,3 @197,3 @b,2 @ma,3 q @mm,3 @1bi,3 @n0,3 @nn,3 @b,2 @nn,3 @b,5 m x r n y \
-jzk92 -1x @1b4,2 @2c,5 @b,3 -c @b,3 -jzkg7 -1 @2,1 f r n z @a,1 -g @1eh,2 @2c,2 0 @pn,4 @1es,4 z @l,1 0 @1bu,2 x r @2n,8 @2c,3 @2n,8 @1bu,5 @pn,8 @2n,c \
g p m 10 q @lj,3 -26 @pk,3 @ku,1 0 @p3,2 @lu,b q @lu,n q @lu,9 @kw,2 @lu,8 @b,3 q @lj,3 -g @2,1 g @lj,5 @b,3 -d @b,7 m 10 r n 11 -lqrt2 -1z @2,1 @oh,8 \
@9,1 -c @b,3 -lqs07 @b,3 r @2n,d @n,4 @b,4 g 10 r @2c,3 -1d @2c,6 g @b,3 @20,3 @2n,5 r @2n,5 @o6,6 @oh,a g 2 3 13 @2g2,4 14 a d 15 -i5kcq -93 -i5kjv @5,3 \
-5 @5,2 @6,3 -7 @b,4 -4 @5,1 c 16 a -i5kr0 -a @2,1 f a -i5ky5 -2 @2,1 e 14 a e @j,2 -z @j,2 @o,5 @b,3 -6 @1a,7 @z,5 e @z,4 f 8 14 c @k,3 -14 @10,6 @1z,3 \
-jwrwq -7 -jws3v @5,3 -5 @5,2 16 c @10,2 -jwsb0 f c @10,2 d -jwsi5 e @2,1 9 14 @1r,4 -19 @1r,7 e @x,2 -6 @x,1 c @5,2 -4 @12,7 e @12,3 @z,1 f 7 f 14 a g \
@w,2 -1t @11,3 -i6yx6 @11,3 @b,3 @42,4 @b,1 @42,d @z,3 h @j,2 -10 @32,3 @o,2 -i6z4b d @b,3 @z,5 -5 @b,2 @51,b f 14 c @1o,3 @42,2 @1z,8 @42,i @30,2 14 c \
@1o,3 -11 @2n,5 @1z,4 -jy6h6 @z,4 @5,1 @z,e 6 i 8 14 j @1l,3 -22 @4q,7 @63,c j @10,1 @12,3 j @61,2 @13,2 9 @5,2 6 @2,1 @15,3 @5v,3 -19 @u,7 @66,5 @15,d \
@14,2 @76,2 f @12,2 8 14 k @n,3 -1d @s,7 @28,5 @18,3 @13,4 k d @14,3 8 @5,2 7 @5,2 k @29,2 -a @17,2 @5,2 7 @2e,3 k @v,3 -1a @1b,4 @3j,3 @b,3 @3j,7 e 16 k \
e @14,1 -b @2,1 9 @5,2 6 @5,2 k @2i,2 @1b,3 @5,2 @1b,3 i f 14 j @6m,3 -23 @2o,7 @6x,8 @9x,4 @3r,4 e @3r,2 -1 @6x,3 j @6m,3 -12 @6m,4 @o,3 @6x,a e @z,a \
@8w,3 k @1o,3 -15 @31,7 @8w,c k @10,2 g @5r,2 @39,3 g @12,1 -b @6y,2 @5,2 @6y,2 9 14 k @1x,3 @4k,4 @8u,4 h @5v,6 @95,5 @18,3 @17,2 k @6y,2 h @6y,3 9 5 6 \
17 7 8 18 a -i5l5a -46 @2,1 f a -i5lcf -2 @2,1 e @b,3 -a @b,4 -3 @2,1 f 8 18 c d @b,1 -f @2,1 9 d -jwspa 6 @2,1 9 c d -i46rz -b @2,1 9 d -jvebz 6 @2,1 \
@n,3 @k,1 -j e @i,1 f @2,1 8 c e @11,1 -a @2,1 8 e -jwswf 7 @2,1 8 7 8 19 a -i46z4 -1l d @3,1 f @2,1 8 a -i4769 -a d @3,1 f @2,1 @h,3 -i5ljk -j e @h,2 \
@5,1 @h,4 e @3,1 @2,2 9 8 19 c @x,2 -n @x,2 d -jvej4 7 @2,1 8 c @10,2 -b @j,2 d -jveq9 6 @2,1 9 19 c @13,2 -j @n,2 e @n,5 @14,2 @n,3 e @n,4 17 7 f @3x,3 \
-22 @2,1 e @48,4 @b,4 @48,2 @b,6 f @3l,3 -f g @3l,5 g @3l,4 g @3l,4 @45,4 @j,2 c @w,2 h @c,1 f @3z,3 f @3i,3 -1l @2,1 f a -i5lqp -2 g @3w,2 @5,1 @3w,5 \
@e,5 h @3,1 @e,3 f 19 c g @e,1 -n @49,2 g -jwt3k 7 @2,1 8 c @x,2 -a @4t,2 g @34,1 7 @2,1 @4g,3 h @13,3 8 h @n,5 @16,2 -a @16,2 h -jwtap 7 @2,1 8 6 17 i 8 \
18 j @7a,2 -2b @35,2 @5,2 7 @5,2 j @7a,2 -a @7a,2 @5,2 7 @7f,3 j @7d,2 @3b,2 8 @5,2 @n,4 @7d,2 -a @3e,2 @7i,5 8 18 k d -jve4u -n @1b,3 @5,1 @o,3 k @1b,b \
k @1b,a k e @n,2 @1b,3 @n,2 @5,2 i 8 19 j @7p,2 -1l @72,2 @7u,5 j @7p,2 -b @72,2 @5,2 @41,4 j @7p,2 -j @i,2 @7u,5 j @7p,2 -a @i,2 @5,2 @n,3 8 19 k @16,2 \
-n @1b,6 9 k @1b,4 8 @1b,4 9 19 k @16,2 -k @1b,6 9 k @16,2 @1y,3 @95,6 i f 18 j @8g,2 -24 @38,2 @5,2 @4o,4 @8g,2 @3d,3 @8l,6 j @3z,3 f j @8j,2 -2 @c,2 \
@5,2 @h,3 f 18 k @10,2 @55,3 @15,5 k @15,9 9 18 k h @g,1 -k @i,2 @5,2 @n,4 @16,2 @n,2 9 @5,2 6 @5,2 i f 19 j @91,2 -1m @8e,2 g @37,2 @5,2 j @91,2 @4i,3 \
@96,4 9 19 j @91,2 -k @i,2 @96,4 9 j @91,2 -b @2,1 9 h @3u,2 @5,2 f 19 k @16,2 -o @j,2 @5,2 6 @5,2 k @16,2 @4i,3 @ah,6 k @1b,4 9 @ah,5 k @16,2 @1b,5 \
@ah,2 9 13 @2we,4 14 a s @sr,2 -58 @sr,2 @sw,4 c @b,3 -6 @b,4 @uv,5 -i6zbg -a @2,1 @yx,3 -1 @zw,4 t @vu,3 @o,7 @b,3 -7 @1a,6 @z,8 -i6zil -1 @2,1 e q 14 \
@1o,4 -15 @10,7 s @ll,2 -6 -jy6ob @m1,4 @5,2 16 c @10,2 -jy6vg @vu,8 @1o,3 -11 @1z,9 @ox,2 @u,1 @mp,4 @z,9 @1x,1 -2 -jy72l f 7 r 14 a u @w,2 -1u @11,7 \
@b,3 @30,j 14 a v @3z,a @b,3 @z,i f r 14 c @1o,3 -16 @1z,9 @30,k 14 c @1o,3 @3z,7 e v @u,2 -8 @z,i p i q 14 j @5p,3 -24 @5p,4 -4 @5,2 @b,3 @21,2 @60,7 \
@yo,7 @ux,5 @5p,3 -12 @o,6 e @60,5 @b,6 16 j @1z,1 -b @21,2 @z,5 q 14 k @1o,3 -17 @2q,7 @1z,4 @tp,5 @1z,3 @tp,7 @1z,4 k @1o,3 -13 @z,7 @7z,c k @1x,1 \
@40,3 @z,5 i r 14 j @5p,3 -1w @2p,7 @60,5 @30,9 @11,2 e j @4z,1 -1 @60,3 j @5p,3 @3z,5 @4y,3 @b,3 @z,d f @z,2 @60,3 r 14 k @1o,3 @3z,8 @7z,c @30,6 @1z,5 \
k @1z,8 @1o,3 @7z,a e @z,8 @1z,3 5 p 17 7 q @u1,3 -3z @yk,6 @uc,c q @uc,4 @ts,5 @tr,2 @b,3 -b @b,7 7 q @tm,3 -1d @tm,5 @tl,2 @b,3 -b @b,7 q 19 c s @b,1 \
-f @2,1 9 s @io,1 @jd,3 c s @h,1 -b @2,1 9 s @io,1 @k1,3 19 c @k,1 -k t @i,1 f @k,3 t @k,4 t @k,4 17 7 r 18 a -i6zpq -23 @2,1 @2x,3 -1 @38,4 @9,1 -b @2,1 \
f a -i6zwv -2 @2,1 f r 18 c @a,1 -g -jy79q @2x,5 g @b,3 -b @b,3 @n,2 -jy7gv f 7 r @38,m r @2l,3 -f @2k,2 c @c,2 @2c,1 @xd,3 @n,2 @b,6 g p 17 i q @qg,3 \
-25 @qg,3 @qf,3 @re,3 @9,1 @59,3 @b,5 q 18 k @a,1 @5w,3 k s @d,3 9 @5,2 @ps,3 @h,3 @qe,2 f k @9,1 -1 @t,2 i q 19 j @5a,2 -1e @4q,2 @5f,5 j @5a,2 @o5,3 \
@5,2 @ym,3 19 j @5d,2 @os,3 @or,2 j @5a,2 @2n,2 8 @j,2 q 19 k @10,2 @3d,2 8 @5,2 @ql,3 k @15,7 @6k,4 k @14,3 f k @11,3 g 17 i r @3c,3 -1x @3c,4 @2j,3 18 \
j @5m,1 @5o,3 @3n,5 r @36,3 -g @2,1 g @36,2 @4a,4 k @n,4 @3h,6 r 19 j @3g,3 f j @1p,4 @b,3 -c @2,1 g @b,4 @6b,3 @2c,2 @6b,3 @2c,5 @b,3 @n,3 @b,4 f 3 13 \
@39b,4 14 y @1cs,3 -5j @1d8,7 @1k3,a e 16 y @1hv,7 @1gk,3 y @1hv,b y @1hv,8 @1k9,f y @1hq,2 @1b,2 @1hv,6 y @1hv,a 8 14 z @w,3 -1e @1ki,a @1c,7 e 16 z \
@1ki,a z @2n,9 9 14 z @2c,3 -1c @1li,7 @1ki,5 @1lt,7 z @2n,a z @2n,9 9 x f 14 y @1i8,3 -26 @12,7 @1ij,5 @1d,7 y @1ih,2 @1d,3 @5,2 @40,4 @1im,7 @5b,5 \
@1ib,3 -1b @1ib,7 @1im,c y @1a,2 h @1ju,4 y @2k,3 f f 14 z @23,3 -17 @2e,j z @2e,a z @29,2 @3r,3 @2e,4 @52,3 @23,3 @52,4 @2e,b @1b,6 @2c,2 @1b,3 @5,2 \
@1b,4 @1l4,2 @1b,2 9 @5,2 @1mb,3 6 10 8 14 11 d 15 -lnzgq -2d -lnznv @5,3 -5 @5,1 @ae,3 @6,1 -7 @b,7 16 11 d -lnzv0 -a @2,1 8 @5,2 7 @5,2 11 d -lo025 -a \
@2,1 9 @5,2 7 @2,1 @1b,3 e @v,2 -1c @v,2 @10,4 @7r,3 @6,1 -6 @1b,9 e @1b,4 @5,2 @1b,4 e @1b,4 @1a,2 8 14 12 @t,3 -17 @19,4 @13,2 @2k,6 @b,6 16 12 @2k,4 9 \
@18,2 12 d -lmlhp -2 @16,4 14 12 @p,3 -14 @u,7 @6,3 @15,a @14,3 g 12 @x,1 @11,2 g 10 f 14 11 g @l,2 -1z @3f,7 @b,3 @11,5 @3f,5 g @3f,4 @26,2 11 g @15,3 \
@26,4 11 h @26,7 @u,3 @b,3 -8 @15,9 @14,3 f 11 @x,1 -1 @2,1 @9k,3 12 @1u,3 @4b,2 @59,6 @25,8 @36,e @z,2 @1z,8 @o,3 @b,3 @z,7 f @z,5 f @z,2 @1z,3 w 6 17 x \
8 18 y @1kn,2 -41 @1ks,6 9 y @1kn,2 -b @2,1 @1ti,5 9 18 y @1kn,2 @1fn,3 @1ks,4 9 y @1kn,2 -b @pq,2 @5,2 @n,3 8 18 z @16,2 -o @2,1 9 @1b,3 @2,1 8 z @1m3,9 \
9 18 z @16,2 -l @16,2 @1m3,5 z @1m3,3 @n,2 @5,2 @n,3 x 8 19 y @1kn,2 -1n @1k0,2 @1m3,5 y @1m3,b y @1ks,4 9 @1m3,5 y @1m3,9 9 8 19 z @16,2 -o @1b,4 6 @5,2 \
z @1b,9 9 19 z @16,2 -l @1b,7 z @1b,a 17 x f 18 y @1kt,2 -26 @1ky,6 9 y @1kt,2 @4o,3 @1m3,6 y @1ky,4 9 @5,2 @1zg,3 y @1kt,2 @n,3 @1m9,7 z @16,2 -o @j,2 \
@1m9,5 z @1m9,4 @1b,3 @vu,4 z @1m9,9 9 z @1b,5 @1a,2 x f 19 y @1kq,2 @sn,2 @1m6,4 @3f,2 y @1kv,7 @1z5,4 y @1kv,7 @wq,3 y @1kv,3 @i,2 @5,2 @3x,3 f 19 z \
@16,2 -p @16,2 @1b,5 z @1b,5 @n,2 19 z @13,2 @tk,2 @18,6 z @18,5 @k,2 6 17 10 8 18 11 d -lmlou -25 @2,1 8 @5,2 7 @2,1 9 11 d -lmlvz -b @2,1 9 @2,1 7 @k,2 \
e -lo09a -c @2,1 9 e @i,1 6 @5,2 11 e @g,1 -a @2,1 8 @k,2 8 18 12 @f,1 -f @2,1 f 12 @a,1 -1 @2,1 f @b,2 @v,3 g @b,2 -2 @2,1 g 10 8 19 11 d -lmm34 -1f \
@2,1 9 @2,1 7 11 -lmma9 -2 @2,1 f @e,2 e @a,1 -c @e,8 g 8 19 12 @a,1 -g @2,1 g 12 @c,4 @b,3 @p,2 @b,5 f 17 10 f 18 11 g @1u,1 -1z @2m,2 @2,1 @h9,3 @1z,2 \
-lo0gf 9 @2,1 @38,3 @c,1 -d @2c,2 11 @9,1 @d,2 g @2o,4 -g @2o,3 @c,4 @2z,5 f @b,2 -1 @2,1 f 10 @2l,3 @1t,1 -1e @2,1 f @2i,5 @b,2 -lo0nk -c @2,1 g @b,5 f \
@2t,d @n,2 @b,7 13 @3gk,4 14 y @1hw,3 -58 @1hw,7 @1i7,c @ta,3 @t9,2 @t7,2 @1i7,4 y @1i7,n y @1e8,4 @z,5 q 14 z @1k6,4 @1o,4 @1rz,2 e @1z,9 @sv,4 @1z,3 g \
z @2lx,3 @v5,3 @1z,l e 16 z @1z,2 @2y,2 @z,4 g x r 14 y @1hw,3 -1y @1i7,h e @30,7 @1h8,3 g 14 y @1hw,3 -14 @o,7 @1i7,c @z,7 @1j6,3 r 14 z @1o,3 -18 @p,7 \
@b,3 @10,9 @30,3 @10,2 z @10,2 @3z,4 @1z,e @2y,5 @59,3 @z,5 g @z,2 @2y,3 p 10 q 14 11 s 15 -lpe16 -27 @pc,3 @5,1 @qm,3 @b,3 @rm,4 @b,4 @rm,b @z,2 t @j,2 \
-14 -lpe8b @o,4 @5,2 @b,3 -7 @b,4 -6 @5,2 @z,5 g @z,2 @rl,3 q 14 12 s @r6,2 -18 @1o,4 @rm,3 @b,3 @rm,4 @1z,5 @rm,9 @sl,3 @1o,3 -15 @z,5 @1o,1 f @b,3 \
@2y,2 f @1z,6 @wq,b r 14 11 u @l,2 -20 @w,2 @q,5 @b,3 @30,7 f 16 11 -lpefg -a @2,1 @3z,8 v @3z,a @b,3 -8 @b,7 @z,5 g 11 -lpeml -2 @2,1 g r 14 12 @1o,3 \
-19 @p,7 @1z,c 12 @1z,4 @3z,7 @1o,3 -15 @o,7 @1z,c @z,4 g 12 @1x,1 -1 @2,1 f w p 17 x q 18 y @p3,1 -43 @1im,2 y @1im,5 @b,2 @1m9,3 @b,2 @1ol,3 q 18 z \
@1im,3 f z @n,5 @b,2 -c @1ix,2 @b,2 @n,3 x q 19 y @1kt,2 -1f @1lg,4 y @1hr,4 19 y @9,1 @1od,3 @b,4 g q 19 z @a,1 -g @1ie,2 z @1ip,5 @b,2 @1ip,3 @b,5 17 x \
r @2f,3 -1z @2q,9 -jy79q -c @2,1 g @2q,5 r @2q,n r @2c,3 @2p,2 g @2c,5 @b,3 @20,3 @b,5 r @2n,5 f @2c,2 -1 @3a,3 @2n,a p 17 10 q @ns,3 -27 @n5,2 @ns,2 \
@n5,3 @b,3 @qf,3 @o3,5 q @o3,l g 10 q @ns,3 -1f @2,1 f 11 -lo0up -1 @2,1 @o3,4 -d @o3,3 @9,1 -2 @b,2 q @ns,3 -g @c,2 12 @c,2 @ns,1 h @b,3 @n,3 @b,3 @n,2 \
17 10 r @2c,3 -20 @2c,7 @2n,5 @2y,5 @5b,3 @2c,2 -h @2n,4 @c,3 @b,3 @rd,3 @2n,6 r @2c,3 -1g @2c,7 @qq,7 @b,4 r @2n,9 @2,1 @2n,b h 1 2 1a 4 5 1b 7 1c 9 a \
-i9qgz -bi @2,1 @5f1,5 d 9 @8,1 -n @8,2 r @8,2 1c 9 c @a,1 -t -k0y0z @5b1,7 @b,2 -n @b,7 7 1d @x,2 -1f b -i9qv8 q @x,1 e @8,2 -o @8,2 r -i9r2d d 1d @15,7 \
-k0yf8 @u,2 e 9 @8,1 -o @8,2 r -k0ymd e 1b i 1c 9 j @c,1 -1r @1g,6 e @b,3 -o @1r,7 1c 9 k @a,1 @19,2 f @2e,6 @b,2 @n,7 e i 1d @10,3 -1h @o,3 @1x,3 d \
@1b,7 @b,1 e @20,1 @2k,3 @1b,4 @2k,7 @1b,6 @b,2 @2n,2 5 1b m 7 1c @5bn,2 -3f @5bs,4 4 @5,2 1c @570,2 @3vq,2 @5bs,3 3 @3v8,2 7 1c @5bk,2 -x -i8dah @5bp,3 \
3 @5,2 1c o -jzknc -2 c @7,1 d -jzkuh f @8,2 -b @5,1 e m 7 1d @19,2 -1g @1e,7 1d @5d6,4 @58j,3 @1e,4 1d @1e,7 4 @17,2 1d @1e,3 @16,2 @5,2 3 @5,2 1b m i \
@2f,3 -1r @11,7 @b,3 @1c,8 i 1c @59h,3 -x @5dt,2 j @10,1 @40l,4 @2i,2 @8,2 e @2,2 1c o k @a,1 -g @k,2 @59p,6 @8,1 -c k @k,3 f m i @2u,3 -1w @1i,7 @35,b i \
@2u,3 -x @2u,4 4 @5,1 @35,4 -1 @35,7 4 5 1e 7 1f @9g,2 -4l -i9qv9 r @5,2 -a @5,2 1f @97,2 -g @97,5 @9f,3 -k0yf9 r 7 1g 9 -ib51f -12 @q,3 @5,1 @q,3 1g \
@q,3 @i,2 9 -k2clf -a @5,1 s 1e i @13,3 -1f @13,2 s @8a,2 @ai,5 @8,2 e 1f @87,3 -v @95,5 @1n,4 -p @8,2 t @8,2 i @1f,3 -1i @1a,2 @1f,2 -b @5,2 @b,3 -h \
@l,5 @e,2 -p @e,2 5 1e m 7 1f n -i9r9i -32 -i9rgn d @5,2 4 @5,1 e 1f n -k0yti -3 @4m,3 @5,1 4 -k0z0n d 7 1f @7m,2 -w @7m,2 o -i9rns @7r,2 e 1f @7r,4 d \
@4x,4 e m 7 1g -i9r9j -1h @2,1 i 1g @10,2 b @10,1 e -k0ytj 3 7 1g @x,2 -i -i9rux @12,4 @5,1 e 1g o -k0z7s @12,4 @5,1 4 -k0zex e 1e m i @23,3 -1t @23,6 \
@2e,b e i @23,3 @70,5 @6p,3 @2e,5 @8e,3 @b,3 m @29,4 -1i @v,2 @5,2 3 @5,1 f @b,3 -3 @b,4 @1b,4 @2c,3 @1b,4 @2c,4 @2n,5 @b,3 3 @b,1 f 1a 4 w 1b x 1c 9 y \
1h -jzjgj -5a @4ku,2 @5,2 @4mv,6 @4ms,4 @6o,2 @gr,6 e 1c 9",
  "z @o,2 -u @4li,2 @t,9 f 9 z 1i @s,1 -q @2,1 9 1i @h,2 @5,1 @h,6 x 1d @1c,3 -1j @1c,7 @1n,5 @hf,4 @b,2 1d 9 z @a,1 -u @if,4 @c,2 f @b,3 @1g,2 @n,5 f 1b \
10 1c 9 11 1h -lqr0j -1t @2,1 9 @5,2 6 @4ij,2 @4gl,2 6 @4ia,2 9 11 1i @a,1 -q -ls5kz 9 @5,2 6 @5,1 @h,6 1c 9 12 @u,2 -u @u,2 @z,4 9 @i,2 5 @4i7,4 @u,2 -r \
@z,5 @h,7 10 1d 9 11 @g,1 -1k @2,1 f @d,2 @4k1,2 @1t,3 @9,1 @1s,2 f b -ls5z8 @b,3 1d 9 12 @a,1 -v @n,4 @4iy,2 e @b,3 @1g,2 @n,3 @b,3 w 1b m x @hp,3 -3i \
@4g8,2 @5rf,2 f @8,2 -c @i3,4 @4g2,2 -1 @4g2,7 @5s4,3 @8,2 @p,3 x 1c o y @94,1 -1c @hs,2 @55x,7 @ht,2 @b,3 @in,2 @9p,2 1c o z @if,4 @4ga,7 @n,4 z @n,4 m x \
@i7,3 -1y @i7,6 f @ii,b x @ii,4 @1l,2 @jg,3 @mq,5 @lq,4 @1c,2 f @e,4 -c @lt,4 10 1c @4et,3 -1t @4et,5 @2,1 g n @8,1 -d @5,1 f 1c @6,2 -2 12 @7,2 @2,2 @e,5 \
@w,2 @4ee,3 -x @4hc,9 -lqs7c -c @2,1 @b,5 g 1c @4ee,3 -h @4ee,4 0 @n,3 @m,2 @5,1 e m 10 1d @1d,2 -1k @1d,1 e @5,2 3 @1i,2 @b,3 -2 @b,7 @n,2 @v,2 -y -lqseh \
@10,3 3 @5,2 @b,3 -2 @b,6 e 4 w 1e x 1f @bm,3 -4t @t1,6 f @b,3 @ba,2 @ki,3 @b,2 @ku,3 @bm,2 @ku,2 @n,3 f @k1,3 @bx,4 @n,6 x @km,3 -1j @km,7 -q @km,1 t 1g \
@r,3 -h @r,6 f @p,2 -q @p,4 f 1e 10 1f @am,3 -1v @am,5 -ls66d f @b,3 @aa,6 @b,1 @2b,3 @ax,4 e @c,4 @ce,3 @n,9 10 1g 9 @c7,2 @a,2 t @l,3 @k,2 -ls5z9 u @e,3 \
-i @e,2 u @e,7 w 1e m x 1f @8z,2 -35 @km,4 @9f,3 @b,3 @kx,2 f @b,4 e x @kx,8 @n0,3 @kx,a f m x @km,3 -1k @kx,a -2 @b,7 x 1g @1b,6 @km,2 @10,2 @b,3 @kx,5 \
@1m,3 1e m 10 1f @82,2 -1v @a0,3 -ls6di @87,3 @b,3 @8i,2 @ab,3 2 @8i,3 1f @82,2 -x @82,2 @8i,5 @b,3 @8i,7 f m 10 1g @16,2 -1l -ls6kn @1b,3 2 @5,2 @b,3 \
@1b,4 @1m,2 @b,2 @n,2 @9t,6 -ls6rs @10,3 @b,3 @1b,8 2 1a 13 @16t,4 14 a 1h -i6yx7 -8v @2,1 8 1h @3iu,2 6 @3kn,c f @3kn,2 -2 @3kn,2 14 a 1i -i8dhn -11 @2,1 \
8 1i @t,4 e @8,1 -5 @q,3 3 @q,4 @3mc,3 1c 14 c @1f,3 @3ld,7 e @b,2 @3ke,h @3de,4 c @1l,3 -12 @z,3 -i8dhm @2e,3 @b,2 @3fd,5 -jzl1m @1u7,4 @3pc,b 1d 14 a 1j \
@2h,1 -1v @2,1 9 @5,2 6 @2w,2 @2o,3 4 @3o1,7 14 a 1k @g,1 -12 @n,2 @5,2 @n,2 9 16 -i8dvw 3 @k,2 e @2,2 1d 14 c 1j @24,2 -17 @3u,4 @8,2 @21,1 6 @21,2 \
-jzl1n -5 @23,3 3 @32,9 @1e,4 8 1k @l,1 6 @2,1 9 16 c @1f,1 4 -jzlfw @2q,6 @1at,3 14 j @4g,3 -26 @4g,7 @b,3 @3j5,5 @3jg,3 @3j5,8 @3k4,5 @4g,3 @21y,7 e \
@b,3 @1yy,9 @3k4,a 1c 14 k @1o,3 @3k4,2 @3j5,6 @1z,8 @3j5,b @3k4,5 @1z,n @3k4,9 g i 1d 14 j @5a,3 -1x @7g,7 @b,3 @7r,9 @3z,c @5j,2 -13 @5j,2 @5o,6 j @5m,1 \
4 @3n,6 g 1d 14 k @1c,3 -19 @2d,3 @1n,6 @2o,5 @1n,5 @3n,c @1n,6 @81,8 @q,2 @1q,3 @q,5 5 1b 17 7 1c @3jz,3 -41 @3jz,7 @b,3 -a @b,7 @n,2 @3ka,6 @3jz,4 @b,3 \
-a @b,7 7 1c 19 a -i7040 -1d @2,1 @3ka,8 @9,1 -b @b,3 -i70b5 -2 @2,1 g @n,2 c @a,1 -g -jy7o0 @3ka,8 @n,2 @b,1 g c @n,2 @b,2 17 7 1d @2c,3 -1w @2c,4 -1 \
@2n,5 @3mx,8 @n,2 @2n,7 -1 @2n,5 @3mx,5 @b,3 7 1d @2c,3 -1e @2c,6 @2n,4 -a @b,7 @n,2 @2n,6 @a,1 -1 -jy7v5 @2n,6 @b,6 1b 17 i 1c @3iz,3 -27 @3iz,3 @1o,1 \
@21,4 @3ja,6 @9,1 @4o,2 g @n,2 @3iz,2 -h @1ya,2 k @c,4 @b,3 @1yl,2 f @b,2 @y,3 i 1c @3ja,8 @1xb,4 j @1z,1 @21,3 @b,5 @n,2 @3iz,2 @1xy,3 @3iz,2 @n,4 k @n,4 \
@b,5 17 i 1d @2c,3 -1y @20,2 @2c,4 @2n,9 @20,3 @n,2 @2c,2 @5b,3 @2c,5 @3lx,7 @2n,5 1d @2c,3 -1e @2c,3 @4b,1 @4o,4 @2n,6 @b,4 @n,2 @2c,2 @5b,3 k @n,5 @2n,6 \
@b,3 g 13 @1kb,4 14 a @iq,1 -55 1l @3,1 @jl,2 @k4,3 4 -i8e31 d @e,3 -n @2,1 f @b,2 c @b,1 e @q,2 c @o,2 -t @o,2 1l @dv,5 @du,1 3 @j,3 -jzln1 @k3,3 @k2,2 \
1m @f,1 @cm,2 @h,3 4 @e,1 e 7 1g @1c,3 -1h @1c,7 @1n,5 e @b,2 d @b,2 @n,2 @13,2 -u @10,1 f @10,2 d @10,2 @b,3 -o @b,7 @1lz,3 14 j @27,2 -1t @2,1 8 @5,2 7 \
@5,2 @1v,3 @g4,2 e @gr,4 @2a,2 @f4,3 @5,2 @2w,5 @2f,3 1f 14 k @x,2 -t @12,9 5 @11,2 14 k @u,2 -p @z,9 5 @z,2 i 1g 14 j @b,1 -1j @2r,8 @b,2 @2r,8 @n,2 k \
@a,1 @3e,5 @4s,2 @1h,3 @1g,3 @b,6 5 1e 17 7 1f 18 @dj,1 -3n @e4,2 d @ef,3 -i8ea6 -a @7,2 @e,2 @dy,2 -1 @gl,6 g 18 -jzlu6 -b @8,2 e @e6,3 1f @e6,l g @n,2 \
@dv,2 -h @e6,c @gt,4 @8v,2 17 7 1g @23,2 -1x -i8ehb d @5,2 5 @5,2 @b,2 @1x,1 -1 -jzm1b e @5,2 4 @5,2 7 1g 19 @10,1 -z @x,1 e 19 -i8eog 4 @5,2 @b,2 @19,1 \
-1 @19,2 d @19,2 19 -jzm8g -b @5,1 e 1e 17 i 1f @cm,3 -1u @fk,8 @3c,2 @5,1 e @h,2 @cg,2 @3t,3 @cr,6 @cq,2 @h,2 i 1f @ca,3 -z @cl,c g @b,2 @33,3 @n,2 @ca,2 \
@3q,2 g @ca,2 @c,3 @2e,2 -c @s,2 17 i @39,3 -1k @39,4 5 @5,2 @b,3 @5m,2 @b,6 i @39,3 -10 @1n,3 @36,1 4 @36,2 @3k,4 @6,2 @5,2 @b,2 f 1a 13 @1pq,4 14 y \
@tk,3 -5e @tv,c @2su,7 @2ut,4 g @2vs,7 @tk,3 @2tt,8 @tv,c @2vs,a 1c 14 z @1o,3 @2vs,5 @1o,2 f @12k,a @2vs,a @1z,3 z @1o,3 -15 @1z,c f @1a,5 @z,a f x 1d 14 \
y @tw,3 -1z @q,3 @t8,1 @3o,3 @b,3 @3z,4 @b,3 f @30,b 14 y @u2,3 @3z,3 @u2,2 @ua,9 @t,2 @ua,2 @4s,3 @t,3 1d 14 z @1i,3 @w0,4 @2u,4 @w0,7 @3t,9 @2ym,3 @1t,4 \
z @1l,3 @3t,2 f @1l,1 -6 @8,3 7 @1t,5 @t,2 @1t,3 @t,5 @1u8,3 14 11 1h @2s2,2 -29 @2vg,7 @b,3 @2vg,f @2si,3 g @z,2 1i @2th,7 @2t6,3 @b,3 @2th,2 @1a,5 @z,c \
1c 14 12 @1o,3 -1a @1z,j @2uh,a @z,2 @1z,8 @o,3 @1z,6 -lpe17 -6 16 @t,1 5 @t,2 e @1t,2 10 1d 14 11 1j @k,2 -21 @2j,7 @b,3 @v,2 e @v,1 -5 @2r,3 4 @2y7,4 \
@3q,5 1k 15 -lqslm -16 @r,2 -lqsln -6 1k @3,1 7 @2,1 9 @1l,2 4 @2b,2 1d 14 12 @16,3 -v @21,4 1j @3,1 7 @2,1 @l,3 5 @25,2 @k,2 1k @a,1 -q @x,2 @5,2 @12,5 \
@h,2 f w 1b 17 x 1c @2ut,3 -3q @2ut,3 @uj,2 @4m4,3 @2v4,4 f @b,2 @hg,3 @n,2 z @uj,3 @2ut,6 @b,3 @n,2 g z @xh,4 x 1c @2v4,d @hc,2 @b,7 @n,2 @2ut,2 -h \
@2xr,f @x6,2 g 17 x 1d @2c,3 -20 @2c,7 @b,3 @wj,3 @b,4 g @n,2 @2c,2 @zt,3 @2c,5 @2n,c 1d @2c,3 -1f @jy,2 @2n,9 @b,3 @k9,4 @n,2 z @x6,4 @2c,5 @b,3 @n,3 z \
@n,4 1b 17 10 1c 18 11 -lpetq -2a @2,1 @2v4,3 @2uh,4 @b,2 -d @b,3 -lpf0v -1 @2,1 @12h,3 12 @a,1 @2v4,9 @m,2 @h,1 @1z2,3 @2un,3 -10 @2uy,f @2xw,3 @n,2 \
@2un,2 -h @c,2 @b,2 19 @5,1 3 @5,1 @3o8,3 1d @1x,3 -1m @1x,7 @1l,2 -c @5,1 e @h,2 @6,1 @b,2 f @5,2 3 @1w,3 1d 19 11 -lpf80 -10 @2,1 @1l,6 19 @8,1 -c \
-lpff5 e @h,2 @6,1 0 @b,1 e @5,2 4 @1n,2 13 @1zb,4 14 y @wt,2 -4y @wc,2 @10c,7 4 @iu,4 @wy,4 8 @5,2 @xf,2 @xx,5 f @z,2 z @u,2 -v @z,4 @i,6 @i0,4 @u,2 -q \
@xx,6 a @z,5 x 1g 14 y @b,1 -1l @2,1 g @xm,4 @1t,3 @t,3 @b,3 @xa,3 @n,2 z @1m,3 @n,7 @b,2 @n,7 @20b,4 14 11 1l @cy,1 -1w @d0,2 @5,2 @e7,8 @h,2 1m @a,1 \
@dm,3 @g,2 16 -lqszw @g3,2 @115,3 12 @r,2 -v @f,5 @t,1 @f,2 @hb,3 @9,1 -r @2,1 g @q,4 @1v6,3 14 11 @b,1 -1m @d,5 -lqt71 @1h,3 @o,7 @b,2 @n,2 @10,2 -w @c,4 \
f @n,3 @1b,8 @b,2 w 1e 17 x 1f @we,2 -3r @cj,2 @107,2 g @8,2 -c @x3,4 @x2,2 @wx,4 3 @5,2 x 1f @c1,3 -10 @c1,4 @18k,3 @wa,4 e @h,2 @va,3 f @va,4 e 17 x \
@wa,3 -1l @yk,4 @zu,3 @b,2 @1h,5 @b,1 @1h,4 @wl,7 @wa,4 @b,3 @d0,2 @b,6 1e 17 10 1f @ab,2 -1w @ag,7 @b,3 @ar,9 1f @a5,2 -10 @ag,1 f @aa,3 @5,2 @b,3 -1 \
@b,4 3 @5,1 @39k,3 1g @v,2 -1n @10,3 -lqte6 @10,3 @b,3 @1b,4 @b,1 4 @1b,3 1g @1b,a @b,3 -2 @16,2 @1b,5"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block031
