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

/-! Deterministic central-range partition subtree with 1583 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block030
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (3 / 8), (616071428571 / 1000000000000)], ![(5067 / 6400), (7 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4905, "1g 1 d w 2 40l3e3nt 6dp3394w 0 1iz 1z4 1 p 1s 2 3z1py8zf @9,2 f33 jr4 1 1d 3k 0 tzj 13i8 1 2p 74 1 2r 74 0 uct 13i8 2 zkib2wt 1lf9rta8 2 \
1zwpc35t 36ujjmkg 1 1f 3k 1 2t 74 1 2v 74 0 fgd jr4 0 uq3 13i8 0 v3d @o,2 7xbr6kmn cre66i9s 0 1qdd 270g 2 1ldfbont 2jvmu3nk 2 80ei29zf @9,1 2 1mg6qdqh \
@6,2 82pk81zz @f,2 1ow9 @f,2 41qmgzo3 @1u,1 2 85sb3rcr @f,2 439zwuch @6,2 2195lgi5 @1f,1 0 1p9j 270g 0 1pmt 270g 1 5d e8 1 5f e8 1 5h e8 1 5j e8 0 cef \
fsw 2 108qfrkz @26,1 1 5l e8 1 5n e8 1 5p e8 1 5r e8 1 r 1s 1 1h 3k 1 2x 74 1 2z 74 1 1j 3k 1 31 74 1 33 74 1 5t e8 1 5v e8 1 5x e8 0 1 2 3 4 5 6 7 8 \
-epwsl 18u @2,1 g 8 -gh4cl a @2,1 f 7 9 @9,1 -a @b,2 9 @b,3 g 6 a 8 b -gh4cj -l -gfq6d n @5,2 -8 @5,1 o @b,3 -d @6,2 @b,4 n a 9 @7,2 -y -gh4qt @c,4 @5,2 \
@b,3 -e @b,7 5 6 c 7 -eoj0n -2v -gfqkn q 7 -eojex -4 -gfqyx r c 7 -epxl3 -i -gh553 r @b,5 6 c a @l,1 -s 8 @o,2 @2,1 g a 8 @e,1 -j @2,1 g @5,2 b @5,2 c a \
@u,1 -z 9 @i,1 r @k,3 9 @k,4 @5,2 @k,3 4 5 d 7 e @3g,1 -3q @3i,2 e @3i,4 7 -erbd1 -a f -giix1 q @2,1 g d a e @2n,2 -m @2s,7 @b,3 @33,8 a f b -giiwz @3q,4 \
@5,1 @c,3 f @n,4 p @b,2 -9 @5,2 5 d @3f,3 -2x @3f,3 -epxzd -3 -gh5jd q @b,3 -h @b,1 q @b,4 r d @36,3 -t e @d,2 @2,1 h a @d,1 -k e @31,1 s @5,1 @3n,5 \
@14,2 @e,2 -3 f @u,2 @2,1 h 3 4 g 6 h @6d,3 -4f @6d,6 o 8 b -i8bwj -d -i6xqd o @5,2 -8 @5,2 h @6d,3 -z @6o,9 @i,1 -e -i8cat p @5,2 -9 @5,2 6 i @10,3 -19 \
j -i6xqc o -i6xxh c @8,2 -l @8,2 p @8,2 8 b k -i6xc3 -p @2,1 d @c,2 b @c,1 d b k @l,1 -m @2,1 e @b,5 i @1i,3 -1d j -i8cas @x,3 @15,4 @8,2 -i8chx d 9 @u,3 \
-r @u,7 @15,7 @n,1 @b,3 g 6 c h @8a,2 -3a @7q,2 8 l -i6y4m b -i6ybr c @5,2 4 @5,2 h 8 m -gfqyw -v -gfr61 c @5,2 4 @5,2 8 m -i6yiw -1 -i6yq1 d @5,2 4 @5,1 \
c c h @8v,2 -1c @15,2 9 @15,4 d @15,6 9 @10,2 -w @15,4 5 @5,2 9 @15,4 c @15,5 6 c i @26,3 -1l @26,7 @b,3 -1 @1c,4 3 @5,2 i @26,3 -w @11,6 d @2h,4 k \
-i5k5l c @2,1 e @8,2 -a @e,2 c i @2f,3 -1d @1e,7 @b,3 @1e,5 @b,3 i @2f,3 -v @2f,7 @2q,5 @3v,6 4 g d h @bd,3 -48 @bo,9 @83,9 h @bd,3 @8q,4 @bo,3 p f @i,2 \
-f @n,3 -i9qgz -8 @5,2 d i @10,3 -1b @7d,5 @8,2 -m @8,5 e @7l,7 @c,1 c @c,1 @85,3 @k,3 q @k,2 i @1f,3 -1e @1a,1 q @1f,2 @22,3 @b,3 -e @1d,6 @e,1 @t,5 c g \
d c h @cv,2 -3b @cv,2 e l -i8cp2 @8b,4 @5,1 4 -i8cw7 d h e @76,7 @8b,2 d @5m,3 -2 @8b,9 f @13,1 -1c @15,2 f @10,2 a @10,2 -i8cp3 4 h f m -gh5jc -j @12,2 \
@dv,1 4 f m -i8d3c b @z,3 @5,1 4 -i8dah d d c i @20,3 -1o @6g,3 @20,3 c @b,3 @6r,4 @5,1 3 @1b,2 i @20,3 @85,2 @20,6 @b,3 @6r,7 d c i @26,3 -1e @v,2 @1b,5 \
@b,3 -1 @b,4 @1b,4 @2c,3 @1b,4 @2c,4 @b,3 @3m,4 @b,4 2 3 n @o5,4 o -eojt7 -88 -en5n1 n @5,2 -7 @5,2 8 o -gfrd7 -c -ged71 n @5,2 -7 @5,2 7 9 @i,2 -y \
-eok7h @n,3 -6 @5,2 9 @i,2 -d -gfrrh o @n,3 @5,1 n 6 a @10,3 -19 @10,6 o 8 o p -gecsr -d @2,1 e q -ged70 a -gede5 c o p @i,1 -j @2,1 d @b,5 a @1c,3 -1b \
@1c,7 9 @o,3 -c @2,1 @z,9 -k @b,3 -gfrrg a -gfryl c 5 6 r 7 8 -en61b -3d @2,1 h 8 -gedlb b @2,1 g 7 8 -en6fl -l @2,1 h 8 s -gedzk b -gee6p b @5,2 5 @5,1 \
c r 7 9 @r,1 -1a @t,2 9 @t,5 9 @t,4 9 @t,7 6 @5,2 6 r a 8 t -gedla -1k -gedsf b @5,2 5 @5,1 c @b,3 -1 @6,2 @b,5 a @1u,3 -x @1u,7 @b,3 0 @6,2 @5,2 4 @25,3 \
a 9 @v,2 -1b @10,7 @b,3 @1b,9 @2c,3 @1b,2 @10,3 @1b,2 b @b,3 @1b,5 @1m,3 n @rz,4 @6v,2 -45 @70,4 -7 @5,1 o e @70,4 @6n,4 @5t,2 7 f @7n,6 -epydn @n,3 f \
@7n,6 -gh5xn @6b,3 d a @10,3 -1a @6o,6 @1b,5 @6a,2 o @6a,2 @8,2 -k @8,5 a @16,3 @7h,4 @16,3 @1h,5 @t,6 @e,1 @t,3 p @7b,3 d r 7 e -eoklr -3e @2,1 h e \
-gfs5r b @2,1 h 7 e @6g,1 -m -eol01 h e @6i,4 @3v,6 r 7 f @r,1 -1a @t,2 f @r,1 a @t,3 f @r,1 -l @t,2 f s -gfsk0 @t,4 @5,1 5 -gfsr5 c d r a e t -gfs5q -1m \
@5p,3 @5,1 4 -gfscv c @b,3 0 @b,4 5 @b,2 a @1u,3 -y @1u,7 @b,3 @60,8 r a f @v,2 -1c @v,2 @10,5 @b,3 -1 @6,1 d @1m,4 d a @2c,3 @1b,4 @2c,4 @b,3 @1b,4 @b,4 \
3 n @vt,4 o u @db,1 -4t @dd,8 u @ce,5 @b,4 8 o v -i5kcr -o w @3,1 e @2,1 8 q -i5kr0 2 -i5ky5 c o v -i6yx7 -k x @e,9 h 9 @16,3 -1c @16,4 b @1h,9 @dv,2 \
@b,2 9 @13,3 -p y @3,1 e @2,1 @13,3 3 @1h,6 z @e,5 -i6zbg @1h,3 6 i 8 o 10 @2a,2 -1l @1w,2 @5,2 6 @21,3 10 @22,2 @2,1 e 10 @o,1 -2 @2,1 e o 10 @2j,2 -y \
@i,2 @5,2 @n,8 f @n,5 8 o k w 11 -i5kcq -13 -i5kjv c @5,2 -4 @5,2 @b,3 -6 @b,6 d q k @y,1 -b @10,2 k @1n,5 k x @j,2 -z @j,2 @5,2 -5 @5,2 @b,3 -7 @b,7 \
@z,3 -a @2m,2 @z,4 f i 9 o 10 @44,2 -1s @3q,2 @5,2 6 @2,1 9 @3b,a f o 10 @4d,2 -z @n,2 @5,2 @n,2 @3b,3 @4j,1 3 @3y,7 9 o k y 11 -i6yx6 @3b,4 @5,1 @3b,3 y \
@3b,6 @b,3 @2c,b e o k z @j,2 -z -i6z4b d @5,2 -5 @5,2 @b,3 @3b,4 @z,2 @b,1 c @z,5 @4a,6 g 6 r h @jd,3 -3t @jo,9 v -i5l5a 0 @2,1 e v -i5lcf -2 @2,1 e \
@b,3 -a @2,1 f @b,2 -3 @2,1 f h 8 s u @ca,1 -1c @2,1 f u -gczm9 -3 @2,1 e @b,3 -9 @2,1 e u @bi,1 -2 @2,1 e 8 s v -i5ljk -e @2,1 e v -i4769 -2 @2,1 e @b,3 \
-9 @b,3 -i5lqp -2 @2,1 e r h @kd,3 -1q @kd,4 4 @ko,4 @2b,9 f @2b,5 @2m,6 h 9 @20,3 -1b @20,7 @b,3 -a @2m,3 @b,4 9 @20,3 -f @2,1 f @20,2 -3 @2,1 f @b,3 -a \
@b,7 6 r i 8 t 10 @1o,1 -21 @41,2 10 @4c,5 @b,2 @21,3 @b,4 f 8 t k @a,1 -f @n,2 k @4o,4 @b,3 @n,3 @b,2 @n,3 i 8 s 10 -i46z4 -1c @2,1 e 10 @4c,3 f s 10 \
@1z,1 -b @21,2 @b,4 e 8 s k @l,1 -e @n,2 k @n,5 k @2o,3 @b,6 r i 9 @2c,3 -1s @2c,6 @2n,6 @2y,6 9 @2c,3 -e @2c,7 @b,3 -b @2y,4 @2n,4 9 @2c,3 -1d @2c,3 \
@6o,4 @b,3 @4o,3 @b,5 9 @2c,3 @5b,3 k @c,3 @2n,4 @3a,3 @b,5 n @16q,4 @hv,3 -4r @hv,4 b @on,3 @i6,8 @b,1 d e @hs,3 -q 12 @hs,3 9 @hs,3 -i6zil @i6,5 @d,2 \
@b,2 b @b,2 h f @13,3 -1d @1e,f @b,3 f @1e,4 @2,1 f @10,2 a @10,1 d @b,3 -l @1b,6 d d i @ir,3 @21,2 -1o @21,2 @5,2 5 @g3,4 @27,2 @2,1 f 10 @o,1 @je,5 13 \
@g3,4 @5,2 @g3,4 @g2,2 @k,2 d @2,1 e e o k @13,2 -14 @g,2 12 @eq,2 6 @f6,7 q k @s,1 -a @2,1 @fu,3 -1 @fu,4 @19,2 -10 @1w,2 13 @t,4 @gn,4 @t,9 @1l,1 -1 \
@1n,2 i @ic,3 14 @iz,4 @5,2 @29,b o 10 15 @1f,4 @5,2 @k,6 @j,2 f o k @x,2 -r @i,2 14 @1s,2 5 @1s,2 @8,1 -4 @1u,3 3 @1u,7 o k @18,4 8 @18,4 9 @n,b g d r h \
e @fp,2 -3v @u7,5 @5,2 @hu,4 @i5,a -i6zpq -a @2,1 @i5,3 @fu,4 @fj,4 @i5,4 @fh,1 -3 @2,1 f @fu,b @hu,4 @fu,g @i5,5 @v7,3 -1r @vi,9 @1x,1 -1 v -i6zwv d \
@2,1 e @8,2 -a @8,4 f h @1u,4 -1d @1u,7 @vj,2 -9 @8,2 c @8,2 @1r,4 @22,5 @d8,4 v -i7040 -9 @2,1 @k7,5 f d r i @ey,4 -23 @hw,9 @1w,2 @b,7 e @hw,8 @f9,f \
@ey,4 @f9,i f e @f9,5 e @f9,8 @hw,4 @b,4 r i f @2c,3 -1t @6f,2 10 @48,1 @2n,7 @b,5 @4l,2 f t k @a,1 -g @c,2 @2n,7 @n,3 e k @n,4 i @k8,4 @2n,7 @b,3 @4m,1 \
@2n,5 @71,3 @2c,4 @hw,j 1 2 16 4 5 17 @20m,2 -ai 18 @20m,4 @20u,3 19 @8,3 h 17 a 18 @1oe,2 -n -gijb9 @1oj,4 @5,1 p @b,3 -f @6,2 @b,5 a @u,2 -z @12,2 19 \
@c,2 a @h,7 5 17 c 7 -erc5j -2y -gijpj @20o,5 r @b,3 -i @b,3 -ercjt -3 -gik3t r 17 @207,3 -u @207,5 18 @3,1 @20l,5 @o,1 -z @q,2 a @o,1 -2 19 @20l,4 4 5 \
1a 7 -espxh -3u -gjxhh q @5,2 7 @5,2 1a a 1b @2a,1 -7 @7,1 h 1b @2c,6 -gjxhf @2t,4 1c @f,1 -z @2,1 g 1c @c,2 @h,2 q @8,1 -9 5 1a c @1m,1 -28 @2c,2 o \
@2c,2 c -gjy9z -i @8,2 p @8,2 1a @26,3 -w @2,1 s @26,2 @2w,2 s @b,3 -j @b,4 -2 @n,2 16 4 g 17 h @4s,3 -45 @24z,5 @1n,2 18 @1ro,2 @1tm,5 -9 -i9qv9 q h \
@4y,3 -10 @4y,4 @n,3 19 @n,3 @i,1 @n,6 17 i @10,3 -1c @1t7,4 -a @d,2 @1b,4 @1ts,5 @1t7,3 @e,2 i @13,3 -11 @7,2 @q,5 @1e,5 @1u8,4 @5,2 g 17 c h 18 @5z,1 \
-2z @1sm,2 18 -i8cp3 a @2,1 h h @64,2 -j @5q,2 18 @1sg,3 -i8dah c @5,2 5 @5,2 c h 19 @3x,1 -1d @2,1 h 19 @r,1 b -i9r9j h h @6j,2 @t,3 19 @o,2 a @1qh,2 \
-i8d3d 4 17 c i 18 @1rf,2 -1c @1rv,6 d @b,3 -2 @b,7 i @1r,3 -w @y,2 @1rk,5 @b,3 -2 @b,7 c i @1x,2 -1e @1x,1 g 19 @10,2 c @15,3 -i9r9i @15,4 @23,3 @15,8 \
@b,3 @15,8 4 g 1a @8s,4 -4d @8s,4 @66,3 1b @4s,7 @53,2 r h @8y,3 -11 @i,2 @n,3 -gjxvp q 1c b -ib51f -g @n,3 @5,1 -9 -ib5fp r 1a i @10,3 -1e @5s,7 @b,3 \
@o,2 r @1b,5 i @10,3 @6q,4 @5,1 @c,3 @1b,5 r @b,5 g 1a c h @5u,1 -30 1b @3v,1 s @5u,3 1b @9x,1 -j @2,1 h 1b @5p,1 b -i9rnt h @k,3 -11 @j,2 h @af,2 1c \
@c,1 s @e,2 1a c i @x,2 @4u,2 @5,3 @6w,3 i 1b @48,2 -j @48,2 @m,1 4 @8,3 @7s,2 d m -i9rns @4l,2 e c i 1c @p,1 -1f @r,2 @5,2 @w,4 @1f,2 -j @2,1 i 1c @o,2 \
b -i9rux @11,3 2 16 n @hq,3 18 @1pw,2 -81 -epyrx o @1q1,3 @5,2 18 @1oc,2 -e @1ov,5 -gh6bx o 7 19 @i,2 -y @n,4 -8 @5,1 p 19 @n,3 @i,2 @n,5 @ik,3 @8,2 \
@1pv,5 -8 @d,1 p @1b,4 @1pn,5 @1pv,4 -gh6bw @8,3 a @16,3 -1c @o,2 @t,5 @1h,4 @l,3 -gh6j1 @t,4 @e,2 5 17 r 7 18 -eoklr -33 @1ps,2 18 @1ql,5 18 @1ps,4 18 \
@1ps,3 @1n0,2 @1n5,5 r 7 19 -epz67 -1a @2,1 h 19 -gh6q7 a @2,1 i 7 19 @r,1 @1re,2 i 19 @t,5 -gfsk1 @1k,3 a 18 @1p7,9 d @b,3 -2 @1p7,4 @1qi,4 @1r,3 -y \
@y,1 d @1r,5 @b,3 -1 @22,6 d r a 19 @v,2 -1d @10,2 @20,1 5 @8,3 b @1j,3 -gh6q6 @1j,3 a @26,3 @18,2 @x,3 6 @5,2 @b,3 @18,8 n @ln,3 1b @6a,2 -4a @6a,2 o \
-ercy3 @6f,3 1b @6f,6 -giki3 @6f,2 p 7 1c @i,2 -z @72,3 @5,1 -7 -erdcd p 1c @i,2 -f @5w,3 @5,1 -8 -gikwd p @mn,3 @10,2 -1d @69,6 q @b,3 @o,4 @b,4 a @10,3 \
-10 @10,7 @b,3 @1y,2 @b,4 @n,2 5 1a r 7 @5x,1 -34 1b @3v,1 s @2,1 h 7 1b -epzkh -l @2,1 i 1b -gh74h b @2,1 h @k,3 -z 1c @k,5 1c @k,4 1c @k,3 i 1a r a \
@13,2 -1e @70,2 1b @4v,2 b -gh6xb @50,4 @5,1 d a 1b @50,6 -gh74g 6 -gh7bl c @b,3 @50,4 @b,1 @68,5 @1o,2 -1d @15,2 @5,2 b @1t,2 a 1c @j,2 -l @u,1 d @1r,1 \
5 @8,3 b @8,2 @w,3 @5,2 16 n @p5,4 o u @47,1 -52 @2,1 @1ba,8 @ao,2 @b,3 @ay,1 @b,2 d 18 o v -i8dhn -r @2,1 @1az,6 @b,3 -l @b,7 h 19 @10,3 -1d @10,5 @by,1 \
d @5s,2 -l @c6,4 d 19 @18,7 -i8dvw c @1dt,4 @18,5 @b,2 -i8e31 d @qe,3 o 10 @c,1 -1q 1d @1d8,2 @5,1 @18z,6 @e,3 -m @2,1 @1dl,3 @20,3 18 o k @o,2 @19a,2 8 \
@5,2 @18k,4 @t,2 @18h,2 @1ac,4 k 1e @v,1 -10 @2,1 9 @5,2 5 @5,2 @k,7 f i 19 @1i,3 -1u @1i,3 @2a,1 @3t,4 @b,2 @2l,8 19 o k @a,1 -s 1f @o,2 @2j,3 @f,1 \
@2j,2 e @e,3 -n @11,4 @q,3 g 17 r h @e4,3 -3i @ef,9 @184,2 -i6zwv c @5,2 5 @180,2 @g6,4 -y u @7x,2 @2,1 @23j,3 -a @7z,2 18 @17h,3 -1 @17h,3 -i70b5 -2 \
@2,1 f @b,3 -a @2,1 f @b,5 r h @em,3 -1t @fu,3 @em,3 c 19 @1q,4 d @1q,6 @ex,8 @9m,3 19 s @1m,2 @19,2 d @2,1 e @8,2 -a @8,4 f 17 r i 18 @16b,3 -24 @15o,2 \
@16b,5 @1b4,3 @8,2 @1bc,3 18 @168,3 -f @16j,3 @k,5 @b,2 -b @b,7 i 18 @168,3 -1d @34,2 10 @3f,5 @16j,3 @3q,2 @b,2 -1 @26,2 18 s k @a,1 -f @n,2 @16j,7 @9,1 \
-b @b,3 @42,5 i @3r,3 -1u @29,4 @2h,4 @7,2 19 @23,3 -1 @18m,4 @4b,2 @h,3 -b @8,2 @p,3 @lh,3 @2b,f @b,6 19 @20,3 -g @20,7 @b,3 @n,3 @b,5 n @we,4 @cg,2 -4w \
@cg,2 q @co,4 -m @8,5 1b @cd,3 -s @a3,5 @92,2 @co,b h @iv,3 -1e @iq,2 @5,2 -9 @5,2 1c o -i9s23 -f @l,2 q @l,1 e @8,2 -m @8,4 d @x2,3 @ba,3 -1r @17,7 \
@de,7 @b,4 1b @bl,4 @n,6 @bi,c i 1c @10,3 -1f @o,8 10 @1y,1 -n @2,1 @o,5 e 1c @10,3 -t @n,4 d @1y,3 k @n,9 g 1a r h @kp,3 -3k @kk,2 @kp,5 1b t -i8ea6 \
@8v,2 d @5,2 5 -i8ehb d h @l0,5 @jt,4 @b8,2 1b @b3,3 @au,2 @5,2 5 @5,2 r h 1c @16,2 -1e @1b,4 4 @5,2 1c @16,2 -1 @16,2 @1b,6 @l4,3 -z @l4,7 1c s -i8eog \
@1b,4 @5,1 5 -i8evl d 1a r @nc,3 @w,1 -1s @1n6,3 @5,1 4 @11,2 @b,3 @dq,4 @1c,4 i @2c,3 -y @8y,2 @d7,3 @df,3 @7,2 1b @8s,3 @fg,2 @93,7 @h,2 @8,2 @p,3 r i \
@2o,3 -1v @2o,7 @2z,b i @2o,3 -y @2o,7 @2z,b"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block030
