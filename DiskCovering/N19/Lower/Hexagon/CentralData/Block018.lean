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

/-! Deterministic central-range partition subtree with 3040 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block018
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (11 / 32), (616071428571 / 1000000000000)], ![(2653 / 3200), (3 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9255, String.intercalate " " [
  "19 2 40l3e3nt 6dp3394w 0 805 9vk 1 n 1s 2 3z1py8zf @9,2 ftn jr4 1 19 3k 0 19b 1kw 1 2h 74 2 zkib2wt 1lf9rta8 0 1qqn 270g 2 7xbr6kmn cre66i9s 0 1r3x \
270g 1 4x e8 1 4z e8 1 2j 74 1 51 e8 1 53 e8 0 vtx 13i8 0 1rh7 @r,2 7vsdqpy9 @r,2 crp fsw 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 80ei29zf @c,1 1 1b 3k \
1 2l 74 1 55 e8 1 57 e8 1 2n 74 1 59 e8 1 5b e8 0 38l 3y8 0 w77 @19,2 1s7r 270g 0 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl @1l,2 1mg6qdqh @1c,2 82pk81zz @1c,1 2 \
108qfrkz @2o,1 2 41qmgzo3 @36,1 2 85sb3rcr @9,2 2195lgi5 @1u,2 439zwuch @3f,2 1 2 3 4 5 6 7 8 9 -i5irn 1ba @2,1 d a -i5j5w b -i5jd1 c @b,3 -l @2,1 e @b,2 \
a @b,2 7 8 b @a,1 -o c -jwqbn e @2,1 7 a -jwqpw 3 -jwqx1 c 8 b d @r,3 8 d @f,1 6 @2,1 8 @h,5 6 e 8 9 -i6xc3 -1d @2,1 @19,3 @1k,5 @9,1 -l @2,1 @1v,6 e 8 b \
f @1l,2 @2,1 7 f @16,7 @j,3 @19,1 @k,3 g @v,1 -z @2,1 8 g -jy4w3 6 @2,1 @27,3 4 @k,5 5 h 7 8 i @2p,2 -1y @12,2 @5,2 @17,4 i @18,2 @2,1 e i @o,1 -2 @1a,3 \
i @2v,2 -z @3c,2 d j -jwqbm 6 -jwqir @5,3 -5 @5,2 @t,3 -a @t,4 -1 @t,2 7 8 k c @k,2 -13 @k,1 @5,3 @p,3 @6,3 -6 @b,7 a k @y,1 -9 @10,2 k @1t,5 k @1j,3 -10 \
@1o,6 c @6,3 @z,2 @b,6 @z,8 @1z,3 h e 8 i @4j,2 -1s @3c,2 f @2u,4 @1u,7 @2u,2 @v,3 @3n,7 @4s,2 -10 @2,1 8 g j -jy4w2 @3n,4 @5,1 @3n,e e 8 k @1i,3 @3n,8 \
@b,3 -7 @4n,8 @3n,c @1o,3 @3n,4 @1o,4 @b,3 @z,4 @b,3 @3n,c 4 5 l 6 7 m -i5jk6 -3o -i5jrb c @5,2 3 @5,2 7 m b @7,1 1 -jwr46 e b -i456v -2 -jvcqv e @b,3 -b \
@b,3 @l,1 -2 -jwrbb e 6 7 n -i45e0 -19 9 -i45l5 c @2,1 e n 9 -i5jyg -a @2,1 e @b,2 -2 @b,2 7 n b @l,1 -e -jvcy0 e b @c,2 -jvd55 e n b @n,2 @b,7 l 6 e \
@23,2 -1r @28,4 4 @5,2 @1x,4 0 @1x,7 @28,8 -1 @28,3 @20,4 -1a @20,3 -i5k5l -2 @2,1 @2b,8 @b,4 @20,4 -e -jwrig e b @a,1 -1 @2b,5 -b @b,4 -2 -jwrpl f 5 l h \
7 m i @1o,1 -1y @1q,2 i @47,1 @49,4 @b,2 @21,3 i @1z,1 @2c,2 f 7 m k @a,1 -e @c,2 k @n,5 @b,2 @n,3 k @l,1 @2o,3 h 7 n i @3z,1 -1a @41,2 i @1z,1 @41,2 f \
@b,3 -b @b,6 e 7 n k @a,1 -d @c,2 k @c,4 @b,3 @n,2 f @b,5 l h @2c,4 -1s @2c,6 @2n,6 f @b,5 @2c,4 @2n,4 @2c,4 @2n,8 @3a,3 h e n i @4b,1 -1a @4d,2 @2c,5 \
@b,3 @4o,2 f i @4m,1 @4o,2 e e n k @a,1 @5b,3 @2c,2 @5b,4 @b,2 @5b,3 k @l,1 -1 @n,2 3 4 o 6 p @im,3 -4q @ix,3 -i6xqc @ix,a @b,2 -i6xxh d p 8 b q @b,1 -q \
@id,2 q @id,3 8 a -jy5ac @ix,3 d @ix,4 r @i,1 -10 @k,2 r @k,8 @13,2 -jy5hh d 6 s @1i,3 -1r @1t,5 @f,2 @b,3 -m @b,6 c s 8 b t @b,1 -p @19,2 t @17,1 5 \
@19,4 4 @j,3 @19,1 e 8 b u @1t,4 u @1t,6 @k,6 o h p 8 i @2v,2 -1z @i,2 q @gg,3 -jy537 c @5,2 -4 @5,2 @h9,8 @eh,3 8 i @34,2 @h9,2 7 r @t,4 @fa,4 @5,2 a i \
@1n,1 -9 @2,1 @i2,5 f p 8 k @1i,3 -14 @1i,4 @p,3 @b,3 -7 @10,8 @ga,a 8 k @1o,3 -11 @o,7 @b,3 @z,a @1z,4 @kw,6 s 8 i @4p,2 -1t @3n,2 t @2u,h @4h,1 -2 \
@53,3 i @4y,2 @kw,3 u @t,5 @8,1 -5 @q,3 4 @q,7 s 8 k @1f,3 @3k,2 @1f,6 @b,3 @2l,f @y,1 -1 @1q,3 k @1l,3 @3k,8 @b,3 @z,j 4 o l 6 p @ig,2 -3q @hv,1 d @kt,3 \
9 @im,2 @2,1 e p @id,3 @dd,3 @id,5 @kw,a f 6 p @io,m p @io,8 @id,3 @io,b l 6 s m -i6y4m -1s @29,5 @8,2 -a 9 -i6ybr c @2,1 e s m b @a,1 -e -jy5om @26,6 \
@b,3 -b @b,3 @l,1 -1 -jy5vr e 6 s @2h,l f s @26,3 -f @l5,5 @fj,2 @2h,8 @b,3 o l h p @i7,3 -20 @ii,4 @4i,4 @l5,7 @b,3 p @ii,8 @2o,4 @b,2 -c @j5,2 @ii,6 p \
@i7,3 -1b @i7,7 @ii,b p @ii,7 @i7,4 @ii,b l h s @2c,3 -1t @2n,9 @4m,1 @4o,3 @b,5 s @2c,3 -f @2c,7 m k @n,4 @2n,6 s @2n,a f @2n,5 e @b,5 s @2c,3 @5b,2 f \
@2c,2 @n,4 @b,2 -c @b,7 2 3 v 5 w 7 8 x @x0,3 -56 @10s,j x @fw,4 x @gw,4 8 x @xo,3 -11 @10s,j @z,7 @12r,5 y @12r,n y @10,4 y @hv,5 y @1z,a d @6,3 @103,9 \
@z,7 @2y,3 w e 8 x @10t,3 -1u @q,7 @114,c @30,a 8 x g @20,6 @114,6 @z,5 @b,4 @4y,b e 8 y @1o,3 -15 @1z,j @3z,8 f @20,2 @2,1 8 8 y @1r,3 -19 @22,j @12,8 g \
@12,4 5 z 7 8 10 c j -lnxvm -27 -lny2r d @5,2 -6 @5,2 @b,3 @6,3 @5,2 -5 @5,2 a 10 -lny9w -9 @2,1 e 10 c -lnyh1 -2 @2,1 8 @5,2 7 @5,2 8 10 @p,3 -1a @u,7 \
@6,3 -7 @15,e d @y,1 -1 @10,2 @5,2 @15,2 7 7 8 11 @20,3 -1c @v,7 @b,3 @16,2 e @2g,5 a 11 c @17,3 8 @5,2 7 @5,2 11 @2c,2 -a @2h,8 11 @2h,8 @10,2 e @2h,c \
11 @1a,2 d @2i,2 @18,3 @2f,2 -9 @2k,6 8 z e 8 10 f @u,2 -23 @1a,7 @b,3 @3r,f f @3r,4 @5,2 6 @4w,4 g @2f,6 -lpcg2 @u,3 @b,3 @3q,4 @b,1 @1g,3 @15,7 g @15,4 \
@5,2 @15,3 e 8 11 @20,3 -1d @20,7 @2b,5 @4w,5 e @3l,4 f @3l,5 @29,2 @3l,3 @2e,6 11 @2e,i @64,6 g @64,4 @5,2 @64,4 @2f,2 @1b,3 @2k,5 v 5 l w 7 m x @k1,1 \
-3z @kq,2 x -jvcqv -1 @17v,3 @b,2 @nd,3 x @18i,6 y @nd,2 c -jvcjq e @5,1 8 y @o,1 -a c @3,1 f @2,1 8 @h,3 -k d @l8,2 @h,3 d @i,2 @x,1 8 @5,2 7 @5,2 w 7 n \
x -jvcy0 -1j @17z,2 x @16a,5 @b,2 @18x,3 @b,2 -1 d @c,2 @2,1 8 7 n y @d,1 -m c @r,2 @2,1 8 y c @e,1 -a @g,2 @5,2 6 @5,2 n y d @g,1 -j @i,2 @5,2 6 @n,3 \
@13,2 -9 @i,2 @5,2 @n,3 l w @3f,4 -22 @2l,2 @3f,4 @3q,9 @og,3 e @3q,4 @37,2 @3q,4 f @e,1 -9 @34,2 @5,2 6 @5,2 @k,3 -j g @k,5 g @k,4 @5,2 @k,3 w e n x \
@ny,1 -1i @31,2 e @5,1 8 @3l,2 -9 f @3l,4 @h,3 -j g @p5,2 @h,3 @oi,1 -9 g @h,2 @5,1 8 e n y @x,2 -m @g,2 @5,2 6 @5,2 y @10,2 @3i,3 @5,2 @45,5 @13,2 -j \
@i,2 @5,2 @n,4 @16,2 -9 @16,2 @5,2 6 @5,1 9 5 l z 7 m 10 c -lmk3q -29 -lnyo6 8 @5,2 7 @5,2 10 c -lmkav -a @2,1 8 @5,2 7 @5,2 m 10 d @g,1 -k @i,2 @5,2 \
@n,4 d @n,2 -lnyvb 8 @5,2 @n,3 7 m 11 @16,2 -n @2,1 @1b,4 @5,2 11 @16,2 -9 @l,2 @1b,6 11 @1b,a 11 @1b,3 @i,2 @1b,5 z 7 n 10 c -lmki0 -1j @2,1 8 @5,2 7 \
@5,2 10 c -lmkp5 -a @2,1 8 @5,2 7 @5,2 n 10 d @g,1 -k @i,2 @5,2 @n,4 d @n,4 @5,2 @n,3 7 n 11 @16,2 -m @1b,4 6 @5,2 11 @16,2 -9 @1b,8 11 @1b,7 @n,4 @16,2 \
@n,3 @1b,5 l z e m 10 f @36,1 -24 @38,2 @5,2 6 @4o,3 f @4m,1 -9 @4o,2 @5,2 7 @5,2 m 10 g @40,4 @5,2 @n,4 g @n,4 @5,2 @n,3 e m 11 @16,2 -n @1b,4 @4o,4 \
@16,2 @5z,3 @1b,6 11 @1b,7 @n,4 @16,2 @n,3 @1b,5 z e n 10 f @5b,2 -lnz2g 8 @5,2 @4o,4 f @4o,4 @5,2 @5b,5 g @l,1 -k @n,2 @5,2 7 @5,2 10 g @n,4 @5,2 @n,3 e \
n 11 @16,2 @5b,3 @5,2 @4o,4 @16,2 @4o,3 @1b,6 11 @1b,a 11 @1b,a 3 v o w p 8 x @1g5,3 @10k,2 @1bm,6 @1gg,4 @b,7 @wl,d @1gg,n x @1cw,4 @z,5 p 8 y @1if,4 \
@1o,4 -6 @p,1 e @1z,c @vj,8 q @wl,6 @1r,3 -1a @22,c e @1d,5 a y @22,4 @12,3 r @12,4 w s 8 x @1gq,3 -22 @1h1,j @36,6 @1h1,5 x @1h1,n @z,a s 8 y @1o,3 -15 \
@1z,c @33,5 d @33,5 f y @1z,5 y @1o,3 -12 @1z,j @z,a o z p 8 10 q @s0,2 -21 @s5,5 -lpcn7 d @b,3 @vo,4 @b,4 @uj,5 f 10 q @uj,4 @5,2 @vo,5 r @p,2 -1a @p,2 \
@u,5 @b,3 -7 @b,7 a 10 -lpcuc -9 @2,1 f 10 r @15,4 @5,2 @15,3 p 8 11 @20,3 -1e @wj,5 @v,1 e @2b,9 @ug,4 q @ug,4 @5,2 @ug,4 @2c,2 @ug,3 @2h,6 11 @26,3 -1b \
@16,2 @1b,5 @2h,c 11 r @1b,4 @5,2 @1b,4 @2i,2 @1b,3 @2n,5 z s 8 10 t @x,2 -24 @1d,7 @b,3 @3u,f -lpd1h -1 t @12,1 e @5,1 @4w,3 u @2f,a @b,3 @12,h @2,1 e s \
8 11 @1r,3 -16 @22,j 11 @10,4 11 @20,2 @5w,3 @5,2 @39,2 9 8 11 @1u,3 -1c @25,j @15,6 @25,3 f v o l w p @vy,3 -3t @vy,7 @w9,b p @w9,4 q @vp,5 q @vp,4 @5,2 \
@w9,7 r @k,5 r @k,4 @5,2 @102,4 p @vs,3 -1j q @vs,7 q @1n0,2 @um,2 @w9,4 r @h,3 9 @h,2 -a r @h,3 9 p n y @x,2 -n @x,2 @5,2 7 @vm,3 @10,2 -a @10,2 @5,2 7 \
@15,3 y @13,2 -k @i,2 @5,2 @n,4 @16,2 @n,3 @5,2 @n,3 l w s @3u,3 -23 @3u,6 f m x -jy5om -c @2,1 @10p,5 f s @3l,3 -f t @3l,5 t @3l,4 @5,2 @3l,3 m y @u,1 \
-k u @11m,2 @5,1 8 y u @d,1 @147,3 @5,2 @45,4 s @45,4 @1oe,2 x t @1of,3 8 @5,2 @30,4 @h,2 @2z,2 f x u @h,3 9 @5,2 @z3,2 8 s n y t @45,4 @5,2 @3i,4 @10,2 \
@zr,3 @5,2 @o,3 n y u @10e,4 @5,2 @10e,2 9 y @16,2 @45,3 @5,2 @1s,3 o l z p m 10 q @sy,1 -2a @t0,2 @5,2 @ug,4 q @ug,4 @5,2 @v3,5 r @ts,4 @5,2 @n,2 9 10 r \
@ts,4 @5,2 @n,3 p m 11 @16,2 @v3,3 @5,2 @ug,4 @16,2 @o,2 9 @5,2 6 @v3,4 @1b,7 @n,4 @16,2 @1y,3 @5,2 @n,2 9 z p n 10 q @sy,1 -1k @t0,2 @5,2 @ug,4 q -lnz9l \
-a @2,1 9 @5,2 6 @2,1 @v3,3 r @ts,3 9 @5,2 6 @n,3 r @g,1 -9 @i,2 @5,2 7 @5,2 p n 11 @16,2 -n @1b,7 11 @1b,4 8 @5,2 @o,3 n 11 @1b,4 8 @5,2 @n,4 @1b,a l z \
s m 10 t @36,1 -25 @38,2 @5,2 @152,4 t @40,4 @5,2 @40,4 10 u @40,2 -lpd8m 8 @5,2 @n,4 u @40,4 @5,2 @40,3 s m 11 @16,2 -o @1b,7 11 @16,2 @o,3 @5,2 @10e,5 \
@1b,3 @i,2 @5,2 @6m,3 11 @16,2 @6m,3 @5,2 @n,3 z s n 10 t @36,1 @10e,3 @5,2 @5b,4 t @40,4 @5,2 @40,4 10 u @40,4 @5,2 @n,4 u @40,4 @5,2 @n,3 s n 11 @16,2 \
-o @5z,2 @5,2 @5z,2 9 11 @1b,b 11 @1b,a 11 @1b,a 1 2 12 @36n,4 13 9 c -i45sb -93 14 -i45sa 8 -i45zf c c @6,2 -6 @6,2 @5,2 -4 @5,2 15 9 -i466k -a @2,1 e 9 \
-i46dp -2 @2,1 e 13 9 d @j,2 -y @o,7 @b,3 @z,j 7 13 b @k,3 -12 @p,7 c 14 -jvdca -6 -jvdjf d @5,2 -5 @5,2 15 b @y,1 -b -jvdqk f b @y,1 -3 -jvdxp f 13 b \
@1o,3 -z @1z,9 @z,3 @14,3 -4 @5,2 @z,3 -a @z,7 6 @30,3 f @w,2 -1s @w,1 @16,3 -5 @5,2 @b,3 @3z,l g @20,4 d 14 -i5kcq @z,3 @b,3 @z,4 @b,1 @z,e e 13 b @1o,3 \
@3z,8 f @30,i -2 @30,1 @z,3 @1z,5 @z,6 g @z,9 @4y,9 @z,3 5 h 7 13 i @m,3 -1y @1q,7 @60,5 @21,7 i @10,1 @21,3 i @10,1 @60,4 i @5p,3 -10 @6o,7 @60,c @z,a 7 \
13 k @k,3 -13 @10,7 @1z,c k @10,4 k @y,1 @40,4 k @1z,n @z,a h e 13 i @5p,3 -1t @11,7 @60,c @30,7 @20,4 i @5p,3 @20,8 @60,a @z,c @30,3 @1o,3 @3z,8 @1z,c \
@30,9 f 13 k @1o,3 -11 @1z,c @cx,7 @z,3 g @3,1 e @2,1 8 k g @11,1 -a @2,1 8 @5,2 7 @5,2 4 5 16 6 7 17 9 -i46ku -42 @2,1 e 9 -i2s7j -2 @2,1 e @b,3 -a @b,3 \
-i46rz -2 @2,1 e 7 17 b -i2s0e -d -jtzke e b @n,2 -jtzrj e 17 b @n,2 -jve4u e b @n,2 @b,2 6 7 18 9 -i2seo -1b @2,1 e 9 -i2slt -3 @2,1 f @b,3 -a @b,4 -2 \
@2,1 e 7 18 b @a,1 -d -jtzyo e b @c,2 -ju05t f @b,3 -b @b,1 f @b,2 -3 @b,2 16 6 @2c,4 -1s @2c,7 @2n,a f @2c,4 -e @2c,5 -jvebz f @b,3 -b @b,1 f @b,2 -3 \
@b,2 6 e 18 9 -i46z4 -1c @2,1 f @2n,7 @9,1 -b @b,3 -i4769 -3 @2,1 f e 18 b @a,1 -e @2c,7 @b,3 -a g -jvej4 e @2,1 9 @e,2 -b g @f,2 @2,1 8 5 16 h 7 17 i \
@4s,1 -27 @4u,2 i @4h,1 @4j,2 f 17 i @25,1 @27,2 @b,6 7 17 k @l,1 -e @2,1 f k @a,1 -3 @n,3 k @n,3 @b,3 @n,3 h 7 18 i @25,1 -1d @27,2 i @1o,1 @27,4 @b,2 \
@4u,3 @b,2 @55,3 7 18 k @a,1 @2u,3 k @n,5 @b,2 @n,3 @b,2 @n,3 16 h e @2c,3 -1u @1p,2 i @4h,1 @4j,3 @2n,5 @b,3 @55,3 e 17 k f @b,1 -f @2,1 9 @5,2 6 @2,1 8 \
k f @2h,1 -a @j,1 8 @5,2 7 @5,2 17 k g @g,1 -j @i,2 @5,2 7 @n,3 g @g,1 -b @2,1 9 @5,2 6 @5,2 h e @30,3 -1l @3b,9 @5g,2 -b @2,1 8 g @f,1 7 @5,2 i @5j,2 -a \
@5j,2 @5,2 7 @5,2 e @3c,3 -m @3n,9 @u,2 @z,8 k @z,a 12 @3eh,4 13 9 q @n0,2 -52 @ng,5 -i5kjv d @b,3 @ng,6 @b,1 @of,e r @j,2 -z @u,2 @z,5 @b,3 -6 @u,2 @z,7 \
-i5kr0 -a @2,1 @z,5 f p 13 b @1o,3 -13 @p4,7 q 14 -jwrwq @fh,4 @5,1 @se,6 @gg,2 e @ng,4 @se,3 @1o,3 -10 @1o,6 @1z,3 @u,1 -7 -jws3v @z,4 @5,2 15 b @1z,2 \
-jwsb0 @z,6 6 s 13 9 t @w,2 -1s @2p,7 @b,3 @30,d f 9 -i5ky5 -2 @2,1 @3z,3 u @3z,4 @o,6 @b,3 @z,2 @4a,6 @3z,7 @z,3 f s 13 b @1o,3 -14 @p,7 t @30,7 -4 @5,1 \
@se,3 @30,3 f b @10,2 t @lg,2 @2,1 9 13 b @1r,3 -19 @12,4 @22,5 @51,2 @x,2 @12,4 @42,8 @12,2 u -jwsi5 f @2,1 8 o h p 13 i @5v,3 -29 @5v,4 @mb,3 @66,c \
@nm,4 e @nm,4 @sk,3 @5v,3 -10 @1t,6 c @b,3 @24,2 @66,7 @z,3 r @nm,2 @mm,2 @12,2 -a r @39,3 8 p 13 k @1u,3 -1c @25,9 @ns,5 @25,5 k q @26,3 8 @5,2 7 @nv,3 \
q @nv,4 @5,2 6 @4l,3 k @26,3 -19 @4a,7 @8n,4 @1b,5 @2h,3 k @2f,2 @1b,3 @5,2 @1b,4 @2i,2 @1b,3 @5,2 @p6,3 h s 13 i @6p,3 -22 @3j,7 @70,c i @5w,1 -a t \
@71,2 @2,1 8 i @71,2 @1a,3 @5,2 @1a,3 13 i @6v,3 @2l,2 @18,6 @76,5 @52,8 @18,2 u @77,2 @2,1 9 i @77,2 -a @77,2 @5,2 6 @2,1 9 s 13 k @26,3 -1d @2h,a @8f,9 \
k @2f,2 @8g,2 8 t @3s,1 6 @1c,2 k @2f,2 -b @50,2 @5,2 @55,5 @29,3 -1a @3h,7 @2k,c k @2i,2 @1b,3 @5,2 7 @5,2 k u @3v,2 @2n,3 @3v,2 @5,2 4 o 16 6 p @rd,3 \
-44 @2,1 f @rd,2 -3 @rd,2 @ro,b p @rd,3 @m6,2 @rd,3 -2 q @l9,1 e @lb,2 @e,3 -j r @pl,2 @mn,2 @h,2 -b r @n1,2 @mf,2 6 p @rm,3 -1k @2,1 e @rm,2 -2 @rm,2 \
@rx,b p @rx,4 q @l0,1 f @l2,2 b q @e,1 -b @2,1 9 q -jveq9 6 @2,1 9 @k,3 -j r @s6,5 r @k,3 8 r @i,1 7 @2,1 8 16 6 s @33,3 -21 @3e,9 -i5l5a -a @2,1 @3e,6 s \
@3e,4 t @3f,2 @ov,2 b t @e,1 -a @2,1 8 t @31,1 @pi,4 b u @3l,2 @2,1 8 u @pi,4 b u @3o,2 @2,1 9 u @pi,4 6 s @3f,3 -1l @3q,f @b,3 s 18 b t @b,1 -f @2,1 9 t \
@37,1 6 @3t,3 t @h,1 -a @39,2 t @39,4 18 b u @3u,2 @2,1 8 u @l,1 @pi,3 b u @n,4 u @n,4 o 16 h p @t7,3 -29 q @6a,4 i @6p,2 @s5,2 8 @5,2 @3a,4 i @6s,2 \
@ss,3 @5,2 @3a,3 i @6v,2 @tf,3 @5,2 @n,3 p 17 k @16,2 -n @j,2 @5,2 @tg,4 @16,2 @o,3 @1b,6 k @1b,a k @1b,a h p 18 i @7m,2 -1l @36,2 @5,2 @ts,4 @7m,2 -b \
@7m,2 q @sr,1 @7r,4 i @7p,2 -k @7p,2 @5,2 @4l,2 9 i @7p,2 @n,2 @7u,6 p 18 k @16,2 -m @1b,7 k @16,2 @1b,9 k @1b,a k @1b,9 9 16 h s 17 i @8g,2 -23 @38,2 \
@5,2 @y3,2 9 i @8g,2 @xg,3 @5,2 @7y,3 17 i @8g,2 -k @i,2 @5,2 @yq,3 i @8g,2 @40,3 @5,2 @40,3 s 17 k @16,2 @5b,2 9 @1b,5 k @1b,b k @1b,4 @9w,6 k @1b,a h s \
18 i @94,2 @5b,3 @5,2 @5b,4 @94,2 -a @3d,2 @99,6 i @94,2 -j @i,2 @99,5 i @94,2 @n,3 @99,5 s 18 k @16,2 -n @1b,6 9 k @16,2 @4o,3 @1b,4 @5b,3 @16,2 @5b,2 \
@1b,5 9 k @16,2 @n,3 @1b,4 9 2 12 @3te,4 13 x @1e4,3 -5j @1ij,c @1dl,7 x @oh,2 c @1dl,4 x @j9,2 c -jtzd9 f @n2,3 x @p,3 -19 @1ip,c @15,a d @15,5 d @oa,4 \
@5,2 @oa,3 7 13 y @23,3 -1b @1mw,c @19,7 y @2c,2 @qw,3 @5,2 @qw,3 y @2f,2 @1c,3 @5,2 7 @2,1 8 13 y @2k,5 @1b,6 @2k,c y @2i,2 @1b,3 @5,2 @1b,4 @2n,a w e \
13 x @1jb,3 -23 @1jm,c @3x,8 @vx,2 @1d,3 @5,2 @1d,3 x @51,2 @pq,3 @5,2 @pq,4 x @1jn,3 -1a @1jy,j x @1jw,2 @1b,3 @5,2 @1b,4 @1k1,a e 13 y @2c,3 @xi,4 \
@2n,7 @w7,4 @40,6 @2n,4 9 @5,2 6 @40,3 @2i,2 @1c,3 @5,2 @1c,2 9 13 y @2n,n y @2n,a y @2n,a 5 z 7 13 10 c 14 -lmkwa -29 -lml3f d @5,2 -5 @5,2 @b,3 -6 @b,7 \
15 10 c -lmlak -a @2,1 8 @5,2 7 @5,2 10 c -ll6x9 -a @2,1 8 @5,2 7 @5,2 13 10 @v,3 -1a @10,7 @6,3 @1b,a d @1b,4 @5,2 @1b,4 d -lmlhp -a @2,1 8 @5,2 7 @5,2 \
7 13 11 @2c,3 -1c @2n,j 11 @2n,5 @1b,2 11 @2c,1 -2 @2,1 f 13 11 @m,3 -12 @2e,j 11 @2e,9 9 11 @29,2 -b @2,1 9 @2d,2 z e 13 10 f @u,2 -1x @z,7 @b,3 @3o,a f \
@1a,4 @5,2 @1a,3 10 f @1a,4 @5,2 @3o,3 13 10 g @v,2 -1b @v,1 e @10,5 @b,3 -7 @b,4 @1g,2 e 15 10 g @1b,4 @5,2 @4z,4 g @4z,4 @5,2 @1b,3 e 13 11 @2c,3 -1d \
@2n,h e 15 11 @2n,9 8 11 @2i,2 @1c,3 @1b,2 13 11 @29,3 -13 @29,7 @2k,8 @55,5 @2k,a 11 @2k,4 @55,3 v 5 16 w 7 17 x -jtzke -3y @1qp,2 x @1qp,5 x d @a,1 \
@1oq,2 8 @5,2 @oc,3 @h,2 -a @1ri,4 y @1ri,2 c @u,2 @2,1 8 y @d,1 -b @w,3 y @w,3 @c,2 @w,3 @h,3 d @x,3 8 @5,2 7 @5,2 w 7 18 x @1om,4 x @1nn,5 @b,2 @1ra,3 \
@b,2 @1rx,5 y @1rx,4 y @c,4 @b,3 -c @2,1 g @b,2 @y,2 g 16 w e 17 x @11l,2 -1w @2s,2 @5,2 @2x,4 @1ra,b x @1ra,a x @1ra,a e 17 y @16,2 @yi,3 @1b,4 9 y \
@16,2 @3u,2 @1b,4 @2,1 9 17 y @16,2 @t7,3 @1b,5 y @16,2 @1y,3 @5,2 @1y,3 w e 18 x f @40,3 8 @5,2 7 @5,2 @3u,2 -b @37,2 18 x @1rn,2 -c @1rs,5 @2,1 9 x \
@1rn,2 @i,2 @1rs,5 9 e 18 y @10,2 -n @15,6 9 @4c,2 @n,2 @4n,3 @1sx,3 @h,2 @15,4 8 y @1sx,a 5 16 z 7 17 10 -ll74e -29 @2,1 f 10 -ll7bj -2 @2,1 f @b,2 d \
@a,1 -c @2,1 8 @5,2 7 @5,2 @h,2 -a @h,2 7 17 11 @a,1 -e @t,2 11 @t,3 g @b,3 @s,2 @b,5 f z 7 18 10 -ll7io -1e @2,1 g 10 -ll7pt -3 @2,1 g @b,3 -c @2,1 f \
@b,2 -2 @2,1 @7t,3 11 @a,1 -e @n,2 11 @n,5 @b,2 @n,3 @b,2 @n,2 g 16 z e 17 10 f -lmlou -1y @2,1 9 @5,2 7 @2,1 8 10 f @2j,3 8 @2,1 @3d,3 g @d,1 -c @f,2 \
@5,2 @k,2 9 10 g -lmlvz -b @2,1 8 g @l,2 @5,1 @7q,3 11 @g,1 -n @2,1 @38,8 @y,3 f 11 @l,1 -2 @2,1 f z e @2x,3 -1d @2x,7 @b,2 g @2m,3 9 @2,1 7 @3m,5 e \
@30,3 -f @3b,4 @q,4 @3b,4 @b,6 12 @3rt,4 13 x @1oh,3 -51 @va,3 @1os,3 d @b,3 @1nh,6 @sm,4 @1os,4 9 @5,2 @ra,3 x @1os,7 @1m7,4 x @1os,4 @1oh,7 @1r9,4 \
@1os,8 x @1os,a x @1os,a p 13 y @2c,3 -1d @2c,7 @1rf,c y @1rf,a y @2n,b y @2c,3 @tx,4 @2c,3 e @1rf,9 @5,1 e 15 y @2n,a y @2n,a w s 13 x @1on,3 -24 @1oy,c \
@40,8 @1ot,2 @1nn,2 9 @1oy,4 8 x @1ri,4 @1oy,7 x @1oy,8 @1ri,6 @1sq,2 e @1b,7 @1oy,a x @1oy,a s 13 y @1rl,g @2n,7 y @2n,4 @1rl,3 @40,4 @2n,b y @2c,3 -1b \
@10,6 e @2n,5 @b,6 15 y @2n,a y @2n,3 @56,2 @2n,3 @1b,2 o z p 13 10 q @py,2 -2b @rm,7 @b,3 @u9,a q @qe,4 @5,2 @u9,4 q @u9,4 @5,2 @u9,5 r 14 -lnzgq @u9,2 \
d @5,2 @sm,3 @b,3 @rp,2 @b,6 15 10 r @1b,4 @5,2 @u9,4 r @sx,4 @5,2 @1b,2 9 p 13 11 @2c,3 -1e @2n,j 11 @2n,4 9 @2n,4 8 11 @2i,2 @1c,3 @2n,4 9 13 11 @2c,3 \
@10j,2 e @5,2 @uc,3 @2n,5 @b,6 15 11 @2n,9 9 11 @2n,5 @zh,3 s 13 10 t @u,2 -1x -lnznv @3m,4 @5,2 @b,3 -6 @b,7 15 10 t @2l,4 @5,2 6 @58,3 t @1a,4 @5,2 \
@58,5 u @58,3 @v,1 @2a,4 @5,2 @b,3 -7 @b,7 15 10 u -lnzv0 -a @2,1 8 @5,2 7 @2,1 9 10 u @6j,4 @5,2 @1b,3 s 13 11 @2c,3 -1e @2n,b @6k,5 @1c,3 11 @2n,4 8 \
@5,2 @58,4 @2n,4 @y9,3 13 11 @29,3 -14 @29,4 @18,3 @2k,8 @18,5 u @11,1 -b @2f,2 @5,2 @2k,2 8 11 @2f,2 @zh,6 o 16 w p 17 x @1tb,2 -40 @1tg,7 x @1tg,b x \
@1tg,a x @1ur,c y @1ur,9 9 y @1w2,4 9 @5,2 @1pg,4 y @16,2 @w9,3 @1b,5 y @1b,9 9 w p 18 x @1tb,2 -1m @1tg,7 x @1tb,2 @1ot,3 @5,2 @un,3 18 x @1tb,2 @1pg,3 \
@5,2 @n,4 @1tg,4 9 @1ur,7 y @16,2 @1pg,2 9 @1b,5 y @1ur,3 @wy,2 @1b,6 y @1ur,4 @1b,5 9 y @1b,a 16 w s 17 x @1tb,2 -25 @1tg,7 x @1tg,b x @1tg,9 9 x @1tb,2 \
@n,3 @23c,5 s 17 y @1ur,4 @1w2,3 @4o,4 @16,2 @4o,3 @24n,6 y @1w2,7 @n,4 @1ur,a w s 18 x @1tb,2 @5b,2 @240,3 @4o,4 @1tg,4 9 @1ur,6 x @1tg,4 9 @1ur,5 x \
@1tg,4 9 @1ur,7 y @1ur,a y @1b,b y @1ur,a y @1b,a o 16 z p 17 10 q @xj,1 -2b @yj,2 @5,2 @z3,4 q @xp,1 -a @yj,2 @5,2 @yj,3 @n,2 r @g,1 -l @z1,2 @5,2 @n,4 \
r @n,4 @5,2",
  "@n,2 @an,3 11 @16,2 @z7,2 9 @n,2 @yy,5 @e,2 @x,2 @108,3 @e,6 g z p 18 10 q -lmm34 -1e @2,1 8 q @z2,2 @5,1 @mk,3 @yg,1 -b @2,1 9 @2,1 @134,3 r @d,1 -c \
@k,2 @2,1 7 10 r @yz,2 -lmma9 9 @2,1 7 p 18 11 @d,1 -f @2,1 @12z,8 @s,3 g 11 @l,1 -3 @2,1 g 16 z s 17 10 t @12z,3 8 @5,2 @12f,4 t @12f,3 9 @5,2 @39,3 @n,2 \
u @g,1 -k @n,2 @5,2 @n,4 u @n,4 @5,2 @n,3 s @132,7 @3f,4 @132,a g z s 18 10 t @3q,4 @36,3 t @2f,1 @36,5 @h,2 u @3n,7 @g,3 g s @3k,7 @c,3 @138,3 @3k,6 @n,3"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block018
