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

/-! Deterministic central-range partition subtree with 2123 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block017
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(5067 / 6400), (5 / 16), (616071428571 / 1000000000000)], ![(2653 / 3200), (11 / 32), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6504, "19 2 40l3e3nt 6dp3394w 0 805 9vk 1 l 1s 2 3z1py8zf @9,2 ftn jr4 1 15 3k 0 19b 1kw 1 29 74 2 zkib2wt 1lf9rta8 2 7xbr6kmn cre66i9s 0 1r3x 270g 1 \
2b 74 0 1qqn 270g 0 vtx 13i8 0 1rh7 @6,2 crp fsw 1 4h e8 1 4j e8 1 4n e8 1 4l e8 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 80ei29zf @13,1 1 17 3k 1 2d 74 \
1 2f 74 1 4t e8 1 4v e8 1 4p e8 1 4r e8 2 7vsdqpy9 @1r,2 38l 3y8 0 w77 @1l,2 1s7r @1l,2 1sl1 @3,2 wkh @9,2 1syb @6,2 1tbl 270g 2 1mg6qdqh @1f,2 82pk81zz \
@r,1 2 41qmgzo3 @33,1 2 108qfrkz @2r,2 85sb3rcr @9,2 2195lgi5 @1x,2 439zwuch @3f,2 1 2 3 4 5 6 7 8 -i4477 17y 9 -i44lg n -i44sl c @8,2 -k @8,5 7 8 a @a,1 \
-n -jvbr7 e 9 -jvc5g a -jvccl b @b,3 -k @b,1 d @b,4 c 6 b 8 c @d,1 -1b @2,1 d @10,2 a @18,3 @b,2 -k @b,7 @10,4 @1b,2 @10,6 @1b,b 5 d 7 8 e @c,1 -1h @20,6 \
c @b,3 -l @b,7 7 8 f @a,1 -n g @12,2 @2,1 8 @f,2 3 @2q,3 f h @r,3 8 @5,2 6 @h,4 2 @w,2 d b @19,3 -1c @1k,b i @18,8 c b 8 f j @b,1 -o @d,2 @5,2 @19,2 7 \
@i,5 8 f @u,2 @1q,3 @5,2 @h,6 f @i,1 d @2,1 e 4 5 k 6 7 l -i44zq -3n -i2qmf c @5,2 3 -i456v c 7 l -jvcjq 1 -jty6f c @5,2 3 -jvcqv c 6 7 m -i2qtk -w \
-i2r0p c @5,2 3 @5,2 7 m -jtydk 1 -jtykp c @5,2 3 @5,2 k 6 b @16,2 -1c @16,2 @1b,5 b @1b,3 @16,2 @1b,6 b m -i45e0 -v @16,1 @5,3 4 -i45l5 c b m -jvcy0 0 \
@1b,3 @5,1 4 -jvd55 b 5 k d 7 l -jtxza -1g @2c,1 @16,3 4 @11,1 b @b,3 @2n,6 @5,2 d @2c,3 -v @2c,7 @2n,7 f @c,2 @2,1 f f @9,1 -3 @2,1 f k d @1c,3 -1r \
@2i,7 @2t,4 f @7,2 @2,1 e l f @9,1 -b @2,1 e @b,2 -2 @b,2 d @2r,3 -1a @1f,3 e @2s,2 @2,1 e e @9,1 -2 @2,1 e b @1r,3 -d @2,1 e @1r,2 @c,3 m f @l,1 -b @n,2 \
@b,5 3 4 n 6 o 8 c -i5irn -4l @2,1 @b0,8 @9,1 -l @2,1 e 9 -i5j5w @b,3 o 8 a @a,1 -n -jwqbn @b0,8 @b,1 -k @b,3 -jwqpw b @9w,2 6 p @10,3 -1b @1b,3 @10,2 \
-i5jd1 @1b,4 -k @b,4 b @b,2 p @10,3 -o q @11,2 @2,1 8 @13,2 3 -jwqx1 @1e,4 -l r @e,9 n d o 8 e s @d,1 -1i @2,1 7 @5,2 6 @k,3 @a7,5 e t @a,1 -l @h,2 @5,2 \
@h,4 @11,2 @h,2 o 8 f @u,2 -o @d,2 s u -jvbr6 6 -jvbyb c u -jwqbm -5 @5,1 d 9 f @16,1 -9 @2,1 e @ay,2 -2 @ay,2 8 f @16,2 -10 @t,2 t @o,2 @t,5 -4 -jwqir c \
@t,b d p 8 e @3g,2 -1r @26,2 @5,2 7 @2,2 @26,3 e @27,2 @1f,3 e @3m,2 -z @1f,2 @5,2 @2q,2 @k,3 4 e @3s,2 @2,1 e p 8 f @10,2 -13 @1s,2 8 @1s,2 q @6,2 -6 \
@6,1 d @2w,3 @23,4 @v,1 -9 @2,1 @2w,8 r @j,2 -z @j,2 @o,4 d @b,3 -7 @z,6 d @z,3 -a @z,3 @1u,1 -1 @1w,2 4 n k 6 o @et,3 @dd,1 @dn,3 4 @di,2 o @ap,2 0 \
@di,8 o @di,3 @dd,2 @5,2 3 @5,2 o @ar,2 1 @dd,1 c m a @c,2 @a4,2 a @f,1 -2 @b,1 e k 6 p @1c,2 -1q @ez,3 -i5jk6 @ez,3 p @c6,3 a @7,2 @c6,3 a @k,1 @c6,3 \
@b,2 @c6,3 6 p @1l,2 -19 @1q,7 p @1l,3 1 @1l,7 @b,3 @c0,3 @b,4 f n k d @33,3 -1x e @ds,5 e @ds,4 @b,2 @1m,3 o @e4,3 -d @e4,7 @ef,8 -1 @ef,3 o @ea,3 -1a \
@ea,3 @1l,1 @1y,4 @b,2 @1y,2 f @b,5 o @ea,3 -e @c,2 f @a,1 -3 @2a,2 @el,7 @n,4 k d p @2c,3 -1r @2c,7 @2n,b p @2n,j @b,2 f d p @2n,m p @2n,8 @n,4 @2n,9 f \
2 3 v 5 w 7 8 x @q8,2 -4z @o6,2 @5,2 @on,9 x @qd,4 7 @5,2 7 @e0,2 7 @d7,2 9 x @d2,4 x @az,4 7 8 y @13,2 -11 @m,4 d g @6,2 -6 @dz,3 @5,1 @es,4 y @v,1 -a \
@x,2 y @v,1 -1 @bw,3 y h @j,2 -10 @o,6 c @b,3 @6,3 @5,5 @z,3 @1w,3 @z,5 w b 8 x @rn,2 -1s @2l,2 j @2m,5 @v,6 @2r,9 f 8 x i @1u,9 d @b,3 @2t,9 @z,2 @2t,3 \
@z,2 @1u,3 b 8 y @1o,3 -12 @1o,7 @b,3 @2u,7 @3t,e @1z,n @z,4 f @z,2 @5p,3 5 z 7 8 10 g u -lmjb6 -1w -lmjib c @5,2 -5 @5,1 d @b,3 -6 @b,7 9 10 -lmjpg -9 \
@2,1 e 10 -lmjwl -2 @2,1 e 8 10 h @j,2 -10 @o,7 @b,3 @z,j 7 8 11 @1o,3 -12 @1z,c d @5,5 9 11 @10,4 11 @10,3 f 8 11 @1o,3 -11 @1z,c @z,e -1 @1z,2 z b 8 10 \
j @l,2 -1t @11,7 @b,3 @3z,l i @3z,a @b,3 @z,i f b 8 11 @1o,3 -13 @1z,c @30,h 8 11 @1o,3 @3z,2 @o,6 @1z,5 @b,3 @1a,2 c @z,5 f @4y,4 e v 5 k w 7 l x @zk,1 \
-3p @2,1 f x @zi,1 -2 @2,1 e l x @h3,4 @b,5 7 l y @l,1 -d @2,1 e y @n,5 y @n,4 @b,5 w 7 m x @y9,1 -19 @yb,2 x @yb,5 @b,2 -b @b,7 7 m y @yy,3 f y @10p,4 \
@b,3 -c @b,4 @n,3 k w b @2c,3 -1s @2c,3 @jq,5 @2n,6 @b,4 b @2c,3 @kd,3 y @k2,4 @b,3 -c @2,1 f @b,4 e w b @2c,3 -1a @2c,6 f m x @jo,1 -c @k1,2 @2n,5 b \
@2n,5 e @2c,4 f m y @n,4 @2y,5 5 k z 7 l 10 -ll5ja -1x @2,1 f 10 -ll5qf -2 @2,1 e l 10 -lmk3q -c @2,1 @b,6 7 l 11 @l,1 -d @2,1 e 11 @a,1 -1 @n,3 11 @n,4 \
@b,2 @n,3 z 7 m 10 -ll5xk -1a @2,1 e 10 -ll64p -2 @2,1 f @b,3 -c @2,1 f @b,4 e 7 m 11 @a,1 -d @c,2 11 @c,4 @b,3 @n,3 @b,4 f k z b @2c,3 -1u @2,1 e 10 \
-lmkav -2 @2,1 f @2n,5 @b,6 b @2c,3 -e @2c,3 @n,5 @2n,4 e @b,5 z b @2n,d -lmki0 -c @2,1 @2n,6 b @2n,5 e @2c,5 m 11 @n,4 @b,5 3 v n w o 8 x @12z,3 -4t \
@12z,7 @b,3 @jq,4 @b,4 @lp,5 f @pf,5 8 x @135,3 @kp,4 @103,4 @b,3 @z,6 @b,2 @qe,b o 8 y @1o,3 @mo,4 @1z,g @pi,7 @1z,4 y @1z,n @z,9 f w p 8 x @142,3 -1t \
@142,7 @14d,c x @14d,4 @qn,7 @142,3 -11 @o,7 @b,3 @z,f @14d,4 p 8 y @1o,3 -13 @1z,j y @10,4 @qn,7 @1z,a @16c,d @z,6 @1x,1 -2 @2,1 f n z o 8 10 s @ja,2 \
-1y @kp,3 -lnxvm @kp,3 @b,3 @lp,4 @b,4 @lp,8 @kp,4 10 t @j,2 @kp,4 @5,1 -6 -lny2r d @b,3 @kp,4 @z,2 @b,1 c @z,5 f @nn,5 o 8 11 @1o,3 @mo,2 @10,4 @1z,7 \
@10,4 @qn,f @1o,3 @rm,2 @1o,5 @1z,4 -7 @b,7 @qn,c p 8 10 q @l,2 -1u @l,2 @2p,5 @b,3 @36,3 @11,6 10 -lny9w -9 @2,1 @po,6 8 10 r @20,3 @o,7 @b,3 -7 @z,e \
-lnyh1 -1 r @21,2 @5,1 8 p 8 11 @1r,3 -1c @s,7 @22,8 @5,3 9 11 @13,3 @pr,5 @42,3 @22,8 @o,3 @b,3 @31,9 @z,3 r @23,2 @2,1 @w,3 @11,1 -9 @23,2 @5,2 6 @2,1 \
8 v n k w o @o1,3 -3y @o1,6 f @oc,b o @oc,a @qz,8 @1bc,4 w o @o1,3 @18p,3 x @17r,4 @oc,7 @1bc,6 @o1,2 -d @n,2 y @n,5 @oc,6 @n,4 k w p @2c,3 -1t @2n,a \
@qc,3 @2n,5 p @2c,3 -e @qo,7 @2n,c p @2n,m p @2n,f r @o,2 @2,1 8 @e,2 -a r @f,2 @2,1 8 n k z o @o7,3 -27 @qu,3 @nk,3 @r5,4 -b @oi,7 o @oi,n o @o7,3 -1a \
@2,1 e 10 -lmkp5 -2 @2,1 @oi,8 @b,3 e o @o7,3 -d @n,2 11 @a,1 -1 @r5,4 @oi,5 @y,4 k z p @2c,3 -1v @2n,b r @21,2 @2,1 8 @e,2 -9 r @f,2 @2,1 8 p @2i,3 -m \
@2t,9 @r,2 @2u,2 8 @5,2 6 @5,2 11 @u,2 -9 @u,2 @5,2 6 @5,2 z p @2u,3 -1i @35,9 r @2j,3 8 @5,2 7 @5,2 10 r @g,1 -a @2,1 8 @5,2 7 @5,2 p @36,3 -m @36,7 m \
11 @z,9 7 11 @u,2 -9 @z,7 1 2 12 @2be,4 13 c -i2r7v -8x @2,1 e 14 -i2rm4 9 -i2rt9 c @b,3 -j @b,6 b 7 13 a @a,1 -m -jtyrv e 14 -jtz64 a -jtzd9 b @b,3 -j h \
@c,2 @2,1 7 @e,2 2 @e,1 c 6 b @13,3 -1c @1e,a -k i @c,2 @2,1 8 @e,2 1 @e,2 @16,3 j @1i,2 @d,2 j @17,1 6 @2,1 8 @19,2 1 @19,2 13 a @u,2 -k @h,2 i @h,6 2 a \
@10,2 @k,1 e 5 d 7 13 e g @g,1 -1v @28,2 @5,2 7 @2d,7 13 e @2p,2 -k @z,2 @5,2 @1l,8 7 13 f @u,2 @3l,2 8 @5,2 @1m,6 -jskst c 13 f @u,2 -l @z,4 7 15 -jtyru \
7 -jtyyz c 14 f @l,1 -a @2,1 f f @16,1 -3 @2,1 f d b 13 e @37,2 -1s @s,2 @3c,3 @s,2 8 @s,3 e @s,3 e e @q,1 -2 @31,2 13 e @3g,2 -y @1d,5 i @6,2 -5 @6,2 \
@5,2 -4 @w,5 -b @1o,2 @w,2 @1o,3 b 13 f j @k,2 -11 @p,4 @u,3 @b,3 @10,9 @2o,4 e @2o,2 @1w,4 f @1o,3 -z @o,7 @b,3 -6 @6,1 d @14,5 @3n,b 4 5 16 6 7 17 \
-i1dfy -3s -i1dn3 c 17 -i2s0e 4 @5,1 b 7 17 -jskzy 2 -jsl73 b 17 -jtzke 4 @5,1 c 6 7 18 -i1du8 -x -i1e1d b @5,2 5 @5,2 7 18 -jsle8 2 -jslld b @5,2 4 @5,1 \
c 16 6 b @16,2 -1c -i2s7j @1b,4 @5,1 b @16,3 2 -jtzrj b 17 a @c,2 @8,1 f a @f,1 -3 @b,1 f 6 @1c,3 -1c @1c,1 c 18 -i2seo 4 @1h,2 @1c,3 @1h,2 c 18 a @h,1 4 \
@8,1 e a @f,1 -2 @b,1 e 5 16 d @2o,3 -1v @2o,7 @2z,7 f @6,1 4 @2,1 f f @9,1 -3 @2,1 f d @2u,3 -1c @1d,3 @2u,3 @35,6 @b,5 c 16 d b 17 e @1d,1 -1d @2,1 e e \
@11,4 @b,3 -b @30,2 e @2y,1 @30,3 @1o,3 @a,1 -d @n,2 @1o,2 -2 @2,1 e @b,3 @n,3 f @n,4 d b 18 e @20,2 @2,1 f @1m,1 -3 @8,3 @3f,2 f e @9,2 @2,1 f b 18 f \
@a,1 -d @3r,2 @l,2 @3r,3 @b,3 -b @n,2 @b,5 12 @2fh,4 13 c s @dl,1 -4o -i45sb 7 @5,2 7 @2,2 @em,2 2 @f0,4 t @f,1 -k @2,1 8 @5,2 6 @5,2 @h,3 c @gl,2 @2,1 f \
o 13 a @x,2 -11 15 -i2r7u 7 -i2rez c s @a4,b a @v,1 @b4,3 @f1,2 @95,3 13 a t 15 -i45sa -z @u,2 @5,2 -4 @5,2 t 15 -jvdca @a4,2 c @5,2 @z,6 @b3,3 @z,2 \
@b3,3 6 p 13 c q @2b,1 -1q @2z,2 @5,2 7 @13,2 7 -i45zf c 14 c -i466k -a @2,1 e @2o,2 -2 @2,1 e 13 c r @l,1 -y @33,2 r @o,2 6 @o,2 @1w,3 @t,9 -i46dp -2 \
@2,1 e p 13 a q @k,2 -11 @p,7 q @2l,3 -jvdjf @2l,4 @5,2 @2l,b 13 a @1o,3 -z @z,7 r @u,2 -5 @z,4 @5,2 d 14 a @1z,2 -jvdqk @z,6 n d o 13 e @5a,3 -1x @5a,7 \
@b,3 @4m,4 @gp,7 @hl,7 f 13 e @5a,3 @fp,4 @1q,2 @5,2 @b,3 @6k,4 @5l,5 @ik,a o 13 f @1o,3 @ho,7 d @1z,c @ho,9 f 13 f t @j,2 -10 @1o,7 @b,3 @1z,5 @1a,3 \
@in,b d p 13 e @5p,3 -1s @5p,7 @b,3 @51,9 @ko,7 @lk,5 @5p,3 -z @z,7 @b,3 @6z,9 e @5y,1 @60,2 @ln,6 p 13 f @1o,3 -12 @30,5 @1z,5 @ko,4 @1z,5 @30,2 @1z,3 \
@ln,7 @1z,8 @o,3 @1z,c f @1z,4 @z,5 4 n 16 6 o @k7,2 -3t @kc,3 c @k1,2 @2,1 e c @9,1 -2 @2,1 e o @kd,3 @h1,3 @kd,2 -2 @gq,1 e @b,3 -a @b,7 6 o @kj,2 -1b \
c -i2slt b @k7,1 f 18 c @9,1 -a @2,1 e @b,2 -3 @2,1 f o 18 a @a,1 -d -jtzyo @ks,3 @hd,3 @b,3 -a @b,3 @n,2 -ju05t f 16 6 p @29,3 -1r @29,7 @b,3 -a @b,7 p \
@2k,n p @2c,3 -1c @2,1 f @2c,5 @b,3 -b @b,7 p @2n,7 @2c,4 @2n,8 -2 @b,1 e n 16 d o @ly,3 -1x @ly,7 @m9,5 e @b,2 @21,3 o @m9,5 @ly,6 @m9,c o 18 e @1o,1 \
-1c @2,1 @m1,6 @b,3 -b @b,3 @1z,1 @2c,3 o 18 f @a,1 -e @c,2 @mx,3 @n,3 @b,2 @n,3 f @l,1 @2o,3 16 d p @2c,3 -1s @2c,7 @b,3 @4o,3 @b,4 f p @2c,3 -e @2n,j p \
@2n,7 @2c,4 @2n,b p @2n,7 @2c,3 @2n,9 @n,3 2 12 @2n8,4 13 x @10w,2 -51 @z2,5 g @ny,b x @ff,4 x -jskst -2 @2,1 e 13 x h @y2,a @b,3 @y2,9 @z,4 f x @ee,4 7 \
13 y @1o,3 @101,8 @1z,c y @10,4 y @1x,1 -3 @2,1 f 13 y @1o,3 @id,4 @1z,e d @z,3 @fd,3 y @ee,4 w b 13 x @11q,3 -1t @2p,7 @121,c @3z,6 @kd,5 x @11q,3 @20,8 \
@121,c @3z,7 @20,3 b 13 y @1o,3 @id,2 @1z,i @3z,6 @4z,4 13 y @1z,l @3z,4 @2y,3 @3z,4 f 5 z 7 13 10 g 15 -ll6bu -1x -ll6iz c @5,2 -5 @5,1 d @b,3 -6 @6,2 \
@b,4 c 14 10 -ll6q4 -a @2,1 f 10 -ljsct -2 @2,1 f @z,2 h @j,2 -11 @z,4 -4 @5,2 @b,3 @u,3 @1a,5 @z,7 -ll6x9 -3 @2,1 @7z,3 11 @1o,3 -12 @1o,7 @b,3 @10,5 \
@1b,3 14 11 -ljs5o -a @2,1 f 11 @1x,1 -3 @1z,3 11 @1z,5 @z,5 d @b,3 @2y,7 d @z,2 @1z,4 @z,5 z b 13 10 j @l,2 -1u @2p,7 @b,3 @11,9 @30,4 e @30,2 -2 @30,2 \
@z,2 i @20,a @b,3 @z,2 @2z,7 @3z,7 @z,3 b 13 11 @1o,3 -13 @3z,7 @b,3 @16,3 @5y,6 @30,6 @1z,5 11 @1z,5 @2y,6 @1z,5 @3z,d @z,4 v 5 16 w @18p,3 -3v @18v,2 \
17 x @6,1 3 @18p,2 x @17o,4 7 17 y @a,1 -d @c,2 y @180,5 @b,2 -b @b,7 w @19c,7 x @6,1 3 @17i,3 -2 @19f,7 y @e,6 16 w b 17 x @jm,1 -1f @jo,2 @1u,5 @b,3 \
@jz,3 x @19i,6 y @19i,4 @1u,2 @19i,2 @25,3 @9,1 -c @n,2 y @l9,4 w b @20,3 -1d @1m,2 x @mm,5 @b,2 @18y,3 @b,5 b @29,3 @19l,2 f y @c,3 g @b,3 -c @b,7 5 16 \
z 7 17 10 -ljsjy -1y @2,1 f 10 -ljsr3 -3 @2,1 f @b,3 -b @b,7 7 17 11 @a,1 -d @c,2 @b,2 @8,3 4 @8,2 11 @k,4 z 7 18 -ljsy8 -1c -ljt5d c 18 10 @6,1 3 @2,1 g \
@8,1 -3 @e,3 2 @e,3 @5,1 4 @5,2 16 z b 17 10 -ll74e -1g @1o,4 -2 @1z,4 @b,1 -c @2,1 @b,6 b @1z,6 @1r,5 @b,2 @n,3 g @22,6 b @1x,3 -1d @2,1 f 10 @1n,1 -2 \
@2,1 f @b,3 -c @28,2 @b,2 -3 @b,2 b 18 11 @a,1 -d @n,2 11 @c,3 g @b,3 @n,2 @b,6 12 @2mt,4 13 x @15e,3 -4x @i3,7 @15p,c @oc,a 13 x @15p,n @mb,a o 13 y \
@1o,3 -13 @1z,c @mc,7 @lc,7 @nb,4 y @1o,3 @qa,2 @14d,4 @5,2 @b,3 @1f8,9 @z,a w p 13 x @15e,3 -1u @15p,j @pb,c @15e,3 -10 @15p,c @z,8 @15p,3 @z,6 p 13 y \
@1o,3 @3z,2 @19n,a @4z,5 @10,3 @3z,c @1o,3 -11 @19n,c @1z,7 y r @10,2 @20,1 8 @5,2 7 @2,1 8 @15,2 -a @15,2 n z o 13 10 s @i4,2 -1z @k8,7 @b,3 @li,d @kj,6 \
@z,2 t @oh,9 @66,3 @z,k o 13 11 @1o,3 -14 @p,7 @1z,c @li,c @1z,n @z,a z p 13 10 q 15 -lmkwa -1w @q,3 @5,1 @q,3 @b,3 @11,4 @b,4 @3z,d r @j,2 -12 -lml3f \
@o,4 @5,2 @b,3 -6 @b,7 @z,2 r @10,3 8 @5,2 7 @5,2 @15,2 -a @15,2 p 13 11 @1u,3 @45,4 @25,g @45,c @25,n @pn,b n 16 w o @nd,3 -3w @n1,2 @nd,2 @mq,3 @b,3 \
@n1,3 @b,5 o @nd,3 @18a,3 @nd,5 @no,c o 18 x -jtzyo -1d @17c,2 @no,7 @17n,4 x @17n,3 g o 18 y @18a,2 @nd,4 @1wy,2 f @b,3 -c @n,2 y @18l,2 @b,2 16 w p \
@2c,3 -1v @2c,7 @qb,5 @2y,6 p @2n,n p @2n,7 @1aa,5 @b,2 @20,2 g @2n,4 f p @2n,4 @c,2 @2c,2 @1bk,4 @b,2 @3a,3 @b,4 g n 16 z o @o1,3 -20 @o1,3 -ll7bj -2 \
@2,1 @oc,8 @b,4 o @o1,3 -e @o1,3 @a,1 -3 @n,3 @oc,6 @b,3 g z o @o1,3 -1e @o1,7 @b,2 -ll7io -b @2,1 @on,3 @np,3 o @o1,3 -e @o1,4 @oz,4 11 @l,1 -c @2,1 g \
@oc,4 f 16 z p @2c,3 -1w @2n,c g @b,2 @2b,3 p @2c,3 -d @n,2 @2c,5 @2n,5 @b,3 @y,3 z p @2c,3 -1d @2c,3 -ll7pt -3 @2,1 g @b,3 @20,2 @b,3 -2 @2,1 @5b,3 \
@2c,2 -e @2c,3 @n,5 @2n,4 f @b,2 @n,3"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block017
