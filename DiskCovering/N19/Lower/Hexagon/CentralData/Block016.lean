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

/-! Deterministic central-range partition subtree with 1420 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block016
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (5 / 16), (616071428571 / 1000000000000)], ![(5067 / 6400), (3 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4416, "1g 1 b w 2 40l3e3nt 6dp3394w 0 1iz 1z4 1 l 1s 2 3z1py8zf @9,2 f33 jr4 1 15 3k 0 tzj 13i8 0 uct 13i8 1 29 74 2 zkib2wt 1lf9rta8 1 2b 74 2 \
1zwpc35t 36ujjmkg 1 17 3k 1 2d 74 1 2f 74 0 fgd jr4 0 uq3 @u,2 v3d 13i8 2 80ei29zf cre66i9s 2 1ldfbont 2jvmu3nk 2 7xbr6kmn @6,1 0 1qdd 270g 2 1mg6qdqh \
@9,2 82pk81zz @f,2 85sb3rcr @3,2 2195lgi5 @16,1 2 439zwuch @1x,1 2 41qmgzo3 @20,2 cef fsw 0 1pmt 270g 1 4r e8 1 4t e8 1 4v e8 1 n 1s 1 19 3k 1 2h 74 1 2j \
74 1 1b 3k 1 2l 74 1 2n 74 0 1ow9 270g 0 1p9j @10,2 4z e8 1 4x e8 1 51 e8 1 53 e8 2 108qfrkz @33,2 57 e8 1 59 e8 1 5b e8 1 55 e8 0 1 2 3 4 5 6 7 -elp39 \
125 -gcwn9 q 7 -en3np 3 -geb7p q 6 8 9 @a,1 -4 @2,1 f @5,2 b a -gcwn7 f -gcx1h m 8 b @9,1 -x @l,1 e @c,3 c @c,2 a -geb7n -8 @5,2 5 6 c -gcxfr -2t -gcxu1 \
l @5,2 9 @5,2 6 c 8 @7,1 2 @2,1 q 8 @a,1 -5 @2,1 r @b,3 -j @2,1 r @b,5 4 5 d @23,2 -36 e @1j,1 p @2,1 f @8,2 -b f @2c,2 @8,2 d 8 @f,2 -j @7,2 e @1v,2 b \
@20,4 -7 -geblx m 8 f @7,2 -x @7,2 @c,5 @b,3 -b @b,6 n 5 d c -gec07 -2u 7 -elqa1 l @29,3 7 -en4g7 -i @b,1 q @b,2 -4 @b,1 q d @2l,3 -q @2l,7 c 8 @l,1 -j \
@2,1 @b,3 -4 f @o,2 @2,1 g 3 4 g 6 h 9 @4e,2 -42 @2e,3 @5,1 -7 @5,2 9 a -i4477 -a -i44lh m @5,2 -8 @5,1 n h @51,3 -y @51,6 n b @i,2 -b @n,3 -i5irn -7 \
@5,2 6 i @10,3 -14 @v,2 @10,4 @1b,4 @o,2 @b,5 n i @10,3 -z @c,3 @10,1 @c,3 @1b,5 @b,6 g 6 c h @3e,1 -2v -i44zr r h -gbj9l -5 9 -i2qtl r @2,1 f @e,3 -y b \
@f,2 @2,1 f h b @3i,1 -k @3k,2 b -i45e1 @2,2 @z,3 i 9 @h,1 -15 @j,2 @5,2 c @5,2 i @13,2 -j @13,2 9 j -i2qtk c -i2r0p b @5,2 4 @5,2 c i @1c,2 -1a @o,2 b k \
-i44zq c -i456v c @5,2 3 @5,2 i @1g,2 -v j -i45e0 f -i45l5 b b @6,2 1 @x,1 c @5,2 3 @b,1 c 4 g d h @7y,3 @5k,2 n @4x,3 @7b,2 e @3h,2 @4x,5 -8 -i5j5x n h \
@7y,3 -y @i,2 @n,5 f @i,2 -c @i,2 @n,4 o d i @10,3 -16 @4m,5 @i,2 @1b,4 l -i44lg n -i44sl c @8,2 -k l -i5j5w @8,3 i @16,3 -1b @16,6 @1h,4 -b @l,3 -i5jd1 \
c a m @u,2 @2,1 d @b,2 a @b,2 g d c h e @5m,1 -37 @2,1 f e @50,4 h e @5m,1 -j @2,1 f e @46,1 c @2,1 f c h f @69,2 @9s,1 f f @l,1 b -i5jk7 g h @9v,2 @6b,3 \
f @4g,2 b @4g,2 @5,2 4 @4w,2 d c i @1c,2 -1h @5g,2 f @5g,2 e @6,2 0 @5r,8 e @t,2 -v @t,2 @y,4 c @b,3 0 @19,7 c i f @v,2 -1b @10,3 -i5jk6 4 @5,1 b @b,3 1 \
@6,2 @b,4 @n,3 @1b,a @b,3 @1b,8 2 3 n 5 6 7 9 -ekc3x -7x @2,1 f 9 -gbjnx c o -gbjnv f -gbk25 l 7 b @c,1 -x o -elqob f -ekci5 m b @f,2 -a @f,2 o -gcy8b -6 \
@5,2 6 8 9 @d,2 -14 @8,1 m @5,2 -7 @5,2 @b,3 @o,2 @b,6 8 @10,3 -x @10,7 @1b,5 m @b,4 m 5 6 p 7 -ekcwf -2y -gbkgf r 7 -eiyq9 -6 -ga6a9 r @b,3 -i @b,1 s 7 \
-ekdap -7 -gbkup s 6 p 8 @a,1 -p @n,2 8 @l,1 -6 9 @3,1 s @2,1 f @e,3 -x b @f,2 @2,1 g 8 b @s,1 -m @2,1 g @5,2 c @2,1 f n 5 d 7 e @3j,2 -3m @3j,1 l @5,2 \
-6 -elr2l l e @28,2 @2d,5 -7 -gcyml m 7 f @i,2 -x @i,1 m @n,5 f @n,3 @i,2 @n,5 d 8 @10,3 -15 @10,7 @1b,b 8 @10,3 -x @10,7 @1b,a n 5 d @40,3 -2z @4b,3 \
@40,1 -6 @40,2 p 7 -elrgv -i -gcz0v @b,3 -5 f @c,1 r @3k,2 d p 8 e @p,1 -15 @2,1 f @5,2 c @43,3 e @43,4 @5,2 @43,2 g p 8 f @g,1 -y @13,1 f @5,2 c q \
-gcz0u g -gbknj b 8 @19,2 -w @4o,2 f r -gbkuo c -gbl1t b @5,2 5 @5,2 3 n @lq,4 @72,2 -4e @80,9 -i2r7v -9 -i2rm5 m @5,2 -7 @5,2 h @7p,3 -y @n,7 b @i,2 -a \
@n,5 s -i2rm4 n -i2rt9 b 6 i @13,3 -1g @g,a 9 o m @a,1 -l @2,1 d @c,2 9 @c,1 c @b,3 -j @2,1 e @b,4 b i b o t @b,1 -1b @d,7 @b,3 -i @z,7 b @10,3 -m @n,8 \
@1b,9 c g 6 p h 9 -ga5vz -3b @5g,2 9 -i1dfz d -i2s0f f h @9y,2 -l @9y,2 9 -i1du9 d r -i1du8 f -i1e1d b p h @a4,2 -19 @q,2 b q -i2s0e c -i2s7j c @5,2 4 \
@5,1 b h @aa,2 -w @5e,2 f @5e,2 b @x,2 2 @x,2 r -i2seo 4 @5,1 c 6 p i 9 q -i1dfy -1g -i1dn3 @13,3 4 @5,2 @b,3 2 @b,6 c i 9 @11,2 -x @11,3 @5,1 @11,3 @b,3 \
1 @6,2 @b,4 b p i @v,3 -1b @29,7 @b,3 2 @6,2 @b,4 c i @16,3 @1b,4 @2c,1 5 @5,2 @b,3 @1b,4 @2n,4 n @oh,4 @ax,2 -44 @bp,5 s -gbk24 n -gbk99 b e o u -i45sb \
-m @2,1 @5m,7 @b,2 -i @b,4 8 @5m,2 h @c4,3 -1a s -gcymk m -gcytp c @8,2 -j @8,2 n @8,1 b f @15,7 -i466k @15,a @b,2 -i46dp b d i e o t @c,1 -1h @1u,8 @b,2 \
-j @b,6 c e o m @2h,a @b,2 -j v @c,2 @2,1 8 @e,2 1 @q,2 i f @13,3 -1b @23,8 @1e,6 @b,1 a @23,2 f @1e,4 w @13,3 7 @f,2 2 @av,4 x @a,1 -k @1f,2 @5,2 6 \
@1k,3 @h,2 m @x,2 @2,1 f g d p h e q -gbkge -3q @ef,2 @5,2 4 @5,2 e @6p,9 b h e @97,2 -w @eq,7 e @6k,2 1 -i2slt @70,4 @5,2 p h f @16,2 -1a @1b,3 @fv,1 5 \
@5,2 f @16,2 1 @1b,3 -i46ku 5 @1b,3 @g1,3 -x @16,1 c @5,2 4 @1b,2 f @16,2 2 @1b,4 4 @5,1 c d p i @2c,3 -1h @91,7 @b,3 @1c,4 @5,1 @1c,3 i @2c,3 -x @w,2 \
@11,5 @2n,c i @2c,3 @an,2 @10,6 @2n,5 c q m @1n,2 @2,1 e m @9,1 -2 @2,1 e i @2i,3 -1b @16,7 @2t,4 m @7,2 @2,1 f r m @9,1 -a @2,1 e @b,2 -3 @b,2 1 2 y 4 5 \
z 7 -eoi85 -a0 10 @17y,2 -gfps5 f @8,2 -a 11 @6,1 p @2,1 g z 8 10 @zb,2 -k @17e,7 @b,3 -c @zr,7 8 11 a -gfps3 @103,4 @5,1 -7 -gfq6d m @b,3 @n,4 @b,3 n 5 \
z @184,3 -2v @17h,2 7 -en4uh -5 -geceh @18f,8 @b,1 -4 @b,2 z @184,3 -r @c,2 8 @a,1 -4 10 @d,2 @2,1 g @e,3 @yq,2 @e,4 11 @e,4 4 5 12 7 13 @34,1 -3o @2,1 f \
13 @34,1 b @3e,3 14 @3f,2 @b,2 14 @b,4 12 8 13 @2e,2 -k @2e,2 @5,2 -8 @5,2 @b,3 -c @b,6 o 8 14 @3h,3 @n,7 @b,3 @n,8 5 12 c 7 -eoj0n -2v -gfqkn @36,6 @b,3 \
-i @b,3 -eojex -3 -gfqyx q 12 c 8 @a,1 -r 13 @34,2 @5,1 g @36,2 -k 13 @3k,6 @c,1 -y 14 @3,1 r @2,1 f 8 @u,1 -j 14 @h,2 @5,1 g y 4 g z h @67,3 -48 @67,7 \
10 @14h,3 @14s,7 h @6i,8 @31,3 11 a -i6xc3 @16l,4 @5,1 @n,2 o z i @10,3 -17 @8,2 @5,2 -9 @15b,2 o @15b,2 10 @15n,3 -o @15n,4 b @15y,5 -l @2,1 e @15y,5 i \
@1f,3 -1b @16j,6 @8,1 @17c,3 @15,3 11 a m @a,1 -p @2,1 @u,6 @b,3 -k @2,1 @1g,6 g z c h 10 @4k,1 -38 @2,1 g 10 -i5jk7 @145,3 f -i5jrb @e,3 @49,1 -v @4q,2 \
10 @16j,6 -i5jyg @15a,4 h 11 @u,1 -1a @17c,2 11 @u,2 c @u,2 @5,2 3 @z,3 @8v,2 -v j -geceg g -gecll b 11 @x,2 0 -i5k5l @12,4 @5,2 z c i 10 @t,2 -1j @y,4 4 \
@5,1 b @b,3 0 @b,6 @n,3 @16d,6 @23,3 c @b,3 @16d,4 @b,4 @4i,3 @v,2 -1c @10,7 @b,3 -1 @1b,8 @2c,3 -v @2c,4 3 @5,2 @2n,b 4 g 12 h @ay,3 -45 @a6,2 @b9,7 \
@7l,2 -i6xqd @7l,4 @5,1 o h @ay,3 -z @n,6 o 14 @i,2 -d @i,2 @5,2 -9 @5,2 12 i @10,3 -18 l -i6xqc @6y,3 @76,4 @8,2 -i6xxh c 13 @76,7 @c,1 @76,2 d @b,3 -l \
@76,3 @b,1 b @n,2 i @1i,3 -1c @a,2 p @a,2 @8,2 -l @15,4 d 14 @u,3 -q @15,4 @u,3 @15,8 c @b,2 g 12 c h @cv,2 -39 @cv,2 13 @4q,2 b @4v,3 -i6y4m @4v,3 h 13 \
@7d,2 -w @7d,1 c @5,2 4 @5,2 13 @4v,9 b c h @dj,2 -1b @15,2 14 @10,2 c -i6ybr @15,3 3 @5,2 h 14 @10,2 -v @15,3 -gfqyw @15,3 14 @10,2 -1 @15,3 -i6yiw \
@60,3 12 c i @26,3 -1k @71,7 @b,3 @8n,5 @9w,2 d i @26,3 -w @71,7 @2h,a c @4u,3 @27,2 @8n,4 @3h,2 @2c,2 @b,3 @8n,2 d @2n,4 d i @2c,3 @1b,4 @2c,4 @b,3 \
@1b,6 m @6,2 @2,1 e 2 y n 5 z 7 10 @1bn,2 -8g @1bs,7 10 @1bs,a 7 11 o -en58r @1cf,4 @5,1 -6 -en5n1 m 11 o -gecsr -b @n,3 @5,1 -6 @5,2 @ot,3 @v,2 -16 \
@1bh,7 @b,3 @o,4 @b,4 8 @10,3 -y @10,4 @c,3 @1b,4 @103,5 @8,2 -i @8,5 5 z @1ca,3 -3a 10 @1cb,2 @1ba,2 7 10 -elrv5 -l @2,1 g 10 -gczf5 c @2,1 f @k,3 -x 11 \
@k,3 g 7 11 @k,4 11 @i,1 b @2,1 g z p 8 @13,2 -16 @j,2 10 @wg,2 c -gcz7z @wl,3 4 @5,1 c 8 10 -gbkup -x r -gczf4 g @w7,2 10 @wd,2 1 @xt,3 @b,1 @xt,3 p 8 \
@1l,2 -19 @12,2 11 @x,2 b @x,2 @12,6 11 @p,2 -x -gczm9 @u,4 @5,2 @b,3 1 @b,6 c n @qw,4 @5g,2 -41 @5g,2 @5,2 -7 @5,1 n 13 @42,2 -c -ged71 n @4l,3 @5,2 7 \
14 @i,2 -y @i,2 @n,5 14 @n,a @rk,3 @8,2 -18 @d,7 @1b,4 s -ged70 @5d,2 c @8,2 -j @8,3 -gede5 c 8 @16,3 -1a @t,7 14 o 15 @u,2 @2,1 e @o,2 a @o,1 b @b,3 -j \
@b,7 5 12 p 7 13 @61,1 -3b -en61b g 13 @4g,1 b -gedlb g 7 13 @63,4 13 @6n,3 g p 7 14 @l,1 -y @n,2 14 @l,1 @n,2 h 7 14 @l,1 -m -en6fl h 14 @4j,2 b @4o,3 \
-gedzk @4o,3 12 p 8 13 @5k,2 -1j @6r,4 5 @5,2 @b,3 0 @60,4 @b,3 8 13 @60,4 c @60,5 @b,3 0 @b,7 p 8 14 q -gedla -1a -gedsf b @5,2 5 @5,1 c @b,3 @1b,2 @b,6 \
8 @2c,3 @7b,4 @2c,4 @b,3 @1b,5 4 @5,2 y n @uk,4 o 16 @bu,1 -4l @2,1 e @b6,2 9 @be,3 @b,2 -j @b,6 c 10 @1bh,3 -n @1bh,6 c @b,3 @19p,5 @b,3 h 11 o 16 @5v,1 \
-1b @10,7 @b,3 @68,4 @b,4 11 @1b,d -i5kcr -k @2,1 @1b0,5 c @vw,3 @1be,3 -1j @p,8 @1bp,3 17 @1bd,7 @e,2 10 o m 18 @1g,3 8 @5,2 @1be,4 m @j,1 1 @2,1 f \
@1bh,2 -3 @2,1 e o m @10,2 -x @10,2 @5,2 7 @15,3 @n,2 2 @2,1 e @n,2 -2 @n,2 i 11 o t 19 @i,1 -1q @17,2 @5,2 @1cq,6 @28,4 1a @2y,3 8 1a @h,2 @5,2 @h,3 t \
@i,2 @13,2 11 o m @x,2 -12 @12,3 1b -i45sa 6 -i45zf c @5,2 -4 @5,2 @1x,3 -a @1x,7 o m @19,2 -y @1e,3 @t,6 -i5kcq @t,d f g z p h @gy,3 -3s @fw,7 10 @1de,2 \
0 -i46rz c @5,2 4 @5,2 h @h1,3 @1dj,2 @h1,5 c 10 @1aq,2 0 @1ci,3 -i46z4 @1ci,3 p h @h7,3 -1b @1b,7 11 @1b,b @hi,5 @9w,6 11 @16,2 1 u @1c1,3 e r u @9,1 -9 \
@2,1 e u -i4769 -3 @2,1 f z p i @2l,3 -1x @1g4,5 t @1b,1 b @2,1 f 10 q m @a,1 -e @2,1 @1dq,6 @b,3 -a @b,3 @l,1 -2 @2,1 e i 10 r t @1e2,2 @1di,2 t @1di,4 \
@b,3 @1dt,3 @b,2 -2 @23,2 10 @1e5,3 -d @1e5,7 @1eg,8 @n,3 p i 11 q t @1n,1 -1q @1p,2 @2c,2 -3 @2c,2 @b,3 @20,3 @b,2 @20,3 11 @2n,7 @c,4 @2n,5 f @b,2 @y,3 \
i 11 r t @42,1 -1c @44,2 @2c,5 @b,3 -a @2,1 f t @4f,4 11 r m @a,1 -e @n,2 @2c,5 @b,3 @n,3 m @n,4 n @11t,4 @dv,3 -4m @k3,4 @e6,8 d @ke,4 c 13 @dv,3 -o \
@dv,3 -i5kr0 @dv,3 @e6,4 1c @c,2 @b6,3 @e,1 2 -i5ky5 @xx,3 @fk,4 @13,7 @fk,7 @1p,2 @b,2 14 @1e,4 1d @13,9 @1h,4 1e @e,9 @13e,3 o t 1f @d,1 -1k @f,2 @5,2 \
@d7,4 t @ed,4 @da,2 @cg,4 t @2j,2 @cg,3 @5,2 @n,5 @18,2 @2,1 @n,6 13 o m @16,2 -12 @cw,2 8 -i5kjv c 1f @6,2 -6 @d7,5 @b,2 @d7,5 @gk,5 f o m 1c @j,2 -z \
@j,2 @o,5 @b,3 -6 @6,1 d @5,2 -5 @5,2 s m @1u,1 -b @2,1 @z,3 @gw,4 14 o t @41,2 -1r @2g,2 @5,2 @2l,8 f t @3w,1 -3 @2,1 f o t @4a,2 -z @i,2 @5,2 @n,6 3 \
@38,3 @l,1 -2 @2,1 e 14 o m 1d @1w,2 -13 @21,7 @b,3 -7 @2c,a -a @10,2 m @10,4 o m 1e @3b,4 @o,3 @3b,3 @b,3 @3b,2 @4a,8 @z,8 f g 12 p h @rd,3 -3t @rd,7 13 \
@g6,3 u @g2,2 @bs,3 @8,1 -9 @8,5 h @rj,3 -1b @xj,7 13 @g4,3 0 @g4,4 -2 @2,1 @gf,4 @bd,3 @gf,5 p h @rv,3 -1q @1t,3 @5,1 4 @s6,4 u -i5l5a 0 @do,2 @1o,2 \
@do,4 @b,2 -a @2,1 f u -i5lcf @do,3 @uu,4 -1c 16 @1v,2 @2,1 e @8,2 -9 @8,5 14 @1u,3 @di,3 @25,g 12 p i 13 @fv,3 -1z @fv,7 @g6,b 13 @g6,5 @fv,3 @g6,8 \
@it,7 13 @fv,3 -1b @g6,3 @21,5 @g6,4 @b,5 f 13 @g6,7 @n,5 @g6,a p i 14 @2c,3 -1s @20,2 @it,7 @4i,3 @2n,6 14 @2n,8 @n,4 m @n,4 @2n,6 14 @2n,g @it,6 14 \
@2n,m"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block016
