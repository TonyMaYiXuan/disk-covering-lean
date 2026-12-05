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

/-! Deterministic central-range partition subtree with 3028 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block014
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 4), (117857142857 / 200000000000)], ![(2653 / 3200), (5 / 16), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9306, String.intercalate " " [
  "22 2 7v0p0sm3 cre66i9s 0 3wr 4xs 1 9 w 2 1x7stch5 36ujjmkg 0 1iz 1z4 1 h 1s 2 y821pkh 1lf9rta8 0 f33 jr4 0 fgd jr4 1 x 3k 1 z 3k 2 3tnwwrm3 6dp3394w 2 \
7rxy539b @10,2 v3d 13i8 2 1kanwzl5 2jvmu3nk 0 uq3 13i8 1 1z 74 1 j 1s 1 13 3k 1 11 3k 0 uct @f,2 21 74 1 23 74 2 7qekp8kx @x,1 1 27 74 1 25 74 0 805 9vk \
0 ftn jr4 0 19b 1kw 0 vtx @r,2 1v 74 1 1x 74 2 r83w6l5 19xtf1ts 0 38l 3y8 0 w77 @f,2 1t 74 0 wkh @1x,2 ywa6e8n @2l,2 1tbl 270g 2 3wctfiar @2c,2 1yk92pth \
@33,1 2 1j7wiaih @29,1 2 7mk53lvz @1l,1 2 7l0rnr7l @2l,2 1sl1 270g 0 1syb @3,2 1s7r 270g 1 49 e8 1 4b e8 1 4d e8 1 4f e8 2 40l3e3nt @10,2 3z1py8zf @3,2 \
1zwpc35t @13,2 zkib2wt @1f,1 2 1mg6qdqh @16,2 85sb3rcr @13,2 tzj @1r,2 82pk81zz @6,2 1qdd @1r,2 41qmgzo3 @o,2 2195lgi5 @o,2 439zwuch @6,2 7xbr6kmn @1r,2 \
1ldfbont @r,2 80ei29zf @l,2 crp fsw 0 1r3x @1u,2 1rh7 @1u,2 47 e8 1 45 e8 2 7vsdqpy9 @i,2 1qqn @13,2 108qfrkz @30,2 1 2 3 4 5 6 -gcth1 rf 7 -gcu9l 15 \
@2,1 1c 6 7 -ge81h -10 @2,1 1c @b,2 -7 @b,2 5 6 8 -i4111 -1a 9 @3,1 1d @2,1 q 8 -i41tl -x 9 @3,1 1e @2,1 q 6 8 -i5flh -1t a @3,1 1d @2,1 q 8 a @i,2 @2,1 \
r a b -i41tj n -i427t m @5,2 5 @5,2 4 5 c 7 -gbghp -5t @2,1 1d 7 -gbha9 -a 9 -ga2pt 1f @5,1 r c 7 -gcv25 -1r a @3,1 1d @2,1 r @h,2 -10 a @3,1 1e @2,1 s 5 \
c 8 9 -i2o1p -21 @2,1 r 9 d @4,1 n @2,1 q @5,2 1 @5,2 8 9 -i1a9t -1q e -i2ou7 s -i1ao1 k 9 e -i1a9r 4 @6,1 l @b,2 6 -i2p8h l c 8 a -i42m5 -2f f @1j,2 \
@5,1 p a d @4,1 -2 @2,1 q @5,2 2 g @c,2 @2,1 e 8 a @v,2 -23 @v,2 @5,2 7 @5,2 @b,3 2 @6,1 m @1b,4 m 3 4 h @4x,3 -7j @4x,3 -ge8u1 -6 @2,1 @58,3 -gfmlx -10 \
@2,1 1c 7 -gfneh -6 i @c,1 1d @5,1 s h 6 8 j @4q,1 -25 @2,1 r j d @4,1 m @2,1 o @5,2 3 @5,2 8 j -i5ge1 -1l b -i5gdz s -i5gs9 l j @6,2 1 @56,3 @5,1 5 @b,1 \
n 6 8 i -i6u5x -2h @2,1 r i d @4,1 m @2,1 o @5,2 3 @2,1 p 8 i @p,2 -1l @p,1 m b -i6uyf 6 @5,2 @b,3 0 @b,7 4 h c 7 -ge9ml -5v j @4c,1 1e @5x,3 j -gcvup \
-10 @2,1 s j e -gcvun n -gbhoh l @5,2 7 -gcw8x l c 7 i @r,1 -2d @2,1 s @5,2 l k @6,2 @2,1 p 7 i @u,1 -1o -geaf5 s i @r,2 m @r,2 e -geaf3 @w,2 m h c 8 j \
@5y,2 -2q @5m,2 @5,2 2 @5,2 j @63,3 l @64,2 @2,1 d d m @4,1 -b @64,2 @5,2 b n -i42m3 e -i430d n 8 j e -i43en -2q @61,3 @5,1 7 -i43sx l @b,3 2 d @c,2 @2,1 \
q e d @9,1 -k @2,1 q d @i,1 -4 @2,1 q c 8 i f @2k,1 -37 -i5h6l p @5,2 3 o @6,2 @2,1 f i d @5,2 -h @2,1 e p n -i5h6j b @1p,2 @5,2 -9 @5,2 d @o,2 -y @9,2 e \
-i5hkt n o @6,2 -c @6,2 @k,3 @5,2 8 i @23,2 -2p @1p,1 m e -i5hz3 6 f @3s,2 @1x,2 i @29,3 -p @29,4 -3 @c,2 @2k,a r 2 3 q 5 6 r 9 -jv8l1 -8z s @dq,1 r @5,1 \
o 9 t @4,1 -1 @2,1 p @5,2 1 u @3,1 q @2,1 d r 9 b -jv9dj -1z -jtv7d m @5,2 5 -jv9rt m @b,3 2 @b,4 4 @b,1 n 6 r a s @9f,1 -2j -jwn5h p @5,2 1 @5,2 a t \
@4,1 -1 v @1f,2 @5,1 d t g @4,1 -c @2,1 e @5,2 b w -jwn5f e -jwnjp n r a @17,2 -2m @1i,2 @1n,4 n @b,3 1 t @7,2 @2,1 p b t @9,1 -l @2,1 q @b,2 -3 @2,1 q 5 \
6 x 9 y z @1k,1 -3f @2t,2 @5,2 c w -jv8kz d -jv8z9 n y @37,2 -z @e,2 u @c,2 c @c,2 @5,2 -a @5,1 o 9 10 z w -lmg4z -11 -lmgj9 n @5,2 -a @5,2 @b,3 -b @6,1 \
o @5,5 10 u @7,2 -10 @n,7 @b,3 @6,3 @5,5 x 9 b y @37,2 @2n,2 y @4m,1 -3 @2,1 q @b,3 -m @b,3 @2y,4 9 b 10 -lmgxj -o @2,1 q 10 -ll2rd -3 @2,1 r @b,3 -n \
@b,3 -lmhbt -3 u @c,1 q @5,1 e 6 x a y v @2z,2 -3r @34,3 @4z,1 @34,3 @b,3 -b @b,6 n y g @7,2 -z @c,5 @5m,1 o @b,3 -c @t,2 @5,2 -b @b,2 a 10 v @2z,2 -12 \
@3r,3 -lnupf @3r,3 v @6,5 @5,5 10 g @7,2 -10 -lnv3p @c,4 @5,2 @b,3 -c @6,1 p @b,5 x a @3r,3 -2n @3r,6 r @b,3 -n @b,4 -2 @42,2 a @3r,3 -p v @3,1 r @2,1 d \
@3u,2 -g v @3,1 @3u,3 b 10 g @d,1 -11 @2,1 e @5,2 d @k,3 g @l,2 @i,2 @5,2 d @2,2 q 5 c r 9 s @mo,1 -72 -jtvlp p @5,2 1 u @6,1 q @2,1 e 9 t z @5,1 -f @7,2 \
@5,2 c n -jtvln e -jtvzx m t @l,2 -z @9,5 u @6,2 -a @6,1 n @5,2 -9 @b,2 r 9 e -jtwe7 -2p -jsi81 l @5,2 6 -jtwsh m 9 e t -jshtr 3 @2,1 r t @f,1 -5 @2,1 r \
e t @i,1 -l @2,1 q @b,2 -4 @b,2 c r a s v @2a,1 -3b @ht,2 v @20,7 s @ob,2 -y @id,2 g n -jva63 d @c,2 @5,2 -9 -jvakd n a t v @p,2 -12 @2a,3 @d,2 @i,2 @b,3 \
@2l,4 @b,3 n t @10,3 -z @10,7 @b,3 @n,5 -a @b,2 r a e s @pi,1 -2q @2m,1 r s @jb,1 -5 @39,1 r @b,3 @2x,3 @b,2 -4 @b,2 a @39,3 -o @n,2 t @a,1 @c,2 q @3k,7 \
@b,2 g @o,2 @2,1 e 5 c @e8,4 @2h,2 -3u @52,6 n @b,3 @5d,5 @5,3 y @5p,3 -10 @n,7 @60,8 @5,3 @en,3 n -ll35n -11 -ll3jx n @5,2 -9 @5,2 @b,3 -a @b,4 @5,2 \
@en,3 @n,4 o @h,5 @b,3 @i,3 @b,5 x 9 e y @6y,1 -2r @70,2 y @6p,4 e y @3e,1 -m @3r,2 @b,5 9 e 10 -ljpdr -o z @3,1 s @2,1 d 10 -ljps1 -i z @3,1 s @2,1 e e \
10 u -ll3y7 -11 @2,1 e @5,2 d @5,2 10 u @l,2 @i,2 @5,2 d @5,2 c @f2,4 @3e,2 -3s @6m,5 @3j,2 @79,b y @6y,3 @4h,4 @79,7 -b @b,1 o @79,4 @f2,4 @3e,2 -13 \
@3j,3 -lmhq3 @3o,3 @b,3 -b @b,7 10 g @7,2 @4h,4 @c,2 11 -lmi4c o -ll3r1 b @e,3 -m 11 -ll3jw @9,2 c n 12 @9,1 -n @2,1 e @k,2 b @b,2 x a @4i,3 -34 v @4j,2 \
@2,1 e y v @7x,1 -i @7z,2 @5,2 d @5,2 e y g @g,1 -10 @i,2 @5,2 d @n,3 @8m,2 @n,3 @5,2 e @2,2 a e 10 v @4q,1 -13 @4s,2 @5,2 e 13 -ll3y6 e -ll45b c 10 v \
-ll4ch -u @2,1 e @5,2 d 14 -ll4cg e -ll4jl c e 10 g @o,1 -1d @o,5 g @6,2 2 @6,2 @5,5 10 g @s,2 -u @s,2 @5,2 2 @5,2 @b,3 @6,2 b @5,2 3 @b,2 3 q h 6 r j \
@qv,2 -9l @r0,4 2 m @6,2 @qu,2 j t l @5,1 -f @7,2 l @kw,2 c @qt,2 @5,2 -9 @5,2 t @o,2 -z @9,2 d @la,2 m @ll,3 @6,2 @lw,4 n r j b -jwnxz @ri,2 n @5,2 5 \
@11v,2 m -jwoc9 q j b t @a,1 -p @2,1 @rd,6 @b,3 -m @b,3 @l,1 -2 @n,2 6 r i s -i6u5x -3b p -jy1px @2,2 e s o @9,1 -c @2,1 e o @9,1 b @b,2 i t p w -jy1pv \
-g @21,3 @5,1 @21,3 @b,3 @2c,4 @b,3 o t @7,3 -10 -jy245 @c,4 @5,2 @6,3 -c @b,4 -b @5,2 r i b s -i5gdz -2m @2a,1 p @2x,2 @2a,3 b s -i6uyf -l -jy2if @b,6 i \
@2x,3 -q @2x,4 -3 @n,3 t @l,1 @n,3 @38,3 o @c,2 @2,1 e h 6 x j y @5d,3 -3y @4t,6 o @b,3 @54,5 @qp,3 y @5g,3 -10 @n,7 @5r,8 @n,2 p j 10 l @q9,2 -14 @qe,7 \
@b,3 @qp,8 10 m @7,2 -11 @c,3 -lp99v @c,3 @b,3 @n,4 @b,4 x j b y @73,2 l @44,2 @2,1 e @r4,2 -g l @6s,2 @2,1 e @h,3 -10 m @3y,2 @h,3 @7j,2 -g @2,1 d @5,2 \
d @3s,2 j b 10 l -lnvhz -13 @2,1 d @5,2 d @2,1 e 10 l @ra,3 d l 15 -lmhbs d -lmhix c @5,2 2 @5,2 b 10 m @m,1 -1d @o,2 m 16 -lnvhy c -lnvp3 d @5,2 1 @5,1 \
c 10 m 15 -lnvw8 -s @u,3 @5,1 2 -lnw3d c @b,3 1 @b,7 6 x i y @87,3 -45 @87,4 @7k,3 @8i,9 @b,2 y @8i,e -d @6,1 @s,3 @y,2 p i 10 @4n,3 @5q,2 o @4s,3 -lp9o5 \
p @b,3 -d 17 -lnv3o p -lnvat d @8,2 -o 17 -lp9o4 @8,2 c 10 @o,3 -1d @o,2 @t,5 @b,3 @t,2 @l,2 -lp9v9 c @8,2 -n @8,5 x i b y @5y,2 -30 @5j,2 @5,2 c @5o,3 p \
@5o,3 e @5,2 d 15 -jwoc8 e -jwojd c b y o @j,1 -1d @9y,1 e @5,2 c @5,2 y @a1,2 @q,2 f o @o,2 c @o,2 @5,2 2 @5,2 i b 10 p @5p,1 -1g @5j,2 e @5j,2 p @6,2 0 \
@6,2 @5,2 2 @5u,3 p @5u,3 @5e,2 @5j,5 @b,3 1 @b,7 b 10 o @v,2 -1e @6u,3 -lpa2e @6u,2 d @b,3 @1b,4 @b,1 @1b,4 o @1b,9 d @b,3 0 @1b,7 q h c r j s l @1ey,2 \
-7i @1d9,3 @5,1 @1d9,3 l @ok,3 @oq,2 @ov,5 s m @i,2 -z @n,7 @q0,3 @n,8 j t @10,3 -13 @d,7 @1b,b t @10,3 -z @c,7 @1b,b r j e s @1hd,2 -jvayn @xg,6 @b,3 -l \
@b,1 r s @1ek,2 m @xg,2 -jvbcx f j e t @d,1 -13 l @xk,2 @5,1 f t l @oy,4 @5,2 @pl,4 t m @g,1 -10 @2,1 e @5,2 d @5,2 t @13,2 -i @13,1 e @5,2 d 14 -jvbcw e \
-jtwzl c c r i s @1hz,3 -42 @1hz,7 p n -jwoqj @2s,4 @5,1 @4q,4 @1i2,3 -z @1i2,7 o @n,3 -jwp4t @n,4 @5,1 o i t @10,3 -14 @10,7 @1b,5 @t,3 @ul,3 t @7,3 -10 \
@v,2 @c,3 @5,2 @6,3 -c @b,5 11 -jwp4s o -jwpbx c r i @4i,3 -32 p @4u,2 @3g,2 @4l,2 -i p @3g,1 r @3i,2 @h,3 -z o @h,3 f s o @i,2 @2,1 f o @i,1 c @k,2 i e \
t @10,2 -14 @j,2 @5,2 c 13 -jvaym e -jvb5r c t @16,2 -t @m,2 p @4m,2 d -jvbk1 b @5,2 3 @5,1 c e t @1f,2 -1c @1w,2 o @u,2 d @u,2 @5,2 2 @z,3 o @p,2 -t \
@u,7 @b,3 1 @b,7 h c @nk,4 @89,2 -4c @4b,3 @yw,4 @9c,5 @b,4 11 -jvakc o -jvarh b y @94,3 -1c @q,7 @9f,4 @l,4 c n 18 @9,1 -m @18s,2 @b,2 b @b,2 @nw,3 \
@z5,2 -1f @yu,2 n -lmibh c n 19 @ze,2 @z5,4 a @b,1 d l @zh,3 -o @zh,5 @n,3 @zs,8 @b,2 10 m @10,3 -1e @o,8 @b,2 @o,8 m @1b,m x j e y @bg,2 -34 @5h,2 l 13 \
-jtwe6 d -jtwlb @5h,4 @5,2 y @bm,2 -t 14 -jtwsg @az,2 b l @6,2 2 @b5,2 @5,5 e y m @s,2 -1d @6e,4 3 @5,2 @b,3 0 @b,7 y m @v,2 -u @10,3 @6e,1 @10,3 @b,3 1 \
@b,4 3 @5,2 j @q6,3 @113,2 -1g @118,3 -lmiim 3 @5,2 @b,3 1 @b,4 @11j,4 l @11j,a @b,3 @6,3 @5,5 e 10 m @v,2 -1d -lmipr @10,4 @5,2 @b,3 1 @b,6 d 10 m @1b,6 \
-lmiww @10,3 @b,3 1 @6,1 d @b,5 c @r5,4 @cu,2 -48 @8a,6 @8,1 -m @8,5 p n 18 @a,1 -n @2,1 @8j,6 @b,3 -m @b,7 y o n 1a @b,1 -1c @d,3 @e2,1 @o,4 @b,2 @o,4 \
@b,2 @ed,2 o @10,3 -o @n,6 d @1m,5 e @n,5 @sb,3 n 19 -lnwaj -1g @2,1 d @8x,7 @9,1 -m @b,7 p n 12 @a,1 -o 1b @8n,2 @5,1 7 @f,2 4 @90,4 @q,2 1c @r,2 @e,6 d \
10 o @16,3 -1e @16,3 -lnwos @16,2 d @b,3 -n @2,1 e @b,3 -lnwvx c o n 12 1d @1i,2 @11,2 @5,2 6 @16,3 @i,1 5 @1k,4 1e @u,3 7 @5,2 7 @h,4 4 @z,1 d x i e y p \
@98,2 -35 @g2,7 @b,3 1 @b,7 y @h7,3 @gd,2 @9o,4 @5,2 @b,3 @gd,2 @9o,4 @hi,3 y @hd,3 @az,5 @10,3 @b,3 @1b,9 @ho,5 @1b,6 @ho,5 @1b,6 i e 10 p @98,2 -1h \
@9d,4 3 @5,2 @b,3 @9o,7 @uz,3 @98,2 -t -lmj41 @9o,4 @5,2 @b,3 1 @6,1 @9o,4 12 @c,2 @2,1 e e 10 o @y,2 -1s @1e,7 @b,3 @1e,4 12 @1f,2 @2,1 e 12 @9,1 -1 \
@b8,3 o @14,2 -17 @1k,5 19 @1f,2 @19,2 o 14 12 @a,1 -e @2,1 e @1l,2 -1 @c,2 @b,3 -c @b,7 1 2 1f 4 5 1g 7 -ga3id -h3 9 @3,1 1f @2,1 s 7 9 -g8pqh -14 \
-ga4ax s @5,2 o @5,2 1g 7 a -gbi2t -1s @2,1 s @5,2 n k @6,2 @2,1 q 7 a @j,1 -1t @l,2 a 1h -ga4av o -ga4p5 k @5,2 8 @5,1 l 5 1g 8 9 f @1e,1 -2l -i1b2d q \
@5,2 1 @5,2 9 d @4,1 -1 @6,2 @5,2 1 u @3,1 r @2,1 e 8 9 1h -hzxaf -27 -hzxop k 1h -i1buv 7 @5,1 l @b,3 5 @b,4 8 @b,2 1g 8 a @19,2 -2g @1e,3 @27,1 2 g \
-i2pmt q @2,1 e a d v @d,1 -g @1a,2 @5,2 @1k,2 e d @i,2 -d @i,2 g 1i -i2pmr d -i1bgl m @5,2 -8 @5,2 8 a @1g,2 -2t -i1c95 @1l,4 @5,1 l @b,3 4 d @7,2 @2,1 \
r 1h d @9,1 -k @2,1 r @b,2 -5 @b,2 4 5 1j 7 9 -g8qj1 -70 @2,1 s @5,2 p k @6,2 @2,1 r 7 9 -g7cr5 -1x -g8rbl s @5,2 p 1k -g8rbj t -g7d5d k 1j 7 a -ga53h \
-2c 1l -eixjh s @5,1 r a @u,2 -2 @2,1 q k @9,1 2 @b,2 7 a @s,2 -1x -g8rpt k @5,2 9 @5,2 @b,3 5 @b,7 5 1j 8 9 f @z,1 -2l -hzy31 r @5,2 2 @5,1 q 9 d @4,1 \
-1 @b,2 d u @4,1 @c,2 e @5,2 @d,2 e 8 9 1k -hykb3 -2b -hykpd k 1k -hzyvj 8 @5,1 l @b,3 6 @b,7 1j 8 a @1c,2 -2g v @17,2 @y,2 f g @2k,1 -c @2,1 e g -i1cnh \
d 1m -i1cnf e -hzyh9 m a d @l,2 -12 @2,1 f v 1m -hzy2z d @d,1 l @5,2 -7 @5,2 d g @p,2 -y @c,3 @5,1 -6 @5,2 @b,3 -9 @10,2 @5,2 @n,2 m 8 a @21,2 -2y -hzz9t \
l 1k f @3p,1 8 @8,1 s f @3s,1 -7 @b,1 s a 1k d @a,1 -n @c,2 d @a,1 @c,3 @b,3 -j @2,1 r @b,2 -6 @b,2 1f 4 h 1g 7 j @8m,1 -8h @2,1 t j @b1,2 m @b1,2 @5,2 3 \
@b6,3 j 1h -gbivb -1t @b1,3 @5,1 9 -gbj9l k @b,3 3 @b7,2 @5,2 8 @b,1 l 1g 7 i 1l -elp39 -2e -gcwn9 q @5,2 3 @5,2 i k @4,1 -4 p @7,2 @2,1 f @8,2 -c o @8,4 \
7 i @11,2 -27 @1c,2 1h -gcxfr @1h,2 l @b,3 2 k @7,2 @2,1 q 1h k @9,1 -i @2,1 q @b,2 -5 @2,1 r h 1g 8 j f l @2l,1 -3h @2,1 e l @b2,1 c @2,1 f f @31,2 -c \
@b,2 @b5,3 c -i2q11 l @5,2 -7 @5,1 m j d @8,3 -12 @d,7 @6,3 -a @6,2 @by,3 @5,2 d @7,3 -y @c,7 @6,3 -9 @b,7 8 j 1h f @2i,1 -2t -i2qfb q f @4d,1 @c2,3 @b,3 \
-j @b,3 @2v,2 -i2qtl r j 1h d @a,1 -o @2,1 @cp,6 @b,3 -k @b,3 @l,1 @n,3 1g 8 i f @4v,2 -39 1i -gcwn7 f -gbih1 l p @2l,6 -i4477 @2w,3 f o @i,2 -y -gcx1h m \
@5,2 -7 @5,2 o @i,2 -b -i44lh @n,4 @5,2 i d @10,3 -13 @10,4 @2y,3 @1b,5 n @b,5 d @10,3 -y @10,4 -8 @5,1 n @1b,5 @n,4 @5,2 8 i @3l,3 -2u @3l,7 @3w,5 r \
@b,5 i @3l,3 -p p @d,2 @2,1 f @3o,2 -k p @g,2 @2,1 f 1h d o @d,1 -z @f,2 @5,2 c @k,3 o @g,1 -j @i,2 @5,2 c @5,2 4 h 1j 7 j @gj,2 -7i @g8,2 @5,2 3 @5,1 q \
j @gj,2 -3 l @c,2 @2,1 f k m @4,1 -d @6,2 @5,2 c 1m -ga53f f -ga5hp l 7 j 1k -ga5vz -2w @gp,3 @5,1 9 -ga6a9 k @b,3 4 @b,1 l 1k k @c,2 @2,1 r k @f,1 -6 \
@2,1 r 1j @bh,3 -ekc3x -35 p @1p,2 -gbjnx f 1l o @9,1 -c @2,1 f o @9,1 c @b,2 i k @i,2 -i @7,2 p @1s,2 c @1s,2 1m -gbjnv -7 @5,1 m k o @7,2 -x @c,5 \
-gbk25 m @b,3 -a @i,2 @b,5 7 i @29,2 -2x @2f,2 1k 1l -eiybz a @29,2 1l -eiyq9 -7 @b,1 s i @2l,3 -o @2l,7 @b,3 -i @b,7 h 1j @cn,4 @2d,1 -3h @2a,2 e @1n,2 \
@hk,3 -9 -i1d1p @hp,4 @5,2 f m @i,2 -y @2g,3 @5,1 -6 @5,2 @hw,3 @n,2 @i1,4 @5,2 j d @v,3 -13 @d,6 l @b,3 -8 @1b,4 @o,3 d @i,3 -y @c,7 @1b,b 8 j @j7,3 -2y \
@ik,2 @j7,2 @ik,3 1k f @38,1 -j -i1dfz r f @3a,2 -i1du9 r j @ji,a t 1k d @l,1 -k m @3,1 s @2,1 f @e,2 -m m @f,2 @2,1 f 1j @d8,4 @3d,2 -3p @6a,7 p @45,6 \
-i2r7v @45,4 @6a,3 @45,2 @6a,6 o @i,2 @n,6 -i2rm5 @db,4 @10,2 -14 @37,3 @d,1 @37,3 @1b,5 @b,3 @4a,2 n d @10,3 -z @n,5 @10,2 @b,3 -a @i,2 1m 1n @o,2 @2,1 \
e 1o -i2rm4 9 -i1d8t b 8 i @40,3 -3a @3c,2 @40,3 p @41,1 s @2,1 f 1k f o @f,1 -y @2,1 f o @i,1 c @3u,2 f o @l,1 -l @2,1 f o @l,1 d @n,2 i 1k d p @h,1 -13 \
@j,2 @5,2 @4n,2 f d @16,2 -l @j,2 @5,2 @o,3 1k d @16,2 -z @i,2 @5,2 d 1p -i1dfy f -i1dn3 c d @19,2 -x @2,1 g @1e,3 1q -i1du8 f -i1e1d b 2 1f q 5 1g r 9 s \
z @xa,1 -9v @xe,2 z -jsimd d @2,1 e s @z2,2 -d @xn,2 u 1i -jsimb d -jsj0l m @5,2 -8 @5,2 9 t z @8,2 -11 -jr4g5 @d,6 @b,3 -9 @b,7 t @10,3 -z @10,7 @b,3 -9 \
@b,7 r 9 1h -jr4uf -2u -jr58p m 1h s @yc,1 6 -jsjev s s -hzxop -6 @b,1 @h,3 t @i,1 -m @2,1 r t @a,1 -5 @c,2 1h t @l,1 -l @n,2 @b,2 @n,2 s 1g @2x3,4 1i \
-i1b2b -3c @10c,3 @5,1 @10c,3 v @1v,a s @10z,3 -z @10z,6 n g 1i -jtx6r -a @n,3 @5,1 @n,2 @2xi,4 @v,2 -12 @10,7 @1b,a n t @10,3 -10 @7,2 @5,2 @h,2 @1b,6 \
@b,6 r a @3o,3 -2u @31,1 r s @pb,1 -6 -jsjt5 s @b,3 @3c,3 @b,5 a @3o,3 -o @3o,3 @a,1 -5 @2,1 @3z,3 g @40,3 e @5,2 e @2,2 t g @g,1 -k @2,1 f @5,2 d @5,2 5 \
1g @2xr,4 @2l,2 -3w @6j,1 n @2v,4 n @6u,b y @6j,3 @31,4 @n,4 @6u,b 9 10 z 1i -ljq6b -11 -ljqkl n @5,2 -9 @5,2 @b,3 @6,3 @5,5 10 u @n,a @b,3 @n,8 x 9 1h y \
@7m,1 -2v @2,1 s y @7d,4 1h y @3h,1 -m u @c,2 @3m,2 @e,2 -j @e,2 9 1h 10 -ljqyv -n @2,1 s 10 @8e,2 -ljrd5 s @b,2 u @c,3 e @5,2 f @5,2 10 u @i,1 -k @i,1 f \
u @3,1 e @2,2 1g @2xo,4 @3b,2 -3v @3r,7 @7f,5 @b,6 y @74,3 -11 @74,4 @7r,3 @7f,7 18 @7g,2 @2,1 e 1r -jsj0k 9 -jsj7p c a 10 v @3h,2 -1e @3h,1 o @5,2 -a \
@5,2 @b,3 @6,3 1i 12 @6,2 @2,1 e 1r -ljqkk a -ljqrp c 10 g 1i 19 -ll4qr -1d @2,1 d @d,5 @b,3 -l @2,1 @o,3 9 @b,2 g 1i 12 @a,1 -m @c,4 @n,4 @b,2 @n,5 @b,3 \
x a 1h y v @4z,1 -38 @51,2 @5,2 @8s,3 y v @4d,2 @8n,2 @5,2 e @5,1 e 1h y @9a,2 -11 @2,1 f @5,2 d 1s -jsjeu f -jsjlz b y @9d,2 -v @9i,4 e 1t -jsjt4 e \
-jsk09 c a 1h 10 v @5n,1 -1e @5p,2 @5,2 e @5w,2 10 v @5n,1 @5u,3 @5,2 @5u,3 @n,2 g 1s -ljqyu -11 -ljr5z b @5,2 3 @5,1 c @b,3 2 @6,2 @5,5 10 g @s,1 -v 1t \
-ljrd4 f -ljrk9 b g @6,2 3 @6,1 c @5,2 2 @5,2 q 5 1j @j5,4 -hzy31 -7z @1b8,2 z -jr5n1 e @2,2 s @1ch,2 -e @1aq,2 f @1ae,2 u 1m -jr5mz -8 -jr619 m @5,5 9 t \
@r,2 -11 @a,2 f @a,1 l z @l,7 -7 @5,2 t @x,3 -10 @x,7 @18,a n r @1ds,3 -2z @1dn,2 1k s @1dt,2 -jr6fj s s @9,1 -7 @2,1 t 9 1k t @a,1 -m @c,2 t @c,2 -jr6tt \
t @b,3 -l @b,3 @9,1 @b,3 1j @j5,4 @2y,2 -3d @1d6,3 @1dt,4 v @33,a s @1dt,3 -z @1dt,6 l g 1m -jsk7f @n,4 @5,4 a t @10,3 -11 @10,7 @1b,a n t @10,3 @3t,4 \
@10,3 n g @i,2 -9 @b,7 r a @3o,3 -2z @3o,3 @1en,2 @31,1 s @b,3 -k @b,4 @3c,3 a @3o,3 -n @3o,4 @n,2 @3z,3 g @4b,3 f @5,2 e @5,2 @h,2 -m g @i,2 @2,1 f 5 1j \
@j2,4 @20,2 -3x @1v,2 @2s,5 @6r,8 @2b,3 y @6g,3 @3l,2 @n,6 @6r,b @j2,3 @8,2 -12 @o,6 n @b,3 @3m,2 @b,6 10 @10,3 @n,8 @b,3 @n,4 -ljrrf @b,3 x 9 1k y @33,1 \
-30 @2,1 t y @7a,4 @b,3 @3l,2 @b,6 9 1k 10 @c,4 10 @c,3 u @b,3 @4k,2 @b,3 @4k,3 1j @in,4 @1q,2 -3i @3c,7 @6x,b y @6m,3 @3z,4 @6x,9 n 1m 18 @c,1 -9 @2,1 \
@br,2 9 @ik,3 @g,2 -13 @34,7 v @6,2 @r,2 o @5,3 -ljs5p n 10 g @7,2 @42,2 o 1m 19 @d,2 @2,1 f 1o -ljs5o 9 -jr68d b g 1m 12 @a,1 -l @c,2 @r,1 9 @8,3 @k,6 \
-ljsct c x a @46,3 -3d v @3k,2 @7p,2 @49,2 -l @4k,4 @86,a y @84,2 -m @84,2 @5,2 f @2,2 a 1k 10 @10,2 -13 @j,2 @5,2 f @2,2 10 v @o,4 @5,2 @o,3 @n,2 @16,2 \
-12 @1b,4 @n,4 @1b,4 g @5,2 e @n,2 1f q h 1g @2wr,4 @w8,2 -9j @1kr,7 l @nn,3 -jtxl1 @ny,4 @5,1 m s @i,3 -z @1i5,3 @1lp,6 @n,6 -9 @5,2 j t @10,3 -13 @10,7 \
@b,3 @j,3 @5,5 t @10,3 -10 @c,7 @1b,4 1r -jtxl0 n -jtxs5 c 1i 1u @9,1 -k @2,1 d @b,2 a @b,2 r j 1h s -i2qfb -37 l @xa,2 @my,2 @x1,2 -k l @x2,2 @nd,3 s m \
@1iq,4 m -jtxzb c @2,1 f s m @l,2 @1il,2 m @ws,2 -jtydl f j 1h t @13,2 -13 @oj,2 @5,2 @o1,6 t @19,2 @o1,3 @5,2 @xj,3 1h t @19,2 -10 1s -jtxza e -jty6f c \
m @6,2 2 @r,2 @5,2 3 @b,2 t @1i,2 -v @os,5 m @6,2 2 @6,1 b @5,2 3 @b,2 1g @2y0,4 @57,2 -44 @1nh,4 @1qv,2 n p @5c,6 -jvbr7 -9 @46,5 s @1nk,3 -1b @1nk,7 o \
@l,2 -b @4r,6 1v @f,1 -k @b,1 d 1r -jvc5g @4r,2 b i t p 1i 1w @1d,1 -1f @55,7 @b,2 @n,1 -l @2,1 e @b,4 b p @5s,3 -m @vg,3 @c,4 @b,2 @l,1 @1c,4 @y,4 t o \
@10,3 -1c @10,4 9 @1b,5 @20,7 c o @10,3 -n @1n,6 @7e,3 @1y,5 @n,4 r i 1h s @1q2,2 -38 @6x,2 p @5o,1 d @5o,5 s @1q8,2 -v @70,2 p 1t -jtydk c -jtykp c @5,2 \
3 @5,2 1h s @1qe,2 -1b 1s -i2qfa f -i2qmf b o @x,2 1 @x,2 @6f,5 s o 1t -i2qtk -w -i2r0p c @5,2 3 @5,2 o @13,2 1 @18,7 i 1h t p @w,2 -1g @11,7 @b,3 @1c,7 \
b t @29,3 -v @7e,2 @11,5 @b,3 1 @b,7 1h t @2c,3 -1c @v,2 @5,2 4 @5,2 @b,3 2 @b,4 @92,4 @2c,3 -v @2c,7 @2n,b h 1g @319,4 @8v,2 -4d @85,3",
  "@129,2 1i 1a @9,1 -l @74,7 l @12w,3 @7g,6 @n,3 @b,2 @n,5 @73,3 y m @10,3 -1c @8r,8 @1b,a m @1b,9 @n,3 @1b,4 @y,6 j 10 l @13e,3 -1f @12r,3 -ll550 @13p,6 \
@13d,4 @b,2 -ll5c5 c l @13p,7 @n,5 @b,7 b @n,2 10 m @10,3 -1e @10,7 @b,2 1x @p,3 8 @5,2 6 @5,2 @h,2 2 @h,1 d m 1i 12 1y @b,1 -n @2,1 7 @5,2 7 @2,2 @i,2 3 \
@z,3 12 @z,c @h,3 x j 1h y l @gn,2 -39 @fw,1 c @5,2 3 @g1,2 @b,3 @g7,2 @b,5 c y l @fu,2 -w @85,3 @fz,4 @b,3 @ga,8 1h y @h7,3 -1d @10,3 @85,4 @hi,b y @ha,3 \
@9r,4 @10,3 b @hl,5 @1m,6 j 1h 10 l @15l,2 -1f @161,7 @b,3 @161,5 @b,3 10 l @15o,2 -w @15t,4 @15y,3 @b,3 @15z,3 @b,5 1h 10 m 1s -ll5ja -1e @10,3 @5,1 3 \
-ll5qf @2n,3 @6,1 1 @b,1 d @5,2 2 @b,2 10 m @v,2 -v @10,7 @b,3 @1b,8 1g @330,4 @9j,3 -4b @97,8 1a @il,8 c p @9j,3 -n 1b @o,2 @2,1 7 @f,2 3 @9x,4 1c @9y,2 \
@r,1 7 @5,2 7 @5,2 @h,5 y o @19,3 -1d 1d @ik,2 @2,1 8 @x,6 1a 1e @a,1 -m @c,2 @5,2 6 @h,3 @ig,1 2 @j3,4 18 @u,2 @j4,2 8 @5,2 @i,4 @1w,6 @z,4 7 1e 1z \
-jvbr6 7 -jvbyb c @5,2 -5 @5,1 d 1r 18 @16,1 -a @2,1 e 18 @r,1 -1 @2,1 e i 10 p 1i 19 1b @9j,1 -1v @a2,2 @5,2 @a7,9 19 1c @1fk,2 -lmjb7 7 @5,2 7 1z -lmjb6 \
7 -ll4xv c @k,2 -9 @k,2 p 1i 12 @x,2 @b9,3 @12,3 1z -ll4qq @l,2 d @l,2 -a @bu,2 @k,2 1c @d,2 -m @y,2 @13,2 -5 @5,2 @b,3 @6,3 @b,5 1r 12 @1f,2 @2,1 e 12 \
@x,1 -1 @2,1 e 10 o 1i 19 1d @l,2 -1t @q,4 -4 -lmjib c @b,3 -6 @1p,2 @11,3 @b,2 1r 19 @11,4 19 @z,1 -2 @11,2 @z,2 1e @j,2 -10 @j,2 @o,4 d @b,3 -6 @b,7 \
@z,2 -lmjpg -9 @2,1 @z,6 @1kz,3 @1o,3 -12 @1o,7 @1z,c @30,7 @10,2 f @z,2 @1o,3 -11 @1j,2 @1t,4 @1z,6 @z,8 @1z,4 @z,5 x i 1h y @ny,3 -3o @o9,h c y @ny,3 \
@ft,4 @o9,7 @ei,4 @o9,5 y @ny,3 -1d @ny,7 @o9,5 c 1s 18 @c,2 @s1,2 18 @9,1 -2 @2,1 e y @o4,3 -1a @of,a 2 @b,3 18 @c,2 @2,1 e 18 @9,1 -2 @2,1 f i 1h 10 p \
@ee,2 -1w @ee,1 @ej,6 @b,3 @6,3 1s 12 @f6,2 @2,1 e 12 @9,1 -2 @2,1 f 10 p 1t -ll5xk -1a @ep,3 @5,1 3 -ll64p @35,3 @6,1 1 @b,1 d 1t 12 @c,2 @2,1 e 12 @f,1 \
-2 @2,1 @1nt,3 o 1s 19 @15,1 -1t @17,2 19 @17,4 @b,3 -c @2,1 f @b,2 -3 @b,2 o @1u,3 -d @1u,7 @b,3 @n,2 @25,7 o 1t 19 @26,2 @1p,2 19 @1p,4 @b,3 -b @b,6 f o \
@2c,3 -d @2c,6 f @b,3 -c @b,7 q h 1j @182,4 @1l5,2 -8j @2fr,7 l @1d8,2 -9 -jsklp @1jz,3 -7 @5,2 s @i,3 @2ck,4 @2h6,3 n @i,3 -a @i,1 @1e0,4 @5,2 j t @10,3 \
-13 @10,7 @1b,5 @o,6 t @i,3 -11 @c,3 1w @d,2 @2,1 e 1o -jsklo 9 -jskst c m 1m 1u @a,1 -l @c,6 b @b,3 -j @b,7 r j 1k s l -hzyvj -3b @2,1 f l -jr6fj d \
@1c0,2 @1ma,2 -l l @1lh,4 1k s @2i2,2 -10 @2d2,2 m -jskzz d @2,1 f s @2i5,2 -l @2i5,2 m @1ck,4 j 1k t @13,2 @1dv,3 @5,2 @1mp,4 @16,2 @1dv,3 @5,2 @o,3 1k t \
@16,2 -10 1p -jskzy f -jsl73 b m 1p -jr6fi 3 -jr6mn b @b,2 4 @5,2 t @1f,2 -w 1q -jr6ts f -jr70x b @8,2 3 @8,5 1j @188,4 @5d,2 -46 @2hr,3 20 @5j,2 @36g,2 \
1o -i1d1o @2hr,3 p 1m 1v @a,1 @47,9 @b,2 @47,8 s o 1m 20 -i2r7v -1b @2ir,3 @10,4 @b,3 -j @2j2,7 o 1m 1v @a,1 -l -jtyrv @5u,6 @b,3 -k @b,3 -jtz64 @b,3 i t \
p @6j,3 -1g @6j,7 @b,3 -k @b,7 p @6u,l c t o 1m 1w @1n,1 -1d @20,4 a @o,3 @b,2 -k 1e @3,1 f @2,1 7 @23,2 2 @e,2 o 1m 1u @a,1 -l 1d @14,2 @5,1 8 @t,2 1 \
@24,3 1u @r,2 @2u,2 7 @5,2 7 @h,7 r i 1k s @2lh,2 -3c @2ku,5 p @6h,2 2 @6s,2 @6m,3 @5,2 s @2lq,2 -x @2l0,2 g @2l0,2 p 1q -jsle8 2 @6k,2 @5,2 4 -jslld c 1k \
s o @13,2 -1b @13,1 b @5,2 4 @5,2 o @18,9 c s o @16,2 -x @16,2 @5,2 5 @5,2 o @1b,3 @16,1 @1b,6 i 1k t @29,3 -1g @w,2 @5,2 3 @5,2 @2k,5 @b,6 t @2c,3 -x \
@2c,1 c @5,2 3 @11,2 p @97,2 @2n,2 @b,3 4 @2s,2 1k t @2c,3 -1c @2c,7 @2n,b t @2c,3 -x @2c,7 @2n,5 @1b,4 @g,2 h 1j @19q,4 @ev,2 -4e @1t4,3 1a @1tk,4 @7e,3 \
@1sh,2 l @1tw,3 @81,2 f 1o -jr618 8 @c,1 c @b,3 @8o,6 @b,2 y m @10,3 -1d @9c,8 @b,2 @o,5 @8c,3 m @1b,5 @n,7 @1b,7 @n,3 j 10 l @1ut,3 -1f @2,1 e @1u9,2 a \
-ljsct b @b,3 -k @b,7 l @1v4,6 @1uw,5 @b,b 10 m @10,3 -1e @10,6 c @b,3 @o,2 @b,6 m @10,3 -m @n,8 @1b,3 1x @1c,2 @2,1 7 @e,2 2 @e,2 x j 1k y @hj,2 -3d \
@ho,5 @h0,2 f @gv,1 c y @hm,2 -x @hr,8 y @hj,3 -11 @hj,6 c @b,3 2 @6,2 @8o,3 @z,3 m @8d,2 @8o,4 @5,1 3 @5,2 @b,3 @8o,4 @5,1 @8o,2 c j 1k 10 l @11,2 -1g \
@11,3 -ljsjy @11,3 l @6,5 @5,3 -ljsr3 c 10 @2b,3 @iy,4 c @8,2 @j6,5 c 1k 10 m @p,2 -1f @p,2 @5,2 4 @5,2 @b,3 2 @b,4 @15,2 d 10 @26,3 -y @26,3 -ljsy8 @26,3 \
m @6,2 @2h,4 @b,2 -ljt5d c 1j @18h,4 @8d,3 -4d @7q,7 @b,2 1c @82,3 8 @5,2 6 @5,2 @h,2 @gs,2 @i6,3 18 1b @b,1 -m @2,1 7 @5,2 7 @i,7 @h,2 @u,2 @9c,2 7 @5,2 \
@h,8 y o 1m 1a @hq,2 -1e @h9,2 @5,2 @he,2 7 @10,6 1a @hq,2 @l0,2 8 @hv,3 21 -jtyru 7 -jtyyz d @k,2 -b @k,2 o 1m 18 @x,2 -m @12,5 @l,3 -jskej c @l,2 -a \
@25,4 1e @d,2 -l @d,2 @5,2 -4 @13,1 c @b,3 -5 @b,4 -5 @1e,3 18 @u,2 @2,1 e 18 @x,1 -2 @2,1 @195,4 1m 19 1b @9g,1 -1v @9i,2 @5,2 7 @2,1 8 @9n,5 @h,2 1c \
@ap,3 7 @5,2 @h,8 p 1m 12 @u,2 @av,2 8 @z,4 @am,5 d @h,2 @u,2 @h,3 @z,4 @h,3 3 @ch,3 @28l,3 1d @dt,2 21 -ll6bu 8 -ljryj c @8,2 -5 @8,2 7 @8,1 d @p,2 -b \
@16,3 19 1e @d,2 -m @d,2 @5,2 -5 -ll6iz @3o,3 @6,2 @w,2 @5,2 -4 @5,2 1o 19 @u,1 -a @2,1 f 19 @x,1 -3 @2,1 f o 1m 12 1d 21 -ljrre -12 @10,3 @5,1 @u,3 @b,3 \
@6,2 @b,6 @1t,2 -a @dz,4 @1i,3 -l @1i,4 @n,3 @b,3 -6 @24,5 @2m,3 12 @2n,2 @1t,2 12 @x,1 -2 @1t,2 x i 1k y @m7,3 -3u @mi,f @l7,3 y @m7,3 @du,2 @l7,4 @b7,2 \
@mi,a c 1k y @m7,3 -1e @1b,7 @mi,5 @1b,7 @mi,l @p5,3 10 p @dk,2 -1h @dp,6 @2n,3 @6,4 @f5,6 p @dk,2 @gh,4 @dp,4 @b,3 2 @6,2 @b,5 1k 10 o @fb,7 @f0,3 @b,3 \
@fb,9 o @v,2 -y @10,7 @b,3 @1b,2 d @5,2 3 @b,2"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block014
