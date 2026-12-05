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

/-! Deterministic central-range partition subtree with 2237 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block102
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (1 / 2), (830357142857 / 1000000000000)], ![(4111 / 6400), (9 / 16), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨6900, "1r 1 h w 2 r w 0 65r 9vk 1 x 1s 2 2o4u0rbt 36ujjmkg 0 c4v jr4 1 1t 3k 0 ogd 13i8 2 5d1crfzt 6dp3394w 1 1v 3k 0 2i1 3y8 0 otn 13i8 1 3l 74 2 \
5bhzblbf @f,2 3n 74 0 p6x 13i8 0 1e77 270g 2 24r4o7zt 2jvmu3nk 0 1ekh @6,2 apb0synf cre66i9s 2 aque8tbt @3,1 1 3p 74 1 3r 74 1 7j e8 1 7f e8 1 7h e8 2 \
auotug0r @l,2 aw87aap5 @3,2 25tw2x2h @x,1 2 2phaa4o5 @23,2 1dtx 270g 1 75 e8 1 77 e8 1 79 e8 1 7b e8 2 5fq9a6oh @1u,1 2 63 74 1 7d e8 2 5e6vuc03 @9,1 0 \
1dgn @1r,2 axdqd6pf @13,2 2q5ietcb @10,1 2 26d9s9lt @16,2 5fjc3pcf @f,2 21mz0s5p @19,2 85hahqrh @23,2 z 1s 1 1x 3k 1 1z 3k 1 3t 74 1 3v 74 1 7l e8 1 7n \
e8 1 7p e8 1 7r e8 1 3x 74 1 3z 74 1 7t e8 1 7v e8 2 auazhhcn @16,1 0 427cg6g3 @3x,2 7x e8 1 7z e8 0 1 2 3 4 5 -27nwb 1v7 6 7 -3xgvv 21 -3w2bf 11 @5,2 e \
@2,1 12 5 -26a4f -3u 6 8 7 -3w33x 22 @2,1 11 7 -3w3i7 -p @2,1 11 8 7 -3xhod 2 @b,1 12 @b,2 -q @2,1 13 @15,3 -2r 9 @10,2 23 @10,2 7 -3yvgb f @2,1 13 5 \
-27oov -3y 9 @u,3 24 @2,1 12 7 -3xi2n -q @2,1 13 @15,4 @2,1 13 @b,4 14 3 4 a 6 b c @28,1 -4g @2,1 q c d -3w2bd c -3w2pn d @5,2 d @5,1 e b e @f,1 -q @h,2 \
e @c,4 @h,6 6 f c d g -3unqx -1i @2,1 k h -3uo56 -7 -3uocb 7 d g @k,1 6 @2,1 k h -3w2pm -6 @b,2 c d i -5lvax -8 @2,1 k h -5lvp6 -6 i -5lvwb 7 @2,1 k @e,3 \
-e @e,3 i @f,2 @2,1 k @h,2 -d @h,2 f e @19,3 -1i @19,5 -3w2wr @1k,a g @c,2 @2,1 k e d i -5n9vd -s @2,1 @19,6 l @19,2 -e @2,1 l @h,3 -f @2,1 l h i -5na9m \
@1q,8 a 6 8 b @5t,1 -5y c -3uojh 13 @5,1 r b @5w,1 -1h c -3uoxr 13 @2,1 r @h,3 -q e @3,1 @h,6 e @6g,2 @2,1 r 6 8 f c j -3uojg -1h -3uoql 6 @5,2 k @5,1 7 \
c j i -5lw3g 7 @2,1 k i -5lwal -e @2,1 l @b,3 0 @b,7 f c k -3uoxq -29 g -3up4v 6 @2,1 k k g @9,1 0 @2,1 l @b,2 -e @b,2 c k i -5lwhq -d @2,1 k i -5lwov -e \
-5ki4f l @b,3 0 @2,1 l @b,3 @2,1 k 8 f e j g @24,1 -1i @2,1 l g @27,1 -e @2,1 k j g -3w33w 1 @2h,2 g -3w3b1 @b,2 l e @29,3 -e @2,1 l @29,4 k @b,3 1 @2k,8 \
e @2c,3 -2a @2,1 k @2c,4 l @2n,b e @2n,9 @2,1 @2n,b l 4 a 9 b l @bb,1 -4i @2,1 r l @a8,4 e d -3xgvt e @9w,2 b m @f,1 -q @2,1 s m @c,2 c -3xha3 @h,4 @5,2 \
9 f l @8d,3 -1l @2,1 l @8d,2 -7 @8d,4 @e,4 -e @8r,3 g @8s,2 @2,1 l @h,2 -e @h,2 @8d,4 -t @8d,5 -7 @2,1 l i -5nagr -d @2,1 k @h,3 -e @8u,6 @2,1 k @h,4 l f \
m d g @25,1 -1k @1i,d @h,3 -e @2,1 l @h,b m @1i,3 -u @1i,7 @1z,3 -e @2,1 @h,4 -f n @i,2 @2,1 f @k,3 -l @k,7 a 9 8 b @fk,1 -66 l @ad,1 14 @af,3 l @ab,1 \
-1i @ad,2 l k -3w3i6 d -3w3pb 7 @5,2 l @5,1 6 @q,3 -x m @o,1 15 @5,1 s b m @o,1 -1j @gg,1 s m @q,4 6 @5,2 m @v,2 9 8 f l @8v,3 -1s @2,1 l @8v,3 @2,1 @b,4 \
0 @b,7 l j i -5nanw @96,2 @8v,3 -d @bq,4 @b,1 0 @2,1 l i -5nav1 -e @2,1 l f l k g @1l,1 -2c @8v,7 @b,3 1 @2o,2 g @1z,1 -e @2,1 l @8v,4 -f @2,1 m @8v,2 -f \
@2,1 m k i -5nb26 @96,6 o @97,2 @2,1 f 8 f m @2f,3 -1z @2q,a 1 @b,7 m @2f,3 -f @2,1 m @2f,5 @2q,5 @b,6 f m @2f,3 -2e @4d,2 @2f,2 -f @2,1 @b,4 0 @b,7 \
@2f,4 -f @2,1 l i -5nb9b -e p @2f,4 @e,3 -e n @3,1 m @2,1 f i n @i,1 -u @2,1 f @5,2 7 @5,2 2 3 q 5 6 -24wcm -dv -26ax2 1f 6 7 -3w3wm n c -3upc6 13 @5,1 q \
@8,2 -d e @3,1 @8,2 r 5 6 -24xqm -4q @2,1 1f 6 r 7 -3w5ai o -3uqq2 13 7 -3urim -r @2,1 12 @b,3 3 @2,1 13 7 -3w632 -s e @c,1 14 @2,1 r q 5 9 @1i,1 -3h \
-27phi 1h 9 7 -3xih2 n l @1a,1 14 @1c,2 @8,2 -c m @1k,2 @5,1 s 5 9 -26cb2 -4v @2,1 1h 9 @1k,4 l @3,1 14 @2,1 s @1c,2 -1k l @3,1 14 @2,1 s r 7 -3xjuy -p m \
@f,1 15 @h,4 -1l m @3,1 15 @h,2 3 q @pw,4 s -3upc2 -58 -3upxi @5,3 f @5,2 @6,3 0 t -3upxg d -3uqbq 6 @8,2 8 @8,5 b e s -3w3wi -w @o,1 d @5,2 e -3w4hy d e \
s u @u,2 @2,1 k @o,2 -7 @w,3 @b,2 8 @2,1 l @b,2 -8 @b,1 7 6 f c s g @c,1 -1p @e,3 g -3tbd0 -8 @2,1 k g -3tbra -e @2,1 l @h,3 -d @h,4 @w,2 @2,1 l g @z,1 \
-f @h,2 c s i -5kibm -q v @3,1 k @2,1 e t i -5kix0 -l @2,1 k i -5kjba -e @2,1 l s i w @g,1 -d -5lww2 e @5,2 7 @n,5 -m @2,1 l @n,5 f e @1r,3 -1i x @2y,2 \
@2,1 e @1u,3 -l @2,1 k @1u,2 -e @2,1 @2b,5 y @2c,2 @k,5 -m @2e,4 @k,3 e s i x @1s,1 -r @1u,2 @5,2 7 @5,2 t i -5lxhg @1u,4 -5lxvq @2h,5 y @g,1 @2h,3 @5,2 \
@n,7 y @3,1 l @2,1 f i y @r,1 -t @2,1 e y @u,1 7 @5,1 f a 6 r b c @9e,1 -6j @2,1 r c z -3uqq0 d -3tcju 6 @5,2 l -3ur4a 6 b c @9c,1 -1p @9e,2 c 10 -3tcy4 \
d -3tdce 6 10 u -3urik l @8,1 k u @9,1 -e @2,1 k r b e @13,1 -1f @15,2 e @15,3 u @11,2 @2,1 l z u @9,1 1 @2,1 k @b,2 -e @b,2 b @as,2 -2b 10 @15,1 r \
-3urwu 6 e @1c,3 7 @1e,2 u @a,1 -f @1c,1 l @b,3 1 @b,5 @2,1 l 6 r f c z g -3tc5k -29 @2,1 l g @2s,1 -f @2,1 l @b,3 1 @2,1 k @b,2 -e @b,2 c z i -5kjpk -e \
@2,1 l i -5kk3u -e @2,1 l @b,3 0 @b,4 -f @b,2 f c 10 g @3b,1 -2b @3d,2 g @3d,4 @b,3 1 @2,1 l @b,2 @2c,3 c 10 i -5kki4 -d @2,1 l i -5kkwe -f @2,1 l @b,3 1 \
@b,5 w @c,2 @2,1 e r f e z g @3z,1 -1w @5c,2 g @41,2 @2f,1 k @b,3 @4c,2 @b,4 y @2r,2 @5,1 e e @2i,3 -s x @2j,2 @2,1 e i x @2k,1 -s @2,1 e @5,2 7 @5,2 z i \
y @3e,2 -5lya0 f @5,2 7 @n,3 y @g,1 -t @i,2 @5,2 @n,2 f f e @33,3 -2s @33,5 x @34,2 @2,1 @e,3 @5g,1 -d y @f,2 @2,1 e g @5j,1 -t y @h,3 @w,3 i x @3b,1 -s \
@2,1 e @5,2 7 @2,1 f i x @3e,1 -u @3g,2 @5,2 8 @5,2 10 i y @g,1 -e @i,2 @5,2 @n,2 e i y @g,1 -t @i,2 @5,2 7 @2,1 f q @wb,4 @fp,2 -4x @fp,1 c @5,2 f @fu,2 \
l s u @7,1 @fu,2 l t u @eo,4 u @eo,2 @cu,3 @h,2 -c @2,1 @h,3 -3w4hw @h,4 -3w4w6 @cr,2 k b m @16,2 -1h @16,2 @1b,5 m @1b,4 @u,6 @2,1 m @u,2 -f @2,1 @1b,b \
@2,1 @1b,4 @h,2 9 f @ep,4 -2d 11 @ep,7 @f9,2 @h3,4 @f9,4 @14,2 o @f9,d o @l,2 @2,1 e l s i 11 @ei,1 -16 @2,1 f @5,2 6 12 -5lww0 f -5lx36 7 t i 11 @eo,1 \
-t @2,1 e @5,2 7 @ev,3 11 @eo,1 -u @eq,2 @5,2 @ev,3 s i o @v,2 -s @v,2 @5,2 7 @5,2 @b,3 0 @b,4 8 @1b,4 o @1b,4 @5,2 @1b,4 o @1b,4 @5,2 @1b,3 f m @33,3 \
-1z p @33,2 @50,2 t g @48,1 -m p @34,2 @2,1 f @36,2 -u p @3,1 m @2,1 f s g n @m,1 -s @o,2 @5,2 7 12 -3w3wg e -3w43m 7 @w,3 -t n @u,1 m @5,1 e g @57,1 -t \
n @42,3 f m s i p @2k,2 -17 @2p,7 @b,3 @30,5 @3b,2 8 t i p @2t,1 -u @2v,2 @5,2 @30,4 p @30,4 @5,2 @4b,5 n 12 -5nbgg -t @10,3 @5,1 8 -5nbnm 7 n @4b,c n \
@1b,4 @5,2 8 @1b,3 n @14,1 -v @16,2 @5,2 8 @kh,3 9 r b @sa,2 -6s z -3w5ag r -3w5oq 7 @j7,4 7 @ev,2 @j7,2 -f @ji,7 @b,6 b l @jg,2 -2c @jg,2 10 -3w630 m \
@5,2 @ja,4 @jl,6 @ja,2 @b,3 2 @b,7 r b m @1u,2 -1h @1u,1 6 @5,2 m @1z,2 m z u @7,1 @1z,a @b,1 1 @k,2 u @l,1 -f @2,1 l b m @1u,2 -2e -3w6ha @1z,3 n 13 \
@6,2 @2,1 l m @1r,3 -e @2,1 m @22,7 @l,1 @ln,2 @b,5 m 9 r f l @im,3 @c0,2 @1t,2 @2,1 e @ip,2 -t 11 @1w,2 @2,1 f @h,3 -e o @3,1 m @h,5 o @h,4 l z i 11 \
@ik,1 -t @im,2 11 @im,2 @5,1 e i 11 -5lyoa -t @2,1 e 11 @im,4 z i o @g,1 @j9,3 @5,2 @n,2 f i o @l,1 -u @2,1 f @5,2 7 @5,2 f l @iv,3 -2v 11 @2r,2 @2,1 \
@iv,4 11 @iv,2 @5,1 f @h,3 -e o @h,5 o @i,2 @2,1 e @5,2 7 @k,2 @mr,3 11 @il,1 -t -5lz2k f @5,2 @jf,4 11 @jf,2 14 -5kkwd e -5kl3i 4 @8,2 4 @ji,4 o @o,1 -e \
15 -5lz2j f -5lz9o 4 o 15 -5kki3 3 -5kkp8 4 @b,2 b @b,2 i o 14 -5lzgt -y @x,1 3 @5,2 c -5lzny 3 o @18,2 4 @b,3 @5,1 c @5,2 r f m @4x,3 -22 p @4x,7 p \
@5e,6 @7a,1 -e n @h,3 f g n @d,1 -u @f,2 @5,2 7 @5,2 m z i p @5h,3 e @5,2 8 @4u,3 p @4n,1 -v 16 -5lyo9 f -5lyve 4 p @6,2 3 @6,2 @5,2 b @5,2 z i n @p,1 -i \
17 -5ly9z f -5lyh4 4 n @6,2 4 @6,1 3 @5,2 c @5,2 i n @s,2 -y @x,7 @b,3 4 @6,1 3 @5,2 c @5,2 f m 10 g p @5q,1 -30 @2,1 f @5,2 @bk,2 f g p @5q,1 -u @5s,2 p \
14 -3urwt 7 -3us3y 3 @5,2 c @5,2 10 g n @m,1 -h @o,2 @5,2 7 15 -3urij f -3urpo 3 g n @u,1 -y @w,2 n @r,2 8 @w,7 m 10 i p @5w,2 -x @5w,1 3 @5,2 c @5,2 \
@b,3 4 @67,2 @6c,6 p @6c,3 @67,2 @6c,5 @b,3 4 @b,5 18 @6,1 @8,2 b 10 i n @y,2 -t @1e,6 4 @b,3 @1e,2 @1p,6 i n @1e,3 19 @14,2 @y,2 14 19 @9,1 1 @2,1 b \
@b,2 -8 @2,1 c n 14 18 @a,1 -8 @1l,4 @c,2 b @b,3 @n,3 @b,4 c 1 2 1a 4 5 -292gr -bg 1b @201,2 25 @201,2 @5,2 g @2,1 14 5 -2939b -42 1b 8 7 -3yw8t 26 \
-3xhod 14 7 -3ywn3 -r @1zv,2 @b,3 3 @2,1 @b,4 @2,1 15 4 5 -2ah17 -2x 1c 7 -40a0r 28 @2,1 15 @5,2 h @5,2 5 -2ahtr -48 1c @u,3 29 @2,1 15 @u,4 16 8 7 \
-40at9 3 @2,1 16 7 -40b7j -s @b,1 17 1a 4 a 1b b 1d -3xgvv -4x @25,1 t 1d @1qm,4 f @1qm,5 b 1e @f,1 -r @h,2 1e @c,2 d @c,2 d -3yvg9 f @m,2 1b f 1d @1oq,3 \
-1o @1oq,4 -3xha2 -7 @2,1 m g -3xhh7 @1p7,b @f,1 -6 @2,1 l @h,3 @2,1 l 1d d i -5ooft -u 1f @1oq,9 m @1oq,2 -f @1pa,4 @k,1 -f 1g @3,1 m @2,1 @k,3 -5oou2 \
-l @2,1 l i -5op17 @1pa,3 f 1e @1o,3 -1m @1o,7 @25,4 @1o,2 @25,b @h,5 m 1e @1l,3 -w @1k,2 @1i,3 -7 @2,1 n @1i,2 -f @2,1 @22,5 @h,5 -6 @2,1 m @1z,3 @h,2 a \
1b @1qj,3 -6g 1d @3,1 16 @2,1 t b 1d @72,1 -1l @2,1 t 1d k -3xi2m @1r9,4 @5,1 m -3xi9r 7 8 b @6j,1 -y 1e @q,3 u b 1e @o,1 -1m @q,2 1e @q,3 @l,1 8 @q,4 8 \
1b 8 f 1d @1o8,3 -1w @1o8,6 m j g -3xhoc 0 @2,1 m g -3xhvh @b,2 l 1d @1oj,8 -f @2,1 @1ou,4 1 @b,7 f 1d @1o8,3 -2g @1oj,a @1r9,2 @b,6 1d @1oj,4 1f @1o5,5 \
1f @1o5,4 @5,2 @1o5,3 @1op,4 1g @k,5 1g @k,4 @5,2 @k,2 g 8 f 1e @2u,3 -22 @2u,4 -f @2,1 @35,4 1 @35,5 @b,2 1e j i -5op8c -g @2u,6 n @b,3 0 @2,1 n i \
-5opfh -f @2,1 n f 1e k g @4q,1 -2i @4s,2 g @4t,1 @35,5 @9,1 1 @b,4 -e @2,1 m 1e @2l,3 -g 1h @2l,3 g i 1h @2l,4 @5,2 @2l,3 k i -5opmm -f 1i @i,1 @1rw,2 f \
i 1i @k,4 @5,2 @k,3 4 a 1c b 1j @cg,1 -5c @2,1 u 1j @cd,2 c -3yvuj g @5,2 e @5,2 b 1k @f,1 -s @eg,1 u 1k @c,2 d @h,4 f @5,2 1c f 1j d g @9,1 -1s @ad,d \
@h,3 -f @2,1 m h -3yvui -6 @e,2 8 @e,2 1j @ar,9 @aa,8 d i -5q309 @ar,8 @b8,5 n f 1k @1f,3 -1p @1f,6 -3yw1n 8 @2,1 n @e,3 -g @2,1 n @e,3 @d,2 1k @19,3 -b \
@2,1 n @19,b @h,3 -g @h,4 -5q3ei -6 @2,1 n i -5q3ln @h,2 o a 1c @br,3 -6r 1j @bp,1 17 @5,1 u b 1j @bp,1 -1n @i5,1 u 1j @bm,2 e @cc,2 @5,2 n @br,2 @q,3 \
-10 1k @3,1 18 @2,1 w b @n,1 -1p 1k k -3ywn2 19 @n,3 @5,1 o -3ywu7 8 1c 8 f 1j @8y,3 -20 @99,6 n @99,8 @b,3 1j @99,4 @2,1 m @8y,5 @b,3 1 @99,8 1j @8y,3 \
-2k @99,5 @2,1 n @99,5 n @b,5 1j @8p,3 -h 1l @8p,2 @5,1 g i 1l @8i,1 -v -5optr g @5,2 @99,7 @2,1 n i @e,1 -f 1m @3,1 n @2,1 h 8 f 1k j g -3yw8s -26 @2o,1 \
n @2z,7 @b,1 1 @2,1 n g -3ywfx @b,3 1k @2o,3 -h @2o,6 o @2z,a o f 1k @2o,3 -2n @2o,7 @2z,a o 1k @2f,3 -i @2,1 o @2f,2 -g @2,1 o @b,3 1 @b,7 2 1a q 5 1b \
-27phi -em @2,1 1j 1b @21s,2 o 1d @3,1 14 @2,1 t 7 -3yx1i -d 1e @6,1 16 @8,2 5 1b -27qvi -52 @2,1 1k 1b @21j,3 o 1d @21j,2 @5,1 t 7 -3xkni -1m 1d -3w632 \
16 @2,1 t @h,3 -q 1e @3,1 16 @2,1 u @h,2 -1n 1e @3,1 16 @2,1 u q 5 1c -2941y -3r @2,1 1m 1c @1l,2 o 1j @3,1 17 @2,1 u @1t,3 1k @8,3 v 5 1c @1r,1 -5a \
-295fy @n,2 r 7 -3yyfe p 1j @1a,1 17 @1c,3 -3yz7y -1o 1j @1a,1 17 @2,1 v @h,3 -r 1k @3,1 18 @2,1 v @h,2 @9h,2 @f,1 18 @5,1 v 1a q @se,4 s -3xigy -5s \
@1lv,3 @5,1 g -3xj2e d 1d @1lv,g @1mc,4 -d @2,1 m @h,a l b 1e @16,2 -1j @16,1 e @5,2 f @5,2 1e s u @7,1 0 @2,1 @1b,4 -7 @1b,9 @f,1 -d @2,1 m t u -3xj2c \
-8 @2,1 m u -3xjgm @h,3 @u2,3 s g 1f @1u,1 -2h @25m,2 1f @1ir,2 7 @1ir,2 @5,2 8 @1iw,5 -u 1f @1e,2 @2,1 f @1iw,2 @8,2 @10,2 @2,1 f s g 1g @1js,4 1g @z,9 \
8 @z,3 -v 1g @3,1 n @z,4 @8,2 @3,1 n @z,2 1d s i 1f @1if,2 -19 @1if,2 @1ik,5 @b,3 @1ik,2 8 @5,2 7 @b,1 8 t i 1f -5nc1w -v @2,1 g 1f @1jv,5 1f @1jv,2 1n \
-5lxvp f -5ly2u 3 1f @6,2 4 @6,1 4 @5,2 b @5,2 s i 1g @14,2 -x @14,2 @1k,5 @b,3 0 @1v,6 8 t i 1g @1k,3 f @5,2 7 @1p,2 i 1g 1n -5ncg5 -v -5ncna 4 @5,2 c \
@5,1 3 @b,2 @1n,3 3 @b,4 4 f 1e s g 1h @47,1 -26 @2,1 g 1h @58,e 1h @58,3 g @49,3 1h @58,3 g s g 1i @x,1 -t @7i,2 1i @z,4 8 @z,9 1i @z,7 1i @58,4 1e s i \
1h @38,2 -1a @3d,7 @b,3 @3o,a 1h @3o,4 @5,2 8 @5,2 i 1h @3o,a @b,3 4 @b,6 4 s i 1i @17,2 -y @5b,7 @b,3 @1n,2 @b,5 8 t i 1i @1g,1 -w @56,2 @5,2 @5b,4 1i \
@1n,4 @50,6 @b,3 @1n,8 a 1b r b 1d @1nq,2 -78 @1nq,2 @1nv,5 1d @1nv,4 @2,1 l @1nk,4 @1o6,4 @1nv,7 m b 1d @1nq,2 -2g @1nq,4 @1o3,3 1 @8,2 7 @8,2 @h,2 \
@1nn,2 -f @1q9,2 u @a,1 -g @k,3 @b,2 2 @b,6 n r b 1e z -3xjuw -1k @25,3 @5,1 n -3xk96 7 1e @25,5 @1u,3 -g @2,1 n @25,c 1e @1x,2 -2i @1x,5 10 13 -3xkng 1 \
@1q6,4 @1w,3 @k,2 @28,7 -f 1h @d,2 @2,1 g @e,3 -e @e,5 1i @e,4 1b r f 1d @1kh,3 -2y 1f @1kh,2 @5,1 f g 1f @1kh,2 @1x,1 f @5,2 7 16 -3ur49 f -3urbe 4 z g \
1g @j,1 -i @2,1 @5,3 @2x,2 f g 1g @o,1 -v @2,1 g 1g 16 -3w5op 7 @o,1 3 @5,2 c -3w5vu 4 1d z i 1f @1k4,2 -y @1k9,7 @b,3 @1kk,2 4 @b,5 i 1f @1kk,4 @1k9,6 \
@b,3 @1kk,2 @1kv,3 @b,3 z i 1g @v,2 -i @10,3 -5ncuf c -5nd1k 3 @b,3 @1b,9 1g @v,2 -z @10,5 19 @11,2 @2,1 c @e,3 -8 @e,5 18 @e,4 f 1d 10 g 1f -3urik -3e \
@1l8,2 1f @1l6,2 7 @1l6,2 @5,2 c @5,1 4 g 1f -3urwu -z @2,1 g 1f @1m7,c 1g @5r,1 -h @2,1 f 1g @u,2 8 @z,3 -3w62z @z,4 1g @z,2 @62,1 f 1g @u,2 8 1o @v,2 \
@2,1 b 14 1o @9,1 1 @2,1 b @b,2 -8 @2,1 c 1d 10 i 1f @1kp,2 -1a 19 @1l1,2 @2,1 b @8,2 1 @8,2 3 @2,1 c @h,3 -8 18 @h,5 18 @i,2 @1mv,2 @b,2 -8 @k,2 i 1f \
@1lc,3 -1b @1l0,2 @1lc,4 @1ln,c @n,2 @1ln,l 10 i 1g 15 19 @1n,1 -u @1n6,2 @29,2 @1p,2 b @b,3 @20,3 @b,4 c @n,2 @2c,2 -8 @n,2 @2c,4 @2n,6 @b,6 i 1g @2n,g \
@b,3 -9 @20,2 @n,2 @2n,9 c @b,3 0 @2y,7 r f 1e z g 1h @at,1 -2h @av,2 @5,2 8 @b0,3 1h @b0,3 f 1h @av,2 8 @av,1 @b0,6 z g 1i @bt,4 @5,2 @bt,2 g g 1i @r,1 \
-w @bt,2 1i @bt,3 @o,2 @t,5 1e z i 1h @ad,2 -10 @ad,1 @ai,5 4 @b,3 3 @at,6 4 i 1h 16 -5nd8p -z @ad,5 @8,2 0 19 -5ndfu 4 @2,1 c @h,2 18 @am,2 @1ws,2 @aj,2 \
@ar,2 c @b,2 @l,1 1 @b,7 z i 1i @1d,2 -u @1t,7 @b,3 3 @b,7 i 1i @1l,2 -10 @1l,5 @1t,8 @h,2 @1i,2 -8 @2,1 c 18 @a,1 -9 @1t,6 @b,4 -8 @n,2 f 1e 10 g 1h \
@bm,1 -3i @bo,2 1h @bj,2 8 -3w6a4 @bo,4 @5,1 4 g @i4,2 @bo,3 1h @bg,3 8 @bg,7 @b,2 -3w6h9 0 @2,1 c 1o -3w6oe @b,3 10 g 1i @19,1 -u @2,1 g 1i @16,2 7 \
@16,2 @1b,6 @j1,2 -10 @j1,2 1i @10,3 7 @10,5 @2,1 @1b,a @b,2 1e 10 i 1h @ad,3 -1b @ad,7 @b,2 -5ndmz @ao,8 @n,2 @ao,m 1h @ao,5 @d0,6 @db,b @n,2 @ao,k \
@db,3 1i @2c,3 -v @2,1 c 19 -5ndu4 -8 @2,1 @2n,5 @2,1 b @b,5 @n,2 18 @a,1 @2n,7 c @b,3 0 @y,2 18 @n,2 @fy,3 1i 14 19 -5ne19 -1c @2n,9 @b,1 1 @2,1 c 19 \
-5ne8e -9 @2,1 c @n,2 @2n,d @dy,3 @b,2 @dy,3 q @1m8,4 @15d,2 -5t @15i,4 @16t,2 e 1j @151,3 -1 @2,1 n @151,9 @2,1 @15i,6 @h,6 n @h,2 -g @2,1 n b 1k s \
-3yx1e -1m @1b,3 @5,1 h -3yxmu f 1k @1b,5 @16c,4 -7 @u,7 s u @o,1 @1b,d o @1nw,3 s g 1l @j,1 -2o @2m,2 1l 12 -3xigw @11l,4 @5,1 9 -3xio2 7 t g @u,1 -v 1l \
@15u,3 @10m,3 -w 1l @10m,3 g s g 1m @x,1 -u @z,2 1m @z,3 @u,1 8 @8,1 9 @w,3 -o 1m @w,2 @5,1 g g @1t,1 -w 1m @w,3 h 1j s i 1l @zf,2 -1c @117,4 9 @5,2 @b,3 \
@zv,a 1l @zv,4 @5,2 @zv,2 h i 1l @zf,2 -x @zf,2 -5ncg6 d @8,3 7 @11f,9 1m 12 -5oq0w @11f,2 7 @5,2 9 -5oq82 8 @b,2 @1f,1 -1 @1k,3 @b,2 @1k,4 1m @1d,1 -x \
@1f,2 @5,2 @1k,4 1m @1f,1 -x @2,1 g 1m @1c,2 8 @1h,7 @60,3 g @3p,1 -2a 1p @3,1 o @42,2 @3u,4 1p @5n,2 @2,1 h @3u,2 -x 1p @5q,2 @2,1 h @q,3 -v 1q @q,8 1q \
@q,7 1q @q,4 1k s i 1p @2k,2 -1e @2v,2 @30,5 @b,3 -1 @b,7 t i 1p -5oqmc -x @2,1 h 1p @30,2 @5,2 i 1p @30,2 -5or0m h @5,2 7 @2,1 h s i 1q @v,2 -w @10,7 \
@b,3 0 @1b,9 1q @14,1 -y @16,2 @5,2 8 @1b,3 1q @19,1 -y @1b,2 @5,2 8 @5,2 a 1c r b 1j @134,2 -7i @134,2 @5,2 o @5,2 1j z u @7,1 7 @13i,2 u @a,1 @139,5 \
@9,1 1 @b,4 -f @2,1 n b 1j 10 -3xkng -2l 13 -3xl1q @139,4 @8,1 2 @8,3 @2,1 n @h,2 @12s,2 -g @13i,2 @153,3 1l @154,2 @136,4 @o,1 -e @2,1 n u @o,1 -g 1m \
@e,4 r b 1k @26,2 -22 @2b,6 8 1k @20,3 6 @20,7 @b,3 2 @2m,5 @2,1 o b 1k @23,2 -2n @23,5 @2b,3 @7,2 @e,2 @1u,2 7 @1u,5 @h,3 @b,2 2 @2,1 o @b,4 o 1c r f 1j \
z g 1l @sl,1 -2p @sn,2 @5,2 @tl,2 g g 1l @ss,4 1l @ss,a z g 1m @m,1 -j @2b,1 h @5,2 @tl,4 1m @t,4 1m @t,7 d @uj,2 1j z i 1l @tl,a @b,3 4 @149,2 @5,2 d \
@rs,3 1l @rk,2 -11 @rs,7 1 @8,2 3 @8,2 @h,3 -8 @re,2 @h,6 @8,2 @h,2 d z i 1m @17,2 -v @1c,7 @b,3 @1n,9 1m @1n,3 @15,2 @5,2 d @12,2 @b,3 4 @1h,8 @7,2 f 1j \
10 g 1l @7n,1 -39 @rp,2 1l @rp,b @7y,2 @rp,3 1l @rp,e 1 @b,4 -9 @b,2 10 g 1m @t0,4 1m @ub,7 d @1b,3 @8v,2 -11 @2,1 h 1m @1b,c @1a,2 @8,2 3 @8,2 1j 10 i \
1l @pz,3 -1c @qa,4 -9 @qa,7 @ql,6 @n,2 @qa,3 @pz,4 @n,4 @b,2 @n,3 @qa,3 @b,2 i 1l @pz,3 -1d @pz,4 -8 @pz,2 @qa,b @n,2 18 @a,1 -8 @c,2 18 @n,2 @qa,4 @n,4 \
@b,2 @n,2 d 10 i 1m @sx,8 @2n,e @n,2 @2n,7 @tk,4 @2n,7 @y,2 d i 1m @2c,3 -1e @2n,f @b,3 @n,2 @2c,2 -9 @2,1 d @2c,5 @b,3 0 @b,7 r f 1k z g @br,1 -2n 1p \
@bp,1 o @5,1 g g 1p @e6,1 -x @2,1 h 1p @br,5 @bz,1 d @n,3 -f 1q @fc,2 @cj,2 g @m,2 1q @ev,2 @p,2 1k z i 1p @a2,2 -y @c5,7 @b,3 @ai,2 @b,3 @ai,4 1p @9z,2 \
-12 @ai,6 4 @b,3 @af,2 @b,6 z i 1q 17 -5orev -k @v,2 -5orew d @8,2 @13,1 8 @18,8 1q @18,6 -5ort5 @x,3 @b,3 @18,8 f 1k 10 g 1p @aa,1 -3c @gt,1 g 1p @ac,4 \
@bn,3 @ac,2 3 g 1p @ac,4 1p @a1,2 7 @a1,2 4 @a9,7 @8,3 10 g 1q @13,1 -v @2,1 h 1q @cs,6 -3xknf d -3xkuk 4 g 1q @15,2 @ia,1 h 1q @15,3 @w,2 @5,2 d @5,2 1k \
10 i 1p @8a,3 -12 @11i,8 @7x,2 @8,2 4 @8,2 @k,2 @b5,9 d @k,3 @8,2 @k,3 i 1p @8f,8 @7s,4 @b2,9 d @n,2 @8f,l 10 i 1q @1m,2 -w @26,5 @1u,3 @7,2 @e,3 4 @20,4 \
@28,3 0 @7,2 i 1q @1u,3 -12 @ak,c d @25,5 @n,2 @25,4 @d7,4 @n,3 @d7,4 @25,6"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block102
