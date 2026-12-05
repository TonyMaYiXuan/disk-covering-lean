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

/-! Deterministic central-range partition subtree with 3706 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block065
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(4589 / 6400), (3 / 8), (642857142857 / 1000000000000)], ![(1207 / 1600), (7 / 16), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11334, String.intercalate " " [
  "20 1 d w 2 49tc17q3 6dp3394w 0 79l 9vk 1 p 1s 2 8dh6b0qn cre66i9s 0 2vb 3y8 1 1d 3k 2 22llutuh 36ujjmkg 0 sif 13i8 0 svp 13i8 1 2p 74 2 8bxsv629 @l,1 \
1 2r 74 2 uge49t5 19xtf1ts 2 23r4xpur @l,1 2 129ettlh 1lf9rta8 1 1f 3k 1 2v 74 1 2t 74 0 ept jr4 0 t8z 13i8 2 44fizqcr @1o,2 5x9 7wg 0 1nf5 270g 2 \
11l6p4xb @r,1 2 8fs8gsr7 @1r,2 1n1v @9,2 8hblwnfl @6,1 2 8iuzci3z @9,2 1mol 270g 1 5r e8 2 1qr8d615 2jvmu3nk 2 8mpey4sx @f,2 8l61ia4j @3,2 uzrtmch @1r,2 \
8o8sdzhb @6,2 4ci8jyer @19,1 2 12xmyi9n @13,1 0 1ly1 270g 0 2bz 35s 1 5d e8 1 5f e8 1 5j e8 1 5h e8 1 5l e8 1 5n e8 2 253l7373 @2o,1 1 5p e8 2 13lv36xt \
@20,2 vj5iyvt @19,2 8s37zm69 @19,2 4f752p3f @19,2 8tmlfgun @6,2 1rtzrv3t @1u,1 0 1l7h @1c,2 1lkr @2f,2 8qjujrhv @3r,2 r 1s 1 1h 3k 1 2x 74 1 2z 74 1 1j \
3k 1 31 74 1 33 74 1 5t e8 1 5v e8 1 5x e8 1 5z e8 1 61 e8 1 63 e8 1 65 e8 1 67 e8 0 1 2 3 4 5 6 7 8 -cvz9x 17v @2,1 q 8 -cw02h f -culi1 r @b,3 -z @b,5 \
@2,1 r 6 7 9 @a,1 -1c a @3,1 r @2,1 g 9 a @p,1 -1 @2,1 g a b -culhz b -culw9 l @5,2 -4 @5,2 @q,3 -22 c @q,5 c @14,1 -1 @2,1 h c @l,2 a @l,1 m b -cw02f -5 \
@5,2 d 5 6 8 -cumal -35 a @3,1 s @2,1 h 8 c @4,1 -b @6,2 @5,2 @d,2 h 6 9 a e -cumaj -n -ct84d l @5,2 -4 -cumot l @b,3 -a @b,7 9 c @7,2 -w @7,2 @c,5 @b,3 \
-a @b,7 5 6 f 8 -ct8in -36 @2,1 s 8 -ct8wx -8 @2,1 s f 8 -cun33 -e @2,1 s 8 -cunhd @b,3 6 f 9 @l,1 -q a @o,2 @2,1 h 9 @d,1 -p a @3,1 t @2,1 h f 9 @r,1 -w \
c @h,2 @5,1 i @h,3 c @x,2 @2,1 i 4 5 g 7 8 -cxdud -5x @2,1 @5f,5 s @b,3 -10 @2,1 r @b,3 h @5r,2 @4n,2 g 7 9 @d,1 -1u i @53,3 h 9 i @53,4 i @4y,2 a -cw0gp \
@53,4 @5,2 @q,3 -24 h @16,2 @2,1 h 9 @16,2 0 @q,2 h @q,a d 5 g 8 i @5u,2 -cw0v1 h @5,2 b e -cw0uz h @4d,2 8 h @c,1 -w @e,2 h @c,2 b @4u,3 @5,1 -4 -cw199 \
l g 9 i @52,2 -19 @57,6 m @b,3 -b @6,2 @5,2 -5 @5,2 9 @10,3 @65,4 @10,3 m @b,3 @n,2 @b,4 @n,2 5 g @5u,3 -38 @5u,4 -7 @2,1 @65,9 @b,3 g @5o,3 -r i @d,2 \
@2,1 h 9 i @e,1 -o @2,1 h i @5p,1 b @5,1 i @k,3 -x h @3,1 t @68,3 h @d,1 -p @k,2 @5,2 c @5,2 3 4 j 6 7 k a l -en6tv -6q -elsnp l @5,2 -5 -en785 m @b,3 -b \
@b,1 m @5,2 -6 @5,2 k a b -elt1z -m -eltg9 l @5,2 -5 @5,1 m @b,3 -b @6,2 @b,5 7 k c @v,2 -24 @16,1 @1b,6 @b,3 -b @6,2 @b,5 k c @v,2 -n @10,3 -en7mf @10,3 \
@b,3 @1b,4 @b,4 6 7 @2c,4 -2h @2c,4 -5 @5,2 @2n,a n @2c,4 @1c,4 @2n,6 n @1d,2 @2,1 e o -eltg8 8 -eltnd b @b,3 -g @b,7 7 @2o,4 -2h @2j,1 n @1c,3 @2z,7 \
@b,6 @2o,4 @4a,2 @1n,4 @13,2 m @13,2 c @1f,3 -m @1f,6 @b,4 -h @b,7 d j 6 k a e -eltuj -3i -ekfod l @5,2 -4 @5,2 @b,3 -a @6,1 m @5,2 -5 @5,2 k c @7,2 -x \
-elu8t @c,4 @5,2 @b,3 -b p -elu8s m -ekfvh b @8,2 -f @8,2 l -elufx b 6 m a e q -ekfa3 -1j @2,1 e p -ekfoc 8 @m,1 @b,3 @n,2 @2,1 @b,5 b a e n @l,1 -m @2,1 \
f @n,6 n @n,9 m c @10,3 -19 @d,3 @1p,1 @d,3 @b,3 -g @2,1 f @b,2 7 @20,2 c @10,3 -l @10,7 @b,3 @n,2 @y,5 c j 6 f k a -ekg2n -3l @2,1 i a r -ekg2m b -ekg9r \
b @5,2 6 @5,2 k a -ekggx -z @2,1 h a s -ekggw c -ekgo1 @5,3 7 @5,1 b f k c @x,1 -18 -elun3 h c @u,2 c @z,8 c @p,2 -10 @p,2 @u,4 a @b,3 1 @b,6 b 6 f m \
@20,3 -1k @11,4 7 @5,1 a @b,3 1 @b,6 b m @21,3 @1c,5 6 @5,2 @b,3 1 -ej23l @1c,6 f m @2c,3 -19 @2c,7 @b,3 @1b,9 @2n,8 @1b,3 @2n,9 n @6,2 @2,1 f 4 j g 7 k \
i @af,2 -6x @dj,7 @b,3 -c @av,7 k i @de,2 @av,4 @dj,2 -en80p m @b,3 @du,6 @b,2 7 k h l -eoleb -25 @1b,3 @5,1 @1b,3 @b,3 @1b,2 @b,5 n k h @v,2 -n @v,2 \
@10,5 @b,3 -b @b,6 n g 7 @2c,4 -2j @2n,a @gh,5 @2n,2 n @2c,4 -m @dd,5 @8,2 -g o -en80o @8,2 c i b n @1u,2 @2,1 @da,3 9 @fb,4 @9,1 -h @b,7 7 m h @1d,2 -2i \
@35,9 @4g,5 @b,1 @1t,2 o @2u,4 -n @1l,2 n -en87t @1t,3 -h @8,5 h @1t,5 f @c,2 @fe,5 @1t,5 @b,1 9 @n,2 d j g k i @e8,2 -3j @er,4 -4 @5,1 l @b,3 -a @er,3 \
@cj,2 @8,2 -g @8,5 k h e -en8ez -18 @t,3 @5,1 @fk,2 n h @fk,6 @t,3 t @f,1 -g @2,1 @d0,4 @b,1 c g m i @e1,3 -1m @e1,4 @e,2 @ec,6 @p,5 b i @e1,3 -m @n,8 \
@ec,8 @1c,2 m h @10,3 -1a @1b,9 @20,2 @o,7 h @10,3 -n @1b,b u @o,2 @2,1 9 @e,2 0 @e,2 j g f k i r -elun2 -3l -eluu7 b @5,2 6 @5,2 @b,3 @ca,4 @b,4 k i \
@ca,6 -elv1c @da,3 @b,3 @ca,2 @g2,8 h @v,2 -18 @1b,4 7 @5,2 @b,3 0 @b,7 k h @16,2 -10 -elv8h @1b,4 @5,2 @b,3 0 @1m,5 @b,2 g f m @2c,3 -1l @2c,4 @11,3 i \
@es,2 0 @b,1 c @2n,3 n @h,2 @2,1 @q,3 @2a,2 -1f @hc,7 i s n @2r,2 @2,1 f @ey,2 -4 @ey,2 @b,3 -8 @b,7 f m @2r,3 -1p @1l,1 @1f,4 @32,5 1 n @7,2 @2,1 f @8,2 \
-8 @8,5 m @2x,3 @1t,4 @38,6 @1t,c @i,1 -8 @2,1 @b,6 v 2 3 w 5 6 8 a x -ct9b7 -98 -crv51 k @5,2 -3 -ct9ph k @b,3 -9 @b,6 l 8 c @7,2 -w @i,2 @5,2 -2 @5,2 \
@b,3 -9 @b,4 @n,3 6 9 @10,3 -18 @10,5 @5,1 l @1b,9 @b,2 9 @10,3 -x @v,2 @10,5 @b,3 -a @b,5 y -ct9pg l -ct9wl a 5 6 z 8 -crvjb -3m @2,1 t 8 -crvxl -9 a \
@3,1 t @2,1 i z 8 -cta3r -w c @f,2 @5,1 i @h,2 -r c @3,1 u @2,1 h 6 z 9 a @g,1 -18 @2,1 i @5,2 @n,2 h 9 @10,2 -q @j,2 @5,2 c 10 -crvxk i -crw4p a z 9 \
@j,2 -16 @16,1 h c 11 -crvja c -crvqf a @5,2 8 @5,2 9 @1f,2 -11 @1w,2 @u,3 c @u,2 @5,2 8 @5,2 w @15r,4 @30,2 -3y @4g,3 -cunvn @4r,3 @b,3 @4r,8 8 h @i,2 \
@5e,2 l @5,2 -3 -cuo9x l @b,3 @43,4 @b,4 g 9 @10,3 -19 @10,7 @1b,4 @4m,5 x 12 @9,1 -e @2,1 f @b,2 7 @b,2 9 @19,3 -17 @19,5 @5,2 h @o,3 -a @o,7 x 12 @i,1 \
-e @2,1 @b,6 5 g @5i,3 -3n i @3,1 @5i,4 i -ctai1 -r @2,1 i i @44,1 b @5,2 z 8 h @g,1 -v @i,2 @5,2 b @n,3 h @n,4 @5,2 @n,2 j g z 9 @16,2 -1a @j,2 i 11 \
-cta3q @5i,4 @5,1 8 -ctaav a 9 i @58,2 -11 @5d,3 -ctai0 @5d,3 @b,3 2 @b,6 b z 9 @1o,2 -18 @x,2 i @x,1 b h @6,2 1 @6,2 @5,2 7 @5,2 9 h @s,2 -12 -ctap5 b \
@x,3 @5,1 a @b,3 1 @b,7 3 w @12i,4 x 13 -cruqr -4p -ej2ar e y -ej2p0 6 -ej2w5 b x 13 @5e,2 -ekgv7 f @b,5 a x t @l,1 -k @2,1 @c,6 x t @l,1 -f @n,4 7 @b,1 \
a k c @10,3 -17 @d,1 e y -ekh9g @d,3 @1b,7 @b,1 6 -ekhgl b c @10,3 -k @1n,7 @b,3 @n,2 @y,5 @13o,4 x q @1y,1 -1k @20,4 @e,3 @b,3 -f @b,6 a a x n @2n,2 14 \
@d,2 @2,1 9 @f,2 -2 @q,3 n 15 @r,3 9 @5,2 6 @h,7 m c x q @1w,1 -19 @29,8 @b,2 -f 16 @c,2 @2,1 9 @2c,2 @r,3 c x n 17 @1o,2 @d,1 8 @5,2 7 @5,2 y n @x,1 -1 \
@2,1 f n @m,1 -4 @2,1 f x n @10,2 -v @10,2 @5,2 6 @15,3 @n,a j 6 z k a 11 -ej33a -45 -ej3af b @5,2 7 @5,1 a @b,3 2 @b,6 b k a 10 -ej3hk -12 -ej3op @5,3 8 \
@5,2 @6,3 2 -ehp49 b @5,2 7 @b,1 b z k c @v,2 -18 @16,2 @5,2 8 @5,2 @b,3 @1b,2 @b,6 k c @v,2 -11 @1b,7 @b,3 2 @16,2 @1b,5 6 z m @w,3 -1k @2c,7 @2n,a a m \
@17,3 -11 @2c,1 @2n,8 -ehox4 @2n,6 @5,2 z m @2c,3 -19 @1b,7 c 11 n @1c,2 @2,1 f n @a,1 -4 @2,1 f @b,3 -8 @b,7 m @2o,3 -1h @2z,6 b c 10 n @7,1 1 @2,1 g n \
@a,1 -5 @2,1 g @b,3 -8 @2,1 f @b,2 -4 @2,1 f w @zf,4 @ap,3 -4k @ap,7 @b0,5 @ad,4 @b,2 i @ap,3 -l @n,4 @c,3 @cb,7 @b,4 k h @10,3 -18 @10,7 x 13 @i1,2 \
-elvfn @b,6 h @1b,f u @a2,7 @e,2 g m i x q 18 @d,1 -1l @f,2 @5,2 @9h,4 @k,2 q @l,2 @a1,3 q 19 @d,1 -u @f,2 @5,2 @k,4 q @l,2 @2,1 f @n,2 -4 @2,1 g i x n \
@13,2 -11 @18,8 n @m,1 -1 @o,2 @bc,7 @16,2 @bc,3 19 1a -ekgv6 6 -ekh2b c @5,2 -3 @5,2 @t,3 -d @t,3 @1h,3 f m h x q 1b @t,1 -1p @v,2 @5,2 @26,8 g @26,4 f \
x q @3s,2 @1i,3 @5,2 @n,6 @25,3 @n,5 h x n @16,2 @2t,3 1b @21,2 7 @21,1 b @5,2 -2 @5,2 @26,a g x n @1h,6 @2z,4 @t,b g @2z,5 j g z k i 11 -ekhnq -46 @cv,3 \
@5,1 8 -ekhuv a i @bu,6 @b,1 7 @b,1 b k i @eh,4 @cv,6 @b,3 1 @b,4 @ai,3 z k h @v,2 -19 @v,2 @10,5 @b,3 1 t @7,2 @2,1 f 11 t @9,1 -7 @2,1 f @b,2 -4 @b,2 k \
h 10 -eki20 @br,4 @5,1 8 -eki95 b h 10 t @br,3 f t @bg,4 10 t @i,1 -7 @2,1 @b,6 g z m i 11 q @2y,1 -21 @d5,2 q @d5,3 g 11 q @1n,1 -9 @b,1 g @b,2 -5 @b,2 \
i @ds,3 -e @e3,c g @b,2 @n,3 m i 10 q @1z,1 -1i @ds,2 q @ds,5 @b,2 -9 @b,7 i @e4,3 -e @ef,i z m h @2c,3 -1p @41,2 q @41,4 @b,3 -8 @2,1 g @b,2 -5 @2,1 g h \
11 n @a,1 -e @n,2 @2n,7 @n,4 n @n,4 m h @2n,5 f @2c,2 @1p,2 @2n,3 @4m,1 -8 @4o,2 @b,4 f h @2n,l g 2 3 1c @15q,4 1d -crwbv -9l -cqi5p j @5,2 -2 -crwq5 k \
@b,3 -8 @b,1 k @b,3 @5,2 8 c @7,2 -w @i,2 @n,5 @b,3 -8 @b,7 6 9 @10,3 -18 @10,7 a 1d -cqhrf @1b,4 12 @c,2 @2,1 f 1e -cqi5o 5 -cqict a 9 @16,3 -16 @16,5 \
1e -crwq4 k -crwx9 a c @r,3 -i @r,7 @b,3 -c @b,3 @n,1 5 @n,1 b 5 6 1f 8 a -cqijz -3r @2,1 i @5,2 c @5,2 8 a -cqiy9 -t @2,1 i @5,2 c @2,1 j 1f 8 @g,2 -w \
-crx4f i @5,2 c @5,2 8 @g,2 @n,2 j @5,2 @2,2 i 6 1f 9 @16,2 -18 @1b,5 1g -cqijy i -cqir3 b 9 @19,2 -13 @1e,4 d 1h -cqiy8 i -cqj5d a 1f 9 @1c,2 -17 @o,5 \
@u,3 2 @6,1 a @5,2 8 @5,2 9 @1j,2 -13 @u,2 j @u,2 c @6,2 2 @6,2 @5,2 9 @5,2 1c @16w,4 @4b,2 -40 @5m,7 @b,3 @5x,8 8 h 1d -ctawb @6k,2 l @5,2 @c,3 @b,3 -9 \
@4m,2 l @59,2 1d 1i @9,1 -c @2,1 @4x,6 g 9 i 1d 1j @15,1 -1k @5b,7 @b,3 -d @b,4 6 @10,2 i @5y,3 -j @c,7 @b,3 @n,7 b 9 h @10,3 -18 @o,8 1j @20,6 @b,3 h \
@10,3 -k @2,1 g @1b,7 @l,1 @1b,8 5 g 1f 8 i @6q,1 -3t @2,1 j @5,2 b 1g -crx4e j -crxbj a 8 i @5a,2 -crxip j i @52,2 c @57,3 -crxio 8 @6c,3 8 h @r,1 -16 \
@7o,2 h @u,2 c @u,1 @z,3 8 @z,3 h @x,1 @69,2 @r,1 j -crxpt a h @6,2 2 @6,2 @12,3 @5,1 b g 1f 9 i @t,2 -1k @77,3 @y,3 b @b,3 @7i,4 @b,4 9 @23,3 -14 @7a,7 \
@b,3 @7l,2 b @5,2 @2e,4 9 @29,3 -17 @24,2 @5,2 9 @5,2 @b,3 2 @b,7 9 @2c,3 -13 @3e,5 @2c,2 @2n,4 @b,4 9 @2s,2 3 1c @18w,4 1d 13 @dw,1 -4r -ehpbf f 1e \
-ehppo 5 -ehpwt b @b,2 @6q,2 @b,4 6 @b,1 a a 1d t @a,1 -j @2,1 g @n,6 @b,2 -e @b,7 @fu,3 @10,2 -18 -ej3vv @10,6 @1b,4 @b,3 -ej4a4 @b,2 b c 1d t @a,1 -k \
@2,1 @10,3 @n,4 @b,2 -d 16 @o,2 @2,1 9 @q,2 -3 @q,2 6 m a 1d q @1q,1 -1k @2f,6 b @b,3 @23,8 a 1d n @2q,3 @n,7 n 15 @o,3 9 @5,2 7 @5,2 @h,2 @1i,3 m c 1d q \
17 @c,1 -1a @e,2 @5,2 @j,7 @1y,3 @2d,2 @33,2 9 @5,2 6 @2i,3 @10,4 c 1d n @u,2 -k @2,1 a @5,2 6 @1i,7 1d n 16 @1z,2 @z,3 @h,2 @5,1 a 1e n @i,2 @2,1 g n \
@l,1 -5 @2,1 g j 6 1f k a 1g -ehq3y -4b -ehqb3 @5,3 8 @5,1 b @6,3 2 @b,7 k a 1h -ehqi8 -13 -egc4x @5,3 8 -ehqpd a a 1h -egbxs 3 @b,5 @5,1 b 1f k c @v,2 \
-18 @10,6 a @b,3 3 @1b,8 c @v,2 -14 @16,1 b @1b,5 @b,3 3 @6,2 @b,4 b 6 1f m @w,3 -1k @w,2 @1c,5 @b,3 3 -egbqn @b,3 7 @g,2 m @2c,3 -14 @27,2 @2c,4 @2n,6 b \
@5,2 @2n,4 m @2c,3 -1a @1b,7 @2n,5 @b,6 m @2n,a b @2n,4 @49,6 b 1c @18b,4 @a4,3 -47 @9s,3 @9e,1 5 -ej4h9 @bq,5 19 @9s,7 @e,2 i 1d t 18 @aj,3 9 @5,2 @6t,4 \
@i,1 -4 @w,3 t @u,2 @7a,2 a @5,2 @89,4 t @10,2 @2,1 g t @l,1 -5 @2,1 g @ll,3 @1l,2 -1p 1b @1l,3 @13,3 -3 13 @j5,2 @j,2 @h,2 u @i,1 -t @2,1 9 u @16,5 13 \
@je,1 @16,3 @n,2 @16,3 h 1d t @13,2 -10 @j,2 @5,2 @2b,4 @1u,4 f @1u,2 @2h,2 f 1d t @16,2 -t @n,2 @1b,4 @n,4 -4 @2h,7 g m i 1d q @3j,2 -21 @3o,4 7 @21,3 q \
@1d,2 @ah,1 f q @af,1 -4 @2,1 f 1d q @3p,2 -u @3u,8 @n,3 @1d,2 q @1d,2 @b4,2 i 1d n @16,2 @2o,2 a @4z,4 9 @bs,b 1d n @1b,4 9 @5,2 7 1k -ej3vu 9 -ej42z b \
1e n @1c,1 -e @1e,2 @q,5 m h 1d q @3y,2 -1q @43,4 @2q,7 @23,5 @5e,3 q @3y,2 @1f,3 @5,2 @1f,7 @q,2 @1f,3 @q,5 h 1d n @5h,3 @m,5 1b @6,2 -5 @6,1 c @5,2 -2 \
@2c,9 @1n,5 n u @j,2 -v @o,7 @b,3 @z,j j g 1f k i @bf,2 -4c @e7,3 -ej4oe @e7,3 @b,3 @ft,2 b 1g t @bw,2 @2,1 f t @9,1 -5 @2,1 g k i @bl,2 -1j @ed,7 @b,3 2 \
@cc,7 1f k h 1g 13 @oo,1 -19 @1f,1 g 13 @or,1 -5 -ej4vj f @b,3 -7 @b,7 h 1g t @a,1 -e @c,2 @1o,5 @b,3 -8 @b,3 @l,1 @n,2 g k h 1h 13 @qn,1 -1k @1m,1 g 13 \
@pk,1 -5 @1p,1 g @b,2 @pn,1 -8 -ej52o @b,6 h 1h t @l,1 -e @n,2 t @a,1 @n,4 @b,2 -8 @b,7 g 1f m i 1g q @3n,1 -22 @2,1 g @20,2 @8,3 @3x,2 g q @29,4 i 1g n \
@a,1 -e @c,2 n @c,3 h @b,3 -9 @b,7 m @49,3 -1l @49,3 q @4a,2 @1s,2 @1r,2 @4n,7 n @e,3 h n @9,1 -6 @2,1 h 1f m h 1g q @3t,1 -1r @3v,2 @1x,5 @b,3 @46,3 q \
@46,4 @1x,4 @28,a @l,1 -9 @2,1 h @b,4 g m h @23,3 -1l @23,2 q @46,5 @b,2 @46,2 h @b,2 @20,3 h @2c,3 @4t,3 @2c,2 @n,4 @b,2 @4t,3 @b,4 h 1 2 1l 4 5 1m \
@3is,3 -f4 @3j3,3 -cxemx g 1n @3,1 s @2,1 h 7 8 -cyset -1h @2,1 @e,3 h 1o @3,1 r @2,1 i 1m @3ig,3 -1x 1n @3ig,5 1n @3ig,2 @l,2 1n @3ib,2 b @3ig,3 -cxemv \
@3j6,5 @13,1 -25 1o @q,3 i 9 @16,2 @q,3 1o @l,2 @3j6,2 n @q,3 -cxf15 m d 5 1m 8 1n -cw0v1 -36 @3is,2 1n @3is,3 @3in,2 @3hs,5 8 1o @3j9,2 -cxffh h 1o @h,a \
1m 9 @u,3 -1b @8,2 @d,5 @b,3 -b @b,4 -5 @5,2 9 @10,3 -w @c,7 @b,3 @n,5 @y,3 5 1m f 8 -cw1nj -39 @2,1 @3iy,5 t @b,3 -e @b,3 -cw21t -7 @2,1 s 1m f 9 @a,1 \
-s 1n @3j9,2 @5,1 i 9 1n @3ip,3 i @5,2 @3j9,5 @f,1 -x 1o @3,1 t @k,3 1o @k,2 @10,1 i @5,2 b @5,1 j 4 5 1p @63,3 -65 @2,1 r @63,3 @62,2 @b,3 -10 @b,3 \
-cyt7d h @2,1 r 1p @5l,3 -1g 1q @d,2 @2,1 h 9 1q @p,1 1 @t,2 1q @5l,3 @5g,1 @5l,5 n @q,3 -26 1r @q,3 i 9 1r @6b,2 @16,1 i 1r @q,6 -cyt7b @q,3 d 5 1p 8 1q \
@5s,1 -38 @2,1 i 1q e -cxfff a @4j,3 @5,1 -4 -cxftp m 8 1r @f,1 @6b,2 i @5,2 a @5,2 1p 9 @o,3 -q @o,5 @5,2 @b,3 @5i,4 @5,1 @5t,2 n 9 1r @7,2 -x @16,1 n \
@c,3 @5,2 @b,3 -c @1h,2 @1m,4 n 5 1p @5u,3 -3b @4x,2 @5u,4 t f 8 -cxg7z -e @2,1 @65,5 t 1p @5l,3 -t 1q @6i,2 @2,1 j 9 1q @e,1 @5l,3 @5,2 @5l,2 i f 9 @u,1 \
-x 1r @65,3 j 9 1r @d,1 -q @60,2 @5,2 @k,3 1l 4 j 1m 7 k 1n @35d,2 -72 -eolsl @35t,4 @5,2 @b,3 -c @6,1 @35t,4 @5,2 k 1n @38y,4 n b -eom6v @38y,3 @b,3 -c \
@b,3 @38y,4 7 k 1o @v,2 -27 @10,7 @b,3 -d @b,4 @1m,2 n k 1o @16,2 @1b,6 -eoml5 m @b,3 @1b,4 @b,3 n 1m 7 @2c,4 -2l @1c,7 @2n,4 @38g,5 @b,2 @2c,4 -m @38g,c \
c 1n @385,3 -o @38g,5 @c,2 @38g,a c 7 m @2u,3 @1t,5 @2u,3 @35,5 o @1t,6 @2u,3 @1t,7 @8,1 @1t,3 o @8,2 1o @1t,8 @1i,3 b n @l,1 -i @2,1 @1t,3 a @3a9,4 1m k \
1n @39b,2 -3k -en8t9 @39g,3 -4 @5,2 @b,3 @39g,7 @37f,2 p -en8t8 n -en90d b k 1o @a,2 -19 @o,1 n @3a9,3 @5,2 @b,3 -c @l,5 @t,8 1m @1c,3 @38k,2 -1n @2,1 \
@388,5 c @b,3 -h @b,3 @p,1 @b,3 1n e n @a,1 -n @3b7,4 9 @38v,4 @n,6 @b,3 @ho,3 @10,2 -1a @10,5 @1p,1 @1b,a @b,2 1o @10,3 -o @10,5 @2k,3 @1b,8 @n,2 j 1m f \
k 1n @357,2 -3o @38h,7 @b,3 1 @b,7 k 1n @38s,a @b,3 0 @b,7 f k 1o r -en97i -19 @371,3 @5,1 6 -en9en c @b,3 @3a3,4 @5,1 7 @b,1 @5h,3 @1b,a @b,3 @1b,2 c \
@b,5 1m f m @2c,3 -1n @2c,6 c 1n r n @3bg,2 @2,1 f @388,2 -4 @38g,3 @b,2 -8 @b,4 -3 @b,2 m @2o,3 -1g @2z,9 @388,2 1 @388,3 @a,1 -4 @2,1 g @b,3 -9 @b,4 -3 \
@2,1 f f m 1o @1u,2 -1q @3b,4 @4b,3 1o @1z,8 @1o,3 r n @i,1 -9 @b,1 g @2a,5 m @3c,3 @1z,2 @3c,6 1o @1o,3 0 @2,1 g @1z,4 @3ai,8 @1z,4 4 j 1p 7 k 1q l \
-epzyr -77 @cv,3 @5,1 @cv,3 1q @g0,6 @b,4 k 1q @g0,3 @fk,2 @fp,5 @b,3 -c @b,4 -6 @5,1 o 7 k 1r @v,2 -29 -eq0d1 o @5,2 -6 @5,2 @b,3 -e @b,7 k 1r @1b,a \
@b,3 -d @16,2 @1b,5 1p 7 m @2c,3 -2o @f7,3 @11,2 @2n,7 @b,5 o m @2n,5 @11,6 1q @f1,3 -d @f1,3 -eoml4 @f1,2 @fc,8 @b,2 -eoms9 c 7 m @2o,3 -2n @1c,5 @2z,6 \
@b,1 p @5,2 -7 @b,1 p m @2z,5 @1n,6 @2z,4 @19,2 o @19,2 @8,2 -i @8,5 d j 1p k 1q @fh,2 -3m @g0,3 -eomzf @g0,3 @b,3 @g0,5 c @e,2 -h @8,5 k 1r @a,2 -1a \
@t,5 -eondp o @b,3 -d @l,2 o @e9,3 @8,1 -g p -eondo @t,3 1p @ro,3 @f7,2 -1p @fi,f @ev,3 1q @f7,3 -p @c,7 @fi,5 e @b,2 a @1k,2 m 1r e q @1n,1 -1b @2,1 \
@o,7 @b,2 -h @b,3 @20,1 @b,3 1r e n @a,1 -p @n,8 @b,2 -i @b,4 @1b,2 c j 1p f k 1q @c2,2 -3p @f2,2 @f7,5 @b,3 0 @fo,2 @fi,6 1q s -en9ls -11 @bv,3 @5,1 7 \
-en9sx b @b,3 @fi,4 @b,4 f k 1r @v,2 -1a @10,6 c @b,3 -1 @1b,8 1r @1b,3 @v,1 @10,5 c @b,3 -1 @b,7 1p f m @2c,3 -1p @11,4 @i5,3 @2n,4 n @7,2 @er,3 @eq,2 \
@8,3 @2,1 g m 1q @ej,2 -1h @2i,5 @5,2 1q @eo,5 @gn,8 @i,1 @gn,2 @ez,5 g f m @2u,3 -1r @35,h c m @35,5 b @35,7 @1c,2 0 @2,1 f n @a,1 -3 @2,1 g @h,2 -9 \
@8,2 c @8,2 v 2 1l w @17x,4 @3j0,2 -9i @3k9,2 @3ke,5 @b,3 -a @b,7 8 1o @3lc,3 @c,7 @b,3 @n,7 @189,4 @8,2 -1b @1b,9 @3k5,2 -a @3k5,3 -cuo9w @3k5,2 b @b,3 \
-f @b,5 -cuoh1 b 9 @1c,3 -18 @17,2 @5,2 -4 @5,2 1o @o,3 -b @o,7 @3lf,7 @b,4 5 1m z 8 1n -cta3r -3p -cuoo7 i @5,2 b @5,2 8 1n @3kv,3 j @5,2 @3li,5 1o @g,1 \
-w @2,1 j @5,2 @n,4 1o -cup2h -r @2,1 j 1o @3j5,2 b @3ja,3 -cup2g @3ja,3 1m z 9 1n @3k6,2 -1l @3le,2 @3lj,4 b @b,3 0 @3km,4 @b,3 9 1n @3km,7 7 @5,2 @b,3 \
@3km,8 z 9 1o 11 -cuoo6 -18 @10,3 @5,1 8 -cuovb b @b,3 @1b,4 @b,4 9 @2c,3 @1b,4 @2c,3 b @b,3 0 @1b,6 b w @193,4 x -cw2g3 -43 @57,3 @5,1 -3 -cw2ud l @b,3 \
-b @b,5 @5,2 8 1r @7,2 -x @i,1 @n,5 m @b,3 -c @b,7 @19l,3 @6d,2 -1c @10,4 -4 @5y,2 m @5y,2 1q @6a,3 -m @6a,4 8 @6l,4 @l,1 -f @2,1 @7k,7 @1f,3 -18 @1f,4 \
-4 @5,1 n 1r @o,3 -c @o,4 @z,a -cw2uc @b,3 5 1p z 8 1q @6q,1 -3r @6x,2 @5,2 @6x,4 1q @6x,4 1q @4g,2 b -cup9l @4l,4 @5,2 z 8 1r @m,1 -18 -cw38n j @5,2 \
@t,2 j 8 1r @t,4 1r @t,a 1p z 9 1q @5z,2 -1n @5z,2 @5,2 7 @5,2 @b,3 1 @b,4 @6f,4 @1u,3 -13 @11,7 @b,3 @7q,4 @25,5 9 1r @v,2 -19 @10,7 @b,3 @1b,9 @2c,3 \
@1b,2 c @10,5 @b,3 0 @1m,6 c 1l w @16i,4 @3fq,3 -4z @3fq,4 8 @3g1,5 -f @b,1 f y -elvtw @3fp,3 1n x t @a,1 -m 1s @3fq,2 @5,1 a @3f6,3 t @g,2 @3cd,3 @h,2 \
-u 1t @u,2 @2,1 9 y t @3f3,4 @k,2 @3bg,3 k 1o @1f,3 -1p @1f,5 -elw11 c @1q,5 e @b,2 8 @b,1 b 1o @1q,4 1u @19,5 @f,1 -1 t @g,2 @1q,6 1v @h,6 -2 @h,2 c \
@2,1 f @189,3 x q @2p,2 -23 @2p,2 @5,2 6 @n,3 @3hg,a x q @2v,2 -v @i,2 @5,2 @n,6 @3fa,8 1n x n 1s @3e7,2 -11 @3ec,6 c @b,3 -6 @3hm,h g x n 1t 1a -elvfm \
-w @o,3 @5,1 @z,2 b @b,2 @u,1 -5 @1a,3 @b,3 @z,4 -e @3fm,7 @jc,3 q @4a,2 -1q @3b,2 @5,2 5 @65,3 q @3z,2 @2,1 @3il,8 @4g,2 @3b,3 @5,2 @3b,5 @53,2 @2,1 f q \
@4m,1 -4 @2,1 g 1o x n 1u @1w,2 -12 -elvmr @21,4 @5,1 c @b,3 -6 @6,2 @5,2 -3 @5,2 y n @y,1 @3hy,8 x n 1v @3b,3 @o,4 @z,3 @b,3 @z,c @1z,2 n @1x,1 -3 @z,2 \
j 1m z k 1n",
  "@3hb,2 -48 @3hm,7 @b,2 @3he,2 1 @3he,7 @3hp,c 1n @3hk,2 -1i 13 @cu,2 -eki95 g 10 13 @jc,1 @3cn,3 @b,2 -4 @b,2 @k,2 @3hn,2 -f @2,1 g t @a,1 -5 @n,3 @b,2 \
@n,3 @b,2 @n,3 z k 1o @23,2 -1p @28,3 -elw86 7 13 @la,1 c @1o,2 @e,2 @20,2 -f @3eq,2 @2b,7 @l,1 @3f1,2 @2b,5 @bn,3 @23,3 -1i @23,6 f @b,3 @3jp,3 @b,5 @n,2 \
@23,2 -e @23,7 @2e,b 1m z m 1n @3he,3 -23 @3hp,f @b,3 @n,2 @3hp,6 @2d,4 @b,3 -9 @3hp,4 @b,3 m 1n @3he,3 -1j @4f,2 q @4f,5 @3hp,4 @b,6 @n,2 n @2o,4 @3he,5 \
@b,3 -9 @n,2 n @52,5 m 1o @2c,3 -1r @2c,7 @3kc,b @n,2 @2c,2 @5b,3 @2n,h 1o @2n,m @n,2 @2c,2 @7p,3 @2c,5 @b,3 @n,3 @b,2 @n,3 w @19r,4 @i1,3 -4q @ic,4 @i1,3 \
@k2,9 @hf,2 1q @hv,3 -n 1w @hv,3 a @hv,8 @h,3 -v 1x @it,a @do,2 k 1r x 13 @qf,1 -1q -ena03 g @jz,7 @b,1 -g @b,1 f y -enaec @1y,2 c 1r x t @a,1 -n 1y @16,7 \
@q,3 @e,2 @q,4 @2o,3 @1b6,4 x q @2d,2 @lf,2 9 @5,2 @fs,e x q @2j,2 -w @30,2 @5,2 @n,e 1q x n 1w @f0,2 -13 @f0,2 @m,1 -2 @8,3 6 @fd,g @45,3 n @1k,6 @t,l \
@wz,3 q @3s,2 -1r @v,2 @5,2 @2f,b @1i,4 q 1z @42,1 -w @2,1 a 1z @n,2 @5,1 @n,6 g @32,5 1r x n @16,2 -14 @1b,3 @26,f g @26,2 @4j,4 n @1c,2 -x @1h,3 @t,9 d \
@t,3 -e @t,7 j 1p z k 1q @gs,2 -4b 13 @u7,2 -elwfb g @8,2 -8 @8,5 @h,2 @gp,2 -f @2,1 f t @a,1 @bp,4 @h0,3 @b,5 @n,2 k 1q @h0,a @je,3 @v0,1 -8 -elwmg @b,6 \
@n,2 @je,4 @h0,8 @l,1 @n,2 @jp,6 z k 1r @29,2 -1q @1j,1 c @je,3 @5,2 @b,2 @20,2 0 @2,1 g @20,4 @jb,5 @b,6 @az,3 @20,3 -1j @1d,2 13 @x3,1 -5 -elwtl @2b,6 \
@b,3 -4 @b,2 @n,2 @20,2 -g @20,3 @a,1 @c,3 @2b,7 @9,1 @y,3 1p z m 1q 11 q @1o,1 -25 @1q,2 @go,7 @21,4 q @21,4 @n,2 n @a,1 -g @go,9 @4z,4 n @5a,4 m 1q \
@go,8 @4c,4 @b,2 @io,3 @b,5 @n,2 @go,d @jb,a 1r @2c,3 -1s @2c,7 @2n,5 f @b,2 -3 @4z,2 @n,2 @2c,2 @7m,2 g @2c,3 @n,3 @b,2 -9 @b,7 m 1r 10 q @4b,1 @5b,3 \
@2n,7 @9,1 -9 @b,3 @4z,4 @n,2 n @a,1 @2n,a @n,3 h n @5b,2 @b,1 h 2 1l 1c @1in,4 @3w5,2 -9w -ctbal @3wg,4 @5,1 k @b,2 @3w8,2 -9 @3u8,3 -ctbak @3tw,4 @3wj,6 \
@b,2 -ctbhp a 8 1o @u,2 -17 @a,2 l @a,2 @8,2 -c @8,5 @h,2 @u,2 -k @u,6 b @b,3 -d @b,7 @1jh,3 @3w2,3 -1m @3w2,6 @3xo,3 @p,9 @n,2 @3w2,2 @1c,4 @n,5 @b,2 -e \
1t @3,1 g @2,1 9 @q,2 -3 @e,2 9 1o @13,3 -19 @f,2 @23,6 @b,2 -e @b,7 @n,2 @13,2 -l 1u @13,7 12 @g,2 @16,1 f @h,3 -t 1v @1w,2 @2,1 a 1e 12 @i,2 @2,1 g @k,2 \
-5 @2,1 g 5 1m 1f 8 1n @3ug,2 -4b @3ul,3 -ctbou @3ul,3 @b,3 @3uw,5 @3w7,3 8 1n @3uw,3 @3x8,7 @b,3 1 @6,2 @b,5 1f 8 1o @16,2 -17 -ctbvz @1b,4 @5,2 @b,3 1 \
@3yr,3 @5,1 8 @b,1 b 8 1o @v,2 -14 @10,3 -ctc34 @3vw,3 @b,3 @1b,5 @b,3 1m 1f 9 @2c,3 -1m @3zs,6 b @b,3 @1c,4 12 @c,2 @2,1 g 12 @38l,2 @2,1 g 9 @2i,3 -1k \
@2i,7 @b,3 @40c,4 12 @1j,2 @2,1 g 12 @9,1 -5 @2,1 g 1f 9 @2o,3 -1p @2o,7 @b,2 @1i,2 2 @2,1 f @1i,5 @b,2 @i,1 -7 @2,1 @1t,7 @30,3 @1t,2 @3z7,5 b @b,2 @1o,2 \
1 @1o,7 @b,3 -7 @b,4 -6 @b,2 1c @1mt,4 1d -cupgr -4k @ao,6 @8,1 @ao,6 @h,2 @ao,c @l,1 -d @2,1 @b,6 8 1r @x,2 @bt,2 -cupv0 @x,2 b @8,2 -d @8,3 -cuq25 b \
@h,2 @u,2 -l @u,3 @c,1 7 @15,5 -e @b,5 @n,2 @1nt,3 @a4,3 -1o @af,9 @p,2 @b,7 @n,2 @af,3 1w @af,5 @9y,a @k,2 1x @g,1 -u @ag,2 @5,2 6 @n,a -4 @2,1 f 9 1r \
@1l,3 -1o @3f,4 @2l,4 @1w,3 @2w,7 @n,2 12 @38,2 1y @4e,2 @5,1 @bu,c @k,3 -u 1z @3,1 g @2,1 @1t,b g 5 1p 1f 8 1q @7z,2 -4d @b3,6 b @b,3 1 @b,7 8 1q @ay,2 \
-14 -ctca9 a @b3,3 @5,1 b @b,3 1 @6,2 @5,2 8 @5,2 1f 8 1r @v,2 -18 @v,2 @10,5 @b,3 0 @b,7 8 1r @1b,a @b,3 @1b,5 @b,3 1p 1f 9 @2c,3 -1o @11,4 @ar,3 @b,2 \
@ag,2 1 @ag,3 @a,1 -5 @2,1 @ar,8 @b,4 9 @2o,3 -1l 1j @an,2 @ad,3 @8,1 -7 1j @1h,2 @8,2 @h,2 @am,2 -f @ax,9 @l,2 @2,1 @cw,8 @36,3 -1p @25,7 @b,2 @25,m \
@3i,3 -1k @1x,3 @2,1 g 1h 1j @9,1 -8 @1l,2 @b,2 -5 @b,2 @k,2 @1x,2 -e @1x,3 @c,4 @b,3 @n,2 h @b,5 1l 1c @1s8,4 1d 13 1s -crwbv -5i @9o,2 1s @3vk,2 -ekigb \
@3yw,c @n,2 @mb,2 @ab,3 1t @l,1 @n,e 1n 1d t @16,2 -11 @3wv,2 @1b,3 @3u7,4 c @3yz,3 -f @3yz,7 1d t @19,2 -u @2,1 a 1t 1k -ekiga 6 @3tl,2 @5,2 @3tq,2 @t,9 \
@40f,3 k 1o 1d 13 @nh,2 -1p @cf,2 1u @y,1 7 @29,4 @ar,2 -ekiuk @2w,8 @nn,2 @2w,3 1v @2w,6 @n,5 @by,2 -ekj1p g 1o 1d t @16,2 -11 @26,2 1u @26,3 -ekinf \
@26,4 @5,1 @26,3 @s,1 @3vw,2 @42l,5 @2z,3 1v @j,2 -v @j,2 @o,4 b @b,3 -5 @z,4 -1 @5,2 @z,4 @1t,2 t @1r,1 @2g,3 @1uw,3 1d q 1s @4k,2 -23 @3w,3 @3xm,4 @b,3 \
@3xx,9 @3zt,a 1d q 1t @j,2 -u @4v,6 b @b,3 @z,i h 1n 1d n @1o,3 -12 @p,7 @1z,c @3zw,9 h 1d n @1o,3 -w @o,7 @1z,a c @z,3 @75,3 @z,2 @4z,3 m 1o 1d q @5p,3 \
-1r @30,5 @56,2 @b,3 @11,2 @60,7 @30,2 @11,2 h @3z,7 @60,5 @5p,6 @60,c q @60,4 @z,5 1o 1d n @1o,3 -11 @9u,7 @b,2 @30,3 @a5,7 @44u,c @7z,f @3z,3 @b,4 1e n \
@8y,3 @3z,6 j 1m 1f k 1n @432,3 -4f @43d,h g @n,2 @432,2 -f @432,7 @b,3 @n,3 @b,5 k 1n @432,3 -1l @432,3 @i3,2 -ej59t @43d,4 -7 @b,7 @n,2 t @a,1 -f @c,2 t \
@a,1 @3y9,3 @b,3 @440,3 @b,3 @n,2 1f k 1o @2c,3 -1q @2c,7 @b,3 @417,3 @b,4 h @n,2 @2n,d @460,5 -4 @2n,3 1o @2n,m @n,2 @2n,8 @2,1 @2n,c 1m 1f m 1n @43k,3 \
-24 @42x,2 @43k,5 @43v,b @n,2 @43k,2 @48o,3 n @n,5 @b,2 @n,3 @b,2 @2o,3 m 1n 1h q @1o,1 @2o,3 @43v,7 @21,4 q @2c,4 @n,2 @43k,2 -f @467,4 @n,4 n @n,4 @b,4 \
h 1f m 1o @2c,3 -1s @2c,6 @46t,4 @2n,8 @n,2 @2n,9 @46i,8 @n,4 m 1o @2n,7 @4o,5 @b,2 -9 @2,1 h @b,4 @5b,3 @2c,2 -e @2c,3 @n,5 @b,2 @n,3 @b,5 1c @1ww,4 1d \
13 @yw,2 -4u @l7,2 1w @l7,7 -2 @bh,1 f @l7,2 -4 @l7,2 @n,2 @yw,2 -v @z1,3 @n,3 a @lu,b 1q 1d t 1w @e1,3 @lp,7 @b,3 -6 @dd,6 @m0,4 -f @l1,4 @1n,4 t 1x \
@g0,a @b,3 @m0,h @z,2 k 1r 1d 13 @10b,2 -1q @2o,2 1y @2o,2 @s,2 9 @1r,3 @2r,2 @s,2 @3e,8 @10h,2 -v @111,2 1z @ok,4 c -elx0r -2 @3h,8 @q,3 1r 1d t 1y @m,2 \
-13 @36,7 @b,3 @3h,d h @2i,5 1d t @1l,3 @hi,4 -elx0q @o,3 @b,3 @4g,j @20n,3 1d q @57,3 -26 @r,7 @5i,c @kj,2 @12,3 q @5i,5 q @5i,n @li,6 @z,4 1q 1d n @1o,3 \
@40,8 @1z,c @kj,3 @10,2 n @si,3 @ph,3 @1o,3 -w @o,7 @b,3 @z,b @4z,3 @z,3 @2,1 h m 1r 1d q @5p,3 -1t @60,j @30,7 @11,3 1d q @5p,3 @20,8 @60,c @z,a 1r 1d n \
@7z,5 @bg,6 @b,3 @4z,2 @30,h 1d n @1o,3 -x @1z,a @z,j j 1p 1f k 1q 1g 13 -ctbou -4i -ekj8u @mu,8 @b,1 -8 @b,1 h 13 @15k,2 -ekjfz g @n,2 t @a,1 @mu,7 h \
@b,3 @n,2 g t @l,1 @n,3 k 1q @mu,a @4t5,3 @4su,5 @mu,4 @n,2 @mj,2 @hj,3 @mj,5 @mu,5 h @ph,7 1r @2c,3 -1r @2n,3 @2c,1 -4 @1p,2 @2n,5 @b,3 @20,2 h @n,2 \
@2c,2 -g @2z,2 @2c,5 @2n,5 @b,6 k 1r 1h 13 @1b0,2 -ekjn4 g 13 @17z,2 @ph,4 @1ai,2 @b,5 -ekju9 h @n,2 t @a,1 -g @2,1 @2c,6 @b,3 @n,3 t @l,1 @n,3 1p 1f m 1q \
@mj,3 -27 @ph,9 @21,4 @b,5 @n,2 @mj,2 @5b,2 @mj,6 1g n @n,2 @mu,8 1q @mj,3 -1m @mj,7 @ph,5 @b,5 h @n,2 @mj,2 -g @mj,7 @ph,7 @b,4 1f m 1r @2c,3 -1t @2c,3 \
@4o,5 @2n,6 @b,3 @5b,3 @2c,2 @5b,3 n @c,2 @ph,4 @9,1 -9 @b,5 @n,2 m 1r @2c,3 -1n @2c,7 1h q @4m,1 -8 @4o,2 @b,5 @n,2 @2c,2 @us,2 @2n,8 @l,1 @ph,8"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block065
