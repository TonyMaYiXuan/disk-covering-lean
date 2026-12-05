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

/-! Deterministic central-range partition subtree with 3217 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block100
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (1 / 2), (3 / 4)], ![(1207 / 1600), (5 / 8), (803571428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9873, String.intercalate " " [
  "22 1 9 g 0 3jh 4xs 1 h w 2 1zdbmqmh 2jvmu3nk 0 6wb 9vk 1 x 1s 2 4vck757f 6dp3394w 0 dlz jr4 1 1t 3k 2 9nmdil23 cre66i9s 0 r1b 13i8 1 3l 74 2 1x7stch5 \
@r,2 1hvz 270g 2 2epo75xh 36ujjmkg 0 1i99 @6,2 17n7vayt 1lf9rta8 2 9pxfod2n @o,1 1 3n 74 0 rel 13i8 0 axb fsw 0 1izt @i,2 9trv9zrl @f,1 2 9s8hu537 @3,2 \
zatgen5 19xtf1ts 2 9vb8pufz @6,2 18bfzzmz @u,2 4y1gpvw3 @1r,1 1 1v 3k 1 3p 74 1 3r 74 0 dz9 jr4 0 5jz 7wg 0 1jd3 270g 0 1jqd @3,2 s55 @1c,2 1k3n @6,2 bal \
fsw 2 2ir0z9yh @20,1 2 18zo4ob5 @13,2 zu75r6h @1c,2 9z5obh4x @1c,2 50qd8mkr @19,1 2 a0p1rbtb @6,2 20g31fp5 @2o,1 2 a62ust6n @6,2 a4jhcyi9 @3,2 19nw9czb \
@o,2 21iug4rt @c,2 53f9rd9f @l,2 2k3h8nat @10,1 1 z 1s 1 1x 3k 1 3t 74 1 3v 74 1 1z 3k 1 3x 74 1 3z 74 0 79l 9vk 0 2vb 3y8 0 sif @23,2 svp @3,2 ept jr4 0 \
t8z @6,2 5x9 7wg 1 j w 1 11 1s 1 21 3k 1 41 74 1 23 3k 1 43 74 1 13 1s 1 25 3k 1 27 3k 0 1 2 3 4 5 6 7 8 9 a b c d -99ojz 20q @2,1 i e -99or4 2 -99oy9 a \
@b,3 -6 @2,1 j @b,5 b c f @a,1 -i @n,6 @b,4 -7 @n,6 b a b g d -99p5e -1h @2,1 j h -99pcj 1 -98az8 a @b,3 -5 @b,4 2 -99pjo @n,3 f @a,1 -i @c,3 -98as3 @n,2 \
@b,4 -6 @n,5 @y,2 9 a i c d -9b34f -2d @2,1 @2c,6 c @8,1 -6 e -9b3bk l @1x,2 i @29,3 -j @2k,4 3 @k,3 f @l,2 @v,6 b a i @2k,9 @29,2 @2k,b i @2k,7 @c,4 \
@b,3 @n,8 8 9 j b c k @1z,1 -34 @4a,7 @b,3 @4l,8 b c l @2o,3 @c,3 3 -98adt a @b,3 @n,2 k @n,5 j b g k -98aky -1i @2,1 k @4l,6 k @4l,5 @b,1 @4l,3 b g l \
@l,1 -i @n,8 @b,2 -6 @b,4 @58,4 j i @2c,3 -2h @1p,7 @2n,8 @4z,2 b i @2c,3 -k @n,8 @2n,b i @2c,3 -1i @6x,6 @2n,8 @4o,3 b i g l @a,1 -j @2,1 @2c,5 b @b,3 \
-7 @2,1 l @y,5 m 7 8 a b n d -98b6d -57 @2,1 k o -98bdi 0 -98bkn a @b,3 -4 @2,1 j @b,2 1 @b,2 b n f @a,1 -h @c,5 f @d,2 @2,1 k @e,3 -o @q,7 a i n d \
-99pqt -17 @d,7 @b,3 -5 @2,1 k o -99pxy @b,3 i @1e,9 @c,1 b n f @n,2 @2c,4 @n,3 8 j b n k @c,1 -1y @e,5 k @f,2 -96x07 k @e,3 -p @s,7 b n l @1f,3 @c,4 \
@n,1 a @b,3 @1f,5 2 @n,2 j i @10,3 -1a @d,7 @b,3 @23,7 b i @10,3 -i @c,7 @1b,a b 7 8 p a b q d -98brs -5b @2,1 k d -98byx -a @2,1 k q @8,1 -4 @8,2 a @8,2 \
b q f @a,1 -h -96x7c k f -96xeh -a @2,1 @k,3 -3 @j,2 a b r d -96xlm -1k @2,1 j d -96xsr -a @2,1 k r d -98c62 -3 @2,1 k d -98cd7 @b,3 b r f @l,1 -h @2,1 l \
f @a,1 -b @2,1 l @b,3 -4 @2,1 k @b,2 @n,3 p a i @1j,2 -1s @1j,2 @5,2 h @5,2 @b,3 3 @b,7 a i @1o,3 -1l @1o,5 @2,1 k r @1y,2 @5,1 @h,3 @6,1 4 @6,2 @5,2 h \
@5,2 8 p j b q k @3a,1 -1z @2,1 l @3b,2 @1a,2 g @5,1 a b q @b,1 4 @6,1 @5,3 @b,2 b j b r @2j,1 -1m @2g,1 a @5,2 h @5,2 @b,3 4 @b,6 b p j @2l,3 -1a @2l,6 \
b @2w,4 @1b,3 @b,4 j i @v,2 -1n @10,3 @2f,3 b @b,3 @1b,5 i @5,2 6 7 s 9 a t @js,2 -73 -9b3bl m @5,2 4 @5,1 l @b,3 -9 @k3,2 m @eg,3 @8,1 -7 @8,3 -9b3ip b \
a t @jd,3 @ed,6 @jo,4 -9b3pu @j1,7 b t @jd,3 @ed,2 @c,6 @m8,5 k @b,5 9 a u @1m,2 -2h @25,6 m @b,3 -a @6,1 n @b,5 a u g @1n,1 -18 h -9b3wz m @1w,3 @1v,2 \
-9b3x0 m @e,3 -9 @1c,2 @e,2 b @8,2 -6 @e,2 s 9 j t c k @13,1 -2z @mv,4 @i7,3 @b,3 -7 @2,1 k @3i,2 @hv,2 c t @i7,3 -l @i7,4 @n,4 l @l,1 -8 @n,3 @b,3 c j t \
@i7,3 -1k @37,7 @ii,5 @b,6 t @i7,3 -k @c,4 3 @n,3 @ii,8 @45,3 j @3u,3 -2l @3u,6 n u @20,3 -a @2n,4 @20,3 @h,2 -8 @h,1 o j u @1u,3 -19 @25,8 @40,2 @8,2 n \
@8,2 u @22,c @21,2 @8,2 o @8,2 m 7 s a t @is,3 -5d @is,5 -99q53 @j3,a @b,1 b t @is,3 -j @2,1 l @jf,5 @j3,4 @b,5 @n,2 a u @10,3 -1a @10,4 2 @1b,7 @o,6 u \
@1b,5 @1n,6 @1b,b s j t n k @c,1 -22 @i2,7 @b,3 -6 @p,3 @io,4 t @ip,3 -j @2,1 @c,6 n l @lq,3 @b,5 c j u @10,3 -1c @1p,7 @b,3 @20,7 c u @10,3 -k @1n,4 \
@1y,4 @b,2 @1y,4 @3l,2 @1b,2 7 s p a t @el,2 -5j @el,2 q -99qc8 g @5,2 @b,3 @hx,2 @f1,3 @b,3 a t @ew,2 -1m @hg,6 b @b,3 3 @6,2 @b,5 p a u @16,2 -1a \
-99qjd a @5,2 i @5,2 @b,3 @1b,4 @5,1 h @b,1 b a u @v,2 -1n @10,3 -99qqi h -99qxn b @b,3 @1b,8 s p j @2c,3 -23 @2c,4 @hd,3 @b,3 4 @b,7 j @2c,3 -1o @11,7 \
@b,3 @ho,2 @2n,7 j u @v,2 -1c @v,1 c @2c,3 @10,2 @b,3 @2n,2 c @1b,4 c j @2c,3 -1p @1b,4 i @5,2 @2n,5 c @b,5 5 6 v 8 9 w b c x -b0w3z -8v @2,1 j e -azhqo \
3 -azhxt @b,4 -8 @2,1 k e -b0wb4 @b,3 b c y @a,1 -k -azhjj k @n,2 2 @c,1 c @b,3 @n,4 @y,4 w b g x -azi4y -1j @2,1 k h -azic3 1 -azij8 @b,4 -6 @b,4 2 @b,2 \
b g y @a,1 -j @c,7 @b,3 -7 @2,1 l @b,5 9 w i @2c,3 -2l @2c,5 -b0wi9 @2n,a @b,1 c i @2c,3 -l @2z,6 @2n,8 @n,4 w i @2c,3 -1l @1p,7 g x -b0wpe -7 @2,1 @2b,3 \
3 @b,2 i @2c,3 -k @n,8 @2n,9 c 8 9 z b c 10 @4m,1 -3c @4o,4 @5b,4 10 @21,2 @b,6 c b c 11 @a,1 -l @2,1 l @c,5 @b,3 -9 @b,7 z b g 10 @2o,3 @2d,4 -ay3ys \
@b,4 @21,2 @2o,6 b g 11 @2o,4 -ay3ro 3 g @5,1 4 -azic4 n 9 z i @23,3 -2d @6r,6 c @b,3 -9 @2,1 l @4q,5 i c 11 @52,2 @23,2 -azhqp 3 c @7,1 3 @5,1 p z i \
@1u,3 -1a @1i,2 @1d,1 2 @1i,4 o i @6,2 -9 @6,2 @b,5 m v 8 w b n x -aziqd -56 @2,1 l o -ay4d2 1 -ay4k7 @b,4 -6 @b,3 -azixi @b,3 b n y -ay45x -j @2,1 @n,3 \
2 @n,3 y @l,1 -7 @b,7 w i @10,3 -1c @10,5 -azj4n @1b,9 2 @b,2 i @10,3 -j @1y,4 @1b,6 @n,8 8 z b n 10 @1n,1 -23 @2,1 m -ay4d3 1 @8,3 5 @1x,2 @8,1 2 b n \
@6,1 -8 @6,1 n @5,2 5 @5,1 o z i n @14,1 -13 @c,3 @5,1 @c,2 n i @n,4 o @b,4 o v 8 p w b q -ay4rc -5c -ay4yh @5,3 h @5,2 @6,3 4 @b,4 g @5,2 w b r -ay55m \
-1n -ay5cr @5,3 g @5,2 b -ay55n 5 @2,1 s p w i @p,2 -12 @u,3 -azjbs @15,3 @b,3 @15,2 c -ay4rd h w i @x,2 -1e @12,4 i @5,2 i @10,1 4 @2,1 t 8 p z b @n,1 \
-1s @2,1 s @5,2 g @5,2 z b -awql7 -1e @j,2 @5,2 g @2,1 t p z i @g,1 -14 @2,1 t @5,2 @n,2 t z @16,2 -1f @2,1 u @5,2 g @5,2 6 v s 9 w t @ed,3 -7f @eo,a -7 \
@e1,7 t @ed,3 -m @9y,5 @c,2 @9p,2 -8 -b0wb5 o w t @e7,3 -1a @2,1 l h -b0wwj @ei,8 @b,3 3 -b0x3o b t g y @a,1 -k @c,3 @e7,4 g @8,1 -8 -b0wwk o 9 w u c \
-b2aof -2d @1d,1 n @5,2 4 -b2avl o u @1o,2 -a @1o,2 @b,3 @5,1 p w u @v,2 -1b @v,2 @5,2 4 @5,2 @b,3 -9 @b,6 p s 9 z t @11,2 -37 @11,3 @cj,2 @11,2 @b,3 \
@1c,2 p @b,5 z t @cb,2 -1b @cg,3 @11,2 @5,1 p @b,3 -a @6,2 @cr,4 p 9 z @2c,3 -2i @10,6 q @b,3 -b @6,2 @b,5 z @2c,3 -1c @10,3 @2c,4 @b,3 @1b,2 q @1m,4 q m \
v s w t @cg,3 -5f @bt,7 @cr,a c t @at,2 -k -azixj @b9,4 @5,1 o w u n x -b0xat -13 @a,1 m @a,1 2 n @7,1 @f,3 u @l,2 -9 @6,2 @b,4 p s z @13,3 -1w @d,3 \
@13,3 p @b,3 -9 @cc,5 @b,2 z @10,3 -14 @n,6 q @b,3 -a @6,2 @5,2 4 @5,2 v s p w t @bp,2 -5k -azjix @bu,4 @5,1 c t -azjbt 3 @2,1 u w t @bm,2 -1f @bm,1 c r \
-azjq2 h @5,2 t @br,4 p w u @m,1 -13 @o,2 @5,2 f @t,3 u -azjq3 -1f @2,1 u @5,2 f @2,1 v s p z t @bk,1 -1x @j,2 @5,2 @br,2 u z @16,2 -1g @bm,2 @2,1 h p z \
@13,2 -b @2,1 v @2,1 g z @x,1 -m @e,1 1c 12 4 5 13 @1ol,4 14 d -96xzw -cn @2,1 k 15 d -96y71 0 @2,1 k d -96ye6 -b @2,1 l @h,3 -n @h,5 -1 @2,1 l @h,5 b 14 \
f @g,1 -11 @2,1 l 15 f @i,4 f @z,5 @h,2 -o @h,8 @g,2 a i 14 d -98ckc -18 @g,3 @1f,a @h,3 -o @2,1 @h,c i @1w,7 @h,2 @c,1 @27,3 @r,1 -4 @b,4 0 @b,1 @1pf,4 \
14 k @c,1 -1z @e,7 @b,3 @p,8 b 14 l @a,1 -g @c,3 -95jml 0 -95jtq a @b,3 @n,2 m @1n,3 @b,1 b j i @10,3 -1a @1b,c @o,3 @b,3 i @10,3 -h @10,5 @2n,3 @1b,7 \
@n,2 b 7 8 16 a b 17 d -96ylb -5k @2,1 k d -96ysg -a -95k80 k @b,3 -3 @b,4 -b @2,1 l b 17 f @a,1 -g -95k0v l @k,1 -b 17 @7,1 h @e,1 a a b 18 d -95kf5 -1n \
@2,1 l d -95kma -b @2,1 k 18 d -96yzl -3 @2,1 l d -96z6q @b,2 l b 18 @k,1 -g @6,1 9 @5,2 i @5,1 a 16 a i @1r,3 -18 @2,1 l @1r,5 @b,3 -4 @b,6 m i @1u,2 -h \
@1u,2 @5,2 i @1z,3 i @1o,3 -1o @1o,4 -c @2,1 m @b,3 -4 @2,1 m @b,5 i 18 @9,1 -h @6,1 a @5,2 i @5,2 8 16 j b 17 @3c,1 -1z @3c,1 @1d,3 h @5,1 b @b,3 4 @6,2 \
@5,2 @b,3 j @30,3 -1p @2v,2 @30,5 @b,3 5 @b,6 b 16 j @2o,3 -1b @2j,1 b @2o,5 @b,3 5 @1m,4 j @b,2 j i @v,2 -1q @10,3 @2c,1 j @5,2 @b,3 @1b,5 @b,2 b 13 \
@1h3,4 @am,3 -4u @2,1 @ci,3 -98crh 0 @2,1 @b3,d @g,2 -98cym @t,3 @am,2 -h @c,3 @8x,5 @b,2 -3 @n,6 b a u @10,3 -1a @d,7 @b,3 -4 @2,1 m @1b,5 u @1b,7 @n,5 \
@c8,3 @n,6 @1h9,4 14 k @c,1 -23 @ax,6 @cj,3 @p,5 @b,4 t @am,3 -i @am,7 @ax,b j u @10,3 -1c @1p,5 @1b,9 @20,3 c u 14 l @a,1 -j @1n,4 1 @n,3 @m,2 -98cri n \
7 s 16 a t @9p,3 -5i @9p,7 17 d -98d5r @a0,2 m @ab,5 t @a0,9 b a t @9p,3 -1q @9p,4 -b @2,1 l @bz,5 @a0,6 t @a0,9 b 16 a u 17 @1n,1 -1a -98dcw a @5,2 j \
@5,2 @b,3 4 @8z,3 @b,3 b a u @v,2 -1r @10,3 -98dk1 j -98dr6 b @b,3 4 @1b,4 j @1b,2 s 16 j @2o,3 -24 @a0,6 b @b,3 5 @b,7 j @2c,3 @1c,4 @11,4 @b,3 4 @9v,2 \
@b,5 16 j u @v,2 -1c @2c,5 @5,2 @b,3 @2n,3 -96ylc k j @29,3 -1i @s,2 @x,5 u -96yzm 5 @2,1 u 5 13 @17x,4 14 x -ay5jw -6a -awqzg m 15 -awr6l 0 -awrdq a \
@b,3 -4 @2,1 @b,5 b b 14 @k,1 -h -awr6m l 14 @e,1 7 @5,1 m w i @o,3 -12 @o,3 -ay5r1 @o,3 @z,6 -ay5r2 0 i @r,2 -7 @r,1 n @w,3 @b,1 m 8 z @19,3 -1s @14,2 \
@5,2 6 @i,2 @b,3 -6 @o,3 @b,4 z @10,3 -13 @10,4 @c,2 o i @i,2 @1b,4 @5,1 @27,2 o v 8 16 w b -awrkw -5n @2,1 s @5,2 g @2,1 t w b -awrz6 -1g @2,1 t @5,2 g \
@5,2 16 w i @g,1 -12 @i,2 @5,2 @n,2 u w i @g,1 -1h @i,2 @5,2 h @2,1 u 8 16 z @16,2 -1u @j,2 @2,1 h z @d,1 -o -avdeq 1b 16 z @9,1 -a @2,1 1b @b,3 @2,1 1c \
13 @z6,4 @2n,2 -45 @3n,2 @3s,4 n @b,3 -7 @6,2 @b,5 w u @3f,3 @c,3 -azk4c @c,2 o @b,3 -8 @6,2 @n,4 o s z @10,3 -1x @d,7 @b,3 -8 @3y,1 p -ay5jy 6 z @x,3 -g \
@k,6 p u @f,1 -8 @2,1 w v s 16 w t -ay65c -58 @2,1 u t @3u,2 @5,1 v w t @2x,1 -1j -ay6jm v @5,2 @4h,2 v 16 w u @g,1 -13 @i,2 @5,2 @n,2 w w u @l,1 -1k \
@n,2 @2,1 h s 16 z @d,1 @51,2 1c @40,2 -p @2,1 1e @b,3 -a @2,1 1e z @l,1 -q @b,1 1f 4 5 19 @xq,4 1a d -95ktf -db @2,1 l 1b d -95l0k -2 @2,1 l d -95l7p -c \
@2,1 m @h,3 -n @2,1 m @h,b b 1a f @g,1 -10 @z,3 @h,2 @c,1 a @b,3 -1 @b,7 a i 1a d -96zdv -18 @1n,5 -1 @1n,9 @h,1 -n @2,1 @1n,6 m @h,4 l i @1n,5 m @1n,7 \
@r,1 -2 @b,4 -1 @b,2 8 j b 1a k @c,1 -20 @p,5 -946n9 a @b,3 @p,5 @10,3 b 1a l @a,1 -f @2,1 n -946g5 -2 @8,3 8 @k,2 -95l0l -1 j i @u,3 -11 @i,2 @1u,6 \
@15,4 @b,6 i @15,6 @x,1 @15,6 @8,2 -1 7 8 1c a b 1d d -95leu -5j @2,1 l d -95llz -c -9471j m @b,3 -3 @b,5 @2,1 m b 1d @9,1 -g @h,1 9 @5,2 j @b,1 a a b 1e \
-95lt4 -1r -947ft a @5,2 j -95m09 9 b 1e -9478o 6 @b,1 9 @5,2 j @g,2 1c a i @1c,3 -18 @2,1 m @1c,2 -d @1c,2 @1n,5 @b,3 @1n,3 i @1n,3 @6,1 @1n,3 k @1n,3 i \
1e d @1j,1 -1s @2,1 m @1l,1 -c @8,3 j @8,2 d @9,1 -d @2,1 n i @22,2 -h @6,1 @27,5 a 8 1c j b 1d -946ue -20 @2x,1 a @2x,3 @5,2 b -946uf 6 @2,1 t j b \
-9478p -1i @2,1 t @5,2 g @2,1 u 1c j @23,3 -11 @1y,2 @23,5 i @t,2 -95lev u j i @3f,2 -1k @3v,4 k @5,2 i @x,1 6 @2,1 v 19 @vt,4 @8y,3 -4n @2,1 @9f,3 \
-96zl0 -1 @2,1 @9f,5 n @h,3 -o @9f,4 @h,3 m d -96zs5 -c @2,1 m t @94,3 -12 @i,3 @94,4 @9f,4 @2,1 n 1b @q,1 @b2,4 u @16,3 -1a @d,5 @10,1 a @b,3 -1 @z,3 \
@1g,2 @b,2 u @10,3 -g @n,6 @co,3 @1b,7 @b,2 s j t @9a,3 -24 @b4,7 1a k @p,5 @b,4 t 1a @k,1 -g @9a,1 m @5,2 8 @5,2 j u @o,3 -11 @2o,6 @c0,3 @z,3 o -96zl1 \
-2 u 1a @6,1 -6 @w,3 @5,1 9 @b,1 n 7 s 1c a t @8d,3 -5t @2,1 n @8o,4 n 1d d -96zza @8o,8 t @6g,2 -h @6l,7 a t @8g,3 -1t @8o,5 @6j,2 @87,2 t @6,2 5 @8i,4 \
@b,2 b 1c a u 1d @1e,1 -1b -9706f b @5,2 k @5,1 @b,4 5 @19,1 @b,6 a u @v,2 -1u @10,3 -970dk k -970kp b @b,3 @1b,5 l @1b,2 s 1c j @2f,3 -25 @2f,6 b t \
@8y,1 5 @2,1 v j t -95lt5 -1l @2,1 v @5,2 h @5,2 1c j u @g,1 -12 @i,2 @5,2 h @2,1 w j u @g,1 -1n @2,1 w @5,2 @n,2 w 5 19 @u8,4 1a -awsdf -6g -ave05 l \
@5,2 8 @5,2 b 1a -avdsz -5 @6,1 m @5,2 @b,2 m w i @i,2 -13 -awskl m @n,3 @5,2 @b,3 @n,4 @b,3 n 8 z b -avdt1 -1u @2,1 u @5,2 h @2,1 v z i @4,1 -i -awsdh w \
@5,2 @b,2 w v 8 1c w b -aveef -5b @2,1 t @2,1 h w b -avesp -q @2,1 u @2,1 h 1c w i @d,1 -8 @2,1 v @h,3 i @h,3 v @h,2 8 1c z @d,1 -z @2,1 1d z @a,1 -r \
-au089 1d @b,3 -9 @2,1 1e @b,3 @2,1 1f 19 @sk,4 @2k,2 -49 @30,6 n @b,3 -6 @6,2 @5,2 9 @5,2 w u @7,2 -14 @c,3 -ay6xv @c,3 @b,3 @n,7 @sk,4 @3a,1 -1z @3c,2 \
@5,2 i @2,1 x z u @4,1 @3n,2 x @2,1 j v s 1c w t -awsyv -4p @2,1 w @2,1 h w t @2e,3 w @2,1 i 1c w u @d,1 -8 @h,3 i w -awtd5 -r @2,1 1f s @36,3 -13 @2,1 \
1g @36,2 -s @2,1 1g 1c z @l,1 -9 @2,1 1h z @l,1 -t @b,1 1j 3 4 1f 6 7 1g 9 a 1h c -9chov -h2 @2vn,3 @5,1 4 -9chw1 n 1h @2vc,2 -b @b,4 5 @5,2 a 1h @2v6,2 \
-19 @2z6,2 @5,2 5 @5,2 @b,3 -9 @b,4 6 @5,2 9 a 1i @v,2 -29 @16,2 @1b,4 o @b,3 @1b,6 @g,2 a 1i @1b,6 -9ciaa @10,2 n @b,3 -a @6,2 @1m,4 n 1g 9 j @2c,3 -35 \
@2xo,2 @2ya,5 @b,3 @32f,2 @b,5 o j @2c,3 -1a -99pck @11,6 @b,3 -a @b,1 o @b,3 @5,2 9 j @2c,3 -2e @10,3 @2n,2 @5,1 p 1i @3y,4 @b,6 j @2c,3 -1b @16,1 @10,4 \
@5,2 @2n,5 @b,5 p m 7 1g a 1h n -9b4b9 -5a -99pxz m @5,2 6 @5,2 1h n -99pqt -9 @b,6 @40,3 @7,2 -10 -9b4if n @c,3 @5,1 m @b,3 @n,2 @b,5 n 1g j @10,3 -1v \
@d,3 @5,1 @10,3 @1b,5 @b,5 o j @10,3 -12 @10,5 @c,2 1i @i,2 -a @6,1 p @b,2 5 @5,2 7 1g p a 1h @2s6,2 -5f @2ui,2 -99qc9 h @8,3 e @8,3 i a 1h @2un,2 -1e \
@2un,2 @5,2 i @5,2 @b,3 @2us,3 -99qqj i p a 1i @p,1 -10 -9b4wp t @5,2 e @2,1 u a 1i @g,1 -1f @2,1 u @5,2 e @5,2 1g p j @1i,3 -1w @1i,4 1h @3,1 f @r,2 j \
1h @2tc,2 -1f @1c,3 j 1h -98c63 e @2,1 v @5x,3 @j,1 -13 @l,2 @5,2 @q,2 v j @1c,2 -1g @1h,4 f @2,1 w 6 7 1j 9 a 1k @6u,2 -7h @9s,2 -9chox 4 @8,3 d @8,4 a \
1k @9m,2 -m @9g,3 @9r,2 -9cihg n @b,3 @9r,4 @a2,3 o 9 a 1l -9dw9d -2d @2,1 s 1l @x,1 d @5,1 t a 1l -9ciac -m @2,1 t @5,2 d @2,1 u 1j 9 j @1l,3 -2n @1l,1 \
p @bq,4 p @b,3 -c @8y,2 @b,4 q j 1k @8n,2 -1c @8n,2 @1o,2 @8s,3 @b,3 -c @6,1 q @93,5 9 j @1u,2 -2i @2,1 u @1z,3 @5,2 j @1z,4 u @5,2 e @2,1 v m 7 1j a 1k \
@7c,2 -4s @93,6 n @b,3 -a @6,1 o @b,4 o a 1l n -9civp -11 @7,2 -9civr 6 1l @f,2 d @8,1 p @8,2 1j j @u,3 -1b @a,2 @8m,3 @5,2 @15,4 @8x,4 @15,2 p j @x,3 \
-14 @7,1 q -9b4bb @15,4 e @8,4 7 1j p a 1k @8a,1 -4z @2,1 u @5,2 e @2,1 v a 1k @6v,2 -9b5az u @5,2 @6v,2 v p a @f,1 -12 @2,1 19 a @e,1 -m @2,1 1a 1j p j \
1k @7n,1 -15 @7p,2 @7t,2 j @r,2 -m @7m,2 @v,2 p j @r,1 -8 @2,1 1b j @t,2 @b,1 1c 1f 6 v 1g 9 w 1h @2i3,2 -8p @2ie,2 @2ij,4 p @b,3 -b @6,2 @b,5 w 1h \
@2ij,6 -b2b9u 5 @5,2 @b,3 -a @2g2,2 @2g7,4 q 9 w 1i @v,2 -2i @10,7 @b,3 @1b,7 q w 1i @16,2 -1c @10,3 @1b,2 -b2bh0 p @b,3 -b @16,2 @5,2 @1b,2 r 1g 9 z \
@2c,3 -3f @2i8,3 @5,1 @2i8,3 1h @2ij,6 @b,3 r z @2c,3 -1d @11,3 @2c,4 @2n,5 @b,5 r 9 z @2c,3 -2n @27,2 @2c,5 @b,3 -c @16,1 s -b2aoh 3 z 1i @s,2 -m @29,7 \
1i -b0wpg -b @2,1 v m v 1g w 1h @2i3,2 -4x -b0xhz p @5,2 5 @5,2 @b,3 @2h8,2 @b,6 w 1i @7,2 -14 @n,4 6 @5,2 @b,3 -a @b,6 q 1g z @10,3 -20 @10,5 @2i8,2 1h \
@2ij,4 r -aziqf 5 z @x,3 -g @s,2 -b0xav 5 1i @3,1 h @2,1 w v 1g @6r,3 -azjbt -54 @2h7,2 @5,2 g @2gs,2 w 1h -azjq3 -1h @2hq,2 @5,2 g @5,2 @2c,3 -b0xw9 -15 \
@2,1 v @2,1 g w 1i @2hb,2 -b0yaj w @j,2 1g p z @x,1 -15 @2,1 1c @2hp,2 -n @2,1 1d p z @o,1 -a @b,1 1d @b,4 @98,3 1j 9 w 1k c -b3p8v -7d @55,2 -b3p8x \
@h8,3 @57,1 e @8,1 r @8,1 3 w 1k @52,2 -m @7m,1 @57,4 @5,1 r @b,3 -c @6,2 -b2b9w 4 9 w 1l @p,1 -1w @2,1 v @5,2 e @5,2 w 1l @g,1 -m @2,1 v @5,2 f @2,1 w \
1j 9 z 1k @6k,1 -2v @2,1 v @5,2 f @5,2 z 1k @o,3 w 1k @6j,1 @o,2 x 9 z @13,1 -21 @2,1 1c z @9,1 9 @2,1 1d m v 1j w 1k @51,2 -49 @5y,3 -b2bv9 @5y,3 1k \
@52,1 -b @2,1 x w 1l -b2bvb -g @2,1 x @5,2 f @2,1 y 1j z @i,2 -1e @5m,2 @5q,2 z @c,1 @5t,2 1f v 1j p w @4d,1 -4h @2,1 1d w @50,1 -n @2,1 1e p w -b2cgp -a \
@b,1 1e @b,4 1f 1j @50,3 -19 @2,1 1f z @a,1 -o @50,1 1h p @8,1 -c @7,1 t 12 4 1f 13 @sc,4 14 d -99r4s -cj @27r,7 @b,3 -4 @2,1 @b,6 @n,2 @28e,2 @262,4 \
@c,1 1 @28p,a @b,3 a 1i 14 @x,1 -1c 15 -99rbx m @l,3 @8,1 -3 -99rby m @e,3 -8 @26t,2 @5,2 7 @b,1 o @t3,3 @27t,3 -1x @27t,7 @27h,5 @h,2 @6,1 @u,4 @5,1 7 \
@5,1 @t9,3 @7,2 -13 @7,2 @16,3 @5,2 @b,3 @n,2 o @n,4 @t9,3 16 a 1h @23o,2 -5s @260,2 @265,5 @b,3 4 @b,7 a 1h @26b,2 -1s -98dr6 @26g,3 k @26g,2 @b,3 \
@26g,2 b @26r,5 16 a 1i @v,2 -1c @v,2 -99rq8 k 1i -98d5s f @2,1 v a 1i @m,2 -1j @m,2 @12,5 1i -98dk2 4 @2,1 w 1g 16 j @1x,3 -1y @x,2 @s,1 k 1h -96ylc g \
@x,2 j 1h -96yzm -1j @m,1 v @5,2 g @2,1 w 16 j @1f,2 -14 @2,1 w @5,2 @n,2 w j @19,2 -1k @19,2 @5,2 g @2,1 x 13 @pu,4 @48,2 -51 @5e,1 @5j,3 8 @5,2 @b,3 -9 \
@5p,2 @b,4 @pu,3 14 -9b5p8 -13 @c,3 @5,1 @c,3 @b,2 @n,8 p @q0,3 @8,2 -22 @d,7 @b,3 -a @5j,2 @b,4 q j @10,3 -16 @7,2 -99r4u 8 @8,3 f @8,4 7 1j 16 a 1k \
@4p,1 -5d @2,1 w 1k @4r,2 @5,2 a 1k @37,2 -99s4i w @5,2 f @37,2 16 a 1l @g,1 -13 @i,2 @2,1 g a 1l @i,1 -p @2,1 x @2,1 g 1j 16 j @10,2 -16 @2,1 x @4b,2 j \
@x,2 -o @x,2 @2,1 h 16 j @u,1 -8 @2,1 1f j @r,1 -q @b,1 1g 1f 13 @l3,4 @24q,2 -68 -azkbi o @5,2 7 @5,1 p @b,3 -9 @23t,2 @256,4 @ou,3 @7,2 -16 @i,2 @n,4 q \
@b,3 -9 @b,2 -azk4e 8 @l0,3 @24q,2 -1d @s,2 @a,1 7 1h -ay5jy h @2,1 x z 1i @9,1 -h @2,1 y @2,1 h v 1g 16 w 1h -ay65c -4l @248,2 @2,1 h w 1h -ay6jm -p \
@2,1 x @24a,2 16 w -azkps -9 @2,1 1e w -azl42 @d,2 1f @t,2 @24a,2 -16 @2,1 1g @24a,3 @2,1 @b,4 @24l,2 1h @b,4 1i 13 @hl,4 @2g,2 -4o @2m,2 -b0you 8 1k \
@1w,1 g @2,1 z w 1l @9,1 -h @2,1 z @2,1 h 1j z @c,1 -i @2,1 1h @9,2 i @5,1 1k v 1j @20,3 -4x @2,1 1g @20,2 -q @2,1 1h @2b,5 1i @b,2 -r @2,1 1j @n,2 @9,1 \
-1a @6,1 r @5,2 1a @5,1 u 4 1f 19 @h5,4 1a d -98dyb -de @1t8,8 @b,2 -2 @2,1 @b,3 @1tv,2 b @n,2 @1tk,2 -h @1tv,a @1ui,2 @n,6 a 1i @10,3 -1d @10,3 -98e5g \
@d,3 @b,3 -1 @b,5 -98ecl b @n,2 @9,1 -i @1st,2",
  "@5,2 9 -98e5h @1ah,4 @1t6,2 -1z @d,3 @1tb,4 @b,3 -7 @b,6 @h8,3 @7,2 -14 @10,4 a @5,2 @b,3 @n,2 o @n,4 @h8,3 1c a 1h @1s3,2 -65 @1sj,6 b @b,3 5 @b,4 l \
@5,2 a 1h @1se,2 -1x @1se,2 @5,2 l @5,1 @b,4 6 @1sj,2 -970dl m 1c a 1i @s,2 -12 @x,3 -98ejq @x,3 1i -96zzb 5 @2,1 x a 1i @r,2 -1n @x,2 @5,2 m @17,2 1i \
@x,1 5 @2,1 y 1g 1c j 1h @n,1 -20 @2,1 w 1h @1sm,2 @u,2 j 1h -95lt5 -1o @j,1 x @5,2 @1sm,2 y 1c j @1c,2 -15 @2,1 y @5,2 @n,2 y j @16,2 -1q @16,2 @2,1 i 19 \
@h2,4 @42,2 -48 @52,1 m @47,3 @57,2 @b,3 -7 @6,2 @b,4 @h2,3 1a -99sir -14 @c,3 @5,1 b @c,2 @b,2 @i,1 -9 @6,1 p @n,4 @h2,4 @8,2 -25 @j,2 @10,5 @1b,4 @5d,2 \
@6t,3 @5,1 @h2,3 @7,2 -17 @v,2 -98dyd b 1l @3,1 h @2,1 10 7 1j 1c a 1k -98ejr -5t @2,1 x 1k @2z,1 g @5,1 y a 1k @2x,1 -1p -98ey1 y @5,2 h @36,2 1c a 1l \
@g,1 -14 @2,1 z @5,2 @n,2 z a 1l @l,1 -1r @2,1 z @5,2 h @2,1 10 1j 1c j @16,2 -26 @2,1 z @2,1 i j @13,2 -t @2,1 10 @17,2 1c j @x,1 -6 @2,1 1i j @r,1 @d,2 \
1j @1u3,3 @h5,3 @1tb,2 -6g @1t0,2 @5,2 9 -ay751 o 1h -ay6xx -7 @2,1 y w 1i @c,2 -h @c,2 @9,1 a 1i @3,1 i @2,1 z @gt,3 -awsdh -1g @2,1 z @1td,2 z @c,1 g \
@2,1 1k v 1g 1c @1sw,2 -50 @2,1 1g @1sy,2 -t @2,1 1h 1c w -ay7jb -8 @2,1 1i w -ay7xl @b,2 1j @n,2 @k,1 -17 @6,1 q @5,2 1b @5,2 19 @g2,4 @16,1 -38 -azlid \
@1c,2 j w 1l @6,1 i @2,1 11 @2,1 j 1j @c,2 -j @2,1 1m z @9,2 @5,1 1p v 1j @1i,3 -5f @2,1 1j @1i,2 -u @2,1 1l 1c @1s,2 @5,1 r @h,2 @6,1 c @1i,1 t -ay7jd 1f \
2 3 1m 5 6 1n 8 9 1o b c -cqp3j -k3 -cqpap o @5,2 3 @5,2 @b,3 -9 @b,6 p 1o b g -cqpoy -1a -cpbbo o @5,2 3 @5,1 p b g -cpb4i -9 @6,2 @5,2 @b,3 9 1o i @v,2 \
-2i @v,2 c -cs3nz @10,3 @b,3 -a @b,3 @1b,3 q 1o i @16,2 -1c -cqpw4 p @5,2 4 @5,2 @b,3 @1b,4 @1m,2 @b,1 q 8 9 1p @2c,3 -39 -cpaq9 @11,5 p @2n,4 @b,5 @5,1 q \
1p @2c,3 -1c @11,1 q @2c,5 b -cpb4k -9 @2,1 t 9 1p @26,3 -1w @21,2 @5,2 2 @5,1 r @b,3 -b @6,2 -cqp3l 3 1p i @x,2 -m @12,2 -cqpp0 3 i @x,1 h @2,1 u m 1n 8 \
1o b n -cpbpx -4t -cpbx3 o @5,2 4 @5,2 @b,3 -8 -cnxcn p @b,4 p 1o i @7,2 -15 @n,4 5 @c,2 @b,3 -9 @6,2 -cpbpz 5 8 1p b @5,1 -16 @2,1 t b -cnx5j h @5,1 u 1p \
i @4,1 -h @6,2 @2,1 i 1n 8 p 1o -cpcbd -46 -cnxqx 1a 1o -cny57 -m @2,1 1b @b,3 -c @2,1 1b 1o -cpcpn -n @b,1 1c 8 p 1p @l,1 -12 @2,1 1c @9,1 -n p @h,1 10 \
@5,1 q 6 1n s 9 1o t @6a,2 -5x @6f,5 -cs3v5 q @b,3 @3y,3 @5,2 @49,3 1o t @6f,9 q @b,3 -a @6,2 @6f,4 r 9 1o u @v,2 -2n @16,2 @1b,4 r @b,3 -b @6,2 @1b,3 \
@5,1 s 1o u @v,2 -1e @v,2 g -cs49e @10,3 u @5i,1 -a @2,1 u s 9 1p t @64,2 -2q @21,2 -cs3o1 3 t @67,1 g @2,1 u 1p t @k,1 -m @m,2 @5,2 h @2,1 v 9 1p u @l,1 \
-21 @2,1 v u @n,2 @5,2 1p @19,2 @n,2 v @2,1 i m 1n s 1o t n -cqqad -47 @5s,1 q @5,2 @6f,2 q t @5e,1 -9 -cqqaf v 1o u @c,2 -h -cqqhj q @9,1 5 u @3,1 h @e,2 \
s 1p @l,2 -19 @2,1 v @63,2 1p @c,1 e @2,1 1e 1n s @5x,3 -4d @2,1 1c @5x,3 @2,1 1d p 1o -cqqvt @68,2 1e @b,4 1e s @60,2 -15 @6,1 r @5,2 12 @5,1 s 5 6 1q 8 \
9 1r b -egi35 -7s -ehwnl t @5,2 h @2,1 t 1r b -egiok -l @2,1 t @2,1 i 9 1r i @i,1 -17 @2,1 u @2,1 h 1r @c,1 8 @2,1 1d 8 9 1s @r,1 -1x @2,1 1c 1s @c,3 1e 9 \
1s @l,1 -1a @b,1 1e @8,1 9 m 1q 8 1r -ef4pj -2x @2,1 1d 1r -egj9z c @2,1 1f 8 @8,1 -d @2,1 1t 1q 8 p -ef5ax -33 -ef5p7 r -ef5az 11 8 @3,1 13 @2,1 1v 6 1q \
s 9 1r t @18,1 -5w @1x,3 i 1r -ehx90 9 @1l,3 1r -ejb81 -19 @b,1 1d @b,2 a @2,1 1f s 9 @9,1 -23 @h,1 1p @5,2 4 @b,1 1r m 1q s @1u,2 -33 @2,1 1g @2,1 e s \
@3,1 13 @2,1 1y 1q s -egjvf -39 @2,1 1w @2,1 15 12 1m 5 13 @dc,4 -cnyji -al @2,1 u @5,2 h @5,2 1o i @4,1 -h @2,1 v @5,2 @b,2 w 8 1p @4,1 -19 @2,1 1e @5,2 \
d @2,1 1f 1n 8 16 1o -cnz4w -4i -cmkkg 1d 1o -cmkyq -p @2,1 1d @b,3 -b @2,1 1e -cnzj6 -q 8 16 @h,1 c @e,1 q 16 @b,1 13 @5,2 13 @8i,4 @13,1 -36 -cpd3y w \
@1k,2 1o u @6,1 f @2,1 x @2,1 i s @1l,2 -e @2,1 1g 1p @d,2 @5,1 1i 1n s @11,2 -4s @1c,1 q 16 -cpdpc 14 @5,1 r s -cnz4y c @2,1 1x 5 13 1q 8 -edrj2 -46 \
-ef63i 1t @2,1 15 1q 8 -eds4i -1h @2,1 1w @2,1 17 @h,2 s @d,1 -u @2,1 1z @2,1 17 1q -ef6oy -1k @e,1 3b 1m 5 19 @45,3 -cmld1 -bh @2,1 1e @5,2 d @2,1 1g 8 \
@3,1 -d @2,1 1u 1n 8 1c -cmlyf -3d -cl7s9 n @5,2 16 -cmmcp o 8 -cl7e1 f @2,1 1x @z,2 s 1o -cnzxh -2j @p,1 1h @5,2 f @2,1 1j s @8,1 -f @5,1 20 1n s @u,2 \
-3m @u,1 q -cmlyh 19 s @3,1 15 @2,1 23 5 19 1q -edsx1 -4d @2,1 37 1q @16,1 -1p -edtih 3b @b,3 -t @2,1 3h 1q @9,1 -1u @2,1 3n 3 1m 1f 6 1n 1g 9 1o 1h @ff,2 \
-gq @fk,4 @fv,3 1h @e3,1 -b @2,1 u @h,2 -cs49g -m @2,1 v @5,2 g @2,1 w 9 1o 1i -cti8h -21 @2,1 v 1i @l,1 g @5,1 w @b,2 @g,1 -n @2,1 x @m,2 1g 9 1p @13,2 \
-20 @f8,2 @2,1 h 1p @d,1 9 @f7,1 1e 9 1p @9,1 -18 @2,1 1d @b,2 a @2,1 1g m 1n 1g 1o 1h @ed,1 -4f @2,1 w @ex,2 1o 1i @4,1 g -cs4uv x @2,1 h 1g @ev,2 -f \
@2,1 @5,3 g @2,1 1i @t,2 @ep,3 -4n @2,1 1f -cqra3 -o p @5,1 13 @5,1 t 1g @6,2 8 @em,1 t -cqqvv 16 6 1n 1j 9 1o @2m,1 -5y @2,1 1d 1o -ctitw 9 @1v,1 1f @b,3 \
-18 @2,1 1e @b,2 b @2,1 1g 1j 9 1p @a,1 -28 @2,1 1g @2h,2 9 @5,1 6 @e,1 1t m 1n 1j 1o @27,1 -36 @2,1 1g @5,2 i @2,1 1i 1j @3,1 -i @2,1 22 @h,2 @1u,2 -3d \
@20,1 u -cs5gb 16 1j @1x,1 13 @2,1 26 1f 6 1q 1g @ds,3 -8a @2,1 1f @de,1 b 9 @5,1 5 -ejbtg 1s 1g @6,2 -r @b,1 1u @5,2 @du,2 1x m @r,2 -ehxuf -3b @2,1 1z \
@2,1 16 @8,2 @dk,1 -1f @2,1 23 @2,1 18 6 1q 1j @p,2 -4q @10,1 1v 9 -ekpsh @15,2 1z @b,3 -v @10,1 21 -ejb84 4 m 1q -ejcev -1h @z,1 3g 1q -ehyfv -1j @2,1 3o \
12 1m 1f 13 @5o,3 @c2,1 -cd @2,1 1h 1o -cqroe g @5,1 1j 1g @3,1 -g @2,1 21 @h,2 @c7,2 -3i -cpe3m r @5,2 19 @5,1 s 1g @cc,2 -cpdpe 24 @z,2 1j @u,2 -2u @2,1 \
1l @2,1 j @2,1 15 @b,2 @g,1 -1l -cqs9u 27 @4,1 18 1f 13 1q -egkny -2t @2,1 3h @cc,2 -1o @2,1 3n @b,2 -ehz8e -z @b,1 3u -egl9e -1s 1m 1f 19 @25,3 @b9,1 -9o \
@2,1 1l -cpehx h 1g @5,1 17 @2,1 27 @e,2 -co0ix -3x @2,1 25 @2,1 19 @n,2 1j @i,1 -p @2,1 2b @2,1 1a @8,2 @d,1 -1v -cpf3d 2e @4,1 1d 1f 19 1q -ef7hh -2y \
@bi,1 3w @bf,1 -21 19 -egm1x 32 -ef82x 1u 1 1t 3 4 1u 6 7 1v 9 a -9dw9d -pp @2,1 17 a 1w -9ciac 7 -9dwus u @5,2 @2gi,3 @h,3 -1t @h,3 @e,1 8 @2,1 19 1v 9 j \
@a,1 -1y @2,1 18 j @o,2 8 @2,1 w @t,4 w @h,3 -1x @2,1 1a j @r,1 9 @b,1 1a m 7 1v a 1w -9civr -44 @2,1 v @5,2 e @5,2 a @3,1 -e @2,1 1b 1v j 1w -9b4bb -i \
@7,1 w @5,2 f @2,1 x j @8,1 -f @2,1 1c 7 1v p a -9cjh5 -4b -9b4wp 1a @2fn,2 -l @2,1 1b @b,3 -7 @2,1 1b a -9cjvf @2fy,2 1d 1v @2fh,3 -19 @2,1 1d @2fh,2 -n \
@2,1 1e p @k,1 -9 @8,2 s @2,1 1f 6 7 1x 9 a -9fatt -7g @2,1 19 @3f,4 1a 9 @8,1 -z -9fbf8 1j 1x @33,3 -t @2,1 1b @33,3 @2,1 1d @h,2 -13 @5,1 1n m 7 1x a \
-9dxg7 -31 @2,1 1c @2,1 k 1x @2o,2 t @2,1 1e @8,2 7 1x @1s,2 -35 @2b,1 q p -9dy1l 17 @5,1 s @b,3 3 @6,2 -9cjh7 19 1u 6 v 1v 9 w -b3p8x -7r @2,1 1a w \
-b3puc 9 @2,1 1c 9 w -b53td -13 @2,1 1c @b,2 a @2,1 1d 1v @26t,3 -25 @26t,3 @a,1 b -b2b9w 1e @b,3 -16 @2,1 1e @a,2 m v 1v w -b2bvb -33 @2,1 1e w -b3qfr i \
@5,1 1g 1v @26b,2 -j @2,1 1h @2,1 j v 1v p -b2cgp -39 -b2cuz s @5,2 17 @5,1 t 1v @25q,2 5 -b0yaj u -b2cgr 19 6 v 1x 9 @20,1 -61 -b54es 1o @5,2 9 @5,1 1r \
@b,3 -w @1o,1 1s @b,3 @5,1 1v m v 1x @1n,1 -3b @2,1 22 @5,2 z @2,1 27 v 1x @14,1 -3j -b3r17 26 @5,2 10 @2,1 2b 12 4 1u 13 @83,4 @1z3,2 -di -9b5we p -9b5pa \
8 1w @3,1 f @2,1 y a 1y @4,1 -f @6,2 @5,2 @b,2 z @8c,3 -99r4u -1i @7,2 @5,2 g @2,1 z j @8,1 -g @2,1 1g 7 1v 16 a -9b6ao -4p -99rq8 1d a @1xv,3 1e @b,3 -6 \
@2,1 1f a -9b6oy @b,2 1g @n,2 @1xn,2 -1a @2,1 1g @1xn,3 @2,1 1i @1xy,5 1i @b,2 -r @2,1 1k 13 @7f,3 -9ck9q -4p @2,1 1f @5,2 l @2,1 1h 1x @1u,2 -l @2,1 1i \
@8,1 @7z,3 16 @1i,1 -3j @1i,2 r @2,1 1i 16 -9ckv4 -6 @5,1 s @e,3 5 @6,1 t -9b6aq 1e 1u 13 @6c,3 -b0you -4w @2,1 1i w -b2d9a k @5,1 1k 1v @1vb,2 -k @2,1 \
@1vs,2 l v 1v 16 -b0za8 -3n -b0zoi s @5,2 1c @5,1 u 1v -azkpu 8 -b0zaa 2a 13 v 1x @w,1 -2u @2,1 29 @2,1 @8,3 @d,1 -1m -b2duq 2e @4,1 15 4 1u 19 @5e,4 \
@1nf,2 -c9 -99spx o @5,2 b @5,1 p @b,3 @1nk,3 -99sit b a 1y @4,1 -h @2,1 11 @5,2 g @2,1 12 @5k,3 -98dyd -1l @7,1 10 @5,2 i @2,1 12 j @8,1 -i @2,1 1l 7 1v \
1c a -99t47 -56 -98ejr 1h a @1lf,2 @2,1 1i @b,3 -5 @2,1 1j a -99tih -u @b,1 1k @n,2 @1m2,2 -1b @2,1 1l @1m2,2 @c,2 1l 1c @k,1 -7 @5,1 s 19 @5e,3 -9b739 \
-39 @1d,1 1j @5,2 m @2,1 1m 1x @1o,2 -n @2,1 1o @8,1 n 7 1x @1f,3 -3x @2,1 1l @1f,3 @2,1 1m 1c -9b7on -5 @5,1 s @h,2 @e,1 9 @6,1 t -99t49 1l 1u 19 @5h,3 \
-azlid -57 @2,1 1n w -b102t l @5,1 1p 1v @3,1 -l @2,1 2e v 1v 1c -azm3r -44 -azmi1 s -azm3t 1i 1v -ay7jd 17 @5,1 2i 19 v 1x @q,1 -31 @2,1 2i @2,1 17 v 1x \
@d,1 -1w -b10o9 2l @4,1 17 3 4 1z 6 7 20 @ft,2 -he @ga,1 1m 9 -9gpe9 b @5,1 1n @b,3 -w @6,1 1p @5,2 a @5,1 1s m 7 20 @fw,1 -38 -9fc0n 21 @5,2 u @2,1 26 7 \
20 -9dy1n -3f @2,1 24 20 @fs,1 w @5,1 28 6 7 21 -9gpec -66 @2,1 22 @5,2 t @2,1 26 m 7 @w,1 -1j @2,1 34 7 -9fcm3 -1c @2,1 3a 1z 6 v 20 9 -b6idt -6z @dy,1 \
1u -b6idw a 20 @dv,2 w @8,1 1z @8,1 9 m v -b5507 -1j @2,1 3b v -b55ln -1f @dq,1 3i 6 v -b7wyc -4s @h,1 3a m -b6jkn @d,2 25 12 4 1z 13 7 20 @aw,1 -9m \
-9dyu6 27 @5,2 y @2,1 2d 7 20 -9ckv6 -3v @2,1 2a 20 @ap,1 10 @5,1 2h 13 7 @k,1 -2v @2,1 3h 7 -9dzfm -1n @2,1 3n @z,2 v -b3rtq -3h @2,1 3o v -b3sf6 -1o \
@9w,1 3n 13 -b56e6 -j @7,1 22 4 1z 19 7 20 @6z,1 -af -9clnp 2f @5,2 12 @2,1 2m 7 20 -9b7op -4e @2,1 2i @2,1 14 19 7 @h,1 -c @2,1 3n 7 -9cm95 -1t @2,1 3s \
@w,2 v -b2en9 -3e @2,1 3r v @5x,1 -1y @2,1 3i 19 -b3t7p -c -b2f8p 1k 1t 3 1m 1u 6 1n 1v 9 -cuwsx -k6 @xo,1 1s @5,2 7 @5,1 1u 1v @xz,2 -w @6,1 1x @b,2 \
@y4,2 20 m @o,2 -ctjfb -3g @2,1 24 @2,1 13 @8,2 @xq,1 -1e @2,1 28 @2,1 15 6 1n @p,3 -4q -cuxec 1y 9 -cwbdd 7 @5,1 22 1x -cuwt0 -11 @2,1 2b m 1n -cuxzr -1k \
@w,1 3k 1n -ctk0r -1j @2,1 3q 1u 6 1q @x5,3 -7m @x5,1 22 -ekpsk 6 @2,1 16 m @x0,1 t -ejd0b 27 6 1q -em4d0 -1t @2,1 3n -ekqzf v 12 1m 1u @1v,3 -cs68u -7y \
@2,1 2c @2,1 18 1n @vy,1 -1p @2,1 3s @e,2 -ctkta -t @b,1 3p -cs6ua -1o @n,2 @vu,1 i -ehztu 22 -ejdsy 2k @w,2 19 1n -cqt2d -87 @v4,1 3s 1n @v1,1 @v3,2 3u \
19 -cs7mt -s -cqtnt 1y 1u -egm21 l -ei0mh 3v 3 1m 1z 6 1n 20 -cwbdg -dx @2,1 2f @2,1 14 m @2w,1 w -cuyl7 24 6 -cxpxw -1m -cwckb 4g 1z 6 -enixg -2b @2c,1 \
48 @5,2 8 -em5jv 3e 12 @x,2 13 @22,1 -67 -ctleq 1r -cuzdu 2f -eksde 1o @b,2 -cs7mx -2i -ctm7d 3n -vxl -3au"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block100
