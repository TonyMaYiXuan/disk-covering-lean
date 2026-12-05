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

/-! Deterministic central-range partition subtree with 3823 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block036
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(723 / 800), 0, (428571428571 / 1000000000000)], ![(337 / 320), (1 / 4), (267857142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨11793, String.intercalate " " [
  "30 1 1 8 2 32qvpcrf 6dp3394w 0 2ez 2gw 1 1 g 0 4nb 4xs 1 1 w 2 q5chhih 1lf9rta8 2 5zc9natb cre66i9s 0 1w9 1z4 1 3 1s 1 3 w 0 93z 9vk 1 5 1s 2 5n1a4he9 \
@i,1 1 7 1s 2 luaup7t 19xtf1ts 0 50l 4xs 0 9uj @i,2 1 1s 0 a7t 9vk 2 5w9irlgj @l,1 2 1mg6qdqh 36ujjmkg 2 19j1u0uh 2jvmu3nk 2 su90875 @1f,2 68kiaevl @c,2 \
6ny8oxnf @3,2 6kvht8an @3,2 3dihsbi3 @26,2 j55 jr4 0 irv jr4 1 5 3k 1 7 3k 2 1p5394f5 @x,1 0 iel @f,2 pz sg 1 f 3k 1 9 3k 1 b 3k 0 12gx 13i8 1 d 3k 0 \
123n 13i8 0 3z5 3y8 0 jif @r,2 k8z @3,2 km9 jr4 1 1 3k 1 3 3k 0 13y1 @l,2 13kr 13i8 2 1boknezt @29,1 0 137h @9,2 14bb @3,2 1ml 1kw 0 151v @19,2 1 74 1 3 \
74 0 15f5 @9,2 5 74 1 7 74 1 9 74 1 b 74 1 d 74 1 f 74 0 7rn 7wg 1 j 74 1 n 74 1 l 74 1 t 74 1 v 74 1 p 74 1 r 74 1 h @1f,3 g 1 5 w 1 b 1s 1 9 1s 1 7 w 1 \
d 1s 1 f 1s 1 j 3k 1 h 3k 1 n 3k 1 l 3k 0 7ed 7wg 0 11qd @2r,2 11d3 @2f,2 13 74 1 1b 74 1 17 74 1 15 74 1 19 @1u,3 3k 1 r 3k 0 1099 @r,2 10mj @r,2 v 3k 1 \
t 3k 1 1d 74 1 1f 74 1 1h 74 1 1j 74 1 1l 74 1 1n 74 1 1p 74 1 1r 74 1 x 74 1 z 74 1 11 74 0 1 2 3 4 5 6 -wcidn 5n 7 -uii31 28 -uiihb 1o 6 -wdwy3 -39 7 \
-wb47h 2j @8,1 1l 5 6 8 @i,1 -33 -y54i3 13 7 -y3qbx 24 8 -wb4lr 22 @2,1 1y 6 8 @o,1 -6f 9 @f,1 1d -y6j2j d @h,2 1w @h,2 29 -y3qq7 25 4 a 6 b -umpe3 -96 \
-wfbij w 7 -wcirx 21 b -ujx1r 1r @i,1 1u 6 b -upiiz -5y -wgq2z 15 7 -wdxcd 28 b -ulbm7 23 -wdxqn 1z a 6 8 @d,1 -5v c d -y6j2i 16 -y54p7 28 d -y7xmy -1p \
-y6j9n 29 7 8 @p,1 -1 -y54wd 1x 8 -wcj67 l c @1m,1 28 -y55an s 6 8 e @u,1 -8l -wi4nf f e @r,2 y -y7xu3 2d d -y9c7e -1u @5,1 2i 7 8 -wfbwt 1 -y6jgt 23 8 e \
@1m,1 o @2,1 s e @x,1 1g f -y55am u -y55hr 1j 3 g 5 6 h i -zwc23 -bw d -zwc22 e -zwc97 28 i d -11oy6i -19 @6,1 2f @5,2 -1w -11oydn 2i 7 h -zwcgd -2 @2,1 \
26 h @21,1 k i -zwcun 2b @2,1 t 6 h 9 d -zxqmi -99 @r,1 29 @5,2 -1r -zxqtn 2e 9 @x,2 -1b @x,1 2k d -11qcqy -21 @5,1 2q @12,3 1 -11oykt 27 h 9 @13,1 n \
@10,2 9 f -zwcum 1l -zwd1r 1i @5,2 -q @5,1 1k 5 6 j i d -13hkay -ab @w,2 @5,2 -25 @5,1 2v @b,3 -1m -13hki3 33 d -15a6fe -2e @5,1 32 7 j @1a,1 4 i -13hkp9 \
2d @2,1 r j i @15,2 -1 @15,1 1j f -11oyz2 -r @5,1 1l i @6,2 4 -11oz67 1m @5,2 -t @5,1 1n 6 j 9 @19,2 -ci @14,1 2z d -13iyve @19,3 9 @1f,2 -1o -15a6mj 35 \
@5,2 -2g @5,1 36 7 j 9 @1l,1 7 @1i,1 s 9 @3,1 1k @1n,3 9 @17,2 2 @1c,4 -s @5,2 9 f -13hl3i @b,2 1o @5,2 -v -13hlan 1p g a 6 h c d -zz56y -gg @4g,1 2i \
@5,2 -1w -zz5e3 2k c @4g,2 -1i -11qcy3 2v d -11rrbe -29 @5,1 2z 7 h -zxr0t 3 @4l,3 c @36,2 r @36,3 @5,1 -p @4l,2 c @1p,2 1 @3c,2 @1u,5 6 h e d -100jre \
-bx @1c,1 2q @5,2 -25 -100jyj 2v e d -11t5vu -1p -11rrij 32 @5,2 -2e @5,1 33 7 h -zz5l9 7 e -11qd59 29 @2,1 r h e @1f,2 3 @1k,3 -zxrf2 @4q,2 1m e @1f,2 \
-1 @4q,7 a 6 j c @4m,2 -b6 @4m,2 d -13kdfu -2f -13iz2j 35 c d -15bkzu -1r @4m,1 3a @5,2 -2m @5,1 3b 7 j c @4k,1 a @4m,2 c -15a6tp 1l k -15a6to s -13hkwd \
1q j @30,3 -1l @1b,2 @4j,2 -u @4o,2 c @6,2 0 @4p,2 @5,2 -w @5,1 1q 6 j e @1l,2 -d6 @1l,1 36 d -13ls0a -2k -13kdmz 3a e d -15czka -1w -15bl6z 3e @5,2 -2p \
@5,2 7 j e @1o,1 d k -13iz9o @1l,2 1p e @1r,2 -4 -15a70t 1q @5,2 -z @5,1 1r j e @1g,2 -1j @1l,4 @6f,3 e f -15a77y -2 @6,1 1r @5,2 -x @5,2 2 3 l 4 5 m \
-spwr5 -kg b -qxb0z 1z -spx5f 26 m b @9,1 -2q -uiivl 1w b @9,1 7 9 @3,1 2c -uij9v w 5 m 8 @d,1 -2t i -wb501 2a @2,1 u 8 i @e,1 -k @2,1 v i n -uij9u 1m \
-uijgz 1e @5,2 -i @5,2 m 8 9 @r,1 -5n @o,1 s 9 o -wb500 1j -wb575 1f @5,2 -l @5,1 1g 8 9 @p,2 -1z @p,1 1g @5,2 -j @5,2 9 n -wb5ea 6 @b,3 @5,1 -k -wb5lf \
1i 4 5 p b -qxbfa -8x i @3,1 2e q -spxjo w -qxbme 1b b i -p4pw9 -29 r -p4pw7 y -p4q3d 18 i r -qxc0n f -qxc7t 19 @5,2 -b @5,1 1b p b 9 @u,1 -5d @2,1 x 9 \
@x,2 1i -spxqu 1c @5,2 -d @5,2 b 9 @p,2 -2a @p,1 1a @5,2 -9 @5,2 @b,3 c @10,2 r -spy53 -c @5,1 1d 5 p 8 i @w,2 -4b @11,4 -f @5,2 i q -uijo4 c -uijva 1f \
@5,2 -h s @c,1 1f @8,1 1e 8 i @z,2 -3p @z,2 @5,2 -d t @6,2 -spyc9 1e i r s @a,1 -10 @2,1 1e s @a,1 1 @2,1 1f @b,3 -1u -uik9j @b,6 p 8 9 @1d,2 -7c @1c,1 \
1d @5,2 -f @1f,2 @b,3 a s @7,1 1g @2,1 1d q -wb5sk -1u @8,5 8 9 @1r,2 -3n t @12,1 @1r,2 1f r t @9,1 -1s @2,1 1d @b,2 @1f,3 9 @1r,3 -13 @1r,1 1f @1r,3 u \
@d,2 -uikgp j r s @c,1 -2d @25,3 v @c,1 2 @2,1 j v @f,1 w w -uikgo j -uiknt r l 4 a m b @7i,1 -iu @7i,1 24 b c @8m,1 e @2,1 w c @77,2 1f @71,1 1f @5,2 -h \
@5,2 m b -ujxg1 -5l e @o,1 29 -wcjkh x b e @8u,1 -e @i,2 y @7o,2 e @6,2 -1 @7u,4 @t,2 1h a m 8 c @s,1 -4r @8s,2 t @8s,1 1i c o -y3r4g 2 @8y,2 @5,2 -m \
-y3rbl 1i 8 c @t,2 -1v @y,4 -i @8s,1 1h @b,3 3 @6,1 1j @5,2 -l @5,1 1k m 8 e @16,2 -65 @10,1 1j o -wcjkg -k -wcjrl 1i e @16,2 -4 @16,1 1m o -y55ow -o \
@5,2 8 e @v,2 -1w @10,4 -j @5,2 e n -y3riq 0 s @17,2 -y3rpv 1b @8,2 -1w @8,2 1l @8,2 4 a p b c @8d,2 -ag @ag,1 1a @5,2 -b @8i,2 @b,3 6 @70,4 -e @8h,2 b c \
@9u,4 @9j,3 -a @5,1 1c c @6,2 9 x @8l,4 r x @9,1 -1p @2,1 1c x @63,3 1d p b e @19,2 -70 @14,1 1b @19,2 @1k,2 1d e @6,2 4 @a2,4 -e x @86,3 1b b e @1c,2 \
-3l y @1c,3 1c @8,2 -1m y @8e,3 1c e @1l,3 -15 @1l,7 @1w,4 @80,1 @b,3 4 z @o,2 @7z,1 k a p 8 c @1k,2 -6o t @1k,3 1c @8,2 -1s @8,5 c q s @a,1 -15 @aa,1 1c \
@aa,2 5 -wb5zq 1d q s @aj,2 @b,4 6 @b,2 8 c @ad,3 -3n @1n,1 @ad,3 2 10 @3v,2 @9p,2 r t @c,1 -2b @e,4 3 11 @1z,1 1e @af,2 c @ag,3 -1o 10 @ah,2 @2,1 j s 10 \
@e,1 -f @g,2 10 @ah,2 w @ah,2 @5,2 -8 @5,2 r s 11 @m,1 -35 @2,1 i @5,2 w 12 @6,2 -wb6dz q s 11 @m,2 -14 @r,7 @b,3 5 @b,7 p 8 e q t @3c,1 -8t @31,1 1b \
@3o,2 5 @3w,3 t @9,1 -1r @2,1 1a @b,2 7 @3c,1 1c e @3o,3 -18 @3o,3 @a,1 7 13 @3p,2 @2,1 i @e,3 -2d -y3rx0 1b s z @a,1 8 @2,1 j @5,2 u @5,2 8 e @3u,3 -45 \
13 @3v,2 @3f,2 t 13 @3y,1 @3f,3 13 @3,1 v @dy,5 r t z @j,1 -33 @2,1 k @5,2 @v,2 k t z @45,2 @l,5 z @6,2 4 @36,6 s e r s @1i,2 -2j @1i,2 13 @47,2 v @47,1 \
p 12 @3,1 -6 @5,2 s 13 @q,2 -13 @v,7 @b,3 @16,2 s w -wb6l4 -9 @5,1 t r s z 14 @10,1 -37 @v,1 o 14 @3,1 -5 @10,2 z @16,2 5 @5i,2 @1b,6 @26,3 @1b,2 s @1b,5 \
z @16,2 3 @1b,4 -8 -wb6s9 s 3 l g 5 m h i @en,2 -hc @fn,4 @oq,3 i @6,2 7 @ft,2 @5,2 @en,2 1j h i @ei,2 -20 @ft,2 @oq,4 1h i @ef,2 9 15 @eu,2 @2,1 1d @8,2 \
-20 @8,2 @ev,2 1d m h 9 @11,2 -7m @11,1 1h @h4,5 9 o -zwd8w 5 @6,1 1k @5,2 -q -zwdg1 1l h @q7,3 -1y @g4,3 @13,1 -n 16 @fq,2 @2,1 1c 9 @9,2 -17 15 @1a,1 \
@fz,2 @1k,3 -21 @8,2 1m @8,2 5 m j i @15,2 -64 @15,1 @1a,6 i o -11ozdc 7 @6,1 1m @5,2 -s -11ozkh 1o j @2r,3 -1z 17 @x,1 @2j,2 1e n 17 @9,1 -22 -zwdn6 1d \
@b,2 8 @b,2 i n 18 @a,1 -15 @2,1 1e 18 @a,1 9 -zwdub 1f @b,3 -26 @b,3 @9,1 a @b,2 m j @36,3 -85 @1l,4 -r @5,2 9 @6,2 5 @1r,2 @5,2 -u 18 @6,1 1p @2,1 1d j \
9 @1r,3 -3a @1r,4 @14,2 @22,3 @9,1 -25 @b,4 b @b,2 9 @1r,3 -18 -11ozrm @1r,3 @c,2 @22,4 -28 @b,4 d -11ozyr 1f g 5 p h @sd,3 -az 16 @cf,1 1h @qt,2 q 16 \
@9,1 -1x @c2,1 1d @b,2 @ip,2 1e i q 15 @a,1 -12 @2,1 1e 15 @c4,1 5 19 @3,1 1f @2,1 h @e,3 -2h @e,5 1a @e,3 i h i r 16 @9w,1 -48 @qw,2 16 19 @iu,3 h 19 \
@bz,1 @c1,2 @h,4 -2g 1a @3,1 1g @2,1 h 16 1a @gj,3 i 1a @a0,2 y @bg,4 @b5,2 r i r 15 19 @hq,3 i 19 1b @4,1 z @b0,2 1b @3,1 -9 @5,2 @h,2 @q,2 -15 @v,7 \
@b,3 8 @bb,4 -a @5,2 r 15 @1u,2 -3b 1c @hk,4 1a @13,2 9 @18,6 @k,3 @18,9 s 1a @c3,2 7 @c8,4 -a @c8,1 t p h 9 q 16 @42,1 -97 @44,2 @4u,3 @41,1 @55,3 @9,1 \
@55,4 @9,1 6 v @c,2 @4f,2 9 @4u,3 -1n @hk,1 1e 15 @hd,2 @ln,2 i @5,2 x @i1,3 15 @f,1 -2i @h,3 @u,2 @h,3 v 1d -wb5zp y -wb66u s 1d -y3s45 -b @5,1 t h 9 r \
16 u @34,1 -50 @36,2 @5,2 x @5,2 16 u @2t,2 -f @2y,7 @b,3 6 @46,4 @4h,3 r 16 v @s,1 -38 @hm,2 v @mn,2 w @43,2 1e @3,1 -7 @gb,2 16 @j8,3 @ly,8 @b,3 @15,7 \
s 9 r 15 u 1c @u,1 -2f @11,2 @5,2 -8 @5,2 u @5a,2 8 @5a,2 @5f,6 @26,3 @5f,2 @54,4 @in,2 u @5f,3 @hi,2 @5f,5 r 15 v @16,2 -3d @1b,7 v @1b,7 @b,3 15 v @v,2 \
-14 @10,4 -9 @5,2 @b,3 6 @16,2 @1b,5 5 p j i q 17 @5i,1 -7l @2,1 1f 17 @b7,2 @5k,2 h 19 @5k,2 z @5f,2 @5k,2 -c @5,2 @n,3 -3d 1a @o,2 @2,1 h 17 @bj,2 -b \
@n,2 h @i,2 1a @o,2 6 -y3sba u @t,3 @5,1 t i q 18 19 @q,1 -2f @s,2 @5,2 z -zwe1g h @b,2 @k,2 -a @p,4 -d @5,2 @b,3 7 @b,7 q 18 @1r,2 -3i @2,1 g 1a @x,1 10 \
@z,3 @1o,3 @z,5 @1o,2 u @1z,7 -zwe8l @z,2 v j i r 17 19 1f @4e,1 -55 @4l,2 @5,2 @5w,3 19 1g @bm,3 r @5,2 -a @5,2 @n,2 @4g,2 -15 @4l,4 -b @5,2 @b,3 8 @b,7 \
r 17 1a @16,2 -3f @5r,2 @1b,5 1a @1b,7 -9 -y3sif @n,3 @1b,a @b,3 @1b,7 u i r 18 19 1h @w,1 -2g 1i @x,2 @2,1 9 1h @3,1 -i 1j @8,4 19 1k @f,2 1 @7,2 @5,2 j \
@2,1 8 1k @i,2 -j @b,2 @5,2 @b,2 9 18 @2u,3 -1e @1e,2 @5,2 -c @5,2 19 w -y3spk 8 -y3swp v @5,2 -d @5,2 r 18 1a 1h 1l @u,1 -3l @w,2 @5,2 @1c,3 1h 1m @1x,2 \
@b,2 @5,2 i @5,2 1a 1k @i,2 @1z,3 @n,4 9 1k @i,2 @1z,3 @n,5 18 1a @1j,2 -1d @1z,3 @5,1 -c @1o,2 @b,3 7 @1z,4 @b,3 p j 9 q 17 u @7h,1 -9u @8i,2 @5,2 y \
@9f,3 @7e,3 -a @a0,5 @7d,2 @b,3 5 @7u,7 q 17 v @s,1 -3g @2,1 i @5,2 x @8i,1 i 17 v @8i,a @b,3 4 @8d,2 @9h,4 v 9 q 18 u @t,1 -2k @v,2 @5,2 @ah,4 @v,3 -9 \
@10,7 @9d,3 @9i,2 v @5,2 -e -zwefq v q 18 v @s,1 -3k @u,2 @5,2 @z,4 @j,3 -8 @o,4 @1o,3 @6,3 5 @u,2 @b,3 @5,2 j 9 r 17 u @ah,a u 1g @56,2 1n @7x,4 1g 1o \
@69,4 @5,2 @5m,3 17 @7g,3 @5m,2 @9f,6 @gx,5 @5x,3 @9f,3 r 17 v @1f,2 -3i 1p @19,4 1f 1q @9,1 @19,2 a 1q @3,1 h @b,2 v 1g @i,2 0 @7,2 @5,2 @1l,3 1g @i,2 \
@1w,3 @5,2 @1w,4 @h7,3 @7i,4 @b0,4 @7d,3 @hi,2 @1w,4 @7i,1 u 9 r 18 u 1h @34,2 -2j @39,4 @12,3 1h @39,a u 1k @i,2 @9i,3 @n,5 1k @n,a 18 @1k,3 -1c @1k,2 \
@97,5 @6,3 @9i,5 @bh,2 w r 18 v 1h @37,2 -3n @3c,7 1h @3c,9 a v 1k @3z,6 -zwemv i @2,1 9 1k @n,3 @6,2 1q @3,1 j @5,2 18 @1j,3 @1z,2 @d5,6 @6,3 @1z,8 l g \
a m h @1k1,3 -lq @13y,2 @zl,2 @143,2 1l c @6,2 2 @11i,2 @11n,4 1n h c @1ii,3 @12s,3 @z1,1 1c @11k,3 16 @12j,3 1c c n 15 @a,1 -19 @yy,1 1c @12v,2 a @133,3 \
15 @9,1 -21 @b,4 @zi,2 1d m h e @1d,2 -7z @1d,1 1o @1i,4 1o e @114,2 -4 @6,1 1p @135,4 1q h e n 16 @1c,1 -1t @2,1 1a @1o,2 b @1w,3 @b,2 -1y @1c,1 @b,3 c \
@b,2 e @1o,3 -1c @1o,3 @1m,1 c @1o,2 @b,3 @13v,2 @b,3 d @b,2 a m j c @1k,2 -6m @1k,1 1n @1p,3 17 @1v,1 1q @8,1 1b c o -13hlhs -1a @137,5 @8,2 -28 @8,2 1s \
-13hlox 1d j c @134,3 -38 @134,3 @1m,5 @b,2 -24 @12s,1 1c @b,2 @1m,2 1e c n 18 @a,1 -1b @2,1 1d @134,2 e @134,2 @b,3 -29 @13f,3 @9,1 @b,3 m j @3x,3 -8i \
17 @1m,1 1t @2,1 1c @1u,3 @8,2 1u @8,2 e @9,2 -1h @23,2 1v @23,1 @h,3 -2b 18 @6,1 1w @2b,3 e @20,3 -37 @1o,2 @20,3 @1d,1 @15q,3 @9,1 -25 @2b,4 f @b,1 1d \
e @20,3 -1d @2b,3 @a,1 @c,2 @2b,5 -13hlw2 @2b,3 g @y,2 g a p h c @10d,3 -az @10d,4 7 10 @10d,4 @e,3 -2g @j9,1 @e,2 11 @f,2 @c,2 @5,2 w @tq,2 i @kd,2 c \
@10g,4 10 @10h,2 @ku,2 15 @10,2 -a @is,2 @j,3 10 @js,4 @kr,7 15 11 @v3,2 @kr,2 @5,2 w @5,2 @b,2 @kr,7 -b @ux,2 @b,3 3 @b,6 u h c r 16 10 1r -uik9j -51 \
@2,1 p @5,2 @1gs,3 10 @10n,2 7 @10s,8 @1nh,3 @10s,2 @10h,6 10 @y5,3 @14v,7 r 16 11 1r @t,1 -3a @10,2 @5,2 @10,3 11 @1b,9 q @n,2 @1b,6 @1je,4 11 @6,2 4 \
@k5,4 @zr,3 c r 15 10 @10n,2 -2i @10s,7 10 @10s,4 @17i,3 -8 1s @kb,4 @q,2 @l9,7 @2f,3 @2q,4 @b,7 r 15 11 @19,2 -3e @1e,5 1t @6,2 @h4,2 11 1b 1u @5,1 -2 \
@1a,2 @5,2 @lf,2 a 1b 1t @4,1 -h @b,2 @5,2 @lq,3 15 @2u,3 -1c @1f,6 u @b,3 5 @b,3 @h4,1 @b,3 p h e q 16 @6n,1 -9g 13 @8a,2 @6s,2 16 @1qk,2 -a @1q3,2 13 \
@6h,2 v @sn,4 @6m,3 @q,3 -3a z @3,1 1c @2,1 j 16 z @8v,2 @t8,5 @5,3 z @6,2 2 @7o,2 @7y,4 t e q 15 @1l,2 -2m @1l,2 @5,2 w @se,2 @b,2 @s9,7 @8i,3 @b,3 \
@8i,8 q 15 @1u,2 -3e @u,2 @s7,2 @sb,2 j 15 @1o,3 @z,7 u @1z,5 @s9,3 @ag,2 v h e r 16 13 @81,2 -51 @81,2 @5,2 @9h,3 13 @86,4 p @5,2 @b,3 @n,2 @4q,2 -12 \
@17m,6 t @b,3 @86,5 @9h,5 z @16,2 -3b @1b,7 z @1b,3 1v @7,2 @6l,2 1e 1w @6,1 -g @6,2 1w @3,1 g @6l,2 16 @1rt,3 -1b @1k,7 @b,3 @1k,7 u e r 15 13 @87,2 -2n \
1x @x,1 @87,3 1c 1y @7v,3 a @5,2 @1a,2 a 13 1b @i,2 -3 @7,2 @5,2 @87,3 1b @n,7 @8i,4 @36,3 @1x,2 @1m,6 13 @8d,2 4 @rw,4 @tl,2 v r 15 z 1c 1v @u,1 -3h \
@11,2 @5,2 @1o,3 1c @34,2 @39,2 9 @5,2 @1c,3 z 1b @i,2 @1z,3 @5,2 @1z,4 @n,9 a 15 z @rl,3 @v9,4 -a @1t,2 @b,3 @1z,2 @132,6 a p j c q 17 @i4,2 -83 @8v,2 \
@1ak,2 @124,4 @i1,3 @114,8 @ic,5 @10g,6 q 17 11 @s,1 -3h @10z,2 @5,2 @z,4 @i1,3 @114,2 @z,5 v @b,2 @u,1 @9u,2 @8v,4 @114,2 c q 18 @1u,2 -2n @10,2 @5,2 \
@9x,2 i @b,2 @124,3 @11t,7 @b,3 4 @6,1 w @133,4 x q 18 @1u,2 -3n @u,2 11 -11p05w y @2,1 i @b,2 @j,2 -7 @o,6 w @b,3 @z,7 w j c r 17 10 1f 1z @4x,1 -55 \
@54,2 @5,2 @54,3 1f @hh,2 @xn,3 @5,2 @xy,3 10 1g @i,2 -1 @n,4 @11m,4 @i,2 @gj,3 @n,5 17 10 @62,7 @11b,3 @b,3 6 @zx,7 r 17 11 1f @hq,2 -3j @hv,7 1f @hq,2 \
@13l,3 @hv,5 11 1g @i,2 @1z,2 a @n,5 1g @n,4 @ii,3 @1z,4 11 @1j,2 -1b @9p,6 @ii,3 @6,1 5 @zh,2 @1z,5 c r 18 10 1h @37,2 -2o @18,2 @3c,5 1h @3z,6 @11a,4 \
10 1k 1z @5,1 0 @7,2 @5,2 @11b,3 1k @i,2 @11m,3 @n,4 a 18 @3z,4 @9q,6 w @b,3 @20,4 -zweu0 @13l,5 11 1h @37,2 -3p @w,2 1u @1o,4 1h 1t @1c,4 @5,2 @1c,3 11 \
1k @i,2 -1 @7,2 @b,2 1k @f,2 -9 @k,2 @26,2 18 @3i,3 -12 @1i,7 11 @6,2 5 -zwf15 x @5,2 -e @5,2 p j e q 17 13 @8t,1 -a5 @8v,2 @5,2 @au,4 13 @8v,3 @1m4,4 \
@aj,3 @b,3 3 @a5,6 w q 17 @am,2 -3j @ko,4 x @9u,2 17 z @9u,4 @bi,6 @b,3 2 @9u,4 @z,3 e q 18 @1u,2 -2r @v,2 13 @au,5 @1o,3 -6 @aj,7 @1z,5 x 1d -11p0d1 \
@bt,5 z @s,1 -3p @u,2 @5,2 @z,4 @1o,3 -5 @z,3 @o,1 @1o,3 z @6,2 2 -11p0k6 @z,4 @5,2 j e r 17 13 1f @j2,2 -56 @j7,7 1f @j7,a 13 1g @i,2 @bt,3 1x @6i,4 1g \
@n,3 @6,2 1y @b,4 17 @jj,3 @9u,2 @7u,6 @ju,5 @b,6 r 17 z 1f @j2,2 -3m @j7,5 @11,2 1f @j2,2 @1z,3 1w @9,1 @b,2 a z 1g 1v @5,1 -2 @i,2 @5,2 @1z,4 @i,2 \
@1z,2 @n,6 17 @jj,3 @1z,5 @li,3 z @7v,2 @1z,2 @8b,5 x e r 18 13 1h @37,2 -2s @18,2 @3c,4 a 1h @37,2 @9u,3 @a,2 13 1k @6,3 r @5,2 -8 @5,2 @w,2 @15,2 -11 \
@15,2 @1a,3 @9a,1 @3k,3 @9l,9 r 18 z 1h @2s,2 -3r @19,4 1h @13,4 z @1e,4 s @5,2 -9 -11p0rb s 18 @2o,3 -11 @13,4 @1e,2 x @2z,4 @1e,6 y 1 2 20 4 21 6 b \
-uqx3f -14p -wi4nf 1a 7 -wgqh9 2h b -umq6n 2a -wfcb3 24 6 b -usbnv -75 22 -wjj7v 13 -wkxsb j 7 b -upix9 2h -wi51p 1v b -uo4r3 x 22 @l,1 25 -wgqvj z 21 6 \
8 23 d -wi4ne -8i -wgqa3 2b @5,2 -1t -wi4uj 2g 23 @3nn,2 -1e -y9cej 2l d -yaqru -22 @5,1 2r 7 8 @1l,1 4 -y9clp 23 8 23 @11,1 v @2,1 x 23 f -y6jv2 1b \
-y6k27 1m @5,2 -o @5,2 6 8 22 d -wjj7u -bl @16,1 2i d -wkxsa -1x -wjjez 2r 22 d -yc5ca -1q -yaqyz 2v @5,2 -2a @5,1 33 7 8 @2c,1 4 -yar65 24 8 22 @2a,1 16 \
f -wgqvi y -wgr2n 1l 22 f -y7yfi -b -y7ymn 1o f -y9czy -q @5,1 1p 4 @3f,3 -utq8b -fc 25 @3d,1 1j -wmccr r 7 b -uqxhp 2r -wjjm5 1y b -uqxvz 10 @3d,2 28 \
-wi5fz z 6 b -uv4sr -9v 26 @l,1 1o -wnqx7 s 7 b -utqml 35 -wky6l 1y b -uscgf 14 26 -wjk0f 28 @2,1 10 24 6 8 25 @2m,2 -a2 -wkxzf 2w d -wmccq -27 @5,1 33 \
25 d -ydjwq -25 -yc5jf 37 @5,2 -2d -ydk3v 39 7 8 @1o,1 6 -yc5ql 24 8 25 f -wi5fy 19 @2p,1 1n @5,2 -n -wi5n3 1o 25 @2p,2 -f -y9d73 1p f -yarke -q @5,1 1q \
6 8 26 @1c,2 -cq -wmcjv 36 d -wnqx6 -2b @5,1 38 26 d -yeyh6 -28 @1c,1 3a @5,2 -2h -yeyob 3e 7 8 @2i,1 9 -ydkb1 24 8 26 f -wjk0e 1d @1c,2 -wkykv -o 26 \
@19,2 18 -yarrj 1r f -yc64u -r @5,1 1s 20 g 21 6 h 23 d -101ybu -fg @3mb,1 2z d -103cwa -2d -101yiz 32 23 d -11ukga -1s -11t62z 35 @5,2 -2f @5,2 7 h 23 \
-zz5l9 a -100k5p t 23 -11rrpp 1f -11t6a5 t h 23 @3me,2 6 -zxrm7 1p f -zz5zi -s -zz66n 1q 23 f -11qdji -a @3ky,1 1r @5,2 -u -11qdqn 1r 6 h 22 @1i,2 -cy \
@1i,2 d -104rgq -2f -103d3f 38 22 d -11vz0q -1y -11uknf 3a @5,2 -2l @5,1 3c 7 h 22 -101yq5 g @2,1 v 22 @1l,1 1c -11ukul x h 22 @1i,2 a @1i,2 f -100kjy -s \
-100kr3 1r 22 f -11rs3y -d @1i,1 1s @5,2 -u -11rsb3 1t 21 6 j 23 @3mb,2 -ca @3mb,1 3b d -13n6kq -2n -13ls7f 3e 23 d -15ee4q -1z -15czrf 3g @5,2 -2r @5,1 \
3h 7 j 23 @3me,2 g -13izgt 1p k -13kdu4 -x @5,1 1q 23 k -15ble4 -6 @3me,1 1s @5,2 -10 -15bll9 1s j 23 @3me,2 -1h @3m3,1 1s f -13izny @3o4,2 1u 23 @3me,2 \
-9 -15a7f3 1t @5,2 -y @5,1 1w 6 j 22 @1u,2 -dz @1u,2 d -13ol56 -2p -13n6rv 3g 22 d -15fsp6 -22 -15eebv 3j @5,2 -2u @5,1 3l 7 j 22 @1u,2 k -13ke19 1u k \
-13lsek -y @5,2 22 k -15czyk -f @1u,1 1w @5,2 -10 -15d05p 1w j 22 @1u,2 -1g -13izv3 1u f -13ke8e -w @5,1 1v 22 f -15blse -d @1u,2 @5,2 -z -15blzj 1x g 24 \
6 h 25 @5j,2 -id @5j,1 3c d -106616 -2j -104rnv 3e 25 d -11xdl6 -2b -11vz7v 3j @5,2 -2p @5,1 3k 7 h 25 -103dal h @2,1 y 25 @5m,1 1a -11vzf1 y h 25 f \
-101z4e d @5j,2 @5,2 -t -101zbj 1s 25 f -11t6oe -f @5j,1 1u @5,2 -v -11t6vj 1u 6 h 26 @1i,2 -ds -10668b 3i d -107klm -2n @5,1 3j 26 d -11ys5m -2f -11xdsb \
3l @5,2 -2r -11yscr 3o 7 h 26 -104rv1 k @2,1 z 26 @1l,1 18 -11xdzh y h 26 f -103dou g @1i,2 @5,2 -s -103dvz 1t 26 f -11ul8u -i @1i,1 1v @5,2 -w -11ulfz \
1w 24 6 j 25 @57,2 -dh @57,1 3m d -13pzpm -2t -13olcb 3p 25 d -15h79m -2g -15fswb 3q @5,2 -2y @5,1 3u 7 j 25 @57,2 n -13lslp 1v -13n6z1 -y 25 k -15eej0 \
1e @54,1 1x -15eej1 -11 j 25 @51,2 k -13kefj 1v f -13lssu -x @5,1 1w 25 f -15d0cu -f @51,2 @5,2 -z -15d0jz 1y 6 j 26 @1o,2 -eq @1o,1 3r d -13rea2 -2w \
-13pzwr 3s 26 d -15ilu2 -2m -15h7gr 3v @5,2 -30 @5,1 3w 7 j 26 -13oljh r @2,1 x 26 -15ft3h 1c @2,1 y j 26 @1i,2 m -13lszz 1x f -13n7da -y @5,1 1y 26 f \
-15eexa -j @1i,1 1z @5,2 -10",
  "-15ef4f 20 2 20 l 4 21 m b 23 -ulc0h -lr @2,1 z 23 @3jq,2 1a @3jq,2 o -wdy4w -j @5,1 1j b 23 n -ujxua -1w @3kv,3 @5,1 -g -ujy1f 1g 23 @33r,2 -2 @3tt,2 \
n -wcjyq @3l6,2 1j m b 22 -umqkx -5v -uo55d 11 22 @10,2 19 -wdyc1 1j o -wfcpc -k @5,1 1l b 22 n -ulceq -1u -ulclv 1h n -umqz6 -g @5,1 1i 22 @10,2 -6 \
-wck5v 1k n -wdyj6 -i @5,2 21 m 8 23 @11,2 -5c @21,1 1k @5,2 -l @11,2 23 @3lw,2 -6 -y55w1 1m o -y6k9c -o @5,1 1o 8 23 @11,2 -1v @36u,2 @5,2 -k t @12,1 1l \
@2,1 1a 23 @236,2 -1d s @236,3 1a n s @9,1 -1v -y5636 19 @b,2 d @b,2 m 8 22 @2j,2 -7m @1i,1 1m @5,2 -m -wfcwh 1n 22 @1i,2 -9 -y6kgh 1o o -y7yts -p @5,1 1p \
8 22 @2j,2 -1u @1i,2 1m @2,1 19 @8,2 -1t t -wdyqb 1m @2,1 19 22 n s @1g,1 -1e @1i,3 -y56ab d @2,1 1b n s -y6knm -1w @2,1 @b,3 e @2,1 1a 4 21 p b 23 @33u,2 \
-aj @3m5,3 -ujy8k -d y -srcba @3w7,2 1a @e,3 -18 @3me,5 q x @i,1 -1p @3gy,2 @b,2 @1yb,2 1a b 23 r y -spy53 -3j @2,1 1b @3mk,2 3 @3ms,3 @b,2 -1n -uik9j \
@b,3 4 27 @c,2 @2,1 k 23 r @2yd,2 -1s @3mn,3 28 @g,2 @d,2 28 -uikgp t @1ve,2 k @2y6,3 @k,2 -30 27 @10,2 @3gm,2 x 27 @348,3 l 27 @l,2 s @2y2,4 -7 @1w4,2 p \
b 22 @2x,2 -8j @2x,2 1g -ujyfq 1a q -ulct0 -1m y -ssqvq @8,3 22 @2x,3 -1c @2x,3 @a,1 @3j4,2 @38,3 @l,1 -1q -wckd0 @b,3 9 29 @39,2 -wckk6 k b 22 r y -srcpj \
-42 @1y,1 1a y 2a @2j,1 5 -srcwp l 2a @21,1 r @23,2 r y -ssr9z -28 29 @2i,2 -ujytz k y 29 @i,1 -e @k,2 29 @2d,2 q @2i,4 -6 @5,2 22 r x 2a @p,1 -2m @37,2 \
@5,2 r 2b @6,2 @3i3,2 x 2a @n,2 -12 @s,7 @b,3 1 @3l,7 r x 29 @1p,1 -32 @2,1 l 29 2b @4,1 r @10,2 @5,2 -4 @15,3 @1x,3 @15,2 @21p,3 @u,3 @b,3 0 @20p,4 @b,3 \
21 p 8 23 @3o5,3 -7w @3og,3 @25i,2 28 @3o6,2 @1x9,2 @e,3 -2b @e,3 27 @3nt,4 @5,2 @3of,2 k 23 @3sd,4 @1xf,2 s @u,2 @i,3 @5,2 @1ml,3 j @30n,3 s @i,1 -37 27 \
@3ow,2 @1y0,2 s @10,2 -9 @1y2,2 @i,3 27 @o,2 0 @1xx,4 @1oi,2 t 8 23 r t 28 @4e,1 -4y @4g,2 28 2c @3ol,2 @1ug,2 @5,2 @3mn,2 o t 28 @3nn,7 @39,3 @b,3 2 \
@3mn,7 r t @8y,2 -34 2d @377,2 @12,2 27 2c @4,1 4 @18,3 @3nv,4 t @97,3 @3nk,5 @18,2 r @b,3 @18,4 @3nk,2 @25h,2 23 r s 28 @3or,2 -2n @w,2 @3ow,5 28 @3ow,4 \
@3q7,3 @b,3 @29,3 @w,1 @1c,2 @267,5 @2v,3 @6,1 2 @26i,6 t r s 27 @16,2 -39 @1b,7 27 @1b,8 2e @1yh,4 s 27 @24r,7 @3pz,3 @b,3 @1e,5 @b,2 t p 8 22 q t @be,1 \
-93 @2,1 1b t 2a @5y,1 9 @6y,2 @5,2 r @63,2 k @6l,3 @k,2 -35 29 @l,2 @2,1 j t @c1,2 -a @c1,2 29 1d -wckk5 s @24q,3 @5,1 -9 -wckra t 22 q s 2a @78,1 -2q \
@7a,2 @5,2 @7k,2 j s 2a @72,3 @25f,4 @77,3 @b,3 @7i,8 q s 29 @s,1 -39 -y56hg k @5,2 s @5,1 j s 29 @1vk,4 @o,6 @b,3 -1 @1vv,4 @2ec,3 8 22 r t 2a 2d @49,1 \
-4y @4b,2 @5,2 @bw,3 2a @7f,b @dc,5 @bw,6 2a @6,2 1 @236,4 @4p,3 r t 29 @16,2 -36 @16,2 @1b,5 29 @1b,7 -4 2f @c,2 @2,1 a t 29 @249,7 -7 @5,2 @b,3 @1e,2 \
@63,6 22 r s 2a @7d,2 -2r @7i,5 2g @6,2 @14,2 2a 12 2h @a,2 @7e,2 2h @3,1 f @5,2 12 2g @4,1 -f @6,2 @5,2 @b,3 @2u,4 @243,5 @1g,3 @35,5 @98,5 u r s 29 14 \
2i @27l,3 b 2i @z,1 e @11,2 14 2f @4,1 -e @6,2 @5,2 @1c,3 29 12 @i,2 -6 @7,2 @5,2 @1z,4 @i,2 @1z,2 b @5,2 @y,2 b @3f,4 @1z,8 29 @1kf,2 @1z,2 @1wd,3 -9 \
@1wd,2 l 4 24 m b 25 o -uo55c -kb -uo5ch 1j o -upjps -i @5,1 1k 25 @r7,2 -c @r7,1 1m o -wgr9s -l -wgrgx 1n b 25 @tv,2 -1v -umr6b 1j n -uo5jm -g @5,1 @n,2 \
n -wfd3m -9 x @7,1 1l @r4,2 @8,2 -1r @8,3 -wfdar 19 m b 26 @1c,2 -7a -upjwx 1l o -uqya8 -j @5,1 1m 26 o -wi5u8 -f @1c,2 @5,2 -l -wi61d 1o b 26 @1c,2 -1t \
-uo5qr 1k n -upk42 -g @5,1 1l 26 n -wgro2 -c x @7,1 1m @19,2 @8,2 -1r x -upkb7 1n -wgrv7 18 24 m 8 25 @2j,2 -70 @tv,2 @5,2 -m @1c,1 1o 25 @tv,2 -c -y7z0x \
1p o -y9de8 -p @5,1 1r 8 @2o,3 @ts,5 1a @8,2 -1u t @1d,1 1o @1f,2 25 @tp,3 -1i @tp,3 -y6kur f @2,1 @u0,3 -y7z82 -1x @2,1 @b,3 g @b,2 m 8 @30,3 -7s @1o,1 \
1p @5,2 -n @30,1 1q 26 @1o,2 -g -y9dld 1r o -yaryo -p @5,1 1s 8 @30,3 -1s @1l,5 n -wi68i -1u t @2y,1 1p @2,1 19 26 @1i,3 -1k @1i,3 -y7zf7 h @2,1 @xm,3 \
-y9dsi -1x @2,1 @b,3 i @b,2 4 24 p b 25 q y -su590 -ak @s1,1 19 y -su5g6 8 -uld06 1a q y -svjtg -1m -umrdg 18 @b,2 a @b,1 19 25 @sm,3 -1e -wdyxg 1a x 2j \
@b,1 9 @2,1 k 2j @gm,1 r @go,2 q x @r,1 -2a @h,3 2k @f,1 @u,2 l 2k @f,1 p -wdz4m l b 25 r y 2j @sq,1 -42 @2,1 k 2j @qq,1 q @r1,2 y 2j w -srcwo -e -srd3t q \
w -ssrh4 -5 @5,1 r 2j @eu,2 -1 @nh,3 -ujz14 @s6,2 s r y 2k @x,1 -30 -su5uf l 2k -uldef q 2l @6,2 @5,1 n y 2k @x,2 -11 -ssro9 r @12,3 @5,2 2k @x,2 -1 \
-ujz89 @12,4 @5,1 s 25 r x 2j 2m @1w,1 -2r @2,1 o @5,2 -3 @5,2 2j @sz,2 3 @t4,3 @1a,1 -4 -wckyf o x 2j @w,2 -11 @gx,3 @5,1 -7 @11,2 2j @bz,2 0 @fu,7 r x \
2k 2m @v,1 -33 @27,2 @5,2 -2 @5,2 2k @16,2 3 @16,2 @5,2 -3 @1b,3 @2c,3 -10 @16,2 @1b,5 2k @16,2 -1 @df,3 -wcl5k @1b,3 p b 26 @63,3 -8q @63,3 -svk0m a \
-umrkm 19 q y -swydw -1m -uo5xw @b,3 b 2n @c,1 1a @2,1 l 26 q x @d,1 -22 -wfdhw 19 x 2o @b,1 b @d,2 2o @5y,1 q @2,1 k @h,3 -2a @h,3 @u,2 c -uo652 l 2n 1d \
-wdz4l p -wdzbq u -wfdp2 -8 b 26 r y 2o @5d,1 -42 @5f,2 2o @5j,2 p @37,2 @5,2 @3c,2 o y 2o @5o,4 s w -su61k -6 @5,2 2o w -uldlk -2 @3c,3 @5,1 -7 -uldsp s \
r y 2n -svkev -30 @2,1 l 2n 2l @4,1 p -umryv n @5,2 -1 @5,2 y 2n @10,2 -10 -su68p @15,4 @5,2 2n @10,2 -3 @10,1 t @15,4 t 26 r x 2o @5d,2 -2v @21,2 @5,2 -3 \
@11,1 o 2o @5d,2 2 @5i,3 @9,1 -2 -wdziv n x @26,3 -z @26,6 t 2o @5d,2 -2 -wclcp @5i,4 @5,2 r x 2n 2m @v,1 -35 @27,2 @5,2 -2 @1b,2 2n @16,2 2 @16,1 @1b,7 \
@2c,3 -z @2c,3 -ums60 @1b,3 2n @1b,6 -wdzq0 @1b,3 24 p 8 25 q t @c2,1 -8f 2j @3,1 1b @2,1 k t @cj,2 -9 @sz,2 k @sz,2 2j @6,2 -2 @6,2 @ta,5 q t 2k @p,1 -36 \
@r,2 @5,2 r @w,3 2k @j,5 @6m,2 -8 @5,2 @b,2 @6,1 @z,4 @5,1 -9 @6x,2 25 q s 2j @t3,1 -2u @t5,2 @5,2 @ta,2 k s 2j @2ou,7 @sz,3 @b,3 -2 @2ou,3 -y56ol @2y0,2 \
v q s 2k @s,1 -3b -y6l1w k @5,2 s @5,2 s 2k @j,2 @z,4 @5,1 -9 -y56vq u @b,3 -2 @6,2 @5,2 -a @5,1 v 8 25 r t 2j @u9,4 o 2d @6b,1 @d1,2 p 2j 2c 2p @a,1 \
@c2,2 a @5,2 f @5,2 2c 2q @4,1 -e @6,2 @5,2 e @2,1 b t @dd,3 @ph,8 @do,5 @b,6 r t 2k @1i,2 -38 2r @7w,2 @y,2 @8,2 -e 2s @8,4 2k 2c @f,2 -7 @1i,2 @5,2 \
@1i,2 a 2c @i,2 -d @6,2 @5,2 @b,3 t @dv,3 -1a @dv,6 @b,3 @6,1 @e6,5 -8 @7d,1 u 25 r s 2j 14 2p @s5,1 -2v @s7,2 @5,2 @ta,4 2q @ta,4 @5,2 @sy,3 2j 12 @i,2 \
@ta,3 @5,2 @ta,4 @i,2 @ta,3 @5,2 @ta,4 2j @su,2 @20,2 @sz,6 @b,3 0 @2pn,4 @b,3 r s 2k 14 2r @u,1 -3c @17,2 @5,2 @11,3 14 2s @1z,4 @5,2 e -y572v b 2k 12 \
@i,2 -7 @i,2 @n,5 12 @i,2 -f @i,2 2s @3,1 @n,3 @hu,3 @1z,2 @1o,6 v @b,3 -1 @2ft,4 @2zn,2 v p 8 26 q t 2o @gx,1 -9c @2,1 k @5,2 q @5,2 t 2o @ad,3 @a2,2 \
@a7,5 @b,3 -3 @b,4 -a @5,1 v q t @r,1 -38 2n @3,1 1a -wgs2c k t 2n 1d -wfdp1 -7 @l,3 @5,1 -9 -wfdw6 u @b,3 -4 @r,2 @5,2 -a @b,1 v 26 q s 2o @a8,1 -2y \
@aa,2 @5,2 r @af,3 2o @9z,2 -7 @9z,2 1d -y6l91 @a4,3 @b,3 -3 @b,7 q s 2n @s,1 -3d -y7zmc l 2n @3,1 q @5,2 s 2n @j,2 -6 -y6lg6 @o,4 @5,2 @b,3 -4 @6,1 w \
@5,2 -b @5,2 8 26 r t 2o 2d 2t @8s,1 -4z @9h,2 @5,2 d @gc,1 b 2d 2u @4,1 -e @6,2 @5,2 e @2,1 a 2o 2c @i,2 -7 @7,2 2t @c,3 b 2c @n,4 a @n,4 b @ia,4 -1a \
@9h,2 @9m,4 @b,4 -1 @b,4 -9 @5,1 v r t 2n 2d 2v @u,1 -3a @w,2 @5,2 @1z,4 2w @1z,4 @5,2 @b,3 2n 2c @i,2 -8 @n,4 @2b,3 2c @i,2 -d @6,2 @5,2 @1z,4 @iy,3 -19 \
@1o,3 @iy,1 @bl,3 2n @6,2 -3 @1u,2 @5,2 -9 -wdzx5 v 26 r s 2o 14 2t @8s,1 -2z @2,1 a @5,2 @8z,3 14 2u @4,1 -e @b,2 @5,2 @b,3 2o 12 @i,2 -7 @7,2 @n,5 12 \
@i,2 @9x,3 @n,5 @oq,3 @9h,1 -19 @9m,7 @b,3 @9x,4 -y57a0 @b,2 w r s 2n 14 2v @u,1 -3f @w,2 @5,2 @11,2 a 14 2w @4,1 -d @6,2 @5,2 e -y6lnb b 2n 12 @i,2 @1z,2 \
a @5,2 f @5,2 12 @i,2 -e @i,2 2w @3,1 @n,3 @pk,3 @1j,1 @1z,4 @5,1 -9 -y57h5 w @b,3 -3 @6,2 @1z,3 @5,2 20 l g 21 m h 23 o -zxrtc -jp @40q,3 @5,1 -q -zxs0h \
1p 23 @3x4,2 -7 15 @3x4,3 1a @8,2 -24 @8,5 h 23 n 16 -zwdn6 -35 @2,1 1b @40w,2 @3yn,2 1b @b,3 -1z @b,3 @3yy,3 1c 23 @40w,3 -1e @3we,1 1b @40w,2 e @417,4 \
@9,1 -23 @3xa,2 @b,2 @3wy,2 1c m h 22 o -zz6ds -84 @20,1 1q @5,2 -r -zz6kx 1r 22 o -11qdxs -a @1x,2 @3z1,2 1a @8,2 @25,2 -11qe4x 1u @2,1 1a h 22 @1u,3 -33 \
-zxs7m 1a @1u,2 @1i,2 @43c,3 @9,1 -1z @b,4 f -zxser 1b 22 @1u,3 -1g @25,3 @3yh,3 1c @25,7 @b,3 1d 21 m j 23 @40f,2 -75 @40w,2 @40n,2 1b @414,5 @40n,2 1b \
@h,3 -1k @40w,2 1x @414,3 -15a7m8 -2c @8,2 1y @8,2 j 23 @40t,3 -35 @40t,3 @1e,4 @b,3 -26 @40h,1 1d @b,4 1e 23 n 18 @a,1 -1h @40t,5 -13hm37 @414,3 @9,1 \
@414,2 1d 18 @9,1 i @2,1 1e m j 22 @1u,2 -8o 17 @42q,3 1b o -13j028 @2b,2 @22,3 1a 22 @23,2 -1m -15a7td 1x @5,2 -z @5,1 1y j 22 @1u,3 -1q @17,1 @25,3 h \
@25,4 @9,1 @25,2 @b,3 @1i,3 22 @1u,3 -1j @1u,6 @25,4 -2a -15a80i @b,3 k @n,2 g 21 p h 23 q 16 28 -y3rx0 -az @3k4,2 @5,2 @4n9,2 j @b,2 @1ng,5 @ub,5 @b,3 1 \
@3sz,8 16 @1wt,2 -3c @u,2 27 -zwe1g @4m9,2 j @b,2 @3l3,7 @z,2 @1x1,4 @z,7 v 23 q 15 28 @t,1 -2q @39b,2 @5,2 @3tz,4 @1o,3 @wa,5 @p,3 @b,2 -zwe8l 1 @39m,7 q \
15 @1u,2 -3g @u,2 @5,2 @z,2 i @b,2 @3b9,4 @o,3 -b @o,2 @b,3 0 @3aa,7 h 23 r 16 28 @3ti,2 -52 2x @409,2 @1no,2 @8,2 -g 2y @q6,1 @1v3,3 28 1e 2x @5,1 -4 \
@7,2 @5,2 @3qn,3 1e @i,2 @3tw,3 @5,2 @sy,3 16 @1wt,3 @wg,5 @1x4,5 @gr,1 3 @3qb,5 @5,2 r 16 27 1r 2z @u,1 -3d @39h,2 @5,2 @1c,3 1r 2e @1c,4 @5,2 @b,3 27 1e \
@i,2 @1pv,3 @n,5 1e @n,a 16 @1xe,3 @1z,2 @1o,6 27 @6,2 2 @sy,4 @j1,3 23 r 15 28 1c @37,2 -2r @3c,7 1c @37,2 @3a5,3 @5,2 @b,3 28 1b @i,2 @3tz,3 @n,5 1b \
@n,7 @3a5,3 15 @3o,3 @3ly,5 @3tz,3 @3z,4 @3ag,6 w r 15 27 1c @37,2 @3nx,2 @3c,6 1c @3z,b 1b @i,2 -4 @1j,2 2z @3,1 g @5,2 1b 2e @4,1 -g @6,2 @5,2 @b,3 15 \
@3o,3 @wm,2 @3c4,6 @3z,5 @3nx,5 w p h 22 q 16 2a @8o,1 -9q @8v,2 @5,2 @au,4 @202,3 @164,8 @b,2 @8v,2 @3kf,4 @96,3 q 16 29 @s,1 -3d @u,2 @5,2 t @2,1 k @b,2 \
@z,4 @9u,4 @5,2 @b,2 @6,1 -1 @at,4 @z,3 22 q 15 @1u,2 -2u @1z,5 @3j5,1 j @b,2 @3k4,4 @p,6 @1z,4 @au,7 q 15 @1u,2 -3i @u,1 k 29 @3,1 @z,4 @1o,3 @3l3,5 \
@ch,2 w @1z,5 @3kf,3 @b,3 h 22 r 16 2a 1r @1z3,2 -52 @1z8,4 @a0,4 @1z3,2 @61,3 @5,2 @b,3 2a 1e @i,2 @1zv,5 @a0,4 @n,a 16 2a @3i5,7 @80,3 @b,3 1 @t1,7 r 16 \
29 1r @1z3,2 -3g @1z8,4 @1z,4 @1z8,4 @1zv,7 1e @i,2 @1z,3 @n,3 @7p,2 1e @i,2 @1z,2 b 2f @9,1 f @b,2 16 @1zk,3 @80,5 @1o,3 @b,3 @1z,5 @9z,3 22 r 15 2a 1c \
@37,2 @18l,2 9 2h @92,4 1c @237,3 @6,2 2g @1d,3 b 2a 1b @i,2 @a0,3 @n,5 1b @i,2 @a0,3 @5,2 @a0,4 @3o,3 @20,2 @9p,3 @a0,3 2a @3j0,2 @a0,4 @5,1 -c @3ku,2 r \
15 29 1c 2i @u,1 -3k @w,2 @5,2 @1z,4 @37,2 @1c,3 @5,2 @b,3 29 1b @i,2 @1z,3 @n,5 1b @n,5 @a,2 15 29 @1g,2 -z @1l,4 @3l,3 @b,3 1 @1r,2 @b,3 @5,2 21 p j 23 \
q 17 @lm,2 -8n @9y,2 28 @8x,1 w @8z,2 @b,2 @9y,7 @lg,3 @b,3 @3v2,8 q 17 27 @s,1 -3l @u,2 @5,2 @z,2 i @b,2 @3u2,6 @o,4 @b,2 @9t,1 @mq,2 @3ud,4 @3u2,2 23 q \
18 @1u,2 -2v @v,2 @5,2 @3v2,4 28 @k,2 @10,2 @3ur,5 y @b,3 1 @6,2 @5,2 -f @5,2 q 18 @1u,2 -3r @1z,4 x -13hmac j @b,2 @j,2 -4 @3vq,7 27 -11p0d2 1 @2,1 j j \
23 r 17 28 1f 2x @4r,1 -48 @3q1,2 @5,2 @it,3 1f 2y @3t9,4 @5,2 @b,3 28 1g @i,2 -3 @7,2 @n,5 1g @n,4 @3ra,3 17 @jd,3 @3s8,2 @7e,4 @5,2 28 @6,2 3 @3r5,7 r \
17 27 1f @iw,2 -3o @j1,7 1f @j1,4 9 @5,2 @1k,3 27 1g @1v,3 r @5,2 -7 @5,2 @z,2 @17,2 -10 @1c,7 @b,3 2 @b,6 y 23 r 18 28 @3to,2 -2x @3ti,2 @3tt,5 28 1k \
@3tm,1 8 @3to,2 @5,2 -8 @3tt,3 @2o,3 @1c,8 @2z,5 y @3tt,4 z r 18 27 @16,2 -3v @v,2 1h @10,4 27 @16,2 7 @1b,8 @2c,3 -z @10,6 y 27 w -11p0yg @2n,2 z @5,2 -e \
-11p15l y p j 22 q 17 2a @6z,1 -ah @j1,2 @5,2 v @a2,3 @jp,3 @83,5 @93,2 x @b,2 @6,1 -1 @83,4 @7f,3 q 17 @jv,2 -3n @u,2 @5,2 @z,2 k @b,2 @92,3 @83,4 @9r,2 \
y @b,3 @z,2 x @86,1 -e 22 q 18 @1r,2 -21 @8v,2 @2,1 x @8,2 @e,1 f @2,1 k @5,2 y -13hmhi j q 18 @f,1 -2u @2,1 1g 18 29 @c,1 g @h,2 @e,1 y j 22 r 17 2a 1f \
@g5,2 @4av,3 @6x,2 1f @6p,4 2a @6v,2 @4d,2 @70,4 @5,2 @q,2 @4d,4 @5o,6 @gc,4 @70,7 r 17 29 @16,2 -3q @2,1 q @5,2 -6 @10,1 q 29 1g @5o,3 r @5,2 @1b,4 @fg,3 \
-y @10,4 @hc,2 x @fr,5 y @5o,2 @1b,3 22 r 18 2a @6v,2 -31 @70,7 2a @70,5 @a,2 @k,2 @y,2 -7 @6m,5 @5,2 2a @6,2 1 @6s,1 @6x,5 @88,3 29 @13,2 -3x @18,4 @29,3 \
29 @17,3 l @h,2 @p,2 -6 @u,7 @b,3 0 @6,1 10 -11p0yh -f l g 24 m h 25 o -100ky8 -m4 -zz6kx 1s @5,2 -r -100l5d 1s 25 o -11rsi8 -d @1ca,2 1w @2,1 19 @8,2 -25 \
-11rspd 1v h 25 @1c4,3 -1r -zz6s2 1a 16 -zxser g @2,1 @1cf,3 @9,1 -20 @b,4 h -zz6z7 1b 25 n 15 -11qec2 -1j @2,1 @1cf,3 @18l,2 @1cf,3 @9,1 -23 @b,3 -11qej7 \
j @2,1 1c m h 26 o -101zio -8b @1x,1 1t @5,2 -r -101zpt 1u 26 o -11t72o -g @1u,2 @5,2 -u -11t79t 1w h 26 @1o,3 -1q -100lci 1a 16 @1m,1 i @1o,2 n 16 @9,1 \
-20 @b,4 j -100ljn 1b 26 n 15 -11rswi -1m @2,1 1a @1o,2 k @1o,2 @b,3 -24 @2,1 1b 15 -11rt3n k @2,1 1d 24 m j 25 @1bv,2 -7l -13j09d 1w o -13kemo -w @5,1 1x \
25 o -15bm6o -d @1bs,2 @5,2 -z -15bmdt 20 j 25 @1bm,3 @1bx,4 @1ax,1 j @1az,2 n 17 -13j0gi -27 @2,1 @b,3 @1ba,2 1d 25 n 18 @1bk,1 -1m @1bm,4 l -15a87n 1e n \
@8,1 -2c @8,2 20 @8,2 m j 26 @1r,2 -8w -13kett 1y o -13lt74 -x @5,1 1z 26 o -15d0r4 -h @1r,1 21 @5,2 -10 -15d0y9 21 j 26 @1l,3 -1o @1l,4 l -13j0nn 1d n \
-13kf0y -28 17 @6,1 1y @8,2 26 @1i,2 -1q @1f,1 21 n -15bmky -y @5,2 g 24 p h 25 q 16 2j @pm,1 -9m @po,2 @5,2 t -zxslw k @b,2 @4kq,7 @zm,2 w @b,3 -2 @b,7 q \
16 2k @s,1 -3g @u,2 @5,2 @z,4 2k @10l,9 w @b,3 -3 @pz,4 @b,3 25 q 15 2j @fp,1 -2z @gh,2 @5,2 @10m,4 @1o,3 @qo,5 @10b,3 @b,2 @gm,2 @hw,5 @hl,3 15 2k @rn,3 \
k @5,2 @z,2 k @b,2 @qn,7 -c @o,2 @b,3 -3 @hw,7 h 25 r 16 2j 1r @25f,2 -53 @25k,6 b 1r @25k,4 a 2q @yz,4 2j 1e 2p @5,1 -5 @7,2 @5,2 @zm,4 @i,2 @ol,2 b @n,5 \
16 @25w,3 @1ub,8 @267,5 @w1,6 r 16 2k 1r @25f,2 -3i @11,2 2r @11,4 1r 2s @4,1 @zl,2 b @5,2 @b,3 2k 1e @i,2 -6 @n,7 1e @n,a 16 @25w,3 @1z,2 @1o,3 @1z,3 2k \
@6,2 -1 @i9,4 @xp,3 25 r 15 2j 1c @37,2 -30 @12,2 @5,2 @11a,3 1c @3c,4 @3z,3 @3n,3 2j 1b @3y,3 r @5,2 @24,2 @6y,3 @jm,4 @z2,5 x @b,3 @1o,2 @pl,3 @jx,3 r \
15 2k 1c @2v,2 -3n @10b,4 1c @13,4 2k @19,2 6 @l6,2 1b @3,1 -5 @5,2 @q,2 @l0,7 @1e,3 @32,8 @1e,2 y p h 26 q 16 2o @9w,1 -a2 @2,1 l @5,2 s -zz76c k @b,2 1d \
-zxst1 @84,2 v @5,2 -b -zxt06 w @b,3 @a3,2 x @5,2 -c @b,2 q 16 2n @s,1 -3h @2,1 l @5,2 r @5,2 @b,2 @z,3 @j,2 @z,4 x @b,3 -4 @6,2 @z,4 x 26 q 15 2o @9w,1 \
-34 -11qeqc l 2o @3,1 t @2,1 k @b,2 @zr,7 @a3,3 2o @qm,1 -3 @2,1 l q 15 2n @m,1 -2p @o,2 @s,2 @8,2 @l,2 i @l,2 -11qexi -c 2n @l,1 t @5,1 l h 26 r 16 2o 1r \
2t @4l,1 -45 @6g,2 @5,2 @8l,4 2u @7y,4 @5,2 @b,3 2o 1e @i,2 @8l,3 @b,2 1e @f,2 @6u,2 @8,3 16 2o @6r,7 -a @5,2 @b,3 -2 @5o,7 r 16 2n 1r 2v @180,4 @5,2 f \
-zxt7b b 1r 2w @4,1 -f @6,2 @2,1 f 2n 1e @4,1 4 @2,1 p @5,2 -4 @2,1 @57,3 @14,2 -x @1k,7 @b,3 @1k,8 26 r 15 2o @84,2 -35 @7t,2 1c @3,1 -4 @5,2 2o @84,2 5 \
@89,8 @2l,3 @1c,2 @9c,6 2o @qv,2 @9n,4 @t9,3 z r 15 2n @16,2 -3q @1b,4 @10,3 2n @1b,7 @1m,3 @n,2 @16,2 -w @10,4 @99,3 2n @6,2 -3 @sh,4 -d @5,2 24 p j 25 q \
17 @ij,2 -98 @ij,2 @xw,1 v @8,2 @6t,2 g @zv,6 y 2j @6w,1 -2 @y7,2 q 17 @ia,2 -2r @o,1 k @q,3 2k @d,1 h @f,2 @5,2 w @yp,1 k 25 @z4,3 -25 @z4,3 2j @b,1 h \
@d,2 @z4,2 @e,3 -2c @e,3 @9,1 i @2,1 1i j 25 r 17 2j 1f @2z,1 -3o @vc,2 @5,2 @y1,2 r 2j @xw,2 @d1,2 @y1,7 @e4,3 @4s,5 @xq,3 2j @vn,3 @4s,5 @ws,3 17 2k \
@16,2 -3t @4c,2 @1b,5 2k @1a,3 l @h,2 @ws,3 @u,7 @b,3 -1 @4m,7 25 r 18 2j @t,1 -36 @v,2 2j -13hmvr y @2,1 l @b,2 @k,2 -5 @k,2 @xh,1 -e 2j @3,1 @5,2 m r 18 \
@1l,2 -30 @l,2 @2,1 z @8,2 @d,1 g @f,2 -13hn2x z p j 26 q 17 @42,1 -98 @2,1 1e 17 @cy,2 @45,2 l @2,1 w @e,3 -29 -13j0us 1f 17 2n @14a,2 @e,3 v 26 @4x,3 \
-1o -15a8es @4x,3 @e,2 1i q 18 @9,1 -2d @b,4 l -15a8ly 1i j 26 r 17 2o @58,5 @8o,2 2o @3,1 w @29,2 @e,2 @2u,5 @3j,5 2o @2g,1 -2 @2x,3 17 2n @o,1 -2w @2,1 \
m @q,1 w @8,2 @l,2 h @3k,3 -d 2n @3,1 x @n,2 26 r 18 @j,1 -2a @2,1 1j 18 @10,2 h @3g,1 @3i,3 @e,3 -2f @2,1 1k 18 @9,1 i @2,1 1l"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block036
