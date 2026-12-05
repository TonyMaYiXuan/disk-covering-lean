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

/-! Deterministic central-range partition subtree with 1307 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block027
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1109 / 1280), (5 / 16), (616071428571 / 1000000000000)], ![(723 / 800), (3 / 8), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4092, "1l 1 b w 2 40l3e3nt 6dp3394w 0 8qp 9vk 1 l 1s 2 3z1py8zf @9,2 har jr4 1 15 3k 0 yev 13i8 1 29 74 2 zkib2wt 1lf9rta8 0 1wn3 270g 1 4h e8 2 \
7vsdqpy9 cre66i9s 2 7xbr6kmn @3,1 1 4j e8 0 1x0d @f,2 2b 74 1 4l e8 1 4n e8 0 ys5 13i8 0 dvj fsw 0 1xqx 270g 2 1zwpc35t 36ujjmkg 2 1ldfbont 2jvmu3nk 2 \
80ei29zf @x,2 17 3k 1 2d 74 1 4p e8 1 4r e8 1 2f 74 1 4t e8 1 4v e8 0 ho1 jr4 0 713 7wg 0 1y47 270g 0 1yhh @3,2 zip @1f,2 1yur @1c,2 1mg6qdqh @19,2 \
82pk81zz @29,2 41qmgzo3 @30,1 2 85sb3rcr @1f,2 n 1s 1 19 3k 1 2h 74 1 4x e8 1 4z e8 1 2j 74 1 51 e8 1 53 e8 1 1b 3k 1 2l 74 1 55 e8 1 57 e8 1 2n 74 1 59 \
e8 1 5b e8 0 1 2 3 4 5 6 7 8 9 a b c -p4yf6 1km -p4ymb f @5,2 -7 @5,1 e @b,3 -6 @6,2 @b,4 f d -p4ytg -9 -p4z0l e 9 a @d,3 -r @i,7 @6,5 @5,3 @y,3 @t,5 8 9 \
f @1c,3 @u,5 @j,3 @b,3 @10,3 @1n,b @1c,4 -s @2g,7 e -p4yf7 -6 @2,1 8 @n,2 5 @n,2 7 g 9 a h @k,2 -1m @1i,7 @b,3 @1i,e a i @35,a @b,3 @35,c f g 9 f @1c,3 \
@2c,2 @1n,n @1c,4 @35,7 @1n,h 6 j 8 9 k b @3o,1 -1n @3q,2 @5,2 7 @3v,4 6 @1d,3 k @47,2 -s @c,2 @5,2 8 @4c,6 f 8 9 l @u,2 @i,3 @f,4 d @f,2 9 l @w,4 @1a,5 \
e @e,2 j g 9 k h @c,1 -1o @e,2 @5,2 @1t,7 f 9 k i @a,1 -t @c,2 @5,2 @1e,5 @h,3 g 9 l @u,2 @i,3 @1f,7 9 l @w,5 @e,7 5 6 m 7 8 n -p4z7q -3k -p4zev e @5,2 1 \
@5,1 f @b,3 @6,2 @b,3 2 @5,2 7 8 o -p4zm0 -x -ncdop e @5,2 2 @5,2 @b,3 2 -p4zt5 @b,4 @5,2 m 7 g @v,2 -1n @10,7 @b,3 @6,3 @1m,5 7 g @1b,3 @10,7 @b,3 1 \
@6,1 f @b,5 6 m j @2c,3 @1c,8 @b,3 @1c,5 @5,3 j @2n,4 @1c,7 @2n,5 @1c,3 @1h,3 m j @2c,3 -1p @27,2 @2c,5 @b,3 @6,3 @5,5 j @2n,a f @2n,6 -p4zm1 1 4 5 p 7 q \
9 a r @9d,2 -4n @cy,7 @b,3 @c9,f s @ek,a @b,3 @t,d q 9 f @1c,3 @el,8 @1n,f f 9 f @1c,3 @d2,5 @i,3 @1n,f f 7 t 9 a u c -p6czm -1o @k,3 @5,1 @k,3 @b,3 @v,4 \
@5,3 @d4,3 -8 @3b,4 v @d,2 -s -p6d6r @i,4 @5,2 @b,3 @6,2 e @5,2 -6 @5,2 @t,5 t 9 @1c,4 -t @1n,d -p6czn -7 @cb,6 @19,4 -t @1k,8 @l,2 @2,1 @ch,6 p j q 9 k \
r @c1,1 -1p @c3,2 @5,2 @d1,7 e 9 k s @et,4 @5,2 @dz,5 7 @5q,4 l @u,2 @d4,3 -qxkjn @d4,5 g 9 l s @a,1 -u @c,2 @e,7 j t 9 k u @26,1 -1p @28,2 u @h,1 7 @j,4 \
@1c,2 f 9 k @2p,2 -t @h,2 v @h,9 t 9 l @1e,3 g d -qxkxw f @f8,4 @b,7 -qxl51 f 5 p m 7 q @ar,2 -3l @c7,7 @b,3 @b7,8 7 q @ci,a @b,3 @f5,7 f m 7 t @v,2 -1o \
@1b,6 f @b,3 @gg,7 f 7 t @v,2 -y @di,7 @b,3 @f5,8 p m j @2c,3 @du,8 @b,3 @17,3 @du,6 @2c,3 @1c,8 q @dp,1 2 @2,1 g m j @26,3 -1a @u,7 @2h,5 @b,5 g j @2h,c \
@15,4 3 4 w 6 x 8 9 y @7h,1 -4q @2,1 @bz,3 @kz,4 @b,2 @7u,2 g @b,5 8 9 z @c,6 @6e,4 z @6e,5 @n,4 x g @10,3 -1p @d,7 9 y @o,6 @z,3 g @10,3 -t @n,8 @1b,4 h \
-qxkxx e 6 10 8 9 11 @9,1 -19 @m,2 -p4yth e 9 @5,1 -f @g,1 v 8 @6,2 -e @6,2 @b,5 10 g @7,2 -1c @c,7 @b,3 @n,5 -g @5,1 w w 6 m x @l7,3 -38 @58,7 8 -p4z7r \
2 @2,1 g x 8 @4p,1 -j @4r,2 @5,2 h @61,3 x g @g,1 -1b @i,2 @5,2 h @n,3 g @n,4 @5,2 @n,2 h 6 m 10 @16,2 -1a @j,2 @n,2 10 @d,1 -3 @2,1 y m 10 @a,2 -w @e,2 \
-qxlc7 i @e,5 4 w p x q @4p,3 -4g @4p,7 @50,7 @cd,4 q @60,6 @3b,1 @4x,4 -f @8,4 x t @u,3 -1b @cw,7 @15,9 @b,1 g t @4d,2 -v @4d,2 @4i,5 p 10 q @8,2 -1b \
@56,7 @b,3 @6,2 @o,3 @5,3 10 @10,3 -1d @10,7 @b,3 @n,5 @b,2 x w p m x q @3w,1 -3a @3y,2 @5,2 h @41,1 h x @bj,2 @50,3 @5,2 @50,3 m x t @i,1 -1c @i,1 g t \
@l,2 @n,3 @b1,2 @n,2 @67,3 p m 10 @d,1 -u @2,1 x @53,2 -2 -qxlqh @5h,3 @9,1 -w @b,3 @9,1 -1 @b,2 2 3 12 @162,4 13 a -ncdvv -8d @2,1 g 14 -ncea4 c -nceh9 \
e @b,3 -q @b,6 f 8 13 f @a,1 -r @c,4 d @n,3 @b,4 h @y,5 7 g @10,3 -1n @o,8 @b,2 -r -p500b @b,6 g 13 f @a,1 @c,2 @10,5 f @b,5 @n,6 6 j 8 13 k @1c,2 @e,2 \
-ncea5 d 13 k @6,1 -d @8,4 8 13 @6,1 -c @6,1 t @5,2 -d -p50el t j g @l,3 -1a @1i,2 @a,1 c @t,5 @8,2 d g @o,4 u @5,2 -e @5,1 v 5 6 15 7 8 -nceof -3c @2,1 \
g @5,2 h @5,2 7 8 -ncf2p -l @2,1 g @5,2 h @2,2 15 7 g @g,1 -1a @k,2 @5,2 @2,2 h 7 g @n,3 h @5,2 @2,2 h 6 15 j @16,2 -19 @l,3 i j @d,1 -5 @2,1 y 15 j @a,2 \
-u @x,2 -p50sv h @e,4 z 12 @x5,4 13 a @2g,1 -4c @4j,8 @b,2 @4j,4 -p50ek @4j,3 q @4v,7 @c,3 @56,4 -s @3r,4 7 t @x,3 @49,2 @l,3 e @6e,4 @w,7 -p50lp f t \
@x,5 g @x,1 @7m,3 @4j,2 @15,4 p j q @4t,2 -1a @4y,6 u @b,3 @59,5 @5,3 j @69,3 -1b @c,7 @b,3 @5r,3 @5w,6 p 15 7 q @45,1 -3e @47,2 @5,2 @5w,2 h 7 q @49,1 \
-m @54,2 @5,2 @5w,5 t @5w,4 t @4v,1 g @4x,2 7 t @5w,4 @5,2 @n,3 p 15 j @16,2 -1b @j,2 @2,1 @5w,5 z 15 j @x,2 -v @e,5 -p5175 -4 @2,1 y 3 12 @o5,4 @2g,2 \
-4d @3j,7 @b,3 @32,2 @2w,5 u x @94,3 -1c @c,7 @9f,5 @3j,6 @mw,3 @47,4 @d,6 @1b,8 -f @5,1 w 10 @10,3 -1e @7,2 @c,4 v @1b,5 @b,5 w w 6 15 x @30,1 -3g @2,1 \
y x @3e,1 -4 @3g,3 @b,2 -w @2,1 z @b,3 @3d,1 z 6 15 10 @a,1 -u @c,2 @3o,2 @8,3 3 @2,1 10 @8,1 -5 12 @ln,4 @1f,2 -3l @2i,7 @b,3 @6,2 @1v,6 x @71,3 -1d \
@n,7 @7c,5 @n,6 @kt,3 @4h,9 w @1b,8 -g @5,1 x 10 @10,3 @3t,7 w @1b,a x w p @3i,3 -3i @3i,3 @6v,3 @3t,6 10 @b,5 p 15 @7j,2 @6,1 w @5,2 3 @5,1 x 1 2 16 4 5 \
17 7 18 9 a 19 @14s,2 -ao @14x,7 @b,3 @16h,9 -p6ddw @17a,5 1a @17a,a @b,3 @t,7 f @t,2 -9 -p6dl1 f 18 9 @1c,4 -u @1n,8 @16k,5 @o,1 @177,5 1a @147,4 @5,2 8 \
@h,5 @15,2 7 1b 9 a 1c @1a3,3 @16,7 @b,3 @6,3 @5,5 @20,5 9 a 1d @18j,a 1d @1z,7 @n,2 1b 9 f 1c @b,1 -u @d,2 @5,2 @20,5 7 @15,3 @u,3 @h,2 9 @5,2 7 @h,7 17 \
j 18 9 k @3d,2 -1q @f,2 19 @178,5 @te,1 @17p,5 @3i,5 @g,2 @u3,5 18 @17b,b @b,a g j 1b 9 k @2g,2 @1k,3 @1h,4 @r,4 k @2h,2 @r,7 1b @13,3 -v @1e,i 5 17 m 7 \
18 @zv,2 -3n @100,7 @b,3 @158,8 7 18 @158,a @b,3 @17p,7 f m 7 1b n -p6ds6 @17o,4 @5,1 1 -p6dzb f @b,3 @1b,4 @5,1 2 @b,2 7 1b @1b,7 @10,3 @b,3 0 @6,1 \
@1ln,6 17 m j @2c,3 -1r @27,2 @2n,b @vq,1 1 j @29,3 -i @2k,6 g 18 @1mm,2 @x9,3 j 1b n -qxlc6 -1c @12,3 @5,1 @3e,3 1b @x,1 0 @xf,2 j 1b @xf,4 @5,2 g @wv,1 \
h 4 5 1e 7 1f 9 a 1g @95,2 -4t @95,1 g @9a,5 1g @5z,1 -8 @8s,8 a 1h @9x,5 -p7rk3 -7 1h @8v,2 @5,1 9 @9u,5 1f 9 @x,3 @9u,3 @5,2 @bu,7 g 9 f @u,2 -u @u,1 8 \
@2,2 @e,2 f @e,2 7 1i 9 a 1j @c,1 -1q @e,2 @5,2 @j,5 @1z,5 1k @a,1 -t @c,2 @5,2 @1w,4 -p7ryc @1e,3 1i 9 @2b,2 -v @2,1 g @1c,4 f @b,3 @1p,2 g @n,2 g @b,2 \
1e j 1f @9g,3 -1t @8t,4 g @9r,4 @p,2 -qyz43 @94,6 1f @9g,3 -w @1ar,3 @9o,4 @162,4 g j 1i @u,3 -1c @u,1 h @u,5 @b,3 -v @15,4 @1g,2 @2h,3 @9,1 -w @14r,3 \
@5,1 @14r,3 5 1e m 7 1f @8t,2 -39 @8t,2 @8y,5 @b,3 0 @6,1 g @9k,4 g 7 1f o -p6e6g -z @8y,3 @5,1 @80,3 1f @99,6 @b,4 m 7 1i @v,2 -1r @10,7 @b,3 @1b,9 1i \
@1b,3 -p6edl @10,4 @5,2 @b,3 0 @6,2 -p6e6h 1 1e m j 1f @9a,2 -1d -qxljb f @5,2 2 @5,2 1f @ac,2 @9f,3 1f @9f,2 @9a,2 1f @3,2 @2,2 m j 1i @g,1 @17h,2 h \
@5,2 @1c5,2 h j 1i @g,1 @n,2 i @2,1 g 16 4 w 17 x 18 @1at,3 -4j @5c,4 @8,3 @1bm,5 18 @1ag,5 @5,4 w x 1b @l,3 -1c @t,5 @1ad,4 1b @6,4 x @b,5 17 10 @13,3 \
@1b1,2 @d,6 @1e,5 @1b1,6 10 @10,3 -1e @n,6 @1p,3 @1b,6 -h @5,1 y w 17 m x 18 @3d,1 -3b @1ay,3 g x @e7,2 -2 @dj,2 @41,3 x @dy,2 @1an,2 @1bf,4 @c,1 @1b0,3 \
17 @1b1,5 y @1b1,2 @c,2 z @b,3 -x @b,4 @1bc,2 z 4 w 1e x 1f @1u,2 -4m @2m,7 @b,3 @33,3 @b,5 x @9j,3 @3k,4 @9j,4 @b,3 @2s,2 @b,6 1e 10 @10,3 @3l,8 @b,3 \
@3g,3 9 -sq6o3 @5,3 10 @10,3 -1f @c,3 @1b,6 @i,4 @5,4 z w 1e m x @2z,1 -3d @31,2 @3o,4 z @b,3 @3c,3 @b,2 @3c,3 1e @3o,3 -y @2,1 z @m,2 @8,3 2 @8,3 -1 2 \
16 12 @v8,4 @175,3 -7n @18o,3 @175,4 @b,3 @174,3 @b,2 e @b,2 @n,2 @178,2 -t @178,4 @8,3 @1cc,5 7 1b @18l,9 @15,8 @189,2 @k,2 @13o,4 @12z,5 @rz,3 @10d,a \
@b,3 @17p,8 j @10,3 @10c,8 @b,3 @zv,3 @5,5 5 17 15 7 18 @yz,1 -3f @16n,2 @5,2 @1cm,3 7 18 @17p,4 @zc,1 h 15 7 1b @13g,3 h @5,2 @k,2 i 7 1b @g,1 -m @2,1 i \
@k,2 17 15 j @17r,3 y @17p,4 z @b,5 z @b,2 -3 @b,2 12 @nk,4 @3s,3 -4h @1c1,5 @8,2 @4l,4 e @h,2 @16d,4 @3c,5 7 1i @l,3 -1b @l,4 13 a -p6ekr -d @2,1 @11,2 \
f @h,2 @t,5 @b,1 @3t,3 @le,3 @13v,4 @46,6 @1h,5 @46,6 j @10,3 @5g,2 w 13 -qxm4r @n,3 @b,2 @6,1 @n,4 @5,3 @kk,3 15 7 1f @3c,1 -3h @4q,5 1f @3h,3 @4q,5 1i \
@4q,3 i @h,3 @48,4 @w,2 @49,2 @18w,3 @4k,4 10 @b,5 10 @4k,5 16 12 @i5,4 @2b,2 -4n @2y,7 @b,3 @2y,7 x x @7g,3 @17g,7 @b,4 @2y,8 @hw,3 @o,4 x @d,2 @18g,3 \
@b,2 @j,4 -qxm4t -f 10 @x,2 @9,1 -i @k,6 y 1b @f,1 -g @2,1 i w 17 @187,3 -2m @1bg,3 -4 @8,3 @1bo,4 -3 @h,2 @187,4 @5,4 y 12 @gw,4 @18,2 -3r @2a,7 @b,3 \
@6,3 @1o,5 x @5v,3 -1f @c,4 -f -qxmj1 @b,4 -g @6,1 y @5,5 @gw,3 @2b,1 -1g @2d,2 @5,2 i @2,2 10 1i @4,1 -i @8,4 w 1e @24,2 -25 @29,3 -qxmxb @29,3 @b,2 \
@6,4 @5,2 2 -qxnbl z"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block027
