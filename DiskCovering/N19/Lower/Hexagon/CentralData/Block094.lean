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

/-! Deterministic central-range partition subtree with 748 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block094
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 4), (3 / 4)], ![(723 / 800), (1 / 2), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨2394, "1e 1 3 8 2 a95loijf cre66i9s 0 21p 2gw 1 5 g 0 3wr 4xs 1 9 w 2 1zdbmqmh 2jvmu3nk 0 1iz 1z4 1 h 1s 2 4vck757f 6dp3394w 0 f33 jr4 0 fgd jr4 2 \
2ir0z9yh 36ujjmkg 1 j 1s 2 9trv9zrl @13,2 805 9vk 0 ftn @i,2 38l 3y8 1 b w 1 l 1s 1 17 3k 2 18zo4ob5 1lf9rta8 1 n 1s 1 19 3k 1 1b 3k 2 9nmdil23 @x,1 2 \
a62ust6n @10,2 ut zk 0 8df 9vk 0 8qp 9vk 2 algl7byh @f,2 57njpymh @1u,1 2 r w 1 7 g 1 d w 1 p 1s 1 1d 3k 1 1f 3k 1 r 1s 1 1h 3k 1 1j 3k 0 tzj 13i8 1 f w \
1 t 1s 1 1l 3k 1 1n 3k 1 v 1s 1 1p 3k 1 1r 3k 2 5646a3y3 @3c,2 1 2 3 4 5 6 7 8 9 -asgpg 1ft -8zvrv 1r 9 a @6,1 8 @2,1 1y @8,1 -6 @e,3 5 @6,1 1u 9 b @6,1 \
6 @2,1 21 -ashwb -5 c 7 8 -8zx5u -4d @2,1 22 @5,2 21 @2,1 24 7 -8zyjt -4m @2,1 47 6 7 d @16,3 -57 @16,2 @s,1 -4 @1e,5 1z e -ashw7 -3 -asihn x d @1c,3 -x \
@2,1 22 @k,3 @1k,4 23 @8,1 -2 c 7 d @1d,1 -4i @2,1 26 @5,2 21 -asjaa 29 7 d @1j,1 -4r @2,1 28 @2,1 24 5 6 f @2l,3 -5p @t,1 1y 9 g @6,1 4 @2,1 24 @8,1 -3 \
8 9 -cl2tw 5 @6,1 23 @5,2 1 @5,1 26 c f @14,1 -4o @2,1 4j f @11,1 -2p @2,1 4o 6 f d @x,3 -66 @2,1 26 @x,2 9 g @s,1 4 @2,1 @8,2 -1 d @10,4 29 9 h @6,1 0 \
@2,1 2c -cl40r 0 c f d @17,1 -4u @2,1 2c @2,1 2d @1b,2 -2q -asko9 4u 4 i 6 7 j @3v,3 -eu @2,1 20 @3v,2 -2 @3v,1 y 9 a k @a,1 -q @2,1 13 @5,2 y @18,1 14 \
@h,2 -15 @h,1 z j 9 b @a,1 -13 @2,1 24 @c,2 -1 @c,1 10 @b,3 -v @29,2 e -cl40n 0 @b,1 11 c 7 j @1u,1 -5o l -asja6 2a -asjvm y @8,2 14 @2,1 2e 7 j @25,1 \
-4x @2,1 2d @5,2 24 @2,1 2g 6 7 m 9 a n @13,1 -85 @1s,2 @5,2 @1x,2 16 e a @1m,1 -16 @2,1 25 @1d,1 -15 9 a o p -cl2tt -s -cl3f8 12 @5,2 4 @5,1 13 o @o,1 \
-5 @8,2 17 @8,1 14 e a @24,1 -2a @2,1 27 a @u,1 -16 @2,1 29 m 9 b @1c,2 -3i @1c,2 @2,1 11 @2o,2 1 -cl4m3 13 9 b @10,2 -y @2,1 17 @5,2 11 @2,1 19 @h,2 -16 \
@h,1 15 c 7 m @33,2 -5y @33,1 z @5,2 1g @5,1 11 m @36,1 13 l -cl5em 2j @8,1 14 7 m @5e,1 -68 q -asko5 2i -asl9l z @8,2 17 @2,1 2n i 6 f j @6s,3 -9d @2,1 \
28 @6e,2 @8,3 3 @2,1 2a @23,4 15 j @6y,3 -18 @2,1 2d @k,1 2 @8,3 -1 @2,1 2g @8,1 3 c f @50,2 -51 @2,1 2h @5,2 2f @2,1 2m f @1j,1 -5e @2,1 54 6 f m @1c,3 \
-6y @7y,2 @1c,2 2 @1c,1 17 9 g -edoyc -15 @2,1 2e @b,2 5 @b,1 18 m 9 h @a,1 -1h @2,1 2i @1f,1 5 @8,3 -2 @2,1 2l @8,1 7 c f @3f,2 -5c -cl5eq 2o m @3,1 2j \
@2,1 2v f @39,2 -5r @2,1 2s @2,1 2o 3 r 5 6 s @b1,3 -h4 @9w,3 @5,1 -2 @5,1 2d @bc,5 2h @5,2 -5 @1b,1 2k c s @1a,1 -54 @2,1 54 s @7p,1 -2z @12,1 5c 6 s \
@av,3 -7h @j,1 2g @5,2 -3 @5,1 2j @b,3 2 @6,1 2o 9 @2a,1 -7 @5,1 2s @z,3 -5d @24,1 5e s @x,1 -32 @2,1 5o 5 6 t @1o,3 -7k @k,1 2p @p,2 -9 @5,1 2t 8 -edoyj \
@2,2 2m c t @u,1 -2q @u,1 64 -cl6sp -3h 6 t d @l,2 -31 @l,1 2z @5,2 -b @5,1 34 d @o,1 2 @2,1 2x c -edrj6 -2t @n,1 2y r i 6 s j @k,2 -ec @k,1 2n @5,2 -4 \
@5,1 2r @b,3 @2l,2 2x @5,2 -8 @10,2 c s @1j,1 -5r @2,1 5t @2f,2 -39 @2,1 66 6 s m @j,2 -8t @j,1 2w @5,2 -5 -edq57 33 @b,3 -a @6,1 3a @5,4 3i @z,3 -69 \
@2,1 6d s @2l,2 @2,1 6v i 6 t j @2b,1 -9u @2,1 2y -g6b2z 3f @2f,2 b @f,1 3f 6 t m @c,1 -41 @c,1 3c @2,1 3u @e,2 m -edsx5 46 2 3 u 4 5 v 7 -77dtc -1c8 \
@2,1 4b 7 -77f7b -2u @2,1 4e v 7 -8zzxs -1h @2,1 4f @b,2 -2v @2,1 4k 5 v f @l,1 -1o @c,1 4s f @a,1 -34 @2,1 4y v f @9,1 -1x @2,1 50 @b,2 -37 @2,1 57 4 5 \
w 7 -5eugv -hp @2,1 4i -77i6m -37 w 7 -77glb 39 @2,1 4p 7 -5ew26 -3b @2,1 4t 5 w @9,1 -1h @h,1 1i w f @6,1 3g @2,1 5e @8,1 -3r u 4 i v 7 j @1p,1 -9p \
@1e,1 2f @2,1 27 @23,2 -2y -901br 4r v 7 m @a,1 -1j @2,1 2l @5,2 2a @2,1 2q 7 m @i,1 -5s @i,1 2o @2,1 2d i @2c,3 -27 @2,1 5c f @a,1 -3c @2,1 5j v f \
-asm28 -23 @2,1 5q @b,2 -3k @2,1 60 4 i @2f,3 -jw @2,1 4w 7 @1z,1 -3f @2,1 52 @b,3 -1d -902pr 57 @b,2 -3l @2,1 5d i @2l,3 -1z @2,1 5r -904b2 -3y w f @i,1 \
41 @2,1 6b @8,1 -4a 3 u r 5 v s @1t,1 -bj @2,1 5k @1j,2 @8,3 38 @2,1 5y @8,1 -3r 5 v @1y,1 49 @6,1 2j -asm2f 3o r 5 w @z,1 -dy @1g,1 1v @5,2 3s @5,1 22 5 \
-902q6 53 @2,1 71 u r i v s @s,1 -ct @2,1 6j -asng7 -41 v -cl86o 3x @5,1 2v i -cl86v 4u @2,1 8f r i @p,1 -hm -asoum 77 @2,1 93 1 2 x 4 y 6 7 z 9 a 10 \
@jd,2 -148 @jd,2 @jq,4 15 @b,3 -7 @6,1 16 @5,2 2 @5,1 17 @jt,3 -2d @2,1 29 a @fm,1 @ix,2 2b 9 a 11 @j,2 -36 @u,2 p -edoy9 @z,2 16 11 @6,2 -8 @u,2 @5,2 3 \
@5,1 18 @z,3 -2e @2,1 2a @z,4 2d z 9 b 10 @dk,1 -3u @as,1 19 @5,2 11 @5,1 1a e b @kf,2 @2,1 2e @l,1 -17 9 b @19,3 -12 @14,1 19 @5,2 @28,2 1a @o,2 -9 @2,1 \
1c @q,5 2h @q,1 -19 c 7 z l a @l3,1 -69 @2,1 2c @kx,1 -1a @8,3 1k @l5,1 2e -cl602 -1b z @lb,2 12 @e,1 15 @5,2 1l @b,1 18 7 z @le,2 -6m @le,1 11 @5,2 1p \
@5,1 12 z @dq,1 16 @2,1 2v 6 7 12 9 a 13 @1z,2 -9c @3d,4 4 -edpjo 18 @b,3 -a @2a,2 @2f,3 @b,1 1a @3o,3 -2h @2,1 2d @3o,4 2f 9 a 14 @j,2 -3e @j,1 19 p 15 \
@4d,2 @2,1 16 @8,1 4 @e,3 -b @6,1 1c @12,4 1c e a 14 @11,1 -2j -edq53 1e @2,1 12 @15,2 -18 @2,1 2i 12 9 b @1u,3 -49 @s,4 1 @5,1 1d 13 @ht,2 @2,1 1f e b \
@s,1 -17 @2,1 2j -edqqj -19 9 b @1i,3 -16 @l,1 1e @q,4 1f 14 @o,1 -c @2,1 1h @q,3 -18 @2,1 2n @q,1 -1a c 7 12 l a @4e,1 -6p @2,1 2h a @4m,1 -1b @4j,1 2j \
@b,3 -v @2,1 2k a @9,1 -1d @2,1 2n 12 @50,2 -1m @6,1 1a l -edrj2 1q @5,1 1d 7 12 q -cl6sl -74 @50,1 14 @5,2 1u -cl7e1 17 12 @hh,1 16 @2,1 36 y 6 f z \
@ot,3 -bg @2,1 2h e @1w,1 6 @3d,1 1a @b,3 -19 @2,1 2j @b,2 8 @b,1 1d z @ow,3 -1r @2,1 2o @j8,1 8 @p4,5 2s @8,1 a c f z @jf,1 -5p @2,1 2x @in,1 2o f @6r,2 \
-31 @1m,1 32 @2,1 2v 6 f 12 @1c,3 -89 @2,1 2n @1c,2 9 @3j,1 1h 9 g -g6b2s -1g @2,1 2r @b,2 c @b,1 1j 12 9 @9,1 -25 @kx,3 @5,1 -4 @kx,3 f 12 @1f,1 -6a \
@1f,1 3b @2,1 2w f @33,2 -3b @2,1 3i @2,1 35 4 16 6 7 17 9 a 18 @78,3 -jj @2,1 17 @5f,1 5 @7g,5 @8,3 18 @5t,2 -d @5y,4 @7g,2 1f e a 18 @1y,1 -2m @2,1 1h \
@7g,3 @23,1 -18 @2,1 2l 9 a @8g,4 -3p @2,1 18 @p,1 6 p 15 -ef3ip 3 -g6b2p 19 @8,2 19 p @6,1 -f @6,1 1h @5,2 @18,2 1i e a 19 @14,1 -2q @2,1 1j @2,1 13 \
@18,2 -19 @2,1 2q 17 9 b @20,3 -4t @n,1 1g @s,5 18 @3l,1 -e @2,1 1j @7y,5 2s @r,1 -1c 9 b @1i,3 -1c @l,1 1j @5,2 1 -g6bo4 1m 19 @o,1 -h @2,1 1n e -g6c9j \
@1e,2 1k c 7 17 @8a,3 -7c @2,1 2o @8a,4 2q l a @85,1 -w @2,1 2s @b,2 -1f @2,1 2w 17 @8g,2 -1x @6,1 1g @5,2 1z -eds4i 1k 7 17 @8g,2 -7v @8g,1 19 @5,2 21 \
@5,1 1d 17 @8l,3 3m 6 7 1a 9 a 1b @3y,3 -bf @25,1 1a @25,1 7 @46,5 1b @8,2 1b @2j,2 -h @6,1 1k @3e,3 @5,1 1l e a 1b @38,1 -2v @2,1 1n @2p,1 15 @46,2 -1b \
@2,1 2v 9 a 1c p -g7pn5 -44 @r,3 @5,1 3 @3f,2 1c @x,2 -k @6,1 1o @12,4 1q e a @x,1 -31 @2,1 2x @z,2 -1c @2,1 31 1a 9 b 1b @42,1 -5k @2,1 1o @2,1 16 @46,2 \
h -g6cuz 1o 9 b 1c @a,1 -1l @2,1 1t -hyx78 18 @e,2 k @e,1 1t c 7 1a @49,3 -88 @2,1 2y a @3w,1 -1h @2,1 32 @b,3 -10 @2,1 36 @8,1 -1l 1a @9g,1 z -g6dnm 40 \
7 1a q -edsx1 -76 @46,1 1h @5,2 2c -edtih 1l 1a @tz,1 18 @2,1 4d 16 6 f 17 @ay,3 -fc @2,1 2v -g6c9n f @8,3 0 @2,1 31 @8,1 i 17 @ay,2 -w @6,1 3t 9 @26,1 \
-5 @5,1 46 c f 17 @1j,1 -76 @2,1 3u @2,1 39 f @17,1 -3p @2,1 7u 6 f @dt,3 @s,1 -b1 @2,1 39 @p,1 l @u,2 -1 @5,1 49 1a @6,2 -1a @6,1 4o -hyx7f -8 c f @2i,1 \
-3e @2,1 86 @z,2 -40 @2,1 7i x r y 6 s z @1t,2 -r8 @cr,1 39 @5,2 -7 @cw,2 z @wx,1 -h @xd,3 s @1t,1 -2y @2,1 78 @t,1 -3v 6 s @dm,3 -3l @l,1 3s @5,2 -9 \
@1j,1 45 12 @o,1 -s @2,1 44 c @1j,1 -3b @n,1 44 y 6 t @a,1 -52 @2,1 89 -g6dnt w 6 @23,1 -y @5,1 82 r 16 6 s 17 @e,1 -fn @b,1 49 @2,1 3o @u,2 18 -g6f1l 3q \
6 s @9,1 -48 @2,1 6o -hyzs9 z 16 6 -jrjbv -1e -ujt -393 -rzd 0 2 x u 4 y v 7 z @tl,1 25i @sn,1 2s z @3,1 2d @2,1 30 7 z @to,1 -67 @2,1 2x @st,1 2g v 7 12 \
@d,1 -1l 1d -asm24 32 -asmnk 16 @8,2 1c @2,1 3c 7 12 @l,1 -6q @l,1 38 @2,1 2m y @wm,3 -2y @2,1 6a f @a,1 -3u @2,1 6p v f @ty,1 -2f @2,1 76 @b,2 -4c @2,1 \
7u 4 y w 7 @uw,1 -oc @2,1 5l @wm,2 -3s @w5,1 5t w 7 12 @a,1 -1g @2,1 3d -asou7 2s 7 @c,1 -44 @2,1 6g y @ws,3 -2u @2,1 74 @9,1 -4t w @h,1 59 -asqfi 2t u 4 \
16 v 7 17 1d -cl86k -dz @2g,1 19 @5,2 28 -cl8s0 1c 17 @1t,1 1e @2,1 3w 7 17 @1u,1 -7m @2,1 3o -cl9kn 2x v 7 1a @d,1 -1u @2,1 42 -edub4 34 7 1a @f,1 -49 \
@f,1 4f @2,1 3f 16 @2r,3 -4n @2,1 8b @9,1 -4s v @k,1 5t -edvp3 30 4 16 w 7 17 @22,1 -kr @1z,1 3v @2,1 36 @2i,2 -4o @2,1 7j w 7 1a @a,1 -1r @2,1 4t @2,1 \
3e 7 @2g,1 -5a @2,1 86 16 w -clayn -3x @6,1 31 -claz2 4y x u r y @y7,2 -fw @1g,1 3h -edubb 59 @2,1 76 r y @y2,1 -8z @2,1 80 -103y -38r u r -g6gfr 3a0 \
-xbr -3a0 -103y 0"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block094
