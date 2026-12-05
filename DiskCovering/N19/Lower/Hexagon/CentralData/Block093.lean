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

/-! Deterministic central-range partition subtree with 859 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block093
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (3 / 8), (803571428571 / 1000000000000)], ![(1207 / 1600), (1 / 2), (857142857143 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨2730, "1f 1 7 g 2 algl7byh cre66i9s 0 3jh 4xs 1 d w 2 57njpymh 6dp3394w 0 6wb 9vk 1 p 1s 2 5646a3y3 @9,2 dlz jr4 1 1f 3k 0 dz9 jr4 2 23od9ix5 2jvmu3nk \
1 r 1s 1 1h 3k 1 1j 3k 0 r1b 13i8 0 rel 13i8 2 2lfxi0n5 36ujjmkg 0 79l 9vk 0 2vb 3y8 0 ept @u,2 r w 2 2o4u0rbt @f,1 2 auotug0r @1u,1 1 f w 1 t 1s 1 1l 3k \
1 37 74 1 1n 3k 1 39 74 2 1ac4e1nh 1lf9rta8 1 3b 74 0 5jz 7wg 0 s55 @1f,2 ajx7rha3 @x,2 v 1s 1 1p 3k 1 3d 74 1 3f 74 0 1hvz 270g 1 1r 3k 1 3h 74 2 \
abgnuajz @o,2 3j 74 0 1i99 270g 2 22llutuh @2u,1 2 aejepzwr @c,1 2 agugvrxb @3,2 5d1crfzt @3f,1 2 5bhzblbf @3,2 aw87aap5 @43,2 1 2 3 4 5 6 7 8 -8zzxo 1ny \
@2,1 20 8 -77eeo -1a @2,1 21 7 8 9 @a,1 -d @2,1 17 @2,1 u 8 -900j4 -1a @2,1 22 6 7 a @a,1 -15 @2,1 23 a @o,1 -1b @c,1 24 @b,3 -g @2,1 25 a @9,1 -1c @2,1 \
26 5 6 b 8 -77f77 -81 @2,1 22 8 -77fsn -1d @2,1 22 @b,3 -c @2,1 23 @b,4 24 6 b -901bn -14 @6,1 r b a @6,1 1r @2,1 27 a @9,1 -1f @2,1 28 4 5 c 7 8 d @1i,1 \
-69 @2,1 19 @5,2 t @2,1 1a 8 d @1o,1 -2k @2,1 19 @5,2 u @2,1 1b 7 8 e f @h,1 -1o @2,1 12 f -91ei4 @34,2 12 e @3,1 -9 g @3,1 1c @2,1 13 8 e @p,1 -3q h \
-900j2 1b -900xc f @8,2 g @2,1 1c c 7 a @1i,2 -2m @1i,2 @2,1 w @39,4 28 7 a @13,2 @3l,2 1c @5,2 w -asm24 1e a @x,2 -2r @2,1 1d @2,1 x 5 c b 8 d @3h,1 -8f \
@32,1 1a @2,1 v @3l,2 -1e -901x3 25 b 8 e @a,1 -b @2,1 1b @5,2 v @2,1 1d 8 e @g,1 -2r @2,1 1c @5,2 v @2,1 1d c @43,3 -2m @2,1 29 a @a,1 -1g @2,1 2a b a \
@u,2 -e @u,2 @2,1 y @e,2 -1h @2,1 2c 3 4 i 6 7 @2a,1 -89 @42,2 7 j @6,1 1q @2,1 29 j @9,1 -1e @2,1 2b @h,3 -18 @6,1 w 7 @2u,1 1r @5,1 y i @5u,3 -6f @2h,1 \
t @5,2 1t @17,1 t 6 -901br 17 @2,1 2r 4 i c @16,3 -3v @2,1 2c @16,2 -1f @2,1 2d 7 j @11,1 -k @2,1 2e @b,4 2f c @1c,2 -1e -asmnk 10 7 k @6,1 1w @2,1 2l \
@8,1 -1k i c b j @1g,1 -6u @2,1 2e @1i,1 -1j @8,3 1y @2,1 2h j @9,1 -1k @2,1 2j c @1z,2 -1d @6,1 y b -asng3 21 @5,1 11 2 3 l 5 6 m -77gl7 -lc -77hdr n m \
8 @6,1 1u @2,1 25 8 @9,1 -1h @2,1 26 @h,3 -13 @6,1 q @5,2 1v @5,2 5 6 n -77i6e -69 -5exfy m @5,2 1x -77jke m 6 -77i6m 17 @8,2 2m @8,1 p l 5 c @19,3 -3w \
@2,1 26 @19,4 27 m 8 e @a,1 -a @2,1 1d -902pn w @e,2 -1i @2,1 29 c m a @c,1 -17 @2,1 2b a @a,1 -1k @2,1 2d m a @l,1 -d @2,1 2e @b,2 -1m @2,1 2g 5 c n 8 \
@1n,1 -91 @2,1 29 8 @1q,1 -1l @2,1 29 @b,3 -8 @2,1 2b @b,2 -1m @2,1 2b c @29,2 -15 @29,2 n a @6,1 24 @2,1 2h a @9,1 -1q @2,1 2i 3 l i 6 -77glb -8b m \
@1j,1 2p @1g,1 s @8,2 1b -902pr 2t i @39,2 -63 @2,1 2r @5,2 25 @2,1 2x l i c @o,2 -3u -903i7 t @5,2 23 @5,1 v c @r,1 @t,2 33 i c @m,1 -6j n -904au 30 \
@1i,1 t @8,2 1g -904b2 37 1 2 o 4 5 p 7 8 q @cq,2 -h3 @2,1 13 f r @cw,2 @2,1 o @5,2 @d,2 p q g @4,1 -y @88,1 14 @5,2 @g,2 14 8 q h f @d3,1 -3t @2,1 14 \
@d5,1 -p h f -91f3i y @2,1 14 f -91fhs -p @b,1 14 q @dm,2 @6,2 g h @g,2 @5,2 7 8 s f t @13,1 -26 u -91ei2 p -91ep8 g @8,2 -1 @1o,2 f v u -92t2i -f @c,2 \
@5,2 9 -92t9o h v @f,1 -2 @8,2 q @d,1 h s @r,3 -1h @r,2 @2,1 g g @i,2 a @2,1 q @5,2 @2j,2 q 8 s @29,3 -4n @29,5 @2,1 15 @b,3 -6 @2,1 15 @b,5 s h g @a,1 \
-q @2,1 16 g @2j,1 -q @2,1 16 @b,3 @n,2 16 g @l,1 -q @2,1 17 p 7 a q w @44,1 -4j @2,1 15 @g3,2 9 @2,1 16 q @3,1 -9 @2,1 1f a q @cc,1 -2t @c0,1 1f @5,2 x \
@5,1 1h 7 a s @o,2 -1w @o,2 @5,2 a @2,1 17 s @3,1 -a x @3,1 1i @2,1 19 a s h -asmni -46 -asn1s h @5,2 10 @5,2 s @10,1 h @2,1 1j 5 p b 8 q f @cq,1 -ag \
@2,1 14 @5,2 9 @2,1 15 q @3,1 -a g @3,1 1f @8,2 8 q @d2,1 -3z y -901x1 1e -902bb e @8,2 h @2,1 1f b @5t,4 @l,1 -1q -91fw3 @u,2 f f v @6,1 b @8,2 @i8,2 f \
@5,1 r s @16,2 -11 @2,1 16 g @g,2 @5,1 17 8 s y f @1a,1 -44 @2,1 15 @1c,1 -r @8,3 12 @2,1 16 f @9,2 @2,1 16 s @1t,2 -p @6,1 f @5,2 12 @5,1 g p b a @1o,2 \
-3c @2,1 1g @5,2 y @2,1 1h a @2c,2 -30 @2,1 1h @2,1 z b a s @jf,2 w @3,1 1i @2,1 18 @8,2 -a @g7,1 1k a s @j,1 -33 @2,1 1i @5,2 10 @2,1 1l 4 5 z 7 8 10 f \
11 @89,2 -8m @8h,1 @8m,3 a @5,2 @b,3 -1 @8s,2 @8x,5 f 12 @7,2 -w @c,3 13 @d,2 @2,1 l @8,1 -4 @e,3 -2 @6,1 i @q,4 i 10 @13,4 -1k @9n,1 @d,5 h 11 @a0,2 \
-92t2k r g @u,3 -f @1k,4 @1v,2 i 12 @f,1 -3 @8,2 s @8,2 8 10 h f 11 @8y,1 -5b -92tny q @2,1 f f 11 @9q,3 q @2,1 g @2c,3 @d,1 -5 @h,2 @5,2 g @2,1 r f 12 \
-92u28 -1h @2,1 r 12 @l,2 @5,2 10 @a4,3 -1j @2,1 17 @a4,5 h @r,2 @af,2 18 @b,2 -r @2,1 19 7 8 14 f 15 u 13 -947my -3k @3j,2 16 -92t9n -4 -92tgs 9 @b,3 1 \
@2,1 l 16 -947u3 -3 @b,1 8 15 @2q,2 -b @3x,3 @e,1 @3k,2 j f 17 @o,3 -y @2,1 m @o,2 -4 -94818 @z,a @b,2 17 u 18 @a,1 -c @n,2 -947u4 -4 @8,3 a @8,3 -3 14 g \
@1i,3 -1n @5f,4 @4l,3 @b,3 @5q,2 j @5d,4 j g 17 @20,2 -z @c,3 @25,4 17 @n,6 @1d,2 @5,2 8 14 h f 15 @3w,1 -5j @4p,2 @5,2 @4u,4 15 @4u,4 @5,2 @4u,2 s h f \
17 19 -92tnx -x -92tv2 9 19 -9488d j @5,2 17 @r,1 7 @2,1 s f 17 @m,1 -1j 1a -92u27 t -92u9c 8 @8,2 8 @w,2 14 h g @1f,2 -1n @2,1 t @1j,2 @19,2 -r @2,1 19 \
h g @10,2 -6 @e,3 @8,3 @f,3 t @2,1 h z 7 a 10 w 11 @f7,1 -51 @2,1 @fg,2 g w 12 -au0mk b @2,1 s 12 @9,1 h @d,2 10 @fs,2 -13 @2,1 1a @5,2 b @5,2 a 10 @fs,2 \
-4b @fx,3 w @6,1 12 @2,1 1a w @9,1 -r @2,1 1a 10 @g1,1 -u @j,2 1m @8,1 j 7 a 14 w 15 @1d,1 -2k @1f,2 @5,2 h @2,1 t w 17 @4,1 -h @2,1 u @5,2 @b,2 u 14 x \
@4,1 -16 @2,1 1b @5,2 d @2,1 1d a 14 h w -au17y -4j @1l,6 1b @b,3 -7 @2,1 1b w -au1m8 -s @b,1 1c 14 @1u,2 -w @6,1 k h @e,1 15 @5,1 l 5 z b @dz,4 @gi,1 \
-bw 1b -91fw1 r -91g37 g @8,2 -1 @h1,2 f 12 @c,2 -f @c,2 @5,2 b @5,2 12 @f,1 0 @p,4 h @dk,3 @a,1 -1k @2,1 s @2,1 g @i,3 c @8,2 @5,2 @hw,2 t 8 10 y f \
-91ghh -52 @2,1 17 f -91gvr -s @hb,1 18 @b,3 -5 @2,1 18 @b,3 @2,1 18 10 y g @ht,1 -r @2,1 18 @k,1 -s y g @i,1 14 @2,1 19 g @9,1 -t @2,1 1a b @ch,4 1b \
-92ugh -3l @22,2 @5,2 b -92unn h @b,2 @2d,1 -1 @b,4 c @5,2 f 17 @7,2 -x @i,2 @n,4 i @b,3 -2 @6,2 @b,5 @bn,3 @2q,1 -1n @2s,2 @5,2 h @5,2 g @o,3 -h @16,1 \
@o,3 @1b,2 i 17 @4i,2 -92ugj u 8 14 y f 15 @2i,1 -5a @2,1 s @2,1 g f 15 @37,3 t @2,1 g y f 17 -92v1x -4 @2,1 t 17 @i,2 @2,1 u f 17 @g,1 -1m @k,3 h 14 \
@3l,3 -u @2,1 1b g @a,1 -u @2,1 1b @b,3 @4g,2 1c @b,4 1c z b @ae,3 @l9,1 -53 @2,1 1a @5,2 @11n,2 1b 10 @3,1 -c @2,1 1n a 10 -aso1j -38 y -aso1h 1m -asofr \
h @8,2 j @2,1 1o b @9n,3 @k,1 -22 @2,1 1c @5,2 c @2,1 1d 14 @w,3 1q a 14 @u,2 -3e @u,1 i @5,2 17 @5,1 j 14 @z,3 1s o 4 i p 7 j @sg,2 -bt @2,1 1h @2,1 10 \
j @b7,1 -1h @2,1 2i 7 j @cl,2 -j @2,1 1j @2,1 11 j @rp,2 -1i @2,1 1k @2,1 12 p @157,3 -1m @2,1 2p k @a,1 -1l @2,1 2s @b,3 -p @2,1 2u @b,2 -1o @2,1 2x i p \
@15d,3 -ac @2b,1 2k @15d,2 -1m @2,1 2n b j @9,1 -i @2,1 2o @28,2 -1o @2,1 2r p @3w,2 -1l @6,1 13 @5,2 29 @5,1 15 4 i z 7 j 10 @1c,1 -5m @2,1 1n -cl86k 12 \
j @ds,2 @1s,2 1o @2,1 13 7 j 14 @d,1 -k @2,1 1r @5,2 13 @2,1 1t j 14 @g,1 -3g -cl8s0 1s @2,1 15 z 7 k @d,1 -1w @2,1 2z @2f,2 -1q @2,1 33 @b,3 -q @2,1 37 \
k @l,1 -1u @2,1 3b i z @2f,3 -bl @2,1 2t @2f,2 -1q @2,1 2w b j @5d,2 -j @2,1 1u @2,1 16 @e,2 -1u @2,1 33 z @2o,2 -1w @6,1 18 b -cl9kj 2m @5,1 1c 2 o l 5 \
p m 8 q -902pn -p4 @2,1 1e @5,2 w @2,1 1g 8 q -77hdr -2z -903i7 1f @5,2 x @5,1 1g m 8 s f @h,1 -1p @2,1 16 @5,2 b @2,1 17 s @3,1 -b @2,1 1i 8 s 1c -903i5 \
-32 -903wf e @5,2 13 @5,2 s @x,1 j @2,1 1j p @17p,3 -2w @2,1 2h a @a,1 -1n @2,1 2i m a @10,2 -c @2,1 1k @2,1 10 a @r,2 -1p @2,1 1l @2,1 11 5 p n 8 q \
-77i6e -9n @2,1 1f @2,1 y 8 q -77jke -1o @2,1 1h @2,1 y n 8 s @18d,2 f @3,1 1i @2,1 19 @8,2 -b -904au 1k 8 s @j,1 -39 @2,1 1j @5,2 z @2,1 1k @18m,4 -2w \
@2,1 2k @18m,2 -1s @2,1 2l n a @r,1 -a @2,1 2n a -905ou -1t @2,1 2p l 5 z m @ii,4 @2e,1 -74 @2,1 r @2,1 g f 12 @4,1 c -91ha3 s @5,2 g @2,1 t 10 @4,2 -14 \
@2,1 19 @5,2 c @2,1 1a 8 10 1c f @42,1 -4h @2,1 18 @44,1 -u @8,3 16 @2,1 19 f @9,2 @2,1 1a 10 @3k,1 -s @4n,2 1m @8,1 g m @hf,4 @1g,1 -2a 1d -91ha1 t \
-91hob g 15 @18,1 1 @a,1 t f 17 @c,2 -h @c,1 h @5,2 d @5,2 17 @f,1 0 @2,1 u 14 g @4,1 -17 @p,1 1c g @c,2 @2j,2 v @2,1 i 8 14 1c f -91i2l -4p @1m,1 1a \
@1x,5 1c f 17 @c,1 -3 @2,1 u @2,1 h f -91igv -v @e,1 1c @q,2 @n,1 -t @29,2 1c g @2q,2 @2,1 1e @8,1 -x z m a 10 @1j,1 -3r @2,1 1n @5,2 @4d,2 1p a @33,2 \
-3g @2,1 1o @2,1 12 m a 14 -asou3 -c w @3,1 1r @2,1 1f @8,3 @2,1 1t a 14 @j,1 -3n @2,1 1s @5,2 13 @2,1 1v 5 z n @5k,3 @5y,1 -ce @2,1 19 @5,2 c @2,1 1a 10 \
@3,1 -c @2,1 1n 8 10 1e -905oq -3e -77kcu e @5,2 18 -906ha e 10 @6k,1 l @2,1 1o n @4t,4 @o,1 -1u @2,1 u @2,1 @lt,3 @4,1 d @2,1 v @8,2 14 g @4,1 -d @2,1 \
1e @5,2 @d,2 1f 8 14 1e f @17,1 -4z @2,1 1c f @1a,1 -x @2,1 1c @b,3 -2 @2,1 1d @b,2 -y @2,1 1e 14 @1l,1 -t @1v,2 1s @8,1 g z n a @2f,2 -3r @2,1 1p @2,1 \
13 @8r,2 -1x @2,1 2u n a 14 @a,1 -9 @2,1 1t @2,1 14 a @x,2 -1z @2,1 1u @2,1 16 o l i p m j @4t,1 -ac @1i6,2 @3z,1 -1s @8,3 2a @2,1 2t @ci,2 -1u @2,1 2v p \
-902pr -1j m @4r,1 3h @8,1 14 i p @1hp,2 -8a @12,1 w @5,2 2f @5,1 y p -904b2 1h @2,1 3n l i z m j @q,1 -4l @2,1 2z @13,2 -1x @2,1 31 @b,3 -h @2,1 36 j \
-aspmn -21 @2,1 39 z @1c,2 -1w @6,1 18 -asou7 2u i z n j @1a,1 -84 @2,1 34 @1c,1 -24 @8,3 2t @2,1 3c j @9,1 -29 @2,1 3g z @1l,1 -1w -asqfi 4c"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block093
