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

/-! Deterministic central-range partition subtree with 3018 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block066
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(87 / 128), (7 / 16), (642857142857 / 1000000000000)], ![(1207 / 1600), (1 / 2), (174107142857 / 250000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9264, String.intercalate " " [
  "1y 0 3jh 4xs 1 f w 2 49tc17q3 6dp3394w 0 6wb 9vk 1 t 1s 2 8dh6b0qn cre66i9s 0 dlz jr4 1 1l 3k 2 uge49t5 19xtf1ts 1 1n 3k 0 dz9 jr4 2 22llutuh 36ujjmkg \
0 s55 13i8 2 129ettlh 1lf9rta8 2 1qr8d615 2jvmu3nk 2 8mpey4sx @u,1 2 8o8sdzhb @x,2 5jz 7wg 1 35 74 2 8l61ia4j @9,1 1 37 74 1 39 74 1 3b 74 2 13lv36xt \
@u,1 0 rel @10,2 4f752p3f @1x,1 2 vj5iyvt @1i,1 2 1rtzrv3t @13,1 1 v 1s 1 1p 3k 1 1r 3k 1 3d 74 1 3f 74 1 3h 74 1 3j 74 0 79l 9vk 0 2vb 3y8 0 sif 13i8 0 \
svp @16,2 8bxsv629 @20,2 23r4xpur @2f,2 ept jr4 0 t8z @c,2 44fizqcr @3f,2 5x9 7wg 2 11l6p4xb @1u,2 1n1v 270g 2 8fs8gsr7 @2l,2 1nf5 @6,2 8hblwnfl @u,2 \
8iuzci3z @9,2 1ly1 @9,2 uzrtmch @26,2 4ci8jyer @2c,2 12xmyi9n @r,2 2bz 35s 0 1mol 270g 1 69 e8 1 6b e8 1 6d e8 1 6f e8 2 8s37zm69 @x,2 1l7h 270g 0 1lkr \
@10,2 8tmlfgun @19,2 8qjujrhv @3u,2 6h e8 1 6j e8 1 6l e8 1 6n e8 0 1 2 3 4 5 6 -9j6ft 19l 7 -9hrvd 1f @2,1 z 8 6 -9htgd -5 -9gevx 1h 6 -9gfoh -d @2,1 1i \
@k,3 -2x 9 @3,1 1f @2,1 10 @k,3 -4 @2,1 1h 6 -9hu8x -c @2,1 1i 4 5 a 7 b -b8zf9 -41 -b7lnd 16 @5,2 -7 -b907t 17 @b,3 -q @b,1 18 @5,2 -8 @b,1 18 8 a 7 \
-b7mfx -1b @2,1 10 7 c @4,1 i @2,1 s @5,2 9 @2,1 r a 7 d -b68nz -24 -b6929 l -b7n8h f @8,3 k @8,2 d -b7n8f f @5,1 m 5 a 9 b -badzp -4r @1a,2 @5,2 @1f,3 9 \
@1l,2 -r @6,1 19 @b,2 -9 @5,2 8 a 9 -b910d -1b @2,1 11 9 @1q,6 @9,1 @d,2 s a 9 @1l,1 -25 @2,1 12 9 @1i,2 j -b7nmp m @1n,3 @5,1 n e 3 4 f 6 -9ggh1 -77 7 \
-9f1wl 1j @2,1 11 6 7 -9f2p5 -1h @2,1 11 7 g -9do4n j -9doix k g -9f2p3 i -9f33d k @q,3 -28 9 @3,1 1k @2,1 12 6 -9gh9l -1h 9 @i,2 1l @i,2 @n,4 l 4 f a 7 \
h -b69gl -3b @2,1 s @5,2 9 @5,2 7 c i -b4uw5 -8 @7,1 i i j -b4uw3 a -b4vad m @5,2 -3 @5,2 c k @f,1 -w @2,1 j k j -b69gj @h,4 @5,1 -3 -b69ut m a 7 g \
-b4von -3f h -b4w2x l @2,1 t g -b6a93 -c @8,5 7 g c @i,1 -u @2,1 u c @a,1 -8 @k,3 @b,2 -d @b,6 u f a 9 @2c,2 -37 @2,1 t h -b7o11 9 @2,1 t 9 c l @a,1 -9 \
@20,2 @5,2 a @5,2 c @f,1 -a m @n,2 @2,1 k a 9 @1u,2 -2u h -b6and l @2,1 u @22,3 @7,2 9 g c @7,1 -1 @2,1 t @1o,5 @b,3 -c @b,3 @l,1 -7 @s,2 3 4 n 6 7 \
-9dox9 -8c @2,1 12 7 o @4,1 k @2,1 s @5,2 9 @2,1 u 6 7 p -9dppr -2e -9cbjl k @5,2 i -9dq41 k 7 p o -9cb5b 0 @2,1 u o @f,1 -a @2,1 u p o @i,1 -b @2,1 @b,6 \
n 6 9 -9f3hp -32 @2,1 13 9 o @4,1 j @1c,1 t @5,2 a @2,1 t 6 9 @1h,3 @1c,2 p -9f4a7 j @5,2 @b,3 0 o @7,2 @2,1 u @8,2 -b @8,2 l @8,2 4 n a 7 h i -b4wh9 -45 \
@2,1 j i q -b3hwr a -b3ib1 l q -b4wh7 -2 @5,2 h k @f,1 -v @h,2 k @c,2 @h,2 m @h,3 -b4wvh l 7 c @u,3 -1d @u,7 @b,3 -a @b,3 @5,1 @b,2 m c @10,3 -x @10,7 \
@b,3 -b @b,5 @5,2 a 7 p h -b3ipb -3k @2,1 u h -b3j3l -a i @3,1 u @2,1 k p h -b4x9r -w @e,1 v @e,3 @2,1 v 7 p c i @b,1 -u @2,1 j @5,2 c @5,2 c @u,2 -t \
@u,2 i r -b24j4 b -b24q9 a r -b3j3k a @5,2 p c k @m,1 -17 @2,1 k @5,2 b @5,2 c k @r,1 -u @t,2 k @o,2 b -b3jap b @5,2 9 @5,2 n a 9 h l @47,1 -42 @49,2 \
@3r,3 a @34,1 @39,6 h m @4q,2 -b6b1p j @c,3 b @c,2 q -b6b1n @h,2 m 9 c @u,3 -1f @u,6 m @b,3 -b @b,4 -3 @5,1 n c @7,3 -x @n,7 @6,3 -c @i,2 @n,5 a 9 @4c,3 \
-3m @2,1 u h -b4xo1 -9 @2,1 u @b,3 -c @2,1 v @b,4 v 9 p c l @3n,1 -v @d,1 k @5,2 b @5,2 c l @3u,3 l l @3u,a p c @l,1 -18 m @16,2 @q,3 m @5d,2 @19,1 k \
@5,2 b @5,1 l 2 3 s 5 6 -9kl09 -e4 @2,1 1g 8 6 -9j80t x @2,1 1i @lu,4 1j 5 6 -9lzkp -31 @h,3 -9kml9 z 6 -9j8td 17 @2,1 1j s 5 a t @k2,2 -4a -baes9 19 \
-bbsk9 -8 @8,3 g @8,1 1a @kf,3 @5,1 1b 8 a -bafkt -1c t @k4,1 1k @2,1 12 a t -b91sx -1d @2,1 12 t @k1,2 i @k1,2 d -b91sv g -b9275 n 5 a u @16,1 -4y @2,1 \
11 u b -bbsk5 @18,2 1b @5,2 @18,2 1c @18,4 u @3,1 1k @2,1 13 a -bagdd -1d u @10,2 1l @10,2 @1d,1 h e 3 s f 6 -9hv1h -6r t @ki,2 @5,1 @ki,4 t @3,1 1m @2,1 \
13 f 6 -9j9lx -1p @e,1 1l 6 -9hvu1 -e u @c,1 1l @5,1 15 s f a @i4,3 -2x @i4,2 @5,2 a @5,2 t @hy,3 v @7,2 @2,1 k @8,3 @2,1 u a t g -b7otj -2b @h8,1 m @5,2 \
h -b7p7t m t @hp,3 -2 @2,1 u @hp,2 -8 @2,1 v g c @i,1 -d @2,1 @b,3 @i0,3 f a u -b92lh -3a @2,1 14 u c @4,1 j @1j,2 @5,2 b @2,1 u a u @1c,2 -2c @1c,1 n g \
-b93dz i @5,2 @b,3 -4 c @7,2 @2,1 v @8,2 -d @5,1 o 3 s n 6 t @he,1 -7q -9gi25 13 @hm,3 j @2,1 u o @9,1 @hr,2 u 6 t @hm,2 -2f -9f4oh k -9f4a9 k @8,3 j \
@hg,4 v @8,2 -b @g,1 l n 6 -9hwml -2b @x,3 1n @2,1 @5,3 b @5,2 6 u -9giup -2g @2,1 16 u @z,3 @r,2 p -9giun k @5,1 m s n a t h v @d8,1 -3k @2,1 k @5,2 a \
@2,1 l h @3,1 -a w @3,1 u @d,2 t c v @dk,2 -u @cp,3 @dp,2 -b6bfx n @b,3 @cp,2 @b,4 @dc,3 w @7,2 -y @i,2 @n,5 @b,3 -d @b,7 a t @d1,3 -3o @d1,4 -a @d1,2 p \
h -b6bu7 -b @2,1 v h -b6c8h @dc,3 t @cj,3 -w @ch,2 @2,2 l c v @e,1 -u @ce,2 @5,2 @cj,2 k p c @u,1 -x w @k,5 @c,1 -t w @10,2 @2,1 m n a u h -b7pm5 -3y x \
@3a,1 v @5,1 k @8,2 -9 @2,1 u u c @c,2 -a @3o,2 x @2j,2 b @2o,7 c y @m,1 -y @2,1 l y @h,4 o q -b7pm3 -3 @5,2 a u @2u,3 -3r @2u,5 @2,1 w @b,3 -c @b,4 -8 \
@2,1 v u @2l,4 @2,1 w c @n,2 x @2g,1 @2k,2 l @e,3 -y @e,4 @q,2 w 1 2 z 4 5 10 7 b 11 -d06z9 -gc @2,1 r 11 -cyt7d h @2,1 s b @8,1 -11 @8,2 19 @8,2 7 b 12 \
-cyset -1i i @3,1 r @2,1 i 12 i @e,1 1 @2,1 i i 13 -cyt7b a -cxf15 n @5,2 -5 -cytll n b 12 @10,1 -28 @2,1 s 12 k @l,1 j @n,2 k @n,3 @i,2 @8,1 -5 8 10 7 \
11 i -cxffh -2l -cytzx i @5,2 a @2,1 i 11 @8,1 -a k @3,1 t @d,2 7 12 i 14 -cxfff -r -cxftp n @5,2 -4 @5,2 @b,3 -d @b,4 -5 @5,1 o 12 k 14 -cytzv -y @c,3 \
@5,1 @n,3 k @n,6 @b,1 @n,3 10 7 d 11 -cxg7z -3c @2,1 t 11 -cxgm9 -7 @2,1 t @b,3 -e @b,4 -6 @b,2 7 d 12 @a,1 -v i @d,2 @2,1 j 12 i -cw21t -p @g,1 i @5,2 b \
@2,1 j @k,3 -y k @3,1 u @k,3 @h,1 -q k @3,1 u @2,1 j 5 10 9 @59,2 -6d 11 -d07rt 1a @2,1 r b -d1ljp @5h,2 @8,3 s 9 @4r,3 -1k @4r,3 @a,1 j l @4j,1 t @4t,2 \
@e,3 -1l @6f,2 @e,2 k m @3,1 t @2,1 i 8 10 9 @4o,2 -2m l @4o,4 11 -d08kd -9 @5,1 s 9 12 l @3q,2 -9 -cyue5 o @a,1 -5 @8,3 a @3y,2 @43,3 @d,2 12 m @f,1 -y \
@2,1 j m @h,3 @c,2 @h,5 10 9 d 11 -cyusf -3d @2,1 @4k,5 u @b,3 -e @b,3 -cyv6p -6 @2,1 t 9 @40,3 -w @3z,2 @3x,2 -7 l @3x,3 k d 12 @o,1 -z @2,1 u 12 @q,2 \
@d,2 4 5 15 7 b 16 i -epzyt -6x @2,1 i i 17 -epzyr a -eq0d1 o @5,2 -6 @5,2 16 i 13 -eq0rb -n -eoml5 n @5,2 -5 @5,1 o @b,3 -e @6,2 @b,5 b 16 k @13,1 -2a \
-erej9 i k @15,6 -erej7 @15,4 k @15,3 -eq15l @u,4 @5,2 @b,3 -e @b,4 -6 @5,1 p 7 b 18 @26,3 -2r @26,7 @b,3 -e @6,1 p @5,2 -7 @5,2 18 i 13 -eom6v @2h,2 \
@11,4 @5,1 p @b,3 -e 19 -eoml4 p -eoms9 c @e,2 -j @e,2 b 18 @2f,3 -2c @2f,6 p @b,3 -f @1e,8 @2f,3 -m @2f,7 @2q,4 @16,2 @5,2 -7 @b,2 8 15 7 16 i 14 -eomzf \
-3b -eondp n @5,2 -5 @5,1 o @b,3 -d @6,2 @5,2 -6 @5,2 16 k @7,2 -y @c,3 -eq1jv @n,2 @cf,3 @n,6 @y,3 7 18 i 14 1a @9,1 -1f @2,1 f 1b -eondo 9 -eonkt c \
@j,2 -h @8,2 o @8,2 i 14 1c @a,1 -p @k,5 -en90d d @b,3 -i @v,7 18 @1l,3 -1b @x,5 @8,2 -i @1o,1 p k @r,3 -e @r,4 a @h,1 @12,4 -j @b,7 15 7 d 16 i -eonrz \
-3r @2,1 i i 1d -en97i b -en9en c 1d -eonry 7 @5,2 16 i 1e -en9ls -11 -en9sx c @5,2 7 @5,2 @b,3 -1 @b,7 d 16 k @13,1 -1b @2,1 j k @10,2 b -eonz3 c @8,1 7 \
16 k 1e -eoo68 -p @m,2 -eoo69 7 k @u,2 b @z,3 @d,1 @z,3 7 d 18 @20,3 -1r @20,7 @b,3 0 @b,3 @5,1 @b,3 18 @20,3 -12 @20,4 8 @2b,6 1c @7,2 @2,1 g @8,2 -9 \
@5,1 d d 18 @29,3 -1d @29,1 d @1e,3 @2e,2 @b,3 -1 @1p,5 @g,2 18 @2f,3 @1e,4 @2f,4 @b,3 0 @3p,7 5 15 9 b 16 l @cg,1 -71 @ci,2 @5,2 a @5,2 16 l @96,2 2 \
@cc,7 @b,3 @cc,8 b 16 @r,1 -2c m @3,1 t @w,3 m 13 -erfbr @w,2 p -erfbt -6 m @o,2 a @8,2 @d,2 @t,3 9 b 18 l @bm,2 -2u @bg,3 @br,2 -erexh p @b,3 @br,4 @5,1 \
@br,2 q 18 @1u,3 @eh,2 @bg,3 @11,2 @25,6 @b,5 @d2,3 m @v,2 -2e @16,2 @26,1 -6 @8,3 a @8,2 @18,3 @5,1 q 18 @29,3 @18,4 @29,3 q @b,3 -f @b,7 8 15 9 16 l \
@c7,2 -3e @cc,5 -eq1y5 o @b,3 @cc,4 @cn,3 o 16 m @7,2 -z @i,1 p @5,2 -6 @5,2 @b,3 -e @b,7 9 18 @10,3 -1h @bj,2 @d,3 @5,2 l @bu,2 -e @ba,2 p @bl,3 @e,1 -i \
@8,4 c 18 @16,3 -1c @1h,h q 15 9 d 16 l @aq,1 -3h @2,1 k @5,2 a @5,2 16 l @as,1 -q @2,1 k l @8a,2 b -eoodd @8f,4 @5,1 d d 16 m @m,1 -1c -eq2cf j @5,2 b \
@5,1 k 16 m @t,4 @5,2 b @5,2 9 d 18 l @9n,2 -1h @9y,2 @9s,5 @b,3 -1 @b,7 18 @1o,3 -12 @1o,7 @b,3 @ds,4 @1z,5 18 @1u,2 -1d @ds,2 m @10,2 c @ds,3 8 18 m \
@m,2 -q @12,2 @20,1 8 @8,3 @2y,2 d @z,5 e z 4 f @wo,4 j -cw2g3 -9d -cw2ud m @5,2 -3 @5,2 @b,3 -b @b,7 11 k j -cxh0j -x @c,3 @5,1 @c,3 @b,3 -c @6,1 n @b,5 \
@xf,3 @v,2 -1e @d,3 @5,1 -4 @5,2 i j 1f @7,1 -c @2,1 f 1g -cw2uc 8 -cw31h b @b,3 -f @b,6 c 12 k @u,2 -1a @1c,4 @z,3 @b,3 -c @l,2 n @l,2 @e,2 -g @8,2 o \
@8,2 10 7 g 11 i -cw38n -3u @2,1 j @5,2 b @5,2 11 i -cup2h -r -cw3mx j i 1h -cup2g b -cup9l b 1h -cw3mw 9 @5,2 g 11 k @m,1 -18 @o,2 @5,2 @t,4 k @r,1 @t,3 \
@5,2 b @2,1 k 7 g 12 i 1i -cw38m -1f -cuovb c @5,2 8 -cw3fr b i 1i -cuoo6 0 @b,1 b @b,3 @g,2 12 @1o,3 -13 @1o,3 @5,1 8 @5,1 c @b,3 0 @b,7 g 12 k @v,2 -1a \
@16,2 @1b,4 c @b,3 0 @b,7 12 k @2u,2 @1b,4 @5,1 8 -cw3u1 c @b,3 @1b,4 @3a,2 @b,1 b f @z0,3 l @4i,2 -48 -cxhet @51,4 @5,2 @b,3 -c @b,7 11 @76,3 -x @c,7 \
@b,3 @n,8 @zx,3 @8,2 -1f @6c,5 @1b,6 @6c,8 @e,1 o 12 @13,3 -y @13,6 o @b,3 -d @6,2 @b,5 10 9 g 11 -cxht3 -3k l @5y,1 v @60,3 l @60,4 @5,2 @60,3 @k,3 -x m \
@3,1 u @2,1 k 11 m @d,1 -s -cxi7d k @5,2 @k,3 9 g 12 @13,2 -1g @2,1 k l @4y,2 b @4y,2 @53,6 l @4n,2 -14 @4y,2 @53,5 @b,3 -1 @b,7 g 12 @1o,2 -1a @1o,2 m \
@15,5 @8,1 8 12 @1w,3 @1r,2 m @r,2 c @w,7 4 f @x0,4 j 1j @ar,1 -5a -ena03 f 1g -enaec 8 -enalh c @b,3 -g @b,1 g @b,4 b i j 1k @a,1 -n @n,5 -elw11 c @b,3 \
@n,2 @b,3 9 @n,2 16 k @10,3 -1a @1b,c @o,6 k @10,3 -o @1n,6 @1b,b c @yc,3 j 1a 1l @d,1 -1s @2,1 a @5,2 6 @5,2 1g 1a -elvtw -2 @2,1 g 1a @2a,1 -4 @2,1 g j \
1a @f,1 -w 1m @12,2 @k,3 @14,1 -1 @h,2 c @h,2 i j 1c @10,2 -15 @15,8 1c @13,1 -1 @15,2 1c @15,5 1c @13,2 -x @i,2 @5,2 5 @n,4 @19,2 @2,1 @n,6 18 k @1u,3 \
@2g,2 @36,4 1a @2w,2 @2,1 @28,5 @39,7 k j 1c 1n @b,1 -p @1a,2 @5,2 @22,5 @1f,5 @m,1 -4 @z,3 1c 1o @22,4 @5,2 @n,4 @m,2 @k,2 @1j,3 15 7 g 16 i 1i -elw86 \
-4d -elwfb b 1i -enasm 8 @5,1 c i 1i 1k @c,1 0 @2,1 f 1k @a,1 -3 @2,1 f @m,2 -8 @8,2 c @2,1 @w,3 1h 1j @fo,1 -1j -elwmg g 1j @el,1 -5 -elwtl g 1h @8,1 -8 \
@8,2 c @8,2 i 1h 1k @a,1 -g @k,2 1k @a,1 -4 @k,3 @b,2 -8 @b,7 g 16 k @20,2 -1r -enazr @25,4 @5,1 @go,3 @6,1 0 @1u,5 @8,2 -8 @e,2 16 k @1o,2 -14 @y,1 c 1h \
-enb6w 8 @5,2 k @1f,3 0 @1q,i 7 g 18 i 1i 1a @3b,1 -28 @2,1 g 1a @1h,1 -4 @1j,3 @b,2 -8 @b,7 i 1i 1c @a,1 -g @c,2 1c @n,5 @b,2 @n,3 @b,5 18 i 1h 1a @1o,1 \
-1k @1q,2 1a @21,5 @b,2 @21,3 @b,5 i 1h 1c @4e,4 1c @c,3 h @b,3 -9 @b,7 @8l,3 1i 1a @3w,1 -1t @2n,8 @a,1 -9 1a @47,1 d @8,2 k @2k,d @4r,2 @2,1 @2k,7 k \
@2k,m k @2k,g h @b,4 g f @10c,4 j 1j @jv,1 -4x -eookj @ed,7 @b,2 -g @b,1 @b4,6 l @ep,3 @b3,2 @n,5 d j 1k @l,1 -h @n,6 @y0,3 j @a,1 -1c 1g -eooys o @18,3 \
@k,2 @8,2 p -eop5x c m @u,3 -p @u,3 @c,1 @u,3 @k,5 o @k,1 d 9 18 l @d7,3 -1u @1r,4 @23,3 j 1a @1r,3 @b,6 l j 1c @2e,6 @n,4 @b,2 -h @e5,4 a @b,2 18 m \
@10,3 -1d @10,6 d @b,3 -i @b,3 @28,4 m j 1c @a,1 -q @n,8 @b,2 @n,4 @b,4 15 9 g 16 l @7e,2 -40 @bk,2 @c3,5 @b,3 0 @b,7 16 l @bv,2 -14 -enbe1 @c0,4 @5,2 \
@b,3 0 @b,7 g 16 m @v,2 -1c @10,6 d @b,3 -1 @b,7 16 m @v,2 -15 @v,1 d @10,5 @b,3 @1b,8 9 g 18 @2c,3 -1t @2n,9 @9s,2 0 @9s,3 @a,1 -4 @2,1 h @an,3 @1i,2 18 \
l 1h 1a @1j,2 @9m,6 h @1d,2 -8 @2z,4 @9g,2 @ez,3 @9r,7 @i,1 -9 @2,1 @9r,6 g 18 @30,3 -1u @1d,2 @5,2 7 @3b,7 @b,3 @3b,3 18 @3b,g @b,5 d z 4 n @14q,4 q \
-cupgr -9s 1p -cupv0 m -cuq25 b @8,2 -e @8,5 i q 1q @a,1 -m @2,1 g @c,2 7 @k,3 @b,2 -e @2,1 f @b,5 11 k @x,2 -18 @15,6 -cw417 @15,3 n @8,2 k @15,5 @u,6 q \
1q @l,2 @1g,7 7 12 i q 1r @c,1 -1q @1u,8 @b,2 @1u,7 c i q 1f @a,1 -n 1l @o,2 @2,1 a 1p 1f @g,1 -3 @2,1 g 1f -ctbhp -4 @2,1 f @k,3 -u 1m @k,5 @j,2 1f \
@1b,2 @2,1 g 12 k @1f,3 -1p @1f,7 @b,3 -f @21,6 c k @1q,4 1n @16,9 c @16,2 @h,3 -v @t,7 10 7 p 11 i 1s -cuq9a -40 -ctbvz b @5,2 9 -cuqgf b @b,3 1 @b,4 8 \
@b,2 11 i r -ctc34 -14 -ctca9 b r -cuqnk 9 @5,2 @b,3 0 @b,3 @5,1 @b,3 p 11 k @v,2 -18 @v,2 @1b,5 @b,3 0 @b,6 c 11 k @16,2 -15 -cuqup @1b,4 @5,2 @b,3 1 \
@1m,5 @b,2 7 p 12 i 1s -ctbou -1q @2n,5 @5,2 i 1s 1f @c,1 1 @2,1 g 1f @a,1 -5 @2,1 g @b,3 -7 @b,7 12 i r 1r @2k,1 -1l @2,1 g 1r @1h,1 -5 @2,1 h @b,3 -8 \
@b,4 -4 @2,1 g i r 1f @a,1 -g @2,1 h 1f @n,3 g @b,3 -7 @n,2 @b,5 p 12 @3c,3 -1q @3c,7 k 1s 1f @3o,2 @2,1 @20,3 -4 @2b,4 @9,1 -8 @2,1 h 1f @l,1 -5 @2,1 \
@7h,3 @4u,2 -1l @1x,2 b @1l,3 @3r,1 -7 @8,4 h k @25,5 @1u,5 h r 1f @l,1 @2s,2 @2g,5 h n @1a5,4 @bd,2 -4s 1p -cw4fg @bd,3 @bl,3 -cw4fh n l @b7,3 -c @2,1 \
@at,7 @c2,3 @p,4 11 m @a,2 -19 @r,2 @5,2 -3 @5,2 @b,3 -c @l,3 -cw4ml c @t,6 @8,1 b 9 12 l q 1r @c,1 -1s @1f,6 @ai,3 @9,1 -f @b,3 @p,1 8 @1i,2 l q 1f @a,1 \
-n @a1,7 @b,3 @n,4 @b,1 @n,2 c 12 m @10,3 -1b @10,4 7 @1x,3 @1b,8 @20,2 m @10,3 -o @2,1 h @n,3 @1b,9 @n,3 c 10 9 p 11 l @6k,2 -42 @ac,7 @b,3 1 @b,7 11 l \
@ac,7 a @5,2 @b,3 0 @b,7 p 11 m 1s -cw4tq -19 @10,3 @5,1 9 -cw50v b m @bn,4 c @b,3 @bn,3 m @v,2 -16 @10,7 @b,3 @1b,2 c @bn,4 c 9 p 12 @2c,3 -1t @11,3 \
@9c,4 @b,3 0 @8y,2 b @2,1 h @8,2 -8 @e,2 12 @2f,3 @1f,2 @14,6 l @8m,3 0 @2,1 h 1f @a,1 @b2,5 @9i,2 @2,1 g @b,2 -4 @2,1 @b2,3 @2r,3 -1r @32,5 @1c,2 @32,7 \
@21,4 12 @32,5 @1n,6 @32,4 @19,2 c @19,2 @b1,3 @7,2 4 n @1eh,4 q 1j @k2,2 -5d @ic,2 1l -elx0r 6 @2,1 a 1p 1j @ii,2 -ekiuk g 1j @k7,2 -ekj1p g q 1j @k5,2 \
@il,2 a 1m @n,8 -elxf0 g 1j @7i,1 @n,3 i q 1k 1l 1t -elx0q -13 -ekinf b @m,1 -1 @8,3 6 @8,1 c @5,2 -2 @5,2 1p 1k @1i,1 -f @1k,2 1k @v,1 @1k,4 1k @1f,2 -v \
@1f,2 1m @t,3 -elx7v c @8,1 -2 @q,2 @1l,1 @1n,2 h @q,2 -5 @q,2 16 k q 1j @lb,2 -1r @2c,2 1n @2c,d -elxm5 @2z,3 1o @2z,4 1o @n,f k q 1k @16,2 -13 @j,2 \
@1b,6 @20,6 @m,1 -5 @2,1 h q 1k @16,2 -w @i,2 @1b,6 @n,2 -2 @1b,2 @n,2 @1b,3 7 18 i q 1a @44,3 -28 @44,7 @b,2 -ekiga -6 @4f,8 1a @4d,1 -e @4f,2 1a @4f,5 \
1a @4a,3 -w @4a,2 @o,3 @5,2 @b,3 @z,6 @b,2 @z,b i q 1c @1o,3 -14 @1o,6 d @1z,7 @5,1 @1z,4 1c @10,4 1c @1z,5 1c @1z,4 @1o,7 @1z,9 @z,7 h @z,2 @6n,2 h 18 k \
q 1a 1n @l,2 -1u @7a,4 @8,3 @7i,2 d @2x,7 @4w,1 -f @5l,2 @2x,2 @y,3 q 1a @5g,2 -x @5l,4 7 @5l,3 @n,2 @5l,3 1a @5l,3 h k q 1c @1c,3 -15 @4k,7 @b,3 -6 \
@1n,4 -3 @5,2 1p 1c @1n,4 @3k,7 1o @j,2 -x @j,2 @1l,1 -3 @8,3 7 @17,6 @w,8 @84,4 15 7 p 16 i 1s 1j @rc,1 -4l -ekj8u g 1j @pe,2 -ekjfz g @b,3 -8 @b,7 i 1s \
1k @a,1 -f @c,2 1k @a,1 -5 @2,1 h @b,3 @n,3 @b,2 @n,3 16 i r 1j @p7,1 -1m -ekjn4 g 1j @p9,2 -ekju9 h @b,3 -8 @b,1 h @b,4 g i r 1k @a,1 -f @n,2 1k @a,1 -4 \
@c,2 @b,3 @n,3 @b,2 @y,3 p 16 k 1s 1j @j1,2 @1p,1 h @2c,2 @20,4 @b,2 -8 -elxta g 1j @h9,1 -4 -ely0f g k @2c,3 -g @n,2 @2n,7 @l,1 @n,3 @2n,6 k @2n,l h k \
@2c,3 -g @2c,7 @2n,5 @2y,6 7 p 18 i 1s 1a @1z,1 -29 @21,2 1a @21,5 @b,2 @4o,3 @b,2 @5b,5 1c @5b,4 1c @c,3 h @b,3 -9 @y,2 @b,2 @y,3 18 i r 1a @1o,1 -1n \
@21,2 1a @21,5 @b,2 @2o,3 @b,5 i r 1c @2o,4 1c @c,2 -ej59t h @b,3 -9 @2,1 i @b,3 @5b,3 18 k @2c,3 -1v @2n,9 @4o,2 @b,7 k @2c,3 @5b,3 @2c,5 @b,3 @n,3 \
@2n,6 k @2c,3 -1o @2n,h i k @2c,3 -h @2n,4 @50,2 @2n,c n @1lz,4 q 1j 1u @k5,1 -51 @k7,2 1u @k7,7 @db,3 @ku,7 @uo,1 -w 1v @i,1 g -enbl7 b @kr,a h l q 1k \
@13,2 -15 @13,2 @18,4 b @kr,d @16,2 @kr,3 @5,2 @kr,d h 16 m @1x,3 -1t @1u,1 g 1p @g,1 8 @d,1 c @b,3 -g @b,1 h 1p -enbzg @b,3 m q 1k 1w @b,1 -p @2i,2 1w \
@1c,2 @5,1 a @t,2 -2 @19,2 c @1w,4 @c,1 -x @17,3 @w,1 9 @d,2 9 18 l q 1a @2s,2 -1u @2x,6 @hg,6 h @hg,4 @lz,3 @2s,2 @i3,2 b @2x,6 @n,7 @3k,3 l q 1c @48,b \
@gv,2 @o,3 @gv,5 q 1c @16,2 -y @1b,6 @n,c 18 m q 1a @3g,2 -1v @3g,2 @5,2 @k3,8 @20,6 q 1a @3o,2 1x @4l,2 @45,5 @e,1 d m q 1c @x,2 -q @1m,2 @4n,3 @1r,c \
@oo,3 1x @g,1 -z @5a,2 @5,2 @5a,2 b @15,5 15 9 p 16 l @gs,3 -48 @bj,1 h @gs,2 -5 @gs,1 @h3,6 @b,6 l @gs,3 -h @c,2 1k @a,1 @n,4 @h3,4 @b,6 16 l r 1j @yj,1 \
-1n -ely7k @gs,6 @b,3 -8 @b,3 @10o,2 -elyep h l @h3,5 @gs,5 @h3,3 @l,1 @n,2 @b,6 p 16 m @2c,3 -1u @2n,8 @1z,2 @5,1 c m @26,3 0 @26,4 @jw,3 @h,4 d 16 m \
@20,3 -17 @20,7 @2b,b m @20,3 -g @c,2 1k @a,1 @n,4 @2b,4 @b,3 -4 @b,2 9 p 18 l @gg,3 -2c @1v,2 1a @41,2 @gr,6 @b,5 @4z,4 1c @a,1 -g @c,2 @gr,7 @n,4 1c \
@n,3 i 18 l @gg,3 -1p @gg,4 @4c,4 1a @21,2 @h2,7 l @je,9 @gr,5 @n,3 @b,4 i p 18 m @2c,3 -1w @2c,6 i @4i,2 -9 @4i,2 m @26,3 @4z,3 @26,2 @4z,2 @5g,6 18 m \
@20,3 @4z,3 1a @4c,2 @1d,2 @b,3 -9 @2,1 i @b,3 @4z,4 1c @a,1 -h @c,2 @20,5 r @m,2 @h,1 d 2 z s 5 10 t @3rd,2 -g0 @3rd,2 1c @3rd,2 @8,2 -13 -d1mc9 1c t b \
12 @7,1 -u @2,1 @3ri,3 l @h,5 12 @i,1 1d @8,2 8 10 t @3r1,2 -24 @2,1 @5,3 a @2,1 s t 12 v -cytzx -9 @7,1 j v @3qm,4 p @8,1 -6 12 @3,1 -a w @3,1 u @g,2 10 \
t d -cyusf -2q @3qd,2 o @3qd,2 d -d09cv -e @7,2 t @3q4,3 -4 @3q4,5 @2,1 u @b,3 -f @b,4 -5 @b,2 5 10 u b -d3045 -63 @2u,2 @5,2 -a @2h,2 u @2o,2 -w @2o,2 \
1e @2,1 t @e,2 -15 @8,2 1f @8,2 8 10 u @2r,2 -25 @2w,2 -d1n4t b u @2f,2 j x @9,2 @2,1 k 12 @c,1 -a @2,1 u 10 u @2c,2 -28 -d09r5 p @5,2 f @5,2 @26,3 @7,1 \
-5 @2,1 @26,6 @h,2 -f 12 @i,1 q @2,1 u s 5 15 t b 16 -est3p -7c @2,1 t 16 v -erfbt l @2,1 j v @3bc,2 a -erfq1 @3bh,4 @5,2 @n,3 -2d @2,1 s 16 w @l,1 m \
@n,2 @5,2 a @2,1 k t b 18 v",
  "-erej9 -28 @2,1 j v @3d4,4 q @3d4,6 @1c,3 @3d4,2 q @1c,5 @b,3 @3d4,2 @b,3 -7 @b,1 q b 18 w @1m,1 -2g @2,1 j @5,2 a @5,2 18 w @j,2 4 @j,2 @1r,1 -7 @8,3 \
b @8,2 @w,4 r 8 15 @33,3 @3bg,2 -3f @3dv,2 @3e0,4 p @b,3 -f @3bw,4 @b,3 16 w 14 -erg4b -10 @3c3,2 @5,2 @3cj,3 @b,3 @n,2 @b,5 q t 18 @10,3 -1j @d,3 @3cw,4 \
@1b,5 @b,3 -7 @5,2 18 w @7,2 @1b,2 p @10,4 r @b,3 -g @1b,6 r 15 t d 16 -eq2cf -3j v @3,1 @2,2 j 16 v -eoo69 -p -eq2qp k @5,2 b @5,2 @k,3 -10 @2,1 u 16 \
@9,1 -5 @2,1 v t d 18 @s,2 -z @3ds,2 @5,2 @3dx,3 18 @z,3 @3ds,2 v @3bs,5 @3c0,2 d 18 @i,1 -12 w @3,1 @2,2 k 18 w @14,1 -q @2,1 l @5,2 @1m,2 l 5 15 u @7i,3 \
-71 @7i,3 -estw9 n x @5m,1 t @5,1 k b 16 -eu7o5 -1q @8j,3 @e,2 @2,1 u u b 18 @a,1 -1r @2,1 u 18 @o,2 @d,2 k x @8v,4 r @6k,2 @k,3 -1s @k,3 @w,2 y @3,1 v \
@m,2 8 15 u 16 x -erg4d -2q @2,1 k x @4e,2 a -ergil q @8,1 -6 16 y @4,1 -a @e,2 @5,2 a @5,2 @1l,3 @l,2 -u @4z,2 @54,3 @q,2 @b,3 @5f,2 @b,3 -7 @b,1 r 18 y \
@7,2 -11 @7,2 @x,1 -7 @8,3 b @8,2 @k,4 s 15 u d 16 -ergwv -3l @5y,2 @5f,2 -6 @2,1 w @b,3 -g @2,1 v 16 -erhb5 -5 @2,1 v u @50,3 @62,2 w 18 @n,2 x @o,2 \
@4u,2 d 18 @o,1 -12 @2,1 @e,3 @6g,2 w e z s f @hu,3 v j -cyvkz -8q @382,3 @5,1 -3 @5,2 v @382,4 @b,6 11 w -cyvl1 -y @2,1 k w @c,2 b @h,5 -cyvz9 o @io,3 \
@u,2 -1i @38w,3 @d,1 @38w,3 @15,5 @397,6 12 @10,3 -z @n,5 @10,1 p @b,3 -e @y,6 p 10 t @39a,3 -3m @2,1 v 11 -cxi7d -8 v @3,1 @2,2 l g 11 -cywdj -y @39n,2 \
@e,2 -7 @d,2 t g 12 v @3a1,2 @38a,2 @5,2 b @2,1 l 12 @s,2 @3a3,3 v @382,2 b -cw3u1 d @8,1 8 g 12 @i,1 -z w @1h,2 @n,3 w @n,3 l @5,2 b @5,2 f @ji,3 x @3v,1 \
-43 @2,1 l @5,2 a @42,2 11 -d0a5h -a y @6,1 v @5,1 k u 12 x @2w,2 -u @47,2 @3c,5 @b,3 -e @6,2 @5,2 -5 @5,2 12 y @3z,3 @7,2 @z,1 -5 @8,3 b @k,4 @v,3 10 u \
@3i,3 -3o @2,1 v 11 -cywrt @3i,2 w @b,3 -e @b,5 @2,1 w u g 12 @a,1 -z @2,1 w 12 @45,2 x @o,2 @4j,3 @e,2 -10 @e,3 @q,4 s f @hx,4 @2ti,2 -4o -eooyt p @5,2 \
-4 @5,1 o @b,3 -d @2ud,5 @2u1,3 @j,2 16 w j -eq34z -10 @q,3 @5,1 -5 @5,1 q w @i,2 -f @6,2 @b,5 @i0,3 @2sz,3 -1k @2sz,4 a @16,5 @1e,4 d v @2sw,3 -r @k,5 \
@2t7,9 @v,3 d 18 @1l,3 -1f @1l,3 @5,1 @1w,7 @l,2 r @l,2 @8,2 -j @e,1 @io,3 g 16 v 1i -eopd2 -3q @2ra,3 @5,1 8 -eopk7 d @b,3 @2sm,4 @b,4 16 v @2pb,9 d @b,3 \
-1 @2sm,4 9 @2tx,4 w -eopd3 -1d @2,1 l w @10,2 b @10,2 @8,1 8 16 w 1h -eoprc -s -eopyh d -eoprd 8 @8,3 c @z,3 @5,1 9 @d,2 t g 18 v @2r6,2 -1x @2rb,3 @20,2 \
@5,2 @b,3 @2rm,4 @b,4 18 @2b,5 @20,6 @b,3 @2rm,8 g 18 @26,3 -1f @26,4 @8,3 c @8,2 @3j,5 18 w @3j,6 @29,1 @x,3 @b,3 @3j,2 @b,3 @1j,2 d f @jl,4 @75,2 -4o \
-eq3j9 @7l,3 -4 @5,2 @b,3 -e @7w,5 @b,1 q 16 y @7,2 -11 @7,2 @c,4 r @b,3 -g @6,2 @n,5 @k6,3 @8,2 -1l @8l,7 @b,3 @8w,2 @o,3 -6 @5,2 18 @10,3 -12 @1b,c s \
@n,3 @b,2 15 u g 16 x @3t,1 -3s @69,2 @5,2 b @2,1 m 16 x @61,1 -t @2,1 m @5,2 b @5,2 g 16 -eq3xj -12 @2,1 x 16 y @a,1 -7 @c,2 @5,2 @h,3 u g 18 @10,2 -1m \
@10,2 @5,2 c @1a,2 18 @10,2 -s @2,1 l x @78,3 @73,1 e @7g,2 g 18 y @j,1 -13 @19,1 m @5,2 @q,2 m 18 @19,2 @1v,3 @5,2 c @5,2 z s n @le,4 @2ju,2 -9s @2kd,3 \
-cxiln @2kd,3 @b,3 -c @b,6 o 11 w @7,2 -y @c,5 -cxizx o @b,3 -d @i,2 @b,5 @lk,3 @10,2 -1i @2ld,7 -f @8,2 o @8,2 v @2jd,5 @2j2,6 @b,3 -g @2jo,4 @b,3 12 \
@1i,3 -1c @1i,5 @5,2 w @o,3 -d @o,7 @h,2 -g @8,2 p @8,1 d 10 t p 11 v -cw4tr -45 @2,1 k v @2fw,2 c @2iy,2 @5,2 a @5,2 11 v r -cw580 @2k3,4 @5,1 a -cw5f5 b \
@b,3 @2is,4 @5,1 9 @b,1 c p 11 w @13,1 -1b @2,1 m @5,2 b @2,1 l 11 w -cw581 -u @2,1 l w @o,2 c @z,2 @14,4 c t p 12 @1u,3 -1v @1p,1 @2km,4 @5,2 @b,3 @2kx,6 \
@b,2 12 v @2hv,6 @1u,2 @5,2 @b,3 @2kx,5 @2l8,2 c p 12 w @v,2 -1d @v,1 d @10,5 @b,3 0 @1m,7 12 @2c,3 -16 @27,2 @35,5 @b,3 @3g,5 @2n,3 n @ow,4 @50,2 -4i \
@6z,2 @74,5 @b,3 -d @b,6 p 11 y @7,2 -10 @7,2 q -cyx63 @n,3 @b,3 -e @b,3 @n,4 @pn,3 @8,2 -1l @d,4 -4 @5,2 @1b,4 @73,1 @b,6 12 @1b,7 @10,4 @1b,b 10 u p 11 \
x -cxje7 -3v @2,1 l x @66,2 @5,1 m 11 x @66,4 @5,2 c @5,2 p 11 @f,1 -z y @3,1 @r,2 m 11 y -cxjsh -v @2,1 m y @i,1 b @5,2 u p 12 @13,2 -1l @7e,2 x @8j,4 c \
@8,1 a 12 x @4k,2 -v @4k,2 @r,1 a @8,3 @7k,2 @4x,5 d @2x,3 @1g,1 -1e @1i,2 @5,2 c @5,2 12 @1i,2 -v @2,1 @1n,3 @y,2 n s n @r8,4 @1xz,3 -5e @1x3,5 -enc6l \
@1ya,6 @b,6 v @1xq,3 @1y9,2 @n,7 @b,2 @n,7 d 16 w @10,3 -1e @1za,5 @d,2 @b,3 -h @b,4 @z,3 w @10,3 -q @c,7 @b,3 @n,7 d @sh,3 @1w2,3 -1x @20m,6 d @b,3 @p,8 \
v q 1c @1c,3 @21k,3 @20d,2 d @b,3 @n,6 @b,2 18 w @10,3 -1f @30,7 @1b,b w @10,3 -r @2,1 i @n,6 @b,2 -i @n,4 a @b,2 15 t p 16 v @1op,2 -4b @1op,2 1s -encdq \
a @5,2 @b,3 0 @b,4 9 @1u4,3 v @1o7,2 -17 -elyep c @5,2 9 @1oc,2 @b,3 0 @b,7 @x5,3 @v,2 -1e -enckv d @10,3 @5,1 @dl,3 @6,1 0 @b,6 @5z,3 r -encs0 -18 @10,3 \
@5,1 a -encz5 d w @16,2 -1 @16,2 @b,2 @1b,3 t p 18 @2c,3 -1x @2c,3 @5,1 @2c,3 @2n,5 d @b,5 18 @2c,3 @1c,2 d @2n,a @b,6 p 18 @2c,3 -1g @10,3 @2c,4 w @1b,6 \
@3y,3 e 18 @2c,3 -19 @10,7 @b,3 @1b,2 e @b,5 n @tk,4 q -eoq5n -4s @5o,2 p @5z,3 @8,1 -h -eoqjx q x q 1k @7,1 -e @6s,7 @h,3 -enbzh @tt,3 @7,2 -12 @o,2 @5,2 \
-4 @5,2 @b,3 -e @b,7 @tt,3 @7y,3 -1m @16,a @8,2 q @8,1 e x @7v,3 -s @7v,7 @k,2 -i @1q,1 @u8,3 @7,2 -13 @7,2 @5,2 -5 @1f,1 r @b,3 -f @b,1 s @b,4 s 15 u p \
16 x @49,2 -41 @77,2 @8n,3 @5,2 @b,3 @7c,9 x @7c,3 @77,2 @71,3 @5,2 @b,3 0 @b,7 p 16 y -encdr -1f -eoqy7 m @5,2 c @2,1 n 16 y @j,2 -v @j,2 -encs1 9 y @3,1 \
@5,2 n u p 18 @1r,3 -1n @1r,7 @22,a e 18 @1r,3 @6r,4 @9e,4 x @82,6 @9e,3 e p 18 @1x,2 -1h @2,1 @22,3 d @22,2 18 @1u,2 -w @2,1 o @1z,5"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block066
