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

/-! Deterministic central-range partition subtree with 2955 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block019
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (1 / 4), (117857142857 / 200000000000)], ![(1109 / 1280), (5 / 16), (616071428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨9042, "1n 1 9 w 2 1x7stch5 36ujjmkg 0 8df 9vk 1 h 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 1 x 3k 0 wxr 13i8 1 1t 74 2 r83w6l5 19xtf1ts 1 1v 74 0 6nt 7wg 2 \
7l0rnr7l cre66i9s 2 3tnwwrm3 6dp3394w 2 1j7wiaih 2jvmu3nk 2 7mk53lvz @9,1 1 z 3k 1 1x 74 1 1z 74 0 1usp 270g 0 1uff @3,2 gxh jr4 0 xob 13i8 0 2p9 35s 0 \
1v5z @c,2 y1l @9,2 1vwj @6,2 1w9t 270g 1 3r e8 1 3x e8 1 3z e8 1 3t e8 1 3v e8 2 7jhe7wj7 @1r,2 7rxy539b @3,2 7qekp8kx @3,1 0 1u25 270g 2 ywa6e8n @2r,1 2 \
1kanwzl5 @20,2 3wctfiar @26,2 1yk92pth @39,2 d4z fsw 1 3p e8 2 rrhlj4h @2u,2 j 1s 1 11 3k 1 21 74 1 23 74 1 47 e8 1 13 3k 1 25 74 1 27 74 1 49 e8 1 4b e8 \
1 4f e8 1 4d e8 1 43 e8 1 41 e8 1 45 e8 0 1 2 3 4 5 6 7 8 9 -lmg4z 12g -lmgj9 o @5,2 -b @5,2 @b,3 @6,3 @5,5 7 a @7,2 -11 @c,4 -a @5,2 @b,3 -c @6,1 p @n,5 \
6 b 8 9 -ndnoz -12 -ndo39 p @5,2 -c @5,2 @b,3 -b @6,1 o @5,5 b a @7,2 -11 @c,7 @b,3 @6,2 @y,4 c -ndo38 p -ndoad c 5 6 d 7 -lmgxj -2z 8 -ll2d3 q @5,1 d 7 \
-ll2rd -g 8 @3,1 r @2,1 d d 7 a @d,1 -11 @2,1 e @5,2 d @k,3 a @l,2 -lmhbt e @5,2 d @5,1 d 6 d b 8 -nc9x3 -11 -ndohj d @5,2 e @5,2 b 8 -ncabd -g @2,1 d \
@5,2 e e -ncabc e -ncaih c d b a @j,1 -1f f -ndohi e -ndoon c a @6,2 1 @6,1 d @5,4 c b a @s,2 -s @s,2 e -ndovs 1 @5,1 d @b,3 @6,2 @b,3 2 @5,2 4 5 g 7 h 9 \
-lnupf -48 @59,3 @5,1 @4y,3 @b,3 @5w,4 @5,3 p 7 i @7,2 -12 -lnv3p p @c,3 @5,1 o @b,3 -c c -lnv3o p -lmgqd c @8,2 -n @8,3 -lnvat c g b h 9 -nf29f -1f \
@4z,5 @8,2 -o @8,5 h 9 j @a,2 @2,1 e @c,2 b @c,1 d @b,5 d @b,2 c @n,2 b i 9 k @b,1 -1e @d,3 -nf2no @d,3 @b,3 @o,4 @b,2 -nf2ut d i @10,3 -p @n,6 @1b,4 \
@b,2 e @n,4 c 5 g d 7 h @6h,1 -30 @6o,2 @5,2 d f -lmgxi d -lmh4n c 7 h @6k,1 -s @6r,2 h e -lmhbs d -lmhix c @5,2 2 @5,2 d 7 i @r,1 -1e @r,2 e @r,2 i @6,2 \
1 @6,2 @5,4 @k,3 @s,2 -t @s,1 d @5,2 1 @x,2 @b,3 @6,2 @b,6 g d b h @72,2 -1f @77,7 @b,3 @7i,9 h @72,2 -s -ndp2x @77,4 @5,2 @b,3 1 @6,1 d @5,4 c d b i \
@1b,9 d @b,3 0 @b,7 b i @v,2 -t @10,6 d @b,3 @16,3 @b,5 3 4 l 6 m @d4,3 -4b @ch,9 d @e,3 @7j,6 9 n @9,2 @2,1 @77,5 d m a 9 o @b,1 -1g @2,1 @7v,7 @b,2 \
@o,7 c a @10,5 @n,7 @b,2 -p @b,4 @n,3 6 p 8 9 q @c,1 -1e -p4v8z d c -p4vn8 c -p4vud d @b,3 -p @b,7 8 9 r @a,1 -o @n,8 @b,2 @n,2 e @b,4 c p a @10,3 -1g \
@d,7 @1b,5 @b,5 d a @10,a d 9 r s @a,1 -q @2,1 7 @5,2 7 @2,2 @h,2 5 @h,2 l 6 d m 8 f -nc9x2 -31 -nca47 c @69,3 @5,2 8 @6,2 2 @b,6 @n,3 @f2,2 -t @f8,2 \
@f7,5 @b,3 @f8,3 @b,4 d d m @gd,3 -1g @8v,7 @b,3 2 @6,2 @7v,5 m @gd,3 @1b,4 @go,3 c @b,3 @1b,2 @b,3 0 @5,2 6 d p 8 f -p4w1i -1f @27,2 @5,2 1 -p4w8n c \
@b,3 2 @6,1 @b,3 0 @5,2 p @2c,3 @i0,4 @2c,4 8 e -p4wfs @2n,4 @5,1 1 -p4wmx d d p a @v,2 -1h @10,4 @1b,3 @b,3 @1b,9 a @v,2 @1b,4 @10,4 @b,3 2 @6,1 @b,6 4 \
l g m h 9 o @fp,1 -4e @h2,6 d @b,3 @g2,4 @8v,4 h 9 n @hp,8 d @b,3 @h0,4 @b,1 d @n,2 m i @10,3 -1f @hd,8 @1b,4 @b,3 d @hd,2 i @10,4 t @1o,2 @2,1 7 @f,2 5 \
@1e,4 u @r,3 7 @5,2 6 @h,4 6 @iw,2 g p h 9 q @c,1 -1g v -p69tf d @2,1 @8q,6 9 q w @y,4 w @f,1 6 @h,4 6 @h,2 h 9 r @u,2 -p @f,2 @5,2 7 @i,7 9 r @u,2 -q \
@c,2 @5,2 @h,2 6 c -p6a7o @h,3 p i 9 q @2s,2 -1h @1i,2 t @10,5 @j,1 @1z,5 @2x,6 @1z,5 @10,2 -p6aet d i 9 r @u,2 @1i,3 @z,7 @i,3 9 r @u,2 @h,3 @5,2 7 x \
-p69te 6 -p6a0j e @k,2 -8 @k,1 e l g d m @js,3 -33 @ih,7 @k3,5 @ax,7 @k3,8 @ih,3 @k3,a d d m @js,3 @c8,2 @10,6 @b,3 @le,8 m @js,3 @1b,2 @l3,6 @b,3 @lk,3 \
@1b,5 g d p h @ah,2 -1g @ax,6 d @b,3 @6,3 @ax,4 e p h @ah,2 -t @ah,2 @am,5 @b,3 @6,3 @c8,7 i @v,2 -1i @1b,7 @b,3 @1b,5 1 r @6,2 @1e,3 i @y,2 -17 @13,7 \
@b,3 @6,2 e e r @6,1 0 @2,1 e r @9,1 -1 @2,1 f 2 3 y @11q,4 z -ll35n -83 -ll3jx n @5,2 -a @5,1 o @b,3 @6,3 @5,2 -b @5,2 7 a @7,2 -11 @c,4 @h,2 n @b,3 \
@n,4 10 @6,2 @2,1 d 11 -ll3jw b -ll3r1 c 6 b 8 z -ncapn -1e -ncb3x o @5,2 -a @5,2 @b,3 @6,3 z j @6,1 -b @2,1 e 11 -ncb3w b -ncbb1 c b a z k @b,1 -1f @d,7 \
@b,3 -n @b,4 a @b,1 d a @10,3 @c,2 d @n,4 d @b,3 -o @y,7 5 6 12 7 8 -ljpdr -34 @2,1 e @5,2 e @2,1 d 7 8 -ljps1 -i @2,1 e @5,2 e @2,2 12 7 a -ll3y7 -12 \
@2,1 e @5,2 e 13 -ll3y6 e -ll45b c 7 a @j,1 -u @l,2 @5,2 e 14 -ljps0 e -ljpz5 c 6 12 b 8 -ncbi7 -1e @2,1 e @5,2 e 13 -ncbi6 e -ncbpb c b @1f,2 @u,3 @5,2 \
f 14 -ncbwg d @u,1 d 12 b a @m,2 -1f @m,2 @5,2 2 @5,2 @b,3 @6,3 @5,5 b a @1p,2 -u @1p,2 @10,2 2 @5,2 a @6,3 -ncc3l d @5,2 1 @5,2 y @135,4 @6d,2 -4b @65,2 \
o @65,2 z 15 -lmhq3 -m @2,1 @6g,6 h @6s,3 -n @2,1 e @c,5 z 10 @l,1 -n @2,1 @b,3 a @b,1 d 7 i @10,3 -1e @10,7 @b,3 @o,4 -lmi4c @b,3 i @10,5 @n,5 d @b,7 \
@n,3 d g b h @7l,5 @6y,5 c z k -ndpa3 -n @2,1 @6y,6 h @7l,5 @88,7 j @n,9 b i @10,3 -1f @d,7 z k u @p,3 7 @5,2 7 @2,2 11 -ndpoc 4 @h,2 i z j t @i,4 @5,2 6 \
@i,3 @z,1 5 @1n,4 @z,4 6 @z,7 @h,3 5 g 12 7 h @8k,2 -35 @8k,2 @5,2 2 @5,2 @b,3 @6,3 @5,5 7 h 14 -ll4cg @74,4 @5,1 2 -ll4jl c @b,3 @7a,3 @b,5 12 7 i @v,2 \
-1e @10,7 @b,3 @1b,9 i @1b,3 @v,2 @10,4 d @b,3 1 @b,7 g 12 b h @9r,a @b,3 @9r,9 h @9b,2 -u @9b,1 @9r,4 @9g,2 @b,3 @9m,3 @b,4 c 12 b i @1b,a @b,3 @1b,9 i \
@1b,4 @10,6 @b,3 @6,3 @1m,5 3 y @15e,4 z o @7u,1 -4d @7w,8 @b,2 @g4,8 8 z n @8j,a @b,2 @g4,5 c @b,2 m a @10,3 -1g @o,6 d @b,3 @gs,8 a @1b,a d @1b,8 @b,3 \
6 p 8 z q @ir,8 d @b,3 -p @2,1 f @b,5 8 z r @2c,9 @b,8 @n,3 p a @10,3 -1h @o,8 q s @p,3 7 @5,2 7 @2,2 @h,2 @b6,2 d a z r 16 @i,4 @5,2 8 -p4wu3 6 @b6,4 d \
z r @u,2 -p @c,1 7 s @3,2 @2,2 @h,5 l 6 12 m 8 @6s,2 -37 @6s,1 d @5,2 1 @5,2 @b,3 @78,8 m 8 @8j,9 c @b,3 3 @b,7 12 m @ja,3 -1g @jl,c @1m,6 m @ja,3 @1b,8 \
@b,3 @1b,8 6 12 p @2c,3 @9v,2 @2n,b @b,6 p @2n,8 @b0,3 @2n,c p @2c,3 -1h @10,7 @2n,b p @2n,g @m8,7 @162,4 @9j,3 -4h @b5,9 w @h7,1 -o @h9,2 @5,2 @he,4 \
@hv,4 h z n v @a1,3 6 @5,2 8 @5,2 @77,6 n @u,2 -p @z,b d m i z o @j8,2 -1h @jd,4 @1i,8 z o @j8,2 @1z,3 @jd,3 17 -ndpa2 7 -ndph7 d @jg,2 -8 @kf,4 n @x,2 \
@l,3 @12,3 @l,6 @15,1 @l,2 d z n u @d,2 -p @d,2 @5,2 -6 @5,2 @b,3 @6,3 @5,5 @1e,4 @17h,4 z q @3d,2 @e6,2 7 @5,2 @a8,5 @b7,3 z q @3i,6 @f,1 @b6,2 @h,6 h z \
r v @b,1 -o @d,2 @5,2 @z,4 -p4x8c @bo,5 @u,2 @bo,3 @5,2 7 17 -p4wu2 7 -p4x17 d @k,2 -8 -p4xfh d p i z q t @2i,2 -1i -ncawr @2n,6 t @q,2 -5 @q,2 @5,2 -7 \
@5,1 e @v,2 -9 @2e,4 @3r,d @o,1 -6 @o,2 @t,6 q @3s,1 -9 @w,1 f q @x,1 -2 @1u,1 f i z r @1i,3 -13 @1i,4 @u,2 @1t,4 @6,3 @5,5 @2o,5 z r @1i,3 -p @i,7 @1t,5 \
@t,b l g 12 m @ng,3 @f8,2 @dx,5 d @b,3 @b5,3 @dx,6 @nr,5 @az,6 @b,3 @mg,8 12 m @ng,3 @cl,8 @nr,a d m @ng,3 -v @nr,c @b,6 g 12 p @2c,3 @gk,2 @1c,6 @qe,5 \
@dx,7 @2n,g @b,6 12 p @2c,3 -1i @10,4 @15,3 i 13 -p4xmm @3y,4 @5,1 @b,3 p @2n,a @t1,3 @1b,9 1 2 18 4 5 19 7 1a @23i,2 -ab @241,5 @23n,2 o -lnvat d @e,3 \
-p @23w,4 d 9 10 @9,1 -o @2,1 d @b,2 c @247,2 7 1b @l,2 -1e @l,4 c 9 -lp99v @24p,6 1b @u,3 -p @u,6 @15,3 @l,1 -o @2,1 @b,6 19 b 1a @23w,3 -1g @23w,6 \
@247,c 1a @247,9 @c,2 @247,a d b 1b @10,3 @1ni,6 @o,3 k -nggtv -p @2,1 @1ni,6 1b @1b,8 @c,3 9 j @l,1 -o 1c @c,2 @5,1 @1nt,4 @11,2 5 19 d 7 1a f -lnvhy \
-31 @24c,2 @5,2 1 -lnvp3 c @b,3 @24s,4 @5,1 2 @b,2 7 1a @24c,2 -s @25p,7 @b,3 @24n,3 @260,7 1b @v,2 -1e @v,2 @10,5 @b,3 0 @6,1 @1m,5 @n,3 e -lnvw8 @1b,4 \
@5,1 1 -lnw3d d @b,3 0 @263,3 @b,4 19 d b 1a f -nf31y @1kp,4 @5,1 1 -nf393 d @b,3 @1m0,4 @b,4 b 1a @263,a @b,3 @1m0,9 b 1b @1b,3 @v,2 @10,5 @b,3 0 @b,7 b \
1b e -nf3g8 @1b,4 @5,1 2 -nf3nd c @b,3 @1b,4 @5,2 j @c,1 d @2,1 e 4 5 1d 7 1e 9 15 @8i,1 -4q @8k,7 @b,3 @8v,4 -lp9o4 @b,3 1e @97,3 -p @n,8 @b,6 @n,1 d \
@an,3 1f @10,3 -1e @10,5 -lp9v9 @1b,a @b,2 1f @10,3 -q @10,5 @c,1 c @at,7 @b,4 1d b 1e @97,3 -1h @97,4 @9i,6 -o @b,3 -ngh84 @b,3 1e 9 j 1g @b,1 -q @95,2 \
@5,2 7 @9a,7 9 j 1h @ac,3 7 @5,2 6 @h,3 @z,1 @1x3,3 b 1f @1c,3 -1g @2,1 e @1c,3 -nghf9 @b5,5 1i @1o,2 @r,5 @e,2 1f 9 j 1j @1q,4 @5,2 @19,6 @w,3 j @u,2 \
@1q,3 @5,2 @h,8 5 1d d 7 1e @9q,2 -32 @9v,7 @b,3 @a6,9 1e @9q,2 -t @9q,2 @5,2 2 @5,1 c @b,3 0 @b,7 d 7 1f @v,2 -1f @10,3 -lpa2e @10,3 @b,3 @1b,4 @b,4 7 \
1f @bh,3 @v,2 @10,5 @b,3 @bc,2 @b,4 10 @1h,2 @2,2 1d d b 1e @9t,2 -1v @9y,7 @b,3 @a9,6 j @6,2 @2,1 e b 1e @9w,2 -16 @a7,2 @ac,3 k @a1,3 d 1e e j @a,1 -d \
@2,1 e @ad,2 -1 @ad,2 @b,b @6c,3 @1d,2 -1u @1i,3 -nghme 1 k @1i,4 1f f j @f,1 -e @2,1 e @1u,2 -1 @c,2 f j @l,1 -d @2,1 @b,6 b 1f e k @26,2 @1g,2 @23,2 \
@1g,2 d @b,3 -c @b,6 e 1f @23,3 -e @2e,f 0 @y,2 18 4 l 19 m 1a @275,3 -4u @jy,8 @27g,3 1k @c,2 @26n,7 1a 9 n 1l @b,1 -q @d,2 @5,2 7 @i,4 @aj,4 n @u,2 \
@24p,3 @5,2 @27m,8 m 1b 9 o 1m @n0,3 6 @5,2 @10,5 @j,3 9 o @l5,2 @aa,3 @5,2 @c0,8 1b 9 n @u,2 @1z,3 @z,3 x -nf29e 7 -nf2gj @2y,3 -7 @22,4 @12,3 x -nggtu \
@f,3 1c @l,2 -6 @6,2 @b,2 -7 @5,1 @nz,3 -8 n @r,1 e @t,2 19 p 1a 9 q @3a,2 -1v @3f,3 @26o,4 7 -p6a0j d @26o,2 -7 @278,3 q 1k @18,2 -q @18,3 @1d,4 1k @o,2 \
-7 @27c,2 @5,5 @27h,3 q @1h,2 @27k,2 1a 9 r 1l @h,2 -14 @m,7 @b,3 @6,2 d @5,2 -6 @1q,5 r @1r,2 @x,2 9 r @1i,3 @w,2 @l,6 @b,3 @6,3 @w,6 r @x,2 @2,1 e @z,2 \
-1 @z,2 p 1b 9 q 1m @2p,2 -1w @3x,2 @5,2 @42,3 1m @1x,b q @54,2 @11,2 @2x,2 @11,3 9 q @51,3 -14 @51,4 @3t,3 1c @20,6 -p7odu @z,e 1b 9 r @1o,3 @30,8 @1z,5 \
@4t,7 @30,4 d @30,2 0 @3z,4 @1o,3 -15 @o,3 @1o,1 @o,3 @b,3 @z,4 @b,4 @z,3 -8 @3z,4 @z,3 l 19 d m @r4,3 -3h @2bt,3 @rf,7 @2w7,4 @b,2 n @ed,4 m @r7,3 -16 \
@2bw,7 @ri,4 n @7,2 @2,1 e e n @9,1 -d @2,1 e @b,2 -1 @b,2 @bi,3 @fp,4 @sr,4 o @1c,4 1b f n @a,1 -d @fp,2 @1o,2 @fp,4 @b,a m 1b e o @ep,1 -17 @er,2 o \
@1g,4 @b,3 @f2,3 o @fd,4 1b e n @c,4 @23,5 @b,7 @n,4 19 d p 1a f q @jy,2 -p6aly e q @3v,1 -1 @2d6,2 @b,3 -d @b,3 @21,2 -p6at3 e 1a f r @a,1 @c,3 @2dt,2 \
@n,4 @b,2 -e @b,3 @l,1 0 @n,2 p 1a e q @42,1 -17 @2do,2 q @21,2 @2dz,3 @b,2 -d @b,7 1a @2eb,3 @c,3 @2eb,5 @b,3 -e @b,7 d p 1b @2c,3 -1w @1p,1 d @2c,2 \
@1p,3 @b,3 @20,3 @b,5 1b @2c,b @2n,c 1b e q @5b,2 -p6b08 @2n,8 @4o,2 @b,3 @4o,2 -p6b7d f 1b e r @a,1 -e @c,2 @2c,2 0 @n,3 @b,6 @l,1 0 @2,1 e 4 l 1d m 1e \
9 o @un,2 -4w @us,4 @sl,4 @j9,6 @us,d o @i,2 @i0,2 1e 9 n 1g @de,2 @dj,6 -ngh0z d @b,3 @eo,3 @5,3 @b,1 e c n @iw,2 @2,1 e @iy,2 0 @jr,4 1h @j,2 -13 @u,2 \
@z,5 @b,3 @u,3 @5,4 d c n @1x,1 -7 @2,1 @z,6 m 1f 9 o @vz,2 -1u @2i,2 1j @kv,3 @16,7 @2r,2 -7 o @vu,2 @2,1 e 9 o @w8,2 -14 @wd,3 @q,i 1f 9 n @1c,3 -15 \
@27,6 e @b,3 @2d,3 @x,6 @2i,6 @y,1 0 @y3,3 n @1l,3 -14 @z,7 @b,3 @z,j 1d p 1e 9 q @57,3 @k0,2 @5i,8 @gx,4 @5,3 -p7okz e @j1,5 d @j1,2 @i1,4 q @57,3 @21,2 \
@5i,8 @u,4 @z,7 @21,2 -p7os4 @z,6 1e 9 r @1o,3 @j1,6 @p,2 @1z,5 @l0,4 @b,1 @n0,9 @k0,5 @1o,3 -15 @1o,7 @1z,5 @z,8 @1x,1 @1z,2 @z,6 p 1f 9 q @5p,3 -1w \
@30,4 @60,5 @30,g @51,2 -p7oz9 e 9 q @5p,3 @6z,8 1i @z,l 1f 9 r @1o,3 @30,2 @2p,6 @b,3 @6,3 @10,6 @30,6 @y,1 @1z,4 r @1o,3 @z,7 @1z,4 -8 @1z,8 @z,a l 1d \
d m 1e f o @gz,1 -3i @ln,2 @ma,2 @ly,4 @b,2 @ly,3 @b,5 1e @ml,n 1e @ma,3 @12a,2 d @ma,2 @11c,2 @ml,c 1e @ma,3 @12a,3 @ma,4 f @b,8 @y,3 @e6,3 @2c,3 -1w \
@2c,4 @16c,4 o -nghme -c @2,1 d @b,4 e 1f @2c,3 @14x,3 @2n,7 @14x,4 @b,2 @y,3 m 1f @2n,5 @2c,6 @2n,b 1f @ox,b @b,b 1d d p 1e @ma,3 -1x @ma,7 @p8,5 @mw,6 \
1e @ml,n 1e @ml,7 @4d,2 @ln,2 @b,3 @ly,2 f @ml,4 @5b,3 @ma,4 f @ma,2 @c,3 @b,3 @n8,3 @b,4 f d p 1f @2n,8 @rk,3 f q @4o,2 -p7p6e @b,6 1f @rv,7 @a,1 @n,4 r \
@l,1 @n,3 @2n,6 1f @2n,8 @20,4 @p8,7 @2y,3 1f @ox,b @b,b 2 18 y @1xn,4 @2xn,3 -87 @2xn,5 -lmibh @2xy,a @b,2 1a @2xn,4 1l @2xo,2 @2,1 7 @f,2 4 @f,1 d z 10 \
1k @a,1 -o @c,2 @5,2 7 @h,7 7 1b @19,3 -1f 1m @1a,2 @g,6 @1n,3 1c @1o,3 7 @5,2 @x,8 1b z 10 @u,2 -p @2,1 8 @5,2 6 @1w,9 @z,7 6 17 -lmhq2 7 -lmhx7 @306,3 \
-8 @1j,2 @1z2,3 z k 1l -ndpa3 -1g @2bq,2 @5,2 @2yk,6 -ndpvh c z k 1k @2yj,4 @5,2 @h,7 d 1a z j @u,2 @2cp,3 @z,7 5 @z,3 j @u,2 -o @2ey,5 1k @2eg,d @18,2 b \
1b z k 1m @28,2 @s,5 1m @n,4 c @5,2 -5 @5,2 @s,5 z k 1c @d,2 -o @1a,7 @b,3 @1l,9 k @2ca,2 @2,1 e k @x,1 -1 @2,1 e 1b z j @1i,3 -12 @1i,7 @1t,5 @10,7 j \
@1u,2 @10,2 j @10,4 z j @1o,3 @z,7 @1z,6 @b,6 @z,3 @1z,3 @z,5 5 19 12 7 1a @319,2 -3k @31e,3 -lmiim @31e,2 d @b,3 1 @b,7 7 1a @31p,9 c @b,3 @6,3 @330,7 \
1b @v,2 -1e -lmipr @10,4 @5,2 @b,3 1 @6,1 d @b,3 10 @c,2 @2,1 e 7 1b @y,2 -18 @32n,2 14 -lmiww @13,3 @b,3 @333,2 d 14 10 @c,2 @2,1 e 10 @9,1 -2 @2,1 f 19 \
12 b 1a @2bf,2 -1v @2dw,3 -ndq2m @2b9,3 @b,3 @2bk,4 j @c,1 1 @2,1 f j @9,1 -2 @2,1 e b 1a @2ba,2 -18 @2fd,7 @b,3 @33f,a 1b 13 k @z,1 -1g @11,2 k -ndq9r \
-2 @2,1 e @b,3 -c @2,1 e @b,4 f @n,2 @1o,2 -d @c,2 j @c,4 @b,8 -1 @y,2 b 1b 14 k @20,2 @2,1 e k @1n,1 -2 @2,1 f 14 k -ndqgw -d @2,1 @b,3 -1 @2,1 e @n,2 j \
@l,1 -d @2,1 f j @n,3 e 14 j @l,1 -c @n,2 @b,2 @n,3 y @23z,4 z 15 1g @dl,1 -4t -lnwaj 8 @5,2 6 @5,1 @e7,7 15 1h @a,1 -n @c,2 @5,2 @h,5 5 @e4,2 1e z 10 \
@u,2 -o 17 -lnwai @ek,2 c 1g @eq,2 -6 @eq,2 @b,2 @5,3 11 10 @ew,2 @2,1 e 10 @v,1 -1 @fl,4 1h @j,2 -11 @o,5 -lnwhn d @b,3 @u,2 c @5,2 -5 @b,2 @z,3 -9 @z,6 \
e 7 1f z 15 1j @28,1 -1t @2a,2 1j @q,2 6 @q,2 @v,4 c 11 15 -lnwos -8 @2,1 e 15 @1u,5 15 1i @r,1 -11 @2q,3 @q,2 1i @1x,5 @5,5 @w,3 -9 @w,3 -lnwvx -1 @2,1 \
e 1f z 10 @1l,3 -13 @p,7 @b,3 @10,9 10 @1w,4 @2r,2 -2 @2r,2 z 10 @1o,3 -12 @2k,7 @1z,c @z,6 @1z,4 @27z,3 z k 1g @ed,2 -1w @fh,3 -nf3ui @fh,3 @b,3 @fs,4 \
@b,4 @gs,3 @fs,3 @gs,2 -2 @fs,3 k 1h @j,2 @fs,2 @o,3 -5 -nf41n c @b,3 @z,6 @b,1 @z,9 @fs,3 1e z j @1o,3 -13 @1z,j @hr,c @1o,3 @z,6 @1o,2 @1z,c @z,a b 1f \
z k 1j @l,2 -1u @l,2 @q,5 @b,3 -7 @b,4 @3b,2 @30,3 -nf48s -9 @2,1 @30,6 z k 1i @3z,3 @z,7 @b,3 @6,3 @3z,7 @x,1 -8 @z,3 -nf4fx -1 @2,1 @7z,3 j @1o,3 -14 \
@1o,7 @1z,8 @10,2 e 11 j @1z,3 f @30,2 @5y,2 f z j @1o,3 -13 @1z,j @z,2 @1z,3 j @1z,4 5 1d 12 7 1e @jz,2 -3l @k4,3 15 @k5,2 @2,1 e 15 @9,1 -2 @k7,2 @h,2 \
10 @a,1 -d @c,2 @kj,2 -1 @c,2 @b,3 -c @b,4 @n,3 7 1e 14 15 @kc,1 -18 @ke,2 15 -lmj41 -1 @2,1 e @b,3 -c @b,4 -2 @b,2 @n,2 @l1,2 -d @2,1 f 10 @c,4 @b,3 \
@n,3 @b,2 @y,3 12 7 1f @2c,3 -1u @2c,4 @20,4 @b,2 @20,3 @2n,5 @n,2 @2n,k f 7 1f @2c,3 -19 @2n,f @b,3 @n,2 @2n,4 @2c,3 @2n,2 f @b,8 @n,3 1d 12 b 1e @m7,3 \
-1w @m7,4 @lk,3 @mi,8 @b,3 @n,2 @m7,2 -e @o6,3 @mi,g 1e @m7,3 -18 @m7,3 -ndqo1 -2 @2,1 @mi,6 f @b,4 @5b,3 @m7,2 @c,3 j @n,5 @b,4 e @b,2 -1 @n,2 12 b 1f \
@2c,3 -1v @2n,i @n,2 @2c,a @b,a f b 1f @2c,3 -19 @2n,4 @1p,3 @b,3 @oi,3 @b,5 @n,2 @2c,a @2y,8 @b,3 18 y @2g2,4 z o @115,2 -4y @101,5 1l @10t,f z o @11b,3 \
@3cb,8 @11m,c o @gb,4 o @fa,4 1a z n @1i,3 @hb,4 @p,4 @1t,c n @10,4 n @ga,5 n @1o,3 @z,8 @1z,c @z,4 f @z,2 @fa,3 m 1b z o @11q,3 @m9,4 @q,4 @121,c @30,a \
z o @11q,3 @20,5 @121,6 -7 @6,1 e @z,8 @121,2 f @z,2 @20,3 1b z n @1o,3 -14 @1o,6 e @b,3 @10,5 @5,3 @3z,d @1o,3 @z,2 @1o,6 @15z,c @z,a @2jn,3 z q @5p,3 \
@40,7 e @b,2 @3hi,a @3jb,2 -8 -p4x8c e q @12,2 -p4xfh e z q @5p,3 @21,5 @2p,3 @b,2 @z,k 1a z r @1o,3 @3ka,8 @1z,c r @3ji,2 @3la,2 r @y,1 @1z,4 r @1o,3 \
-14 @o,7 @1z,5 @3m9,7 @z,4 e @z,5 p 1b z q @7z,d @30,j f z q @60,5 @1bz,8 @z,8 @3o9,8 @3z,4 1b z r @1o,3 @30,7 @7z,3 @2v,4 @30,f f z r @1o,3 -15 @o,7 \
@1z,a @4y,c l 19 12 m @18s,3 -3n @18s,3 o @194,2 @ho,2 o @9,1 -1 @18s,2 @h,2 n @i,1 -d @4n9,3 -1 13 n @19c,4 n @19c,3 f m @191,3 -19 @191,3 o @197,2 \
@16v,2 @16u,2 @e,3 @3l5,4 n @e,4 n @17w,4 12 m 1b @1u,3 @n3,3 o @jt,5 @b,2 @jt,2 f @b,2 @19l,5 @1x,2 @k5,3 n @n,5 @b,4 f @b,2 @n,3 m 1b @23,3 -19 @19l,2 \
o @18n,4 14 o @jt,4 @b,2 @20,3 @n,2 @2c,2 @19l,2 e @2c,2 @n,2 f 14 n @l,1 -e @n,2 @b,4 e 19 12 p 1a 13 q @44,1 -1w @46,2 q @4i,4 13 q @21,2 -p4xmm f @b,2 \
@49,3 @n,2 r @a,1 @c,2 e r @n,2 -p4xtr f @b,3 -e @n,2 r @9,1 @b,2 e p @4w,7 q @4o,2 @26,2 q @1v,4 @h,2 r @1c3,4 @b,2 @8,3 1 -p4y0w f r @52,5 p 1b @23,3 \
-1x @1r,2 q @4f,2 @1g,2 @2e,7 @4f,2 @22,2 @n,2 @2e,6 @23,3 @2e,d 1b @29,3 @52,2 f @29,2 @1en,4 q @52,2 @20,1 @2k,5 @52,3 r @a,1 -e @2c,4 -1 -p4y81 f @b,7 \
@9,1 @b,3 y @2kk,4 z o @15q,3 -50 @161,j @lr,c @161,n @z,9 f 1e z n @1o,3 @es,4 @1z,g @ks,9 f z n @1o,3 @z,6 @14p,2 @b,3 @mq,4 @155,3 @mq,c m 1f z o \
@15q,3 -1w @15q,7 @161,5 @11,7 o @152,4 @3z,7 @161,n @z,6 @161,3 f 1f z n @1o,3 -15 @1o,4 @19z,6 @10,9 n @10,4 @3z,7 @1o,3 @18z,5 @2y,3 @b,3 @18z,9 @z,6 \
@1z,4 @2lz,3 z q @5p,3 -1y @5p,6 e @b,2 @js,5 -p6bei @491,6 @lr,a @5p,3 -15 @5p,4 @7z,5 @u,1 @js,4 @5,2 -p6bln @mq,6 @lr,6 1e z r @1o,3 @lr,4 @u,4 @b,3 \
@10,6 @lr,f @1o,3 @lr,4 @2n,2 @1o,1 @7z,3 @2t,4 @b,5 @lr,b p 1f z q @5p,3 -1x @7z,9 @w,4 @11,6 q @51,2 -p6bss @3z,8 @5p,3 @6z,5 @8n,3 @b,2 @z,6 @3z,5 \
@z,3 f q @60,2 -p6bzx @7z,3 r @1o,3 -16 @p,7 @b,3 @6,3 @5,4 @30,3 @y,1 @1z,3 @3z,7 @1o,3 -15 @2n,7 @1z,8 @3z,5 @z,3 @3z,5 f l 1d 12 m 1e @ng,3 -3o @nr,f \
@1au,5 @nr,i @b,3 m 1e @ng,3 @187,2 f o @1a7,5 @nr,4 e @b,2 @17k,3 @n,2 @ng,2 @o3,3 n @n,5 @b,4 e @b,2 @n,2 @qe,3 1f @2c,3 -1x @2n,6 f @2n,5 @2y,6 @n,2 \
@2n,9 f @b,b m 1f @2c,3 -1a @2n,4 @1a7,4 @qe,6 @1au,6 @2c,a @qe,7 @b,4 1d 12 p 1e @np,3 -1y @o0,6 f @b,3 @nd,3 @ob,5 @n,2 @o0,k f p 1e @np,3 -1a @n2,2 \
@np,3 @nd,3 @b,2 @nd,3 q @21,2 @b,1 @5b,3 @np,2 @oc,2 @np,3 -2 @o0,5 @b,8 12 p 1f @2n,e @2b,3 @b,5 @n,2 @2c,a @qn,c 1f @2c,3 -19 @2c,4 @20,4 @qn,4 @b,6 \
@n,2 @2c,4 e @qc,5 @qn,b"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block019
