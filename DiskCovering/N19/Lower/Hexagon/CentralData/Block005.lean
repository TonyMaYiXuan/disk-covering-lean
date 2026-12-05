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

/-! Deterministic central-range partition subtree with 814 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block005
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 8), (117857142857 / 200000000000)], ![(2653 / 3200), (1 / 4), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨2577, "19 1 3 g 2 7v0p0sm3 cre66i9s 0 3wr 4xs 1 5 w 2 1x7stch5 36ujjmkg 0 1iz 1z4 1 9 1s 2 7rxy539b @i,1 1 b 1s 2 y821pkh 1lf9rta8 0 805 9vk 0 38l 3y8 \
0 ftn jr4 1 n 3k 2 40l3e3nt 6dp3394w 2 3z1py8zf @3,2 1mg6qdqh 2jvmu3nk 1 7 w 1 d 1s 0 fgd @l,2 f 1s 1 v 3k 0 f33 @9,2 t 3k 2 1kanwzl5 @o,2 r 3k 1 p 3k 2 \
3tnwwrm3 @10,1 0 wkh 13i8 0 w77 @3,2 vtx 13i8 1 1n 74 1 1p 74 1 1r 74 2 r83w6l5 19xtf1ts 0 19b 1kw 1 1l 74 2 7qekp8kx @30,2 v3d 13i8 2 1zwpc35t @2x,2 uq3 \
@6,2 85sb3rcr @2u,2 1j 74 2 zkib2wt @2u,1 2 82pk81zz @l,2 1 2 3 4 5 -g777d gn 6 -hyerd 2j @2,1 1b 5 -g5u81 -20 6 @3,1 2p 7 -hygcd 1c -g5v0h 11 4 5 8 \
-g8lrt -4f @2,1 1d 8 9 -hztbp 1b -hyfjt 11 @5,2 a -hzu49 13 5 8 -g78sh -32 7 -g78sd 1d -g79kx 10 8 @x,2 e -hyh4x 11 7 -hzuwt c @5,1 12 3 4 a 6 9 -hyer9 \
-4e @y,3 -jr0vp 9 -jr1o9 13 6 @6,2 e @6,1 14 @5,2 7 b @6,1 15 @2,1 1f a 6 @14,2 -4j @z,2 @5,2 a @5,1 13 6 7 -jr2gt g @6,1 14 7 b @c,1 9 @8,1 1g b @9,1 -c \
-jr39d 1h 4 a 8 @14,2 -6a @1f,2 9 c @1l,2 @2,1 1e c @9,1 -a @1c,2 8 9 b @a,1 -13 -ljn05 1f @1o,2 @c,2 1g 9 b -jsfg5 -19 @b,4 -9 d @c,2 -ljnsp o a 8 @1r,2 \
-58 @32,2 13 @2,1 1h 7 c @1u,1 -16 @b,1 1f @b,2 -b @1u,1 1g 8 7 b @a,1 -12 @26,3 @a,1 @26,2 1i @b,3 -19 d @3,1 1h @2,1 p @e,2 -10 d @2l,2 @2,1 q 2 3 e 5 \
6 -ed9op -dx -g5vt5 1c 6 @3,1 1g f -g5vt1 1e -g5wll 10 5 6 -edb9t -3c @2,1 1f 6 -g5xe9 1i g -g5xe5 1f -g5y6p 10 e 5 8 @o,1 -4g @o,2 1f @o,2 8 f -hyhxh f \
@6,1 11 @5,2 e -hyiq1 12 5 8 @u,1 -3d @u,2 1g @u,2 8 @6,2 i @6,2 @5,2 g @5,1 11 3 e a 6 @t,2 -4e @y,4 d @y,1 11 @b,3 k b @c,1 12 @9,1 1j f b @9,1 -18 \
@2,1 1j b @9,1 -f @b,2 a 6 @15,2 -4x @1a,4 f @1a,2 6 g b @7,1 m @2,1 1k b @a,1 -i @2,1 1l @b,3 -18 -hyjil @b,3 -h @2,1 1k e a 8 f c @1b,1 -6e @2,1 1h c \
@1o,1 @1d,2 1i @b,3 -15 @b,3 @9,1 -e @b,2 8 @20,3 -11 -jr41x 1i @20,2 @c,2 @2b,3 @9,1 -18 d @c,2 @2,1 q @e,2 -13 @2z,2 1j -jr4uh q a 8 g c @1v,1 -5o \
@1v,1 1j c @1v,4 g c @9,1 -15 @b,5 -hykb5 1k 8 g b @a,1 -10 @2i,3 @a,1 @c,2 @2t,3 @9,1 -18 d @c,2 @2,1 r @e,2 -17 d @f,2 @2,1 r 1 2 h 4 5 i 9 -ga0c5 -h4 \
-g8mk9 11 @5,2 c -ga14p 12 i 9 -i17w5 9 -i18op 13 9 -i2mgl a j @6,1 14 @2,1 1e 5 i 7 -g8nct -4h -g8o5d 11 7 -ga1x9 e @5,1 12 i @cg,2 b j @bi,2 @2,1 1g 7 \
j @9,1 -13 -i19h9 1e j -hzvpd -b @2,1 1f 4 5 k 9 -gbewl -60 -gbfp5 13 9 -gcth1 c @5,1 14 k 9 j @1j,1 6 @2,1 1c j -i2n95 -8 @2,1 1e 9 j -i4111 -13 @2,1 \
@b,3 -7 l @3,1 1d @2,1 r 5 k @1u,2 -57 m -ga2pt 12 @2,1 1f 7 m -gbghp -11 @2,1 1e @b,2 -a @2,1 1e k 7 j @1y,1 -17 @2,1 1f j -i1a9t -b n @21,1 1g @5,1 q 7 \
j -i2o1p -1t l @2f,2 @5,1 r j l @d,1 -10 @f,2 @5,2 p o -i1a9r r -i1ao1 l h 4 a i 9 c @d8,1 -7n @2,1 1e c -jsg8p -9 @2,1 1e 9 c -jtu0l -16 @2,1 @b,3 -8 p \
@3,1 1f @2,1 p i @dy,3 -1v q @dz,2 @2,1 p b q @dz,1 -x @g,2 q @e2,1 q r -ljnsn p -ljo6x m 9 b p @o,1 -2j @13,1 p p s @p,1 @t,2 p s -ll1kl 0 @2,1 p b \
@1c,2 -1m r -jsg8n p -jsgmx m p @x,2 5 @x,2 @5,2 3 @5,2 a i 7 c @e9,1 -5v @ep,2 c @ep,3 @fc,3 -jsh19 -16 p @c,2 @5,1 p c p @eq,2 @en,2 @5,2 r @5,2 i 7 b \
q @j,1 -1v @f8,2 @5,2 r s @3,1 q -ljol9 q b q @k,1 -1q @m,2 @5,2 r o -jr39b q -jr3nl m 7 b p t @m,1 -2k @o,2 t @1g,1 0 @2,1 q p s @v,1 1 @x,2 @5,2 -1 \
@2,1 r b p @v,2 -1q @v,1 l @5,2 5 @5,2 @b,3 6 @16,2 o -ljpdr 4 @5,2 4 a k @59,3 -7s n @5a,2 @49,2 c n @3y,1 -x -jtut5 q @5,2 p r -jtut3 @43,3 9 c l @j,1 \
-2h -jv8l1 q l u @6,1 o @r,2 u @9,1 0 @2,1 p c l @u,1 -1l @r,2 q -jtv7d l l @6,2 3 @6,1 m @5,2 4 @5,2 k 9 b n t @w,1 -2k @y,2 @5,2 0 @2,1 q n @5y,4 q \
@5,2 -1 v @6,2 @2,1 d b n @64,2 -1z @21,2 @14,3 @5,2 n @64,2 4 @69,3 -ll2d3 3 -ll2rd n 9 b l @19,2 -2l w @1f,2 @2,1 d t @2d,1 -c x @2g,2 @2,1 d l s w \
@1b,1 -d -lmg51 d @5,2 d y -ll1kj c -ll1yt o s x @c,1 -10 y -lmg4z d @9,1 n x @6,2 -b @f,2 @5,3 -lmgj9 o b @39,3 -2m @39,7 l r s @21,2 @2,1 r s @24,1 -4 \
@2,1 r @b,3 -n @2,1 q @b,2 -3 @2,1 q a k 7 c n @6t,1 -6n @6v,2 n u @8h,2 @6,2 @5,2 1 @5,2 c n @7x,2 o -jshtr @7s,2 l n @6y,5 @b,2 @6x,2 l 7 c l z @cz,1 \
-2i @s,2 z @d2,1 1 -jtvlp q l @13,2 -1 @18,3 @9,1 0 x @c,2 @2,1 e c @y,3 -23 -jsi81 @13,4 @5,2 @6,3 4 @6,1 m @5,2 5 @5,2 k 7 b n @9d,2 -2k @14,2 @9i,3 v \
@6,2 @2,1 d n s 10 @9f,1 -d @2,1 d @5,2 e @5,2 s v @b,4 v 11 -ljol7 d -ljozh n @5,2 -a @5,2 b @30,3 -2q @9s,3 @1m,2 @3b,4 @9y,1 6 -ljps1 m o s @a4,2 @2,1 \
r s @9,1 -4 @2,1 r 7 b l t w @1t,1 -3d @1v,2 @5,2 d 11 -jsh17 e -jshfh m t @3d,2 -z 11 -jtvln d @9,2 x @6,2 -9 @6,1 n @5,2 -a @5,2 l s w @22,2 -10 @27,7 \
@b,3 -9 @6,1 m @5,4 n s x 11 -ll35n @n,2 m @5,2 @c,3 @b,3 @t,3 @b,5 b @4r,3 -2r t @4n,2 @2,1 r o t @9,1 -m @2,1 r @b,2 -4 @b,2 l @39,3 -n @39,7 @b,b 2 h \
e 5 i f -g7adh -fl -g7b61 11 f -g8oxx g m @6,2 @2,1 1g i f j @qm,1 -13 @2,1 1g j @qm,3 1h f j -hzwhx -13 @2,1 @b,3 -d @b,2 5 i @ss,2 -4u @sx,3 @sp,2 i \
-g7byl 1g m @9,1 -g @2,1 1i i g j @c,1 -12 @pw,1 1h j @c,3 1j g j @9,1 -13 @2,1 1i @b,2 -f @q4,1 1i e 5 k f m @24,1 -63 @2,1 1f m -g8pqh -d @2,1 1f f m \
-ga3id -10 @2,1 @b,3 -c l @3,1 1g @2,1 r k @29,3 -1x n @2a,2 @2,1 r j n @sw,2 -hzxah r @5,2 q @5,2 f j l @g,1 -1u -i1b2d r l 12 @6,1 p @2,1 q 12 @9,1 1 \
@b,2 j l @m,1 -1u @2,1 s l 13 -hzxaf p -hzxop @5,3 7 @5,1 k 5 k g m @3a,1 -66 @2,1 1h m -g7cr5 -g @2,1 1i g m -g8qj1 -10 l @c,2 @5,1 s @e,2 -17 l @f,2 \
@2,1 s k g j n @3h,1 -1x @tq,2 @5,2 r @2,2 j n @3p,1 -16 @3p,1 s n @3,1 q @5,2 g j l @g,1 -1u 14 @14,2 -hzy31 @2k,3 @9,1 -1 @r,2 12 @9,1 1 @b,2 j l @p,1 \
-1x 15 -hykb3 s -hykpd k l @6,2 7 @6,2 @5,2 8 @5,2 h e a i @xs,3 -7p q @xt,2 @x5,2 @xv,2 -14 q @xw,2 @2,1 r f c p @f,1 -1w @f,2 p @3,1 r @2,2 c p @l,2 \
@i,2 @5,2 s 13 -jr4uf q -hyj49 l i f b q @k,1 -2f @r,2 @5,2 s s @6,2 @5,2 b @1c,2 -1v @yh,1 r q @3,1 @u,3 r -jr58p l f b p t @k,1 -2k @1g,2 @5,2 0 @5,2 p \
@x,2 1 @6,2 @5,2 -1 16 @13,2 @2,1 d b p @y,2 -28 @y,2 @5,2 6 @5,2 @b,3 8 @b,6 m a i @zs,3 -6b q @zt,2 @4j,2 c @z5,2 @55,2 1k @z5,2 g c p @d,1 -1w @f,2 \
@5,2 s @k,3 p @l,2 @5p,2 @5,2 s @2,2 i g b @13,2 -1v @j,2 @5,2 u @p,3 @t,2 b @19,2 -1z @m,2 @5,2 t @5u,4 l g b p t @k,1 -2l @m,2 @5,2 0 @5,2 p @x,2 1 \
-jr5n1 s s @3,1 -1 @2,1 t b @1o,2 -1z @x,5 p @6m,4 m @5,2 6 @5,2 e a k f c n @43,1 -7z z @az,2 @4g,2 n u @4h,2 @6,2 @5,2 @4x,3 c @b7,2 -1u @5j,3 @6d,2 n \
@4m,5 @5,2 7 @5u,3 c l @13,2 -2i @s,2 z @be,1 0 x @6,2 -jsimd e l @16,2 -f w @7r,3 e u @f,2 -d @f,1 d @5,2 e 17 -jsimb d -jr4g5 m c @1a,3 -2t @1f,7 @6,3 \
5 @61,2 @66,5 k f b n @7g,2 -2l @74,2 t v @2u,3 e @5,2 e @7d,2 @mo,3 @1m,2 @7,2 @5,2 f @5,2 s @i,2 -e 17 -jr41v e @1s,2 v @6,2 -8 @6,2 17 -ljq6b -9 @5,1 \
n b @3i,3 -2v @1s,6 @3t,4 @29,2 m 13 s @29,2 @2,1 t s @9,1 -6 @2,1 s f @mr,4 @1g,1 -3f @20,2 w @1j,5 @5,2 @1d,3 t x @7,2 -10 @c,3 @3s,1 @1u,3 @b,3 @i,3 \
@b,2 @5,2 m l s @10,3 @o,2 n @2d,4 m w @6,2 @u,2 @b,4 -ljqkl m s x @7,2 @1b,4 @c,3 n @b,3 @6,3 @5,5 b l 13 t @3c,2 @2,1 s t @2v,4 @b,3 -m @b,7 l @3i,3 \
@c,3 @3i,4 t @b,3 -n -ljqyv @b,6 a k g c @hg,2 -76 z @bp,4 n u @ad,4 @5,3 @ac,2 c @hp,2 -1y @gy,5 n @a7,4 @h3,5 l g c l @13,2 -2i @13,2 z @hv,2 x @6,2 \
@10,1 e l u @4,1 -e w @17,2 @9,2 u x @9,2 @6,2 @5,2 e @2,2 c @17,3 -2c @1c,7 @6,6 15 -jr6fj @1s,3 k g b n t @u,1 -2k @19,2 @5,2 0 v @1f,4 @8t,3 @5,1 -d \
@7,2 @5,2 @1g,3 s @i,2 @1r,3 @5,2 e 18 -jr5mz e -jr619 n b @36,3 -2z @1j,4 @1o,3 n @1p,4 m @b,3 -jr6tt l g @8h,4 @z,1 -2m @11,2 @5,2 @14,5 m t @34,2 -10 \
@9,5 x @6,2 -8 @1j,2 @5,4 @8b,4 @8,2 -10 @8,2 @d,5 @b,3 @o,5 -9 @5,2 s @10,3 -11 @n,6 n @1b,5 @b,6 b @2u,3 -30 @2j,1 m 15 t @2p,2 @2,1 t t @2x,1 -7 @b,1 \
t l 15 s @a,1 -m @c,2 s @a,1 @c,2 u @b,3 -n @b,7"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block005
