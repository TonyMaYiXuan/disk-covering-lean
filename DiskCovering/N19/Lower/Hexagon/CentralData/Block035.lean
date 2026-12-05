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

/-! Deterministic central-range partition subtree with 970 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block035
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(2653 / 3200), (7 / 16), (117857142857 / 200000000000)], ![(723 / 800), (1 / 2), (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨3039, "17 2 7v0p0sm3 cre66i9s 0 ut zk 1 f w 2 1x7stch5 36ujjmkg 0 8df 9vk 1 t 1s 2 y821pkh 1lf9rta8 0 gk7 jr4 1 1l 3k 0 wxr 13i8 1 35 74 2 r83w6l5 \
19xtf1ts 1 37 74 0 6nt 7wg 2 3tnwwrm3 6dp3394w 1 1n 3k 0 gxh jr4 0 xob 13i8 0 y1l 13i8 2 7rxy539b @1l,1 2 7qekp8kx @3,2 1kanwzl5 2jvmu3nk 1 39 74 1 3b 74 \
1 v 1s 1 1p 3k 1 1r 3k 0 8qp 9vk 0 har jr4 0 yev @10,2 ys5 @3,2 ho1 @9,2 713 7wg 0 zip @19,2 40l3e3nt @1o,1 2 3z1py8zf @3,2 zkib2wt @2i,1 2 1zwpc35t \
@2u,1 2 1mg6qdqh @1f,1 2 82pk81zz @1l,2 85sb3rcr @3,1 1 3d 74 1 3f 74 0 1 2 3 4 5 6 7 8 9 a -lwa45 1lq @2,1 g a b -lwa43 b -lwaid u @8,1 -e 9 @3,1 -b c \
@3,1 r @2,1 h 8 d a b -nnho3 -m -nni2d v -nnho5 -f @8,3 b @8,1 w @8,2 d c @4,1 -b @2,1 g @5,2 b @2,1 h 7 8 e 9 -luwc7 -1z @2,1 s 9 -luwqh 2 @2,1 t e \
-lwawn -q @5,1 v 8 e d -nm3w7 -8 @2,1 s d -nm4ah 3 @2,1 t e -nnign -r @5,1 w 6 7 f 9 -lxool -38 @2,1 r @5,2 6 @5,2 f d -now8l -5 @2,1 r @5,2 6 @2,1 s 7 f \
@1c,2 -1i -lwbax v @5,2 3 @5,2 f @16,2 -9 -nniux w @5,2 2 @5,1 x 5 6 g 8 h @2y,3 -3x -nm3hx @2y,3 @36,4 @8,4 h @31,2 -c @31,2 @36,5 8 i a b -pep83 -l \
-pdb1x w -pep85 -g @8,3 c @8,1 x @8,2 i c @4,1 -c @2,1 g @2,1 c g 8 e @3c,1 -1i h @35,2 @3c,7 8 e -pdbg7 -8 -pdbuh x e -peq0n 1 @5,2 6 g f h @35,1 -3f \
@1o,1 t @5,2 5 @3c,2 f i @17,1 -5 @2,1 t i -pg3sl 5 @2,1 t g @3c,3 -1i @37,2 @5,2 1 @5,2 f @16,2 -9 -peqex y @1b,3 @5,2 4 5 j @7h,4 k -lux4r -6v -ltiyl u \
@5,2 -d -luxj1 u @b,3 -j @b,1 v @5,2 -e @b,1 w 9 c @7,2 -17 @7,1 @c,5 v @b,3 -j @b,7 8 d a k -nm4or -1i -nkqil w @5,2 -f @5,2 @b,3 -j @6,1 v @5,2 -e @b,2 \
d c @7,2 -18 -nm531 @c,4 @5,1 w @b,3 -k @6,2 @y,3 @5,1 x 7 8 l 9 -ltjcv -32 @2,1 t 9 -ltjr5 1 @2,1 u l 9 -luxxb -p @2,1 @b,3 2 @b,2 8 l d -nkqwv -11 @2,1 \
u d -nkrb5 2 @2,1 u @b,3 -r @b,6 v j 7 f 9 m @2w,2 -46 @31,6 w @b,3 -k @6,2 @5,2 -f @3z,3 n -lwbp9 -17 @2,1 i @5,2 b @5,2 f d m @2k,2 -o @2p,2 -nm4ot -e \
@8,3 c @8,3 -f d n @4,1 -c -nnj99 i @5,2 c @5,2 7 f @2u,3 -26 @2,1 u 9 -luybl @35,2 v l @8,1 -q @7,1 v f l -nm5hb -7 @2l,2 w @2l,2 @8,2 -r -nm5vl x 5 j \
@ae,4 @1k,2 -40 @5f,6 x @b,3 -k @b,7 h @54,3 -19 @54,7 @b,3 -l @i,1 y @5,2 -g @b,2 8 i a k -pbxob -1j -pby2l x k -pdc8r -g @5,1 y @b,3 -l @6,2 @b,5 i c \
@7,2 -1b @n,5 -pdcn1 y @b,3 @n,2 z -pdc8t -h g 8 l h @5n,1 -26 @5p,2 h @5p,4 @b,3 -s @2,1 v @b,5 8 l i -pbygv -12 @2,1 w i -pbyv5 2 @2,1 w l @8,1 -u @5,1 \
y j g f h @5a,3 -3j @2n,1 y @51,1 -g m @3,1 d @2,1 h h @57,1 @5e,2 u f i m @1w,1 -5 @2,1 i @2,1 d @3,2 5 @2,1 v g @56,3 -1p @1o,1 x @5,2 3 @53,1 y f l \
-pdd1b -8 @1i,1 z @5,2 2 -pddfl z 3 4 o 6 7 p @gy,1 -af -lz391 y p @dg,1 l @2,1 y 7 p e -lxph3 -q @gp,1 w -lxph5 3 p e -nox13 m @da,2 -nox15 2 6 7 @q,1 \
-2f -nqat1 1k 7 q @i,1 9 @2,1 10 @e,1 m o 6 g @13,2 -28 @13,2 p @ed,1 n @2,1 z g p @ea,2 -p @10,1 y @10,2 p -peq0p n -pg4l5 10 6 g @13,1 -2l -phid1 1m g \
@e,1 b @b,1 1o 4 o j 7 p 9 @9n,1 -52 @2,1 t @5,2 7 @5,2 p d @3w,1 -6 @3y,2 @5,2 6 @5,2 7 p @91,2 -1o @91,1 w l -lwchr 4 @5,1 x p @3v,2 -9 @3v,2 l -nnk1r \
@40,3 j 7 q -lxq9p -3g @2,1 11 q -noxtp m @2,1 11 7 q @u,2 -u -lwcw1 y -lwcht 4 q -nnk1t o @2,1 12 o j g p @5p,2 -3b @1m,2 @1q,2 p i -peqt9 p @2,1 v @2,1 \
6 g @1l,3 -u @1g,1 z @5l,4 z p @5g,2 -9 @5g,2 -pdd1d 3 j g q @x,1 -2p @1o,1 12 -pg5dp o g @1i,2 9 @1i,2 -perlt q 2 3 r 5 6 s 8 t a @j7,1 -a3 @2,1 h @5,2 \
@kr,2 h t @3,1 -d @2,1 u 8 u a -r5ws5 -4 @2,1 g @2,1 d u @3,1 4 @2,1 u s @ks,3 -1j @kn,1 @jh,3 0 @5,1 z 8 e -r4j07 -8 -r4jeh z @5,2 -1 @5,1 10 6 s f \
@19,2 -3n @ks,2 @kr,2 f @13,2 p @13,2 -r7bcl 5 s @km,3 -p @10,2 @15,3 @km,1 10 f e -r5xkn -a @10,2 -r5xkp 0 5 6 v 8 w @t,1 -37 @2,1 v @5,2 3 @5,2 8 x \
@4,1 -3 -sx4c5 v @2,1 3 v @20,3 -o @v,2 @20,5 8 e -svqk7 -8 -svqyh 11 -svqk9 -2 6 v f @t,1 -2t @1x,1 z -syiwl r v f @1j,1 b @2,1 10 -sx54p s r 5 j @4b,4 \
@e5,2 -59 @e5,7 @eg,5 @dt,3 t c @4,1 -e @c1,2 @5,2 e @2,1 h 8 u a -r358d -l @2,1 h @2,1 f u -r4jst 3 @2,1 w s 8 @dk,2 -1p @dk,2 @5,2 @du,2 z 8 l -r360v \
-7 -r36f5 10 @5,2 1 @5,2 j s f t @17,1 -3r @d8,2 @5,2 @dd,2 w @16,3 -5 @2,1 x @2,1 4 s f @13,2 -t @da,5 @5,1 10 f @13,2 -8 @13,1 11 -r4kld 1 5 j v 8 w \
@24,1 -3a @2,1 w w @w,2 @10,2 8 -sucsd -4 -svrct 11 v @20,3 -t -r1rup 11 -r360x 0 8 -sudkx v @2,1 12 j v f @o,1 -2z @2,1 11 @n,1 u v f @i,1 9 @1c,1 12 \
@j,2 3 r o 6 s @dj,2 -9j @dj,2 @56,1 p s @dd,2 @d2,2 10 -r7c55 q 6 s @dd,1 -1r -r8px1 1p s @b,1 d @b,1 1r o 6 v @o,1 -2e @5u,1 1r v @5r,1 c @5r,1 1u 6 \
-szxh1 -1x -syjp5 26 r o j s @bj,2 -3k @2,1 11 -r5yd9 r s p @b5,1 9 @2,1 12 @1x,1 t j s @b4,1 -1t @e,1 1t s @b1,1 a -r5z5t 1w o j v @a,1 -2g -sx5x9 1w v \
@l,1 a -svs5d 1z j @8,1 -1z -sx6pt 28 1 2 y 4 5 z @tr,4 10 -ls5kz -f7 -ls5z9 v 10 -ltk5f -d @5,2 @b,3 -i @b,4 -e @5,1 w 9 c @7,2 -18 @n,5 -ltkjp v @b,3 \
-j @i,2 @n,3 @b,1 w 8 d a 10 -njd4z -1j -njdj9 w 10 -nkrpf -e @5,2 @b,3 -j @b,3 @5,1 @b,2 x d c @i,2 -1a @n,6 x @b,3 -k @6,2 @b,5 7 8 11 9 a -ls6dj -3a \
@2,1 i @5,2 d @5,2 9 a -ls6rt -i @2,1 i @5,2 e @5,2 11 9 @f,1 -19 @2,1 w 9 @9,1 0 @2,1 w 8 11 d a -njdxj -11 @2,1 i @2,1 e d a -nhzrd 0 -njebt i @2,1 e \
11 d @c,1 -r @2,1 w d @9,1 @d,2 x z @u9,4 @3e,2 -4b @3e,2 @3j,5 @b,3 -j @b,7 9 n @4h,3 @c,7 @b,3 -k @6,1 x @b,4 x f d m @3e,2 -1l -nks3p @3u,4 @5,1 x \
@b,3 -k @6,2 @b,5 d n @4h,3 @c,4 -f @5,1 y @b,3 -l @6,2 -nkrph -f 7 f 11 9 -ltkxz -2e @2,1 @3r,5 x @b,3 -r @b,3 -ltlc9 @b,3 f @3l,3 -13 @2,1 x @3l,5 11 \
-nkshz -s @5,1 y 5 z @v9,4 @6h,2 -43 @6m,7 @b,3 @6a,2 y @5,2 -f @b,2 h @6m,3 -1b @6m,4 @c,2 y @6x,5 y @5,2 -g @5,2 8 i a 10 -pakoz -1l -pal39 y @5,2 -f \
@5,2 @b,3 -k @b,4 -g @5,1 z i c @7,2 -1d @7,2 10 -pbz9f @c,2 @1b,3 @n,3 z -pbz9h -g g 8 11 h @32,1 -2f @34,2 h @34,2 @74,1 y @b,3 -t @b,5 @3a,2 8 11 i \
-palhj -13 @2,1 y i -p97bd 0 @2,1 y 11 @8,1 -u -palvt z z @v9,4 @2n,2 -3n @58,2 @5j,5 @b,3 -l @2y,2 @5j,2 h n @4,1 -e @2,1 j @5,2 e @5,2 f i m @28,1 -o \
@2,1 j @2,1 e i @3,1 5 @2,1 x g f 11 @23,1 -1w @20,2 @5f,2 4 @5,1 z f @1u,2 -6 @1u,2 11 -pc01z 4 @5,1 10 4 5 12 @dz,4 13 -lqsln -7v -lqszx v @5,2 -c @5,2 \
@b,3 -i @6,1 w @5,2 -d @5,2 9 c 13 -ls763 -1a @c,3 @5,1 @c,3 c @n,6 @b,4 8 d a 13 -ni05n -1k -ni0jx w @5,2 -d @5,2 @b,3 -i @6,1 x @5,2 -e @5,2 d c @7,2 \
-1b @c,3 -njeq3 @c,3 @b,3 -j @n,6 y 7 8 14 9 a -lqte7 -3j @2,1 k @5,2 e @2,1 j 9 a -lpf81 -l @2,1 j @5,2 f @5,2 14 9 c @g,1 -1a @i,2 @m,2 9 -lqtsh -1 \
@2,1 y 8 14 d -ni0y7 -12 @2,1 z d -ngms1 -2 @2,1 z @b,3 -t @b,3 -ni1ch -2 @2,1 z 12 @dw,4 @3b,2 -4h @3b,1 x @3g,3 -ls7kd w @b,3 -j @b,6 x 9 n @7,2 -1b \
@7,2 @c,5 @b,3 -k @b,7 f d m @3m,2 -1n @3b,2 @3r,5 @b,3 @3r,2 @b,5 y d n @7,2 -1d -njf4d @c,4 @5,2 n -njeq5 -k @2,1 k 7 f 14 9 @3g,1 -2m @2,1 y @3i,2 -2 \
@2,1 z 14 9 -ls7yn -r @2,1 @b,3 @3t,3 f @3i,3 -13 @3i,4 -1 @3i,2 14 @3s,2 @5,2 5 12 @dt,4 @5o,2 -48 @22,3 @6g,4 @b,3 @2d,4 @64,4 h @6g,3 -1d @c,4 -f @5,2 \
@6r,5 @n,6 8 i a 13 -p97pn -1m -p983x y @5,2 -f @5,1 z a -p97pp -k @2,1 k i c @4,1 -f @2,1 j @2,1 g g 8 14 h @2c,1 -24 -ngmdr z h @6d,1 -1 @6f,3 @2m,3 \
@6w,3 -p7txr -3 -p7uc1 z 14 -p98i7 5 @5,1 10 12 @cz,4 @4h,2 -3s @1t,2 @4e,1 -e m -ni05p e @4j,2 h @4p,2 -e @6,2 @2,1 e f i -pama5 -5 @2,1 10 @5,2 5 @5,2 \
g f @1i,2 -25 @49,4 6 @5,1 10 f @1i,2 -5 -p98wh 10 -p98i9 6 y 4 o z 7 p 9 15 -luypx -aa @2,1 i @5,2 d @2,1 j 9 @3,1 -d @2,1 w p d 15 -nm69x -7 @2,1 j 15 \
@eh,1 d @5,2 @3,2 -d @2,1 w 7 p 11 @k4,1 -1v @k3,1 x @5,2 6 @5,2 p @eg,2 -7 -nksw9 @el,3 5 @5,1 z z 7 q @1c,2 -3l @1c,2 -lwdad 7 q @13,2 p @13,2 -nnkud 7 \
7 q 11 -luzif -z @10,1 y @5,2 6 -luzwp z q 11 -nm72f -9 @10,2 -nm72h 5 o z g p h @t,1 -3f @2,1 x @5,2 6 @5,2 p @gj,2 -6 @2,1 y -pddtx 5 g @20,3 -z @v,1 \
10 @gl,3 @5,2 p @gg,2 -8 @gg,1 11 -pc021 4 z g q @x,1 -2t @2,1 14 @t,1 r g q -nksi1 6 @1l,1 15 -pdemh s 4 o 12 @4e,4 @bi,2 -5z @bn,6 y @b,3 -l @6,2 \
-ls765 -e 9 16 -ltlql -d @2,1 k @2,1 e @4q,3 @6c,1 -7 @6g,4 d -nktal 7 @2,1 y 7 p 14 @ay,1 -23 -ls8cx y @5,2 7 @5,2 p 14 -njfin -6 @6l,3 @5,1 7 -njfwx 10 \
12 7 q 9 @17,1 -3q @2,1 y @5,2 8 @5,2 q @16,2 -7 @2,1 z @1a,2 7 q @13,2 -15 @13,1 z 14 -ltmj3 @18,2 10 q @13,2 -8 @13,1 11 -nku35 7 o 12 g p h @24,1 -3k \
@2,1 z h @w,1 6 @5,1 10 p @8j,1 -6 @2,1 16 g @20,3 -15 @8g,2 -njfip 6 p @8d,1 v -pan2p 18 12 g q @q,1 -2y @2,1 17 -pc0ul t g q @i,1 3 @2,1 18 @h,1 v 2 y \
r 5 z @16r,4 @p0,2 -ax @p0,2 -pakp1 -h a @3,1 f @2,1 j t c @4,1 -f @n1,2 @a,2 8 u -r1s91 -4 @2,1 y @5,2 4 @5,2 s 8 @mw,2 -1x @ov,1 z @5,2 3 @mw,2 8 11 \
-r1t1j -5 -r0evd 11 @5,2 3 @5,2 z s f t @16,1 -3x @7j,2 @5,2 @o7,2 y f -r36th -5 @2,1 13 s @o1,3 -z @7g,2 -palhl 3 f -r1t1l v @2,1 15 5 z v 8 w @1q,1 -3f \
@2,1 z @2,1 3 8 -sszt1 x @2,1 13 v 8 -r0eh5 -z @m,1 14 -st0ll y z v @16,1 -20 -suedh 21 @x,2 5 @b,1 24 r 5 12 @3k,4 @f4,1 -6a @f8,3 h t @3,1 3 @2,1 11 8 \
u -r0f9p -4 @2,1 11 @2,1 3 s @f4,3 -15 @ez,1 11 @f4,5 8 -qz1ht -3 @2,1 16 12 s f @x,2 -30 @2,1 10 @el,2 -r1tu5 x s f @5s,1 0 @2,1 17 -r0g29 y 5 12 v \
@16,1 -2d -srmtp 25 v @u,1 1 -sq91t 28 12 v @o,1 -22 @b,1 27 -srnm9 2 y r o z s p @41,1 -8b @aw,1 13 -r4ldx u s p @bb,1 6 @2,1 15 -r37m1 v z s @e,1 -1v \
@e,1 1z s @b7,1 7 @b,1 22 o @3i,3 -2j @3i,1 22 -suf61 7 z -svsxx 2 @5,1 2d r o 12 s @29,1 -4e @1l,1 23 s @7h,1 3 @26,1 26 12 s @7v,1 -1y -r38el 26 -r1ump \
3 o 12 -st1e5 -d @20,1 2d 12 -sufyl 5 -st26p 2i"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block035
