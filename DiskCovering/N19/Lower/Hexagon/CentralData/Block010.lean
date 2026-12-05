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

/-! Deterministic central-range partition subtree with 819 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block010
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(1207 / 1600), (1 / 4), (267857142857 / 500000000000)], ![(2653 / 3200), (3 / 8), (117857142857 / 200000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨2613, "1g 1 5 g 0 3wr 4xs 1 9 w 2 76epz5rz cre66i9s 0 1iz 1z4 1 h 1s 2 vj5iyvt 1lf9rta8 2 73bz3gf7 @c,1 2 3oa3va8r 6dp3394w 2 q5chhih 19xtf1ts 2 \
7fmym9u9 @l,2 fgd jr4 1 j 1s 0 f33 @6,2 11 3k 1 13 3k 0 805 9vk 0 ftn jr4 0 38l 3y8 1 x 3k 2 1du3gt55 2jvmu3nk 1 z 3k 2 wvlsc85 @1c,1 0 wkh 13i8 2 \
7h6c24in @16,2 vtx 13i8 0 w77 13i8 1 1t 74 1 1v 74 1 1z 74 1 1x 74 2 7e3l6f5v @l,1 1 21 74 1 23 74 1 25 74 1 27 74 1 b w 1 l 1s 1 15 3k 1 17 3k 1 n 1s 1 \
19 3k 1 1b 3k 0 19b 1kw 1 29 74 1 2b 74 1 2d 74 1 2f 74 1 2h 74 1 2j 74 1 2l 74 1 2n 74 0 1 2 3 4 5 6 -giazh ic -ggx7m 2b @5,2 -10 -gibs2 2c 5 6 -i9ijh \
-1c 7 -i84rj 2d -i855u 17 6 -iax3x -2a 7 -i9jbz 2f @8,1 18 8 4 5 -gfjmx -2o 9 -ggy79 1e -gfk89 16 5 9 -i6r6t -2 -i6rs9 16 9 -i85r9 7 @5,1 18 4 5 a -ge6gd \
-2t -ge78x 15 a -gfl0t a @5,1 16 5 a b -i5e0d 0 @2,1 1b b -i5esx -5 @2,1 1c a b -i6skt -13 @2,1 @b,3 -4 @b,2 3 4 c 6 -gjpjx -ar @29,1 2d 6 -gl44d -11 \
-gjqci 2f c @26,2 -1h @26,2 2h -i9jqa 19 6 -icbod -2e 7 -iaxwf 2j -iayaq 19 8 4 c @2c,2 -2o -ggysp 17 9 -gicrp 9 -gidd5 17 c 9 -i9kbp -5 b -i86cp 18 @2,1 \
1a @8,2 -13 b -i9kx5 19 @2,1 1a 4 c a -ggzl9 -43 -gfltd 16 @5,2 b d -gh0dt 17 @2,1 1a c @2f,3 -1d -i8759 1b b -i6tdd -3 e @3,1 1b @2,1 r a b @c,1 -1u \
@e,3 -i87xt -2 f @c,1 1c @5,1 r 2 3 g 5 6 h -k0q3h -cg @2,1 17 7 -jzcbj 1b -jzcpu 18 6 h -k24nx -2f @2,1 17 7 -k0qvz 1c -k0raa 19 5 6 i @l,1 -2p j -lrxnh \
18 k -lrxnf n -lry1p 1c 7 i @u,1 -m -lqjvj 1a i @x,1 1 -lqk9u 1a 6 i l @y,1 -3v @2,1 n l k -ltc7v l @o,2 @5,2 -p -ltcm5 1d 7 i @1c,1 -m -lryfz 1a i @1f,1 \
2 l @u,2 -lryua o 8 g 5 9 h -jxyqt -4m @2,1 1a h -jxzc9 -2 @2,1 1c 9 h -jzdb9 -16 @2,1 @b,3 -1 l @3,1 1b @2,1 p 5 9 i @o,1 -22 j -lp6at 1b -lqkv9 p i j \
@e,1 -q @g,2 j m -lp6w7 n -lnsq1 o @5,2 1 -lp7ah o 9 i l @14,1 -2l @2,1 p l @r,1 m n @u,2 @2,1 o i l m -jxzc7 -1e -jxzqh o @5,2 2 @5,1 n l @x,2 0 @x,1 n \
m -lqlgn 2 @12,2 g 5 a h -jwlkd -5i j @3,1 1c @2,1 p h j -jwmcx -t @2,1 p j o -jwmcv o -jv86p m @5,2 3 -jwmr5 n a h l -jy04t -2i @2,1 p @5,2 n p @6,2 \
@2,2 h l @u,1 -1i @o,2 q @o,2 l @6,2 0 @6,2 @z,5 5 a i j q @1n,1 -2p @1p,2 @5,2 1 @2,1 o j n -lnt4d -1 r @3,1 p @2,1 d n s @4,1 -c @2,1 c @5,2 c @b,2 i \
@29,3 -1u @29,1 @1a,6 j o -lntwv 1 -lmfqp n @5,2 3 n -lnub5 @2,2 q a i l q @2e,1 -3c @2g,2 @5,2 1 t @3,1 o @2,1 d l n u -lp7ot -e @2,1 d u v -lp7or c \
-lntil o @5,2 -b @5,2 n t @f,1 -10 @h,2 t @h,3 -lp831 @h,4 @5,2 i @3f,3 -2i @3f,3 -jy0xb 3 @3r,3 @2,1 p l o n @24,1 -o @2,1 p @24,2 -2 @26,2 @b,3 -n @b,4 \
-1 @2,1 p 3 g c @af,3 -dp -k3j8d 17 7 -k25gf 1e h @91,1 1a @ai,2 6 h @c,1 -3s @e,4 1f h -k25uq 1b @2,1 19 c 6 i e @u,1 -44 @g,1 o e @a4,2 k @a4,2 k \
-luqsb -q @5,1 1e 7 i @s,1 -l -ltd0f 19 @a9,2 3 e @a7,1 @a9,2 p 6 i f @u,1 -4n @w,2 f @r,2 j @r,2 @5,2 -p -lur6l @w,6 1a i @1o,1 3 f -ltdeq 1a @2,1 q 8 g \
c 9 h -k0rvp -4n @2,1 1a h -jzdwp 0 e @3,1 1b @2,1 p @e,3 -1v @e,3 -k0sh5 0 f @e,2 @5,1 r c 9 i e @ag,1 -26 @g,1 p e @ag,2 m @ag,2 n -lrzfp 1 @2,1 o i e \
m -jzdwn -1d -jzeax o @5,2 2 @5,2 e @ag,2 -2 -lqlux p @5,2 1 @5,2 9 i f @13,1 -2n @15,2 f @10,2 m @2,1 n @5,2 2 @15,3 f @10,2 -1c @15,3 -k0sh3 @15,3 f \
@15,6 -ls013 1 -ls0fd p g c a h e @82,1 -5k -jzep9 q e @aw,2 m @8i,2 p @9,1 1 @2,1 p h e @7b,2 -1h @78,1 m @5,2 4 -jy1bl n @b,3 0 @6,2 @7r,3 @5,1 o a h f \
@s,1 -2k @15,2 f @10,2 m @2,1 o @5,2 2 @5,2 h f @p,2 -1g @u,3 -jzfhr @15,3 @b,3 -1 @10,2 @b,2 @15,3 c a i e @aj,2 -2u w @aj,4 q @12,1 -b x @8,2 @5,1 e e \
n w @a0,2 -f @a5,7 @b,3 -c @b,7 n x @7,2 -10 @c,3 -lqm97 @c,2 p @b,3 -d @b,7 i @3c,3 -2j @ay,2 o @ay,2 @8,2 -m q @2b,2 @2,1 p e o n -lp8hb -q @2,1 q n \
-lp8vl -2 @2,1 q @b,3 -n @2,1 p @b,2 -1 @b,2 a i f q y @2n,1 -3e @2p,2 @5,2 b @2,1 d q z @33,2 @6,2 z v -jzep7 b -jzf3h p @5,2 -b @5,1 o f n y @28,2 -14 \
@28,2 @2d,3 -lqmnh o @b,3 @2o,2 @b,3 -c @b,1 p n z @7,2 -10 @7,2 @c,5 @b,3 -d @b,7 i f o q @3c,2 @2,1 p @36,2 @6t,2 p o q @5p,1 -n @2,1 @b,6 f @3h,5 \
@36,4 y @37,2 @2,1 d o n -lqn1r -10 @2,1 @e,4 z @e,3 e 1 10 3 4 11 @sd,2 -j0 -gl4wy 2h 6 -gmiot -13 @5,1 2i 11 6 -idq8t -1m 7 -iccgv 2k @sa,1 1a @8,2 -2g \
@8,2 2l -iccv6 1b 8 4 11 9 -gjrc5 -2n @sd,1 18 @5,2 8 -gjrxl 19 11 9 -iayw5 -8 @sa,5 @8,2 -13 b -iazhl 1b @2,1 1a 4 11 a -gie5p -43 @sd,2 18 @sd,2 @8,2 \
-10 d -giey9 19 @2,1 1a 11 a b -i9lpp -1g @2,1 @s7,4 12 @3,1 @s7,3 @e,3 -1u @e,3 13 -i9mi9 -1 @2,1 r @5,2 l @5,2 3 4 14 6 -gnx99 -bz -gmjhe 2j @5,2 -14 \
-gny1u 2l 14 6 -if4t9 -1r 7 -idr1b 2n -idrfm 1b 6 -igjdp -2i 7 -if5lr 2o @8,1 1c 8 4 14 9 -gl5wl -2n -gl6i1 19 9 -gmkh1 9 @5,1 1a 14 9 -icdgl -b @2u,3 \
-ice21 1a 9 -ids11 -13 b @6,1 1c @2,1 19 4 14 a -gjsq5 -42 @2u,4 1b a -gl7al -10 d -gjtip 1a @2,1 1b 14 a b -ib0a5 -1k @2,1 1a b 15 @2h,1 0 @2,1 s 15 o \
-i9mi7 k -i9mwh o @5,2 4 @5,2 a b -iceul -2j @2,1 1b b -ib12p 1 16 @3,1 1c @2,1 s 10 3 g 11 6 h -k4xst -db @2,1 17 7 -k3k0v 1h @ks,5 @e,3 -3u @2,1 16 \
@e,2 1i h -k3kf6 1d @2,1 19 11 6 i 12 @e,1 -4a @2,1 o 12 k -lw5cr j @k5,2 @5,2 -q @5,1 1f 7 i @s,1 -j -lurkv 19 @ka,2 4 12 @ka,4 6 i 13 @u,1 -4r @2,1 p \
13 @r,2 i -lw5r1 1f @w,3 @5,2 @w,4 -lw65b 19 i @1o,1 5 13 -lurz6 1b @2,1 q 8 g 11 9 h -k26g5 -4n @2,1 @ks,3 1 12 @3,1 @ks,2 q @e,3 -1w @e,3 -k271l 2 13 \
@3,1 1b @2,1 r 11 9 i 12 @e,1 -2a @2,1 q 12 n -lte05 l @2,1 o @5,2 2 @5,2 i 12 @jw,2 -1c -k0svd p @k1,3 @5,2 12 @jw,2 -4 @jw,1 q @k1,5 9 i 13 @13,1 -2o \
@15,2 13 @15,4 n @5,2 3 @15,3 13 m -k271j -1b @15,3 @5,1 2 -k27ft p 13 m -ltelj @15,2 p @5,2 2 -ltezt p g 11 a h 12 @fh,1 -5l -k0t9p r 12 @jw,2 l @k1,3 \
@9,1 3 @2,1 o h 12 @jl,2 -1g -jzfw1 @jq,4 @5,2 @b,3 -2 @b,6 p a h 13 @s,1 -2m 17 @at,1 r @x,2 13 @13,2 -3 @6,2 @18,4 p h 13 o -k0u27 @18,4 @5,1 4 -k0ugh \
o @b,3 -3 p @c,2 @16,2 @8,2 -l p @f,2 @2,1 p 11 a i 12 q 18 @2e,1 -3n @i5,2 18 @i5,7 -c @5,2 q 19 @1i,1 -10 @2,1 e 19 v -k0t9n @h,4 @5,1 @h,2 @5q,3 18 \
@hj,2 -15 @ho,7 @b,3 -e @6,1 q @im,6 19 v -ls0tn @im,4 @5,1 @c,3 @b,3 @n,4 @b,2 -ls17x q i 12 @ib,3 -2j @ib,3 @2w,1 -1 @2y,3 @b,2 -m @b,4 0 @b,2 12 @i8,3 \
-r @i8,3 -lqng1 0 18 @3,1 p @2,1 e @e,3 -11 @e,5 19 @3,1 q @e,2 a i 13 q 1a @3a,1 -3t @2,1 d 1a @3c,3 -k0tnx @3c,3 -b @5,2 q 1b @3t,4 1b @c,2 a @c,1 q \
@3t,3 @5,2 13 n 1a @2q,2 -16 @2q,1 @36,4 @2v,2 @b,3 -e @b,7 n 1b @7,2 -11 @7,2 @c,5 @b,3 -f @b,7 i 13 o q @6h,1 -2k @2,1 @3i,5 q @b,3 -n @b,3 @6s,1 0 \
@2,1 q 13 o n -ls1m7 -s @2,1 p n 1a @3g,2 @3d,2 @5,2 c @3w,4 @f,1 -11 @h,3 1b @h,2 -ls20h e @5,2 c @5,2 3 g 14 6 h -k6cd9 -ep @2,1 16 7 -k4ylb 1k @fu,3 \
-k4yzm @g8,3 -k7qxp -3x @2,1 16 7 -k6d5r 1m @b,1 1d 14 6 i @o,1 -37 15 k -lxjx7 17 @f1,1 1g -lxjx9 -r 7 i @x,1 y @f3,3 @m,1 6 15 @f1,1 1a -lw6jm q 6 i \
@10,1 -4v 16 @l,1 17 -lyyhp q 7 i @16,1 z -lxkpr @n,3 7 @k,1 1a 8 g 14 9 h -k3l0l -3x @2,1 1a h -k3lm1 3 15 @f9,2 @5,1 r 9 h -k4zl1 -1x @2,1 @e,3 4 16 \
@3,1 @e,2 s 14 9 i 15 @s,1 -2e @2,1 r 15 n -luskl k @2,1 o @5,2 3 @2,1 n i 15 @ed,2 -1a @ed,2 m -k3llz @ei,2 q 15 @ed,2 -5 @ed,1 q m -lut5z 1 @5,2 9 i 16 \
@13,1 -2q @1l,1 r 16 @15,5 -lw751 3 i 16 @x,2 -n -k3m09 q @12,3 @5,2 16 @x,2 -5 -lutk9 @12,4 @5,1 r g 14 a h 15 -k27u5 -5n @2,1 s 15 p @4,1 k @2,1 o @5,2 \
4 @5,2 h 15 @dt,2 -1f @ds,2 @ec,5 @b,3 -3 @e4,2 @2,3 @8,2 -m @5,2 a h 16 @v,1 -2n -k3mel s 16 @18,6 @9,1 4 @2,1 o h 16 o -k28mn -1f -k290x p @5,2 4 @5,2 \
@b,3 -5 @6,1 q @5,2 3 @5,2 14 a i 15 q 1c @10,1 -35 @2,1 e 1c @bl,4 q v -k27u3 @b4,3 q 1d @f,1 -11 @h,2 1d @c,2 b -k288d @h,4 @5,2 15 n 1c @ai,2 -17 \
@an,3 -ltfe3 @an,3 1c @6,2 -g @6,1 r @5,2 -d @5,2 n 1d @7,2 -12 -ltfsd @c,4 @5,2 @b,3 -g @b,7 i 15 @bl,7 @3t,1 1 @40,3 @b,2 -m @bl,7 15 @b4,3 -t @b4,3 \
@aw,1 1 1c @3,1 p @b1,2 @bi,7 @e,2 1d @3,1 q @e,2 a i 16 q 1e @3a,1 -3w @3c,2 @5,2 b @5,2 q @4y,1 -a 1f @56,2 @5,1 e 16 n 1e @2b,2 -h @2b,1 @3e,4 @5,2 \
@b,3 @2r,5 @b,3 n 1f @7,2 -11 @c,3 -lutyj @33,3 @b,3 @n,4 @b,4 i 16 o q @5z,1 -2k @2,1 @3e,8 @9,1 -m @b,3 @6d,1 1 @6q,4 n -ltg6n -u @2,1 q @30,3 1e @30,4 \
@e,3 -12 @e,3 -ltgkx 1 @2,1 q"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block010
