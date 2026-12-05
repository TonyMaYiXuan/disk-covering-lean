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

/-! Deterministic central-range partition subtree with 366 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block001
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), 0, (428571428571 / 1000000000000)], ![(723 / 800), (1 / 4), (267857142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨1221, "15 0 xj 18g 1 1 8 2 32qvpcrf 6dp3394w 0 2f 3k 1 1 g 2 1mg6qdqh 36ujjmkg 1 3 g 0 3jh 4xs 0 21p 2gw 0 3wr 4xs 1 3 w 0 ut zk 1 1 w 2 q5chhih \
1lf9rta8 2 5zc9natb cre66i9s 2 6ny8oxnf @3,2 19j1u0uh 2jvmu3nk 0 8qp 9vk 1 3 1s 0 8df @6,2 7 1s 1 5 1s 2 3dihsbi3 @1o,1 2 6kvht8an @o,1 1 5 w 1 7 w 0 805 \
@l,2 d 1s 1 f 1s 1 9 1s 1 b 1s 2 su90875 @1i,1 0 ho1 jr4 0 har jr4 1 n 3k 0 gxh @6,2 p 3k 1 r 3k 1 v 3k 1 t 3k 2 1p5394f5 @2x,1 0 1 2 -emsjz 1j 3 -97kt5 \
c 4 -eh7h5 r 5 -elf6b e -ek1eh i 2 3 -9hdlb -1j -ev7yn l 3 -9hes9 -2 6 5 -epmvn 11 7 -b4ffd v -eo93t 1b 5 -etukz -1a 7 -b8n4p 1h -er28p 1t 1 2 8 4 -lnmrz \
-52 9 -i6m8f c a -lqfwv i -lruhb c 4 b c -p61vz -6 d -p8v0r b -p7gun 16 c d -sra4r -p -spvyn 1k d -ssop7 -12 e -sraj1 1t -spwcv 11 b a d -pa9l7 -3h \
-p8vf3 1c d -pd2q3 -x -pa9zj 1n a d -svhu3 @l,2 -ssp3h 22 -sraxb 1f d -swwej -2x e -su3nx 2f -su427 1j 8 4 5 -lkutv -63 9 -hzndl s c -jquxl 1g -ljh21 w 5 \
9 -i58ur -2e a -lnnyr 1c -lp2j7 u 9 -i3v2x -v a f -lkvme 1x -ljhnd 1a f -lma6u -1 -lmas9 1b 4 5 b c -p4oib -44 g -p4oi9 s -p4owj 10 c g -qxamp 9 -qxb0z \
1i g -spwr5 -d @5,1 1h b c f -nc36e -2p @y,1 1e @5,2 -4 -nc3rt 1a c f -p4pau f h @7,1 1u -p4pw9 28 f h @9,1 -2j -qxbfa 22 h @9,1 -3 i @3,1 2g @2,1 y 5 b \
a g -p632p -ac -p63gz 1h g -p8w7l -g -p7i1f 1l a g -srbbl 3 h @1j,1 1w -spx5f 1w g h -r03rl -2j -sspw1 1t h -qyplf f -srbpv 24 b a @1l,2 -5e j @1l,1 1q \
@17,1 1z f j -newba -26 -p63va 1w j -ndic9 0 k @c,1 29 -p64gp 11 a f h @1y,1 -2y l @3,1 2b @2,1 x h l @g,1 -x @2,1 z l m -qxc0n 1g -p4q3d 19 @5,2 -8 \
-qxc7t 19 f h k @m,1 -54 -qypzq 10 k n -spxjo 1b -qxbme 1b @5,2 -a -spxqu 1c h k m -p4pw7 -2a @u,4 -6 @u,1 1a k @6,2 5 @6,2 @5,2 -7 @5,1 1b 2 8 6 9 \
-ic8i7 -jz o d -lunm3 o -lt9fz 1a d -lw26j -w -luo0f 1l 9 p -idn2n -21 -igg7j f p d -lyvbf j -lw2kv 1y d -m09vv -1h -lyvpr 2f 6 b o d -pehaj -2r e -pbojx \
1y -pboy7 17 d -pfvuz -2q e -pehot 28 -pd3in 1r o d -syayz -2w e -svi8d 2p -svimn 1l d -t143v -3p e -sybd9 2z -swx73 24 b p d -piozv -65 e -pfw99 2r \
-pei33 1s d -pk3kb -3r e -phatp 35 -phb7z 28 p d -t2iob -4f e -szpxp 3k h -r747j 2o -sybrj 1y d h -rbb4b -6x -t3x8r 10 e -t14i5 2w h -r8irz 30 -szqbz 1z \
8 6 5 9 -i9gk3 -ce o g -lqh3l 1s -lp2xf 1g g -lrvo1 -d -lrw2b 1l 9 o -i59nd -2h f -i6o7q 1b -i6ot5 1a o f -lp3bq 2 -lnpcp 1n f -lqhw6 -1 q -jxwd5 1v \
-lp3x5 24 5 9 -ido9f -8e p g -luosx 2h -ltamr 1r g -lw3dd -b -lup77 26 9 p f -i82s6 -37 -i83dl 1m f -iavx2 5 -i9hy1 1u p f -lrwgm -9 q -jzaxl 26 r -lqihl \
28 @2,1 15 f q -k23h2 -3f -lupli 25 q -k0pi1 8 s -lrx21 2a -ltbmh 17 6 5 b o g -paas1 -bp -p8wlv 1t g -pbpch -h j -nj3mb 27 -pbpqr 21 o g h -r1ic1 -2a \
-su4gh 1y h -r1iqb i t -ssqab 28 @2,1 10 g h -r4bgx -3y -svj0x 24 h u @f,1 m -r2xar 11 u v -su4uq 18 -ssqhf 1f @5,2 -d -su51v 1f b o f j -ngavq -8l \
-p8x06 24 j -newwp 2 t @9k,1 2d m -p7j13 12 -p64nt 1a f j -nhpg6 -4w u @i,1 28 -pabkm 12 j u -ngbh5 -x -nhq1l 14 u @l,2 1a -p7j89 19 m -p8xlj -5 @5,1 \
@4n,3 h t @9n,1 -4q n -r04k4 11 -qyq6u 1c t n -src44 1 @9n,2 @5,2 -a -srcba 1c h t @9c,2 -28 @9h,3 -qyql3 -7 -qyqs9 1b t m -spy53 3 w @c,1 1d @9q,2 @8,2 \
-1k w @f,1 1d -spyc9 1b f h u @1c,2 -6p -r04ra 1c n -r1j4k -9 -r1jbq 1c u n -ssqok -1 @1c,1 1e @5,2 -b -ssqvq 1f h u m -r055j -29 @x,1 1c @5,2 -7 x @2g,1 \
1d -r05cp 19 u m w @a,1 -19 -srcpj 1a @1f,2 4 @1f,2 @b,3 -1k @b,3 @l,1 5 y -srcwp 1a @2,1 l 5 b p g -peihd -gy j -nki6r 2j -pd4b7 23 g -pfx1t -2s j \
-nnbbn 2t -peivn 25 p g h -r5q1d -2s r -swxld 25 @2,1 12 h r -r4bv7 -d @2,1 13 r v -svjf6 17 @5m,1 1g @5,2 -e -svjmb 1i g h -r74lt -5n s -syc5t 27 -szqq9 \
13 h s -r5qfn -b @2,1 14 s v -swxzm 16 @l,2 v -syck2 -e -swy6r 1j b p f j -nkil2 -8x r @5y,1 29 n -pbq50 15 -pabrq 1b j r m -nhq1j -27 -nhq8p 19 m -nj4lz \
-3 @5,2 r @64,2 -2 -p8xsp 1c m -pac5z -6 -pacd5 1d f j s @10,1 -55 -nlx5i 16 s @10,2 13 -pbqc6 1d n -pd4pg -6 -pd4wm 1d j s @10,2 -28 -nj4t5 1b m -nkj6f \
-3 @5,1 1c s m -pbqqf @10,3 @5,2 -5 z -nkjdl 1e -pbqxl 18 p f h r n -r2xp0 -6h @5y,1 1d @5,2 -8 -r2xw6 1e r n -su590 -5 w @c,1 1g @61,1 18 @8,2 -1j w \
@f,1 1g -su5g6 18 h r m -r1jpz -3g x @2g,1 @64,2 1a m x @2j,1 -1h @b,1 19 x @1m,1 5 -r1jx5 1a r m w @a,1 -1c -ssr9z 19 @64,2 6 10 @62,1 1b -ssrh5 l @e,3 \
-25 -su5uf 19 w 11 @p,1 7 @2,1 l 11 @f,1 p @2,1 m f h s n -r4c9g -7h @1r,1 1f @5,2 -9 -r4cgm 1f s n -svjtg -7 @23,2 1h -svk0m 18 n -swydw -1j w @f,1 @8,3 \
h s m x @3h,1 -3f -r2yaf 18 @23,2 6 @23,2 @b,3 -1h @b,3 @3s,1 7 12 -r2yhl 1a @2,1 m s m w @d,1 -21 13 @24,1 1a @2,1 l w 13 @s,1 -e @g,2 13 14 -ssrh4 o \
-ssro9 r 14 -su61k -5 @5,2 m w -r4cuv -2x 12 @q,2 -svkev l w @16,2 -d @q,2 12 @l,2 o -su68p @q,4 @5,1 s"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block001
