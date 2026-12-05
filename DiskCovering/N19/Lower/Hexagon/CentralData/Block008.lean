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

/-! Deterministic central-range partition subtree with 464 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block008
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (1 / 4), (428571428571 / 1000000000000)], ![(723 / 800), (1 / 2), (267857142857 / 500000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨1518, "16 0 xj 18g 1 3 8 2 32qvpcrf 6dp3394w 0 2f 3k 1 5 g 2 1mg6qdqh 36ujjmkg 0 3jh 4xs 1 9 w 1 b w 1 7 g 0 21p 2gw 0 3wr 4xs 2 q5chhih 1lf9rta8 0 ut \
zk 2 5zc9natb cre66i9s 0 8qp 9vk 2 19j1u0uh 2jvmu3nk 2 6ny8oxnf @9,2 805 9vk 1 h 1s 1 j 1s 2 3dihsbi3 @1l,1 1 l 1s 1 n 1s 0 8df @r,2 su90875 @13,1 2 \
6kvht8an @r,2 gxh jr4 0 ho1 @3,2 har jr4 1 x 3k 1 z 3k 2 1p5394f5 @29,1 1 11 3k 1 13 3k 1 15 3k 1 17 3k 1 d w 1 f w 1 p 1s 1 r 1s 1 t 1s 0 1 2 3 -9r7kf \
2g 4 -f0u8f r -f51xr y 3 -9r8rd -9 4 5 -ey2ab 23 6 -bcuu1 27 7 -etvdl 2j -ev9y1 1x 5 -f0vf7 -4b 6 -bh2jd 37 8 -ey32x 3c -ezhnd 2j 2 3 -a11jj -dg 9 -f99n3 \
1m -fdhcf 2a 3 -9zo61 -f 9 5 -f534j 4c 6 -bla8p 4m -f3pcp 3q 5 -f9atv -3f 6 -bo3dl 5e -f7x21 3s 1 2 a 4 b 7 -ihurz -kr -iknwv q 7 c -m1ogb j -m0aa7 2v c \
-m4hl7 -1z -m1oun 39 b 8 -im2hb -3p -iovm7 y 8 c -m5w5n l -m4hzj 3w c -m8paj -2j -m5wjz 4e 4 d 7 c -pli4r -69 e -pk3yl 3s -pipsf 2f c -pob9n -4z e -plij1 \
4a -pk4cv 2r 7 c f -re497 -5v -t5bt7 1a e -t2j2l 3b f -r9xcf 38 -t2jgv 21 c -t84y3 -8t e -t5c7h 5k -t3y1b 35 d 8 c -pppu3 -9o e -pmx3h 50 -plixb 30 c \
-pr4ej -6g e -pobnx 5m -poc27 34 8 c -t9jij -7q e -t6qrx 62 -t5clr 39 c -tay2z -7l e -t85cd 6i -t6r67 3d a 4 5 b 7 -if2tv -ec -igheb 1r 7 g -lxhxt 1a \
-lxic3 2h g -m0b2p -f -lywwj 2p b 7 h -icahi -3u -icb2x 26 h -if3me 6 -idpnd 2a 7 h i -k3i1i -l -lw45y 26 i -k3imx b j -ltbmh 2a -luq6x 19 h i -k6b6e -3k \
-lxiqe 25 i -k4x7d e k l -luq6v 2b -luqe1 1c l -lw4rb -2 -lw4yh 1d 5 b -ikp3n -e9 8 g -m1pn5 3o -m0bgz 2w g -m347l -h -m1q1f 2y b 8 h -igi6u -3y -if47t \
2g h -ihwra 6 -ihxcp 2j 8 h i -k7pqu -z -lyxau 27 i -k6brt h m -lxjbt 2a -lyxw9 1c h i -k94ba -3o -m1qfq 26 i -k94wp l n @c,1 2a -m0cgp 1d 4 5 d 7 g \
-phbm9 -f5 o -nopw3 2w -pfxg3 26 g -piq6p -2w o -nq4gj 32 -phc0j 26 7 g f -r8j69 -36 j -szqq9 27 -t15ap 14 f j p -r7502 -9 -r5qmr 1i -r8jkj -c j p -syck2 \
14 -sycr7 1k p -szr4i -f @5,1 1l g f -rbcb5 -5u -t2jv5 25 f k @l,1 11 -r9y4z 17 k @i,2 12 -szrbn 1l p -t15oy -e @5,1 1m d 7 h o j -nlx5i -92 -nnbpy 17 j \
q -pej9w 13 -pd4wm 1f @5,2 -7 -pejh2 1f o j l -nlxqv -28 -nkjdl 1d @5,2 -4 -nlxy1 1d j l -pd5av -8 r @c,1 1f -pbqxl 18 @8,2 -1e r @f,1 1f -pd5i1 18 h o k \
-noqae -6j @2,1 18 k q -pfxuc 12 @16,2 @5,2 -7 -pfy1i 1h o k l -nncbb -27 @r,1 1e @5,2 -4 -nncih 1f k l -pejvb -c @13,2 1g @13,2 l -pfyfr -1e r @f,1 1h \
-pek2h 18 7 h f j q -r5qtw -6y -r5r12 1h q -r75ec -a @5,2 j q -swydw -a s @7,1 1i -swyl2 18 q -sycyc -1j @8,4 19 f j l t @2h,1 -3f -r4cuv 18 t @2p,1 8 u \
-r2yhl 19 -r4d21 n @e,3 -24 -r5rfb 19 t @1s,1 8 v @c,1 1a @2,1 m j l s @r,1 -24 u -svkev 19 @2,1 m s @u,2 -d @u,2 u w -su61k n -su68p s w -svkm0 -5 @5,2 \
l s @13,1 -2z v -swyzb 1a @2,1 m s @16,2 @q,3 v @l,2 n -svkt5 @q,4 @5,2 h f k @30,2 -8f -r75li 1i q -r8jys -a @5,1 1j k @2x,2 -e s @7,1 1k -syd5i 18 q \
-szris -1k @8,5 f k l t @4j,1 -3e @2r,3 @4b,1 9 x @1j,1 19 -r5rmh n l t @4p,1 -24 -r75zr 18 @e,2 b y @c,1 @e,3 k @2f,3 -28 x @2d,1 19 @2,1 n s x @e,1 -c \
@g,2 x w -swz6g @2f,2 t @5,2 -6 -swzdl t l s @13,1 -30 -sydjr 19 s @13,2 b @2,1 o y @i,2 m @i,2 @5,2 -5 @5,2 5 d 8 g -pljbl -j6 o -nrj0z 35 -pk55f 26 g \
-pmxw1 -2x o -nuc5v 39 -pljpv 25 8 g f -rcqvl -3j -t3yfl 25 f m @a1,1 14 -rbcpf 18 m @9y,2 11 -t15w3 1m p -t2k9e -f -t2kgj 1o g f -re5g1 -5z -t5d01 24 f \
-rcr9v 17 n -t3ytv 28 @2,1 19 d 8 h o m -nq4uu -7d -nrjfa 1a m q -phces z -phcly 1h q -piqz8 -7 @5,1 1i o m l -noqvr -26 -nor2x 1f l -nq5g7 -4 @5,1 1g m \
@8y,2 -e r @7,1 1h -pfymx 18 l -phd07 -1e @8,2 1i @8,2 h o -nsxzq -6o n @13,2 28 -pir6e 1j -pk5jq -8 o n @10,2 -m -nq5nd 1h l -nrk0n -4 @5,1 1i n @x,2 -i \
-phd7d 1j l -pirkn -6 @5,2 8 h f m @6v,2 -67 -r8k5y 1j q -r9yj8 -a @5,1 1k m q -t1638 -h s @7,1 1m -szrpy 17 @8,2 -1j -t16ae 1m f m @6j,3 -26 @6j,3 @22,1 \
c -r766x 19 l -r8kk7 -1i @8,2 1l @8,2 m @5y,3 -1o -szs47 19 s z @b,1 @l,2 o z -sydqx m @2,1 o l s @r,1 -28 @h,3 -r8krd d 10 @c,1 1a -szsbd o h f n @23,2 \
-7v -r9yqe 1l q -rbd3o -a -rbdau 1m n q -t2kno -l @20,1 1n @5,2 -c -t2kuu 1n f n l -r9z4n -24 t @35,1 1l @13,1 19 @8,2 -1h t -pirrt 1l -r9zbt 19 n l s \
@a,1 -1r -t16on @1l,3 e @1i,1 1a l @8,1 -1l s @i,1 1p -t16vt 19 2 a 9 b 11 -iror3 -z6 -it3bj 1f 11 c -ma3uz h -m7b4f 58 c -mbiff -3e -ma49b 5q b -ixb0v \
-6h 12 c -mebkb 2t -mbitr 66 -mh4pb -3v 9 d 11 c -ptxjf -3o -pr4sv 63 c -pvc3v -42 -psjdb 6g 11 c -tccnf -5g e -t9jwt 6o -t85qn 3h c -tdr7v -82 e -tayh9 \
6y -tayvj 3j d 12 c -pwqob -bd -pvci7 6p c -py58r -4c -pwr2n 6v 12 c -tgkcr -64 -tdrm7 74 c -thyx7 -4u -tf66n 7b a 9 5 b -iowsz -c3 11 g -m5xch 3u -m4j6b \
33 g -m7bwx -h -m5xqr 36 b 11 h -ikpw6 -3y -ijbx5 2n h -im4gm 6 -ikqhl 2p 11 h -m3506 -1c i -kajh5 2u -m1r15 28 h -m4jkm -2b i -kby1l 2x -m35ll 28 5 b \
-irpxv -ce 12 -m8qhf 3s -mbjmb 2r b 12 h -inj12 -j -im521 2t -iqc61 6 12 h -m5y52 15 i -kdcm1 2z -m4k61 28 h -m8r9y -2a -m7dax 33 9 5 d 11 g -pocgh -dp \
-pmyab 3b g -ppr0x -r -pocur 3e 11 g -t6rkh -1v f -re5ub 3j -t5deb 27 g -t9kpd -38 f -rfker 3m -t86j7 27 d 11 h o -nuck6 -5z 13 -plk46 28 @2,1 1c o 13 \
@a5,2 -j -nrk7t 1i -nsyl5 -4 13 l -pk653 y @6p,1 1k @5,2 -6 -pk6c9 1l h o -nvr4m -5m -pmyom 27 o 14 -nud5l x @2,1 1g 14 l -plkpj w @i,1 1m -plkpl -7 11 h \
f 13 q -rcro4 -54 @8e,1 1n -rcro6 -a 13 q -t3z84 z @8b,1 1o @5,2 -c -t3zfa 1p f 13 l -rbdp3 -23 @7n,1 1m @5,2 -9 -rbdw9 1o 13 l -t2l93 -m @7z,2 1q @7z,2 \
@8,2 -1l -t2lg9 1q h f 14 -re68m -64 -rfkt2 1e 14 q -t5dsk x @13,1 1r -t6sd2 -e f 14 l -rcs9j -b @10,1 1p @5,2 -9 -rcsgp 1p 14 l -t3ztj -p @x,1 1r @5,2 \
-c -t400p 1s 5 d 12 g -pr5ld -he -pr5zn 3g g -ptyq9 -r -pskk3 3k 12 g -taz9t -2b -t9l3n 3p g -tcdu9 -11 -tazo3 3s d 12 h -pprti -3n o -nx6ah 37 15 -pmza1 \
2c -poduh 1h h -pr6dy -44 o -nykux 3b -ppsex 2b 12 h f -rgzdi -43 -t86xi 2a f 15 l -re6tz 17 @1y,1 1r -rfleh -a 15 l -t5edz y @1v,1 1u -t6syh -d h f \
-ridxy -4i -t9lhy 2a f -rgzyx 1b -t87ix 2f"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block008
