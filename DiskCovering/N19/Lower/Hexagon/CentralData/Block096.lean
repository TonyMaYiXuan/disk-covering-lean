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

/-! Deterministic central-range partition subtree with 1287 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block096
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), (1 / 2), (428571428571 / 1000000000000)], ![(481 / 400), 1, (642857142857 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨4086, String.intercalate " " [
  "23 0 k3 m8 1 3 4 2 3f1v866h 6dp3394w 0 xj 18g 1 5 8 2 32qvpcrf @9,2 2f 3k 1 9 g 2 1mg6qdqh 36ujjmkg 0 21p 2gw 0 3wr 4xs 0 ut zk 1 h w 2 q5chhih \
1lf9rta8 1 j w 2 6ny8oxnf cre66i9s 2 19j1u0uh 2jvmu3nk 0 8qp 9vk 1 b g 2 1i553lft @9,2 367 @u,2 3jh 4xs 2 76epz5rz @l,2 3oa3va8r @1i,2 79l 9vk 2 7v0p0sm3 \
@9,2 40l3e3nt @9,1 2 1x7stch5 @1l,2 6wb @x,2 x 1s 2 7rxy539b @f,1 1 z 1s @20,2 @13,1 2 3z1py8zf @u,2 ept jr4 0 2vb 3y8 1 1t 3k 1 11 1s 1 l w 0 1iz 1z4 2 \
7fmym9u9 @u,1 0 805 9vk 2 vj5iyvt @2f,1 @2i,2 19xtf1ts 0 8df @9,2 73bz3gf7 @1o,2 y821pkh @c,1 0 f33 jr4 0 fgd @3,2 ftn @3,2 38l 3y8 2 85sb3rcr @1r,2 1v \
3k 0 uq3 13i8 0 v3d 13i8 2 1zwpc35t @2c,2 19b 1kw 0 vtx @c,2 w77 @3,2 gk7 @u,2 gxh jr4 1 n w 1 7 8 1 d g 0 9d 8w 0 2ez 2gw 0 4nb 4xs 0 50l @3,2 93z 9vk 0 \
2s9 @c,2 5dv @9,2 5r5 @3,2 1w9 1z4 0 9uj @f,2 a7t @3,2 1 2 3 4 5 -flwr3 6s 6 -a83kp 9b 7 8 -fdij7 6a -faq6x 5u -fhq8p g 5 -e1q1b -dk 6 -agizd e9 -for2x \
5r 4 5 9 7 a -j1iq7 -ih -mjxu7 2o -mo5jj 1k 7 b c d -q0ydn 1p -py5n3 73 -q2cy7 -4k c d -tjdhn h -tgkr3 7i d -tks23 -52 -thzbj 7o b -q6knj -8f e d -tm6mj \
39 -tksgf 7u -tozrj -59 9 7 8 a -ivxn7 -3o -mecr7 3l a -it5ax 2s c f -ma5ue 40 -m8rvd 37 -mbkex -3 8 -mikgj -7p a -ixd09 6z -mfs49 3y 7 8 b -pwrv7 -9e c \
g -tdsep 3z -tce8j 3w -tf6z7 -13 b c f -pskye h -pr6zd 3f f -ptziu -c -psljt 3k c f -tb02e -2a h -riejd 3q -t9m3d 2f f -tcemu -33 -tb0nt 3v 8 b -q0zkj \
-cq -tjeoj 3s b e -pve3d 3x -py789 3b e f -tdt7a 11 -tcf89 41 -tf7rt -q 5 9 -l2k9b -w6 i b -qascv 6x -tt7gv 2p -s3ehb 1w 9 i 8 -mldlf 4e -mil95 7g -mplax \
-m i 8 -tm7tf 0 b -q10d5 8k -ti0wp 4c 8 -tp0yb -69 -tm8m1 9a 3 4 j 6 7 k -6hb1t -12p -9zq5t 3s -a3xv5 3b 7 l c m -bo4ki n -bmrsh 54 m -bqxpe -1q -bo6cx \
5b c m -f6joi -4m n -f3sbt 5j o -db7ld 2s -f2f5d 2g m -f9cte -7d n -f6lgp 5q -f58a9 2w l e m -bsc9u -96 -bpkxd 5i -bv5f5 -1v e m -fardu e -f801d 5z m \
-fc5ya -2c -f9elt 68 6 7 p k -6d83l -ju -9vn7l 4j k -6bwpd -a c q -9q43t 4w -9q5ox 2a q -9sx8p 1q -9rk9d 2e p -9zuwx -7t k -6epu9 4m -9x4y9 4y 7 p l c r \
-bk1mh -82 s -9rh35 2k -bion5 2k r -blg6x -1b -bk37l 2n c r o -d9um1 -1h -f1261 2l o t -d8hmp 6 @2,1 1z t u -ezp6l r -eybep 1g @5,2 j -ezpz5 1h r o \
-dcnqx -54 -f3vax 2m o -dbarl b v -f13r5 2q @2,1 22 l c q s @24,1 -bf -bhbnt 2p s -9or4h -6 t w -bek3x 2t -bd6c1 1b -bfyoh r q s -9rio9 -3d -biq89 2q s \
@2o,1 -3 v @c,1 2u -bhd8x 27 c q o t x -d74n9 -69 -d5qvd 1e @5,2 n -d75ft 1f t x -ewxmt -l y -ewyfd 1g @2,1 1i x -eyc79 -x -eyczt 1i o t w -d5rnx -3m z \
-d4dw1 1d @2,1 1j @8,2 -t -d5sgh 1f t w y -evknh -j @2,1 1k y -evlg1 -3 10 -eu6vl 1k @5,1 13 w y -ewz7x -1z @2,1 @e,3 -2 @2,1 1l q o v -d8j7t -6w -d9xs9 \
25 v x -ezqrp r @1i,1 1k -ezqrt m o v w -d768d -25 @1c,1 1h w -d8kst r -d770x 1i v w -eydsd -o y -ex00h 1k @2,1 1m @8,2 -x -eyekx 1l p l e -bo9c1 -gn \
-bpnwh 45 e r -f59vd w o -dcpc1 31 -f3ww1 2t r -f6oft -1o -f5bgh 38 l e q -bljd5 -6v s -9sytt 2s -birtd 2w q -bmxxl -19 -blky9 2y e q o -dbccp -1s -f2jwp \
2y o 11 -d8ksx 5 -d9zdd 2c 11 w -ezsct t @1j,1 1n -ezscx q q o -dcqx5 -42 -f3yh5 31 o -dbdxt a -f2lht 38 j 6 -acd9t -x8 i l -bxyk1 7f 12 m -fdkiq 40 \
-fc7qp 6j -fgdo1 -2l l -c269d 4 -fj6sx 40 6 i p -a42m9 -9d -a1cnl 52 -a6vrl 42 i p l -bsh1d 9 12 -f9hkx 56 -faw5d 4n l 12 -boci9 -3m -bpr2p 4z 12 q \
-f5d1l w -f4029 3j q -f866h 1n -f5emp 3v p -ff3up -bp l -btys1 74 -fazbl 6c 4 j 9 7 a c m 13 -gxr8i -14v t -ioysi 27 @2,1 1o n 13 -guzvt 25 -im7ft 2g 13 \
-gtmpd k t 14 -ijfot 2l -ijghd 1l -iku9d a m 13 -gz5sy -a3 -iqdcy 27 n -inm09 41 13 -gv19t 35 -im8tt 2m c m 15 t 16 -kerrx -av -kde02 38 16 -kg6cd -1l \
-keski 3b t 16 -m5zbx -2n -m4lk2 3e 16 -m7dwd -1q -m604i 3f n 15 t -kc0fd -w -kdezt 1s t 17 -m37z9 t -m38kp 1q -m4mjt 3 15 t 14 -kan8t -14 -kao1d 1o 14 \
-kc1t9 7 @5,1 1q t 14 -m1ust -u -m0h0x 1r 14 -m39d9 5 -m1vld 1s m 15 v -khkwy -cv @2,1 1q v @1f,2 l @1f,1 3j 16 -m8sgt -1t -m7eoy 3l n 15 -ketk9 -u \
-m6149 2m 15 v -kc1td u -kdgdt 1y v -m39dd u -m4nxt 1z a e m -it6hu -fy n -iqf55 6h -ip1yp 3b m -iul2a -66 n -irtpl 6s -iqgj5 3h e m 15 -kke1u -9f -ma71e \
2b n -m7fop 4s 15 -keuy9 3m -m62i9 2u m -md06a -9x n -m8u95 7f -m7h2p 3u 7 b c m 18 t 16 -nx6vx -gz -nvt42 3i 16 -nylgd -1v -nx7oi 3l t 16 -poefx -2t \
-pn0o2 3p 16 -ppt0d -21 -pof8i 3r n 18 t 17 -nufj9 -r -nt1k9 1s -nvu3t 1 t 17 -pln39 y -pk949 1w @5,2 -2 -plnop 1y 18 t 14 -nt2ct -2x -nrokx 1u @5,2 2 \
-nt35d 1w t 14 -pk9wt -u -piw4x 1x @5,2 0 -pkapd 20 m 18 v @1r,2 -e8 @1r,1 3o 16 -o000t -1y -nym8y 3r v @1r,2 -31 @1r,1 3u 16 -pr7kt -24 -pptsy 3x n 18 \
-nx8o9 -p -pog89 2t 18 v 14 -nugx9 10 @1c,1 1y -nvvht 2 v 14 -ploh9 10 @19,1 22 -plohd -1 c m h t 16 -rflzx -em 19 -re87z 3u -rcu1u 1y 16 -rh0kd -44 \
-rfmsi 3x t 16 -t6tjx -30 19 -t5frz 41 -t41lu 21 16 -t884d -4e -t6uci 44 n h t 17 -rcun9 -m -rbgo9 20 @5,2 -6 -rcv8p 22 t 17 -t4279 -x -t2o89 23 -t427d \
-8 h t 14 -rbhgt -u -ra3ox 22 @5,2 -4 -rbi9d 24 t 14 -t1agd -v -t1b8x 26 14 -t2p0t -6 @5,1 28 m h v @1u,2 -ft @1u,1 40 16 -rif4t -2a -rh1cy 44 v @1r,2 \
-39 @1r,1 48 16 -t9mot -2h -t88wy 4b n h -rfns9 -j -t5grt 31 h v 14 -rcw19 18 @1c,1 26 -rcw1d -4 v -t2p0x 18 -t43ld 24 b e m 18 11 -o1ele -j9 @2,1 1t 11 \
@4d,2 n @4d,1 41 -psm5e -28 n 18 -nyn8p 3i -ppusp 2u 18 -nxa29 17 -pohm9 32 m 18 -o2t5u -b7 -pu0pu 2h n -pr9d5 5p -ppw6p 49 e m h @x,2 @27,1 -b2 @27,1 47 \
-rjtpe -2e @8,2 @24,1 t @24,1 4g -tb19e -2m n h -rh2cp 44 -t6vc9 33 h -realt 1f -t5i5t 3e m h -rl89u -cs -tcftu 2n n -t9oh5 6f -t6wq9 4u 9 7 p a c r 13 t \
1a -gqv5h -qi -gqvy1 1j -gs9q1 e t 1a -ii2ph t -ii3i1 1m 1a -ijh9x c @5,1 1n 13 t u -gpi65 -3a 1b -gpiyp 1j @2,1 1h u -gqwql -10 @5,1 1k t u 1c -igpq5 -o \
@2,1 1i 1c -igqip 4 -ifby9 1j u -ii4al -14 @8,2 1n @2,1 1j r 13 -gtoah -79 v @19,2 2s -iji2h 1o -ikvuh c 13 v u -gsbb1 -1l -gqxj5 1m -gsbb5 h v @u,2 v \
-ii535 1p u -ijiv1 f @5,1 1r c r 15 t 1a -k9a9h -8b 1d -k7whl 1o @2,1 1i 1a -kaotx -18 -k9b21 1q t 1a 1e @f,1 -r -m0hth 1i 1e @f,1 a -lz41l 1j 1a @8,1 \
-1c -m0im1 1t 15 t u 1d -k7xa5 -3c @2,1 1j 1d -k6ji9 6 @2,1 1l @b,3 -19 @2,1 1k 1d -k7y2p 7 @2,1 1m t u 1e @a,1 -2a -lz4u5 1l 1e 10 @m,1 7 @2,1 12 -lxr29 \
m @e,3 -1e @e,1 1m 1e @o,1 9 -lz5mp 1o r 15 v @23,2 -84 -kapmh 1r -kc3eh a v 1a -m1wdx y @1u,1 1v 1a -m3ayd 7 -m1x6h 1y 15 v u -k9bul -3g -k9cn5 1t u \
-kaqf1 d @5,1 1v v u -m0jel -u @13,1 1w @5,2 b -m0k75 1z a c q 13 t x 1b -go56t -eb @2,1 1j 1b -go5zd 1 @2,1 1j x 1b -gpjr9 -10 @2,1 @b,3 2 @2,1 1k t x \
1c -ifcqt -26 10 @3,1 1l @2,1 11 1c 10 -idyyx -10 @2,1 13 @5,2 k @2,1 12 x 1c -igrb9 -27 @j,2 1c -ifdjd 3 @2,1 @72,3 w 1b 10 -gms7h -5e @2,1 12 @5,2 j \
@2,1 13 @b,2 1f -glefj -15 -glett s -glefl c @8,3 j @8,1 t @5,2 b @5,2 w 1b -go6rx -2y @2,1 1n 1b -gmt01 -1 1g @3,1 1o @2,1 15 t w 1c 10 1h -gldn1 -3c \
-icl71 u -idzrh 9 10 1i @6,1 l @8,4 @h,2 1f -iclzj -14 -icmdt t @5,2 b @5,1 u @b,3 -9 -ib7td v @5,2 a @b,1 v w 1c 1g @s,1 -35 @2,1 14 @5,2 l @2,1 15 @b,2 \
-iclzl -15 -ie0k1 15 @5,2 l @5,1 16 q 13 v x @4c,1 -8w -gpkjt 1n x -gqybp k @5,1 1o v x @3t,1 -r 1c -igs3t 1q @3r,1 1o x -ii5vp -16 @7,1 1s 13 v @30,3 \
-3v @30,3 -go7kh 0 @2,1 1p w -gplcd -11 @8,2 1p @2,2 @20,3 -ifebx -2d @2,1 1p 1c @1m,1 1 @2,1 1s w -igswd -16 1c -iff4h 1t @2,2 c q 15 t x 1d 10 -k55qd \
-ai -k6kat 12 @5,2 l @5,1 13 @b,2 1j -k56iv -10 -k3scp v -k56ix 8 @8,3 m @8,1 w @8,1 7 x 1d @l,1 -2d @2,1 1o 1d -k6l3d 4 @2,1 1p t x 1e @10,2 -2b @2,1 13 \
10 -lwdad n @2,1 13 @b,2 @x,2 -z @x,1 x @x,2 10 -luzih n -lwe2x 15 x 1e @10,1 -2j -lxrut 1q 1e @e,1 5 @b,1 @bk,3 w 1d 10 1k @5q,1 -5q -k3sr1 v @5,2 9 \
@5,1 w 10 1l @4,1 -9 @6,2 @2,1 8 @k,2 1f -k3tjj -14 -k2fdd v @5,2 a -k3txt w @b,2 -k2ez3 -9 @b,1 x @b,2 9 @5,2 w 1d 1g -k57bh -3d @2,1 15 @5,2 n @2,1 16 \
@b,2 -k3tjl -15 @2,1 16 @5,2 o @2,1 17 t w 1e 10 1m @1h,1 -3k @2,1 x @1l,2 10 -lv0b1 p @2,1 16 @e,2 @1f,2 -15 @1a,2 @p,1 9 @8,2 -ltmj3 q -ltmxd z -ltmj5 \
8 w 1e @1c,1 -2n -lwevh 1v 1e @19,2 2 @2,1 19 -lv13l p q 15 v x 1d -k7yv9 -8t @2,1 1p @4o,2 5 @2,1 1r x @8,1 -1b -k7znt 1w v x 1e @7,1 -r @43,1 1r 1e \
@f,1 7 -lxsnd 1u x -lz6f9 -1g -lz77t 21 15 v w 1d -k6lvx -43 @2,1 1t 1d -k5841 2 @2,1 1v w @8,1 -1c 1d -k6moh 1y @8,1 1x v @20,3 -2m @20,1 1x 1e @a,1 4 \
-lwfo1 1z w -lxtfx -1i @5,1 23 p a e r 13 -gwhfd -kn -imaex 2t 13 -gtpvl k 11 -ikxfl 30 @2,1 29 r -ip3jt -4d 13 -gwj0h 3l -imc01 33 e r 15 -kdhyx -57 \
-m4pix 31 15 11 -kaqf5 r -kc4zl 2a 11 -m1xz5 z -m3cjl 2d r 15 -kewjd -50 -m643d 35 15 -kdjk1 w -m4r41 3e a e q 13 11 x -gscw5 -ar -gqz49 1r -gscw9 l 11 \
@ap,2 w -ii6o9 1u -ijkg9 j @h,2 w -gqzwt -24 -gpm4x 1s @5,2 o -gr0pd 1u 11 @a7,2 -u -igtox 1w w -ii7gt m @5,1 1z q 13 -gv615 -6o -ikz0p 3b 13 -gsehd f \
-ijm1d 3l e q 15 11 x -k9dfp -5h @4s,1 1z -kas09 h 11 x -m0kzp 14 @4j,1 24 -m0kzt e @h,2 w -k80gd -23 @49,1 21 @5,2 l -k818x 24 11 @41,2 -w -lxu8h 27 \
-lz80h j q 15 -kc6kp -5k -m1zk9 3q 15 -katld m -m0mkx 43 7 p b c r 18 t 1a 1n @ll,1 -n5 -nrpdh 1k 1n @lt,1 b -nqbll 1m 1a @8,1 -1h -nrq61 1x t 1a 1o @7,1 \
-r -phid1 1m 1o @f,1 d -phj5l 1o 1a -piwxh -1m @5,1 21 18 t u 1n -lxq9p -3h -noxtp 1o 1n @lk,1 8 -noym9 1r u 1n @lk,1 -1j -nqce5 1p @b,2 a @b,2 t u 1o \
@l,1 -2g -pg5dp 1r 1o @a,1 a -perlt 1t u -phjy5 -1p -pg669 24 r 18 v 1a -nt3xx -7c @1u,1 1z @5,2 5 -nt4qh 22 v 1a -pkbhx -y -pixq1 24 -pkbi1 2 18 v u \
-nrqyl -1f -nqd6p 21 @5,2 8 -nrrr5 24 v @13,2 -v -phkqp 26 u -piyil 5 @5,1 2a c r h t 1a -r8px1 -9o -r8qpl 24 1a -ra4hh -1 @5,1 26 t 1a -szxh1 -t -syjp5 \
29 1a -t1c1h -4 -szy9l 2c h t u -r7cxp -3p -r5z5t 27 u -r8ri5 2 -r7dq9 29 t u -sykhp -q -sx6pt 2c @5,2 -1 -syla9 2f r h v @16,2 -8i -ra5a1 29 -rbj21 -1 v \
-t1c1l 1d -t2qm1 2a h v @x,2 -1b @x,1 2c -ra62p 2 v -szz29 1j @2,1 2i b c q 18 t x 1n @gb,2 -e2 @2,1 14 -nnkud o @8,2 @g5,1 6 @g5,2 -nm72h q x 1n @c2,1 \
-1l -nozet 1u 1n @b,1 7 -nnlmx 1w t x 1o @o,1 -2j -pesed 1x 1o @l,1 7 -pdemh 1z x -pg6yt -1r -pet6x 26 18 t w 1n @ek,2 -48 @2,1 17 -nm7v1 r @8,2 @e9,1 2 \
@2,1 18 -nku35 @h,3 @cb,1 -1n @e,1 20 1n @e8,1 3 -nm8nl 23 t w 1o @a,1 -2m -pc0ul 22 1o @l,1 4 -pc1n5 26 w -pdff1 -1u -pdg7l 29 q 18 v x @23,1 -81 -np07d \
23 x -nqdz9 b @5,1 27 v @1u,2 -t @1u,1 2a x -phlj9 8 -pg7rd 2e 18 v w -nnmfh -4g @1c,1 26 w -np0zx f -nnn81 2a v w -petzh -q @16,1 2e -petzl c c q h t x \
-r5zyd -86 -r4m6h 29 @5,2 6 -r60qx 2c t x -svsxx -n -svtqh 2g -sx7ih 3 h t w -r38el -23 -r3975 2d w -r4mz1 9 @5,1 2i t -sufyp -k -svuj5 2s q h v x -r7eit \
-6z @x,1 2h -r7eix 5 -sym2x 1r h v -r4mz5 n -r61jl 2x -sx93l 20 p b e r 18 -nvx2x -lj -plq2h 3b 18 11 -nt5j5 y @2,1 2f -pkd35 18 r -poj7d -3b 18 -nuk3l \
4m -plrnl 3t e r h -rcxmh -66 -t456h 3q h -rbkn5 17 -t1dmp 46 r -t5jqx -47 -t46rl 5f b e q 18 11 -nqdzd -8h -nrsjt 2n -pj03t 1d @8,2 -np101 n -nqfkh 2v \
-pg8k1 1l q 18 -nt749 -3q -pkeo9 4b -pj1ox v e q h -r8t3d -27 -t00nd 4p -syno1 y q -t1f7t e -t028h 6k j 9 i a 12 m -ivzmq -1ba -it8a9 74 m -ixe76 -36 \
-iumup 7i 12 m -meeqq -6z n -mbne1 7t -m8vn5 43 m -mftb6 -7y -md1yp 8a a 1p m -iysrm -8n -iw1f5 7z -j1lwx -3m 1p m -mh7vm 6 -megj5 8u -mimgh -4e i b 12 m \
-pvfaa -7t n -psnxl 8n -prar5 4k m -py8f6 -97 -pu2i9 97 12 m -tduea -84 n -tb31l 9n -t8bap 58 m -tf8yq -as -tchm9 ad b 1p m -pzmzm -ba -pvh2p 9w m -q11k2 \
-5d -pwvn5 ar 1p m -tgnj6 -a0 @i,1 ba m -ti23m -6l -tdw6p cg 9 i p a 12 r -iqi49 -pd -ip54x 3u -irwox z 12 r -m7int 18 -m65oh 4d -m8x8h @h,3 q -ins5l -3b \
13 -gv7m9 42 -il0lt 3t q -ip6q1 -2e -intqp 4i 12 q -m4sp5 -2u -m3fpt 4t q -m679l 16 -m4ua9 5h p a -iuptt -gd -md4xt 6l a -irzv5 2q -m90ep 8e i p b 12 r \
-ppxrt -f0 -pn681 52 -prcch c 12 r -t6ybd 25 -t5lc1 64 -t8cw1 -4 b 12 q -plt8p -32 -pkg9d 5x -pn7td w -t48cx 38 p b -pu5hd -93 -tb60x 93 -t8g29 4y 2 3 1q \
@229,2 -27w -e1r89 fd -e1q1l a 1q 5 -s3ehb -8g 9 -l2lg9 jp -s3fo9 6g @8,2 -c8 @5,1 m5 3 1q j -frm7l -eo 6 -adwlt cg 1r p -fhwzl a7 -ff70x 8k -fkq4x 4j j \
-e1t81 -ej -e1xzl hx 1q j 9 1r a -j4f1t -nf -mlfld 4p -mpnap 5p 1r b -q3upd -l -tkv8x 5o -tnodt 5l 9 1r p -mfy2p -1l -md841 cc -mir81 3s 1r p -tdz5t 16 \
-cpd -31p -9jl 0 j -s3ho1 2o0 -9jl -2o0 1 2 1s 4 5 1t 7 1u c d -x1sln so -x0efj 7w d -x4lqj -5j -x1szz 83 c d -yueq3 -78 -yrlzj 8d d -yvtaj -63 -yt0jz 8l \
1u e d -x60az -9b -x37kf 8a d -x7evf -5s -x4m4v 8i e d -yx7uz -7x -yuf4f 8s d -yymff -6d -yvtov 90 7 1v c d -12ctu3 -cq -12a13j 8v d -12e8ej -6n -12bfnz \
93 c d -15wnij -7u -15sg7j 9e @5,2 -79 -15turz 9n 1v e d -12fmyz -ar -12cu8f 9b d -12h1jf -6y -12e8sv 9j e d -15y22z -8k -15v9cf 9w d -15zgnf -7m -15wnwv \
a6 1t 7 8 1u c g -ww7ip -at -wutcj 46 g -wxm35 -1e -ww7wz 4b c g -ynf2p -2v -ym0wj 4h g -yotn5 -1q -ynfgz 4m 1u c f -wtf6e -3d 1w -v0tnd 41 -ws17d 2k f \
-wutqu -3k -wtfrt 47 c f -ykmqe -2d -yj8rd 4d f -ym1au -1c -yknbt 4l 8 1u -x1tsj -f6 -yt1cj 45 1u e f -ww8ba 4r -wuuc9 4e -wxmvt -13 e f -ynfva 1l -ym1w9 \
4s -youft -1h 7 8 1v c g -125u6p -dy -124g0j 4t g -1278r5 -24 -125ukz 50 c g -15pnv5 -31 -15mv4j 58 -15r2fn -2j 1v c f -1231ue 27 -121nvd 4t f -124geu \
-1q -1232ft 51 c f -15lgye -2l -15ioex 5c -15mvix -28 8 1v -12a1w3 -ct -15sh03 4n 1v e -125uzd 5t -1279jt 3d -15oa3d 2a 5 1t i 1u -xbmkv -10r 12 -z00zz \
3d -z2u4v 2k -xd15b -1p i 1v 12 d -12ig3v 27 -12fndb 9t -12l98v -7c 12 d -160v7v q -15y2hb af -163ocv -80 1v -10vg9b -10 -14dvdb 32 1t i 8 -yufwz 3s 1u \
-x0g0p 9x -yrnkp 4y 8 -yx91v -8d -yugpl av i 8 -15va4z -8y -15r389 br 8 -15y39v -5b -15twd5 d3 4 5 1x 7 1y c d -19f2mj -15m -19avbj a0 d -19gh6z -7w \
-19c9vz a9 c d -1cxhqj -8m -1cuozz ao d -1cywaz @5,2 ax 1y e d -19hvrf -ch -19dogf aj @5,2 -8b -19f30v at e d -1d0avf -9e -1cw3kf b8 d -1d1pfv -92 \
-1cxi4v bj 7 1z c d -1gfwuj -dx -1gd43z bf d -1ghbez -9f @5,1 bp c d -1jzqiz -9l -1jvj7z ca @5,2 -ad @5,1 cm 1z e d -1gipzf -em -1geiof c2 d -1gk4jv -9z \
-1gfx8v cf e d -1k153f -ai -1jwxsf cz -1k2jnz -ay 1x 7 8 1y -199hjn 2v -1cqi37 5a 1y -195amx 6a -1cmb6h 6k 8 -1ctb83 -cz -1cp4bd d0 7 8 -1jrcb7 -7j \
-1jn5eh ew 8 -1ju5g3 -9a -1jojyx gr 5 1x i 1y 12 d -19jabv -18t -19ghlb b4 -19m3gv -8s 12 @2j,2 16 -1cywpb bx -1d4ikv -9n 1y -17wahb -1g -1beplb 3e i 1z \
-1gmxov -y -1k5csv 3w -1ifjtb -p 1x i 8 -1cupsj cy -1cqivt ei 8 -1cxixf -7x -1ctc0p gn i -1jvk0p -bw -1jwyl5 72 1s 4 j @cw,4 m 1w t 16 -uy13x -va -uwnc2 \
48 16 -uzfod -2k @5,1 4c t 16 -wp8nx -39 -wnuw2 4g 16 -wqn8d -2r @5,1 4k n 1w t 17 -uv9r9 -g -utvs9 28 -uv9rd -c t -wl2qx 1c -wmhbd 1y @1ve,3 -usi0d -o \
-usisx 2b -utwkx -a t -wjpkh 1h -wl44x 24 m 1w v @1c,2 -fa -uy1wi 4f 16 -v0u8t -2o @5,1 4k v @1c,2 -3j -wp9gi 4o 16 -ws1st -2w @5,1 4t n 1w -uwobt -c \
-wnvvt 3b 1w -uvb5d 1h -wmipd 3n c m 20 @26,3 -f8 @21,1 4p @5,2 -2z @5,1 4t t 16 -ygg7x -3k -yf2g2 4y @5,2 -37 @5,1 53 n 20 @26,1 -9 -ydovd 3k 20 @1z,1 \
1k -yax4h 3z m 20 @1o,3 -f6 @1j,1 4x @5,2 -35 @5,1 53 v 16 -yhusd -3v @u,1 59 @5,2 -3f -ygh0i 5f n -yf3ft -5 -ycbox 5i 1u e m 1w 11 @2p,2 -hr -uzggy 4o \
-v28te -2u @8,2 @2m,1 10 -wqo0y 4y -wtgde -33 n -wpag9 4v -wnx9t 54 m 1w -v3ndu -ax -wuuxu 2v n -wqp0p 7b -wpbu9 5k e m 20 11 -ws1sy -dp @2,1 1w -yj9cy \
17 n -ygi09 7q -ydq9d 60 m -yknxe -cy -yhwkx bn @hh,3 m 21 t 16 -107nrx -gj -104vfm 59 @5,2 -3i -106a02 5f t 16 -11yvbx -3x -11w2zm 5m @5,2 -3u -11xhk2 \
5t n -11upex 0 -11tc8h 5z m 21 v 16 -1092cd -d9 @o,1 5m -1092ci -3r -1209wi 1h n -11w3zd 8a -11uqsx 6k c m 22 t -13q2w2 -f2 @2,1 1u -15hag2 1s -15d4j5 90 \
m -15ip0i -8v -15ej3l dp 1v e m -121ogy -gs -11xik1 ck m -12331e -8i -11yx4h dr e m -15k3ky -aq -15fxo1 f7 @5,2 -av @5,1 h6 1t 7 p 1u c r 1w t 1a -ur511 \
-tx -upr95 2f -ur515 -7 -wicl5 1o 1w t u -ups1p 10 -uoe9t 2k -ups1t -5 -wgzlt 1w r 1w -usjll -4p -wjr5l 42 1w -ur6m9 1a -wie69 4l c r -y9k55 -6f -y875t \
5u r -yaypl -w @5,1 6j 1u c q 1w t -un0i1 -9f -uof2h 2o -we821 26 1w -ulnip q -wcv2p 5k q -wh16x -5m -we9n5 6c c q -y5fm1 -1m -y42mp 7c -y6u6p -o p 1u e \
r -wl5q1 -hk -wjsqp 5w r -wmkah -j -wl7b5 6p e -ycda9 -30 -ydrup 6b 1u e @x,2 -2y -wfo7l 7g -wifrl -3 -y9nbl 50 7 p 1v c r -11qkop -gs -11p7pd 7h -11rz9d \
-1p -15aedd 64 -13hvf5 41 p -15d7i9 -3f -cpd -30n j @ik,3 12 m -ww9ia 23p -ws3ld ay m -wxo2q -6q -wti5t bx 12 m -ym2hu -a3 @6m,1 cp m -ynh2a -8a -yjb5d \
e4 1u 1p m -wz2n6 -fu -wuwq9 d6 -wz2nl -88 1p m -yovmq 1l -ykppt g5 -yqa7l -as @je,3 m -124hlu -7u -120box fe m -125w6a -an -121q9d hd 12 m -15li5e -ec \
-15hc8h ic -15mwq9 -cy 1v -127ar5 -34 -15ppv5 9b 1t i p 1u -wpdfl -8a -yf6f5 b1 -ycggh 4h p -yje4h -11 -cpd -362 -15hf81 3bn 4 j @j8,4 m -18zpk2 -wr \
-18vjn5 fd @5,2 -bc @5,1 h8 c m -1cgq3m -cl @6,1 iv m -1ci4o2 -e9 -1ao5rl ig 1y e m -19144i -na -18wy7l ij -192ipd -dn -1ckxtd 54 -1hukhd 11 -1cguvl co j \
1x -1cp5ip -d8 -4s1 -2xt @sw,2 2 1s 1q 5 1t",
  "@m6,1 1b4 @ll,1 5b 1t -z2vbt gw -162azd 8e 5 @8,1 -ki -14dwk9 s9 1q 5 1x @h6,1 -r4 @h0,1 6m -1k16ah lv 5 @5,1 -jw -1k5dzt 130 @w,2 j 1t 1r -yt3ch -b2 \
-yvwhd dk -15txkh 32 -9jl -33h -4sx 0 @2,2"
  ]⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block096
