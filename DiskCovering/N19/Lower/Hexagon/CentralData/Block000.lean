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

/-! Deterministic central-range partition subtree with 516 checked leaves. -/
namespace DiskCovering.N19.Hexagon.CentralData.Block000
open BoxPartition CentralRangeChecker CentralTrigData

def root : Box := ⟨![(121 / 200), 0, 0], ![(9 / 5), 1, (428571428571 / 1000000000000)]⟩

private def payload : CompactData.Payload :=
  ⟨1677, "17 0 dd b4 1 1 2 0 k3 m8 1 1 4 2 jos1b2h 2jvmu3nk 2 10wykg95 36ujjmkg 0 xj 18g 1 1 8 2 4s9tbfun cre66i9s 0 21p 2gw 1 1 g 1 3 g @l,2 @o,1 1 3 8 \
1 5 g 1 7 g 0 9d 8w 2 olz1mu3 6dp3394w 2 fdqeirt 1lf9rta8 0 2ez 2gw 0 4nb 4xs 0 50l 4xs 1 1 w 2 1boknezt @1i,1 1 3 w 1 5 w 1 7 w 0 2s9 @o,2 5dv @o,2 5r5 \
@o,2 9 w 1 b w 1 3 4 1 5 8 1 7 8 1 9 g 1 b g 0 xd m8 0 1o3 18g 0 35j 2gw 0 183 zk 0 pd hs 0 21d @c,2 1 2 3 4 -t5a83 0 5 -t5amd 5 6 -ev761 13 7 8 -swvly 9 \
9 -lrtvt g a -sso3t i -swvt5 b 8 -t5b0m -11 9 -m09ah n b c -t13if q -t13pl t c -t5b7r -k -t5bex 14 4 -tkqgz -4f 5 -tkqv9 m 6 d -f5155 t 8 -fdgjq 6 -fdgqx \
l d 8 -tcbuu -6 9 -m8op5 w e c -t9ix3 y -t9j49 1d c -tcc1z -u -tcc95 1w 8 -tkr9i -3z 9 -mh43t 1b f c -tgjrb 1g -tgjyh 2q c -tkrgn -16 -tkrnt 3s 3 4 g \
-15mryb -ad 7 h -1jr9j6 0 -1jr9qb 1 h -1jwvsy -1 -1jww03 2 5 g 7 i -15h62s 17 -15h69x 9 i -15msck -7 -15msjp b 7 i -1jr9xg -9 -1jra4l o i -1jww78 -l \
-1jwwed t g 7 8 j -yc4jq -4 a -15cyrq j -15h6h2 7 j a c -y7x1j b k -wdwjt z -y7x8p 10 c -yc4qv -1h k -wi495 1b -yc4y1 15 a c -15cyyv -1i l m -11rqx5 23 \
-11t5hl j m n -15bklk 18 -15a689 20 n -15cz60 -10 -15bksp 1x c l -11vyfb -64 -15h6o7 1h l o n -11t5hk 14 -11t5op 1u n -11vymg -16 -11uk95 1z o n -15edqg \
-f -15czd5 2f n -15fsaw -1j -15edxl 2m 8 j -yj5dy -b3 b -15jzly n -15msqu 9 j b c -yexvr r k -wmbyh 1o p -ydjih 1i -yey2x o c -yj5l3 -36 k -wp53d 25 q \
-ygcnd 1t -yhr7t v b c l -12064n -3e -15jzt3 1h l p n -11xd6w 1u -11vytl 1x n -11yrrc -1b -11xde1 2e p n -15h6vc -k -15fsi1 2r n -15ilfs -1s -15h72h 32 c \
l -122z9j -8r -15msxz 1v l q n -1206bs 1x -11yryh 2m n -121kw8 -1l -1206ix 2s q n -15k008 -t -15ilmx 38 n -15leko -22 -15k07d 3c 7 8 r a s -18y70m -f4 \
-1cjf9i l s -19105i -8 -1cm8ee l a t -1g4nie f m -1joh6u x @2,1 c t -1g7gna -u o -1jpvra 18 -1jrabq c r a c s -18y77r j -1cjfgn 24 s m n -18vea0 1o \
-18veh5 2n n -18wsug -1m @5,1 2s m n -1cgmiw -i -1ao0ll 3b @5,2 -26 -1cgmq1 3f c s -1910cn -aj -1cm8lj 2a s o n -18y7ew 2e -18wt1l 31 n -18zlzc -20 \
-18y7m1 39 o n -1ci13c -n @o,1 3i n -1cjfns -2d -1ci1ah 3m a c t -1g4npj -9n -1johdz 39 t m n -1e98nc 3a -1e98uh 3o n -1g1urs -2i @5,1 3r m n -1hugw8 -o \
-1g1uyx 3z @5,2 -2t -1huh3d 41 c t -1g7guf -e8 -1jraiv 3h t o n -1g39c8 3o @i,1 3t @5,2 -2n @5,1 3x o n -1jn30o -v @o,1 44 n -1johl4 -2y -1jn37t 46 8 r b \
s -1957uu -q6 -1cp1ja t s -1980zq -c -1cruo6 s b t -1ga9s6 i -1ju3gm 19 t -1gd2x2 -i -1jwwli 18 r b c s -19581z 20 -1cp1qf 2j s p n -1910js 2w -18zm6h 3e \
n -192f48 -26 -1910qx 3g p n -1cku88 -w -1cjfux 3q n -1cm8so -2i -1ckufd 3s c s -19816v -cp -1cruvb 2s s q n -193too 3j -192fbd 3k n -195894 -2d -193tvt \
3o q n -1cnnd4 -12 -1cm8zt 3w n -1cp1xk -2p -1cnnk9 3z b c t -1g8vev -b5 -1jsp3b 3k t p n -1g4nwo 41 -1g39jd 40 n -1g62h4 -2s -1g4o3t 42 p @31,2 -12 \
@31,1 48 -1jraq1 -32 c -1jvi87 -az t q n -1g7h1k 80 -1g62o9 44 -1g8vm1 -2x -1jspah 2y 4 g -160tmr -tk d h -1k2i2q 0 -1k2i9v 3 h -1ifi82 -3 -1ifif7 4 5 g \
d i -15tt6s 18 -15ttdx h i -160u10 -f -160u85 p d i -1k2ih0 -j -1k2io5 11 i -1ifimc -y -1ifith 17 g d 8 j -yq686 3 e -15r0g6 u -15ttl2 c j e c -ylypz 1d \
k -wtcsp 2q u -ykkcp 25 -ylyx5 x c -yq6fb -4r k -ww5xl 3f -yos21 2d e c -15r0nb -3w l u n -122zgo 4o -121l3d 32 -125sll -20 u n -15mt54 2a -15lert 3g n \
-15o7pk -2a -15mtc9 3l c -15tts7 -ba l v -127761 5o -128lqh 1o v -15r0uh 1l -15sfex 1p 8 j -yx72e -h1 -160ufa 15 j f c -yszk7 2v k -x0dmx 5a -yrl6x 2p c \
-yx79j -6d -yvsw9 5t f c -15wmx3 -3j l -12bevd 73 -15v8jt 39 c -15zg1z -8i l -12e809 90 -15y1op 35 d 8 r e s -19au4m -k8 -1cunt2 10 -1cxgxy -h e t \
-1gfw1y 1n -1jzpqe 1h -1k2iva -p r e c -1cuo07 4z s u n -196mtk 70 -1958g9 3s n -1981e0 -2k -196n0p 3v u n -1cqgi0 -19 -1cp24p 42 -1crv2h -2u c -1cxh53 \
-a4 s v -199fyh 7i -19auix 1f -1cuo7d 2f e c -1jybd3 -6s t -1gboqx 8c -1jvifd 43 c -1jzpxj -ab t -1gehvt 8m -1jwwzt 41 8 r -1d4hs6 -rt -1ifj0m 2n r f c \
-1d0a9z 7y s -19dnnt 81 -1cxhc9 3o c -1d33ev -9l -1d0ah5 8a f c -1k2j2f -3q -1jzq4p 8x c -1k5c7b -6t -1k14p5 97 2 w 4 -s3cw3 -yz 5 -s3dad 13 6 x -fnaix r \
-e1p8p 14 x 8 -tt6o6 -9 9 -mpjih 39 -tt6vd 1w 8 -s3dom -4i -s3dvt 5u @q,2 -96 @q,2 1a 6 @n,1 38 y @f,2 1v @f,1 bv -s3dop -4v w 4 g -14dts3 -dd x @84,2 0 \
@84,1 7 @5,2 -7 @5,1 9 5 g -14du6d 18 x @7v,2 a @7v,1 1e @5,2 -19 @5,1 1q g x 8 -14dukm l j z c -z1eyv 7g -yym15 7a -xd0jt -3p z c -163nrb m -160utl 8p c \
-14durr -4y -163nyh 94 @n,2 -nh j @h,1 cw -14durt 46 x 8 @3v,1 -ee r z c -1beozr de -1d1p1l 9b @5,2 -64 -1d4i6h a0 z c -1ifj7r -6k -1k3xu1 9h @5,2 -7d \
-1ifjex ao @q,2 -us r 10 -1beozt ib @2,1 3w -1ifj7t 1 @2t,3 -w5 y @2t,4 b @5,2 -b @5,1 d @2t,3 1b -1ifimd e g y @1x,2 5e @1u,1 gc @5,2 -9o @5,1 k8 y \
@19,2 -ly r @16,1 mi @16,1 4a @8,2 -mo @5,1 nb 1 11 3 4 12 7 h -1wbkea -13t -1wbklf 6 h -1wfs3m -6 -1wfsar 8 7 h -2 -8 -77 f h -2 -f -77 h 5 12 7 i \
-1wbksk 19 -1wbkzp 1b i -1wfshw -19 -1wfsp1 1g 7 i -ec -10 -lh 2s @5,2 -2m -lh 39 12 7 8 13 a 14 m -1lh3ba 1d -1lihvq a -1p3q4m 19 14 -1llb0m -w -1p6j9i \
1y -1wbl6u 11 13 a c -1p2brb 87 14 m @ia,2 87 @f4,1 49 -1lfp55 -34 -1p0xe1 3h c -1p3qbr -at 14 o @9,1 8h -1lh3pl 15 @b,1 3e a c -1w7don -6s -1uerrd 9d c \
-1w8s93 -7i @5,1 9m 8 13 b 14 -1lo45i -u1 -1p7xty 1y -1paqyu -u -1wfsw6 37 13 b c -1p6jgn 9z 14 -1ljwuh 8t -1p2byh 4h c -1p7y13 -ba -1p553d 93 b c \
-1wa6tj -33 -1w7dvt 9x c -1wbldz -82 @5,1 a7 7 8 -sm -ql @s6,3 -21l81z jm -1y0009 ao -21l821 -8z -zt 7r @e,2 -qm -zt kl 4 12 d h -1upz42 -139 -1upzb7 a \
@5,2 -a @5,1 c d h -2 -c -77 i h -2 -i -77 k 5 12 d i -1upzic 1e -1upzph 1u @5,2 -1o @5,1 24 -ed -1p 12 d 8 13 -1np5om 7y -1upzwm 4s 13 e c -1par5z bj \
-1p6jnt 9c c -1pc5qf -7c -1p9csp 9m e c -1wczyf -3w -1w8sg9 ah c -1wft3b -8l -1wbll5 as 8 @q,1 -yd 13 f c -1peyvb hz -1pard5 9x c -1np5vr -7w -1pc5xl a7 \
-1uq03t -4q d 8 -sm -h3 -zt li @5,2 -iz -zt mh 3 4 16 @70,3 -1a7 -77 p h -2 -p -77 r @b,3 -r -77 z h -2 -z -77 10 5 -ed 23 16 @43,3 re -zt p6 @5,2 -n9 \
-zt q0 -sp -bp 4 16 @3l,3 -1ap -77 t h -2 -t -77 u @b,3 -u -77 11 h -2 -11 -77 12 5 -ed 28 16 @29,3 v0 -zt qw @5,2 -oz -zt ru -sp -f5 11 w 4 12 x @4y,2 \
-1cw @4y,1 e @5,2 -e @5,1 g x h -2 -g -77 n h -2 -n -77 o 5 12 x @4y,2 1j @4y,1 2p @5,2 -2j @5,1 36 -ed -2r 12 x @4a,2 cp 13 -1np5vt jc @41,1 79 @8,2 -no \
@5,1 ki x 8 -sm -cl -zt ng @5,2 -kw -zt oh 4 12 y @1o,2 -1hc @1o,1 j @5,2 -j @5,1 l y h -2 -l -77 q h -2 -q -77 s 5 -ed 1s 12 y @19,2 iu @19,1 ll @5,2 \
-ik @5,1 mq y 8 -sm -fp -zt pk @5,2 -n0 -zt qr w 4 16 @2x,3 -1or -77 v h -2 -v -77 w @b,3 -w -77 14 h -2 -14 -77 15 5 -ed 2l -sp yf 4 16 @1x,3 -125 -77 \
@n,3 -x -77 y @b,3 -y -77 16 h -2 -16 -77 17 @t,2 2v -sp 11y"⟩

@[no_expose] def actual : Certificate :=
  CentralData.Codec.decodeCertificate payload

theorem actual_check : CentralRangeChecker.check cosEntries sinEntries actual root = true := by
  native_decide

end DiskCovering.N19.Hexagon.CentralData.Block000
