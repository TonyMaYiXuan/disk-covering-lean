module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block030
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6684, String.intercalate " " [
  "g 7v 8w 18d 18g 11 28 kx m8 5v 5k 1b 2s 3o 0 1 gjdgxs 2 3o04cv 89oqgw 1 2t @6,2 1 0 2 974nb 44ud8g 2 4lejrd @9,1 1 1 5yc1s 6 @l,2 @6,3 4 2gpcl @f,1 1 \
ex5yp @r,2 5djjd @c,2 gee3 ilsnk 1 9vlt9 @9,2 9vln9 0 b 25g9qn @c,2 jd5gn @l,2 @u,2 3 @u,2 1 1 0 @3,6 5 1 gjdgxu @9,5 89oqgx 1 1 5ighna 1 1 2r88tn 1 d \
@f,3 dugau 1 l @c,2 gjdgqj @9,2 1d 0 1 p 0 1 d 0 1 4 @u,2 5 @f,2 2 @10,6 @19,6 @1r,6 @1o,6 @3,11 7 1 0 8 @i,d @26,5 @2c,4 @39,2 3 @9,2 h @23,2 6 @9,2 37 \
@6,2 50tjwp 0 1 bijwp5 0 1 2z 0 1 k @r,2 b 0 1 7 0 1 5 @6,3 @o,2 @6,3 @19,3 2 0 @3o,h @3r,p 5 @30,c 2 @1x,5 8 @9,2 @2u,3 6ka66v @6,2 3et4dd @1f,3 6x85f 1 \
t @6,2 7 @c,2 4 @x,3 @l,2 @66,1q @3,3 25w1dl @9n,1 -7bebb 1njchs -29r47r @9o,1 cnt2h @6,1 jd84j @4,1 dmtu9 0 -54by7 0 m 9 @c,1 lm0uhy i -89iltix3 \
dc9etqrk r towvy3q6x 1xldbusuye 10 e9fx 75cavzz73sw j 8844lrvz 4ff27xko0 s -5d1eb77x493b 2sug0cn69hpc0 11 -3fxu6spwi3wn s0gg3ifqmx1c0 t \
5t5x9zj4jsatsf0sdsbj 99hb5woly7pranlov6sg 12 -13edvltecljuq8n6nmcb 0 1k -14scjjbax7qdqtc0 681q2spzovoqd1d1 13 -1udxc8xqrfd83qd4wbze2lxzr14qm5si9 \
2d42qfrl2wd9wx35upswp7qobn2h87hyoh 1l n7vfaimkeyfldeqomh7qnnnw0fkb5zjsw 0 23 -uuvobaud65f2kmz8fbolzj44090es79j4 0 1d \
-n8bf0llc6onhs2qr3gmlk6tj3emmskd53gkwwzsmqrv9c 2njpyw0lqrvvqeihueryffa9dgpp85ep6aoobny59ejxj1 1m -7cri5b3304e2odc61ljcp9jfwkpjxhi8uo7mubyzohnsg 0 24 \
-19qe99sg1bc95jl4xpv96kugqr7q73f8b0pttwl6qmvk0 0 1n -4tyueg8f9u14rdrnfptyak3q7npbty0y1pmd3dpepxzu6yiww 6hlmherz7w7r6h82p0kx7poq18b1b1c8entghcp5ouyv8iltd5 \
1w -cwa8yj3herbvhuaybtbu6dfys73cu2xoo29sxe38ao6jowgvq8 wg04f1vw3h2rwe4dh2wm2kfm65j6j6p61b3aerhsgauc6l12tp 25 \
-136wyu5co6mcmdm4r8hxf6xz5oskkvdnplrxvb73hz04pyhg35b 2pc0d95noaf8bp6d4f8pu7pauigljlk3i3x9v8ahdcwj0jr38h3 1x \
-16b9iqiuwuzn5h539674815aep1jttnapegsogud2d16b7n1bv97o8qh0uk5x 1af1pz1aw5cf69eby5l3m3homqc85nw9fxqjzvfv71wrw1lvzbkqxqn1alt0v 26 \
1bzjbzy7qk51hffznmgyu7eokmofmc8eiu1ddlxglmsi2nlexvz5q0tjey2hc 0 27 -3o0owwryv7adkenpbql6rebge8h2xn9ypptnacn905ottdzm1nq3tfmsgbt0r3zg9iow \
6br0i9wvo45iwmq8zocbv359xwjto2fuvdhyif7ro1qoivqzjh9o354hjj7rjcvxfap9 at0f8z @21,1 3dydrb3r juu68vxrqk8w @15,1 mlqbexktxfz5pmo0 @14,1 \
kijhid18cdv2s6bu8ru0n3s39j5j5bspog @x,1 12zbk413hbougv0jqix0hyjyicr5btoe74pqrcnc56fkxz4 jgsvg8bxnon9jfo831qrn5263ox3x40p7zgdg23h2kwlpjtg3f \
8s1c9ac8lmj9da33zmh4osq1vapo97f4ksr008yc3wn1pf6esjk @j,1 3f8yyn1q0l9k7ixthm8lks7vl3xrzxav7wemq1f6mn5i8ea2aqjc1kts3l06io @f,1 \
gbrq9yp7eid3nesy5ml0k97rqp4kjmys6tb42x57y83m21lhd5mf5a15jrq88g7253rtmg3k 70kp9em0xgxxgvhgs0gt83cs0gttfdjr5en1sdse9509kn2y8gzzads1lzgsgldf3m1hpolcybd \
g0s36omyc90luvtvce9q9d9rpcgijjhd178w1rxou1p1f5k7prorlo2utvv8vcw8tsqxiqqrqzrp4w0 7v 8w 0 1 -cc8hh bwo3k 1jocmj @ct,1 -7sh9n 3b2ozk 39wldp @s,1 kx m8 0 1 \
-80x3bn @a,1 7bxqb tro8w 3tuuh @c,1 8931cx @c,1 1psp 270g 1inwp 1ivb4 pq5lt @6,1 c5i9 dpts ycp uv4 6u9a3 tro8w -g4qucb @8,1 -e70xjx 0 -18tjpqy6x \
2cp5i2aah 1zv8jkgm8 0 866xp7zh0jkwaz 9q6upso4wv91fk oikt3nyf1mqowx 1cmy9kzcokc975s bcgu8w4ncu7rf7 7s5hdfqibw78cg l3tx8ubk7r1uyz worqsvxw26bl7w ogrv4r \
@16,3 5v 5k @fq,4 1h 2s @a,4 17 28 1b 2 azh6f1 @en,2 @f5,3 bs9rd @6,1 2 dl9tx7 @fe,4 7 1 0 4 dxtxz @9,2 aosjv @ez,2 a34bb @6,2 qtdrb 0 1 dx85h @u,2 rug87 \
@9,1 7 1ndg3 22f6m8 4 2h36b5 @f,2 2h3a9x 0 4 @fh,b 6 1 gjdgxp 1 3 0 1 927l27 0 1 7h5vv4 0 1 6 0 @b2,5 @3,4 15 1 gjdgxq 1 1 89oqgv 1 5 @6,2 1i @6,2 gjdgu5 \
@6,2 5 0 @13,4 @i,3 @o,4 @x,4 x 1 gjdgxo 1 1 44ud8f 1 ahlxwd @6,2 10al65 2r88tm 1 7 @c,3 89oqgu 1 @i,4 @r,4 ew2rop @32,1 -bzp9h @5e,1 am88l 117lb4 f5z7j \
@3h,1 qd1pb @31,1 i9pdb 0 -6j17 tro8w o 9 2cxtwo w98poj i -orcktpc5 13tmr9e4g r fuwblgg2sw 11ic78nl63z 19 17ttlk1lh6kkx36d7kp3kkn5vzohse5ur \
4mi62awalz2vuge3mmsz8jjckahawyn2bk j bhvid708hrt21 363azpy85urz4 s xpbs1t163mjb3zjy1 9fmx1f0tptvj83j7k 1a -5fac9asdu1jym5xv5d8wcownehxt7raoyle6pr \
d912w5nubxnwlq7ksbn0mv1nohuv1s4jhqy14w t bz0zsq3um0abr8cblre8med 4fj1g5gq1rw7to2c7wb4rhl0 12 -5qaie62z7m1i0gmbpvr4 ntfizd16s5kp4w8ngez9 1b \
3yxekjeaymffph8td54hkxo88xh35ob37gfw5wfymz2bp b2c1nl6sy1q5rslpj6pu3th74b4w6ziq3zt4ubzl720fu 1k -9akdgsnvxa52pstcncow @6,1 13 \
-93jqaw46t26rcpmcy52ej8inpuazvmfjhm1vk lelgyxmh1lklmgchger7jrxqd1ev8kuvx9lc1 1c af2w3f8g9b7okioacn1840z1svm9perjlch4mbe9tn15i9nf14064dw1s0 \
esu5gtsn8tyifpk9o1gizxy0h499pthj5nkhuxm7io6mfs1eggxg7folud 1l 1sim5sd992fi9scwsfxd6g29hajsfzo31fqbk @6,1 23 -hksnls6vgtrm871r0hk4d15p5907048x88w00 0 1d \
hdc9dh24eauhw62qpc2kmnir5eqd2ugvne8zkuq1gc7nxx0ivn61cxbhlhp53kcow2h 34moxegu824v36sh3u3syrfdn76re6pz7p7n8zm2x0m2fo0ezqc6lg1hmr858m64xzsi 1m \
-1exink1xwaj04nt078beoixxtokvzcsjqfo2evhfk 76lqxqzkwbbvjgzhcrpid64dytad1hwn4bge83qpb 24 -j39c6ibiigteqy7r38e06ny3pi87a8ioj2dk0gohs \
1snfqfqw82tyvv8vc6xdlaj3hpbl9dh5s2v3k0xobr 1n adl9tme2sehc8cgy4glpvqj5di1n6w32sn9gf037bze57rklnwnuadeduyr2ty0bg77tt28u1zqjufhbt5bw0k17vz84ca9emtc0 \
rla5enp0bo4mueiiwgj8oce8h2bvizy09jkgkhk6een4mzbj119fn9xyok9v9r0510hry1ywrpqnbnflrf6xt38lehubrruif2on 1w \
-j8wpdimmmg5hz84mp0qql8h3w00bg7byh105qzyh1s5ydo7lsdb2y95ry2qkr7d0m00jthso1jxnlsboy8v875cvkut60czbcao0 0 25 \
-uwouwq2sjw3s06ospiz4ytr3z5uxhllavktph28vzcznheqcq33pemhr4qrd2qb6kppb614faj6f098xpko347yvecb48vh1c 0 1x \
-a9x1th6hm8mht4qwrgk4ynf05jvnvh25wpvj1ri0hwfefd9fqv26y0x94679kub99fon2adrk6gpc4h2p2uog3jbjku3pygi6lce5l432c5p \
bzr3zcd00w51wlu9wrh9tmhow4eeppqarecwmq0907g88s2wr2yikqmo1vjlkuqbnnq60i1zbvfw588fs60bzabeh92op6cfyu1sncxwwrdy 26 \
5gu03562nlbo5dnruue7wtp94yiodpn3gkrz5mm5oqy9burbry5b5sobicme4i4ezbciwl0lcgwt39aw6gibf3y0qs5ka2m82cfs66wj6ayo \
5zvjzo6i0g2iyax4ydqmwt8ug277cuv5dp6gbd04i3q44e1gdjh9adbc0xrssfd5ttv3090znxpy2m47w305zn5p8mjccl67zf0wbogygdoz 27 \
-2d1f954c5w11qq2ydt0me5bzex07lt1m0ch3p1macp6u7uj5lc63851ty5dcjoxuz00h44a0y4od47f4plsc3hn5eyddn9qaerisk6061lk98avmp6o \
45tb0w95vuy3rvjodo30jb2mh8kjmrequ73usmc835qunokxz6b5m7i5e3dwqanbvmq5qehi23dmwqtcknk97cj0e7o5hsamj0ny9i396ddv45xydvd @1y,1 @27,1 54tu1phacd5 3pd7dqrv9q4g \
@18,1 3lexs2ukibb1zwwv7owzk @11,1 98imhpzwb4mi6shrwhbmpb7hjx74cqgxmizuo0 5dyb7b8oo8hwnlqm0ks4rvlah3yrs4fhc8lao2t0z9 \
1ysun5tdvebaf10pm4wjlye4p27aacmhludgff057nk @q,1 bvbzrmukmihcqlr8mqhh5oeunw7qkue0akwmzn2kr4xh5dz88uoo0xdl66r9nvg60t1d7ac84d9d073emcmuvyf2gh28seohl5hc0 \
@g,1 2wt8tw1jdrd56vyt3gz1pjan5xa659bc4xsvaelm6pq3s2r8kshuuxlflk46a698n8snerewsu8gag75us9qcvgpqfw877r8uhho5prct2uo1vr4 @f,1 \
be15pb5i3b10ybtqrda1m7scjzj5bl21neg7x7738lnm2asvxiy3sr3ic0b8ux04mi6uab2hw5qwuts8yimnxatuq38q54dnez0e068hho6e6z0sapmhy4g \
ewm2m2cyfmi4dpsqxwyyjdiu76hc7squuaj75udtmfa88ru9b7asxcfco1s0rlmqpxlnpgdne24rg00ny54dx1p3fqxo2zml8427smxdu6v5bgxdw6o1azi9n \
zkhse9mubq5iupl31zwh7c0xwtp8ihjvmd95qu3uqmq0b67c03nhwu40urmsm8rmkicmc7o11tl7heccsnkdf7i00qdqjyltv25b9her5fnd9ibnstsfzqyica2tc @8t,6 -7bxqb tro8w -213j21 \
@q,1 -2rs4z @31,1 @8t,6 -1jocmj 0 -ezuhh @c,1 xm9hh @3h,1 @8t,4 0 1 @8t,4 1txb5 evu4g @8t,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 an8r7a8fpqqepmxkx 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 28f5a9 @cy,1 @8j,4 @8r,2 7v \
8w 1h 2s @8,2 @c,2 17 28 28 2 nix6jr @ny,5 pd6m1 @oj,2 ijrsvn 0 @9,3 6 1 @nm,3 @f,2 93k0b @8k,2 i2ks5 0 1 2jt0r @c,2 to6nj @u,2 130n7 @og,2 hcaex @f,1 7 \
3rkkh @c,1 4 2lxht7 @c,2 4p293 tro8w @8w,c 5 @8w,3 @9,3 3 @8t,5 n 0 1 gjdgrr 0 1 3q 0 1 j 0 1 8 0 @hy,4 @o,3 2 @9h,a @3,i q 1 gjdgxn @9,4 @x,3 4 @6,3 \
3b2ozj 1 13 @f,2 3b2oyl @6,2 d 0 1 i @9,2 8 @x,3 @c,2 3 @9,2 @1u,6 @1x,q l @3l,6 b 0 1 gjdgtg 0 1 2y 0 1 c @1l,e @1c,h iirc3j @5n,1 -frlun @5m,1 532v3j \
@5l,1 eyv8j @4,1 g193f @8,1 jtyon @6,1 -3abn1 @4,1 q 9 @c,1 27awc0i i -1bpdaa1r 26bnhn5s r 3suxlyvyqijj 93vp5ves7y80 10 -7xc9 1gglb0pelfk 19 \
g0f1g0thm1mfnnd4n6adcot8p5dgu5pv 1w83i2ls95x9983qetessxnnxia3bn6dmo j 2l7tw0f4tp1kc9 r6ht409tal134 s td3g4j8gad7kvzph 740g36yxooeyfsl2 11 -aazivvz5jk99 \
cn4sloe3vvel82tfk 1a -37z60vfzkkllxipapy1dtx6k6p3bafvy86rmal3 7w3z4n86rouha15oo13b98594n96ei1jgvaxz28 t 35atusgebct31ftv5i8f6ygv vt5kx6sv7ht4o5hyajt6shvk \
12 -2s3xn0g4zrc8prk7puriww23 7yae8ap7svga61dhkmyap4gw 1b 4y7u4njcroiapjr8wnyvc9x6ib03l8mr3ne21ydmyau73 b63nbhpkpo0kg9jaumwv4a27bcx65req82xw1vx5rt44z 1k \
-f5rq7xnek5lxk04npq8 12gv2c59jkgw915huyyv 13 -1o3z87owtww0mugwoxpnqporxswei4tpo23o4 5c7gqfx2vvjsnn9ab8ffx8c0086eyil0nx4dd 1c \
utj3jhgatb5jos2xa4gqjb1ba4y9or3bpb6t0rwo4ycdwp3tq0m5y2f0u8 1bzr1hv4gqscdhuan7i59s19fpbltlut2uil2mstl88pun2cxmq175atl81 1l \
cwi52u4izxeiis644madtnydppkjr7phbdvk @6,1 23 -44v052480hnn1hdr8wy4nl3ju9e462v6mw54w 0 1d \
1xpwudnzboeqntrr9z8ly94bz1u60xmhuy1esgs34qiadm6jsnfsnkffoxtutd7p0f3plsa fhbynur7lc4ts4sgzwk4r321rlmvhyhxhcmit05q5osfiq78vu9jgmgorpb2qiqby214tlj 1m \
-2nt87p8i9iaua03xcqzzkr5gtgkejbzsyaf97bwrcu2wuy4r8 ceeti7jx1xi6tfju3t48nbymcgex3mmy4pjvt6zmixtuc33qz 24 \
-2zb2li2pwyxjjh7uwypwjh8a6cvus1eb5hn7lbqgxth4jspts 0 1n \
gp85vqu2fbzsir90xfpe2jmhbkuoxelo8w87280o09msyyw6tjt9vpezc9x8p7nqn37o7uk67x91psm81n6s1syf00asrmemfcpi3lj3dvk \
1ckyl2kkpr39wnqda6x3sogizty6fb2dlmns5zpx1vngt42cixzjhia5wgzb1wtpiikjepkkje02o6a9itex7v3bcnsknrqqde0l88m16eld 1w \
-2q1bqwjcvvass5x8c8w98wg6122qt01b2pr4ldlse2f6uoivi1fkakubctggz91pu5c5ksqig5nscjxg7b6eicmhkrdqb3mtq59kd9chkjcw \
41qvr7pq599tpz73ukrbe1dkzhuj9x74svzchz5r5myefc71ktymgiuhpexx5qh4jjpm84ppm6080iuskg8rnl9y1zdpzb87461ropu3j7s3 25 \
-1fm2pn8tbpowo8to79vkpb41ai4rcvf96nl67x7jd9vtkax2d9uird3po5b3q4zho1zw91fvcj25rigwp4tlvi0zcqzlmzkfy92gqzocg @6,1 1x \
-2jue0qayxsbkr305jfxy2jtrq8gtxworbrjo07n3jxu7q5bjxzglokssmi7whi80t2rwy1zbpgcc7udddhdxtzalb64zz4o6t64kk27zs3n41k097fqk \
2whfg63tfufromz3h8dfbcnktsnpcbg8fagpn6bvf998nowh3snav0k1eczy0xh9uomiajnhswe0qxcep6mskvjamc55hngxqa2swbc117nik03dw9tj 26 \
2qdru2nc559y6urpn59sf2gatfyf0hppcbdnme42ftgzn5x06wvi5lv4og46boehbj37zw524hjnvpkvspoaspf0uswedahof3j3ycaz1vcip9nt6dog 0 27 \
-78x3iczdn2fehoxkjskzpgbadn2r7aynczs3b3orelvh9qre2h61gekaxhwt8poefu9fhw2iq4uffenzol7fheo6476javzef2g4bxkd0hfq6br3a4h0cit6xs0 \
caf8lm2sw9yv6mwun6gx7lo5fp3e3m0kqxxtbktdwy28ej4jtnffg77kq99r21rivpkf0woegjcavrsn5itnru07rj6iqmhjb9p15jg3swhv6zba6ryr9x0805d 13ng609 @2b,1 322wiwfi58nz \
20v1laza9rls0 @18,1 6xqa9fb5cawsmswjlhq8 @11,1 1no8gcd9qyw9u6juukk2ot17ddroz1d14194hs @u,1 3tjng33f7s8x217feg4iipp5bdk9c57bywok8kszpgpkrehgjk @n,1 \
1in529bcohjjak2vn7vhx3w73yttfq814qytf1ohi2j7mrto9slykjo6gwzsixzuzssxf8ssymeosudqjgleagsgysuaidceb57yhdcm5kqgw @j,1 \
1f9ix0ragvqu7vol0279t4wzjxxbi7a6c1a7f2iykumpswhu4f7jf2jyoowh692iodkq3963slx12gpjvtgs5amk18dfy3yxwt6rrxlank03113z1pb754ow @f,1 \
x2qd1yrssku3ly98o0tyqhlkm482bqv5763h1ln6axg01lrv9je9v8lmd2n2jkkzlhyv3ymm7poc6m8wcgg1hgse5v3a21q9rt0revo2du5tn6739psa28g927yrrpc \
jt2it0rnmbpchr9qex4a5aomr4o069xopog8llfs163jk6mm4rrj0jgz8wyp656jujundydghzrmw7ni8abt3a6jj9zkgzrfdhvxpfytwoxhjfzg7czjguwyqjz88u634f \
1aonuhi1lzn2r0t46nqpb60b0dd0k9uo77s8o3i24kdrfi7oepflx4xitkmax5uoqer9027109ce1k4h91qhhfor260lasvj5sg7j9sxbkfa1hexlvz8tcx6t3ivrkn72pmalts @a4,2 0 1 -3tm87p \
@31,1 -3mtl3l @o,1 -1hg3f @2z,1 -1jdkn 0 5v 5k 0 1 -7zzpp 9awbs -2qnus5 @c,1 1gi9r3 0 ltzrl @i5,1 @bo,2 @bs,2 0 1 @bo,2 @bs,2 @bq,e 50lvdmaod2uajbnkj \
44r39rdgd958o5zwg @bq,4 @bg,4 @kj,4 2j @8,3 @c,2 11 28 3r 0 @bb,2 2 3yiyj3 @b8,2 1f 0 2 @10i,3 1imu7 ntc74 2 31olh3 @109,b 8t2zt @6,2 eesbl @r,2 18ab1 \
@bw,2 3bw73 0 1 4mfu1 0 1 ihrcd @f,1 b 7rcd3 @1t,1 1 12spej @lv,3 0 @109,k @3,3 @u6,8 3 @ti,2 t @c,2 3gf4h8 0 1 37ielj @tl,2 y @9,2 p @i,2 @10c,6 @u6,m \
@3,3 @u9,17 5 1 gjdgxt @10f,d @b2,6 3 0 @dn,4 6 0 1 9 0 1 g 0 1 w 0 1 2d 0 1 ke 0 1 4h5j8 4h5jh 1 46 @1c,1 1 1e 0 1 2 19sq85 1 g @9,2 1 1i4hwj 1 8 @6,2 6 \
0 @op,4 @g8,6 @3,6 @ek,9 @d5,k @10f,a @2x,6 6 @c,3 @26,2 5 2d1x9z 1 2 6jj6b 1 gjdgm1 @26,2 27 @l,3 @2f,2 @2l,3 a @r,5 @2i,9 @2c,t @3,u 7kqc9n @a2,1 \
-inzsf @ad,1 -1s28tn @4,1 bw8d3 @4,1 h4aqb @4,1 308b5 @4,1 -54k63 @4,1 m 9 @c,1 jgnjsy i -8x8gbnxj c0i3c37k r 2rzipv2z1zwv 8xvjeheqm1og 10 cmd syvmjkemv4 \
j 3gb5y98oj 1vdelzhmg0 s -q0f78v67t3k5 gpocz06ukizuo 11 -3fq0oyxzg9xn p2ijgia9ushs0 t 1xhnooh527onn85dctxtl 3aexwcpxk6nao56czyl7k 12 \
-tfpefmka59x19wpcjkkn 6ktvspfv4dalcacpzx6f4 1k -gnb8ul5rolgy96o0 27k1iezo5q4alyy4z 13 -ql3mb7gv1j4anpyhgqpnv7d09l4xi7i5 nwv3lxh7tmv03sthufkgdyvmlzhay20fe \
1l mpun0o17o0km2iw5cneis2pnm6y4lj40 2e33ylcis5vwes2y6n5n8lhk9ecj3eln5 23 -vq50rh3n0nbwljk1et66iar1xtha3vgg 0 1d \
-6hb5bf5vh0fyatsqlety3g45zwzo9zxfvhdrg2s7tss0zk qbcfl105f5eqtn45u5eghgzqd77455alm5x266o3qskfxz 1m -291yrbn8x39het7myd59kz2rs4x5l21cf8j6lhn7h9f51c 0 24 \
-jblwl0nfwqapsuzrg2ucimbeidvybgf6bo88vfwb9tzwg 0 1n -wg89hkcymoi2qknejdbgl5vuqlhxhvhvri8j6qvzdej2269uo \
13v3jhsgmuvzu5m6wqgziexyii3uo6714i6zrb0mu6z2xqjz4gd 1w -4va2pxg5k00tw6aelx69vtc7zcv9d1cy6nypb4lfz89yzbne39u \
c6i2yfp2zfry7ps4036umkdjnj6ddw5cdk4xcd6z84pwb43qczz 25 -9wh0k0czdchjh1lo0ycytxu19e0w008nz7zejgahg4rmxxz89gv \
od05wve5yvjwffk806dp94r3b2cqrsaor49uoqdyg9fsm87gpzy 1x -6n2py8ulbo0lmmp85kgx31m04cc0l7d1lckm42nf7mtj74ey54at6pe8o5buc \
76xsc9evpv0bp5ewtfgsnico57arjsp77cuccvoaw7goccb6sdxed965uamln 26 7ghwbgvdwvhnow9crj7jnpn9koqtf8l4g995gslvq2w4m0spkhfr43k6a6q00 0 27 \
-ysm2qz7z1xx7gdeve14xbca09omx5n5dkqoftwbo2gmi9romvupjaus8xhdiftrfv9u 1o01xmnkqoswe6sm7zm9v8gfw4ee5vrsxhu4z665dya83g872kcnpoa1097bvt8961yj 9qbrwh @1x,1 \
lttxmar 3kr0k6yp1m9s @15,1 9jw6fd5u9glocxds0 @11,1 m7p6mges20bfflronhyay6x43dsk8h2ps @x,1 c62qjxkqbm3zf1dnceyylwk6tid6d2i6r7g4heimoikfaps @n,1 \
61lohea62qulqky76n99y4ryx1d7ifanv6umqaoo4gew516e4jr4 @j,1 l160f6hhzczeoh03y6c8pgsgmgu4gqgcy6u5amec5npc0g2obtpg45mk09oetc @f,1 \
47bw1di1rccjqmh58ex59wqofguz9b6lt4pr44fi9nc575a63mp3vctffecvmm48zm4w9log b1hgjcqrhnt7aysys34dwh1akecyfmla7vmvkij5qhdr41xe22upzsmwzqwvnjjutw7u3iekil3 \
pbq5fvmumy1p12tuifa0me1wi57phcms1llphwoycn7ctud5ay60sx8de690q4ikherqvwqfku50p34 @rp,4 -gyrj4r @m,1 yojgp @2n,1 -wv89x @4,1 3yi6o9 0 @rp,4 -7xbx0n @d3,1 \
2fmbep 0 syzth @c,1 4drx19 @6,1 @rp,4 4ltjf @g5,1 @rp,4 25g5sx @c,1 -3zpxvj @u,1 -2sxov5 @s5,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz \
1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 7li9gdq2tlt73evth 549m2c942qd9avbi8 pw5sillrohzracxp @7,1 oz1zkn @10i,9 17 @1g8,5 31 0 1q 2 meqtz5 \
@fe,5 qb7j3 @fw,2 2m7civ @17,1 @9,3 @ft,7 ebk1d @6,2 mapln @fb,2 au7ih @6,2 eibiz @6,2 sv0zn @6,2 sv11d 0 7 u2kj @rj,2 2h4w0x @9,2 b5361 @10r,2 @ft,d \
@yi,3 5ighn8 1 h @6,2 89oqg5 @yu,2 @6,3 5 @l,3 @z3,a @3,6 10 @9,7 @o,3 @106,2 5 @6,2 1b0m4x 1dm4et 1 ae131 @1f,2 7 @i,3 @10f,2 @1o,3 @o,4 @c,3 @1f,d r \
@1c,6 5 @l,2 2n 0 1 2r88t1 @13,3 @1f,2 @1o,3 @2i,h tf05x5 @3z,1 -1xqwb ntc74 5k4jf5 @4,1 1sl1mj 0 qj6rz 0 icbal 0 -3e487 0 q 9 10kkd bnmhw i -1eiaf684p \
26qwx8z5s r 2dvj9de70oov 5uz99a1511q8 10 2ilng1 tawaae5p58n4 19 2b2hg6ummcxol57cd1wx1wosnrcnamk9 6pbt28q9s1smzibd7wqj11xf3ysiygb28 j 254jjofhi0en9 \
pk91n0cjw7gg s 5qye2e0ts5vwy9hh 1whisw3iqpimbmrk 11 -1d7kz82rj25 9ifm0ghlpjl3m5ts 1a -8t19a19yajm5cu112kben17rq6m7y1qwkyo3r \
nxpyroy3e4dh9l096xp88qcnuldkry58vkx34 t 1gu291036y6ewz35rk9r0ebn kfnhs2yi3jzc6pnv87mtdqrw 12 -1bd22xeqrxwd3dvjqesov1oj9 5ocixstl0zjtdv4moa4c5tfqw 1b \
5b2a3hdcbjitlai0j00b456yaapgd3xwxg7dmvl2r1rjfr ea8f263y5zkdwt4pz6cg57mrzn2p2ky47z73gwz18eifr2 1k -5xxe8a4wfg9fvkt3a6gow f95tln57rxok8m4htt9qz 13 \
-24739xzegz3y75rawklkuifkx6snch5mlrsum 500q4ty76mt14oa7we9eap6m0y7t8ljn5ho6h 1c 1gb4ybo3odcrd3lg4h4s7wh3ezame10xq065sep6e52ql5gq2bno0jmlc0 \
20hcyol3svlzsgx3wjveneif0m48c95umrkq7p953f93ic87djm0fhia0h 1l ldpu9xu1swgteaxd6j0pun24y3zqfl4yjnk 7788tzxenya4i91r7rqhphjlmyveqs58uy35 23 \
-5zbe38zyj682kspmr9llwm2e2hvkytecjwn4 0 1d ps9avd50eumqrr8tfpabab03hfpykh2p6bb5vq5c1u0uxqwitqfroj6akm8gr8vmqp1c78 \
4gm28k2jjrt0ocpq9o17idctsdp1lcm24vtrl96tw6ug8p49oo3swv5ejhafoztpmlxnkcd 1m -33x9vvbuxyb0dexiejdu7yoxblwrill88i9tuhygxa9mw2bl4 \
fyf96higighgipf19qd1ajby62gebonq7b2j7pt2yn6yewu1p 24 -4q5eigunudxfm0wfctr5ddq47t3lxozwlcck2b53dyq0r6k1s 0 1n \
7ftucu5pnm43g9x7yxprg65uwhb5xmhoyejw0rehxl4yqcrf8ymlfsmu01fbq2zn4uydinpi96whlp5n8oqme30u9xchzk6zohdjyvr81qf4 \
jx1lwyo4q5je3mekzfn2901jv75cro4cd0ij97rw84798qhfl5riulbercnrfnyf6i1d2zq3d46wjs3jymr8jpi0qga8eq3y0weetnqc4l3r 1w \
-dr17x4qnyq9lahy81y2kam4c405vr2g81b854fxmizdbhtdb02f84f3netnwr469ptdtkdbx3knxf6h5gsw3mbjoqwhsngxq2sl3qjumfta8 0 25 \
-fi2rat0xz8q03fzllbqd1ko6zo945fysl078of9dd75mx3kxvojlcan22ekzz85qgjxym859ia4lhzuplfqrfu8srrp4xnin49nah4ikg 0 1x \
-xd6n18uihdzfrarwpeh52godogqfilqwzirgpeyu7lu26wcnlwa6cxzl8rumv34unrg35retpiwvzh56h6gsiz7wfxjhynkbnrjo4ir5phnda9bw4qe \
13jgb7guntcsrjimo33hidtqqo5y0k50mlwmim9fqxetl7mdu1vp3f5r90fctld347b29qikd0ulggqk0vqzj1zu3xllrpd8v9c1x7vyfb7xq4rubyvp 26 \
yoz02tfzo8u6o4jtf1myxzu7g6n9nh044o9c3sat65s6mgfagd949appm420b8n6vhirmihfdefxt657x2ow6qyo1opwmxy9pn2hdw0l9srlbwktam8 0 27",
  "-7ovpntbebqu9s3lacbivcwkrvfm5vuqzc0380g6vb9eo5lu4rl11tkl8day2jornw5mxlt6gwzqt6sevbnid7v6aqyhw0kpiwor12h5rjukgvyxup8b23jv5a8 \
dnlj50ktn8waxvf75yts2em8nrw7clwf4snhcp9sky60ohsm7oropnej65k3q66um7xedf4wmi38ccs4yf35nofp2lnp49kq37jlgpblohs047wczddd46czhv 36tazt @mg,1 kpeiyu5uij \
apjnog508hs @18,1 27c2tlvry9wl2jz0y0bw8w @11,1 32ei2rtfkgwe5pv3mvxvd0t21avz9gybefhfk @u,1 5q4amn5dq9pmmiq4jo5iccxtvabr4kh2w1zi2iqfsnflm450xs @q,1 \
7u4vxe8v9ma05hk41dvyj5oqb7mwvtmdhigyyyoxydbfnyisbn1a673yelsorl9tv6rm88viemstj2mjifhl2aibaefkns2sgqsl5451h648w @j,1 \
p7ym6j6nvjgip04m7ye5b7m92utsryk6ly8oy0pz23o61rwud002ii8ei8hlwe5ubzoig8hj74839jq67yyd47z1ns242v033zhn22j9fpml1n53spca2o0 @f,1 \
11jua4t3ue4e5cbjtc8shydjw3hq00nufz3llm6ntdwjagepbg6w49rypgenmmnajjhgyicvhx600ze3qfg9ja1277xtu65kc2dj9v4gq1p6qdwg5vjxj4ycmfp0d1c \
175obg9kwmbzcystmhy4p1mav043s7qddurrxgfvle3qs6t1tdorbal7hjrrmtx7lo98m6id010esi0ei8fqnbll4w4sdm9zpkwz15slzmjmiqfyr2tp23gggm0bg3g1dj \
2vqxjqcvhpod0z54sv86q96rcq2yztt7ob9othsdv12vm5gqgek4i5nt1v9g2g1cqkaomv5hzfo5mqllw6cv7kt6b5s3ijjfhcwmvfru4xh2om26fideo8l76lqxwxhg97x62o @a8,6 -2fmbep \
@7k,1 -123yvv 0 -78ltx @a8,7 -yojgp @9q,1 -edpob @g,1 27a7v7 @a8,5 0 @11x,5 22c5qf @e,1 @a8,4 -dkdafdgcfbl j1ap4j7nbf5 dcr9psor08w 0 891cqh0m0a613kru9 \
8qtk8kr5pdpni4zcw or427f1u0ui3aqbir 17q3t6vrsiwk9iowsg 5l6kalfv4wwfxqf0r 4des4adkuoutr2hog yrqv2p3163i7rux8 2r0g8to7c3e0d6xa3 mdr2gb @a8,5 @11x,4 17 28 \
@qh,4 31 5k 2g 1 @9t,3 bnszj1 @1at,5 o1jf9 @ab,2 hzw1ul 0 @ab,4 3 @ab,5 91faj @l,2 4hf79 @9q,1 1 agx7f @c,2 7lcwv @q7,2 8nb5l 0 1 yl8jv @1aw,2 i5l55 0 4 \
1ap9s9 @l,2 594n xhms @ab,c 4 @19k,7 @1ab,5 j 0 1 u11iv 0 1 7uo7o6 @c,2 e 0 @ak,4 @i,3 2 @c,2 3 @1b5,5 @10,4 @1aq,7 @3,i o @9,7 @19,5 4 @6,2 r @6,2 \
61kpp7 0 1 58wdkl @9,2 i 0 1 d @c,2 7 0 @20,e @23,s @3,3 j @163,3 4 0 1 m 0 1 gjdgv4 0 1 10 0 @na,4 @1ee,6 @my,t 91e15b @6e,1 -1lfvt ilsnk do8yd 117lb4 \
1o30qf @6e,1 685ur @8h,1 9fbh7 @6c,1 -322dn 0 q 9 1ioztg jdhc2v i -5wtg0edp 9kfo6qv4 r 3naml6txw5rx 8wf2i2s50sn4 10 -e6t5f 3k6101420bgg 19 \
4seyw057vseluqyu2swmw3lp6w9mbdl g7m5dnll5uw4t6qkg601a7v5agz5fxfk j 38rf4xfr7nnsp 14dixmdcty7ls s 16f276gg3p4h6ra5l c0p1wb84i5kk854w 11 -3jrs2cw6tgef \
8chebfsn4lva1nke8 1a -23p35exsyoymlnlwkmfp1682e0kfrtr3s3jxxlb 5u1jpb2lp9v2z1xwvz6qjsflci9ls13juiuu60w t 4fy7j4xvmct4zubwz8i9ku9 1b9dgfbj2wqjwabe3l6zmtnk \
12 -g1h8dqwlxvtoql31t3cxwif 0 1b f7we5cjmrc0j2eeq6t2p89l67xq9hk11xrj859ncly38t x1afajbqdo92v5t3dlfquji6x2lqcmbkc1vdirbhnamq8 1k -2hejdo0cw4zsua9tkw0 \
6cm1mrbs91rfs1b62np 13 -1q30rkagc2vs3p4nh994woqjfdlg2rgk75zt 5mgcp4vu5nnv24aqzv2xqhbkmsxij2cytgsb 1c \
bf035ey17a5a4jp3z6sntd8izc6r4pp3il4t0vskoxi8a8dal2a3dqsnao haolyi0ghsiabl4g4wglqgzarzxwpg9lccnmugry7089svxl0b11ab2je1 1l \
40mmaebiewfnw61rd7pwadlk56nhjg5jwg00 1puzvohq7q8ahnba8yhwb3ajayu8ntpyn04nd 23 -4ep3js3ae4me1zaidn9rih7sbnuue4ts5pfk @9,1 1d \
er0enwlfle9xrmwji6uj5y8ct6o9y3fzmxkuxivud2a4cdicaitbo2817dychotrxatq4z 36jxbocrdt7u7e0yawz4b3qhunwch13t5rthaeu3wwajuplcghtpjb3pmcet7cc9y8luzuu 1m \
-2w3vqtkb9l6nkgo04k40hkae9ewefyoca9z13oa5f0qb0fk0 dnmtd7s9ryi2sa64bkqk3e5minvigso16fngowq540wpqh4d 24 -9pwz8gujjstp9mtvmrygdmyv5n5ip9rg7p05pf2bnrwovccg \
14ywg3nctbvi8cuicyq7oa6gvjzmjee03jaye2q6fc2q57fd3 1n \
38zvfwpwavlvy3chtknilrh5sknh0i16cubv4j22yjb0d4npi2y3hiessrnc93eex57xb9lfzs3b6wx0qka23pn4h14uwjtvn0bcqydk93400 \
9ff0rhc9o93sr0lrgh21ximpigrusbudddevdhrwfgi8cl2ig1o2ds5tcsl8uxgii7crv22fn1y66o38d64nu67k2h81173u9i3mukc220b5h 1w \
-69ueadhys17koj8w1qt7fetsrbia1rq9kip55ruq71g5y3rye5q200702r0whj1i6aw0vq36wmke2id7dru27ojkeeoz4qfcq99ptu5ehlt6o 0 25 \
-7gqk3oyvvxbdel0nt5i4ilsjditaauhosb9avfem0fos6b81xaqqa194txbtmodwvocs6n4fpi18x1kx8zmjjn19zgdqp7ramd7fhdilts 0 1x \
-y4en9j366f3h3tya45rdtn8wyj9wnt8wkmy3xip2mc8lkjbylrls76agc17q6uom4h2jhw89876pq467c1zksbb7ivmengpzwj7b03yinyza0d8vppj7l \
13io89tlc5fpgv2doyja5gg86m29tf2havbuvp4c9ieyt9vab7edkug5ygqerfizpt2wxjnauwquv4t88fjzthv5th7gnay7shlscxybj5xzj2wu0g6a35 26 \
zq726nsavllryxc7fl7vqoingzhgl0n36f5wuj03ccviuikf3s87zw6x0nd79cv0w6ozevy0mvcz49r7kzbnf7ofye6lb0feck7n2chf3o7sx4z9kzf40 0 27 \
-1s6xh5yk999wfm6qbbfcklkj4rngdgjbcsyqbldkzakmxncbsab3ptl39c76vj86wzrd3vbe6na3sd7yi6ricyqdheccgjdn47jw36ytenl79sxpprx4176leycu8 \
32kv41fdadpshapzvt096o5sejbnvop53yzfte0wb4we0myl425c93hqji0rotkizs79x1udua3tbevyhaw5y9g3cz52h8uz009n6vgwbpygsbiui1ilqav1gsatr @24,1 @2b,1 53ymlc5i6v \
2i48ku15wuk @18,1 157v8xdk3zn3spy5lse8 @11,1 jp9bbev8mp6cz4ramt97dfb80zis8bkvjij28 @r,1 cvm0sf8ijkedn3va08h3xfni3jazgd33jxfihw4blo596rlkw @q,1 \
3eyzrdi1yoj5q1kxvs3c895fb4knlv0no2rhl6y8l0g0mw7y230doy10egcr3gkbfmhgxt7ykleiy6sg2ene71pwmwz6zsgxp80mamcsulxgqo @j,1 \
ove5xj27xhct3lswavluce6hji6wkfw0l2imq30pb3v3mzepj3dwkzc4tsngh2qdafbzhb55rxk5sdi3r1qkvsnky3room9onx6s0ubwejfw3orfr5m851ji8 @f,1 \
8c8swhm78ltji59v9ktprwoonaet1s0vfkfuzw1ot54uk2pf8qzzjs5w6ny8fu5uwy8hsl55wqdsn2fpvacvv9qp15xi6olelawtc50gbue8vqvzprcunsdw1pgjorlz4 \
9r8h939mximnjnc221z411xcsutgrjunutsfbp3q40s3ang9y0jor200jlyawpoledbea2uwvbqrknteixnf1y8qyr2qi0iyi58sjynzkup5xy0b70dcawhd5akr5ue4b6j5 \
nc4qn38zseejj86au43577s13js5pkjumj4g4mbidffveo5f1lh815ugf08d1lswzn09wmxf6xymd4lenzgppm5zpur65tyvn4nm4ua4aqpgwzwodwe00hfhjftwi7j6q8tnqm80 @12l,4 -f4wu5x \
@31,1 -7tf6r tro8w -pwbn @9v,1 -6ad lfls @12l,4 -e1mkzz @c,1 -1pgi65 @10,1 qixvl 0 2bf28b 0 @12l,a @ce,e 1bcycxj0dt62lstoz 13cp12le7o7pfrmf4 @ce,4 @12l,6 \
@4,2 @22u,4 @1u,2 1b 2s 1t 0 @12c,3 2109f1 @mg,4 4 149dd1 @9,2 44s5ub 0 @9,3 @1n7,4 1r1dl @i,2 2zxqz @120,2 2opt9 @bw,2 ealtj @ce,2 2130z @9,2 425xn @f,1 \
b jm59l @ck,2 4wi5h @65,1 @c8,c 8 @c8,f 89oqfw @9,2 d 0 1 7 @c,2 @1mm,e @3,3 13 @1fe,6 @x6,6 5 0 1 f 0 1 3b 0 1 gjdgs4 0 1 t @9n,e @9e,h k @m7,7 @np,2 \
@x,3 327jlb @c,2 dh5xbd @c,3 @my,j aadudv @4k,1 -241goj 0 -1tpvv1 0 1csd4t 0 31q77 @4m,1 9z8ev @a,1 -aj4p tro8w k 9 @c,1 oxouwe i -4kjq8439 65ngynwg r \
2lag0ldeatz 88x8glgf75s j 1sybyxz2n y6vkc60g0 s -gwkku1q12zz j3137fqp7i2o t i9rarwlj2pxowzn0hq33 sffre9irtu509gq5ed4g 12 -pqchirkqqo3j7k0 \
7n1c7pck874irhov 1k -2nx3c1e5gsxybk0 eh4fka4uqwg58id 13 -8jp01ieigv1z3u4mjq74gl1ncrh95a8 2mkoffk66cpygia4of3xjo9opd4f8yc0x 1l \
8a9lovn06pt2msiayrld3oxslv757a4g viw556q248nhi3dk51b6k388gdh2zg0b 23 -b8sb7w8dxitgvql5wtiyg8dv0i2nfmrk 0 1d -3aafkstea1b73662hznlspl7o8ghdyl398wgr \
c7qo9bbp1bs176mkogk7j5eq1iiyz1r3bgiap 1m -78pseeiz09yy4sz5ue3ohns8iuos9a6a7ru2o 2di6pt79v9ag8eae0r7xgq1v2alostc9n87k2v 24 \
-67inne3syfjknk15b4h77onbff7kpg9ivu2o 0 1n -923czpijvuejh4yuh8ykzj2o4xev0hinj2cemu4g0 bxarswkcupo3b2qqfpxslb67h0l20fsa7kigwwe33n 1w \
-4ulxdlpqwbyaeo2kljzatku4rvj5n4vnj3acupmus7 0 25 -4wq6g57mp9lr3f07897d87sp82b156pstsy7ia52bu 0 1x -1iejf1bhpt8ely579c1ox3xbnu0faia1lnkycdacsyetqf2ypan5r \
1oo2ydvnu5mw51b63xf312me111a1a4vdiky5p15gvfi1hahbzeyk 26 fq772f7uqd655qmufidn8cvld1l7tmmj7ts4dcqbprbwvgi4lj40 \
f60qlgwyjeq19bsizcrr9nli99bibj7udn8jf9ad7uvidbmbzuqn 27 -1ende2r1elyshp5f4qvjnlblxvtusodkwvnmrxk3ijull4hjgmauougtkr9o \
2glc7mcba0potsthvdoxplgbjq61yw6kp8wffur5uussiiwq708dep1lwd7z cgufg7 @1t,1 3uh1u62r mwsbi3lm7w1s @18,1 rx98x7b9jjwsgsg0 @14,1 \
lbykvscxkgbrd51foq6dcn0clnxkphrsw @u,1 17g35pt4cfgvs6f451e4glvhepzsax7qjtj1uyo @q,1 5m0ieh5sigst7vgilefldnf2fju18rhysqhnks8e58g @g,1 \
13myfau0a30dy4t74195nq0j8iubv7689497sqf0yu3oqo5z8i7xz4 @f,1 6egtdcys4nzj030gns121v8zhmkxrlbhwoknm3vok21af4eomocqdk7kliuxkwsg \
44oi3h7i6dnphc3zcnonzm2ioo2tnaultxt7qf2uxk6h1bs9qyiojal3ntfbc94szgn 9cjjvf7pkpug9siikmuqq0w47zyzdtg2c3rbl9loowhap9g1hbzmkmwb22xeq1kn1k5cq2o @md,4 -g7qck7 \
@m,1 2x0a0l 0 -77g8p @7g,1 5h8ngj @1x3,5 -f4wu5v @6,1 1xd2xf @a,1 141slx @4,1 2byd5r @7i,1 @9x,2 @9t,2 1z0xyp @1x3,3 @a7,2 2f564b @g,1 -3tcxsx @e,1 \
-ddwn2p @a,1 @1x3,8 t0jz6a053grwk1 jgdpflc9tqi2v4 @1x3,2 cqr12p @i,1 @9p,4 @9z,4 @1x3,4 @wr,4 1f 2 469m7d @9w,5 35mhf @6,1 2 f7pfb evu4g @9,3 6 5ae9p \
@1oa,5 cbhgp @9q,2 k4171 @9w,2 ymon @9t,2 p2ie7 @9,2 eaz21 @9,2 225n 16v7k 7 9gzv3 @9,1 4 195hbp @9,2 2iajxr @6,2 @1x6,i 4h 0 1 gjdgst 0 @1x6,c @3,3 14 \
@at,9 9 @9,2 2cczff 0 1 e70hhd 0 @1lp,4 @ks,3 @kj,e u @1u,3 2 @ah,5 gjdgwt 0 @1ny,4 @bn,4 @3,7 uoqy4z @2z,1 -f4tej @3v,1 17cnt 3pyj4 bqds9 @48,1 2comd \
@g7,1 b065b @a,1 -5vbl ilsnk q 9 2oc4wg x71wsd i -77exxfj ck129vk r 9jfb3ojpez jri4ut0gn4 10 9w76yalmup 7mhzvfuyf4zk 19 2qjja8fxz8kww2uwuuc8d6ypfxmk5he9 \
ekzu2p732j7nydnm175zdvfp0yih4iosg j hc81r76wjogd 4i8c2g2hfflk s d3wp1b2fx0iowzl1 3cqhbde73ijafssg 11 -7zhr11w0xcswhu6n xjct5pxyz5cwdzwg 1a \
-1ne3x3ol3pr2dt35lna5b73bxjfx3ytp1umyjr 58f2mj08xin0pxjmmsc1fof7cerc9vgorixkkg t 3gejhm8hxib7nqnddstzm u7hau6nrdpo64jhkyijsw1 12 xesle6rpb8zs62yy867zrr \
15ye11x9011nkib2f3xri4he 1b yqwnuve4qq5kb4u8fi5hfngsuss46oifx6izf29c404g9 2wrcvakympk7ll7sr7yhpe3akp168x10srnmecmb5yuib8 1k -13s8e3aay4lfvg67er5s \
2i776pu43y4ztzn0xsu1 13 ufaycwk4i1mdlruyhmsnoowml1iiz2nfr1 3pmuz5x5hns1y4dym8fwnd0n89n8t7w9o8a 1c \
a9h2ypkyryvci5rhgq8hu4kpzliu9ceamdav7cvdk8x29ddh3xiwbp80 gomehu0tjstr34ogfc8rtk3givfq93uu4cqzq6i7nmr20un4nq1v91xh 1l 1kre97qi0o8t2gqdrjzr2orsy66ku2134 \
dd33ilbckdlsm1e9f8sgqi2bmkboisfd81 23 -bl9xbvv6veiw9cpwsqsq96n91whh90i5fk 0 1d -t1503x3ef6u2e2plknoez88926cstz2x3nkpbqoy8g32ygn73tlq4mifhmfqpyt9wdwt \
2eltnz0yp0221ng8fk5cxc21qmsz051s5es90cun14p5yrm2mpvps4m2ngubyix3iu2xo 1m 8yi02tm29ipkszr9x1vmzs828e9wprjn33yusx8g05jey \
hcbtakg5xvmfdkhouplzmx8r7ltgs7rq3mqw31rc4wx1q3 24 285tgf5ar78e1u6t8b92bbtudptldu4b77h10z2mn16bgs 0 1n \
6yhbm9ft1ycs6amrc6nt536jdwlnj9mcmj2i04hmsdljaab46coxisze6tvfnr5rtvsopskun0mdhmo9xlvwvqsh6ilu042ofu3bz4hds \
i4u30bw78u8b1so50r6p342rq1bixkxlr3n1g1q67457w4uovg4vner8nvcx6dq5q6r27a2qz1fefanv0ybpp1aek469jf2gy97omk3jh 1w \
-cvdi92fzb763yfichzrbsd69yh1dlri4va7vbwo7qw30c4254g16ov4ejuyz2hyszp0oxykgn3xr9syinlyriwc1f38f4nhust7l5tg5c 0 25 \
-n5eio32sudubg73c0kcr2gruedfzr6hkqnoqb2po20z7j74toihwrcs9a8h8ehnpvl4soekbfe1ysnaasenfmpggfntemft157rojk 0 1x \
-i457xgeve3a652h6jqdsv13uhk5223worez1aatofvrklygoqgia0kbekndivmhynq0rpdg1xqqdjolbtw3q920uqos287sadz5jhq3k7fe12tjyf \
lf1qeaojflewhzkei9saba1xoqwy31efn9a5lsj92uxigefa0h9smd6j87ibh73hthfotgecmq0nx0gqzcw9c9mesm3sf4m3w712b6zga7oui97v8 26 \
9tb4tudggcd5t1vqhg4tatw30za1m2bs7a1kb3uc44tjutctslvkysftmo53aj71pma5yjvk7i25sxlf0pviwj5y69ek1cjny48192xd7jbz0k3b7 \
apiv75c9pspg8zs794w55n0yudgh1ip7tmn2sw9mjfgr877n08mwb6l9m3r5qljqwqpueq76bd0byi8dhog4o4t7eb1w7kb1y3ij5lhq53uf94lxm 27 \
-1mkzxp8bzi5goeiyq76ilfisf0c3npzsgdyak6lo80saqn54byl6w2doyxr9i0bivc5dpsw7xrar3lfp9232ws77axt52693tm2h34ugguv015x705fvl2fe \
2wt7arwy1cb2h7yzqe3ht1ncm6qo7ucie45g83r7vqcudwsx6dosl3j9edvyc099rawl1hbetp5yjn40dgrxvjt2sozdc9hrb9duqamo4799h93dsbp79mpd @24,1 @2b,1 420av028hhn \
31ssqz56kge8 @18,1 gcv44pz4q9uffnlfcjcw @11,1 5o05d5bl8prbaew7rhas1m74garjgjd8agw @u,1 4s4vjewsr64juaefcxupd4202o3pp95uz0u8sgbf7zx6vwg @q,1 \
8hok9jk88k4om1ricypztxxgvxs5weyttn1ajrb082zf7mgihgfrpwain3e12ds2bye9xujgvz608ib6eme4dqjmpoiiqu76hdq53zmtxc \
5crflko4uwcq4hw3mkg2ktihf6q8irclwtbjeg4t9pqdm3lti4bg5lamt1vkvarvgdcx7d3l5oi5z946qu82c2elp5iy3s5iz1r9ksqv2jx7mkayt \
2e3yms4zaricct0fhmj69inxduybucpkilzw6tx2qglnl6jdlpiokwi5xy3wazij3bxwwdtpf8tcpqkfpacapdkbbk2ph168vl1kv0hx24zorsr35hcu8 @f,1 \
84wifsh8kcbkublx7q54wq43ouz239f2htdjrfazjsiqpdq4f1qam7suu2ax1uor4sdcsqqaoqw8uhlof2a36ucopaq6cmwv97hcmursomp8q9cv8k2378p6d6gw \
9di5r7yxudnvcrjszxelgjx6wvnm5nnh2cjhmxi74yug0bzmyc6f104k9il3divevy26o7q6jlc2grbph8lby0kucy32txr302prsy8jcssxc3bl7nxv6i2ci34wemb \
m4b0x48q0bialkl5qkar8289xz0ouio3wax64rldyd2lduhq53ifdfu5k25q56dpz1wakqwu5ot1pca9xwuc2ro0tcw28oix2ixia6jcz26xccm71yhe7p6oznfi7b212ps @9b,6 -1xd2xf @6b,1 \
-ugbo3 0 f2opd @37,1 @9b,6 -2x0a0l 0 -6fy8v 0 le82j @76,1 @9b,4 0 @vo,3 @9b,2 186st9 @9b,5 @1lv,8 5hqa3lopcdbxlhpgr @1lv,3 mwrcz1 @ah,3 @91,2 @jc,4 1h 2s \
@8,4 17 28 1p 2 9bf4lt @vl,5 1fdvv @1k,1 2 k6rthj @1lp,5 2be39 @8z,2 @f,3 3h5if @9h,2 10bt6f @f,2 9hrwh 0 1 pz09x 0 1 vdyaz 0 1 vdxdn 0 7 5jyj 9awbs 4 \
2ix88h @i,2 2uadb ilsnk @9b,e @1tc,5 7 0 1 4u 0 1 gjdgrv 0 @1tx,4 @1w3,4 @9k,d @3,3 z @gy,7 @14n,5 7 @6,2 7fcoaj @6,2 940slh 0 1 3 @26b,6 @15z,m @1yc,5 \
@1w0,2 17a6ur @6,2 fc3a29 @9z,8 @2c,e sgxxh evu4g -qyhj 7fx28 1ljlf 4ng5w smjed @58,1 kavkf @44,1 azvpv 0 -6qkqz 0 q 9 em4ao 4vof27 i -mb3cxzin 1667gtmps \
r 44y8yerhi1qb 7ugw3wdpjxfk 10 -didvker 7y003y4vq1 19 g6luyr9wsz3majwfr74v0x7fhsf1k9 2etnolzxphiu5bq8be57vni42obs5uvk j 3w74txpwlw0n 124ubzxbo414 s \
5t2dvehijn9xy6d4r 1egcehtbygpxk3zsw 11 -2l3x4bcawphwt6n9 a39ohynzoxzif75s 1a -ckpmrhnuvjhpzbie1vzghkxegefg0o4bo9h9 13v009xdidrgs69qsa4n4qe0f1p21nplj7nn8 \
t 2c0bzus9q365d4ukoyadqz tyw6bu3jwsaisf4zu02dqkk 12 lm4xa0f0zf0n2f5dkjn7f 1hy0be3rzu7q50r8zp7bhj1 1b 3hc28ralg1mbaxwqwctsvan6xdxfn8osla7yiqn0h1nx0 \
9cqpq92114qndsop8ihw2e1e4w5dpaehxtv27hp9ua2md 1k -21whilqui141pymb1atc 4h2t23jkfhczt0g987h1 13 5fbhm7bnrzdjmjv2oq33eyxbmpeyh3tffg4e5 \
jxuz2u4snhhy5oqki7blen9h9k1x2stm0pz7d 1c 2q30bzrfk3rfzblgrq0paf6j66v3qdagot1dxrny9lojo9kup16z14sveo0 \
4z8ue4sr6ftc1pbk2h6m76uk6pksa0gujmgvnrzao6fjl278cmq3ye3dc21 1l 16qkh4ucc01a46tu7dg9wwlvs6v4lau9y22o @6,1 23 -g00kuvbf7o5x0tz4icl0jddg9rg5tsc8pu29s 0 1d \
-abyha85zdsegn2j8cj2bwzsy31cihwsrhs5pqd97dx3ditt24ym1vr40sd4kuy2zldwpc sb2bkm6p6ybdhk3pujcj4yljmxjdf0f4jrbuxptfq9kpi0dz0n17wk1x4dupox6b2nynh 1m \
a89nvzp3grlyymckijmdi7xsw50m7175a3iqxv4dg4pf 1b0kpegnrifc1cg7zpx8xdcne0w5ehpc3u82k1qgoyu24p 24 el0o58otdd4xtsumukvlzgg3vwz4g90tt3mxieh3yp48 \
2h2zfx358jr5r6jd8xykpc18beye0xjl1l9lwav6zxsj7 1n anuel56ssunkooclzj8azjfl4yhtmj56yd2di8c9kp1wp3uaw7va9q1ns79lwaeizn2cird5rex0mcc426l7x3labutos1f0tbieps0 \
t6664e6f3j5qjrpu7do86fvo8ixhm5zhr1merp6ri2mi09a5w1y24d3w0ko01w3ulwnf9ekqz4hfeyigker2ss4ee6d1ah1ea5dioyz 1w \
-kc2jn0f1j2tw9reewvcbs8qkbrpabzh95z6sxhtpusqhhkw760t6adwigg9mu9qytv1yl7zsfq1pt25sbux30783uspyz4ew2109nuo 0 25 \
-zugea0eyb7d9mpri7l3vwnt3o2bir6hyh8onvh780av0tlizs3ua7g8vg18a2wngozk2hma3jz3qoj27t1gmet8c6980i2488tmo 0 1x \
-19hsehd09xr2zj6oicw1x8hbtj3hzy35agjv5yu16bijx9ouuo03oroblsng6h8kqad083byjorjrzaeguynij444lk7108hfmsbddzxc11sm9wk \
1h4zayodylb7t83kpqm0ty1kupjpqhs8ghutyrbllx6mz8saan3xc29tytpjoo2dfqh0c8djvijlbwjb0w1bc4gojuzk4yrzashz9amgv0mvsoj3 26 \
gj242x5rm5rfikqq1vv6clc4ob1qxflif34djgjamryy1mlnjxamwi0ijfjiy3c64vwhywqnyiyo5szwpxc74iqsy2ie50ilt5so5jundtv7zt4 \
hpnrnk4nj3qlqp6wkvc9zciy8ikktxethy9zl3v7b27nqxffjpb40r9zlwik80sh8to42simi6j3yufoaofs1hk6mbupnlbrlhzr3jhmc7mlk6d 27 \
-3gm4dxexctenjp4vb09h7x86wergz6vrxsa4km9csv8g94qgchzt775ei9bxyn2rdt5tavf94rom214wyy50o2v2qu66rdfhxxsqxm6q8dwjp4av6pssuc \
62q3nqrmecy12tsmdc2hi3uv1nzr6az4rojgrsu3skicixejjqojmds58opzdw7piyojzf3xbzzeuczgnbuyk5y91lb8vw46e3670qeqnbprf1zwokcb3j y5qxfd @2d,1 6v40pwmzat \
51l57ndyfds @18,1 xn68g3r1nqbgb2i9qlfk @11,1 6xv9ap26e3k4zwpquu949mjuqotukfgfd35ekg @u,1 c9rrm79s1y26nig79h64yy9vr5saakgudgc2f82od7u3gg @q,1 \
cy5hf9y06mq50o13jx9si4obb3l5f3ee0ayes1jcv3khhqddy3q4f13pyoqvpoq1v8px7zdvv83aq6vu8fppqr42rwt65apea9yt1af4 @j,1 \
omiu7vh0lbwnjssgf929ic9vcmgfph0feg41tdkws8wwtu72isfhnpy9l2w9utbb9d4fg23x2ez5jgt7r9xgwvwk25n3zrn3jzr589ypymuzh0yqzgg @f,1 \
gtkw8kdti8ssaqzzuag61bis0kuh7rtuowajrbuoyg43m80powi3esme7qye5qy6x226xxv54l7pkkli1u5yjpxz20zlx56u8kn0w5l90wvao6glldl8cadxxc \
9txpkzum9on4u1e6mpvgtc4jwtf7wutry6qtd5g9xmzx2crb3xkh89k9ehbqlcpklfemej3ichhwvh4n441u35nkxk7rxcyetpm0pbq3m4dzxuywcp74gcyhroqqd \
n2vv6q0mvjw3ln8vad6ltc170oeatsd5t3a614fiwhacbmkomn0f5gnjh8p7sdjv3ume4qyyk5kyncg3ghaef2qzux7jh6xrz7goznfu8kqlpkre0m765byo9sox6yxog @9t,4 @1w0,4 -pi52r 0 \
27g9p5 0 @tr,4 @1w0,4 5k7vb @af,1 30mqob @3j,1 @9z,2 @tf,4 @a3,2 @8,2 @a5,e aoc5bqa1dhiwbh4y3 @27q,3 @a5,2 @a3,6 @4,2 @1w0,4 @2wf,4 2j 0 @1w0,3 av4jbj \
@92,2 1f @18,1 4 l2lup 0 2 35i3xf @9,2 4f @275,2 @a5,3 47pcp @aq,2 f3383 0 1 1as57 @ab,2 3fsxf 0 1 k1ap5 @l,2 192yh @t9,1 b 4y8ub 0 1 278sdl @b2,3 @o,2 \
31 0 2 @a8,b 7 @95,9 @8n,4 @8w,2 5 @qo,2 fxsb1v @i,2 771xt @c,2 p @6,2 3 @6,2 @9q,3 @9b,n @3,6 v 1 gjdgxr @c,7 @bn,6 4 @cb,5 e 0 1 17 0 1 26jilb 5ighn9 1 \
9zqx0w @u,2 1e 0 1 h @x,3 1u5hvr 1 2 @f,2 4 @19,3 @6,2 2 @6,2 @1r6,w b @46,c @cz,3 9 @6,2 2r88st @4c,2 v @1ks,5 @1jg,4 @v9,3 @46,6 @43,j 9yd92t @6e,1 \
-258lgv 0 -et7a1 @6x,1 o62jf @6h,1 2xx3x @98,1 ym3z @hk,1 -17oyz @4,1 k 9 -tmek2 c5l6jp i -ohjj3hev u0gqtym8 r 2pqjgxogqakl b61tnhpyiigw j 1z3d2d5pt \
163phmch34 s -lghrtcbtqp nly4086po8w t 2l9f42pqfxkx2f6fea4kh 4bi4gahytpyh6phiu2k6w 12 -16hc0cfd9hs7rbmyo blwbesj4gpj1i2ocz 1k -2f4l1h47eu1mies5c 0 13 \
-cpbxnc4lkq743p4men8b51rms58sdzb4 vrhyjaltsthnr1dzhjaja19lcr5ylwid7 1l 2gnrukwjrp4pk89ioyh91mjl2s2tsi20ao 9pehjw8o3t0e99f9ucw7w2dxiwatkoxm15 23 \
-3jwmqyniiptzoajlptnfn6hwq3sdflmzuo 0 1d -7fpf93zqo6flpgjk9lna5ks1p8t5wfihwag0zq rkm9egj6rr32jbdsvmexoyokoht7cc0m27gg5r 1m \
-ucgaawox2yyx0th8wvd1cdg9v3sfbqgq27hts",
  "96vf4tie9910ufslmjgz8bk6w5xqg407cqhhdx 24 -32jk35h0rp2zgikzh97zv0547debtysqt883k 0 1n -nz6b7b593n9i9zpow46odayzybttsht9jk438v2tc \
t6vyf7xmipss52fls9w8hz08k0uis6ht466iocflu1 1w -2mtlotpml8kbtg2irvwehgj0uyr3pc1jt09o7ree059 6hj3ndrh05qe94jgua75vzs1wg6s69fygxdg5erguo8 25 \
-5dn03l6z1f71vofkn03q1o1jaeh0omlc9lp1rc7w3yf cz27ariy0bgsi92xokebrzk3swdkcivwxuqwatixpcg 1x -baj8ta3udoeg5eek88yypom9r0t3rple2m00fj0sgcvkg2dr2sgoo \
cfgeutyics969yivk05aol65oruq8dnj8recs77w6gudh7qxgndvb 26 cuz4039ncycecet1o1152qixdhlwuauvhrc974jnx7uftgavn4740 0 27 \
-2c3sy39rr5ekgfrjp9taveph65yullqhkoasp03064je3bdf4pvb3112ogpb9 43tdv1s27pp69xipvjg710xotgqnhujhf31g6bffj44qulh77h185tnrn2sd2 @1m,1 @23,1 h1v0u3z \
2sigevfhmmm8 @18,1 1br9xbdmai6j1j10jk @11,1 291531nqysoe5msn3a9pvsrd4gr4mfeeccg @x,1 elbdpb9gsoibmmre6g5vaotsc5qv1iz7e5gihog @q,1 \
e903riouwcfwm8xw3e998n3rbg8wp5gtoz8q532ong0 @j,1 xvsu28zn6lygx9fhwwxb58p18au3y3b7p7ly9b4aleaw14amscaeio \
21woxiw13uul4yrcxrq3iigueqdbqx9qpjiq35pprk2dfaqllqim2wtvtje6j 58v4c2f8smeopjykix7ua1g9ubiw6zz11lkooqoihamyelx87ndpnzuv7w07zgg00 \
4wxmehylwgig8f7hdgz9vmweqog7qvelcsffufya2t4zbgqj1vm4t9cdkk3h2nryz1v b8akvo2v4b81l8k0cam351wcgjaj40980pejkhqvqrfuke9phg9of324esnkkn25k6c8ydc @ma,4 -2089tx \
@p9,1 3mtl3j @o,1 -7c7m3 0 2z833h @uf,3 0 1 -ey57in @a,1 4lsja7 0 a2v3l @2t,1 2g4n1p @vl,5 15xqwj @cb,3 @c7,2 r6zx 2bq2y -3rz0i9 @e,1 -6lyl9n @a,1 @1s6,8 \
7rbz55ndboqu3ji57 @1s6,3 pyotfp @ma,5 @c5,4 @1s6,4 @a,2 31 5k 1f 2 bjz6jn @ma,5 fcjzl @15h,2 1uv0g1 @m4,4 6 j4h4d @1hv,5 bqc7 @vx,2 18lyc3 @9,2 2r35h \
@c5,2 14zkd ntc74 1 vrrw9 @9,2 vrsk5 0 7 6pcpd @d2,2 99t81 @x,2 bl8o3 @1s6,i @6z,2 @bh,3 44ud87 @7b,2 d @bk,9 @7e,4 14 @10,7 @u,5 3w7as3 0 1 4urkkd @l,2 \
5 @u,3 @13n,g v 1 gjdgxm 1 2 89oqgt 1 7nr8wx 0 1 17uz3b @9,2 1 2d1x9y 1 1 @c,2 @i,3 @r,5 6r3k3f @5o,1 -bm5fn @3j,1 3m7wnr @39,1 1tir0v @3h,1 9wrez @4,1 \
bgdh5 @4,1 -13g6l @c,1 q 9 @c,1 10c7wpd i -2d8cvgoh 42tqhygw r 1lko9901f1pz 3c741kznthq8 10 12b35mqvo79 xdz4ftwm6xa8 19 4043l06c6t9y6gdwo7wu0xo1lajlpi29 \
g5oesr3751uk1dnyzvbhc1hgnagzzypvk j 3r12tfr08y5kct 15htfwr73ehrr4 s adg7iengxev53lffh 3367ngyma9ql4kvsw 11 -22esi7x5oeyzi1naj ffv29ct3fcoxmwf0g 1a \
-4doomddiamgxf9996339c9ya8w2vgcsj3yli3r ey03v3swbyfk0hiiq9xohth876hijddputkdq8 t -ezdirsosvk0v9m7fxjt71p 5g8yoj4xy2468a7i2hkl7hsg 12 \
-4x0n4iuxrmn0u9qkwvj5r2d1 310z9mmqux6bglo61drfs5vsw 1b 4ql6ztnifmgdiyn16xh50vdf5qeipgpb2iiicv3obdow9 d6uwy66s91e21sludampbrmysfw1tpmu27k4x5k3nxho2 1k \
-fvbkty7h7f1zs9ek311c 10mhp9wf4wtej6i823rt1 13 635phu3um8r96ndl6wtee4ftaot68h6vr1a9 2dem5kjezkoaygp3jc2p61fidxd5rl77hvkfw 1c \
2a0ganco2n38i3yhlia6tvp87n0476g5pyjoqf81uqpr6pw0c5r8h21c0 3b16xa1ort7vpy2vfqqaa6w2lf020jrdswix32wnc5cke6u1vwnyu3u7j 1l \
-cmvtil51oplgyl57mydu9b39o40pol9zb4 49qb2trqz8ey4fnkrlqgi2kpw9nos25rw6f7 23 -bim7er7nb60edm37oi9cm0zciou6jr5839q8 ct6x8hb8xp8udayqat7di7q5osz2c6hboj9l 1d \
-2zswcz7foap1l4fbqk7jz0b5t7glcz9dsd99xelhc6zqe3bgktd0tsuu1f6pau51pj2gz4 cp7zhdid7kaww5f01r37siemzdx2bc07ev6ifshzpiuhnymu4dk3dkqlij7g46fi029vkd 1m \
-rbeto18ub0fpdqs2xw68aw0erzkqca4spf575v8w3laipuo nmbisy0w3wv8evshhvbum1evghca5zx3u7bbpfhle4bfr8xd 24 1068kwtb6jhilpzlhwpfaqusbemplcqf9arwtj90focs03k0 0 \
1n nc5wweo2h4ytdjplinz6kqogkvhd68ffxnu58wbn30c5ov7mwhlx7fh40dlo6giu3nk9wbrb7jj4te9do33zdfe29epvjhxb4h54gbwruo \
1oc7ev06iy9dkie3g25sbujq2cx4ibqere4kdbe675rs1x156633wpabdrkky4f26yy6lzqt50p94jvaoubb8ffdenm245e2u7dh5rrr28p 1w \
-16j6ybuw1i8kwszpjmo1jhrkhzcs0yw79aeeweizz87txqjtavtq34pz6ykc2rhpe29rddn9ocqkwhvfkhtx28vb8uqs7q0uo63p65yrsow 0 25 \
-1etnbyjxe1z0af9vwaca8ks05bhu8vmfs6glo4nlg54yvvwa5nrj9ck7tjx6fk7n28rb1d2c72capiivqexry6pox8n14qagxah7qgao 0 1x \
-i35nazygjflwuywyvyqk8a56l01f7heidwmes2i0xvol34f8zldpn4tsqetdvr8zvrma115y7itdvm1bprnlncd4svv2xa8xsls4ecx2b11346qtdc \
lpvuj933w9hizu6hxpvn60i3lgwl8mjnm0qncg98tizbom5sy0l7qzg6i1fv6oxhqmph51r4tn8zq26db4wxr88j47786k9l9u5okm22dc9phuyq4v 26 \
j66429vyvc7fmnbu0ugngyf1onml3630yt81ud17fcc874xzfvg08xhyvt9fp3b4zvk913eoou3tjxcb9v4hqawk1hgcgpso2x1909qo8pp448xmio 0 27 \
-3lah88q4jztv7htgzv07ubgrv6kmj58mir3meqcvyy4shq3qjgiptlccf05pgm45hm83z3g1x11efra8icbsh854zkbbe7p1ra4kzoon9d06o9uuuddtb5tkw \
6iqw4jboyv4aucznh42lxjw36kzeuy83pktls18fcdj42h4cgxs07cb8o9wej8is5wfeq04m7jzqwbfopoae8kpovxv31v02uvs8mi8y46ha4wmvcsulau84n 79n6jh @29,1 xlzq7g9pfp7 \
gozk7wyb3gn4 @18,1 5vt06b3p1bmuml3jie58g @y,1 542p8qbzlnmbaq02519g7ymuzxo0fxfw2nyf4 @u,1 69axkwq7tvyj7xxcsbxj62mg91ztgb7nnbk6a7jw3uga7f0n4 @q,1 \
opnr20kyvlb3wd19544uzhx63ym85g7w6fwvvrlomh74o5ozw8up4dykhuawazhc42fw0u1ounxsa44irubu1eot3sifodx5wt0kiqlnw8w @j,1 \
cqfeh4320jqxutou6ln5zfflfq0ru49nbq6eydjd95j554b452o8man32hyj0elf7e7q3dj1wo5oisrxyiybuf5fzs4gmefu1ntffhq3630e3hpeamqayo \
jk8odlz2wlcwj2yyfc7tsno9jqy8kuob4qgtc3pa14lc7fd1etc0m0xq0tp7lpkchpa860dumnz8oyb250v6pq52ntl95l08kncpviqucjfuepwm2ejrwiodx \
1j04pudfcljax3iv84hz8i0y368az7yleoq306sjom3vk2f9qk0hak8seixe4gzudhbzgsi394p3cwlsrwbvnlbtpm8psflf3nt6iminfkz6x9psfv8isjp6d9lx4w \
1q44tdyy3g4630a4pzf3mxwrbg3e2vd4xh9olwtmfvlrgega36n1xtm928iq4n1wzstrek38oifw2tn8k8rxighfcgauxyro8h3cgx3tghnh7hmw8r2gqecz6nmpiclo1 \
44mhr5mga2zxcyxv9n6754f55h4fqiddls6f2ailorfklonnf13rqr2w9e40k0m4rvfe8hha7io5dmmsfv9r9ewyyayalhi1qrvclla0rem23l38myf2t30ln81fn9ynldpmo @9b,6 -4lsja7 @2z,1 \
-czge1 @q,1 1u5403 @14w,5 @9b,2 -3mtl3j 0 -1sopj @3l,1 a7kp7 tro8w @vl,a ohhv 4ng5w @9b,4 @1ev,8 2b09zsgmv6hhjmnk9 1qypnbcmqocbwfe9s @1ev,2 mv1mjd @vl,9 \
17 28 @8,4 31 5k 1q 2 44csy5 @14w,5 bbnlx @9b,2 bd9zln @9k,4 6 2qa8r @1qx,2 @f,3 7iu53 @c,2 1l9dh @95,2 atjw3 @95,2 en27p @9,2 yylsp @6,2 hhamz @m1,2 \
cjtn evu4g 4 1ayjh1 @c,2 2lxqpz @14w,d @9b,7 @kp,3 1b 0 1 44ud7v @9e,6 @8h,6 @u,3 @8k,a z @9n,9 @u,3 @vl,3 5dojxd @9k,2 ebt3z @ma,3 @20e,3 @l,3 @vl,o \
@9,5 5 0 1 56n9jt @x,2 8ux2e @1i,2 @b8,3 @1u,7 @13,a z614yh @3w,1 -1905lx 0 3jq0f 7fx28 fuj21 @6b,1 lmj9z @8,1 2ti57 @4,1 -78rnv @4,1 q 9 3xwwgo 11ry7wj \
i -9v7fn6kz inkwci9s r 2axuj99bht3v 4c6ruyo3jlog 10 5ym5clzlr 0 19 2nh0ho3l98709fbk9dq0vzz709edza5l ax1hvwfdtecmuf0t6mkktzcml8g062p5s j 1dsdp64q5rrfh \
fwx9dn7ek28w s tgzqi5b16dzks1w2j 883i41ebkorru5tds 11 -b4lhdqxru4m2sbk9 220vj0ckw66xyjgcg 1a -2q62xxi8fo7nhug5jgzprm8oslgv2q97ppzlz \
9bawll18nyb7k53bf134xtrkta3qg3q77bu6w t -6xsslvdnoskhjkkj97vu3v u1c0d1zqb8vyepo3w8xvjil 12 -5n4lq4wj46o3w2x2ohz23kb 2i40135z6xqnv850boqtmmjr 1b \
a92nrv1bo46ifhi1uyc0pys40e4hgof7zn0ysn3dzmkmk p71mapi1sdr5ic2fvmhfi5r51ve2byuhbpbyir87ng77r 1k -4tm5to234w0enbgdi3nk arglyc4i15cfqye9cxvr 13 \
2o0twef12qi6cpzary2vfi0sm8ij8gsrecek j2v5ihur23dfng840mez4ee9kopu5dm6yptf 1c askquggnghzgz0mr8w0vrepiyfpgb8hqk30wldm9jcmtokjtyjgq904jk \
hgj91ssizl0w28niuwouuqc29nio7tc6vfid2lrguco9zryxnc5eo909l 1l -3h6uxhzvml64n9b98rs1e7ftoeoobno93wg @6,1 23 -5bq6kf5bapaivujmzq4yne5dqj0a89ivn1ts \
6cydu5y90p4h7tepc7gzpgsr6w8m1sjebklt 1d -2bnuhxg1tm75ai6nju8yfil4luznl1q6ox1aem59jkeqph5ggzk4kkqypvav7rwjtqjnz \
8fqxa61qts83hvtrvkhjww7m0ytstju2vcdqj8sv868e1qm7fw2whzw7a7olrx45l72rw 1m -morbfht9el3dvr1perdfdtgfx6q5y6sacfnp1kbx858pp \
hdqbt7m8a1xr78u498omjkzenbbvzltfu7udrotk46j8mw 24 dmvyuj5fqnsh1z8bf24qyqf562ogfd3p0lwvwt9y9eqnl 4cfkyawk2ihfst7j2b65mw8unttyzwgcyjylfx7e11mt5q 1n \
62aatry94gc44mtfuyaxwf6pdzcjrcu3c1pcgjiwf6jtblw0j89e2pv3ixap4lqqljp8prcip6w1jphae8ajghu459wwd7nh5zew63nk \
gepesyrk5v8kriuc016qymm69ne3zidxvekaj084u1sgr2opmixshgv7ueuh67hsucxe6lwhccm5lob5k4ivkpct02xn6hl8gpqhm9xj 1w \
-y0brto4635qlzr51xh1mw0z09dscnj7m6neg83r2mmt0200e3ltmmi3vngxtm0qkaqkivlr3rqiw3o4q4kyirje26iqp3n49xz8lcyrk \
1d848ewaohlpqakj003k8vvuisy6byj5tm7ovl0oei5de9824vktdgelnj8jfimhej2s6jtpg11ugt0xgodkmq42f08sxjgrpe57gutsl 25 \
-148aqloi100sm36s0alybv3h4v88jefn1cwju4jtgoi5gwv1pfg6me8c8pr4737uxudoqxnpsosw69sjnsr3umb1vjpzz8u19v0y68 0 1x \
-9okacy53asfnk9cb687l1d24ioa2356waq13flo0vesjz9jl4srat014u6fckkswndr0a1yhft03ohwj03y8jdp88006bvhl3xj9uu574klfru8o \
biafsgf25h04kr4jk3ru1a0p3otxzsd4ebb7ax6sb6bz6b8roc6gq7g1xojro6iazewfp1oy6bvqtzo45uyrtw2qc6k3akpze4p5lzdq0qaq0qat 26 \
a9kuckvlns34i8c8uoqy5ggh2ej5prfo0e4ir2xzcal4sbo3xtcndmmb0pwu6tjyj4075y3i2b91ia1cuxy2ep1h9if4ybvcoaba4zicexoz7xpo 0 27 \
-26mtoetjg84wa2aksbf1lascxzpxlvvaaz9nwgy40dntxhsczlwx0mie8oiosvwk0q1kpgmf49qkhkjeyc9h4mjsmq4ajdpw3q0ogelqimitq83dnbnhcqq \
3wj6dksq099s7e7uk9vlxkolci3q4mt5v8zkpvohxrmm07rwuh3vc0kdhdfp8zin9kg2rr42zc9vcyhpaqr5ew187ragociszdnobnl0xs4rzwb3yhrhyef @24,1 @29,1 hwjf1ultvkj \
8odjpxc737cw @18,1 207hddogw320ke4jja0hs @y,1 234ohfgx3cds3zoshuplk440yfdvoutk252ww 267sh5ga198pwelrj5l2tg4fbwwzhy86h9zapylp0itekv \
j3zeepccp1qnayz8qgrv1ko87q5yy3rf8nwhk0jphxv4g0 @n,1 \
j7i86k2d8h6dcxj0lkwyu2cpj2psdnz5wwtuh81f5m5erk92getybep732vd27pefscyndxck9yatewfg73nv7zkmvk8vyii7kwzgrev4 @j,1 \
6xbt8ymx92adu22wba3yvmu2zakq73m4rqdbe7zk17jfgj4edcg2ur3dua2tbh2xg53zb19lyo1tze32jhd86v2kj40ru6w2rr1vlb3r4qu3qtu6st1c \
1aue4ixko339egqm6rajb6w74618pjlpyezuwmk5z97jc2lay5pag06shsh8ezu7r6tcx91czs3agbhwfkx1syoeql3hk469nsjw3vv0b9dlbyrpbhx5zgt \
3n5dd97jwn1gl69ew0hjotr3fb5q2ctu0idz8yu16zv5s1mkz9t44k9bwm72y3t0s1x1fz8hyzxm95clxbxcwlfl1w1r7sdwy5fiosjres3tcmn6bcg4y9amn7k \
18xopqu59rizd2fbvidf1wiflf7fyw21qwkkbth7mnbvjzhfuafwjr872y5bjxgrqx8qaw8o3r0ul49bnbj48fyupr1iva93ne821i53tvu70w72vb2gt65pafk85h \
2yrq4dhybbe36huwfocyrov93ihe1hmv8qibgjgs0089mnmeabrhgf0tkxd3kip2y9gxiu7rzbgrwg3c7an0jzb86szrpcq6q7aq93g6gz6d888ymkbmn9296i1ikxdz40 @9w,4 @1p3,4 -taj05 \
@4,1 1z1xoz @vo,5 @1p3,4 3dzmp @8d,1 5sdrlj @1ey,3 @vo,8 @a8,e b75r60flc5cy3fibp @4,1 @a8,4 @9y,4 97 b4 @2ro,4 7v 8w @3rx,4 33 0 1 @1ey,2 g5agjf @9e,2 2v \
0 4 22xfh @ux,1 2 2egirb @9,2 2t 0 @vo,4 wy5l @ae,2 x8475 @c,2 53gdv 0 1 6euyt @9w,2 4dha5 @jp,2 hhx07 @2ri,2 ghbhr @bb,2 15603d @c,2 @228,4 @vo,d @ab,5 \
@ri,8 2 @ab,3 @9,2 op6z7 @9,2 4tramz 0 @1em,4 @1mr,3 @14z,4 @rl,9 @9h,g @3,f h @2ql,2 a @l,f @2ql,9 1 @2nl,2 @2pr,3 n @2nc,3 @9,2 kcg77 vc2sb 1 5sswww \
@9,2 6 @2o6,2 t @6,2 g 0 @1qx,4 @u,3 5 @c,2 @2qc,9 @2nu,z 7 @z0,6 @10,4 @xx,2 5 @c,2 4 @y9,3 @yf,2 5k 0 1 gjdffb @c,2 5 @9,2 g @u,3 @yu,h @2q3,z cbyhu9 \
@7z,1 -14jyx5 @84,1 -1eril7 @4,1 1bzgy7 0 357zr @8j,1 47lp1 @8,1 -4rzrz @8,1 k 9 @c,1 t8q6m0 i -y4iis741 103nvpts0 r 1exmsosbbk5 8mw9fgbczk0 j 7v8zy702t \
5l24y08hq8 s -5gynzmalnnj dgt2j7yh6x8g t 1ga9avaxpp04o1nhu3a0h 2ske7akfbqhs75trbdj9c 12 -wj07byg7jjacdmo b9e3dzzcz7y5ul0h 1k -75q6iqz5p6gpwhvk \
xs6a5zy2xnuhjr1f 13 -qu0fe7yq4pjbwkapusei2aukm96brmyo o0t6wldpt0v4lev22hjzvrxw14gvrlg7d 1l 6ub9yboa8cm628ixlqy4x48kk04tsa3gg 0 23 \
-8tmk224kcln1j9d31qtsfx88o0s2yubk0 0 1d -tbcl411962crdln2av57k7bt70c39z6p8d04s 314ntm0d71wjuzqhf5grxi47vcxgks82sn8ojv 1m \
-10u96ls0kembi4304v3pwoi4ki5efvrxbxji8 d3fth1hf8v9kzyuw23gb7xmjlpm5dgt4vl79l 24 -3zgd8tdw8ubmzxgklls4u8y2326hx6xad9mo \
4d59toht2yf6zzmaop5fqn7ij8jdshlpmj2f7 1n -1or3y4bpzejeqid8x3l7urrtym8w6fuxaqlm8cq9s 2j51zubb4lqpc3xwh4s0okfg4cnq43ltxldr93hg85 1w \
-12vnb6p3oi9lozo8i68o5l54dsz50j8i7zf0a8jkqjy 2lo71u5mfqcg1g1udlwsp8zvkh0du7pfriz50ckxod5 25 -122ccnql78ivbarsmnxdvljnfr0a2qb7t8vvj6nty3 @6,1 1x \
-22fp7gtjyob7s24fpxnvwodtk8fnvvrtv02dqx62c07j8jbs5c8c 2c3b5g37dyuxpgbf771sbn2f7jigslyup31r3kxi3w9lwtlztm45 26 \
2evajugmnas9jso2tw3f18xibf1i4owko3vci85bdb6u4z4622o 2ehsyehp31wuk0bqy56zay0fn6p5ykje367z2nl373cyvpbb4qv 27 \
-9znmpcjlkzy31mua5b7mlk6kawpusmdm79l9xmopw5gqv8v6ridmfznzq0l i37kgzsfhxmm7w2oac0vv8zww4tydb3t21pk19uy1k4hfcmejyvtzc1f8hk 3nl9tr @1v,1 4iuw32cn \
qv8dc2rcem80 @15,1 3ka9pwrtrs1uxz2f4 @14,1 6jtiw3no6rsfb7je94ybzr0aupj24o0npc @u,1 7y1pyyzpvuaeekpnhfssss4h4e2dkx5fwfqa68 @n,1 \
1e4svrh7mopc7l3yx8cmjk2kt3oh4om35m32gokha2v4 gtgmotfvlddxw2a8n0cv4m31iaw5pzrqm7jtil3mdnis5x75x81 1a5v0d4pqvcezkl11jcz586iiup5icsklht9ybqcy2n9i8u15c3y8 \
29eg24h1xqpbrzic1ai3zemhm0lqsnvz4r7p05qd970k6f2sthuz8x06ek7 5v28o3ua9gdas19qutda10guxe6ldka0ol2rlumvefzcn1slllcj6jycr6uo50g \
tvjso5cx7skqi4tf0elx1u598jti56m9t5ygzlx28g1onwx9zppzfkztty5tth1qvz 1wpsme2qswmmt07wdu6kaq27e99uwntjma3p0bc6l3lhejwe408qae2hpknk20g4mh5z400 97 b4 0 @3q0,5 \
-nk9ev 0 5j92rt @2j,1 @od,4 @2pi,4 4uuph @12,1 9ydkg7 @c,1 2cjd 3fgg @dp,2 11av31 @2fg,3 @22y,2 5gjgi5 @c,1 -7ktrut @8,1 -3a207f @i,1 @xc,8 \
3zkx7el0lmnne7vnb 2k4t164k1d6mnfnr4 @xc,2 q1g5u5 @16,3 5v 5k @dt,4 1h 2s @a,4 31 0 22 2 q4j1ix @wx,5 3 @3q0,2 33sw85 @1sr,4 6 qf2t @dz,1 @f,4 24323 @db,2 \
bhs0d @f,2 eah3 @o4,2 655cl @6,2 qlmgx @x,2 qlmjp 0 7 4vd5l @xc,2 2iqtht @9,2 wnjd @r,2 @68,b 4 @o1,6 @dk,3 2nb4np @9,2 3h0l28 @o1,5 @2pl,4 @14w,j z \
@3gm,9 3 0 @42n,5 @1im,2 63pu2 @i,2 gd9r0w 0 1 s @l,3 @c,2 @r,3 @3f1,q @3,6 m @gq,9 @g5,3 z 0 1 gjdgup 0 1 h @rg,3 0 @1c8,b @ge,j tqeeln @4z,1 -1s8ms9 0 \
4bvnpz 0 ugmlz @58,1 bybz bwo3k a9ktx @a,1 -45d5v 0 q 9 @c,1 1siag6w i -1j7qkt28r 27n0wfm68 r ct1vwsw84bt xc78mjg6a9s 10 44qnr7a0r 2o0kulprv28 19 \
3rx212yjtvcepygw0y5tz50j5zmvtii19 ihyo86spfzjfvjx0jqy9b3jxpijykoag3k j aduthgr97vlnot 2ly371j5w0405c s 3zwkuu5rzcqzwtwrd 13btgl8l35q1cddio 11 \
-a8u0sxouentn97et 26nmx6h66bg2oqr1c 1a -2h82ki6rmbf55nrljyz7aquslsb0iehhr18ei0p 79v8y2fhsfb105obrwsdwdxj16azkrjwta3i3gg t com5604elifekpdf27syum \
gahfj0ke2in8m7hzlyx00ekp 12 -ozxx8cn6r98kqbtzo1mwkcy 0 1b oyls8cu5dzl4x9l5nk62hf8yi8s4uszwoeu5188cw5yodx 29cu2zanno47wx0urof0npnuv0y6xtfruv7pi2pue1gogz8 \
1k -444e9rfhlpttburnorpxc 9q8vg87po6te3q3qd9xu5 13 -711r48w9gg3qtdmd5m9yvwx56790s4u8184 9ep9f5swm7t3yyykz784z0cs7n8yz26z6jah 1c \
8vc5m9254ho6nrwbvukeute4ho5hutob6h12344rfia36atdknsmj7uq0 c2xvs7lrdmc20cr2k5izg681er115ksvodyb3sci2oeroul8uneercanz 1l ac2jc6lm8uhafjdd06867t22rctzhnnzsw \
@6,1 23 -8vmp6qh36a2imlw6nf1oxqh6cbwjlg7347wg 0 1d -8s5mzsvshl0o65w93piz1hd6v4ad952ornnx3c4sy11bwrgcw5c823pnv3s6ee8esy4al \
18gs0ulsieu0zdubmvpl3jhbl5k7hgknk9uyb2exnvn6n0a5b3mm73tvr7nws1ez5qpaya 1m -pu9i3zfegzsoydoqq1cq9wlrz9uc6k7el7xcd1z6p3fddw \
ht3feoii75nufq58xn5knhu2ijbpl9nu7xcugfcyrv9h6id 24 -8f0wk0fqy4gvxwrje4lwl9upp93wr2jrh937hcpif1g05s 0 1n \
17bzizwgt7n2hxghiwzw4gu0vguvrbpgonx74z3ks3tsk6exiv1vpaonhru3xu9xc6d3az0xyixuzyy1nolktl8wxkckshwtmztjybjaps \
2zapmvoedtap9n3dzkoj64srogit41h50q2ymngyrfiopqfk0iz4vuvnl8d3lwcqi5vb97whsfowoqlckwh8buly5vt6per20v0146gzuf 1w \
-25q8qajx4572aywkar8328hk5xljn1qz2z8eexv5vy3f6elzac5hzvh3xq1jel9w8lwrm4l8jrdou82itagtgbcjb8yul043q2jtujdq0w 0 25 \
-b4qfk8a5lriwxop2ty250rohg06239df0lf7pos3rs08ne5os18teh7rt9xgaz26n01t5mxdyh0qak9j1fx1hc3cgtmz9jt8ppu61og \
8xw4wn175fw3sxa5yq1lieeb1dkfc4ff268vvyewaak257ao1kxenkmyrp3atp27ihlxrnphdb2q27s1qpfozjtuhnfk48962l03cjezj9 1x \
-1e3uf6njtry19tqvinkznul48hm7auybyty09dj8k3p6u5fzs0zb3cvmntfgqnm8a4mg9nhcloufj2iqt8aq0jdzmculmlraafhl6v5qxxpx2dadu \
1oe9rofaqcl9xsj94vdhzwa4l9dhd2rtarmjc3pcdq21bqc9seek3agzslwopatp3fes4fdd9y7aelqrp8f4dux1c43fopuf85adi8p41lis84bg1 26 \
1i8qxcwpz65pv07e6le5hl2hynbs5v8ltvlaji9ev9s1ye10ep6hgwywcoq09x2v8uey06u6rduyflh6wkufbxmkqf5fulx410iyq9614rx12o7b4 0 27 \
-1haq3qkfnfc92d7hvw9nv1gstd8fkby478r7puo30l63n12ia34cepjjssgd99l5ayvj7zffdyeew8qwsbp9ltv8xquqf9gxffw08jbyqaqgfikx59zw65fk \
2pkkt8mh6doyrdyvz798qnusp26f45trygf4eal8v96cqkktbma83dnamiqdfvgu704rvuzywwjh4t1fwfpxnl043pe2jmd8hwnn8jvc9yvw0by24io25ujf 82ab0v @7w,1 243hpi5sw1j3 \
1n9ovc2kr69ds @18,1 1ha5s7iobg6hd5sn7a3x1c @11,1 4rwnlnkebinb6hfekq9ek0q60u8dr4runhqm8 @u,1 6252u0oulxx2nlpa6oom9ynywqmrn10i60hul8xbdv2986ps @k,1 \
4cy1uynbec3ls8x4jnu4393snkj5jurhezqkqx8onttnlkk9nesgtmaxknkkqvfqhw9xs4pp0aygbl97d881kr5pwicmjwiftbyru3imnsw @j,1 \
r68hnus4y0ee49018srolizxhsaphtahsmrqr7vngso1bh9tb5gesb360667kt2mruj0q17yippkslo3acasvf5g7qgmu0j4i2mbp2r3l0v0vzprgb9c \
wiuxqvhq4kbl4nmnqf2wvy9kcq51dxxbhh1grj2yf248uuxrvfep4jrji8shahm2c1lambzmyuhplohat8n7v01d8goujgetyvvqumg3bmmo3zcpi80py6h \
2jrth9bhakx6a0envd163g6o0wcdo3thsbja38meee1ni3xpbpwc6piav3x1iozcna3gu1mc4hw2n0fanm93tys8zoim8ttqnpwa6ejrknbn646gkhncc9zsfshs \
ynztobansh8yu92rrmm8go9ta4y45fofcnyo66gban23pcyvyc481q5qk7zdptsrmdv9hd0t04l3uxf2pmvpdyekfxfzmmx51rihd4nup4ecgsp6mfd7xbxcr7j9up \
2ad7oq14lvmi2752jxwttbh8vzu37e4ys345aftn0rule4a907wttaulfatjl9tvuck2lacrz3zy8gvsvab2f7nnt4rzulwb74cm3lyokve7th4b488iw444n0b7hv2yk1s @b8,6 @2qi,2 -2vnidp \
@31,1 b6vqx @8x,1 @b8,6 @3sf,2 -ijsd1 0 5z2wez @b8,5 0 1 @b8,4 653p5 @9r,1 @b8,4 @1kp,8 beqa3vk4t2i5mlsqd @1kp,3 n9960p @b8,5 @b6,2 97 b4 @3sf,4 @c,2 31 \
5k 1n 2 2cwmfz @yu,4 3 @30h,4 0 2 j7wqip 0 @bb,4 28zzn @zc,5 350v7 @bb,2 1cevl @b8,2 6w37 bwo3k 1 1pdrn @bq,2 8u1t5 @be,2 ho2l9 @zc,2 2vzk1 @3si,2 2ig0cd \
@13,2 2ii2w1 @41e,f @2bj,b vqb71 @bb,2 d0g84j @f,3 @2yh,m y @9,7 @q4,5 1b @r,2 89oqfh @9q,3 @1hy,5 @9e,k r @ck,3 3 0 1 pk90y @bz,2 2lifyi 0 1 6 @bz,5 \
@r,8 3wicwh @4e,1 -fc8qz @3s,1 17a5rv 0 rzl87 @3z,1 m6oi3 @3v,1 1d6xp @a,1 -8sfbf @z0,3 2ekbjq xqivk5 i -171jdlhr 22yxy4r4 r gist9r14lfj yvdizp6gkrk 10 \
-bwkkiysud aq9p87qwsjk 19 23vtncbxbjquu56p8duyv6ikltooqosar",
  "9oaepgmvw51pwhhbd1nuh3qr5emppw46bk j 28w5aob0phpm5 nx4597748b0o s 8fq9cdufq2strlclj 1z7ffknm0xsgktslc 11 -1pbc4q24lbmv29en 8wffg2y94822lq2o 1a \
-d2plvb8nn581iibn303j9k5zxkp8lp1bk5flrv 111hir7uw62ew0ewimkx0l7m1xiky1k3gal3tz4 t -ay72rjngs2duvhxn27gy7n lz46xgnjlu1ujwuxur1u374 12 \
-17hwgig0wwnlkznb47xpb4z azk3gqbrsx0x9yfgxdix1lk 1b 13gqk3395mn6gt00cls5bff5v3bgvfytqn3u947yi341f 2hsffaxeutzjoobzflpqp9ly4pucl3546ee0bz4ju30wg 1k \
-2ra6ylfaz866q0yji80 5wlq4sefa6pajzmcnaj 13 a7zgwnn5pkw1a4kq2qle3cr8nvu2370mqb4 1y84m9gk7ujcia7wg58aipfnbrnd10iqt6xd 1c \
9tedq6mkw2adgqkw52aem1uf8wsz84dg0btudhcwsn3wrnend90hhx8dc hj9c24sf1tjs2ojxa8a8osjm3f4ursbvnkgatgc9ng48mwpep4ugr3l41 1l -kvnc4re94p6mmik8glu5a3qvvh0g40h4ao \
@6,1 23 -1izwja92g60chpp7qujnj0k99wxucj58kh6o 0 1d -7qj8qs2gn0es95ygn0c7jx9wcy8k1s8ohel65hewra0vx4ei1q4e5ah80nzcc01rjdk2t5 \
qxt1ryog31vb8iostbxvvrf94h9z7kke070crle4aqgsy5wjuxja0xpgoh7w7aed1tm3mw 1m -4et2zwtqoy8egsyrz0099uwbr2vosikmo6tzvrdyngrdk7l \
25ogo6ixb4ah5nwxvh0rvh6l4n8duzzmz2a8md9i6ztpgxg4 24 1y9gbi8zk3oftqxjsiusz5w84uc3er0f0rjiyjbbq5enf1c jf461mqbs2maez8gv96yvana5t3gqzwqrkk5lbdjqyfd8d1 1n \
o4zwt41j6kov50uc22nqzv97dbnjfbkemb90rj0u1jdbj7wamo571jy1gayvb2obs1ff2jwmg3xc82z9ok7m3mcg1xjq19fxfhnj1oocg \
1wt1usph6oamgyv7e4djp3va2sxtahae4jevnh5w8ktb80821q9to7w18t0w11te4hprto8mp1vtzhpb1yv7irgdr9grpihmaqwi9thaof 1w \
-3x5v4p1ohpd970q6dgjy5k064q69pzinju1mku4yckfmphhvrb1lv3lki19058fcqhijcknwxv8ymecunwfrh8hj5qemttsfqkexs0yeww \
5qf5ke4fk0vvewlm6d4n3blu8etfvfv6dm8myfhopqfxo0o656th0no3qf2o35g6dh5bh0pw35nhyh3x5wlmkad59seb4jguw8pitgfw19 25 \
-66579zp3nhpgcmblaasyz5tzlhrce3c6f5qhd92gyx7m93gxoskpc0mqjysou1tmbomrpzzag3fkbvs6a2xax01l82mb9vr8pxf4mww 0 1x \
-2ldb2wkyp62dw3x6ea58aamfgppv41f2gqf3zepkl0zidpxf8xff0n15p2y8yu4z7rnrhbpighe9abc9wagx1lb4j9d5tpuhmsx18fj559s8n49j4 \
308vx33hyfcv7dv6xfhpxplbxgay54di7z41qsek2054r50f570k28rwgy5vwfib5daiz7k0fra5yo459kxex1avd1wahx67y1opqnw12md3ivmw1 26 \
2t4gzbepycb9kdyfsmhfsq2jlf1w7iv9n4ua0nbbysrtyaorltskso1pzspimwdls4wbl18m583q40qhxvku6x6mlh965awmocdcnrzhm2z97x668 0 27 \
-1bbg0re3tpb5b4hjpp58moskxn9p886y8jf8fkezthu4fchvos6x03v39hiw2tztz5xj0xt26zx551lsa0qts2gdk1pprv1f4es0fs53mutk8ofcowooan7k \
29qdr64hk8p8e68pp3o402gocmq4drcketq7stjdg9rm8q91fiumtrlv6xkcaspvm50e5iyt9qh09ooa0ewfn2l0ge6ptwqt2in5zesl3nfgzmvg1ev93zv7 @24,1 @29,1 lj04qa2t09x \
fhy0fv6vd88w @18,1 1cu6j9vcsaqc28hfrmyo @11,1 km1h43u2m1klag03ec6y5ljwaak2m86skfls @r,1 50wyympyukn4svy1ob8xh0e5iohjazh3y2zhrvt2uqo0lpfk @n,1 \
2dkp3b8t2uh0o6mp5basqgtbfxzsbsqb7cjke7qdrbzahdw7d2tfxlfscwvv9xs99uh86613y39qg53f696t9lov9rnmh0m8h95z0riapz4 @j,1 \
1jresect6zv6c7si87m5kz0peqox984io8allb1ubtpayp9l47ontre7m0mz3nmascekkrbv2194itba4577wrm1nr4e6t4bvhobksc7l8xupg0d0yayo \
oz27avdd6npkbwnuo4d80r3fuxzc7cu8j30dt0x3yzfso0rfqrcz3foj497rarwnrj4bosmxz372yjf24jws1sf50c1w506vrp2ttiqg45q6vzlwfjjs7yj5 \
1wj85iast14e3p8wjt01l2xql15vy698f7d15ontex6grt0cfcpqougah8s2rdsggnbuor5sq0jnxkcqj1qv9r6bahxzr06jkqcx3g3dtlcst6avfwqseisu89vk0 \
4apx1ymwijgw4taf8jofln3vq3pvap548v81sfco55ys50i9eyrpejf8flfu51avrn1n7cgqutlqdvtg30z4wi7ftr4q0a2bgvt6ltidrdwn6eyr6dvi6pk59whxj \
a1p2dlmrpaimpjjpllpphtdhgt59ovy3jwbg18zncaj7mjjhcpukc0vff7xzgdhbezhhwy02ifhizh1qu5nw1itg1e8t3b3uvwlxi38ywmqmxnhucgdlp9ti074drd534 @yo,4 -wbptl @76,1 \
-42wc7t @o,1 3qrjx 0 1yo5vr @3qo,5 -tkhwl @c,1 -2kbfjp @c,1 wipsv @3h,1 690vf1 @4,1 @9x,2 @a1,2 0 @2o3,3 @a1,2 @9z,e agy9i7budw3g9u3kr @9z,5 @9p,4 97 b4 \
@1uo,4 @3av,4 1b 2s 3c 0 1 @yr,2 k5k6t1 @8t,2 b 1njchs 4 gqzh3 @la,2 5f013 @9e,2 pbd 3pyj4 @3as,7 2t1m3 @yi,2 8a2wv @9q,2 95rb tro8w 1 c7agh @f,2 9czv7 \
@c,2 ipzy5 @z3,2 16w499 @6,2 16x3nb 0 1 1 @1ip,2 5mir tro8w @z3,e @2n6,8 4 0 @vu,4 x 0 1 1h1d9n 0 1 f2c3k0 0 1 16 0 @2d1,4 8 0 @3k3,j @kg,n @3,c d @wf,2 9 \
@l,f @wr,6 @w0,3 5 @2f,5 d 0 1 q 0 1 1z 0 1 2m @wo,2 gjdfzv @l,2 37 0 1 14 0 1 7 @x,2 d @x6,5 7 @13,5 @10o,4 @i,2 @1o,4 @xc,8 @3l,n 6 @2r,c @6,3 @1x,3 e \
@9,2 yy9m 0 1 ggglzs @9,2 h @9,2 j @6,2 a 0 @4t0,7 @29,f @5o,z @3,3 f1fa0p @8w,1 -2d0iuz 0 -5on9r @ew,1 191203 @6,1 40035 @91,1 4fa7l @4,1 -9463 ntc74 m 9 \
-mql30 hf7ij7 i -16lf31arz 170nvze68 r 2ceffrcudj9 i0azraq209s 10 -6z8ff 804vw4rkw4cg j v1x2xw33 u7n7t7zts s -9btp9zwhwdf pami9jrhuggg 11 -8iwvyedrsicx \
18yw0gz4vq598g t v65jiu9vcvns2pcc6kx0 1mibte3u3jq5z6c1y61t5 12 -cc5aqyestjrvpiclhw91 6i1b9kfce6wnwpc7so78k 1k -7mittp1nxn8o4rw8w yxw4nlz884nqd12b1 13 \
-6gvb4itvqnzvniivcnw41u7l9e8tajt 23zayqgc5tjhvuaxgu5kxhtl9bgq8hx34 1l 271mji4ivkothx5tu2hxz4o8vyhrls0 8jpzeoc61z1k8cxgqsj061z8p515gez 23 \
-9covf9dqbov2rpwi2uw4iabkakdwbnk pn5y810i5x4op2se8dl0i5xq3f3gd8x 1d -87al5b77n3tz76zpmwftvs0vj8y7rh9sqjxzior04b4lc \
pqo6vmcopni1imqnk80vcyjqxbnksocw1dv1874qn4dbz 1m -2hnbpo5o2321qpylsvkw22rdt1womvsq3ahfw4prov5z4 0 24 -3470o55e7akl0i9il2ra6px8m0rso20lb1pjmvib36rk 0 1n \
-6zmgi2l8jzt3zita7xly844ucuvnm0mic5uer4adyo74sg2dc a5rijx3n6ved3il3fsjp4y7ale5byq1b1e5p0llgvxdbhnhbl5 1w \
-8q3q6luu7qvom2qocmqiyrx8zaxoa2gdin0r1eng08tsnk4c7j kbj13u7adqsq7166vl3e9wel6sanxg2m2sbe176xruqmzayn6a 25 \
-8vgftvd668cou9chipzzpvm4fbhnkzdfqjs1gmy348ryzf5w71 0 1x -cf4qb3s04dsenmaka2mlcpbs3f0mn4r4osbm40hpbrtc39kxntsyff81cota \
eflq3q71ajqcjbn4g7d8uy1t3394neaapa406s4ag57jbpxzdf1d3t1xxtjp 26 eg985szu8q4qfgyhgigi8xhnpp9c8v5w91jxjsabttfg0kqrjp4159hs6zgg 0 27 \
-17s9ahvdned1vbjltkw8mj2hezzczlntvkv3dn0ahizn36cu9m71i657sg0cvl1ebsfr 2b5ptexsa01r8v3px6wpdviu6bzqv4jynbmmamfpbs9iatr6qb6nnpgrs1pzr3ut1k2h @1s,1 @1z,1 \
1cxzg96h @1m,1 @15,1 3t2vvv21mtv9s9crnk @y,1 669g3ltoaazgxatms07n6xx3wozh1y4g @x,1 o5ynvznjygymtelx3hl7se357gfi41grmjvz460rc4ieww @q,1 \
5wuqa7nwynbcaw0187grb0zu0w0avg9xhqesyx9awue5nrusg74 @j,1 12lgay8nm7l8b109ylvy4jfu0qx1nszf3zr5vito4iga507ttxqr8q4fxer5z4 @f,1 \
63benqkdfpt5s5crduw3mp3o0c5gksrapj7mpbq382tptgex3g7shllqckbzw0yii8g5vk00 7qb0945l21yq5ss21obj4428teqben9ws8t7tkoy2s3b1tqz3pau0xt69wsvjy145pli26ha8u7 \
hjsuxoq617kphb40jhv4331cphuuxrbbj1iy8rvlounz5sf02k18qk0wvy1jmdmjxbog51t8j380w00 @op,4 @2su,4 -pyxxt 0 6sibix 0 @op,4 @1x9,4 13xesn 0 12wz49 @c0,1 @eo,2 \
@1dk,2 1jr4fl @3fd,5 n3f69 @c,1 -w9j9r @de,1 -66nny1 @1x9,9 8412tq3jsmsajlxtt @1x9,3 3cru8r @43,1 @eg,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0504Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0504Rows : Rows :=
  SourceModel.build half0504Geometry HalfCapacityData.lines
def half0504 : Input :=
  mkInput 168 0 .bound
    (50883454288750703906189284586930521 / 250000000500000000000000000000000000)
    half0504Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0505Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0505Rows : Rows :=
  SourceModel.build half0505Geometry HalfCapacityData.lines
def half0505 : Input :=
  mkInput 168 1 .bound
    (37632086217389261882180473718061725014191578122968917033422441736559201934232194441511 /
      225300662495365064130161090775520092384552833534913621834298750000000000000000000000000)
    half0505Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0506Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0506Rows : Rows :=
  SourceModel.build half0506Geometry HalfCapacityData.lines
def half0506 : Input :=
  mkInput 168 2 .bound
    (709569203649655299300795057869764973321372281434921928801549575482764678980599 /
      4325772724236781942558556647851605405974664787988415000000000000000000000000000)
    half0506Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0507Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0507Rows : Rows :=
  SourceModel.build half0507Geometry HalfCapacityData.lines
def half0507 : Input :=
  mkInput 169 0 .bound
    (34560354711347754611639723631594731259946739 / 166666667166666667000000000000000000000000000)
    half0507Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0508Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0508Rows : Rows :=
  SourceModel.build half0508Geometry HalfCapacityData.lines
def half0508 : Input :=
  mkInput 169 1 .bound
    (49032508640432832461595620763874379870985336474570099953670261097603 / 302749127278500966059453013940758326457879750000000000000000000000000)
    half0508Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0509Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0509Rows : Rows :=
  SourceModel.build half0509Geometry HalfCapacityData.lines
def half0509 : Input :=
  mkInput 169 2 .bound
    (1923249207633388629953533335708472932574820188639332226907561011172230505475703 /
      12109965079030073575458012194412010902080291662527215000000000000000000000000000)
    half0509Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0510Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0510Rows : Rows :=
  SourceModel.build half0510Geometry HalfCapacityData.lines
def half0510 : Input :=
  mkInput 170 0 .bound
    (1012096651126044589349025352011675166591848041280371 / 4999999955000000129999999880000000000000000000000000)
    half0510Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0511Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0511Rows : Rows :=
  SourceModel.build half0511Geometry HalfCapacityData.lines
def half0511 : Input :=
  mkInput 170 1 .bound
    (225370981582163379701785736471336532186212290434794850833461540481174086495633 /
      1351803980379406306298591769847487633697267535998551875000000000000000000000000)
    half0511Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0512Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0512Rows : Rows :=
  SourceModel.build half0512Geometry HalfCapacityData.lines
def half0512 : Input :=
  mkInput 170 2 .bound
    (59644915993589076946542529033706425232109163070620483625330865461951577742493 /
      360481059992584100445371374470895691293374004220935000000000000000000000000000)
    half0512Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0513Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0513Rows : Rows :=
  SourceModel.build half0513Geometry HalfCapacityData.lines
def half0513 : Input :=
  mkInput 171 0 .bound
    (5724319948656750792794880138706634037242117 / 27777777638888889000000000000000000000000000)
    half0513Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0514Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0514Rows : Rows :=
  SourceModel.build half0514Geometry HalfCapacityData.lines
def half0514 : Input :=
  mkInput 171 1 .bound
    (134626799993207990460584817666306555058781630089909233551971645630125581183 /
      831728366653863193374854993362747919816840085859125000000000000000000000000)
    half0514Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0515Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0515Rows : Rows :=
  SourceModel.build half0515Geometry HalfCapacityData.lines
def half0515 : Input :=
  mkInput 171 2 .bound
    (97159191363259481158284752702467334729232769554093749607908420142733 / 605498254557001932118906027881516652915759500000000000000000000000000)
    half0515Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0516Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0516Rows : Rows :=
  SourceModel.build half0516Geometry HalfCapacityData.lines
def half0516 : Input :=
  mkInput 172 0 .bound
    (534253851865512561202214656444295303160819535420489 / 2604166656249999997395833343750000000000000000000000)
    half0516Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0517Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0517Rows : Rows :=
  SourceModel.build half0517Geometry HalfCapacityData.lines
def half0517 : Input :=
  mkInput 172 1 .bound
    (11252772961937336770637154667991884309790560894453488026206540178937124158469 /
      67590198748609518833507132713292942117507625791425312500000000000000000000000)
    half0517Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0518Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0518Rows : Rows :=
  SourceModel.build half0518Geometry HalfCapacityData.lines
def half0518 : Input :=
  mkInput 172 2 .bound
    (175827359799546666812017211125298481104121275797636926270494288965598398289743 /
      1081443179977752301336114123412687073880122012662805000000000000000000000000000)
    half0518Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0519Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0519Rows : Rows :=
  SourceModel.build half0519Geometry HalfCapacityData.lines
def half0519 : Input :=
  mkInput 173 0 .bound
    (40633211491748546063216608191263391211177339 / 199999999200000000600000000000000000000000000)
    half0519Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0504, half0504Geometry⟩,
  ⟨half0505, half0505Geometry⟩,
  ⟨half0506, half0506Geometry⟩,
  ⟨half0507, half0507Geometry⟩,
  ⟨half0508, half0508Geometry⟩,
  ⟨half0509, half0509Geometry⟩,
  ⟨half0510, half0510Geometry⟩,
  ⟨half0511, half0511Geometry⟩,
  ⟨half0512, half0512Geometry⟩,
  ⟨half0513, half0513Geometry⟩,
  ⟨half0514, half0514Geometry⟩,
  ⟨half0515, half0515Geometry⟩,
  ⟨half0516, half0516Geometry⟩,
  ⟨half0517, half0517Geometry⟩,
  ⟨half0518, half0518Geometry⟩,
  ⟨half0519, half0519Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0504_accepted : GramData.Row.Accepts ⟨half0504, half0504Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0504_check : half0504.check = true := half0504_accepted.1
theorem half0504_source_check : SourceModel.check half0504Geometry HalfCapacityData.lines half0504Rows = true := half0504_accepted.2.1
theorem half0504_box_check : SourceModel.checkBox half0504Geometry half0504 = true := half0504_accepted.2.2.1
theorem half0504_geometry_check : SourceModel.checkGeometry half0504Geometry = true := half0504_accepted.2.2.2.1
theorem half0504_role_check : RoleBinding.checkInput PartitionData.boxes half0504 = true := half0504_accepted.2.2.2.2
theorem half0504_source_rows : half0504Rows = SourceModel.build half0504Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0504_source_check

private theorem half0505_accepted : GramData.Row.Accepts ⟨half0505, half0505Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0505_check : half0505.check = true := half0505_accepted.1
theorem half0505_source_check : SourceModel.check half0505Geometry HalfCapacityData.lines half0505Rows = true := half0505_accepted.2.1
theorem half0505_box_check : SourceModel.checkBox half0505Geometry half0505 = true := half0505_accepted.2.2.1
theorem half0505_geometry_check : SourceModel.checkGeometry half0505Geometry = true := half0505_accepted.2.2.2.1
theorem half0505_role_check : RoleBinding.checkInput PartitionData.boxes half0505 = true := half0505_accepted.2.2.2.2
theorem half0505_source_rows : half0505Rows = SourceModel.build half0505Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0505_source_check

private theorem half0506_accepted : GramData.Row.Accepts ⟨half0506, half0506Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0506_check : half0506.check = true := half0506_accepted.1
theorem half0506_source_check : SourceModel.check half0506Geometry HalfCapacityData.lines half0506Rows = true := half0506_accepted.2.1
theorem half0506_box_check : SourceModel.checkBox half0506Geometry half0506 = true := half0506_accepted.2.2.1
theorem half0506_geometry_check : SourceModel.checkGeometry half0506Geometry = true := half0506_accepted.2.2.2.1
theorem half0506_role_check : RoleBinding.checkInput PartitionData.boxes half0506 = true := half0506_accepted.2.2.2.2
theorem half0506_source_rows : half0506Rows = SourceModel.build half0506Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0506_source_check

private theorem half0507_accepted : GramData.Row.Accepts ⟨half0507, half0507Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0507_check : half0507.check = true := half0507_accepted.1
theorem half0507_source_check : SourceModel.check half0507Geometry HalfCapacityData.lines half0507Rows = true := half0507_accepted.2.1
theorem half0507_box_check : SourceModel.checkBox half0507Geometry half0507 = true := half0507_accepted.2.2.1
theorem half0507_geometry_check : SourceModel.checkGeometry half0507Geometry = true := half0507_accepted.2.2.2.1
theorem half0507_role_check : RoleBinding.checkInput PartitionData.boxes half0507 = true := half0507_accepted.2.2.2.2
theorem half0507_source_rows : half0507Rows = SourceModel.build half0507Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0507_source_check

private theorem half0508_accepted : GramData.Row.Accepts ⟨half0508, half0508Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0508_check : half0508.check = true := half0508_accepted.1
theorem half0508_source_check : SourceModel.check half0508Geometry HalfCapacityData.lines half0508Rows = true := half0508_accepted.2.1
theorem half0508_box_check : SourceModel.checkBox half0508Geometry half0508 = true := half0508_accepted.2.2.1
theorem half0508_geometry_check : SourceModel.checkGeometry half0508Geometry = true := half0508_accepted.2.2.2.1
theorem half0508_role_check : RoleBinding.checkInput PartitionData.boxes half0508 = true := half0508_accepted.2.2.2.2
theorem half0508_source_rows : half0508Rows = SourceModel.build half0508Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0508_source_check

private theorem half0509_accepted : GramData.Row.Accepts ⟨half0509, half0509Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0509_check : half0509.check = true := half0509_accepted.1
theorem half0509_source_check : SourceModel.check half0509Geometry HalfCapacityData.lines half0509Rows = true := half0509_accepted.2.1
theorem half0509_box_check : SourceModel.checkBox half0509Geometry half0509 = true := half0509_accepted.2.2.1
theorem half0509_geometry_check : SourceModel.checkGeometry half0509Geometry = true := half0509_accepted.2.2.2.1
theorem half0509_role_check : RoleBinding.checkInput PartitionData.boxes half0509 = true := half0509_accepted.2.2.2.2
theorem half0509_source_rows : half0509Rows = SourceModel.build half0509Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0509_source_check

private theorem half0510_accepted : GramData.Row.Accepts ⟨half0510, half0510Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0510_check : half0510.check = true := half0510_accepted.1
theorem half0510_source_check : SourceModel.check half0510Geometry HalfCapacityData.lines half0510Rows = true := half0510_accepted.2.1
theorem half0510_box_check : SourceModel.checkBox half0510Geometry half0510 = true := half0510_accepted.2.2.1
theorem half0510_geometry_check : SourceModel.checkGeometry half0510Geometry = true := half0510_accepted.2.2.2.1
theorem half0510_role_check : RoleBinding.checkInput PartitionData.boxes half0510 = true := half0510_accepted.2.2.2.2
theorem half0510_source_rows : half0510Rows = SourceModel.build half0510Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0510_source_check

private theorem half0511_accepted : GramData.Row.Accepts ⟨half0511, half0511Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0511_check : half0511.check = true := half0511_accepted.1
theorem half0511_source_check : SourceModel.check half0511Geometry HalfCapacityData.lines half0511Rows = true := half0511_accepted.2.1
theorem half0511_box_check : SourceModel.checkBox half0511Geometry half0511 = true := half0511_accepted.2.2.1
theorem half0511_geometry_check : SourceModel.checkGeometry half0511Geometry = true := half0511_accepted.2.2.2.1
theorem half0511_role_check : RoleBinding.checkInput PartitionData.boxes half0511 = true := half0511_accepted.2.2.2.2
theorem half0511_source_rows : half0511Rows = SourceModel.build half0511Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0511_source_check

private theorem half0512_accepted : GramData.Row.Accepts ⟨half0512, half0512Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0512_check : half0512.check = true := half0512_accepted.1
theorem half0512_source_check : SourceModel.check half0512Geometry HalfCapacityData.lines half0512Rows = true := half0512_accepted.2.1
theorem half0512_box_check : SourceModel.checkBox half0512Geometry half0512 = true := half0512_accepted.2.2.1
theorem half0512_geometry_check : SourceModel.checkGeometry half0512Geometry = true := half0512_accepted.2.2.2.1
theorem half0512_role_check : RoleBinding.checkInput PartitionData.boxes half0512 = true := half0512_accepted.2.2.2.2
theorem half0512_source_rows : half0512Rows = SourceModel.build half0512Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0512_source_check

private theorem half0513_accepted : GramData.Row.Accepts ⟨half0513, half0513Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0513_check : half0513.check = true := half0513_accepted.1
theorem half0513_source_check : SourceModel.check half0513Geometry HalfCapacityData.lines half0513Rows = true := half0513_accepted.2.1
theorem half0513_box_check : SourceModel.checkBox half0513Geometry half0513 = true := half0513_accepted.2.2.1
theorem half0513_geometry_check : SourceModel.checkGeometry half0513Geometry = true := half0513_accepted.2.2.2.1
theorem half0513_role_check : RoleBinding.checkInput PartitionData.boxes half0513 = true := half0513_accepted.2.2.2.2
theorem half0513_source_rows : half0513Rows = SourceModel.build half0513Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0513_source_check

private theorem half0514_accepted : GramData.Row.Accepts ⟨half0514, half0514Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0514_check : half0514.check = true := half0514_accepted.1
theorem half0514_source_check : SourceModel.check half0514Geometry HalfCapacityData.lines half0514Rows = true := half0514_accepted.2.1
theorem half0514_box_check : SourceModel.checkBox half0514Geometry half0514 = true := half0514_accepted.2.2.1
theorem half0514_geometry_check : SourceModel.checkGeometry half0514Geometry = true := half0514_accepted.2.2.2.1
theorem half0514_role_check : RoleBinding.checkInput PartitionData.boxes half0514 = true := half0514_accepted.2.2.2.2
theorem half0514_source_rows : half0514Rows = SourceModel.build half0514Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0514_source_check

private theorem half0515_accepted : GramData.Row.Accepts ⟨half0515, half0515Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0515_check : half0515.check = true := half0515_accepted.1
theorem half0515_source_check : SourceModel.check half0515Geometry HalfCapacityData.lines half0515Rows = true := half0515_accepted.2.1
theorem half0515_box_check : SourceModel.checkBox half0515Geometry half0515 = true := half0515_accepted.2.2.1
theorem half0515_geometry_check : SourceModel.checkGeometry half0515Geometry = true := half0515_accepted.2.2.2.1
theorem half0515_role_check : RoleBinding.checkInput PartitionData.boxes half0515 = true := half0515_accepted.2.2.2.2
theorem half0515_source_rows : half0515Rows = SourceModel.build half0515Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0515_source_check

private theorem half0516_accepted : GramData.Row.Accepts ⟨half0516, half0516Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0516_check : half0516.check = true := half0516_accepted.1
theorem half0516_source_check : SourceModel.check half0516Geometry HalfCapacityData.lines half0516Rows = true := half0516_accepted.2.1
theorem half0516_box_check : SourceModel.checkBox half0516Geometry half0516 = true := half0516_accepted.2.2.1
theorem half0516_geometry_check : SourceModel.checkGeometry half0516Geometry = true := half0516_accepted.2.2.2.1
theorem half0516_role_check : RoleBinding.checkInput PartitionData.boxes half0516 = true := half0516_accepted.2.2.2.2
theorem half0516_source_rows : half0516Rows = SourceModel.build half0516Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0516_source_check

private theorem half0517_accepted : GramData.Row.Accepts ⟨half0517, half0517Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0517_check : half0517.check = true := half0517_accepted.1
theorem half0517_source_check : SourceModel.check half0517Geometry HalfCapacityData.lines half0517Rows = true := half0517_accepted.2.1
theorem half0517_box_check : SourceModel.checkBox half0517Geometry half0517 = true := half0517_accepted.2.2.1
theorem half0517_geometry_check : SourceModel.checkGeometry half0517Geometry = true := half0517_accepted.2.2.2.1
theorem half0517_role_check : RoleBinding.checkInput PartitionData.boxes half0517 = true := half0517_accepted.2.2.2.2
theorem half0517_source_rows : half0517Rows = SourceModel.build half0517Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0517_source_check

private theorem half0518_accepted : GramData.Row.Accepts ⟨half0518, half0518Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0518_check : half0518.check = true := half0518_accepted.1
theorem half0518_source_check : SourceModel.check half0518Geometry HalfCapacityData.lines half0518Rows = true := half0518_accepted.2.1
theorem half0518_box_check : SourceModel.checkBox half0518Geometry half0518 = true := half0518_accepted.2.2.1
theorem half0518_geometry_check : SourceModel.checkGeometry half0518Geometry = true := half0518_accepted.2.2.2.1
theorem half0518_role_check : RoleBinding.checkInput PartitionData.boxes half0518 = true := half0518_accepted.2.2.2.2
theorem half0518_source_rows : half0518Rows = SourceModel.build half0518Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0518_source_check

private theorem half0519_accepted : GramData.Row.Accepts ⟨half0519, half0519Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0519_check : half0519.check = true := half0519_accepted.1
theorem half0519_source_check : SourceModel.check half0519Geometry HalfCapacityData.lines half0519Rows = true := half0519_accepted.2.1
theorem half0519_box_check : SourceModel.checkBox half0519Geometry half0519 = true := half0519_accepted.2.2.1
theorem half0519_geometry_check : SourceModel.checkGeometry half0519Geometry = true := half0519_accepted.2.2.2.1
theorem half0519_role_check : RoleBinding.checkInput PartitionData.boxes half0519 = true := half0519_accepted.2.2.2.2
theorem half0519_source_rows : half0519Rows = SourceModel.build half0519Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0519_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0504_check, half0505_check, half0506_check, half0507_check, half0508_check, half0509_check, half0510_check, half0511_check, half0512_check,
    half0513_check, half0514_check, half0515_check, half0516_check, half0517_check, half0518_check, half0519_check]

end DiskCovering.N19.Hexagon.GramData.Block030
