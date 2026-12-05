module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block036
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6699, String.intercalate " " [
  "g kx m8 97 b4 h 14 18d 18g @8,2 b p 1e 0 1 gjdgxs 2 8wjmd bwo3k 1 1 5yc1s 4 hkkbf 89oqgw 2 ai0if 3b2ozk 1 efq1 22f6m8 7 @c,3 nzt5 @6,1 1 2uwvb 0 1 \
1t6zf @i,1 1 17bmz @9,2 14e1r 117lb4 1 hyb6v @10,1 b 15egmn @c,2 2ba4qn @16,2 svfd 44ud8g 2 @u,2 1 1 0 @3,6 e 1 gjdgxq 1 1 89oqgv 1 9 @6,2 89oqgd @6,2 8 \
0 1 2 @o,6 @l,3 0 19 1 gjdgxp @13,7 3 0 1 a 0 1 5zvxsm 0 1 ajhj43 0 1 b 0 1 4 @13,9 @3,4 m @19,3 @x,3 1b 0 1 89oqg1 @1u,2 5 @26,5 @1r,5 an7mu1 @2z,1 \
-15afdx @34,1 -106c95 @4,1 xigit 0 slu9 1njchs 26tar @8,1 -7ysqt @8,1 k 9 @c,1 pw146m i -49hu8vj 4lozxz4 r hi197e7g89 5coc8l1pgow j 1l3ar39b 16p47vgo0 s \
-m5l3btlk0jv 27fvhjcgfz9c0 t 2ujxfdf193mfnvoqbvv 5j0giqki8fdp9c10eow 12 -2sj2uhnnhhts00 qqolends7mizzv 1k -81brhld7es64g0 0 13 \
-98138ftp1nmo5cbwky93vng1iio00 1mub250lvtwjjvqjfzad6fzmfxbud4h 1l an3918n3k4c8etz7hdv2jgkk8tof7k 0 23 -nekc5mtk3zd67r5xzyuoklv19a2zuo 0 1d \
-26fsbet1tlj3a5r33sv0ad2nhtlty5fzwmq 6vio405ixt6tppex7la4ycqm39w7hb5ipzj 1m -ydk62tg6ufxesrkx40764qo0gfa3ebcw00 0 24 -1nrj4uu4pfg2omi2e2gkgey82sllmv4000 \
0 1n -53av5iq0ptwafz579ngssucni7vgslmi8wkjk00 4fvwpfcemgkahoo4y6qg15s4bwc2inhqw7smlmgh 1w -1u6yjlmcadl56ao1i0ccb7grxmhjs23ytjth297s 0 25 \
-1ww839839iaq74yiajxcp43xavr6ynri7mss2hfp 0 1x -204y70qrmhkumedy22wuof9au4cczg2at6y20of905o5n5rwgl 23ovv2gglijc5lzli7zr63ey59wv4x2kvw85z9s846gxwvk0yp 26 \
27xehg9ztw4w0p2nbu6tf8dwumw1f7qxuqsflqkj4m2lhbfzeo 0 27 -2gm91rgerhoro9j1ayh1d6edvspzi21ab3gkbs0p8lx6vj5e7v2y08kd \
4cnyaz3j8kxxshoyux2vljdy2q95otkode63yawrxqfuy5phyixj5znj 2l7b7v @5w,1 403rqkor nsc6e5jl66m8 @18,1 5t86hg4yf4f3ls0 @14,1 exlo5qpycqgqppwiujopdidalnsjg1s \
@x,1 6ra8cradodqc3kmjmdewr5un0gf190qd6yrk @q,1 35pi6pfbsid919ohs9donsi05qbuauq4v2emv181s @j,1 8foo8yj25oi9ja4bjkt09fqcxdc6ksdv0gq1f4cla3oi71x6fwg \
ugno4toqo2lkjfus0fk56rpmj3s3tr0qlr6ro4dfk530n3yhpoiq5xkp 1zvssoz6z3vcu6fug6b5ihm4zfcymozp4zq28dcdclp223tapm3d1mpo0820w \
2256acgnvs8wc627uovocaza1uj8uqcb7hfxp2o55n72cfcr6srf6hzn867xsfj 4q1dz8bm2uwmefwx2iui2bdvyoky8fj3e68rjoenob344vsk55rihhobp2y54p3lmgw kx m8 0 1 -78iruj \
@2f,1 2iokbx 0 1cnsyb @2h,1 3h74u7 @6,1 @7a,2 0 1 -63hj7h @6,1 72ex3z @a,1 24jxzp @4,1 cq19px @4,1 c5i9 dpts 2cjd 3fgg wguib @69,1 1inwp 1ivb4 @8,2 \
4mf3q1 @e,1 -1t0ap1 @6w,1 -bh6mxf @g,1 -10i6kj4o9kx 2dqj8tkhzlt 25ks2v876kg 0 7l4u2dzj9m2sep2j 9uheqzv689icy54w mrei75ylsu8d837l 1d8f1qzbv5bjsqpog \
1tfmd0sbyfxajofu5 13dxmzzgox21fskjk p3tpqgc79dak1jw7 ucjc9jy52gb5msa4 215ub 15v1h @8g,4 @8q,4 e p @a,4 n 14 34 @8q,4 o41kzj 0 @8q,3 3 @9,2 1 3 0 2 csio13 \
@c,4 6 3 @c,2 @8w,3 d6kft @6,2 lr5f9 @8h,2 2iqan @9b,2 x6xat @9,2 11eiqn 0 1 11esqx 0 7 56lij @c,1 4 5n9s3 @95,2 2ibbwx @f,1 4 @8w,b 3 1 gjdgxt @7h,4 5 0 \
1 h 0 1 n 1i4hwj 1 gjdgn2 @f,2 5 @6,2 f @6,2 1 2d1x9z 1 5 @6,2 4 @8t,5 @x,3 @3,6 @1i,8 @3,x i 1 gjdgxu @9,5 89oqgx 1 5 @9,2 2 2r88tn 1 n @9,2 4cyyj1 0 1 \
7tfjq1 @c,2 1v 0 1 a @l,3 0 1 7 @c,2 @6,3 2 @c,2 1 5ighna @13,4 @1o,a @1l,6 @3,14 a @ce,6 f 0 1 3rroks @c8,2 4hx1uu 0 1 t @f,2 5 @9,2 @50,6 3 @ct,6 @16,6 \
@cz,4 @3,x dboip 7fx28 -1om95 @81,1 5kkrpj @80,1 1vn7cz 0 1th01 @dw,1 8k5s3 @6,1 -7gta5 0 q 9 @c,1 1s8lo1s i -1lqckfx29 27b2b0v0g r lbjlq6rhwl5 \
1uedyrwq8jr4 10 leb5r tie7gejnss1s 19 10jigce7jdrnu13gmgzgq7ffz7k743 1qaucgso8mrxof60d0bhibdf6jiy8zk j d2oegyvfczj67b 6ow9vhusk7u5ds s dyx2rk1r7skg0xcdd \
5lotfuxttgbm7tmcg 11 -14mvxtp9ke4s9 2hn131r19395vh5xj4 1a -1pcheei7v4e4rbpgbukcgoocm4pl2d4ryj11 598nd3dl9xumg7sorxf5dfwy2cpvmbue5am8 t \
nz0dcqgk1yv00bya505e9fw7 ihog2asv85vap57d30qcp4l68 12 -6zkyrf4ye1he4gjjw4cu5078 15ls056ay9d7f2kpkfsnakjbn 1b gigncf8zvybz3rxkmhko0nx4rawdqyc2jxeksbwz81 \
10zd3okifwbt5lterbmxpvomwxahf24dc0c4ht1zav8 1k -9zfiuzcyu1dgnk4z00zk0 ouguqkshoastql47ehr7j 13 -6mrcbq26qseask90913bgnrrs9o1wdxrev54y \
19ugq2gd3528kegdur2elhcx7j71txrq97hwnd 1c 55pfyjysiibnwxmdx78l0g3r9elha20454q2xqucbhb7ks3ytoq896o 7qqv9ilgxck4i7t99hbc03cxbcaez7zy12ep4p8l5w0rsuq1wbvpi01 \
1l 1w58vwe19lcw28igih78uoh2k6ljha5o2kg0 1u0o2z7q1n4nutge6uc3qm47i1pzr9qyxf46p 23 -1i7vhf3hl055dxjwvbw71cgdtnvl17iv4xczk 0 1d \
3t33n361b317nkhrl75ktrjuw2aduejhhvtsu1iow34mqnef31saom4km64lrkqdesuu ih2j742sm6tuzdt1iem6xj0vgijoerr32zaqiirikvvz33y1nchpvxuzwg84sed3z69dz 1m \
-v7uf8xrcl4sdotjczdjyrq7v5m4j7rspyopd95au46yzyc57g0 4dikpeh4zb5122kai4sp0tnuz8lcjs30yriogu6lq099jk9r8jb 24 \
-smbkoa0rro20r31vpgp7iirf54v5xkeuvugcd3m1lgn9sxajnk 0 1n \
3sh7345yh1cpdppkx9hh8eyqtwg7qsny4hwjmldiah8hirm6qm8s0ogd8vjf25xwav2wp5gfafbm30r1wvwcp7o5skmd2fxvsibbb40 \
9zhon4flsv41b08263jwc98ppi0v3cy7urxtnpt65e0841v91bllh4g7r56n51wlaed1zxzpzkme4ib4602eblailh67ajjcjxcwf91 1w \
-6tvsjhjyjwbme7doptzg7oq0nusx1ld4uxact0m5va0dx4t66u1g8rslrnh3xjq6mrjmx7lkvooerbp7hv773t1fy3zhe06sk5mn4e8 0 25 \
-3p9obgsz4ipg3icfev9oesmca4df2lb0elhajqw3gczsiaxsxj2z7uuhblkll073462an0danxdld4fddzgytrsk9lildh5e79xc 0 1x \
-1jqczvgd9vfg7b1yul1issf21yhrkcbb2gd6mb966nse11i2qbll8eyhsu5hutj40bhb00fuwxvj5kbiyelq3f6tbrsnyfq56rher3edtk31nkn \
1yxnxdwmotf2lx2ltgrtb2f82uk7r1mxj9pzvlt06tag0841goatcywcushzotgn5s4at40nddw2xazk7nvrhe4ynbwbqcolt4yjl7h9kagiznu 26 \
91u2g3hou49l37mm3v9w005ikil5mnweg8xj1ajkpdq7ef097j5w3jmkfftjwwtqd3c7h5bq5f3ie8oy003ji0f451luzcm1sv8f7v4mgqigdc \
btlzkbfs4wifnifmwsmvuejch3dai9tl7mbz9mu14vqo1co8s1sw5te54qzy4wruyopsuo3w8bchjtxd9zakwctrvzdye43mutr9j8vldqr5xz 27 \
-gbd80d5gdovm51wohs8fsqqs28i22btyr7gk5bpxzehxmyb5gwn9jc6k048tyfv501iql8c59k069ajp0ktyh01jy8vjto63yfd129rheqtw9v7gbt2o0 \
vi9nfo00zumlilotg0ef5m93kqfxhoe3oftvatdro13hbz7c23lod66k2vdhfz6l7zu4mqylbsr2u3khe208jelwchjqj7hght2ueecapsxend4yerg6d 917jp 4ng5w 5f4jio6kz3gv \
1n0sewt3blk3k @18,1 3smi4i54163gpfny59d0cg @11,1 jzahm2lb24eitz22noeyaeczktr5azms10fls @u,1 20wnd4m4o0f1oqk4996o0k1e0aq9yknfvr78qjw655i3gadicykg @q,1 \
3eifcqfc3skgsn76c1el4e4t8znwhnst0op8x0v35f7cckbi7g6x9usvs7vvdn7q9jkzs8gfll3q007rd2ttw5ak77glq45zhtguw1z4 \
zgtyoybcepjayjawqdwnj7m1fa3vitgrmuzxswi3en80420qc5eohg6fe8zueqbkw25ek0booy1gnhs3txvqp2hbny5v6cawkh9slqms589htx \
11xmfbyd3dqydyscqtk91hnwdenfprt46xv65o58elrncdhzvvt0fkwnalix91hfovz9u9cwhk7f6yzi0tixia6kjrxsoprqwzr25rthzz4b1t8g4xs @f,1 \
2htla4e2zvow51wr7gtj21g1dg19lhcewz6prscg978dcuopszq81cu17sf415c8ioi5gx6eflm6a6npuvllldbbtho6tuy089j02oszwbgxkjavlj1zz1yuio \
c0yqfpn0xhhwskc9o29pt6v8lpcnpyg725fqlssyb10g327irc42sk5f3asbgt89a7uiuec83hxpa2ovcuhkvj8m3scxqi27xs2icrkst3hbgi20q69jm66z2ibn \
tx7d7nzqe9vvt2nn3jhp28fpagvr0ytme6r38wvps4rmkwgu9gla236qjef2bo47y9cjmjm9gzxk2jxxvucpcd4fvyvju9jecxqh6awyojgxgzr696ueknggn9hepwn4 @ee,6 -72ex3z @2z,1 \
-rw7or @4,1 g94e9 0 @ee,6 -2iokbx 0 1cnnnl @e,1 u0nlr @e0,1 @ee,4 0 1 @ee,4 1rt9od @ee,5 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb \
8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg mnif8e42bd94woj gzoug7115z9hv5s 8yteys382copkef ws0qnhxv8lgsll8 o710tb @e,1 @e4,4 97 b4 @4,2 e p @4,2 \
@c,2 n 14 27 2 3qznvt @fm,1 1 @eb,4 @dq,2 @en,3 3lvfnd @c,4 6 8gzh @6,4 4 4rwfb @i,2 dwux 4ng5w 1 6cpkn @6,2 1z3gl @dz,2 wi4bx @ee,2 wi3vr 0 7 cq2wv @c,1 \
4 aoc8d @nj,2 2deqzj @eb,d 4 1 gjdgxn 1 1 3b2ozj @b2,4 gjdgvb @9,2 s 0 @na,4 @dz,9 @88,n u 1 gjdgxo @9,5 5ighn8 1 1 2r88tm 1 b 89oqgu 1 1fwbsz @f,2 \
f3h51v 0 1 8 44ud8f 1 b @o,3 @i,2 1 @9,2 @r,4 @o,2 @10,4 @16,6 @3,j m @1u,7 1dm4et 1 90fqd @1f,2 f1auhv @13,2 j 0 1 7 @i,3 @1o,9 @1l,m 4dtq3t @jp,1 -7ir \
ilsnk 21vaa9 @66,1 dl2bz @6,1 dq5ax @5g,1 xkth @5l,1 -mqxn 0 q 9 1d8uuu 83ig4n i -th6cr0z 1hzezixc r 1gpb4m76bncz 2sft8jnpviio 10 9x16aosf 23buxeqsemw 19 \
urclf1mkx1xxmplpamvmvikanfv3l 139lfidnktfgl5j8yx7k4rrr0kwgl4w j sne0p9q36urp f28dtiaqnbpk s 3d2f0ioko5nl96o2r 1k1p2tqp2j1jqsoe8 11 -e9qwnfmlexg194t \
343e5nhe5233hlcsg 1a -am7srw66n1ajqxss7xezuz6mt49qnzef5fl wv805dcglps5p7vsuc9k0nbw19621wiuv0g t unfynf0eyxd7wf8brnxnz1 zuro2023167dld3xjk366h4 12 \
-3tr7dkevnuc88mgq08aaozf 0 1b 37g9ljs1yfjakazml8zhzjyz7ixmw5grrp8r6c8mwr 8ervczim6ju0acafutmhvbchazpa13cej8xws8vb0w 1k -1j6vsr07yi9wremi9s0 \
3ur27yio7vlzpd3n0qd 13 -3f80y2ob52w4g6d93irh9mysixv0bh7mvv5 lkusfrcpghcw7i8k0wk2ak90huvxqbgu75u 1c b2hftdldp936e4ugzvz1j4c216kxzlvm8snigb98gwr9uf50fw8rw \
f6of43jlus7wkn6c10b6p7v3h2xo9rdlufrxug8pik4n2rl0ziexn 1l 3kzo7eiibxjpsaibm417isw58wfglu6xa8 3lh4qmk48qw5d91fc5fcdrdi2z5bmdwt16z 23 \
-9jopqv9conk4gfttx0qomc85uvrhoe5mbcw asfe7vocq8og3r4a0ga15a4i8xfyv5qf3kx 1d 63g1032g89zf7wn8tbs7oktl68nqajh58tcr2j1xgswz2l9wjsnktul6rgt1g02atx \
e7jre8i2kq7j6m0pkibutffpk13brnzvjbu1y111vz6qu23itpb8h38yx1ke1lsq6c1 1m -uforwz4oex39x6iikf56pp6f93ujowj4wb65pmnsio7ctmo \
4ugps97f78t7zu5l08zxhmipei5kvkon7hcm2tx6ieruhoi1 24 -zln0ed8khuunerrokoiz9vsiy1ii449xpzv05cqdycfgpds 0 1n \
3fj5e94lmuobhpy7ynd8vicoplx7s88gydwnszoo3ov5rkyc7va6252aaecowzl428v5jdwquz24im1ieocpt8dx2aei8oq9lbsw \
8j7m4t1nnbk096xcss0csrtunctbvtwsao0bu2whud7l2i1x76jtl9t38y0d1ikljmfso6laxru8f622sy3xatz0ob548pa7m4mt 1w \
-jn2ngt3o9n0fol1ixsgjnqsnj487d7y2r68s4xk6ukj02c185bnj0uy8al99sizmf7r8lehc6vg9x28xfq3zmqwz44yf3um2tj4 \
rxf3pjsbxs00u315w015vzfvksuj99ixp3aw6t4w7qvdbgjdqrzf0w3kg6ktlbov8l2lu1xpz9al0jtpjgpxpmtikndh5kkbtvj 25 \
-30z52svznko7k0aucj1ict8g47f96d4uebsb8qcemd6o9v3golyipafagr4eeynodbrkiafm27ggw7o9h8m6w1t9rra7eo35s @6,1 1x \
-17lj0om66ovajjyd3i47sr0wbpb5vlmy41zwway7k9o128ds9gr4jr8m28rwz7fsbu4yd9yhzgmt8m81akhyowst7z2n7uvvsh6sgij2lkwy \
1k9wqqc0ndv2wwak9anzot92pprxb8nwdd5i71teq44pna66u3vwrnoxsel2gknyn8den22jdeudf04crql95t0lyiaehxbabng5krbp2w5d 26 \
15xiyf1j6mdluvd396ik6kjrb9su5us0vwu40sw4xtykg01y4vgy6ku49x4u7prth2di84jkkp5njnnyive2162fvrsymuywq800xtaqus5c 0 27 \
-23js2oaqjz1r26v809bcsgjh1izw025cbnoyrw60wgt7jz92tshcwlqzjcky3reus1sws601iyj8ye2acb4e1o547yq7xvyxbdyxlipdzedwjcsvsw0 \
44vkm6i03q1n31shhm6kqlsrq2c0cnraihiuwag0k0e17dzwdj0kei2tdy81l49kcjxfqorjwyub3x1oe5a64tnxq31e2s55t3jj1fi2t3x5caxubw5 oajcdx @2d,1 dk0cfr9nze5 3px2ze7mi0ow \
@18,1 ig9fw5tqgn10o97sk5c @y,1 47c5363uor5xsfm9asocpre5qevam95xuvi8 @u,1 2qtxju20nqdgleid6yji4kq19y15hi9x4b8qe2aoj4cxt416o \
plmuef4yxyo0rks2ec12ebhjy2fznhqcw00zi8phj3mr7i5rljngrtf9qu134jpsmvbe0jrwtbip9i68eubrwhx20xfcq3umudwf \
9f8g244q9hctbyub1gimcrvu1pfmduhkjtc02a9ohh7t1dmlgnye1ck34whibjn4c7ro07duwugdhazn1mkh4obhgq216jrsdzqww @j,1 \
1su1rngrf4koid00iymx94bmxgi9c698zgc9tovmsyywenopaf7bxbj0gm69q36ifobtu98bdzqtzho29gjmkck076pqzderwegne5j2kt1v0mps @f,1 \
bvjws7x98suod0j7v2xkn9ps8o8w9vfylvm6he1t143erugtsm0pt78n3twcqujv0mogpo6r4rsh48mkmrg2pw1713s77ze2oth0p0xlwnvo6q8argjycqo \
35nsnwk6nj0v4lpd6fg1gma0xunlmpu1ig5my8wmo776lgr529sdcvwjn61datb4ibb360lahxcw2kteldsuyh6hdcg9uo898bbt9m06bz9ns0r1qq7q5s00s1 \
7urvolf2z8jnbs3ufg04uq9ltl33k8xxozfut1t9rhj6nwtyl33zgvbb49y85yu45jdydileeqnkqqa7dei3k7oapmnv6qn3fvuve2laevy22gv5l3xw7pg80ke6tc 97 b4 0 1 -3u4qqp @33,1 \
-1vg34h 0 -1iz5xb @8p,1 y1j3 ntc74 @bz,4 -1dxjet @ey,1 -2v5bhl @a,1 -8qu5 @4,1 e6oyz @9c,1 @bl,2 @bh,2 0 1 @4,2 @bp,2 @bn,e nl1efn6krrfvpyf @bn,5 @bd,4 \
@bp,4 15 2s 5v 5k @8,2 h 14 3g 0 @pg,2 2 3tx0ex 0 1 2t 0 4 zf5wz 0 2 1dv30n 0 1 29n4l 0 @yr,4 kg0r @21,1 1 2bdkn @b2,2 6tjh @bh,2 fm5j tro8w 1 8n5jd \
@bq,2 4bkod @2w,1 b 13ne8t @6,2 13n62d 0 @cn,3 1 29n1t 0 @yu,c 1 @ly,2 8 @c,a @mm,6 @mv,2 @nv,3 3 @6,2 3 @ny,2 1j @9,2 ag @l,2 5ighdp @c,2 2h @np,3 @f,2 \
5 @r,3 @f,2 @o1,d @1i,9 @23,4 @b5,o @3,d 2 gjdgxv d @i,g @3,5 3 @3,5 @qp,4 0 @11o,4 j 0 1 15 0 1 5d 0 1 ei1lv9 0 1 21bum0 0 1 4r 0 1 1c 0 1 o 0 @pd,4 a 0 \
@gb,4 6 @19,5 @gh,6 @uj,c 2 0 6 @140,9 @2f,6 6 0 1 d 0 1 1a 0 1 aq41xe 0 1 5t9eux 0 1 1m @2l,5 a @o,5 @1r,i @5f,z j68bx @f8,1 -9n6wj @9p,1 -9nyij @9f,1 \
31dq1 @9w,1 4ouzd @9g,1 cn2h @9u,1 -88bsd @14x,3 -jbx12 4v5y57 i -4py5fbv9 6094div4 r z7ro6b44laf 4gxtpscviuww j pnfakpe1 8giybh074 s -4p3cx6mubp29 \
6amto4kqcapkw t 6i3uzficj85hku6ot09r cg0gc4cc21ksq43suckw 12 -2pyx7j50ceq9mdq8 gpzoqnyfqnz24z4v 1k -5dhuisunygc9c5j4 0 13 \
-19hhcoc7u974jdtg1g5cejismw55y9z4 30csxdq9gmj2ra7vp5zdtp6rn6dmy4j41 1l ifo1i6eutpkplv6t37n8rxgxdt1xc0 38xcykznjrp66lmzcft3m8w8q7jjimp 23 \
-190xp8xsn6ivvg510fmqf9c5ajn1rxzb4 @6,1 1d -8joo3cbxtp0jeejxvo3gennm79lpypk7mpw3r st5eh33tn0x59550mj0turautqon339lpjryy 1m \
-26mgz9ez3gakew4rtr01anvwafzp30km4i5fk eekp8jjwtigkmkkib9iexdnfevcbjjmsurvzh 24 -8261wxo3ix58g7is1fzou8grnptt50blp0jk 0 1n \
-679dais6zw364tz7qz0g8r6jkc8s635lktqe66tc0 4cgxerq852au4r168lz3kca4o95woknqy7jl3atvuj 1w -1qhdfxhziody2mjrdbw55e2s6iqiveib1zuoqf7ytq 0 25 \
-3nph45o231myky7jy9fdc0usiumc23ny5lyr1yjw75 8oxutjgga4lo9i2ch7y74ok9cibtd5bhwf366lnrp2 1x -6qm4wi1sbwau10rrphng9e2zpw4m4n4f5wpychnfxusmcua1zaao \
6o9iv1877e05wcngsb64s0m3n4e0iog7upz7thjn1w81wsuhk5t1 26 1fza7bfd7pg9xm6mdzrsyklv52t848lrf1i8x8pquzro41sw1beo \
1c1wklufua016gxhr9fmk04f4mh7axoudce8rhwq7kues5rp415t 27 -ddqgc4ni9u8b7y9lzjrynp3hz2cp3bfqo6k93802m8y3hdfiektj0028ywe \
mq3wfzrcm856klzwhs6sz4azcmnik3uoe5w21y9804ry9sf5cdayj19s903 @1m,1 @1r,1 6unzpup 148gfg37vpq8 @18,1 4spo1y4cpzi4zzw1s @y,1 \
t6jvwanqtbjxxrt26yt8t2lnhv1iv083k @u,1 cg01fdpl0ltz9qzuv4b35wtc4k7wg27twjjr0g @q,1 3b453aje3e0wmudf3z5lrkvahqm5ydzoedp0sfqyh34 @g,1 \
6lr9p2lks43le3vih78bgx1ix85f0cty9nzgsdczba1g80kr2ncao @f,1 1epf10gysjbz3tjy7nelvq9a86eex75zyn3n404gzarqr08m8o1sp9pi654p1dz4 \
45bhfsvhaiqhsnev454knha0p4t7jr7kgqhucwg45vk06j03i68dbxo2dwjrknwo6hv 9lb7h3j6zl039371oxlp3p1pb7ur7jzk8wovpkmz1ktb31ggh389fvlupcweqso3eft50qo @ek,4 -3gtuj1 \
@2l,1 67o2c1 @o,1 ekal7 @4,1 79x53 ilsnk 5v 5k 0 1 -bjz5zh @a,1 8c9wm3 0 2roc0l @2x,1 6y6r9f 0 @qj,4 1odudp @8,1 ycp uv4 @8,2 5kbu5v @6,1 -7be0p1 0 \
-2pvudl @u,1 -764zwnaz4x jh85z99en5 i3zfjw3hj4 0 6pn1mtywzguymkyn 8y50cpgcbhtbttkw k4x4whwqyekvvqvx 18qp1rj9plh2n53wg 3wkcubrzy1b91mo5 28j936d32vgbyge8 \
5x18nc47cwj4qkpp @7,1 7iy11n @e,1 @em,4 @ew,4 n 14 @a,4 1n 2s 2h 2 2o7d6p @140,2 @14u,6 @qm,2 2 2kf811 @c,4 7 1 0 4 3p3mj @qm,2 mq3x5 @eh,2 e3f61 @l,2 \
dpi1 @eb,2 7z7qd @l,2 13w23l @9,1 7 18f4f ilsnk 4 1634mz @i,2 2c69mn @14r,f @yo,5 2 0 1 l @9,2 3ox3ix @9,2 95j9t5 @6,2 x 0 @zi,k @zf,v n @6,4 @20,5 d \
@16,2 16 @9,2 89oqda 0 1 2r @9,2 j 0 1 4 @1e8,5 2 @29,3 @23,14 @3,3 j @6,3 7 0 1 7x 0 1 89oqc6 @1f,2 j @13x,3 @2i,5 @1u,z jud8ix @65,1 8g4k5 0 6fhcm5 0 \
1xrjen 0 54tyj @71,1 4twv7 @6i,1 -1oui3 @4,1 o 9 @c,1 18d2zlq i -3ajqrxz1 5h65a8jk r 1t9u0vx1bmp1 42qkee5278cg 19 14gjkfmg234aynfw6hncwzcykw8za1bk9 \
u1ypaltpob4pgfjotq2q45h98uqbxo60g j algh8ha5zbowz 7oxt3hgf0ak2o s 6vkx9t16fwqba3raj 3fntoyfdv6lpq9vk0 1a -fatb5y66e3oooizp9w4ztn0etqovwqa4cdhr4n \
167osiff77spo94q9ep4hoke28pfqfpfqg60z3c t b8187n0j3md2dijhr0vgrh 836s2rtosc9j1tx8pykh9uo 12 -1migzi4yoz4cliqfta8 92212rr1kd9t6vl2637 1b \
2oyw6gkfmjfa52vkncyx5eit4k11ntoku2l3e4wkhlrlg 5isv999ga4pej0xu0inrck2wdmif4lczd07xvatbn1a3z 1k -3lhuxjr19tx04a8m77k @6,1 13 \
-63qiumjvjqb2dtgfw25wtmtsls6pftjulmo 12oy08nf7ifyrti6qwj9dvado7ul60d6j0rt 1c 1zg2uqp9vvj09cumr9y113mrq83ayiri6uhn9boztsuirrv14or40emgao \
2tfu7gb36gx34ti87qtyqehdy69fload35z8vrg3j9so61edrto4birckd 1l 17e8nnml5scvjqfmethp411uthv491895hc @6,1 23 -w3no29sapwfsw5c0rhffryx6s1aandl0qo0 0 1d \
hepui0wcgr4es9wziwkiuy6jvih2n381zua27sua3utf9w4c7g9gydlxefx0ixiqy d2otqxcurlzyfvva5qpohz3trv4pmpe3r47bj2w557tgtq5u3zg2e3n6v43d8imra5 1m \
-48g8xwt581i0no7i0pqd3bcadl497exvwhuvnbb4 lfzbu1qr5wdms1nklwvgdiku05pob1l3tax1c6q1 24 -3ydi6fp5fksa6os5m9uagikzn7iz6ds9rzk94ow0 0 1n \
tpmkc7lt5rtmorteek5oo8ldonjffx67n4rdy24f6k9v5mzxfkda9tq35um9r31pcon9brxsebj4jo0vfwe8m44jfqo3v0tpdz4 \
289pmz7h3fwin2pdw59j9h29llhbdvsnwkwf7togqtuvph5h5h5mxz9m5kpl0mpt9bey86kwwxnndzw72ludkh8gfi3kknzvmuun 1w \
-1hashc49stv5sbouiy57m6858l4zoyl6fl2z2xj35446inmq7e2gr366tyve72mlis0xftds9hb8ygixjzoxcum50ft40evwlyww 0 25 \
-ilf0u893mxkl5s3ogf61xiy2pbigtwctsnvbvg5e450jxtdi0n0d50cvvfu5u2ovx39saxmg6rpck5m1gi2cbsw9ns9bohz4 0 1x \
-8tc969flzaayd6o8c3jzipn5azw503mhox5i2xqegc880hdy5ovlpyqqi69f4l6nu3wop79pjzv5zjax9604edutah3iuizs0g7vhvq4qeq \
bmzzktyscdnltdu0fymcpwem1iw8jhbxoncdogp8yn6l0a70gjfov5f3x432wx7a1sjgphg399l7uygyoclbs9aq7gqu8lwnrhxtt684ueh 26 \
7y5dznbg4bx5h28sfjk04v1ruwzo42yaph1mkbc335aoqwtjcmyr94zhw0qaywcpeay4eehw6qaihkmxu8qz00r4cgu6ocsnwik69xra9z4 0 27 \
-fqob2ntsjz100r6453wvmwmhosx2bkwnvu2kqxoz1on7qdxa70dik3w3gad73zgv4k5xlknez7izax1fk1ykqqobmuy3jg566vxsjzjbbsq8rxs0sg \
ux2vhte6j87re885h9unzhsj4qeoubmndjhiobp493vo13uuezzldvzc3wvd95nvqdosliiracvjsrkt74hrpxacg6vh0n68rk5o4hejnejj10s6ln m6jhsv @2f,1 11dx9nezv6gr 85h4ssa4egow \
@18,1 1b4bk07nu26bxzffiznk @11,1 bdoqzd7ldalfrg5cscb03u4nofss5aygpog0 @u,1 8vydmtkgo390p3kgdfj6pymstn7dlsvxeay9lnzls @q,1 \
n5cxuxuv8mvxpyr8jlnokv3ntfdrsdcv7r6yuvvq3arl1vwwau7b95qzvt3k0s2rudo0c3qed4awkj1loy03slnza0lo3mq9q2gw @j,1 \
gxuof3zfs8pwmg4nmhgndlu8bn7lbon4iwy2fld5nzd9dckqe1n4qn9ofsnaomgfcmpuyk0y27cr3ef2hakykgmg1pkfdf25qqakfts2aa8o934 @f,1 \
2gfd2kehta1zam8uw1a3fsthdoc879m1sqlvg207x7pqk2p0hcvjbquala8godslobh71cf2ih2sz9largmn8d4x9qmsw8e8lo84f52b8irngh7rhww5f5s",
  "5ad6dkq9ywbw5rhj4d0uhoaffijpmxa7hqxjnxgyaiijm4gx0bm380c10swl2guyfoe3tyinlh3s90h59hjbved4arqqwrt7r6weviff49a8uzaab7bc12bx \
dj3q7dxp0l9n2rje8kra93y65up6o6ggvifxcuek5dt5rqbvc3xh1r6bzz715779wch5kq7qyzrltoxdgliya52lqam746ectsvmdeornhc4y9n6krfvf37lnjls @cb,6 -8c9wm3 @o,1 -1qqnwj 0 \
-2wyan @f0,1 @cb,6 -67o2c1 0 26ctrv 0 6mej1r @cb,5 0 1 @cb,4 ubyud @ac,1 @cb,1 @3n,1 @cb,2 -klim782qu89 q2g0wdu1qbt fz6gti8n18g 0 boqe2nb5ma6lcxwv1 \
bz46077cazzp876rk z2767xxguujs2tql3 1nvku100pizyi4zxts fwti6ak257hz4ztwb @4,1 2m1mazbr5xlgkvitj @7,1 cfxlmn @g,1 @c1,4 @12u,4 n 14 @4,2 @c,2 1n 2s 1d 2 \
49691r @12c,5 1bjyt @c8,2 54od11 0 @c8,7 29k17 @bw,2 s4p6n @bq,2 3qt7j @o,2 ipyi3 @6,2 8un61 @6,2 hpa1v @6,1 7 i08ab 0 4 8jy6j @rp,2 2djgbx @12o,h 6 0 1 \
gjdgx1 0 1 9 0 @bw,4 @o,8 14 @z6,4 @zc,2 7 @6,2 3qwyms @zo,2 1jpmdp @6,2 b @l,3 @zx,3 @zu,d x 1 gjdgxm 1 2 89oqgt 1 boc4n1 @6,2 2fio51 @6,2 1 2d1x9y 1 3 \
@9,2 @8z,b 519h5z @38,1 8gnql @2y,1 39f8zv @39,1 12dnlj 0 gw29t @6,1 4v4r3 @6,1 -20sen 0 o 9 @c,1 mileh6 i -1lc73nl 2drz8v4 r 1d232imwafz5 3g4l0goakjy8 \
19 befm5roopihogmc4w8vre2bkab8iwn54r 91f585psxy9wcsvtz13wbh612dsjb8gt8g j 4ifx0jbrltm13 2z0h5zmybwnsg s 7xyjeziz0wseq7td3 4fa5ve67le8c1nwn4 1a \
-joxmr0t17ftbi6sr78wgz79r1dyuvn3rwz8ili3 1lzxdhfemzhubgv5p7ca3dzuvp6l6eee8nkfubr4 t 3breqdkts00ei4x2ncbqgx 34bqsyjlz9ys9ly1epq8rl7 12 \
-1jscwbtnioq5leyekjk dezd0gws2wjsz9twsuj 1b 2x0l7jd7j1hmehvm1nqdhghz9ds0oip7xhljqg7tvs8hxl 79rfg7wsw5aqcfhriyijkzleaq98rwtepv1i03abhnul0g 1k \
-55tn9ekb1akv1a5035s @6,1 13 -4csgbq2o60eb49v5ck9xjuysh8syxeobri8 kl7xj9foeq8hd9sy9nr8ie5ip6js10p5fff 1c \
8elrml7xgvneazsiptikj95fevx28ur1fq12kzdkrybhzlcsx7g9iu8iw asna8wjfyk9ltpvdd0vsxtmd0t7zq35e23op4i66hszqt3rvx9tkicdzf 1l sb1myul1fwz2c0dj2xbq4uj7g7ch53m9ds \
@6,1 23 -67dwh30d8xc3ke7w4w23kmfpjbf1h11emtc 6v2n6f584wqtsf9nf7x2u4pu8e6lcc8dt55 1d 9suxxpk7hz133d63l531olromeqsjdz2e3p1hbkcd5d68bey3vx97f101j086cf3n7 \
3imqx5pb6fuptpguz8zp17a6xqayianmdcwhbzmijbx5pqgo8dh5alzy9jwgtg864w0 1m -7136vft863t7x5vs8bdq36u97yzdl7o1sm0whvk 12xwmqksvljyp4kpihx3gj4ltg835xenlc9xma13 \
24 -36jehw8i0atnz0mj3nspoqsxz267o04ejgdqj28 czavkuxmj6nkdiwi5z15idj9tep1z4vv43b7fcd 1n \
21pow4pme2z5ftytql2xtek0o8c51ui7pu2y03xigcd2owkya6kwplkkq6lmbwqevwqva02nctca1tzaox9tfgf6fk6om2abrmyo \
549cfrczc3th97bmlk2p79otug934cjl854t37m9m823rbgpkgmbdxezobdx01y7s7ztenn6u2mpw16whvm14bqdn12d40cnb55j 1w \
-i4m7m0jz31jjd2d2f4mpj66vvyhlxp3l3hiiljl51782b36hwprkgw5nppua5dz3g8rogbobf9lib0n9jwcuk394toaf58pqtc0 \
qbmcjc51q9cr11nsskyggt9emw5l6xnlqg45lnr36al3whtd7im74rut6rpaakbebfehit0z5io9pvucu8ag1oc8fkwqac3bvld 25 \
-18wwu38mgp6umweppl6borta2x94cg0ds36p8jywbtki1w7ssuy10rgecv08dxw3sq14podu0xtsdsplewk5f8u9y8d09dds0 @6,1 1x \
-l6w65ev6d5e1m6rqbmku4fv9hnslgk88e28es6r7fe8l5y93looou0gil8a28ypkfxwf1kzxh89v9qnw255y4zlcg7t5kbt66bpqgb9n32k \
ryt7cnfzmg844o4i22gekzgrml7tce0isbzgsbf8j2t3hnwemsv3bii1idh7do5sc61oaihuljab4ags24yhg8vx34icnj0fjoy2bhr9733 26 \
6g1zdxeo70nxbpii9juqd2yp8uqfn2ymfey524ii5f8php2otwco8eq6js68cfrrqyvigve7py1u4hv7rkt2vam9lh2eb94hw3mnz7vdt6o \
9blqg7tbvhepdk1i0otguztl7j2ls4o69fztlft2ucxp5vysvlmd3u60i4hqgk1xg20k3i5y76ffpfhlcpnhteyn11i47uc56kbcrtx32d1 27 \
-7fsjqkufloj1gkwcymrxsef8yhs3acpxxpevhl5qcd3t93ih4marpt8gr6kijih9r5udpnlkgs4jwp4i1nyiyvtoi2azwvyisf2qm2waj3pannmdc \
er4xoq6134vtt8a0m75e0fx9xb15mi15fy64h5e8cy7ma8hg0hd9ichlz276tbtchv0k783xjw03jdv3lw6eyltuwda3ahyscffnvprdfnd3zj9at b9ap8l @25,1 1c5m4hu4ncwb acdr1e0vpnuo \
@18,1 1img4xsqwf9149vl7jls 1prnslsb186pg3teusz9pj6gk3jnc323gaa9 nev6oln6azvas2noczezw297y22re7v1c1kw 38tpw7qemsnw3dq4jhradldtgco9hs7ys0tsuu39 \
1kr2kn8ri052ypnget795resqyy4bbk3kt3eb9ssg @k,1 1k1to5fl6arnxcxbdthdp4yek2c2f69bq3th7j6ixeccy4e42kv0myut9ft39vp9m1yzm264v3i3g7kzkt156cnl11ro68k5cpa80 @j,1 \
12vx1rj39oom9vmqnvn6awc5uvsqqbw77bbkh2qs227w9o47s8e6te6th55qgem2nkj8xgejif3nrx22oo216y34bfwwmz6sd15pfi8ohfly114w @f,1 \
16hutahy7avqa5q9ttjv88pphwve0gejowghl2t3c2rzzj5hm2c3j8js5p60yosggmw0fpsaeyhmiatxbvqekh5f6ufz1541yskd3gwsf5y024v1prjuv4 \
18d9qinofj2cw19nkpqrcj2rxozff998bkamk1y39c19m2j9h5tmmtwn72yq3n93su2z1ptrb8bepe9w52t9mjubueyka3zjmcnd1y83k3eexg4ckdizgorhr \
343bwkmr09h0kwq3ujc3nfv3ruv4cd6fr4qhmmx83g1ipw31ehwi7o1gtuh5gu68jt4mufy1gljut83i9n0yjvvmpk3qd418vxwscy7jfu919id8xlnjloheg2328 @106,4 -3vwxgb @31,1 \
-9cka5x @2v,1 -6whfb tro8w -1clqs3 @z0,3 0 1 -d55op7 @6,1 -72ex3x 0 61oy9 @12,1 64qjvf @6,1 @106,8 @91,2 @8z,e ueioq38sdg91fp0v lk0at5rm5edv0cxs @8z,4 \
@8p,4 7v 8w @100,4 @a,4 b p 21 @106,4 1telrp @zl,2 2t @7z,2 7zrad @1xx,2 169yx1 @1py,4 @92,4 2tvw7 @8t,2 qnrbr @c,2 1tfxd @6,2 2cuq1 @8z,2 es5lf @9,2 \
es5ex 0 b 2cmmcr 0 1 2cp1vd @68,4 3 @92,b a @7q,7 @7z,3 @85,2 5 @182,2 5ighmb 0 1 e @9,2 3 @9,2 @8k,h @9n,5 @vf,b @3,3 4 0 @wr,4 o 0 1 4wa44t 0 1 bn3cq6 \
0 1 r 0 @vc,4 5 @b2,5 @v3,n g @33,c @1d2,3 6h 0 1 gjdgpt 0 1 4 @3f,3 @o,3 @1bk,j 5jyhub @5b,1 -15zx19 0 -3on17 @e2,1 10bgf1 @5b,1 2hjaz @5g,1 7f1l ilsnk \
-2mm7d @c,1 k 9 -if75z dgjm1d i -43ey0bmt 45jtwv4g r 51qtoj4zgjd 1rlkexxzxh4w j 33fzvuxt 2bje8cx9c s -jcwv7fbbn7l bih1nseriults t b867tu6uyvmtxbz4mfpl \
qdaub0czkawwhsriclds 12 -zmj9xysio2p6j9c 8uw4eelqylgxyc3t 1k -2ngy2bgxvxsk8lc0 0 13 -d833rrsp6cf82frm3c8eyw92loaj9c0 7qt7d9g67wq74k1q9ttzn1fg64zmbp97 1l \
1rnp8gwxcgdh3oauauah3bk2ko8v30g0 0 23 -9d597hzl7v53zyf964dqxkrha7prbbwg n8fm3scinq6ldo56thhyx4acieyuz3rl 1d -lx2y5q5qcrax6kljwmuo8sczf5ntxopaa40d \
298mm9otih5k78z6uz9na428jz2cdci6txlmd 1m -9g5fmbr4s7a9rg69957dhu9zq6j0ycusu0o0 0 24 -3oi0ht4dsv0uskgxxclbvwxzibz4fyxz2tc0 0 1n \
-3kcvoxvvt5i0fbtpcb6ta5yqtv53gl3d04g0y280 3h1dvzfavuwkt0w74xmexl2j8hmtlnhnobmj5400z 1w -l9xut6ysnlpqoyxk2o5urry85utesh7e035162c1g \
1g3ksbrdj9vko3dez20c7zs20jcic0scv4udz4o0el 25 -m2ouqxk1t4w5lv2x1qnw9at2tjnshq37v0ly4ued1 0 1x -68a7w2stpgah2l7081qyu8grv96rvjjwy66q20rr62uutwzqaco \
6j0czch043mozv1mwk7l3krqzoew8wk2boo45o7nb10geecqbpp 26 6ofnsu2cnbqo0n17e2n9tz5k64go5xxezlmecsp1kfa0rgqx1c0 0 27 \
-4vyktlkckuvc5tcml4qhdgsk5pk8xqehc7rj0emssqgmnng4bp3gy2tuj6k 8qs05nwdpmiy3n628xxzbv1yrj9tevmog06ko4dxihmrh1tl18qrfgzktnp @1m,1 @1x,1 isnwhb3 33aqq5ehvkzk \
@18,1 1n82cow2guaru2eio @y,1 7q959byvbpyfetg9jzranieux8a2o2t4w @x,1 1s1ii97xjd2csxubdqt8mahqjnp2jmtjq5xla8 af45ny9wnkpqf2olesv8sr7lpgwgsygz0yvlfc02x \
7gplmuv7m1x4vqhdw02pxnhcvk5kkk31s0x1exbf28 @j,1 qdzf2r9ux058mlnn903q5d14xjnmchd3nbx2vb0lpa6wegzxqhhc @f,1 \
knyfstqskeuzfyfqkoe8xzhstu7wkz10cddeg7ejun7zx115omo90pxoanm9eyo e3eo5xgyhydasuhgthk3588bdckukg8j0kli4ypq0zyxylb6arnujtcm02q9cnmyyt \
x7rmm2m1nb0pr080xgplfxb56o51coxvvp1vgta04dmtjrt1mue38vxhqwyn47go1ia1hc 7v 8w 0 1 -g80e8h @m,1 2v5bhl @2f,1 -4177j 0 5pxxxp @an,5 @1at,2 3ykvxx @c,1 \
2wivub @a,1 azjol evu4g 1psp 270g @aj,2 2a8j8v @210,3 @an,2 852fmv @6,1 -3tfawr @3d,1 -5ipn7 7fx28 @20u,8 wylieea49936txkv joythzqcgj0pwa9s @20u,2 e2jl2j \
@an,9 @1mg,4 @a,2 n 14 4d 0 @vr,4 0 1 39o2tt @aq,4 3 @9,3 3swv7 @c4,1 2 7quzi7 @at,4 6 @o,4 @a2,3 @l,2 1njzp @r,2 1di8h9 @c,2 cvp0t 0 1 gspdv @b2,2 w4tar \
@9,2 w4txj 0 7 dhk51 @1mp,2 mvkkv @bb,2 bgvwd @o,2 @u,3 @1b5,d gjdgxz 2 @6,3 4 0 1 c 0 1 1k 0 1 gjdgp5 0 1 3o 0 1 w 0 @16w,4 9 0 @sx,4 @16t,n @21i,19 \
@3,w gjdgxx @3o,4 @dh,6 @30,4 5ighnb 1 4 3b2ozl 1 n @6,2 bixi8a @o,1 1 1o5bhf @6,2 y 0 1 7 @f,2 j @c,2 4 @c,2 @1r1,7 @f,2 4 @f,3 @9,3 @i,2 @1i,4 @c,2 \
@49,1v gjdgxy @3o,4 3 0 @6u,4 g 89oqgz 1 9b @f,1 1 gjdgj1 0 1 u @9,2 b 0 @1c8,a 5 @l,2 2 @i,2 3 @6,2 @sd,4 @9,2 @1r,e @73,1n @3,7 j4dzn bwo3k -100sfp \
@bg,1 ta6lh @cr,1 zks8h @bt,1 ltycx @6,1 3gs05 @bu,1 -3kg8f @4,1 q 9 42ewzd 1m77fms i -7d7ipge1 8zc1aujk r 6h3lh5vq3rzx qqivuvadchds 10 2kusi9 0 19 \
5b3vn4j8k3tao8wyhsgggb36xi8jnx 7u80xxbjdl6b5mg43ewzio6xqophm9s j 9jjfdfgbcoth9 51u71pdp7y9zs s 4eqv4fk6kmiu6l1tob 236jwcdt2szx6d9r0g 11 -77fi7szpx7v1 0 \
1a -1l3cpfrmulu7xiu53ln8qga4pqgi90hlcyld 4epuwpd44ffb6pyzul4mjmdsu0cjfte15o8w t ecrnf77okz81tax71pcyccx 877v7z7agvgual6ihx9ili68 12 \
-2tbib7claa9dck8py0mvjn6l gefqfyekxqxol6d0zuj170cg 1b 1djaidp1nwwvloocep5itcglv4sxo3uy89v64lxu1f 3gncafj6ke3o70mj7mzr2zu9dt0mbjjlx5deejl6ow 1k \
-1jkho5hgr34eqz5wxc0 3yt0fh4sqd42e4mbbg1 13 -117qyu6i6vpul2u7vv3taeogru6t28751p88t 3b93ggiyb9l2ypzrhddo8byulygstkdj1sqp0 1c \
2nrsvmcqszswg8dw5td074htywdeneewgp5moqzxzzrzebfuqdaiq3s 3hvmd35quqajbhsarbp1bwsrrt7qjv168ahgvhjr7k239zqtr8q0b09 1l 1chth4oej1w6v4e3f6jghd24fx0zmur5s0 \
myh7zbxd5491himm7kx5nad7hzror0ve0j 23 -py0znvg1y3drk5za16261andxszymo5c5yww tt9v44qkte9qohxvccf22zpnhm77e3drg6o9 1d \
3kgpxqf31lxattl951ps2ynadojjtlarytvzgxalc4t38rid1kmpg8e85fvokdzrl6ew sd1akise1pt2apnrryi8ljh0k63j1u0nrtbk8jzhne92lgeaz180o6dyqyh4ezfckjdz 1m \
-1tgz4kzbxcebpzn3idqwr6oc7rz4zh3zqce1l1thrwtvjus00 9o847epvkefjtc1c7ywc1rjk0hbidx2pqmpxnp4btxap03d7z 24 \
-2m70hfkxdhsu8adw4ps21cv16kwcpkx5uj3klge8948j3cdts 0 1n \
leeha5swy9u3ouk1djtrw9hn3v3izu0bzbu6ia5bv8yud7g1kptqriluvjvxb4e53ynfpppx1pt5bqt7n4ill6bbit4bmzzpr0g00 \
1jtejjey88fjx67iamc3hbf3ltlq0ynbxcwa5tg9c5w7erca526v5solp7lnpful4lfphkmjw3dtm9s1cilc4tqemaghuami3160eb 1w \
-127fdx81yc7ux4ikf7xwbftlrvcswfpyvi017ukjtzv2h0rg1xmbvr6oz7bisda7lar1mkjeb7hiam1s6khlmnx4pn4mgyjrfckl4w 0 25 \
-k5cm1yn931dnvl5lce4575i7vkb08g4m0nktawi1jgejdt4gmqder4vrdhcl5uy81fq0y6on137o4tw5r5z4re40d5fs0jdeyo 0 1x \
-4ogoxo6062yu5tporr7ezi81rrrvzo3q3a1f1snrw5hmuxznxifgx916229j7vew1c5o4o6nf479ri7wrv1yrw63ah2nz7fqen38ydr68rbr2s \
5wqwcwpx4kp4ir0govth5vbfpf20ugv0w01pbzmip5bf8wo2y0yydss6p18sf8fe63b6uldqrmcsnvlqxkkqwttj7x1lk1c0rob3aqx62n1tqx 26 \
360wcc26dkhne2zbwmbawjw16m59v7i3vnmdw08zyqsdbbwm64q5gwduopla49mmp0yjnk8bq5akjrmdqxdbrbf86op5vfkc78tf0kh5fteo0 \
466a4vkewvjupxw3b7mxahvd7cqu8sudc017akwu51mvxtevq4x57mfns9ck2a6mph5s4nkaf9fdvofcnp421zvfonbpsytnu4gasrh263kcj 27 \
-pmyp2pj4cavpcx3a2kiyri64t937lufxtu9thbpya9se072k4xvzfxgulc20vwf10odh2qe4jcevtcq0387fhf0ak3t9rj99wvh8w6zzhewwic98as80 \
1c84401lwfgabgao95r41wxzusxsfw0o5wioludejmlo7gt8x7kbknnuyhctvazumerbvawa0qikelrpqpqnsvdx5a669d44jdwdc9j6q0ajlt2zvoos1 ejsuwp @2f,1 6jnvb4ygk3j \
2502jqze0zy8 @18,1 ika8vi2qgxrawlyo3y8 @y,1 c0nx0985hgp1kgk4e9hcpdvwjmc4vjkaiin7k @u,1 3vth678zgjypu00hcp5m318ny2rop0v5ob8vip54i1qn2mnsw0 @q,1 \
it3o11xsgjltg2xolmool3ssr9t0ta48r66zy2am7en4jwmwjsot37tr47r3ckk2bvc4dvlhp3qr0apqhrxkpayopiq0395uwesw74 @j,1 \
6jle6rrtki2edzpcyrh48jyad0ozc14uwesnkkg063191esuyf1boysrtxtd2a0kfnohvxv8ow4e72xb13zfjumr28ngjypr6czcu94ejf8nxfy9kw @f,1 \
3qp263oce90ugpk3jxpmx525hxyohym25hd34bes7lviwm7mii57t1oqd38gs8rqehj0gve0zor5oyvs2z13uemjiqmxx04xt0ocwq6a53542tc0p276xiglc \
en9ybxppttjf9l8rd40zsv98jhn9z2luz1g1canaws1mnblajqiewwj649x3fjqvttf2gxlxpwphcwos2b5oi7q6o7qf6zi4dgyec0qdxroavo5s9bsgbgpcri9 \
10n0nkfl32gk3zm0zk6av8wj97oorg3cczrdccr5uvnzzs0hp9nntfhm74d3dt9cvjl8sjq1z4yiei98ilh7t4ephhxn8tk0ef8d5gon1qryn0ffs7rq5fvan3h2hzwg @i5,6 -3ykvxx @o,1 \
-2uq1dt @4,1 -13s9ht 0 @1sy,8 m7az 117lb4 2ovtxx @4,1 @i5,4 0 @ss,5 tb1v1 @3r,1 @i5,1 0 @i5,2 @1sy,8 19mgsvrawrgj5xjt xzdowe22byizqbk @1sy,2 2dyf2b @10,1 \
@hv,4 @4,2 7v 8w e p @8,4 n 14 1h 2 ciq3d5 @hn,5 8jy385 @24l,3 @sm,5 g4h h5a8 1 2pi95 @1sp,2 cz2ar @l,2 4zap 2bq2y 1 12630j @6,2 9jipp @1w,1 7 21bsr @f,1 \
4 2dixr5 @9,2 16rc7p @ht,2 @hk,b 5 @110,6 j @6,2 gjdgv7 0 1 d @sa,3 @22l,3 @pa,g z @sd,3 3 0 1 e 0 1 3h9fov 0 1 d2417s 0 @rv,4 @259,k v @1f,4 @1o,2 \
3gn7wt 0 1 igbfk @236,2 @ug,4 @l,3 @20,a bg9hir @3b,1 40qx evu4g 8ihqcz @3i,1 1uquh5 0 nbghz 0 cb03f 0 -69vvh 0 o 9 @c,1 1ek3tla i -27cdnboz 4gi44sow r \
8ei6zg3a6q1 exisfbg8gow 19 dy7u24v4uo8v4vqk1suizszehe459 fbmjaull8rvpwbjfsfbt6o71x933z4 j 597mgeo887fmlb 33a15t4n20yhuo s 9e6j6s42lnuth7p75 \
452g549b0cafkosqo 1a -6oe0142xy7gfk7bc2b46zwzy7yygw5oqiml i7mjdrwcvi3n9gkpxowv67cfdars7qsxuj4 t 1lbv9uleg5fp4oepvf2g2gt1 v2soocha4h2msffdtrsig2xs 12 \
-m8vf73ejmq3wpsno9n9c 2weaqaw42bdj6l8z5k4hb 1b 1c560ez6ms8q6n3p7yjqkx3cr9s4lzs5fk5hbo8q8ki 2uihpc77cigz0sevp4255w84zwwu7r1g8niq7fe2p9b 1k \
-15cehujtopgd41qopyz9c @6,1 13 -dll7soyntbuibzd499npy2v4vgp56x4ab90xs 1tuucko2q94d4u70h8dd28fq8lmvk8ztnipuix 1c \
1t49qup29rc755gmxy9c6qiox7nyeh8mpcvikqxa4tr65r9c7fky1iio 2kor8mpvdpgsqvwb4j9mmxvldvy5rl0iwbf1m75kg922gkvn52sebloz 1l \
2puofupz6i93ibn3dqdrr51wuqdsfmgtutkow @6,1 23 -i4sjgmndpjt60ktul05b3m2n1bs3ans1eqrk0 lya46w0wr1gdm2c5qsgcqt8qv7miqzxvu8m6b 1d \
pwosbctu6vf66hrcz93h7p64c4hl8s62kh34grvbtbsiqlyuikele621u7xapno 9uywp8fbf85j4a4qk5h14g2c20yvux3671p8mwqatp446et1vo2efb8eta4r2fy1 1m \
-208vcpwh0t7j9eqjzwodaqzyzvidh17b9kui7ny4u8 a1hp51n5dt9d2fpvokijzub1r2k0dyfyazw8b2f621 24 -23jvpjkh3l6ljzxvadmik57vyt5yowtp8ucr8kb9c0 0 1n \
2v8lluwo6ebnnmdggzlth8wkmbx1vfwa8b5crlx0262o1mk2kjv76bgf4rjstjca2887hvbpkv9hfpeq2qibv0v1yac3r4 \
7ttu80p7e9tvnd0peu83vl1qrhc35d3xpv9eo3rgp3ambpfje3xkeofevl9oppruy08falt08on3fzxyobxhbz6z8nc12z 1w \
-585ollh3rhn19ka66nqzjya97146a6efgyxb3iym195brrz8m7ibatwem32upto7pc3i96amk31avixtuaqk2xkrkmklj4 0 25 \
-2gwqao96agtiicovs5wb35hsri6dwx3nvpd4y690i57lxd78ajwtpwvu07142f8ctwzpbj6vaos029cwokhl2sphn28 0 1x \
-6gypvuy0k4eoy57yyc5x9q80mjf11s073xl78873rqt0qigvwojny9r9avh585xl874jo3cxybdef9gxl6v6146ohanei6o9eszm2 \
85u9irhd0plnf5fo7ohb3ui0i4l4ttz9jhnit72nc96dye0m6k8ar3pf5wnrv4nbq2tg8frcbwovv7fmxt0pfmqml1dclc9iyrw8b 26 \
63l3b2g5nbpj57v8q3ks6mp86vlep7856fo6eoati5j8gw84b8v42nhthqtluulh0ybbcqz2qed6t3xxpj5f8hm3bcvxffagi4agw 0 27 \
-bn5850cvgcgootzh54n45ysaiaqh473oy7o6rxfavlw2lvz4psrpl5nna4ocmx1gqym30o57y4ddfsert1rz95pb10faigoqzgmqhxwynls0 \
m16dc0th0tjzhi2pmr9r8ozqx0qmhjbupkcsdgc13qdx3jndbu0steo9gk594r6rnbead5hdt7aqk10a08ks7uhfrcdok4wwv7sgtgnfoac7 pa1wsn @2b,1 77l9sl2cw13 1uw3jcgqnim8 @18,1 \
fs0abpzyhrtechtsk90qo @11,1 k8quuvjxjqtpvf4ptlcyy7xk4wu33jfys7jd34 @u,1 3s56ca9lijg5zjystbgog7h65vx03pz4ro3xlkraudc @q,1 \
2fv1blgkc3p8mpzd1vrfyte88rw406ckjnfrqtac9gn8s4w7zuaefhki49sl5fxvxrxugaf025gm2krdolwilcg319s1534 @j,1 \
9wv7zoqo8eiyxztw8cmepbx50axx3zz3o7di3bcqlllwepxwufr5rwrecq2on63g28r7zca9zul3nbu3af5i7cpu3w9cjg3sdpayk9x4w @f,1 \
1q0gozhid6h3lsidyn8dju54bb0lng544hyed8noer020h6ypsekdlp71hqii1mkqrfjqyz4xhnzt5qxmf4mzhgr99tdle8km99eh3949ju7ad2ww \
1uv8cuajobds5qbg5zgs7d7jbap8b19a4tbw80bw7c0zl81t8vowq9en8tl5ghanyvzzcf064udksxeu9gpmaobkla3gi1tsfp1ts3skfiu1bc0k3bep \
4ne6pvggibyt2790pu2jj07obbv4hn4ovvqes4guy1lfc76puv8tt3keqqk3r2gkvxueuphqs4dikytldrhgnty86cm6lebrvc8vjb4s0xc6ky0shejdnsao @2dw,8 -n5yoh @4,1 -o1it5 @4,1 \
@1b2,4 -6ikm4r @8,1 -3vk2r bwo3k 1o2bnl @a,1 2sm8al @6,1 @95,2 @9d,2 0 @1b2,5 @9b,e lq5qonppiaqc0a1 @229,3 @9b,2 @1b2,8 h 14 7v 8w @123,4 1d 0 @1n4,3 \
amq9i3 0 @123,4 fc9gh @9,2 jtbsj 0 1 5dl 2dqf4 @229,4 4loip @8w,2 v2obp 0 1 1qgx 7fx28 1 2aks9 @qs,2 7d87v @a2,2 eqfxf @310,2 2gfuxz 0 1 2r78z ilsnk 1 \
@s1,3 qvv bwo3k @229,c @2mv,4 @9,3 @1ky,3 gjdgx7 @1j7,5 @l,4 @9,1 1g @11i,6 2 0 @r4,4 32v8n0 0 1 6tny4 8dvob 1 a @9n,5 @98,b p @9,6 4 0 1 bv4ud7 0 1 \
4o8mk3 0 @22r,5 @r,7 ekncev @2t,1 -hjdwn @ie,1 -8mu03 @3c,1 986c3 0 1egs3 @6,1 22s81 @3f,1 -5eofz @1w0,3 -esuv eli6b i -mgvc8xlt l0weeydc r dv7bzlir7v \
6jsrxnswglc j 1lowpmvd 1eawz6nuo s -1krw3fkjvdp ipuvujnxaneo t 9m9druzd7vz4go6brfb3 psz5xwjq9lh2etjpge3s 12 -4pa1w4ne1aeszcw0 1xciohi4e2sqno8yp 1k \
-kuh7mrhtu1sql3pc 0 13 -48cby4db8dgvllzj6iw20r3tldaud9mo 3rvx4nri8km522xqoufbdv5kko7c95pu1 1l vs7l9b2929p7zzu4h55qz6f4v9y3g1s0 0 23 \
-1j9tm4ufoka94sghz4p9nq63v5dc1ju2o 0 1d -hdduorr91pf67ar5qksfuxd57vveimjb2hmcp 1ljawmurp3fmndihvblcew31r0l7dnqgw92bcm 1m \
-3angkgk682ayuwqk9tw9kaqw121gt4e890yo0 srngbfdujptbor8xnso7g1ivialotv8g4j5ob 24 -636hm87gto6765aq1hs19b303tqshred8yyo \
43y7h274d3ordtluitt67fn9n6no49ls0nb3h 1n -uc4odw8gxe4bnzegx6bm8lyee7hpjnyrg2vjq05c0 ypeppkzp2n6iz6h7pxf9ejiq7ffqxeaj4qexbojldj 1w \
-enwqv5zkgrzsvd5xc5bjx9dtflwb7ers9hah0e3h20 0 25 -f7jn84pg0zl6zxoqm9jnkt7bd9nmn8z97cjmzaguvu 0 1x -loedhp740wzo5sa151biszlqnu45wo91uc7856m6pllr54fqcj4w \
nrkza0082xaf1np0xy2p70xobcf1i3i258banrc38732q79592o5 26 nfetep7syou3zjzvs9r7qicq3ktuznwkd3fi4p449ncqmtvdl91c 0 27 \
-j93plobvcx09thvlelarx0e1wxsbe5kre9n3r7klafwiu92fuu42wpdbbv0 10rys3blnoepxdia1zi74ex4jmn6ugy28hsj8vzo0j71j6b09lm633idtd5b 1pb4c3 @6p,1 5tjrbf yhk05bg9a8 \
@18,1 b3ex6vrhp9zljihhc @14,1 19ds32ul95gylvo401finqyajbzi82kphc @u,1 v7npic28hgb5ebfr8agfvncf8ghpy5wj1lx14w @q,1 \
qfjkavtbfs4124uw2xbnn2rkli0o0eedmaoy5ydr5z4 1zaqxu00o8rv94z32tu83l2t0y194iai6foxvza09ol986lrfr80f 7bof6lcqbt6ivt0d11tpvsrxicrtctz7p4ae8vzxb2eh7zssix1n28 \
@f,1 2ia5pag31i3s5lb11wlb0uksr4i1k51aam5563qly45w2r2apgelqhile2anocn4 3b3g3i4rh95boy206eww5j9q3lloxvif5sveud2gljrsm6s26rmf6zx7g6tkcqyh5kt \
7revgiyqi4vla2ughywtqej0k7xcsa2vo81i7ikcijp10qca5etsu46n5vke9vttxxye9kw @1aq,4 @103,4 -1lcod @wq,1 1td7ll @2r,1 @ia,4 @103,4 c9vl9 @c,1 6jzyf5 @4,1 \
@1aq,4 qobz1 @35,1 @8r,2 @8p,2 4lwfhd @c,1 -1fncf3 @k,1 @30x,a 8hzw6qbyka4rquzx 4x8pdhxl44r6h2kg @103,2 svu37z @e,1 @8d,4",
  "@2mj,6 @a,4 n 14 1p 2 1rf157 @2a2,2 @88,3 1ck1f @1an,2 9uuy47 @zu,a 4 8xs35 @6,2 cvj9 3pyj4 1 6sod7 @8h,2 wmrdp @9,2 6kwel @1k4,2 6kx9j 0 7 na78x @9k,2 \
2nkpj9 0 1 2n2jl7 0 @1js,j gjdgvt 0 1 18 0 @9,4 @h1,h 11 @j1,6 @18h,3 d @9,2 188lbx @iy,2 31zayv @h1,2 3 @j4,3 @r,3 @2lp,p s 1 gjdgxl 1 1 5ighn7 1 d @6,2 \
z0sit z0six @ah,5 @f,5 2 @6,3 @13,d 1b5et9 ntc74 -vovi9 @41,1 5gc90b 0 9lf33 @6o,1 d32gp @6,1 1inat @4f,1 -2aigr @4n,1 q 9 @c,1 1ysnzp0 i -18oc80qj \
1gfwfruo r 88ml78603ujp wiua6s36hog0 10 45kkgb 0 19 j01xuf70v0odooytxzt7jxsegb5kd 1257qeoyhoc858wj2fln2kjeunexrls j tmfe676ow5ynf djutynyq2fub4 s \
68khhwvnle56hfmmnd 2supplp1378w8m20ow 11 -dul4hwo7wu9d 0 1a -8p55a53mhis9ml5zer46t3ceob6nd9g73hbr tkkdfpvbheke6d081bbn6t5tvghwzmzo0l4w t \
2w2wqzzhue6idc8hbnmb43 3is61rep7uzdqbz27tt44vk 12 -69l5i9q41yacl3ln7i6r81j 1yfncz860d7nmmnh8ck6apj4 1b 1agtoopiirzz8ezx3fjezo0qzex4nodr86s3pkl72g9 \
3q8mg7oa1665msn3vweklq0n09yy0c9rx4dxokphe28 1k -nxocv6din3ph7cit4w0 1pimwzi5ern3zlgzwpqj 13 -7a5b9rlg2daqbjwsaobiuzb842ad0txb59d \
159mabcb1scwdc6aujc44hjk0x42hlf1jhyi 1c lqjwlvq1o1f00kf8sj424idevtm17cvcvfzxq2e9j6t4wvznqddvk t1fuivjfvpl2xj33lpuhqzyh89hvrz01vkhfq0ydfe7e4j35xbcnr 1l \
va0rxjkv5xmy9kb9ogi8ouui1dlfa7s3k rieuvk7d6wlkw478cw2qzp1cm2pnqa10zz 23 -ipxkn2ne7mg0r1aecsmumxx7aphh1tkq134 kmt55o5iw6g6o35f9o228rs0gk18spirqz9 1d \
240cfwvnwpj6mur4opea5wrdhd8c8a2x85mm067nsmpaxzieyizxx0gx1f7rbpznpkc 1inyqv8xt0scs1i41oz36rsdvok0q5jkxzi5aggnpumzvs0ddxbck2x460jbvmuch1m5 1m \
-h58of7kk5kuhsu3l9k5n77eomb6h4in7zlzvtq5pvsp1mtxc0 2nt3p8smaizz0gwhkkf1cbahlgmrfqamifydouc6lzj6iflexp 24 \
-nc0mezp889uh53ffx82bum6ssnbmlb3oqp88yengt9flckhz4 0 1n \
4aqhsgwrvos35bo78axyvv2o1sawygnpsm60a0uzqjtyapxpqsylfih26ro4buzwrkrk3axq9eva5t2o4lkvvvrp1af7ghj90hi96o0 \
abh03l06byjwl4o71cqndm8h3gdqgabzmtdur9niml9yfve9b74tz3zo87bnpy6kjn4b47f0whspisig5arbt7tfux5vk5xr3vumj9d 1w \
-7dh6jaxng08yuhdik63nqdsvfl8xkoj2iz9s0kzpmb4slvdk3akapakwf58xvolcnmtvtpz6hhmjoc0hv0s4lv2b50vms1p9uqovfgg 0 25 \
-40cijdet3pplrd4puw8cscpmrtfkj2imzh1ad2eljl1r9pa060oehez1bqej7ho43qbgy7lvro3dx1b256jv5sno8a2q35022pkw 0 1x \
-61bmxr1navbdlhb68k44b47tzsyti768crn1i87dfcfv3hwqax8qyctn1q7bwtlm5gxyikkqawg1461snm93l228mg6zdo1v2rcxiix19x28x1 \
7slh5p4f75ij9wtuz7t94wykif7m0etg6ehgyiosipfkhh6rmnj6gwf5tizz0fyykbeakf7rplrm3fneszhgmzh9a8a3jqggd9cx8y4r8s42to 26 \
hwv6tq0vu7le8azmr9iunugovk58lftdz1s2ssnu6bbs6670uupuqyk56wq4e2mv9j2wsnb7ebegegwbwbx4kervzvx4wly3l4br2atsnxzeo \
ndsfh3d9lgjltqhkxnfreqvpj9mu18gcj7gevk2dk4apgfkavyljep9hgkzx1bwvoy6vp9nb4tauaay8eygdwyfruouan7dd3s2rque9qcc8h 27 \
-2ezwkmt03uv3qlj202hn8tkf6z6ivw95tpledslcevi3othi6oy130kpehqtj8aw62tv2ti1q3dtifcjgumk313tbq8d94t6jkf8qi91zlnvtkhki3uo \
4qtmah9dv2i5e2z22p5u9ygd2yn3w9ozym5rwkaikcjc7rh8a8ptm53fa93plt1a3g0hrquflyn72qsf58hx44gdxspjk74glcs8a772lrxxmumfbvop hp5zx9 @29,1 63j9vss84p4n \
1t1okdk6czcw0 @18,1 6x0q5fsgwsk6ppkjhgcg @y,1 89alfkia0zmf3m7n22pnpyfzqhp0k15rvym8 @u,1 1mc049nbffjdy2fafm2sjiq7hc6411nm1yrufx6arrmy39nl6o0 @q,1 \
3qjmhfuqewm4x514t0irk76hp7vwagrp1dxdq3ml8l0z4mx2xv6t4d050sj7a18zq4ho59jspt464fsjzwqu9nz6z9ha9h5d1kzmfshs \
1y5dafa3ssdmth7gqsyba88n4lswi3pd1lmd8mo74ocw4daownvsm83sgdqzr3zqn2ukn3sxxefwiuwup8vd5qvbbk2ivxm43bc8b8j6t710pf \
1yk1mhg20ojc22d0vnia8or3fybh0ikyzuqwdt3b8jao382kq424vy90wtlks0jfjdphipu77400uwr0kvj0dlab8crv9ja6hz02nfqrcqmo91kdkw \
1pop1s8e07wjy32nqz33xlfwq2iceni0zi032rbspcizesx7zp5bozu8ipac8vhgn8s6f0ozmxidjzo9gw2gyhlx17d82aklzpm6zoljxv395923jafx1 \
4xniulo635gc74ach6f13hbv1iaxez7gdsmgtzcwdzdzjnbnjzdlydh51qltz09m7prcv9c1e4c3k4ijmlcfe1wv8sdd1qvz9xrb2e8ctuo73ova2lfn1jdhc \
2wr1la1f4bl6cea53qr9xixp8zyye81kjftfkv72xl7uvfu555f9ojs886yyjedbjia7hwt5euvg1sei5arn69pv8huj6whmf3sw62lijlx09exbsqbmsfqtr1h \
77kduivk9ruc9lbpocofxrkv3mz2ls46taa0ae5osn8n7oo1ssozvur5sqreu7mtcq3g2xma6j9ksuenie5r84l9e51bzq5j7bcrd3oxsj3vs13j0x9lc3gfl7ejvuo @a5,6 @s3,2 -1t4lnb 0 \
7vbhf 0 @a5,6 @s3,2 -jbd5p @g,1 1kkfcp @8l,1 @1kv,6 @a5,4 1rulg3 @a5,5 @is,8 o0fg5mpky99q62n @is,3 r7zvh ilsnk @9v,4 @3b2,6 @1ag,4 n 14 35 2 cdwgdb @9q,4 \
3 13xmf @18t,3 @is,2 j4dayh @c,2 1f @6,1 6 291sd @a8,5 1ohov @i,2 apnzb @ip,2 1madp @6,2 ysxb7 @f,2 kcx97 @ae,2 14pvd7 @268,2 ujhgl 0 4 h8fo5 @ah,2 2e65od \
@1m7,2 @16,3 @3b2,f @9,3 3 0 @1jj,4 3 @3aq,2 e4bx1y @f,2 6p1io 19sq85 1 c @9,2 @i,3 a @c,2 @2ey,1k @3,c e 1 gjdgxv @18w,7 9 0 @28w,4 56 0 1 gjdgny 0 1 14 \
0 1 q 0 @2i7,4 @1cq,c @18b,1n b 2 gjdgxr @17n,4 2psvy1 0 1 dtkkxj 0 1 t @i,3 1u5hvr 1 5 @i,2 1 5ighn9 @u,4 @r,3 @29,15 mo1jlt @82,1 mq5x @87,1 1opugn 0 \
1ugf6d @6,1 3ja07 @6,1 7cqed @4,1 -14uej @8w,1 q 9 8fl8b7 1e4ffx0 i -f9goq68z uxuf5pc0 r 6sk17jkkqc4p bigz7bjamtc0 10 -xxek3jfk7 0 19 \
7vb5cxygagdecv84drlkk9ijzr59r 902nqfz658n7ig2yv2ezbmnushaby8 j 115yo46z6nxryd lxg7h7hm7aau8 s jmrnho2rte6fqctxj 85resw2eni27ihvcw 11 -c072ekhxvw0k350n \
14st20gc19ib1khcsg 1a -1ohlyil4mrvtupwc55iu6pf6jjnj2glv5f6r 4s9nnos82gxvhl8n9kzq3mxuhj1jit7x3jls t 70gfggt24u9ztsx28jthoqh1 822c3r7tzuxgfet381fw6wcao 12 \
-njbywt2l5i1hzh1t7s1b80x1 41161vlwzxgq7pejm0py3g65c 1b 3c1n335yuz0g8fbu4u0qim6c0uhdpyqk2m4ocyws7fr 735fffbxk97it6vnlwoqi024n8kx39nh8745n78v1yw 1k \
-14a5sp9ozd45r4sj5b6rk 2pftmlzxy75qxtypcufkl 13 -566y3sz7yn3ucan8l206nskqzkgryt2yk4fua 1krm7ldugyn40y324ckgxjobnet3gg242xm1rh 1c \
upbgewpcku7dzxwos70hr2o35vmw2bubaibl884i8w317tih8vkro00 1bxq87dz49mz7bi5r6x5leu2kea230dxnt9umqqhix4d6xehhaxrwm61 1l 6tf88ecuit5c3l85i39f7sc6l6oqezqmt8u8 \
bcq1iodalbtlsf0f9pozic2bvrf3aetm6q0cp 23 -93oa8c0u3t3p0rpiu8irnohgwope6o4l34sg0 0 1d -4t04rgtjyea04jqmzea9xlnxjugqaklbz68lfqhrs2fl576z95ni3d85hau0ok6lrf61 \
2edbhknw7114g1911kx8d7jtwlu9a34ddqy8q9mlq88mv3k8d5s6r8rknrds8ra4qtc15 1m -3qsvrzzrh7r5ydqvrj885tepkor3qni4lhsjsgl44p40yqvd0w \
kgex539vv8y2ss211a2w9mwa88j7geuegaeaqz3wbll9fujlmh 24 -2h5ga97vah2qjquczt5iqmxteyfd95ajt9qqei3nc3lqv3m6yo 0 1n \
2jy7t89bfk10efmbha41yzl3uco8wh0jaig37mdvhrklq0giher7v5qclhhy9xb8kpcs72pw45zkcu8fw550exfzs1tex7jxfiy7kzk \
6v2ewv3h5xfk0g2uertcrz62diyvtj2qglz47u1gvim88oncttmulmuc38iz7f4m5en1gl5mq7emyrmf1y5rej3c0eb4301vbzhzbxx 1w \
-5eerr59vxm8whvkyqagfso7i8myx2ang34upkv95z2p9qmdpmkzdcayfd2huzsm2wblpty555vjdzaeu2mz02ea0tfz8t8s6k3sc8w \
7ywzwcvwpgrcse0zbck5jpqsb2abejtvw2al5m410lmbw5eckp4gyewwmc83q1b5zb70j9gzomjbkmscu4twzgd5ths03hh9odcr3f 25 \
-oy8qv63kfk8b0d9722p529jx8uhzi4zweyemcyvhrcd55ve253qopc3os32rzv0bfa62cctzdcyswqb6ipxedm2v97ayws8j08w \
2acsyyd5pz56o5cy4x9s9bq0sibmlucwtjbpem0hmi7eqw7s9xvm77m412ubqh1jdsvohj1vkqgvnl7h0ndx4ud404rpd00mfztzrzb 1x \
-4nav5gbkpveu29ng2d5i73du906z5lrs94e9fazcfqovcyi0h2ih0bexw960rivs6yrr5iwoxhi4npmlqs6j4o5z4s7icwhfj0zylxp48r1mpk \
5zsqrr9eoqb31hz3mek60oqidtnd7nveolcwnv32qhnt1exn63c6yshwp33oub5nb2vrawxdy3sc9qjqhpicg27k8m21t3soef4q9t1p9k0j6z 26 \
4eadry2jgoo6y2ir3compqvzim5yepjvd83k0rab4hvaghp2qi955i1srg9ejrgydf2ryf0gx8swjl4khsginnlcyorfsv8mkhh4w7j39tzq5c 0 27 \
-ry7z5rxfbgptyu0izxw22ui9vpz4s7fppgnseugywynfmu17s6iqyis9ym4mr5wgh9h27ocg2qbu0fiecyo3jc4o6s4495a5n3ugni0wp90hseffidc \
1ifs2ojup8qw1edpj7p2q4kcben9yued36qsx4ta528hqsqhn81r95zhdprk4ngkbo91fo1y87pntgw195xn7hu1j9n8y3kyqr9q8bd1zpvwvahkds81 cj3uz9 @ak,1 4xmjokl2an0n \
1a1vwta56j9c0 @18,1 fjo8udfmbplcdmce2bz0g @11,1 30ttqeusvhx2j2v1ezbj2g6v6klr43g3lt76yo @u,1 90zhqnc4284zwulzdv9dzgd7afxokcy38yw9qfilujaybbo9q0w @q,1 \
27jtjc3x0xxf4rl1v3b8g93gnngwlwcrkglycoptqon441broojvnkfj2apoilr0gm0ssoqub42z19ps76yqzzs27zw2eizmthudsi68 @j,1 \
7g5nlr2e0y12deps4cet0297j06mfki8scsf7i4r96uqi5zaai3el5b9s0nsp7yzbs324efh3gb9bg8us2al4srzctlo7sysublzup7l50if4mh91c \
sqbteyh7bm6wql8h528fseqi0qa9e1kwok59hjgco6hd55zb98xdu5q68ljmgdqq5srr9p12c2jkjwwnu4r8yeut639pzw2c4e4udzw1unucij9r9w8j \
29z5w1k9goza293ykc2qeyr0icq5cnzishdmfheqd4ieku7fbeq09xcft7jfkpqjaeqpwaw315ny3plle6eqsul8zzy7fb2eqobg9p20xklkc76ohvglwy7wg \
rjw8vqeywi97tyfv1dmgr6ledymfig9n6ff2uino8ky5nqiiefuf77504t57sy83ekdnvbobyal5dr7ii2hso14nx8sobhr8kw9u4cfsc6krn1a38lst6d94tz \
1wxkxijrd63bvgaam3z6ipaqjm6kbll7enw4w8qvpeo2p6qdcrvxpxvxxt73l0v4n5n35o0h52bv3wnra47mrkges7fu3qaw73h69eukvglq0uyczlewgs255or3uo0 @x9,4 -c8lpl evu4g -6n1hq1 \
@2z,1 -hqryr @q,1 13z6tt @x9,5 @3b5,4 gen8b @ca,1 1c64ld @3h,1 @28b,8 @ej,2 @eh,e m84dif92vwbhyu3 @eh,5 @e7,4 @om,4 15 2s @16u,4 h 14 2h 0 1 @og,2 gpa3t \
@165,2 @e8,2 4 31nyz @19,1 2 6z2qx @dk,2 koj @dt,2 @ee,3 2fln5 @e2,2 ouljj @e8,2 1kzkh @6,2 t1vd @282,2 dk0gd @9,2 dk0gj 0 b a92b1 @eq,2 2a0i0h @2lm,4 1 \
klr @eh,3 @ee,a 9 @1y6,c 5 0 @162,4 2 @wr,2 8dvo8 0 1 o @o,2 @3bh,t j @2z0,2 i @i,d @2zx,5 @303,3 @30c,3 7 @6,2 m 0 1 6ti8xz @9,2 4uxlxh @9,2 1d @6,2 h 0 \
@31o,4 @3pp,4 @3oy,c @30r,j b @2xi,f 7 0 1 n 0 1 d5sysm 0 1 3dki2k 0 @fn,4 9 @4i,5 @220,q 2bkdix @65,1 -28u97p @64,1 -y72g3 0 wfrvx 0 11ezx @6j,1 12c3l \
@7c,1 -5bcv9 @10l,3 @c,1 duaj04 i -3naqfvv 3uexa14 r 5k37u171fpr 19s639kymby8 j 1ahvky13 lhd5nx7q s -nj6hxdl1p27 1f5rmhzitgoow t 9fs73ulb227n06sggh \
p2l2o7oaln7xpx5szk 12 -89pas6o41y7f4 23ssli2wniltkj 1k -2256hm8gksmuzm 6bedsi8pyjtgpl 13 -15cuiavdi2v2m69l9z8w0a36jsao nd380k67t517ieg236a3vkpd90on 1l \
1hvguem6ux5hcqs0oj444xgxjrev4 74zzg65wdwjdamewmyx36nbr1r7j1 23 -30ofplqgayv20mfck11767wcl8xds 0 1d -35pcvptaixi148n82eb6tfso6v7t3ai8e \
bcnj0eu1ywpgnfvg48bifntan8ceqoiid 1m -1glchnu4yoberndtvhqtcxpnufcvbqcqw 0 24 -logmlaz0jx24hw5yxpczfz2mzdbjjxmo 0 1n -cspxzoobq4uywrksymjj3jsw5gs4hxlos5tg \
b91e1ggsdhy424xpmmxlatn9xf3b2hzbog8gv 1w -95s6yotucev6w2yyzo1yv1neju42slnw1rutp mi2s2wxkqzw849vf99v6lnajuu6m4zyncwgxq 25 \
-o48vfvttwqctn7nz8rt3ucrby8p7mg1rfruea 1k96y7abxvhqkaook56nyi48dn3gjchwme96cb 1x -g7i5ecamiirc4qz1ye7tmj37ldnhpvt24qr4sc6wm12j44cu \
gprqh23saojz9ld9t1t5coltbdndggssjmflz6tmxjniuuzj 26 gwky38h24ur6m5nd4gbn9cnjtfuatyofrx2ydlgsy6smr2w0 0 27 \
-a08jjuqy4zs286nxpxq0s38szfidphg5iup2m6t25126mr74uuxhndk iaorqekdvar3xk3oos7t6ga88a67uoxmezo8pbr2n9dgls9g8dgz7xr 3gkmr1 @23,1 25c45zpz cptowntm7bi8 @15,1 \
1dce978jff1dc74 @11,1 2n8pklwyppxeki1yiknocl0rir14hs @x,1 aqe2zdrb514kqlnrmfwu51zh7bntcwwc8w @q,1 9dx376er0apgtn775tpvaq68afx5dbre1qw77k @j,1 \
26cuonamydn1893945qt9im795ftzmhsgkr55fzs2ge5fawiyo @f,1 16bzmv7etfbrnpigu10kve2o7e5toduum9gkibyfdtkfxh6242qbu1uwghds \
85pxlnub5x818zhik80w0jfmz00eiksrjv5lmiy1x5cnqu7tcfhnkps4xtcpx6v jb20k5clc7vkafyitnd32w9hfsi4n8slfcf0u6sut4x5h5kj11ku1prug4yihs5sw00 @2bb,6 72ex3x @2f,1 \
-1yv1h 0 3ffxff @1zi,3 0 @2bb,3 9cka5x 0 4467d5 0 3l21dl @qg,5 @2wl,2 @1ij,4 @2wl,e g68bzkngkemwux6t @4,1 @2wl,4 @bp,4 @2ka,8z @35k,cd 97 0 @x9,4 kx 0 b p \
20 @2wl,4 4q7zc9 @b8,2 1f 0 4 qh9ll @9,2 4i1e7 @wi,2 5wqy1 @x9,5 2xuqn @c5,2 cg5rl @l,2 37az9 @6,2 y9ut @i,2 gnavx @6,2 8bnah @c,1 b 2bfwnf @6,2 afhj5 \
@1cq,4 1 5wqv9 @x9,d a @1tx,9 3 0 @kp,4 bp 0 1 gjdgkq 0 @xf,4 @t3,9 @7w,b 17 @8n,a @b2,5 5 0 @dk,4 v @9,2 5wa6s1 @6,2 2dejn7 0 1 x @9,2 b 0 @a2,7 @13,7 \
@9z,g c @2wo,a @1nv,2 t @c,2 5ighmj @1nv,2 @485,4 @27b,j 6659mb @4n,1 -gjyt3 @73,1 -eagzb @4u,1 e2vqf 0 3mjwf @8,1 1gd29 0 -8r2kz 0 k 9 @c,1 8hl69q i \
-1164qt43 11q63v7k r 4opc8pait1 1eje5f5fta8 j 518nmhff 2wot2lvz4 s -cm8bdfqkj4v 2pe0lpcuot7r4 t 2bwzjyft75qu4k3xp0r 61ev7zfhrmnkkcgqseb 12 \
-1avc8n9bc1ev1mo pyu3h8rwuodlwgz 1k -8xskb3pjqdd962o 0 13 -oblxv16wnoy5pvy2uoxg958cvsw00 kzlodh84rnzpl2cjpja6w34l0noippd 1l \
3ahw1qdh5dbyvwp6u6ds2zliydibk00 0 23 -8p6pjhdl8dtlv7gngcz99trrt4828lc 0 1d -1pprfa0xdqjo6dvp43grtu0cjvqq5jekkklb 4kjl9uy5secsmdmgpd0zm3iqydha1op1wdc3 1m \
-8o8vfm9m7ss5utvejrg0dif21u2rbiylreo 1iuj3abdxgs9jgjhkgcbvd68zghrck8cmsg1 24 -5px7qulrdr4m5wn6jarjq46or2ogp8n400 0 1n \
-7nfr1e76v13aanpnd24jgqudn0emgof5icqdj40 7xh082skc1q8d9fsa923yjdafn4uhiwyfegstf3n 1w -hem760teyo00a2hb3an4odarink6xg5bz9t068xo \
13nd14dyto8n5ub6xf9ajsoug67o8fmks50c033i7 25 -i29hc8ukrhljm91shb89e25b21asxynewaqcsn4f 0 1x -cetbbjdg84blvz9e2znyo1fzku6thcu085r1cdu5o9uwnu4tyr \
dh70wbxc3j7zho1vldlje7kh39o14mzfsq4dsl1zf5z9z8wd5n 26 dq4cz5ucg2au6gs3iht0gtuzdk52cd1qc02r833pf62jfwwzk0 0 27 \
-1jgh71bau8qsbauq6k3wezdunztee1re5l5qt6wlllxysjj89fbb7uz3oo 2zaj64oebogi3m5lqs46yg2qffxkejhokxja12pux39gbcvc5m5otr21bv 48sl4v @1z,1 4plguv5 s2rv0f0s9og \
@18,1 5xqyluwum5r1h81s @14,1 5nxcawuqq8sxv0xpzmgzhp260eclttkw @x,1 9n4a075ytpvhvhs6tja0kvvoe7blxmpno30n4 @q,1 7k4jb68w19nbcwvxlpib77wjdnt79xcu6dm0i32tc \
@j,1 1o8vvi6l8kl714f8k0koac98jz68kxi2zojojyxennpzndqmcy68 @f,1 73zpnzks4ol2xsxpymqp7tea9fksq5bji0op60uba9llim4xerrlz0crtyktts \
4xkxvmg4694pdwuu20c2ga15stl32dwiy8g3ythelq4w6kv55k62z2h81yt60dg0v bbkusryvfumnrp67csafvohfq93zzfpdljtd1e197m77y4rroc37veoq680ja7vdwdp1c @mv,4 @4xc,4 4mwuj \
@2r,1 1jkuwb @2ed,5 @3sf,4 56wpzp 0 7x4t 8dep @ai,2 2cjd 0 2be5cj @vu,3 c5i9 0 2lextr @q,1 -dmfjhf @k,1 -9k7y7b 0 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 \
yanqxw8ilmahq7 1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs 1wyp0e1scw1zie5 113fl4a8v42xssg v7gc7v6kn0i3kh @7,1 v6plr7 @o1,3 kx 0"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0600Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0600Rows : Rows :=
  SourceModel.build half0600Geometry HalfCapacityData.lines
def half0600 : Input :=
  mkInput 200 0 .bound
    (10923936336574368687105639744401832044851243 / 49999999750000000300000000000000000000000000)
    half0600Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0601Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0601Rows : Rows :=
  SourceModel.build half0601Geometry HalfCapacityData.lines
def half0601 : Input :=
  mkInput 200 1 .bound
    (402412591862637714889175536660165765235891196354113568426825768745928524620524591 /
      2721874019797613908320899398004699898228918091219377699750000000000000000000000000)
    half0601Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0602Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0602Rows : Rows :=
  SourceModel.build half0602Geometry HalfCapacityData.lines
def half0602 : Input :=
  mkInput 200 2 .bound
    (202981106704661967439141225532784885677403036723727294157426670326894813 / 1360936996289436901444238398691698933545305750625000000000000000000000000)
    half0602Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0603Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0603Rows : Rows :=
  SourceModel.build half0603Geometry HalfCapacityData.lines
def half0603 : Input :=
  mkInput 201 0 .bound
    (112831600971568846278517573993559247065010185324880209 / 500000000999999995499999991000000000000000000000000000)
    half0603Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0604Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0604Rows : Rows :=
  SourceModel.build half0604Geometry HalfCapacityData.lines
def half0604 : Input :=
  mkInput 201 1 .bound
    (3144646126469759289523621240302581719007842759089965395632762730748419 / 22709250417749703757686760019342663725221995000000000000000000000000000)
    half0604Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0605Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0605Rows : Rows :=
  SourceModel.build half0605Geometry HalfCapacityData.lines
def half0605 : Input :=
  mkInput 201 2 .bound
    (16149507524369922627498362179922200214032025197062748969498359334696511589006922287359 /
      113546250612647247084923153381892763633474675420029292566598500000000000000000000000000)
    half0605Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0606Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0606Rows : Rows :=
  SourceModel.build half0606Geometry HalfCapacityData.lines
def half0606 : Input :=
  mkInput 202 0 .bound
    (27609203158074459128430223576420288281406243 / 124999999125000001500000000000000000000000000)
    half0606Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0607Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0607Rows : Rows :=
  SourceModel.build half0607Geometry HalfCapacityData.lines
def half0607 : Input :=
  mkInput 202 1 .bound
    (408373597713171434668259713212044162231477856729676777703442003063814055558145331 /
      2721874066069472500736494212148013465224525979545170763125000000000000000000000000)
    half0607Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0608Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0608Rows : Rows :=
  SourceModel.build half0608Geometry HalfCapacityData.lines
def half0608 : Input :=
  mkInput 202 2 .bound
    (1996054156665193231983083538937448570327764210043194911387515321027956427 / 13609369990113109076324822325213949000771834503750000000000000000000000000)
    half0608Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0609Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0609Rows : Rows :=
  SourceModel.build half0609Geometry HalfCapacityData.lines
def half0609 : Input :=
  mkInput 203 0 .bound
    (27190899429572317398679131900563815742949387 / 124999999375000000750000000000000000000000000)
    half0609Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0610Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0610Rows : Rows :=
  SourceModel.build half0610Geometry HalfCapacityData.lines
def half0610 : Input :=
  mkInput 203 1 .bound
    (33766958427805954508986725195811428210404348110926576206785050549332372416695487 /
      226822831127146321236363348097005023783902202634643290937500000000000000000000000)
    half0610Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0611Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0611Rows : Rows :=
  SourceModel.build half0611Geometry HalfCapacityData.lines
def half0611 : Input :=
  mkInput 203 2 .bound
    (848665978436918365029728139526201624941076884860427160752733728268840492277515249 /
      5885133027548890704082164878311577885032702094139531405000000000000000000000000000)
    half0611Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0612Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0612Rows : Rows :=
  SourceModel.build half0612Geometry HalfCapacityData.lines
def half0612 : Input :=
  mkInput 204 0 .bound
    (22616601721651679285957594096035071477088519 / 99999999899999999400000000000000000000000000)
    half0612Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0613Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0613Rows : Rows :=
  SourceModel.build half0613Geometry HalfCapacityData.lines
def half0613 : Input :=
  mkInput 204 1 .bound
    (16149507524369922627498362179922200214032025197062748969498359334696511589006922287359 /
      113546250612647247084923153381892763633474675420029292566598500000000000000000000000000)
    half0613Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0614Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0614Rows : Rows :=
  SourceModel.build half0614Geometry HalfCapacityData.lines
def half0614 : Input :=
  mkInput 204 2 .bound
    (3144646126469759289523621240302581719007842759089965395632762730748419 / 22709250417749703757686760019342663725221995000000000000000000000000000)
    half0614Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0615Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0615Rows : Rows :=
  SourceModel.build half0615Geometry HalfCapacityData.lines
def half0615 : Input :=
  mkInput 205 0 .bound
    (3444586091916369335451679971960409163823520159998569 / 15624999859375000406249999625000000000000000000000000)
    half0615Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0600, half0600Geometry⟩,
  ⟨half0601, half0601Geometry⟩,
  ⟨half0602, half0602Geometry⟩,
  ⟨half0603, half0603Geometry⟩,
  ⟨half0604, half0604Geometry⟩,
  ⟨half0605, half0605Geometry⟩,
  ⟨half0606, half0606Geometry⟩,
  ⟨half0607, half0607Geometry⟩,
  ⟨half0608, half0608Geometry⟩,
  ⟨half0609, half0609Geometry⟩,
  ⟨half0610, half0610Geometry⟩,
  ⟨half0611, half0611Geometry⟩,
  ⟨half0612, half0612Geometry⟩,
  ⟨half0613, half0613Geometry⟩,
  ⟨half0614, half0614Geometry⟩,
  ⟨half0615, half0615Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0600_accepted : GramData.Row.Accepts ⟨half0600, half0600Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0600_check : half0600.check = true := half0600_accepted.1
theorem half0600_source_check : SourceModel.check half0600Geometry HalfCapacityData.lines half0600Rows = true := half0600_accepted.2.1
theorem half0600_box_check : SourceModel.checkBox half0600Geometry half0600 = true := half0600_accepted.2.2.1
theorem half0600_geometry_check : SourceModel.checkGeometry half0600Geometry = true := half0600_accepted.2.2.2.1
theorem half0600_role_check : RoleBinding.checkInput PartitionData.boxes half0600 = true := half0600_accepted.2.2.2.2
theorem half0600_source_rows : half0600Rows = SourceModel.build half0600Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0600_source_check

private theorem half0601_accepted : GramData.Row.Accepts ⟨half0601, half0601Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0601_check : half0601.check = true := half0601_accepted.1
theorem half0601_source_check : SourceModel.check half0601Geometry HalfCapacityData.lines half0601Rows = true := half0601_accepted.2.1
theorem half0601_box_check : SourceModel.checkBox half0601Geometry half0601 = true := half0601_accepted.2.2.1
theorem half0601_geometry_check : SourceModel.checkGeometry half0601Geometry = true := half0601_accepted.2.2.2.1
theorem half0601_role_check : RoleBinding.checkInput PartitionData.boxes half0601 = true := half0601_accepted.2.2.2.2
theorem half0601_source_rows : half0601Rows = SourceModel.build half0601Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0601_source_check

private theorem half0602_accepted : GramData.Row.Accepts ⟨half0602, half0602Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0602_check : half0602.check = true := half0602_accepted.1
theorem half0602_source_check : SourceModel.check half0602Geometry HalfCapacityData.lines half0602Rows = true := half0602_accepted.2.1
theorem half0602_box_check : SourceModel.checkBox half0602Geometry half0602 = true := half0602_accepted.2.2.1
theorem half0602_geometry_check : SourceModel.checkGeometry half0602Geometry = true := half0602_accepted.2.2.2.1
theorem half0602_role_check : RoleBinding.checkInput PartitionData.boxes half0602 = true := half0602_accepted.2.2.2.2
theorem half0602_source_rows : half0602Rows = SourceModel.build half0602Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0602_source_check

private theorem half0603_accepted : GramData.Row.Accepts ⟨half0603, half0603Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0603_check : half0603.check = true := half0603_accepted.1
theorem half0603_source_check : SourceModel.check half0603Geometry HalfCapacityData.lines half0603Rows = true := half0603_accepted.2.1
theorem half0603_box_check : SourceModel.checkBox half0603Geometry half0603 = true := half0603_accepted.2.2.1
theorem half0603_geometry_check : SourceModel.checkGeometry half0603Geometry = true := half0603_accepted.2.2.2.1
theorem half0603_role_check : RoleBinding.checkInput PartitionData.boxes half0603 = true := half0603_accepted.2.2.2.2
theorem half0603_source_rows : half0603Rows = SourceModel.build half0603Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0603_source_check

private theorem half0604_accepted : GramData.Row.Accepts ⟨half0604, half0604Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0604_check : half0604.check = true := half0604_accepted.1
theorem half0604_source_check : SourceModel.check half0604Geometry HalfCapacityData.lines half0604Rows = true := half0604_accepted.2.1
theorem half0604_box_check : SourceModel.checkBox half0604Geometry half0604 = true := half0604_accepted.2.2.1
theorem half0604_geometry_check : SourceModel.checkGeometry half0604Geometry = true := half0604_accepted.2.2.2.1
theorem half0604_role_check : RoleBinding.checkInput PartitionData.boxes half0604 = true := half0604_accepted.2.2.2.2
theorem half0604_source_rows : half0604Rows = SourceModel.build half0604Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0604_source_check

private theorem half0605_accepted : GramData.Row.Accepts ⟨half0605, half0605Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0605_check : half0605.check = true := half0605_accepted.1
theorem half0605_source_check : SourceModel.check half0605Geometry HalfCapacityData.lines half0605Rows = true := half0605_accepted.2.1
theorem half0605_box_check : SourceModel.checkBox half0605Geometry half0605 = true := half0605_accepted.2.2.1
theorem half0605_geometry_check : SourceModel.checkGeometry half0605Geometry = true := half0605_accepted.2.2.2.1
theorem half0605_role_check : RoleBinding.checkInput PartitionData.boxes half0605 = true := half0605_accepted.2.2.2.2
theorem half0605_source_rows : half0605Rows = SourceModel.build half0605Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0605_source_check

private theorem half0606_accepted : GramData.Row.Accepts ⟨half0606, half0606Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0606_check : half0606.check = true := half0606_accepted.1
theorem half0606_source_check : SourceModel.check half0606Geometry HalfCapacityData.lines half0606Rows = true := half0606_accepted.2.1
theorem half0606_box_check : SourceModel.checkBox half0606Geometry half0606 = true := half0606_accepted.2.2.1
theorem half0606_geometry_check : SourceModel.checkGeometry half0606Geometry = true := half0606_accepted.2.2.2.1
theorem half0606_role_check : RoleBinding.checkInput PartitionData.boxes half0606 = true := half0606_accepted.2.2.2.2
theorem half0606_source_rows : half0606Rows = SourceModel.build half0606Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0606_source_check

private theorem half0607_accepted : GramData.Row.Accepts ⟨half0607, half0607Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0607_check : half0607.check = true := half0607_accepted.1
theorem half0607_source_check : SourceModel.check half0607Geometry HalfCapacityData.lines half0607Rows = true := half0607_accepted.2.1
theorem half0607_box_check : SourceModel.checkBox half0607Geometry half0607 = true := half0607_accepted.2.2.1
theorem half0607_geometry_check : SourceModel.checkGeometry half0607Geometry = true := half0607_accepted.2.2.2.1
theorem half0607_role_check : RoleBinding.checkInput PartitionData.boxes half0607 = true := half0607_accepted.2.2.2.2
theorem half0607_source_rows : half0607Rows = SourceModel.build half0607Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0607_source_check

private theorem half0608_accepted : GramData.Row.Accepts ⟨half0608, half0608Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0608_check : half0608.check = true := half0608_accepted.1
theorem half0608_source_check : SourceModel.check half0608Geometry HalfCapacityData.lines half0608Rows = true := half0608_accepted.2.1
theorem half0608_box_check : SourceModel.checkBox half0608Geometry half0608 = true := half0608_accepted.2.2.1
theorem half0608_geometry_check : SourceModel.checkGeometry half0608Geometry = true := half0608_accepted.2.2.2.1
theorem half0608_role_check : RoleBinding.checkInput PartitionData.boxes half0608 = true := half0608_accepted.2.2.2.2
theorem half0608_source_rows : half0608Rows = SourceModel.build half0608Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0608_source_check

private theorem half0609_accepted : GramData.Row.Accepts ⟨half0609, half0609Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0609_check : half0609.check = true := half0609_accepted.1
theorem half0609_source_check : SourceModel.check half0609Geometry HalfCapacityData.lines half0609Rows = true := half0609_accepted.2.1
theorem half0609_box_check : SourceModel.checkBox half0609Geometry half0609 = true := half0609_accepted.2.2.1
theorem half0609_geometry_check : SourceModel.checkGeometry half0609Geometry = true := half0609_accepted.2.2.2.1
theorem half0609_role_check : RoleBinding.checkInput PartitionData.boxes half0609 = true := half0609_accepted.2.2.2.2
theorem half0609_source_rows : half0609Rows = SourceModel.build half0609Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0609_source_check

private theorem half0610_accepted : GramData.Row.Accepts ⟨half0610, half0610Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0610_check : half0610.check = true := half0610_accepted.1
theorem half0610_source_check : SourceModel.check half0610Geometry HalfCapacityData.lines half0610Rows = true := half0610_accepted.2.1
theorem half0610_box_check : SourceModel.checkBox half0610Geometry half0610 = true := half0610_accepted.2.2.1
theorem half0610_geometry_check : SourceModel.checkGeometry half0610Geometry = true := half0610_accepted.2.2.2.1
theorem half0610_role_check : RoleBinding.checkInput PartitionData.boxes half0610 = true := half0610_accepted.2.2.2.2
theorem half0610_source_rows : half0610Rows = SourceModel.build half0610Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0610_source_check

private theorem half0611_accepted : GramData.Row.Accepts ⟨half0611, half0611Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0611_check : half0611.check = true := half0611_accepted.1
theorem half0611_source_check : SourceModel.check half0611Geometry HalfCapacityData.lines half0611Rows = true := half0611_accepted.2.1
theorem half0611_box_check : SourceModel.checkBox half0611Geometry half0611 = true := half0611_accepted.2.2.1
theorem half0611_geometry_check : SourceModel.checkGeometry half0611Geometry = true := half0611_accepted.2.2.2.1
theorem half0611_role_check : RoleBinding.checkInput PartitionData.boxes half0611 = true := half0611_accepted.2.2.2.2
theorem half0611_source_rows : half0611Rows = SourceModel.build half0611Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0611_source_check

private theorem half0612_accepted : GramData.Row.Accepts ⟨half0612, half0612Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0612_check : half0612.check = true := half0612_accepted.1
theorem half0612_source_check : SourceModel.check half0612Geometry HalfCapacityData.lines half0612Rows = true := half0612_accepted.2.1
theorem half0612_box_check : SourceModel.checkBox half0612Geometry half0612 = true := half0612_accepted.2.2.1
theorem half0612_geometry_check : SourceModel.checkGeometry half0612Geometry = true := half0612_accepted.2.2.2.1
theorem half0612_role_check : RoleBinding.checkInput PartitionData.boxes half0612 = true := half0612_accepted.2.2.2.2
theorem half0612_source_rows : half0612Rows = SourceModel.build half0612Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0612_source_check

private theorem half0613_accepted : GramData.Row.Accepts ⟨half0613, half0613Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0613_check : half0613.check = true := half0613_accepted.1
theorem half0613_source_check : SourceModel.check half0613Geometry HalfCapacityData.lines half0613Rows = true := half0613_accepted.2.1
theorem half0613_box_check : SourceModel.checkBox half0613Geometry half0613 = true := half0613_accepted.2.2.1
theorem half0613_geometry_check : SourceModel.checkGeometry half0613Geometry = true := half0613_accepted.2.2.2.1
theorem half0613_role_check : RoleBinding.checkInput PartitionData.boxes half0613 = true := half0613_accepted.2.2.2.2
theorem half0613_source_rows : half0613Rows = SourceModel.build half0613Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0613_source_check

private theorem half0614_accepted : GramData.Row.Accepts ⟨half0614, half0614Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0614_check : half0614.check = true := half0614_accepted.1
theorem half0614_source_check : SourceModel.check half0614Geometry HalfCapacityData.lines half0614Rows = true := half0614_accepted.2.1
theorem half0614_box_check : SourceModel.checkBox half0614Geometry half0614 = true := half0614_accepted.2.2.1
theorem half0614_geometry_check : SourceModel.checkGeometry half0614Geometry = true := half0614_accepted.2.2.2.1
theorem half0614_role_check : RoleBinding.checkInput PartitionData.boxes half0614 = true := half0614_accepted.2.2.2.2
theorem half0614_source_rows : half0614Rows = SourceModel.build half0614Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0614_source_check

private theorem half0615_accepted : GramData.Row.Accepts ⟨half0615, half0615Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0615_check : half0615.check = true := half0615_accepted.1
theorem half0615_source_check : SourceModel.check half0615Geometry HalfCapacityData.lines half0615Rows = true := half0615_accepted.2.1
theorem half0615_box_check : SourceModel.checkBox half0615Geometry half0615 = true := half0615_accepted.2.2.1
theorem half0615_geometry_check : SourceModel.checkGeometry half0615Geometry = true := half0615_accepted.2.2.2.1
theorem half0615_role_check : RoleBinding.checkInput PartitionData.boxes half0615 = true := half0615_accepted.2.2.2.2
theorem half0615_source_rows : half0615Rows = SourceModel.build half0615Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0615_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0600_check, half0601_check, half0602_check, half0603_check, half0604_check, half0605_check, half0606_check, half0607_check, half0608_check,
    half0609_check, half0610_check, half0611_check, half0612_check, half0613_check, half0614_check, half0615_check]

end DiskCovering.N19.Hexagon.GramData.Block036
