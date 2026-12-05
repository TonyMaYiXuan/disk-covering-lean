module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4365, String.intercalate " " [
  "2s 11h1tblgr5e9 1 7ixjnxcaji17 1 1tyf6jmizr9b 2 vi7o2tdretpy 10 kj1t84wfmawk n bnwcgxmnqwl9 13 cxjet6wihpys n 4gowkr32mstz 9 6gcmitw1eyq8 3d \
8xyo242uz7b7 4p 76xz6r12ethk 19 -qlaecv9eiypb ka sjitbh04feg 76xz6r12ethj 1 0 3 0 0 1 48dwbr5gpu1f -1cuaads9rtgf 1 0 2069k49v9eyki7f 2oy99wnkl1c76diocq9s \
15kc7uas6j5a 1 7ic1dnf65kyf 1 1rggrnpkslxd 2 wqvi8sq0bzvr 12 kpwlrkxqwug1 n dkkmgrcr6cj8 18 d4e7cmxts9i9 n 4ecydel26j2q 9 7fqmkyu659cx 2z 7renhgyv8e3u 35 \
74lspirjakbm 18 -qlaedol9ddsv h1 urq97msux2x 74lspirjakbl @12,4 1 58aayayfvquo -48llpt050lh8 1 1 3lh3xhgn9ahc muf9i26w685 1 0 9uqir04g1b54bl \
je1us4ppt2fu2pc2jnk 193ff32bfef4 1 7hrna4rsjgzk 1 1ozz0ldne312 1 y2dqa9b4sf3u l kwq5bwi354tv j fggzo5i8ib2v 11 db7qwyi60jw3 j 4c3ta273n2f6 8 8dt1miehw2y1 \
29 6vv9ae3oo99p 1w 72mp0i3rr2oy 10 -qlaeibnr14ld ce wjde3mu200j 72mp0i3rr2ox @15,5 4sm99apv9eth -31i8n3cmbpq8 1 1 3gjb0k7hlj7h 129foovstdtx 1 0 \
dkw8k6k6urmkwc5 qxikr2jpuddzrr6rjaps 1aoua9cct70k 1 7hhvhoyo0gmw 1 1nscevd6ayoe 2 yr8n3ysl1cox 17 l047tp4solb5 n geh7vcm1jmjp 1g delter4vk0dd n \
4b0bte63y0cg 9 8uiji222yym1 2m 6iv691f0ngly 1y 71r8xnc9a6u0 16 -qlaee4bmg0wj e8 xahmw2gsqj2 71r8xnc9a6tz @15,5 4ey3d7uk10r9 -1wyphls70ufs 1 1 \
3bs7fyyevkjw 1gzcvrmri7ao 1 0 2fh6ec52wc7t0v3 6qdn6rmxglchxxsovtog 1b2mmlmh8mc3 1 7hfh4xs7oh3j 1 1nhi89gr17nc 2 yxkm9m8jwfj8 18 l0ynaotd1vra m \
gn04q5elgdmh 1g dfg8vqtfxati m 4aqkkp82mma7 8 8ynzi2n9cebb 2h 6fue72fpseav 1t 71jro4rbrwj4 13 -qlaee30klw55 dg xgur7xn3n5z 71jro4rbrwj2 @15,5 \
48lxmajlc1mn -1dj4b7pf8q9k 1 1 39gomqbhoftp 1o42nsqzb28s 1 0 1y7yccv8grq871p 5dwijtb562oecr1cpgjk 1bg786pu28xw 1 7hd3f47dffxp 1 1n6p22p9o2z5 1 \
z3ybbdxcbrvc n l1t1f1vba60u j gvjhk01d4xfb 14 dgan03ve5l32 j 4aguznnl5s7g 7 92t3nx2y1ys4 24 6cwlwzr3lvkw 1i 71cfmz10yvv0 y -qlaee125o01k b8 xn2b9m6yb8h \
71cfmz10yvuz @15,5 472cm5wz21rw -18r454cu2fn9 1 1 38vzheqv6vwy 1pvgnnt2evml 1 0 2grb3j3vh1ejkx1 @2a,1 1bmwokjq0vxv 1 7hbwssvgzxs7 1 1n1aurql5ylx 2 \
z75t5xhdjjyh 18 l287yiaz6lcr n gztchveutbc0 1h dgptjkb220ez n 4ac0tjblc3ca 8 94vjixb8dvim 2j 6bgso1prdsel 1s 718tjl4cfzt0 14 -qlaee0kn5dp2 dk xq42bnjf9pg \
718tjl4cfzsz @15,5 45jae3ysthnm -14083h7fa7w3 1 1 38bcs1l9hifx 1rmjovo1s39n 1 0 1rv9zgu1rscvk5 4uigp16fg9lyioc0mww 1bq8pmapwdqe 1 7hbbjrx245xq 1 \
1myluibkcuku 2 z8rpzjqqhwd5 18 l2ft3ozqfjr7 m h1ybr3pvz1mw 1h dgxeoqztaytf m 4a9lw0ehikv0 8 95wqewgk8dwp 2g 6ar5j0t9stpp 1q 7170z2rh8jfv 12 -qlaekh7rmox7 \
d9 xrmfv0o09wq 7170z2rh8jfu @15,5 44ry0azqwheo -11n6w2u44dop 1 1 3812bddn0qoh 1shz5r0ar5zn 1 0 5y26g9pzx8vwdyl @3f,1 1br2n6gj0nd6 1 7hb68rb1o149 1 \
1mxxlvmya0kg 2 z967rd4lmags 18 l2hpda9qb4zj n h2hkoy6fjxcy 1i dgzayc9t6k1r n 4a906a1rwo9i 8 96611y0548xn 2j 6akrpac7dh2w 1s 716kvlcce1qg 14 -qlaeg5ptq6sh \
dn xrzzi3953kx 716kvlcce1qf @15,5 44ebg1p7p495 -10grybdayamu 1 1 37vxavbc0pvm 1sxnw4zjzdo4 1 0 2jlklp2rd4wn7 312jfn8ino082o7iebk 1brhlkcuuuzq 1 \
7hb3la89qv2w 1 1mxlhmcmdbfb 1 z9dgqiilszua m l2inhzxhbl0i j h2r76ss2qy8v 14 dh0931xk702q j 4a8pbi41sy54 7 96aocxockzb1 23 6ahkxmu235wd 1g 716cu3z7cc0g x \
-qlaedscj2kuj b1 xs6r1tx1qqt 716cu3z7cc0f @15,5 44awz01ecc5z -1066ljtl0hvk 1 1 37un2jvz2121 1t1kyzz26mvs 1 0 12ulfffltp4kc7p @a9,1 1brwjrgv5ymc 1 \
7hb0xthzzol7 1 1mx9dca0nms5 2 z9kpt466dgik 18 l2jlmto96i21 n h30tqzd9dqlw 1i dh177voc1x49 n 4a8egqekivg6 9 96fbmwuu01mn 2j 6aee9wk0wkav 1r 7164swevsdpv \
15 -qlaeg5f99odn dp xsdic1iprtc 7164swevsdpu @15,5 4497rdi3q3dp -100vz7qox7t0 1 1 37tzyiipsb0x 1t3jhvbzfw9f 1 0 2zcqpixlf8xa59 3d6tldtgqao8yywcfwu8 \
1btk9t7hdgta 1 7haqc7jqsm8e 1 1mvwwp92u4m4 2 zadqn0xye2ee 19 l2ne5aqkkphq m h43c34xg2gzj 1h dh4zqcqng4jy m 4a772ccscggc 8 96xwoebyqolq 2f 6a1oku51orhj 1o \
7158pmec0ly0 12 -qlaeg57yei6s d1 xt4hss7t4ol 7158pmec0lxz 1 0 3 1 7hgdvejxa5i8 -7l7pt9pz8gn0 1 1 447ikcg3v9n9 -zvle8r3q70n 1 1 37tcuk1kwpi9 1t5i0da20j1l \
1 0 2gv7nhpy0cwmg7 @2d,1 1c060n6q8kve 1 7h9k1ck48auv 1 1mqj7yyhwupa 2 zdm3r7upljbo 19 l32jz2yu60dj m h8dghmsbyhqy 1i dhk5k4yx1ffr m 4a2dq4ukr9ci 8 \
99077u36hbrb 2f 68n92wcv9i5d 1o 711p4fui3avn 12 -qlaeg4lgwijj d4 xw3mkhczyrl 711p4fui3avm @18,4 7a18cgzht8c2 -7j4yvs2j18so 1 1 440py6ajqfqg -zaffz5nnzn9 \
1 1 37qsfizv6xlv 1tdbyn3bc7tx 1 0 dl8lvkunahjqb3 dgradj9ux6ozvvldrncw 1c6pxx2kepqq 1 7h8dw7e56fi6 1 1ml5skq9tqbb 1 zguwlcgqo0b5 n l3hpftlqrpew j \
hcnpy3rl548v 14 dhzb0vltn4h4 j 49xksvgeewxo 7 9b2f7hht0u3e 23 679hn74qwvff 1f 70y6rl33zrkk x -qlaeiabjehv4 az xz1hc8e3sof 70y6rl33zrkj @18,4 6x4fleklmxoc \
-7auljp2fa3ye 1 1 439m3hri3so7 -wxxnzci629v 1 1 37gj44spk2cp 1u8m4fafxr3o 1 0 6ewjpjh3okk113 c4a5qky2mo0waou1la8 1cjoeng6dvm9 1 7h6233e0oxff 1 \
1mafq5dgn9t6 1 zndtinryc3bo n l4bz8ynq3acr j hl8oojiwcoso 16 ditku0nsypez j 49o07dl8okur 7 9f6nw58e5bm1 21 64jwulecfkwm 1d 70r9ogkfsgyv x -qlaeg1ymgjaa \
aw y4tg5b2gfc6 70r9ogkfsgyu @18,4 6oxqn1s10d68 -72l7s9i3gy79 1 1 42imc4utw6t0 -ulpgxyzu0ja 1 1 376act9l0dpg 1v3tnyle9rwa 1 0 ith4qnkx4r8pml @2g,1 \
1cwfu2fuf5lc 1 7h3qwtyslw0f 1 1lzqpq1rss1e 2 ztyhugq7rwwx 19 l567jh2b1liy n htu9w54pyefx 1k djnt4j2dx0l6 n 49eh9uju9gw8 8 9janaloiyghz 2g 61wu7u6be0po 1l \
70khc776il1h 13 -qlaefzjholh8 d3 yagk0dynnfd 70khc776il1g @18,4 6cqydtkss9b4 -6m5dp9fs2bnq 1 1 410yncj8y7ls -py1hbl7nzns 1 1 36lugwrpmfgy 1wu0zomps3yi 1 \
0 1h0236f05f9zxr uapecgd6ko28qq33z7k 1dle7i92tfta 1 7gz6gr66l6q8 1 1lefwg35xkrh 2 1079676krh68e 1b l6ujekk8j7s6 n ib3hkp38i7az 1m dlc4zmkbemue n \
48vkezo9kbjk 8 9rhwgodzturp 2f 5wtsmbl0qkcx 1i 707ag18g09jq 13 -qlaeeg99lls1 cx ylctbljm2ad 707ag18g09jp @18,4 633p4ao6q8ei -65te3yue8nop 1 1 \
3zjq0m6jw4mn -lbesngliirk 1 1 361govupu7h8 1yjy4hs36kc0 1 0 u3pyewfn5xc39 @9m,1 1e9m9fi1cbiu 1 7guojostvucx 1 1kt9fl96xlfo 2 10kr0so0h9elj 1b \
l8iopu1u0u3u n isfod12e7eyj 1n dn0aaw1ww962 n 48cu8mcc5zzo 8 9zoasnlr9fzb 2d 5rzlcouxgmmh 1e 6zul84hen1ig 12 -qlaecce65jhn cj yvrffeje5sg 6zul84hen1if \
@18,4 5ndm2468yrvs -59golz6bid07 1 1 3wmen03x8obc -c56p7joaarq 1 1 34wv4zijl3lm 21yyjbdm2njc 1 0 1xnrm1szsrit19b @8k,1 1elgrtyvyxfv 1 7gsgj5lptduh 1 \
1kipujhhxi67 1 10rko0myc0er8 o l9cotyjtis4i j j14ze63jwf1j 18 dnuaf0jwe76q j 483jnkextnqy 7 a3r7iqk5rlok 1y 5pnlcy7l6ypv 15 6zoezs9dm7vq w -qlaejbzbiuom \
a9 z0sgb49kk4e 6zoezs9dm7vp @18,4 5a6ood4rfzpq -4dik9rs6nia0 1 1 3tqhy3mypomw -32w28gkwq80 1 1 33sh2ncpdjyv 25cwasx5qtgo 1 0 2adb0ag038yz86z @8k,1 \
1ex540naa3wx 1 7gq959kmjv1p 1 1k87dozwik1o 2 10yg4y04750x2 1c la6n6rxlourw n j9v5372b1zng 1p doo8rtxok9u4 n 47uaqrykj78v 8 a7txwktp1adp 2b 5ndjyw02rd5u \
1b 6zicvk3l946g 12 -qlaeh7kwof2e cc z5pgqdepabq 6zicvk3l946e @18,4 545y9m4q5ypt -3xotc3gan2xu 1 1 3sb0s16ffj3h 1etqv05674x 1 1 338cnqu9plbv 271h3wfjpenm \
1 0 1pz01p99v0hbtil @gp,1 1f8neqcsko4t 1 7go2dxns27s9 1 1jxq174r090b 2 115dg3fvfirrb 1d lb0jrfxvanfe m jim6tzve46l2 1p dpi5chxy62hm m 47l3i3qntmq3 8 \
abwiassfioen 27 5l5ejwzq73hq 18 6zcesbmdpasi 12 -qlaehf2mashc bv zaiktiyoxj8 6zcesbmdpash @18,4 4yf6zfm4n1tp -3hyiyctbxuhi 1 1 3qvu4ukl7pio 5vm05vlx0p8 1 \
1 32o9w4v3rrjq 28psr0f9picv 1 0 9l5zya8u47s7ob @64,1 1fjzsct6flx1 1 7glw943j54qv 1 1jn9tdhwqqzx 2 11cclvioqjjb0 1d lbueimchremp n jre5tvxw238n 1q \
dqc03ockmtox n 47bxxk0yst77 8 afyx35oge499 2a 5iz2lfaysql1 18 6z6kmrq71lo4 12 -qlaeho1q5j9e c2 zf7wqx44hq2 6z6kmrq71lo3 @18,4 4swh5ks72xwq -32bmzk44y06t \
1 1 3pgxchlt5sz2 abhaerfk9uf 1 1 3248p7ccar84 2advdsvobl67 1 0 nm6ej5taxszyg9 1olesowqd5c4hhg67yf4 1fv6d4cv2fkn 1 7gjqqr0fj3rc 1 1jcuqje3zypb 2 \
11jdmoxlt0erv 1e lco7eznsdrai n k07393oou4xm 1r dr5t01nv96cq n 472u14susazi 8 ak16moi0tfrr 2a 5guhpjm9r709 18 6z0ubot8wazs 12 -qlaeflxqeun9 c5 \
zjtkirrecz7 6z0ubot8wazr @18,4 4nkb1d1wqzn5 -2ms3cgp1k84i 1 1 3o29rks978ni eqg5v9dt7yq 1 1 31k90dk1rd4x 2c1p5t4y5e5s 1 0 560o5khbki4vd \
1ij9ptm9bu041c3r75s 1g6799dhvlno 1 7ghlurfgsazu 1 1j2gsuya8nt1 2 11qgj1u2h496u 1f ldhyfn1cczqo n k910czzhnxfq 1s drzk0p1f8esw n 46trspj7ndje 8 \
ao3b8d2p5ur9 28 5erlni9sod63 16 6yv7s5xp35rb 11 -qlaeic85t84y by zobnto8lon6 6yv7s5xp35ra @18,4 4idhr90c45r6 -27btzj7lhoou 1 1 3mnurcxd28sz j4j6cgp1xgf 1 \
1 310ar42t9d6s 2dpa8g0u3tqg 1 0 e9u40drcfh9dgh o8kbh5w59c1sldo36kg 1gh2kmg0zy2g 1 7gfhl409ad4q 1 1is40qdzbku4 2 11xlbaufyzd51 1f lebnj0eavxpa n \
khvy6wdn1l0o 1t dst942edrcri n 46kr8cqhg687 8 as5b8vovsgh5 28 5cqc9ghsl0e7 15 6ypox0ra60l1 12 -qlaegbdoasgp bv zsqagve9l9k 6ypox0ra60kz @18,4 \
4db22crrll1g -1ryswvwgmaeu 1 1 3l9npmwcc0xy nhqv7esjv4u 1 1 30gduwpds3c4 2fcmqzz7xu4h 1 0 31f9cf92jov7e3 @q8,1 1gmg68cllpfn 1 7gefon26ibd9 1 1imy2bq4gme6 \
2 1216f10t6a992 1f leqhcdcadzg2 n kmbt8gc1be82 1t dt82xfcd9eia n 46g9kohvfe23 7 au69miqf1glx 28 5bqaxelptmbi 14 6ymyu7006n4q 11 -qlaedv5q0ls8 bl \
zuwc4ze0rre 6ymyu7006n4p @18,4 48c66fgh5cyb -1coy68xegwpo 1 1 3jvo0ph21w71 ru3rdjgeo68 1 1 2zwi9aedlfe6 2gzqun6j8h81 1 0 8nykakp7ayv4udx @18,1 \
1grsf6dn78nz 1 7gddxpl5weyq 1 1ihseb8hn2px 2 124rzyh68wyz8 1f lf5ao8edi05o n kqrxydww81b7 1t dtmw9aegdf7w n 46bsbxct8qnp 8 aw76xz027j2j 28 5aqnikkcy850 \
14 6yk9ninbja5o 11 -qlaegayk7xbt bs zx1jucw14sy 6yk9ninbja5n @18,4 45vtyrljc7rh -15372wfj3mmv 1 1 3j6qqvqxbjzq tzyti37nagx 1 1 2zmkx6mhzk38 2ht7sgjn7sry \
1 0 439ebbtx8kuwh @18,1 1gx3brzzc3ac 1 7gccccaq47bq 1 1icn0v21fhwo 2 128e21q1t0dfe 1f lfk3i1zvv0zm n kv8cdad6qjtp 1u du1p33zyqg1u n 467bi7ewdo0v 8 \
ay839v1k5kmo 27 59rdrocujqwv 13 6yhlcfphz660 12 -qlaedv2pf8xo bp zz5y5xzdgse 6yhlcfphz65z @18,4 43g49b59pqgr -xi7uwr9sery 1 1 3ihv3baocbrt w5mdd4g3h50 1 \
1 2zcnvt81q41l 2immofo13uns 1 0 8kbnholfh4xno39 @18,1 1h2cwmwk1qxj 1 7gbawhtxzcms 1 1i7hxv5fob62 2 12c0lge8cs3ty 1g lfyvu3sg9m0y n kzp0qh4hp1sg 1u \
dughf5sj5136 n 462v3dxslmtr 7 b08ym0l4z7rg 27 58shgzymxgk0 13 6yexwtder8y8 10 -qlaegagzipm0 bj 1019jchhm4n4 6yexwtder8y7 @18,4 410y9gz5b4sd -py09x99ic5q \
1 1 3ht0zelyxzre yb2h7mjkfz0 1 1 2z2r4vd4ymti 2jfzj6o7sc7l 1 0 1ta9kpykyfel9r @18,1 1h7l63e2zw4r 1 7ga9m6mj80oa 1 1i2d5gcivayv 2 12fnm5w9tc5ba 1g \
lgdnnxxx5evr n l45z3j1m6rnr 1v duv98zy00txz n 45yf3jw16lhv 8 b29t0n0i1zrd 27 57tydurhu17y 13 6ycbc5xas05r 11 -qlaegaul9cj0 br 103cbwtitcvh 6ycbc5xas05q \
@18,4 3ym9b45zly56 -iek3olxgvdi 1 1 3h48ckxke3jy 10gb79ombtj4 1 1 2ysuo2a3ag75 2k9adbfwsckj 1 0 3jwombqm9b61d @qn,1 1hcs4mpenc7c 1 7g98he347tnf 1 \
1hx8nmeayest 2 12jb497axiraz 1h lgsezj7o09b8 m l8n7mdbcag7l 1v dva0kl7qvodg m 45tzintm5a4y 8 b4amij2phppr 23 56vsaf1w80tj 10 6y9pm79vpxi6 11 \
-qlaegaf1uol0 b9 105ec7ln4sy7 6y9pm79vpxi4 @18,4 3w7ytrnommg2 -avv40rtm6ii 1 1 3gfh4a79lp1a 12lclqhz4iu8 1 1 2yiyh39ddlp5 2l2j7fm4nypu 1 0 1z4ffkhw6i02f9 \
@2g,1 1hhxspw6aeov 1 7g87i3lphqnf 1 1hs4gcykk7wp 2 12mz3tde34ly9 1g lh75sumfbkdy m ld4qgydi4d06 1u dvordwmi6zg6 m 45pkco7ydrc4 8 b6bf4fukt1pl 22 \
55xyz20awqgb 10 6y74qnkv97ro 10 -qlaeiqifbosp b8 107fkl5rpt35 6y74qnkv97rn @18,4 3tu0bwi7jyk9 -3dx2uy04tz7 1 1 3fqr7yzwhyx4 14q6qseiy481 1 1 2y92jnnimo1j \
2lvq24lbb9tu 1 0 9pxhxnkuoi1jdk9 @ks,1 1hn26oj4d8on 1 7g76oblp6po5 1 1hn0jsvswvn6 2 12qnktqghrgl8 1h lhlw3g8ls2cw n lhmjomnxmeoe 1w dw3hoi8onhf4 n \
45l5lo1q2lkw 8 b8c6whdvmdvg 25 550i7obmg8cb 10 6y4kp1mmhr6y 11 -qlaegbkbgvnk bf 109g1ji72ou9 6y4kp1mmhr6x @18,4 3rgbea4w3uct 43a7shk3ua7 1 1 3f22l4hcda6p \
16utokv8ituu 1 1 2xz6vgv2vfcr 2mouxzjg6tr3 1 0 5t0z4j4848nf y31kn0etw92iu2chz4 1hplwkup8445 1 7g6obhc3q3fh 1 1hkgpgpxsjco 2 12shzy9nndk91 1h lht91xcvire7 \
n ljvkafj1h59r 1w dwaumzcye6gf n 45iydplapml5 8 b9ckguk9i7s7 25 54jwhib0b8vm 10 6y3azhgxmv22 11 -qlaeisbuishu be 10afzrb31yyg 6y3azhgxmv20 @18,4 \
3p2tnc3oav1w bjqztzk5d0k 1 1 3edf58cj49b1 18z9h8ijkehi 1 1 2xpbg8ck2cus 2nhxvle6hldb 1 0 9ymyld67uhi1gyh @2g,1 1hs5b313kj1k 1 7g6600p4tvbu 1 1hhwxtykyp12 \
2 12ucjg4vqjgyw 1h li0lvm80xv9q n lm4nin6hhrli 1w dwi7go83taby n 45gr9ig8nw1b 8 bacxubpmhymt 25 543dth7qgofg 10 6y21h9gjtwfj 12 -qlaeipcxuiz1 bg \
10bfra2xw1dd 6y21h9gjtwfh @18,4 3nw4qfs6yle0 f9pibk2zpmt 1 1 3e13um326ipg 1a1epsqxqfjz 1 1 2xkdtvnxqvq2 2nwgm8e12pof 1 0 jacsazrkiifxyg1 @4w,1 \
1huoe91fnqnt 2 7g5npxmfwuv8 1 1hfd8wmgq256 3 12w77bo0ee4cd 27 li7ykiiy8fja r lodtdxg05hz4 2t dwpk5kj13uli r 45ek92hmv5p5 9 bbdb10dnlg4w 2i 53my6p421b3f \
16 6y0s6cccwka6 17 -qlaeg9gt86lj e1 10cfc5bykss3 6y0s6cccwka5 @18,4 3mpgqkw7k3jl izhh2wwmcsk 1 1 3dostsrjanbs 1b3i6v4rrym3 1 1 2xfg9nmc0wus 2oayviux8gky \
1 0 4mbrm8ed3sz27 @eo,1 1hx765zvi32x 1 7g55h7tb1txc 1 1hctmnk8xfix 2 12y1zm1njj2j1 1i lifb4pc1imnq n lqn1xzdskgmi 1x dwwwprc4e1py n 45cdcckcijo2 7 \
bcdo0oxhs821 25 536lkff1solj 10 6xzj2qjt6756 z -qlaedtkc2qgq bb 10deqd8k9v5w 6xzj2qjt6754 @18,4 3litd9ylf2si mp2x2qxa8sn 1 1 3dci2h82rb4r 1c5jwp0g75r4 1 \
1 2xairiwtv2at 2opgnjcrqas8 1 0 230cfmivk2bckx7 @ks,1 1hzpmycwhxq4 1 7g4n9up4bm42 1 1haa308ma919 2 12zwwdhcd2xe9 1i limnkdq89bhd n lswd9qndk9n0 1x \
dx495fqb4qjl n 45a6jacbagnh 8 bde0ssk1tdga 25 52qby3nzto6u 10 6xya6ihoh2f3 12 -qlaegal9dksp bh 10edxwf4zc9g 6xya6ihoh2f1 @18,4 3kc6c1dxldx6 qehv9k8i2w9 1 \
1 3d07kcbmrrh3 1d7jvjojl2bh 1 1 2x5lbg8m6jvd 2p3xycezbbjr 1 0 17iyad6o1x199 @2g,1 1i27sk0jy37u 1 7g453v0qk74e 1 1h7qm2qxtrl7 2 131rxjc7md4an 1i \
litzv7n0ulti n lv5ra8tg867f 1x dxblg9n3q0vq n 457ztz6y0xah 8 beedehiljwkb 25 52a5adi1sdj0 z 6xx1hh37o6ui 11 -qlaeg9sperxe bc 10fcywxodmqj 6xx1hh37o6uh \
@18,4 3j5jcctoeoob u3qclo6q6fj 1 1 3cnxb2xxavif 1e9i3odt1pfc 1 1 2x0nxeazspg8 2pies0kgunaj 1 0 1zpeipfctvus7x @64,1 1i4pn0sxa2ff 1 7g3mz8qdnlz4 1 \
1h577v6ul6q5 2 133n33w0q1lv6 1i lj1c16ivou97 m lxf802ogifjo 1w dxixm8iyk9bf m 455t8f1uaexi 8 bfeptvwtj509 21 51u1ke3i8iet x 6xvszl0c1yzp 10 -qlaeds6z70jf \
ax 10gbtgbnos19 6xvszl0c1yzo @18,4 3hyw3oj4h9zf xsse17ezucl 1 1 3cbnadzdyc3k 1fbelcb6o3px 1 1 2wvqlbtdchoi 2pwv4mbnfswf 1 0 46vtgkc1nf54itz @18,1 \
1i776ih5w11o 1 7g34vyzmzcxe 1 1h2nw9neq535 2 135id6d6r4j9x 1i lj8o2lgc20i4 n lzorje4es8ew 1y dxq9nngexfkc n 453mqiecxxoo 8 bgf221sp97g2 24 51e0rrousgbk y \
6xukoymybyzg 11 -qlaeg9js6r48 b9 10hahfn5prjk 6xukoymybyzf @18,4 3gs8beq3agoa 11ho0i3wk9dl 1 1 3bzdhyd3u20k 1gd9cslty4gv 1 1 2wqtb7h9810s 2qbb086gj1r0 1 \
0 4s2jtmpk2remt9 @7c,1 1i9oeyvmukpa 1 7g2mu2ji3njf 1 1h04ne98b05i 2 137dro33dvrl9 1i ljfzz48v0wpg n m1ydt6lx1moj 1y dxxlk68xwbro n 451gccmt7guk 8 \
bhfe45eihkio 24 50y2v7688r4y y 6xtclewkqo1x 11 -qlaega2xekig b9 10i8z0wvh4d4 6xtclewkqo1w @18,4 3fljoux78yrl 156d8y50iwzq 1 1 3bn3xh0rfpdp 1hf2ead4880k 1 \
1 2wlw3009i565 2qpqewmc1oh8 1 0 5exwzumjnh7z7 1ch4mybsaio3l6rc6d4w 1iawx4h5tt6a 1 7g2dtmf4sdlp 1 1gyv1xjchdgo 2 138bim4ffc2z9 1i ljjnvosq5yz8 n \
m3380ulctt8o 1x dy19gqst1e1g n 450d6mpt8f66 8 bhxk2h1st8ym 24 50q4zvyhopk8 y 6xsqmcr6bd4c 11 -qlaeiseuy31i b8 10iq5dosa985 6xsqmcr6bd4a @18,4 \
3eetx99n2tvx 18uw4avjfjax 1 1 3baukmwkid4n 1igtq2mn51mt 1 1 2wgywo43vwu0 2r45cq48iahk 1 0 19df4wq5girgzab @po,1 1ic5cfqys2hr 1 7g24tjckowgc 1 \
1gxlh95xlxvz 2 1399ala16ooto 1j ljnbqq75tics n m482tytnhnm8 1z dy4xbs78oxf0 n 44za1xqi4v1r 8 bifq0b6zxs5l 24 50i7tuj6q26r y 6xs4owf7mgmm 12 -qlaedqvshjx7 \
bb 10j7a9p1cuo0 6xs4owf7mgmk @18,4 3dtginy61iz5 1ap36cyamddk 1 1 3b4pyzlurmd5 1izoqwiiiwki 1 1 2weic73wm9ld 2rbcnc145bti 1 0 4qkmphemxba9gf \
f5cp686lac14dd1jzls 1iddp4x25utv 1 7g1vtrp8g6fb 1 1gwbx4xxfyf6 2 13a73ro6lxh4d 1j ljqzkw4rm4dn n m5cyfysgb5cx 1y dy8l5y4uhjfv n 44y6y2mv28pj 7 \
bixvviwmbfdm 24 50abdwz4umg7 y 6xritddu76hs z -qlaeg95rniu5 b3 10jodg0wqb7o 6xritddu76hr @18,4 3d82ppua5kpv 1cj8nhpqvk20 1 1 3aylf4z7y9eh 1jijcee90wu9 1 \
1 2wc1s6ilm7u6 2rijtr4n507h 1 0 v7tk8bbusz6r 3vlyyfccd0hkexv7pj4 1ielz1jk59yb 1 7g1muctiay3h 1 1gv2drq0f486 2 13b4y09h8ygln 1i ljundmqmfeqw n \
m6huos6rnvqg 1x dyc8yoqpatt4 n 44x3v79yyelr 8 bjg1px58pa2e 24 502fn7k27rz9 y 6xqwzhs8xa9r 11 -qlaedqky67vg b8 10k5f4fp10kx 6xqwzhs8xa9q @18,4 \
3cmoh179ukvx 1edcjtb5y0n3 1 1 3asgx1n2i8ji 1k1dile244zq 1 1 2w9l8m6fky3t 2rpqvzpsy9l4 1 0 3sh1x5jqf7zqi9 @134,1 1ifu6cig4a1j 1 7g1dv9cg60gz 1 \
1gtsuynlcib5 2 13c2tg6txqyil 1j ljyb5htc4p4u n m7mrqnhq66qv 1z dyfwqjtf0472 n 44w0t5rjnj95 8 bjy7hpt0n5z1 24 4zukmen78qhw y 6xqb7j6559nx 11 -qlaeisng99zq \
bb 10kmf3j4kyd5 6xqb7j6559nv @18,4 3c19r7y175zs 1g7evfvf34wu 1 1 3amcgo7tojq6 1kk79im1d66v 1 1 2w74phxnfbky 2rwxu23jzo4x 1 0 20z4ynyfhx6sub9 @y8,1 \
1ih2aso3qb5s 1 7g14wj6d7d66 1 1gsjczerv5p6 2 13d0pwaqj4tnk 1j lk1yvpc3wi4s m m8rpcypimn67 1y dyjkgrc6rx70 m 44uxs6djsu04 7 bkgd9g74rf78 21 4zmqabbdvqgv w \
6xpph3q6amfv y -qlaedpqiy3r6 ap 10l3do5i09oi 6xpph3q6amft @18,4 3bfuivm77e6g 1i1fmhiz4ict 1 1 3ag81zbxgute 1l30l766gl94 1 1 2w4o6tmi9tdj 2s44nyktliy2 1 0 \
8h32d509jxvs1j9 @8k,1 1iiacnmn1upv 1 7g0vy4ebj6dw 1 1gr9vkb9mnum 2 13dynju81mx95 1j lk5ml1a4tubk m m9wnsi2im51e 1y dyn863a7p9ds m 44tus0sjirxe 7 \
bkyiylqh33wf 20 4zewnxbhau7n w 6xp3skzb470q y -qlaeg94w89c6 ap 10lkajsum5j1 6xp3skzb470o @18,4 3aueqldagghu 1jvet2dwhp52 1 1",
  "3aa3oxluj3u8 1lltho6d7fm0 1 1 2w27ol39gft5 2sbbdpgi20n5 1 0 17nkym8m2k04er @n8,1 1ijibs8pbnpe 1 7g0n023c5sr1 1 1gq0euwrf2re 2 13ewmaq1txp90 1j \
lk9a91k58bc6 n mb1mwctxqsrz 1z dyqvu3k83qee n 44srstr45o4j 8 blgommwg7oh1 23 4z73qimhj5cf x 6xoi5qybrjms 11 -qlaeg9rjk8x8 b6 10m15wrcic8x 6xoi5qybrjmr \
@18,4 3a8ycxxt4359 1lpcfajv9yu7 1 1 3a3zdho25586 1m4lyyqdjo7k 1 1 2vzr6s66inpk 2sihzb1glc08 1 0 201a999kmoj7nr @c8,1 1ikq881j1qz4 1 7g0e2bzjtq1i 1 \
1goqytuq8hoz 2 13fum5zzsml96 1i lkcxvu1j2pe1 n mc6mptlz143d 1y dyujgw1ly4g9 n 44rouk2ywpyw 8 blyu97dyl81d 23 4yzbi56olcdj x 6xnwknelx4p8 11 -qlaeg9cfcm6w \
b4 10mhzppkyk5n 6xnwknelx4p7 @18,4 39nhchmc5yxl 1nj8ha45a0w2 1 1 39xv3m524c0c 1mne13xvkobp 1 1 2vxapepj7bpa 2spogrmjdsko 1 0 4cdtn7tk3kvp \
ltb34naxj78tc1i2v4 1ily1z94mqi8 1 7g054y2ok0as 1 1gnhjh5c5q5p 2 13gsn5pit5u5f 1j lkglheoohuxb n mdbn8z6r4038 1z dyy72gord9zj n 44qlx7rkiguq 7 \
bmgzublb1snl 24 4yrjyphpm003 y 6xnb1a6saf55 10 -qlaeg8dop02v b5 10myrytrrwru 6xnb1a6saf53 @18,4 391zns8lxhra 1pd2z55m1qtj 1 1 39rqv9ncr5yv 1n65o4wfjobr 1 \
1 2vuu8gjlglih 2swuu3ijjz7m 1 0 321wdzwh2vtnr 9p0xe2cuwj7x1co19ts 1in5t0rwo9ch 1 7fzw7wm5l7in 1 1gm84u65wb4g 2 13hqp8v0t8e2a 1j lkk91ngtrt24 n \
megogno5fpm5 1z dz1umpgwn84c n 44pj0typ9wb1 8 bmz5ecqukm5t 23 4yjt3ykyf2gf x 6xmpjl824uj0 11 -qlaedp9r9959 b7 10nfips75fj5 6xmpjl824uiz @18,4 \
38gh9d4jpzdj 1r6vwzqqxw75 1 1 39lmoetgqvqk 1noww2phw8da 1 1 2vsdrxinfv9y 2t413b096uo9 1 0 241tv4knpjqmt7l @jk,1 1iodhibrylpy 1 7fznb6hblz8j 1 \
1gkyqr7pv3ry 2 13iosjsdrmace 1j lknwl0wb84i1 n mflqi3t959pk 1y dz5i62we3jk9 n 44og59roijwj 7 bnhavtte01as 23 4yc2yfqiwe77 x 6xm43se36cvd z -qlaej3fxubmr \
az 10nw7shxxtxn 6xm43se36cvc @18,4 37uy3r3ankrz 1t0naxxn5ud8 1 1 39fij09x52ub 1o7noygf8p0i 1 1 2vpxbtgzhou9 2tb78eefbw5i 1 0 beloa8go6af7shr @4w,1 \
1iozapq6oqvi 1 7fziuy9ejdcb 1 1gkc20bcqif9 2 13j5uldhlmrjd 1j lkpqc4y0etra n mg69r8o6vudr 1y dz7bx6y3a8ti n 44nwpvedekka 8 bnqdmenp5iki 23 4y884rixzd4n x \
6xlteh5vup55 11 -qlaej64nzwh1 b5 10o4jsogtt9b 6xlteh5vup53 @18,4 379e5ge7irjx 1uud53rzt9w1 1 1 399ef0n99bnz 1oqe2t8gensc 1 1 2vngw48w5p35 2tid9dzrz7sf 1 \
0 2cccvz095heuknz @9s,1 1ipl369anole 1 7fzeetoeaacw 1 1gjpdijk2krd 2 13jmwutjyznk5 1j lkrk2p71s7ux n mgqt4470o7cg 1z dz95nr74nmx5 n 44ndarybsvhm 8 \
bnzgdf42r2dj 23 4y4dgwp4hihw x 6xliph4p1gl5 11 -qlaedq80vm9e b7 10ocvid70hfr 6xliph4p1gl3 @18,4 36ylv2uhjfuc 1vr7hatw1slu 1 1 396cdjhst7s1 1ozr443me6d7 1 \
1 2vm8of55kkow 2tly8cghl31e 1 0 f0aswa141480gf @h4,1 1iq6v34qqvfs 1 7fz9yr9gqx1r 1 1gj2p2f37t05 2 13k3zhrdenvyc 1j lktdtbbok2ac n mhbcrikx8t2j 1z \
dzazedbrfhck n 44mtvt0xxlxj 8 bo8j2xdn78iy 23 4y0izogebqqe x 6xl812ro12aj 11 -qlaegdyfp43e b6 10ol6pesbhqj 6xl812ro12ah @18,4 36ntcyptojb1 1wo1flb3xvsi 1 \
1 393acek0mrca 1p941o4qffo8 1 1 2vl0gtoo6j8v 2tpj6a303p70 1 0 2fbnem0gzbnt89 @2g,1 1iqsm9dbtzs6 1 7fz5isg2803g 1 1gig0v8k8r45 2 13kl2cphgqg9b 1j \
lkv7je6k5g8w n mhvwiubh2687 1z dzct4g6n0vb4 n 44mah4uytbcs 8 bohlstm1ocdf 23 4xwoo9hp4eu1 x 6xkxcztr55yx 10 -qlaedvfucvda b7 10othlsr1qmb 6xkxcztr55yv \
@18,4 36d0mx4d0bdr 1xkuzzpr6gw9 1 1 3908blnq6myx 1pigvhgo1vmi 1 1 2vjs9buqczn8 2tt436wnhmhm 1 0 3xf4du7jxpui8z9 @4w,1 1irecucp6rz8 1 7fz12w4srxn8 1 \
1ghtcrf7mqsz 2 13l25jvbvel4f 1j lkx19dxjbnag n miggj5qaa54u 1z dzemufxm72co n 44lr2mogkp6v 8 boqohnt8zwhd 23 4xsuj9eyuqos x 6xkmpg3sxhpw 11 -qlaegbz09wuv \
b6 10p1s1grsiey 6xkmpg3sxhpu @18,4 3627or4swzpe 1yho6ijwl2ie 1 1 38x6b4mqxpjs 1prtlk8akhj3 1 1 2vik1xmmhs7x 2twoz2yrn3xc 1 0 5s0zyypunoaqp @1wx,1 \
1is02q7k9hrv 1 7fywn34arqlr 1 1gh6ov1aj4th 2 13lj906w7qvuv 1j lkyuyyshbymh n mj10oslbzxjl 1z dzggk0sk7dop n 44l7odyiw7vr 8 bozr6hxbwrrk 23 4xp0k7rmyt01 w \
6xkc29w6jd7h 11 -qlaegdo13mfx b2 10pa24v3ygcf 6xkc29w6jd7g @18,4 35rei9sdvlei 1zegz6bm3u92 1 1 38u4azawcxj1 1q167wkh1slo 1 1 2vhbumzmz6no 2u09tyaoe3f8 1 \
0 3xzkxad4c0kff @1sg,1 1islry7ekncr 1 7fys7d5fmv71 1 1ggk14sfdx2a 2 13m0cqnbqxi6y 1k ll0oo8hp60mz n mjll0xb4y6q6 20 dzia9ahs1fp7 n 44koadldncw4 7 \
bp8tuzz3an74 23 4xl6r97mq1vc x 6xk1fiz9n43y 10 -qlaegcystl4g b2 10pibulwsprs 6xk1fiz9n43x @18,4 35gl3a2u65zf 20b9dziwtmnf 1 1 38r2b5hzxa83 1qaiqim2bwgf 1 \
1 2vg3nfx27vwx 2u3unsxpi7yc 1 0 i75jjgrq39omt @1cw,1 1it7gieenn80 1 7fynrq7x94f5 1 1gfxdkndowg4 2 13mhgr9r87oyy 1j ll2id74mthvl n mk65jld39w3p 20 \
dzk3y94powxt n 44k4wljvp3rw 8 bphwj5oi85z1 23 4xhd4dgouip9 x 6xjqt7e60jdp 11 -qlaegc7oyqqb b8 10pql6ok4s5l 6xjqt7e60jdo @18,4 355rfkycl94w 2181eynsy11n 1 \
1 38o0bn1v3p48 1qjv5ehx0hmo 1 1 2vevgce6n04t 2u7fgmx6otou 1 0 a0dq61s084mlol @h4,1 1itt4euifojv 1 7fyjc6bj8vpz 1 1gfaq6l5rlmr 2 13myl234u07kj 1k \
ll4c1us0q4rt n mkqq8u0mp4ok 20 dzlxmws3lju1 n 44jlj1t3gy8z 8 bpqz6ytugbns 23 4xdjnk7lu8bv x 6xjg7b5n074x 11 -qlaegdawp0w7 b8 10pyu52pfzd8 6xjg7b5n074w \
@18,4 34uxizbj4op4 224t2489tfg4 1 1 38kycfsbcz59 1qt7gkcvgu2w 1 1 2vdn9ceao2kb 2ub08gafky4m 1 0 ixz88msrbtwfst @18,1 1iuerniwvkkw 1 7fyewpglgu33 1 \
1geo2ynnbpnm 2 13nfpn28lah70 1j ll65q7a9h5nb m mlbb4lx95vhh 1y dznrb9acckpj m 44j25qejummw 7 bq01ufy49ec2 20 4x9qcstykxr8 v 6xj5lu6fdnkm y -qlaegcwzc2tq \
al 10q72pv4lult 6xj5lu6fdnkl @18,4 34k3da1dnm1r 231kbgq9x2fu 1 1 38hwdjj65q04 1r2jo0brttot 1 1 2vcf2fwor1h5 2uekz92rrc8h 1 0 sed8afqmryj29 @9s,1 \
1iv0e75mi2aw 1 7fyahbworwtj 1 1ge1fy81cpyc 2 13nwuh60uv2o9 1j ll7ze4oj3jub n mlvw5opbu4vm 1z dzpkz6olyywj n 44iisoi8cpzc 8 bq94hxse6aep 23 4x5x7xkrolsu x \
6xiv0qj6d4ji 11 -qlaedtyqpdpt b7 10qfayjyyfd7 6xiv0qj6d4jg @18,4 3498y9x8js6m 23yb70nqv30v 1 1 38euey48y9f8 1rbvrqjfzys2 2 1 2vb6vmwnca2r 2ui5p1biqgla 1 \
0 hvk0et1tnmi62l @qw,1 1ivm05r4iv32 1 7fy620ue5cn5 1 1gdet142k0yd 2 13odznkg735mv 1j ll9t1z2iq4ms n mmghfvd87au4 1z dzren12lljp0 n 44hzfsjjtvfm 8 \
bqi74dkh87vw 23 4x249ebhhhyq w 6xikg61767dn 11 -qlaegcy97ydh b2 10qniqmsaeiz 6xikg61767dm @18,4 33ye9rqrc1nc 24v1osilekih 1 1 38bsgndd6kh2 1rl7rr4pnelt 1 \
1 2v9yoxdgwkfe 2ulqdt1zyhij 1 0 40p4bxrxspc9xr @fw,1 1iw7lfd1sfwo 1 7fy1mt30sxxg 1 1gcs6bhv2443 2 13ov5342e7ac6 1j llbmpeco59pv m mn12vdr8w0k6 1z \
dzt8agcr0os3 m 44hg362sx6fo 8 bqr9qu46s04u 20 4wybgqdbkkva w 6xi9vyu4y378 10 -qlaegdtlzgsg ay 10qvq6nbdema 6xi9vyu4y377 @18,4 33njbk7va1ka 25rrssspfmdu 1 \
1 388qin4ca6ue 1rujo28e7xuz 1 1 2v8qibafx3d3 2upb1kbitb7o 1 0 2m35hnbecetul @1p4,1 1iwt62nb54cr 1 7fxx7o33budx 1 1gc5jqlwv59o 2 13pcatwhafhwc 1k \
lldgcmjhg8g6 m mnloiqs5ho7f 1z dzv1xojkbnie m 44gwqqqts0i8 8 br0ccls23usd 1z 4wuiu82rubs4 v 6xhzc8sah9vk z -qlaeiwxrqfg0 as 10r3x7mbwmjg 6xhzc8sah9vi \
@18,4 33co3g0pz2w9 26ohj1zxze57 1 1 385okx6zo64k 1s3vgnzax16h 1 1 2v7ibsmuvgeq 2usvob5emjwn 1 0 9n43adxx3jvzet @qw,1 1ixepyagj8o9 1 7fxssmy04x0v 1 \
1gbixg25awe7 2 13ptgroojfsje 1k llf9z7cyv8th n mo6a8uw3yrqs 20 dzwvk9d1qnvp n 44gdenc5ovas 7 br9ez4p6uv2i 22 4wqqd993bq21 w 6xhoss1cb7ez z -qlaedsue7fgr \
aw 10rc3zne0wpd 6xhoss1cb7ey @18,4 331sl7rnw54n 27l6vkm5856m 1 1 382mnhf4qz3o 1sd75ki8ptmz 1 1 2v6a5de09noz 2uwga1kynjz2 1 0 80pr04u93fl44wb @7c,1 \
1iy09advlc9i 1 7fxodo070jg0 1 1gawb7dsh32x 2 13qan2w5kbeqe 1k llh3ltd92h8q n moqw9g26f6o4 20 dzyp6vdbxway n 44fu2om6cfbb 8 brihk8acs0bh 22 4wmy2qc705mm w \
6xhe9wdsuv22 11 -qlaegdb7h3bs b4 10rka9kyiaj7 6xhe9wdsuv21 @18,4 32qwso16x1gk 28hvud54han1 1 1 37zkqbmkwf0m 1smiqry0d594 1 1 2v51z1j6m3vc 2v00urni3e3a 1 \
0 2dqlb055hul1jh @1rk,1 1iylrxk1da3f 1 7fxjysdhxc93 1 1ga9p690hk3v 2 13qrtn84vzb97 1j llix803t379g n mpbifcnev9c9 1z e00it23vymbo n 44faqzfbpgep 8 \
brrk5d92udn2 23 4wj5y0xc5q7j w 6xh3rdwadwsj 11 -qlaegcwiummi b2 10rsg7kygjgz 6xh3rdwadwsi @18,4 32g0plbwunmv 29ekfg2o7h8o 1 1 37witfn5hkv6 1svu8afedjh9 1 \
1 2v3tst1ofm17 2v3lehec2vcw 1 0 7upyhy9ghvdb5h @fw,1 1iz79x7dlg0d 1 7fxfjzrqgh87 1 1g9n3b7w1em0 2 13r90hs8s3s3n 1k llkqtvr5of9n n mpw4rwbuo2sc 20 \
e02cexr8jubv n 44erfij4vie7 7 bs0mq68n9tlb 23 4wfdza74pkno w 6xgt9aklj843 z -qlaegdoj6a06 ax 10s0ls3uqm4j 6xgt9aklj842 @18,4 3254bs4hw9hq 2ab8mtwk0l5m 1 \
1 37tgwtanuqnt 1t55m43719ph 1 1 2v2lmnws9dmw 2v75x6urojfr 1 0 27l4y0ubb3ju2h @ic,1 1izsr7z73vpk 1 7fxb5ah29zc5 1 1g90hnqpbl4h 2 13rq7lgvv6url 1j \
llmkfc3exbga n mqgr9rqfnpst 1z e0460e3hsqii n 44e84b66wr5n 8 bs9pb0r5nrft 22 4wbm6c5gplrk w 6xgirkdc1u1b 11 -qlaedta9ppf1 b3 10s8r0qux9ic 6xgirkdc1u1a \
@18,4 31u7n0tn3w9s 2b7wgj4intu1 1 1 37qf0gexbapi 1tegw926ebrm 1 1 2v1dgm3sn0ek 2vaqew23wop9 1 0 5q7hp3ld3jo67p @h4,1 1j0e7xykxryc 1 7fx6qnngbvyn 1 \
1g8dw3jo6hpa 2 13s7f1jb690j0 1k lloe0pirxclr n mr1e0vl6x6p0 20 e05zlriusrnz n 44dot9p0tw06 7 bsirut8i5wu1 22 4w7ujmu56z6f w 6xg8ad7y6d6k z -qlaegdmahdf0 \
ax 10sgvswigozq 6xg8ad7y6d6j @18,4 31jan3s0tqpr 2c4jwk8a1run 1 1 37nd4ctr5ovk 1tns2ph4ageo 1 1 2v05anm04i9e 2veavl1npcci 1 0 5eha4rf7jir3jt @9s,1 \
1j0oy1h2rinl 1 7fx4jdiit51c 1 1g82leghvrmt 2 13sg0uv0kv8ya 1k llpat7z86uzc n mrbpg9ul3ggg 20 e06we9zb2a1k n 44df5uoja365 8 bsnb4rprciug 22 4w5ysfh4960w w \
6xg31wb4v02u 11 -qlaegdetkfa0 b3 10sky2q8vp8c 6xg31wb4v02t @18,4 318dbta92iyn 2d16yxpj8eqk 1 1 37kb8icynbv4 1tx35hgsb5t2 1 1 2uyx4sepa98h 2vhvb9upyajw 1 \
0 2hkmjo1mha72j1 @64,1 1j0znz54sct5 1 7fx2c44peqdf 1 1g7raqvsrgzz 2 13somqr9f7k2k 1k llq7lnp0rzs3 n mrm0xclenijp 21 e07t6pp3neub n 44d5ihq9lwit 8 \
bsruen4fqokh 23 4w432ph4jcvq w 6xfxtj6uev0x 11 -qlaeged95152 b4 10sp096uv7vs 6xfxtj6uev0v @18,4 312wju2jsrjt 2dhid08qui8v 1 1 37isaohrw966 1u1qnhudog8y 1 \
1 2uyb1w19jpd5 2vjniqp84p1n 1 0 6y050sc2ja4qxx @2g,1 1j1adqxad6wb 1 7fx04vibnw08 1 1g7g04v8we7x 2 13sx8p6stg3ad 1k llr4e0jant6c m mrwcg2cdlnb2 1z \
e08pz2jdj88k m 44cvv6vmr1vf 7 bswdofw65zt2 1z 4w27eglxuive u 6xfsl9soiq7v y -qlaegdhk4r0f ah 10st2cc8garm 6xfsl9soiq7u @18,4 30xfoxktwv77 2dxtno1yf6th 1 \
1 37h9cwud0ign 1u6e4l5xtq28 1 1 2uxoz0h6p1dz 2vlfpyilh2le 1 0 2b6avn8iw1w3v @c8,1 1j1l3bimdoun 1 7fwxxnx1bzls 1 1g74plsg590v 2 13t5up3tm9bhc 1k \
lls166i0q3ux n ms6nz5ssh6ve 21 e09mr8i3lix5 n 44cm7zazjl00 8 bt0wyisdz1u8 23 4w0brjjkiflp w 6xfnd27lzj4w 11 -qlaedta8g0pp b4 10sx4dnyx0qs 6xfnd27lzj4v \
@18,4 30ryr2ttj5n8 2ee4ux7dcmjn 1 1 37fqf7dy5geh 1ub1krg24utp 1 1 2ux2w5qdjwzo 2vn7wxaztrhp 1 0 7xq7mdyxw37mtfp @b0,1 1j1vssyafvj4 1 7fwvqgj1in09 1 \
1g6tf1egk7u2 2 13tegtqzyuhyz 1k llsxyhx6ir0m n msgzmisr2r1v 20 e0ajjjx9e62u n 44cckrdp80m7 8 bt5g7shca4hu 22 4vyg6eijw54j w 6xfi52c5qipx 11 -qlaegdp8pdbd \
b3 10t168l70z0u 6xfi52c5qipv @18,4 30mhq8u3tk0t 2eufyrr6z31h 1 1 37e7hk3rgcth 1ufp00pbz7o9 1 1 2uwgtbsqy0q2 2vp03n2l0yzr 1 0 28a383biqtwsbp @8k,1 \
1j26i372frq9 1 7fwtja672j0f 1 1g6i4jyjwad5 3 13tn2zvgj8ezp 2b lltuqmfsycqu q msrba9akyos8 2j e0bgbofvtrt2 q 44c2xmqnvpvw 9 bt9zhce63law 2c 4vwkml5gow5c \
10 6xfcx496wnjj 15 -qlaege83uk3h cu 10t581pb4s7q 6xfcx496wnji @18,4 30h0mem4xnis 2faqz7rmkxic 1 1 37cojyz12em7 1ukcecycpnbf 1 1 2uvuqio7p207 2vqsa3tiwrb9 \
1 0 12bvka3ase6zxr 12s3pk9ffm4vo5eo53b4 1j2h77l97l0g 1 7fwrc4klgjuj 1 1g66u41x3n0f 2 13tvp8jz6mkpr 1k llurio5d9s0s n mt1mznrnlxs1 21 e0cd3q5g5730 n \
44btak6h0x00 8 bteiqtgoliq8 22 4vup48ta377k v 6xf7p9x9a0t6 11 -qlaegej4t5pc az 10t99rhlolpq 6xf7p9x9a0t5 @18,4 30bjfj67yref 2fr1w9avemsg 1 1 37b5mfyz4pp0 \
1uozrs7poi1o 1 1 2uv8nqcomr40 2vskgbjzb1n4 1 0 3a18gh2043sqj @4w,1 1j2rw64mtlpw 1 7fwp4zqb1cdy 1 1g5vjpox5eeb 2 13u4bjsawnvxd 1k llvoan0t5xaj n \
mtbyqpxp9s6v 21 e0d9vp0w1ccr n 44bjnjpfcrxu 8 btj207se2x37 22 4vstndetio44 v 6xf2hjbs3624 11 -qlaegdzcdj4n b0 10tdbdyjtn6j 6xf2hjbs3623 @18,4 \
30625liivyc5 2g7cpwf4mrfi 1 1 379moz2tsauq 1utn4ai07lrh 1 1 2uumkyu2kv6g 2vucmaa41m50 1 0 4x9ud1xdxwhn19 @14c,1 1j32kxhs90ya 1 7fwmxvx3idga 1 \
1g5k9e9rlhfe 2 13ucxwi3pudre 1k llwl2f0bi8nf n mtmai5wahed6 20 e0e6nh0ednpn n 44ba0midrkwz 8 btnl9w9svs64 23 4vqy7tkkabqe w 6xex9uiyv5g6 10 -qlaedu3ly523 \
b3 10thcymb7qhi 6xex9uiyv5g5 @18,4 300kskn2i34z 2gnng56ldzq4 1 1 3783rk9t63pv 1uyafvttm9z8 1 1 2uu0i84ad677 2vw4s002y3y1 1 0 8tw7ak5tefecz1 @qw,1 \
1j3d9kd396la 2 7fwkqsl67xy3 1 1g58z2ysuy4b 3 13ulkcv1s8kzn 2b llxhu8b1kxzi q mtwmckpdt8ks 2y e0f3fab4gd1q q 44b0dq6j94r7 9 bts4j4sw3bnt 2c 4vp2tw10sqde \
10 6xes2bfwosxv 16 -qlaedu4b2qi2 db 10tleefhhzcs 6xes2bfwosxu @18,4 2zv3cfjqdsrf 2h3y2zngr3s7 1 1 376ku7j5eyn9 1v2xqk7r7bua 1 1 2utefi78th0r 2vxwxgq1u16f \
1 0 7ueemzu230k2vsp @7c,1 1j3ny2r49gmr 1 7fwijpqfil5m 1 1g4xorri6szx 2 13uu6wvlqxpv1 1k llyem2yhtq9n n mu6y9ywwi21b 20 e0g074ykp5bv n 44aqqupfpxqn 8 \
btwnrx9bl39k 22 4vn7hkrwtraa v 6xemuy372rtj 11 -qlaegexgkql4 ay 10tpfpdnhzdh 6xemuy372rti @18,4 2zplt588tho7 2hk8mfvxqzky 1 1 3751wwu2nmn3 1v7l0boe925b 1 \
1 2ussct2urlc6 2vzp2og6iqy5 1 0 41zgahflm7p4jx @c8,1 1j3ymfb42etb 1 7fwgcnmx0bg4 1 1g4mei3i08jg 2 13v2tjgcru5x9 1k llzbdusreurb n muha91bvlttm 20 \
e0gwywsua9tj n 44ah41b5hvr8 8 bu170mwo5ohk 22 4vlc6qabluy6 w 6xehnoh2x9fr 11 -qlaeizi90lyg b4 10ttgx0hno22 6xehnoh2x9fq @18,4 2zk46oo6rai0 2i0j2hy7cn0z 1 \
1 373izo5t0r9u 1vc8968c19cp 1 1 2us6a4r11dp4 2w1h7n6mthcl 1 0 2rf4siv7ekfketf @18,1 1j49ahzdmsma 1 7fwe5n4mjeex 1 1g4b4e8zovim 2 13vbg5bd4ltty 1k \
lm0857dzzdr4 n murm5urdtmq1 20 e0htq9e2ustc n 44a7hdnarw3n 8 bu5qadbys0ws 22 4vjgww7jlirz w 6xecgcnknnqc 10 -qlaedu74uwax b4 10txi5xxuv49 6xecgcnknnqa \
@18,4 2zemh0uzr00c 2igtf5wgh601 1 1 37202hhkmwl2 1vgvh3w5t7lh 1 1 2urk7h7ogpho 2w39ccxkjbh2 1 0 1kd37l2dysqp0u9 @64,1 1j4jyivex0s3 1 7fwbymjlxvum 1 \
1g3zu7nvvmcz 2 13vk2x0au91g4 1k lm14wtkwn414 n mv1y89ege208 21 e0iqhvkzij3c n 449xuoevgovd 8 bua9ixgadugx 23 4vhloz2w2us4 w 6xe79ai17gbf 11 -qlaegdu2x5fo \
b5 10u1j6yo6aum 6xe79ai17gbe @18,4 2z94o4rxw0cj 2ix3ofsvzsfi 1 1 370h5cslmj0d 1vlio4ogtopi 1 1 2uqy4ugpvgyb 2w51gtp5h7er 1 0 d6msecade8jo9 @1hs,1 \
1j4umb9kxjg6 1 7fw9rn9lqdby 1 1g3ok5fv667o 2 13vspp3l498x9 1k lm21o4qxit9d n mvca9r3sffnx 20 e0jn96r0e8bl n 449o83o3zy99 8 buess4w86jd5 22 4vfqi7tknna1 w \
6xe2285puead 10 -qlaedu25gx3z b4 10u5k7pr323l 6xe2285pueac @18,4 2z3mrze5r7lb 2jddubpopubw 1 1 36yy8a243za9 1vq5u8luay8f 1 1 2uqc28i23l5q 2w6tl1hjfy91 1 \
0 1kenk8m9iar8ge7 @2g,1 1j559z6ae4bf 1 7fw7kogwv51q 1 1g3da3cal91v 2 13w1cku1r6np7 1k lm2yfh7cjt5y n mvmme7r08cgu 20 e0kk0j7ff886 n 449eljspuu4s 8 \
bujc0whvlqsn 23 4vdvd2iaklzo w 6xdwvbi8oy09 10 -qlaedto0adc8 b3 10u9l3n5hdd0 6xdwvbi8oy08 @18,4 2yy4sjomcvjo 2jtnwtp1ervf 1 1 36xfb99c7id5 1vuszfovgrfi 1 \
1 2uppznblz00t 2w8lp0aw883j 1 0 1ysj2cbmtxwx2il @h4,1 1j5fximjharu 1 7fw5dq5cfqh7 1 1g3201c6nmyr 2 13w9zk8i8duz8 1k lm3v6v10rcqv n mvwylobdsxt5 20 \
e0lgrx13mrt3 n 4494z0ruo380 7 bunv980m5ped 22 4vc09j6jfj5c w 6xdrokkufytm z -qlaegedqqify ax 10udlupy80bc 6xdrokkufytl @18,4 2ysmpsm52itl 2k9xvxt4s5fk 1 \
1 36vweadi19c2 1vzg3py5idb4 1 1 2up3x2xaboal 2wadsq5dmk22 1 0 6zkxeczw7q7r6v @18,1 1j5qkuxecbq0 1 7fw36suvk6l8 1 1g2qq2aan5bu 2 13wiml4abqkh0 1k \
lm4ry1xh1141 n mw7atinmbst5 21 e0mdj3xjwg69 n 448vcl170ury 8 busehttdqetb 23 4va57ayiv1c7 w 6xdmhvf0w2c6 11 -qlaegfbs3yrv b5 10uhmk0muyj1 6xdmhvf0w2c4 \
@18,4 2yn4jp5dkr5e 2kq7ro45hnnd 1 1 36udhddtp9br 1w4373e9mimc 1 1 2uohujazzlk0 2wc5w715fc97 1 0 75g3dg1ggphiej @3o,1 1j61801rqvs2 1 7fw0zwlr6xj6 2 \
1g2fg67yf4j4 2 13wr9ngcu2cf6 1k lm5op1st1u8g r mwhn1pk8q53e 24 e0naa3svx9ao r 448lq8lv3kui 9 buwxqq8bcd48 2f 4v8a6dnwastv 11 6xdhb7ywrbzz 16 \
-qlaedu6kospw cm 10uln7ko350k 6xdhb7ywrbzy @18,4 2yhma88tt2xy 2l6hk0oa53hk 1 1 36suki9jbffd 1w8q9k1szfwe 1 1 2unvs0gnss7y 2wdxzeydetu3 1 0 e25yk2wdbx3qkx \
@zg,1 1j6bv22rpfku 1 7fvyt0jpeya7 1 1g2468tf7vst 2 13wzwuk49hr0r 1l lm6lg77ekfhj n mwrze7x6vjrz 21 e0o7197hfujr n 448c3vsyfa1b 8 bv1gytcd3v3k 22 \
4v6f77msx0ys w 6xdc4s869lm6 11 -qlaegf1503gm b5 10upnoqxwr8z 6xdc4s869lm4 @18,4 2yc3xcutvq35 2lmr8zjpaea4 1 1 36rbnozuzklj 1wddb3xcqvgb 1 1 2un9pie6l9j2 \
2wfq2dx7d4yx 1 0 gnwr4zag7gnjmb @s4,1 1j6mhvkzxfwt 1 7fvwm5sznhkb 1 1g1swftvw9fw 2 13x8k20rb7t0w 1k lm7i71fe9a6p n mx2bprq8d9gt 20 e0p3s3fh4p8x n \
4482hnj8ufu2 8 bv607k9gz2xq 22 4v4k9710081w w 6xd6yc7rbfzy 11 -qlaedtc4oa1u b4 10uto5pxm4ws 6xd6yc7rbfzx @18,4 2y6lh1xk1dy0 2m30ukslflsr 1 1 36psqxk0tdl1 \
1wi0br1i21ee 1 1 2umnn13h73jt 2whi53xt28uh 1 0 hq89tjiwi6ikor @10o,1 1j6x4ndeb43x 1 7fvufaz678r4 1 1g1hmk1srrft 2 13xh7fdd5vm64 1k lm8ey5eqmrtx n \
mxco6z698ndg 21 e0q0j7eti6w5 n 447svdna6eyv 8 bvajf4hlq5av 22 4v2pd32e1de3 v 6xd1s5wzefv5 11 -qlaeizo2uvkr b0 10uxoer92gq8 6xd1s5wzefv4 @18,4 \
2y12xaf0l0kf 2mjacsh50waq 1 1 36o9u7x8wetw 1wmnbheu1nny 1 1 2um1kkkggd65 2wja7l0c9zp5 1 0 9z20dk19v692fh @y8,1 1j77r3xsks4j 1 7fvs8i0rl6o3 1 1g16cvk5aahn \
2 13xpuqvhe3not 1l lm9bopux5cod n mxn0kl6apd0s 21 e0qx9rv00rql n 447j9aqq900y 8 bvf2o30nbg8f 22 4v0uhtlb0nb3 v 6xcwlvd93x5e 10 -qlaedto1qfli b0 \
10v1oqoc2z4n 6xcwlvd93x5c @18,4 2xvka191tj3t 2mzjrmnigkky 1 1 36mqxk2rc4e6 1wraab1xty07 1 1 2ulfi4t1763n 2wl29t4ys2sa 1 0 3x6zhimhn2734nv @3o,1 \
1j7idiscnlf0 1 7fvq1ozajspc 1",
  "1g0v34a53ecr 2 13xyi89ipmgq1 1l lma8fk1vbdm4 m mxxd3urkwvwb 20 e0ru0m1y6soc m 4479n682x6wr 7 bvjlvuxa9h6a 1z 4uyzogmi0ie1 u 6xcrfuio7hde y \
-qlaegfa40k8f aj 10v5ouo76jc7 6xcrfuio7hdd @18,4 2xq1j9dbzjej 2nft33dw321q 1 1 36l80xzs7tus 1wvx87zeim0x 1 1 2uktfpt49mvc 2wmubsbuc2eo 1 0 1rqbakvy3j5gsl \
@64,1 1j7szp4bzn77 1 7fvnux97d8x3 1 1g0jthfk9z7k 3 13y75q03jjuls 2c lmb5630uffvj r my7pm5hxlvzl 2l e0sqr50xauxr r 4470168xm0tq 9 bvo54aqt2jht 2f \
4ux4w8vjp0yq 10 6xcm9tdnbr9k 16 -qlaedts4173b d0 10v9oyhgahsi 6xcm9tdnbr9j @18,4 2xkioxpd70r8 2nw2b6qg6wrc 1 1 36jp4dnjmq8h 1x0k587t6v6s 1 1 2uk7dbkmhwti \
2womdil4pdwy 1 0 z8558x5z7h370l @fw,1 1j83lse5jc3t 1 7fvlo5q1cv83 1 1g08jt82e0fy 2 13yftcj8hn61o 1k lmc1wrl5km3p m myi28sqv0rt9 20 e0tnhtl8g15x m \
446qf5vk6wb1 7 bvsobx50bpm4 1z 4uva5s4d1zpi u 6xch3zycrzf4 y -qlaegfegylmw aj 10vdovww5s0b 6xch3zycrzf2 @18,4 2xezr16hczu9 2ocbfwrd0thd 1 1 36i67v19nvwn \
1x571brqxety 1 1 2ujlay3gq63r 2wqeezwznbp9 1 0 4jvit2vo42h76x @18,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k7 .ordinaryEdge ((StaircaseData.B12K7.ordinaryEdge.cells.drop 0).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block000
