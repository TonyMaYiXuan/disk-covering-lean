module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block012
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6918, String.intercalate " " [
  "g kx m8 5v 5k b p @4,2 57 4g 2j 5k 30 1 1 gjdgxs 1 23r7uz 0 1 1 5yc1s @9,4 9 0 2 1cb09 89oqgw 2 bt4tv tro8w @f,3 7 1 0 2 @i,2 2 9tuv3 0 1 6qbwt 44ud8g \
1 48vuv @r,2 18a55 1njchs 1 36l8b 3b2ozk 1 3z8lz @c,1 b 86vkb @9,2 29wtdv @f,1 4 @1c,4 0 @3,6 7 1 gjdgxo @c,8 89oqgu 1 1 44ud8f 1 2 0 1 5 2r88tm 1 37npbt \
@c,2 3dcoq5 5ighn8 1 17 @r,2 7 @9,2 7 @x,3 @o,2 1 @f,2 @x,4 0 1 @1c,a @3,g f 1 gjdgxt c @i,c 2 @3,5 3 0 1 5 0 1 a @c,3 1i4hwj 1 1q @x,1 1 cl26gb 0 1 \
3ybaa8 0 1 4 vc2sb 1 2 19sq85 @10,4 8 @i,2 @u,3 4 @13,5 @1c,6 @3,3 @2o,n @3,6 8 1 gjdgxp @2o,a @2l,6 c 0 1 1b 0 1 gjdghz 0 1 bh 0 1 12 0 1 d 0 1 7 @o,5 \
@2c,12 1an8xj @7t,1 -19o90f @7m,1 -2yv43d @8o,1 ctja1 @7w,1 53wt 2z60w 2w7ub 22f6m8 -e2rl @7z,1 k 9 @c,1 8r50ap i -2lcmfpkv at26l7b4 r bervoy9f1xj \
eh6khz6sm4g j 23ppxldq1 xssjsw62o s -beo42moh3nwd 19a07y3igh9mo t 15n3jstps9pyjkmrvxb 26wg3pd5c13mswl7z8j 12 -882pwoet0hnm5yio wpznfowrh5d6eewn 1k \
-7sw0qlg3btepmqdc 0 13 -531funpsgqsamsxf9708d9v98gsy9ds wahdb0oj49izb4ocxlqcyirw3pwtzpl 1l 19f6uyx1hm9mo1l8im5dn1dbp0cwi68 \
4m2hbuyd0lxkh0o1uij6zse9q8uekj3 23 -cbl9vm1yamx9erpmela81rabe19rhts @6,1 1d -8tegxnyrpexhblp4a2n9ljt7y2t5f2l6hi7r 1bhs3yxaakiqb66l0f0q3yemvymnem6koyoqj \
1m -429zi58hggckqzoe2pmt9xuh5eu8bziiuhvk 0 24 -2ssw8wz7xiglpd0qg5stg50wbw39wz4f15a8 0 1n -13xtbrav59mrke58vbarkdna1jfbw4qx8tnh5cbuo \
16mjdicpjerk889jr3inbrutfxw6i4z40dgyi78lzp 1w -g874r9meaiows55p772ckqs7oc57h7osaj63sfz8e 0 25 -glore0ymisa1kw3gm716cpgufll1zmiful8v1ss4v 0 1x \
-2hfi2e4puwmxe3hyhzfqb1cmkkyq2j8cwvjby3vm3pduke6b4hbo 2i4gmls4a9w2kov3392dxfpka6j7r15aeg5pnqh8newr30nlk1sz 26 \
2mjiiwtly0di56ivzcph05lr9yv2977ix7cq2imea2po063dq0w0 0 27 -9738sk480wriwhpv6xyd2le0uelcpoddtnrjp77krfi0dj9pdd8ijtuey \
fg3hggpn8lpl92ujy38wagn3rtmxjax39kugy7utj267qj7uhxhxrugv1 1r1025 @23,1 rdloohf 40rtozrvy58g @18,1 4siyszx7j6szzy5mo @y,1 aa185ktb5tm95qpayli38kzeny7vzbi8 \
@x,1 eu1c25d8alhing6tdau1980lhqj1sgab80k5c @q,1 ltgnd8e46b80fi1p3rkz781ksn8fip08uosjrtb01s @j,1 8zup9jb7hiv8l617tbn3q2l8fqukzdyhitv59ibea3mlo3003gyyo \
@f,1 112fi6nlbhwgf3lox5kskuuz3cewu5h5aaaqex5ju2tzc42f7kiodk06jwc4jk 368ol2iawy78mdtyc9uqduo8xuvn9xabciiupi2bhjc53v1d2dbvbc7vk291fwjz \
7c25zifqabzjaf9vj3zimtvxjuit14g7eplb5crum4pyoqq9rdrdxbf4y0jikgkv82hs kx m8 0 1 -9a3usn @2l,1 1daax 4ng5w -1hwq7z @2r,1 1daax 9awbs 5v 5k 0 1 -g80e8f @8,1 \
1s1ewh @2x,1 nv07n @g,1 75z6ot @6,1 c5i9 dpts ycp uv4 0 1 @4,2 qzd jr4 2ru0fd @c,1 -5n135 4rgu8 -7multh @i,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 \
gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1ol3fx1785ugshvon 16i9gt9q5d58gz30g 494szcu1gd207yxy 5nyd7j8tbbfl51y5 1gg53l 117lb4 \
@da,4 @dk,4 31 0 5v 0 @a,2 e p 16 2 fvkbqx @y,1 @d2,3 4 52x4j @1o,1 2 875zoz @ct,2 @ce,3 29z4l @z,1 6 @f,3 pp83p @c,2 18i52f 0 1 64haz @r,2 iooyr 0 1 \
vczo9 @c,2 fohxz @9,1 7 17ur9 ntc74 4 2pds9b @9,2 2pepn9 0 @de,c 5 @c2,4 @cb,2 1pc5kt 0 1 26s6yn @d5,2 @cn,4 @ch,4 15 @92,3 3 0 1 cb1nqc 0 1 48bt70 @8b,5 \
@82,8 11 @u,4 @dq,2 44ud8a 0 1 b @1i,5 @19,5 10cuufj @2b,1 -1ejedl 0 265l53 @2l,1 tsq95 0 2c941j @8,1 e5urx @69,1 8k3 @4,1 o 9 q1v1p d0qvka i -6irqwdon \
81cl9em8 r 7x72u1djrtjb zw19njt2rhmo 19 d7gic7bd6r2oddj4dbxq1cuszcdramir r2nmevno8hrd838nlengn02u0yqay35ds j kt6lxw1ckecc1 9hsxe28ue902o s \
b25xv923ndwcm48n3 4pl1314e1whyfmoe8 1a -d5nx7tjfxbny515gbwwx1jkpw5d56o8cmanmr tis12bt6hewgamo2kfvoi11799il1uq7ivlds t 8zwtdsiiitlovmh7hktlf3x \
12nrdwecvm2pkuwaaw970tbg 12 -3fg4ywvx33j73rt5vytc 5rse8iqwaoqf9hl814pz 1b 7tc8plkoyrt5xwez5zoueha84w2z8n9okvusc4kcuhnn9 \
jfx8i17add4ploqxof69k45ul832k9a7dw46eeietdwps 1k -1t7gusx3qrpf8wmx2gw0 @6,1 13 -574awdak36ew57o7hs3t62y0joztl2vzvlz40 \
53ppcdio2vn1287zc6v06h0nudwtjim4mibyp 1c v1l1ag1f0wamnhp27lqvpp04mj40820dqoccxu69vwt3kwooy0tymfn9i0 \
1lqsfpub8b3lbfe9qcxeep00bzm54dn11j2mdsx7qlb0wibxfdlxev2k9ld 1l 11um5rb61io6j8kdix5wovtetecwfonf162o0 @6,1 23 -36kvxxnjsjk2y6ezkt4sgtp6lxs4v8xxkecqo 0 1d \
h1kc3jmt72b662n4ho593h834786qn2ywbei5b8lzovhn4v2d8ukq4jplrs2pbm91ud 11ie2kubfh91m6g0iokbady4irsy9yxo1wq68x71y7j580rov5yofbyi9uuzevd7sv1c 1m \
-51icmajfaw9bj1kah8vakke22kauunotv4uf89hc oxca4vip52thhcq00s8tzz9c26qwv5lqeslr9wxn 24 -1iboagma0rfuwoubill1g8lobxh4vtq2jqjle77thc \
3pmquc4z8s842q17e47fctw11nq6a711ilbcn85kcb 1n 23lj4fs9nr2lvkkggkaasai9naqjnc38f8z4rmu83p5szdocnfq8seuphnla00mj47d27yqycmrigclipgia6hmilg50on0hri80 \
6enpr2t6d7s9iz4dnbl48m4sj4kne12g587q6krf86yuz6uf0fwbf62alveqqp3q5h2i8jdeyxjdf3oplrgbwn1nq1q7u9y8xn6z 1w \
-s43iyw7r2kzopzh864u4zjr3pum0sjk6seh0bj27jvsklwdznwjvfrw64m9tuo4fc5bl9n6kz4a65yhvn2xaibrr2p59mngxn9c0 \
18um09jo8kihuotunj93toaxjpw0jq7h50li3a1bylcs0ubwx33a7y6g293v76vq32bhjnrlwsirlxpsz8c6bchbm2c3ivxnqjict 25 \
-lhvawymlx267a2rjb0fc1kwce4kkmezw5h96e0np8u867h1sxcxol84y3iomfwtj125ocvxzty7fwy34gl02dsgw3v3sz5s00 0 1x \
-40xcyvitcpmjq8fcmla1gn55dmi9tw0nqpqclytdkd65ji9fnk61an42xl8tfrz7ia5ydqiakn2x5xqfgd5s4050n0ww1mpbrunqeokq5tm \
4k44dwzamn68v80ma1l028d8gjs9zrfc0t51rqa5l72rl72tbulh7ec02infhjtl68w9uscb783nm8cyrerf0k24bfn8he1knj39v3bfiih 26 \
3wbhmw9ohn7g3ekr2k92fq8i6ppr3ezyy8iu1ew8819tyqkzvq9pazbdzf4r5qi4wk7xpltw0fo4lsb1lrgsa9yi24b3tmp51ygi9x37k00 0 27 \
-5gg6lecxdvwuleqek4cwq5vouglj5mm0rtg8xei2ahsixfgw61cva9pszf697070u1zt3jscsyjen1lttl8l8ma2ulzr2ilkxm1w46ix0gwe22o0 \
8zonwl2y0c258winbady7alsd08cwv2j9ewpb0wkm9xcr6f7w39lviibwl6bde15g4jfwdg6pcnk0wdiffu7rfyz5ewdooj8toy3mfxp462wl5jv 5mhy3 2dqf4 fdpzdf5orel 5zc7lxaugkxs \
@18,1 o8ch4rzrp1oym13k9qtc @11,1 1ofpisyod7fla8o6falssj4zofreh0c3vpzfuo b4w8j0exqcoc863m6cma2ho34z6iul34jry1xogp0x \
2ceaklhm5slaxaovrh27xvlg8yrccp7qqkrxt4co7wg @n,1 cfvtdqd7m4fgnungbdiz6m2qjtaetk7ymn8nn8uqvhlj8bvq20q1tchxc8bfqjlyc89um7462cws4u7nccqx7z7w7qqjqwvwiilmo \
@j,1 421b7hlfq55p7kgjxkmzmfg3hy0ktz8rk0yr1buobk7s3d1rbzixiwent7l8a3ajzky96ktc9xmygdg5dho0z2hgpgn2on3kjdzfmwva1qujksg \
qz1zpr8u106fqpjxxv5ulvtd30p2ql7ls8q3x2pputs29j9no9stmjizpriy463gcdmbp4ck41yo2p4jabinabwxg8p521lqh2uavbt3ci8prgnl \
1xsk9ts6jmmnn72owax4yj20afyarpy46f8ivskweaykwupzoxbunq15esq6o4rfzylk4oenpden6e0ku3d732pxxx79dy6aiw20hk7x11hwy2tpqtekg \
7zdb6awhcjbajnl2md1zs01c54c1zaqej5zkmhug8hheumvshhclz73pg89pntvu6eezxgndv42xcv76xz4dukad9f320sby7nuwwruicknj0rhu0s40wo7gx \
jrw4rimsr4qpdjitr3wjn07owh9zgbydmfghqz8uvqevyivyn7mk1gjdy0nid41r6yx78ltpvowuyygmmrq3th8j00cxepesf043kvgwggr41n6lvg6ykzk5ytr0g @8e,6 -1s1ewh @6e,1 -27ks5p \
@2t,1 @4,1 @6,1 @8e,6 -1daax 4ng5w 4eshx @37,1 16a1h7 @8e,b mu4nf @o,1 @8e,4 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v 2bg3uyiqeabpqt668 \
6m386i327vfeo33nl bl8jaslnzfmkq1uv4 amjd4tnwlgbh6i3t9 99sffu2xl5auz8oow 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg ak4zo1 @16,3 57 4g @4,2 kx m8 31 @8,5 e p 1n \
1 1 @7n,2 81w371 @kv,2 @ly,5 3 szyar 0 2 a0jgax 0 @c,4 xenmt @c,1 @8k,4 wfciv @7z,2 iqe6f @u,2 324mr @ly,2 kp6uv @6,2 jext3 0 1 4uqg7 @dv,1 7 1fln7 @8k,2 \
q46gz @f,2 46f0h @6,2 @8k,d @h1,5 3 0 1 9 0 1 bh25zj 0 1 52bax0 @gm,5 @gj,9 @g1,e v 1 gjdgxn @l,4 7 0 1 96jkkt 0 1 7ctwbx 0 @i7,4 4 @13,j w @9b,3 7 0 1 \
5ighmx @aq,2 3 @i,6 @9q,7 @3,3 1hcl8m5 @45,1 -1khwln 0 11ldjr @3o,1 1mibf1 @6,1 2eih3 evu4g 4rbwd @d5,1 -zrxl @48,1 o 9 236r3i 1k91yi1 i -b1xgpwjb \
dw0heo8w r 1qjtid9irusf ac4a1hqhepz4 19 4lqv5nsma5m9pycznopndpzoz2955e9 c2c53uniz7ddq4iscyt9fx00axqu8xz4 j h6ph6knea1loh 8po4fph2ussao s \
e9fpifkte76tq4nrl 5ej5y4ttn7z1sh8n4 1a -164wzag4w1ls9s0urlbf61cwv83l9a397axnx 2itmzy0m8d8pbh0rh9g6t3jkmw33p1reluzgg t 7y9h7h202lrf3xsgzbrfw7z9 \
rqjtkf9wtlwll61csu56abv4 12 -5qsvrz4xmnxevsrlssg0 7gckd6y4zr9bhfaelvu1 1b 316294d4w6pmazjo1t2esc132ixqgimicml5t81iboy9 \
6h3nu4vvmbyq6cj87wgiuq5tvklfouo04vipy8z18b68 1k -28lqswumvr0lh3sqosg0 @6,1 13 -48vkclzr4crzdkqf37t2w8kc3tgtmd1c9fxfk \
5f16whwbe9y2zjucvx67vozczrhjoyfuytoy1 1c 3kcstdcfx986tga1fkhx16vq4hv22hr4k159oei48h0oby3sbnk9kmjo0 \
6bn4yf614sw31azf2b36oyqkafatfl3zbcobhdmhmggpvaopg4rvee271 1l xskh9f7xj12g1ubv4o4muzi3z31qhaj5ds00 @6,1 23 -3kf8lebc9c5vu85y2jkc4rl0jrmba3h3txr0g 0 1d \
4pdc6qzovu4w0qoaa48wvyu9qdjmngbxykqci693i95sysbpt2g1vq9lijpzoeew1 avww4h8wwspb8vek32swh85oc2d3bmgelr09iqx6j8qr9q6h6ljlr3olzvf2v3zwe 1m \
-m5ugab2y2ryezdl9xqedenqt6ibooqc5ctmjg6io0 2s9edziacv31isdwxqlwszdpv31i55175m4r9yafyn 24 -yo0cbawohr7qm2q95gcg0g8rif0mwx4hrvv6ila0w 0 1n \
1gqs00l9lk8ykqiannmmhhgt8u9fyc00xowbltqarstl0075hebsafsj353z147qntsrtahsihqpdqaavalo3jokyscs6m800 \
4yg9cq8gpkpckv3d91ddu220jbgg9zvkaln3vevsy58x17lhyegfl9s2iekvp2gpscw8w7llfhhgsm751e2mg5fh0hbatd365 1w \
-2zemu60vdjx8n13tsucjpty95gj8w3bbq9nifd7irk5z1mhayjjnexc05aoedt5mv47ilk79vmjwnrp9mg10aits6gug699ts 0 25 \
-24at532jtc9q24l4fik29ic0iq11ac0hovti5h44c5i3vzqxxnbfwmebdwe5iysuknohk5iqyg38xsl647upxdp9uvepkw 0 1x \
-300c2dsevgrlubacylo14b582dth7n3w6tdvn90qb5glghfvpxdooko280086cwiqmu5h11rvb8qpvxkezez59zaoqhfo2xhpl3silex \
3c6h67qf5giael06uiuvje8kliiv84e0dpys5hydqdnv2pokgulbwkv1m3xbhwjcg13sh6mmtvux0qisk45ddi254dfl0qypmd30r9og 26 \
1mbrtjcjskw1hqo9z6z6fx3ipzzupdmpxdg67ox4rhj99pexzfoybdnsku3nm07p9x3x401v5f58riew1gyjupxlkpb8vsjmz3d5fs0 \
1vln5qum0tjacpbcuo3v8nrbl3o42bgvpputc3cl836o89y2ih7hy2qgnophptjvr0mdrnz8cb652nx2kbc0ruepdpk0ko60wtuy6c7 27 \
-1k1bowqrp14ewc05w2zf84jtycmjwe7kc5bw988gcw4ivr6wwhziua9h80cklj7bq9qe377r0cv1o71e2m0dfk0u2d4vmehrcmisep16hkilgcg \
2i7qowjqhsbtci3iubl91tgyf8gs1l1dh52kznng1lm9hfmur3bjiem51e0ho13na0ju5athbjuvjbdkfhcz9chnsffpra7knuhbe1gyka3oimv @1y,1 @29,1 zad3keyyyql cx5cjv63regw \
@18,1 zkvdj9puln0pf7vv4utc @11,1 1g17q5y6unv6hwasgsbo98wym0vyn7psng5wjk @u,1 hx3j982uttmrm07zqik2pc2irerndvovera8q1hlvk @q,1 \
16wmuou6tvd8ok10mtp5twp0o0nbhakrq12r0fl7dlqaxtv4ohlcv18opuw4tjm15lhb5x0rr2ir4g5oh9zspckrxnrldnmoe8 \
5msxh8ju2glv23y2k0blpz9yrb0c6yen55kg0a1ro9k0otu7jfmhu87dz24h5gnn91v5azxp0xif7zr7oy02bj8454o1q0i2qhkuj0l \
5anp3pqa937wlf71ihce2sp70fmc59e22s8tg06m523h4rnaib5fa9xw3eyadw547ck0n8yg45277m4g0ahz439o9ar3ybtpxnjzl9vapq2 @f,1 \
6c9mw8713g07u2rqx1m2ju0y1zrua78iugwuhsuk1c83tmd1aez6gdrsv4ggbj3wq5kupddprwr2akpy063bg6hw4b82tdtf0v64d5mmvxn6apvyebk \
3tr4f1clyvlwtrnstaqmnguf78cb7mbs2ckhn2zr401luqcjyxc8bb98n9tiqfq2gevmaxe3pjvpx5vyuky0pdky1ecz6it99nrxouy69tfvz4dlh9n1xv \
9ipep9mo2zz253bde11wmeljtmcdhx6yhk6uywvmoldmrce70gsl2ugxun1nbyb03df8iumgz5lz4nhb1d3gnn8voz7pkomcxt2tuqc9hzjj8accd00q3umvpc @9h,4 -gr6gjz @m,1 -1lt1bn \
@2z,1 -ap6yn @4,2 @2v,1 57 4g 0 1 -3m9dx9 @a,1 -2667vh @8,1 17p7e7 0 1fzu87 @e,1 @9n,2 @9v,2 0 1 @9r,2 @8,2 @9t,e 9y48f3gnaasy98yf3 @9t,5 @9j,4 97 b4 \
@6,2 b p kx m8 e9 b4 1b 2s 3b 2 t71y5 @9q,4 2 1d8u73 @v6,2 1 0 2 2c4pyb @9q,4 7 1 0 4 2fsql @92,2 i5kob @9h,2 4giwl @9t,2 312px @9,2 d5g2p @6,2 d5g3l 0 b \
2jbn1 ilsnk 1 14l985 @i,1 @9k,j @v9,4 @88,5 1h 0 1 gjdgrn 0 1 2g 0 1 k @a2,5 @sr,f @qc,q @3,6 g 1 gjdgxr a @i,c @1i,7 5ighn9 1 5 @o,1 @a2,4 d @c,3 m1tyl \
1 2k @c,2 fcxh @i,2 5i14mj 0 1 2m @9,2 y 0 1 h 0 1 b 0 @u,4 2 @l,2 4 @i,2 @19,3 @1l,4 @9,2 @tl,y gjdgxw 8 @c,a 89oqgy 1 3 @f,1 1 1 44ud8h 1 7 @6,2 d 0 1 \
8 @9,2 43 @9,2 gjdgl7 0 1 3v 0 1 j @r,2 h @c,2 5 @6,2 @r,3 5 0 @10,4 @16,4 @f,2 @20,b @60,x @3,6 g6w5z @wc,1 -1vo7al @91,1 -1laynp @8u,1 2fnbn ntc74 \
1lmyf 0 zmzez @8,1 -6v4d @wo,3 @c,1 6r3a4m i -6digbdb c05u074 r 1knm9cd6tpq3 33oa6yeutvr4 j 3yuzseat zi2p116o s -12a5n76nnp1cb 969koqpnoraio t \
3pizebv5x2lahlyt0ez 8pgah16c2vin8i834i7 12 -e18y98ie2vm680 1hwtcs765xeh96v 1k -1rnofn5mydu9wqo 7hk2rwzutn0e9yb 13 -tdf6mg3wb5wc90dpn7p257sz7qcrjls \
1y3h436x13yydy521jflq6nae2ze7s0p 1l ofx2lji0lk9o7g7q12t4tj7t25oipz4 0 23 -nsmlq4z8p9tej8grxmehy8tfdp396gw 0 1d -9hwpn6k9sgp9m15tbr695kg2lmi6ibcrgkx6 \
1tfmwg99liv6deuzqnw7vgrhd7sof8nuq3i7t 1m -2w4mx98h7s5qwts6nckfz3h0dw4y0t24cr28 0 24 -655dxedol11ojjurb1y5i4fqgzuwsnqpcwe8 0 1n \
-s7tbl5s92txtjd6qlb3otclwkqotix8miqso6gao 1lmhvadsfbjcd2bkdthpo5wnzxa8rkoqpsau8xraqz 1w -m1159h1yg5wrfmza7g8mny0udqdga9apcx2k0ex6c 0 25 \
-m3pbwih7m1cdfgy0yl8z2ul2fuhfftj4ep81nrcx3 0 1x -3eeltat6724rm8duray1a6xhfsay6gvrd107l6r3xrvzicfbqrbf \
3ik76qnryz68j0uf7wlb8bk0yh3tzqy2tpkpg5iydyjk2q78l2vh 26 3j8hk5yoeikg4j2dcvz6426rtuxv3b96cjakfrusgyccv88lwjk0 0 27 \
-25w4l35qb90as45sukrjs0f28bkcetevl9c8edlcb7grvnwb9p4w55oiq90 3nxpunkq0fbp0a88g5dkzcrm2rtuewbf98ffbg51e9gu5fim6gpr1qnmv5v 3djn2b @1z,1 jyx0ktx @1j,1 @18,1 \
5srdvjtgnts8ydc @14,1 q4tq94mx6fano0u5pn8zu8szvht0kirk @x,1 g3mu1j9ug89npzuwnaf76s7005rhj1zt1j9q8 @q,1 u25wxytlrgzo5vjnrfeumv1jdrkz3vvu8tmnyqd7nk @j,1 \
c5t1ttakwo6htnx1kb2dluz1dps0yr0d7qn7f1xmbnv7h5xwitlvk @f,1 8wimfcp8j51rkxf4i242d8avn997udysu13x3h7ll99ys5wzhl8fsrclzy0qyo0 \
5vk1mz8kimof7lq9mfjvhl2tj4gsubs7y3ymahor9y9klfdni5m87j8fxyo3gqkrbp dx72d8aya0528bmbdz4xtb1l2wdkpenqibr82mk7epp9nu5xa4p05i21h7337hqrwpboxs 97 b4 0 1 \
-3r09x 2z60w d1ean @2f,1 -1abrd 5yc1s d1ean @cr,1 @om,4 -8zhmdx @y,1 e1yhv tro8w -fgzb9 @2v,1 1i1qdn @c,1 2cjd 3fgg @ed,2 0 1 @el,2 5n29 3fgg 1k6nox @i,1 \
-5nbkp 4rgu8 -1hjcm5 @w,1 @wo,8 mzljnxobmpd8wwx faw7hqjhrrsywsg @wo,2 4qt085 @16,3 e9 b4 @eh,4 1h 2s @a,4 e p 1w 1 @19z,3 11no0n @dh,2 @de,2 6 546g43 \
@wo,5 ciksj @z,1 @o4,4 ae79d @ee,2 1i7mz1 @f,2 5k18n @6,2 v6cdb @6,2 o5giv 0 1 2ey15 @1y,1 7 a85bh @ee,2 nq537 @et,2 2mzrv7 @1a2,d 4 @mv,3 1 3b2ozj 1 \
8j77sw @6,2 806941 0 @e5,4 @ms,k 10 1 gjdgxm 1 1 89oqgt @o,4 b @9,2 2d @9,2 gjdgr9 @6,2 a @6,2 1 2d1x9y 1 2 @6,3 @10,6 @x,3 @1f,d t @gz,c i 0 1 gjdgq7 0 \
1 5n 0 @dz,4 7 @2r,5 @qp,k @3,6 3n4547 @sr,1 -4y53 15v1h t7mv 5yc1s b5piz @5e,1 cefxx @8,1 2ihelb @4o,1 z0ql 0 o 9 kaavj fvwun6 i -440iwih 4ev4ifo r \
x37oz4gi2pl 4v5lay422hog 19 2seahbbas8svpyvh6u25iv2iwxcmd40n 6u0ea5mqfj5lk5fzqe7w5p9w31ohhyt34 j ehupdsqt5n5 543uco6xfs2 s gcbdhinxnx9j7ek9 \
6rkzqdyxovmthr0g 1a -5oaj2k3rpdzxcmx03y4xmkjrvw7b83q4jie2r 9i4bgvnkm5j5tv9aky9ma12peud5f8rpf7mf4 t 4mzy5n2sph2pk4mvizt411 ji51kkml2g2vlxunvokkxs 12 \
-6iw31hi5rxqi0i1gg bsk27ys0qas8m892j 1b bragfr0fmr987k4s57xxg03s6t3oeffttxk562ltx4d 1539km5aixg7764mopfkpxmte2u3vet1v06mepap053o 1k -ap29c1nkulvq06u6s \
zdo6nwc26wcpuor7l 13 -1h9s83yz1dav931271gum17feauvg5h3b4 133gxy0js3csfuneqkrliv1x017gpa28lr 1c io1q20soc4vxmi38bfp11yhcbjvnuaxnpt9diyht555gykle0tcw7og \
1ct6qm655pbavnyp0yie7m7sa8vsoa323yaqof5x0dj6xcxs422q3u0r 1l a9oz0x2b0znimcebfoyacx7mq2mo4y7sw @6,1 23 -igkrbzhpjlfnledger9899psipyhc1o1s 0 1d \
lp21p09sl2owy7ceayulhouiw0bzpy6nots3mg1v4tkcjo1i91cv76qxt4iwiz 165760tfl77lfhcobug6pxa2ffv4x9erpa47c5vomz7q9z6qpal8x53ef5clypb 1m \
-dhr6quesguszi0t52ieaq3z02x3qj6va50dtcw 1xzxk8bw50pbudi5eohy4nu3eam6ae9jde2auxv 24 -yarpqzy40ydb1832b20noqph7u13z6wjtowi68 0 1n \
1grvk28tjdzx0dzc427fvy1pkvx9uifn8ph9zmlqn0zsm9rk9dqdgmf22cj1h9ssvirjk14oku4m6j8gl49fv0ve7d9161r8cg \
4423bltj8qycdvhbxx22ey00bovf6g7m72of24xf67ed5aocf6n8jjfrlntrrnovp2egdmtbc3ve82kqlim5ggzrlnnp6tfwj1 1w \
-2ows0c7chwie6io0rln3fi0xt3z7ono139u421jxa6qhdw0fcotdydx9ob3cc226wye81apmu1v38m97so0md2o1gdasjqe6tc 0 25 \
-326nk1k6jxrbpsmdyyirrkjtzdhdxgusb51jrk9adfnwcufh4lmoszii45fe88br3wgl1pmz7qlsoiydw2tu8kfmg8jql1c 0 1x \
-88vusepjxi9pew9q58l6mmvyiwb3js88wj33hoy4wdukjer9ycgetpvg4dogsjghv4d4ya9d6jx6gm3rqdykrfj8h00g9i8a4xkxmntze \
993vj754vc1vyvet8036lrzmdr8yy2u6fbhncxhb5ofeieos332bw73ocfig2aihsqqqz8zzb05qkdlu9llyyn2ou3ntehcea9d12q98b 26 \
1610icc582mqlkxelp0xgi44bmtsxwhygrfjsmc3waqwzj3ozkgez10fkfdod8zs2qusuq3tgeqd8ela70qrckxzoz01ko09ybpvhjy0w \
1bl4i65vjwkua4hjlpq633zy1yqzukz626s8h9xbvo277rt95l0bzgfyc27s0bscttj8zw551kle2wsu1ddfa3ao4at477mcbr1v0e1bh 27 \
-3flm07q5zi59t48q4l4iq61uh8qzz0gj3st1x0h75xf53qvi098roh52olglpfea7lg66bmzozbexjwtjhrejm7i3x1p8rr66t18ceqe4bmlxq8 \
5mf2iunvg7izh4yb3vqdbyin4yozav5g4ef1unj8doikgnqlw9wlk0kn5ra3g4z55kf2pvhslb5bmdnn0vonyg0eusz1lqgatmq9rzme21bdcth 7xyfbl @6w,1 2k1x6c3gpw1 1tolhlsirxmo \
@18,1 39gvgd4jiwx7615yps @11,1 d66i0ace3b8khc88aqjjjfv6r4gt5p1rsw @u,1 hykzodkojacnava1beo5ri2gygjjzamzngt1mo0 @q,1 \
1fepfcyjgy48z2a4rsqbahnsyg79iou072rfferryw0tuy9m1xo180ehfa9jocvpdnkl5iu5k7azeju8uknr6i8yobjyrk1acqo @j,1 \
68z3wjcne4r5x9mtyifhayfg9kyksrzfbeayuuobrn8jg1xn918hrxz5r823t3y8eaisysj2oa69vewu3bcx3x6lx8upc23c5amnlhjmzd9ts @f,1 \
egmcmx8ug0aigg5o85a8gp223cbqy0n928ohnr7spjoals31l502jsmcft2jz8wnitqpzvc7kybo8eb4aiz4tx10ynexn4ils6oga08wc60del3nc3k \
8mvco6ylv28vvf0z4gfzpbaklawzobu2e6o5v2zyb9ut3rl4figyej0gbul7v44wcdscxr2zh75a4fmj6htiqmvezc2ai60s34t782uk5mg6smo1xs0iwz \
lcxvcy3r0cu8v0x5gvztfgboox9u6uj0f3tvkjxzt8vs1qp3jihorarom11kipwpfbk3bvzhfq3a9jo62z2zma3wj7mujqho5cxoo95ganepzqt8wz7hqfmwhs @ak,6 -e1yhv tro8w -134jmj \
@q,1 @4,1 @7u,1 @ak,6 -d1ean @8,1 -17aht9 @37,1 6g7jn @4,1 @ak,a 5zzvn @c,1 @ak,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 2lrob7vjn9v3k3777 @4,1 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg aw6s03 @10,1 @aa,4 57 4g 97 b4 1h 2s \
@8,2 @c,2 e p 1t 1 3 @9t,2 1zmvvxz @ae,5 @z3,2 3 3 0 2 2h873t",
  "@z6,5 fh6mr @aq,5 5okpd @5g,1 1 u8ewd @r,2 ba259 0 1 18b5kr 0 1 1f0fid 0 1 10q7j bwo3k 7 6wb17 @o,1 4 3p6x3d @i,2 qn7gh @6,2 @aq,b 6 @aq,4 @7k,6 @aw,2 \
g @c,2 77wdgy 0 1 1v3f2y @9,2 m @9,2 8 @8b,v p @ae,6 @y0,4 16iymz 1 2d1x9n @b2,2 11 @f,2 4 @bq,5 @b8,k u 2 @29,2 28b639 @2f,2 5dtmh1 @dq,5 @c,3 @r,b \
lk7n8z @3z,1 -cxuon @4p,1 5vfl5 @z6,1 dtmr1 @7c,1 4boefp @4a,1 uvysn @4,1 -1bv27 @c,1 o 9 5vfl5 dxs561 i -30e5mz58v 3tnvalb7k r 1xfq4u7kladh khndawzfqd4w \
19 ju6iy5s171kshhc0tm6u733b15iv4bhx 3747bgo8imfmvnihd0oyzgqmb0ivzsaigw j uwcac3iz69d47 dxma0v7pv0yf4 s 1wt379j48lqg457wn inyq1uxbnz1jwikg 1a \
-80kskdy5mhmks4n7nbwycga1tjzg7iahznngu5 bngpsju040pmktn16prbkzcqf1gm1x2ipx8cxs t 6qopukzemt8f1zhnh0bndhuz f3t8fvyqhxu6ux053tbvqak0 12 \
-gj44cu9e1g4gcimpbt2bk e3fwq44y67l9r343ucdar 1b 5aixbbi4hz2tnka6e4bsckxkolh1di870ufta46yvvbra7 bsc0i6rsnhdha130kt62s8tmj8sx9yss13h4p8k779qcni 1k \
-37kppgtvykvf89e195q0w @6,1 13 -pqlpy4s9uagmjxggsvuiwro6fb1cb5f4jlhq8 17pf1k36jo9pejcio0oera12nkj5bugmz3biw1 1c \
5er9zetsjuekogasxrpc8gotob8qfzcnjb8ofk8z40yf0xhywkufqydysxs awvg351bmv9wff1mmnavc39xk1ubjh8rhvrbayif2r9pk650zinbyba6eup 1l \
6f6rciy0xviyr2xx5wwupqnzqap8hb3c1kpog @6,1 23 -rfyqwxcfwac8ra9y0dzyq90flrp5kwe3phj40 0 1d \
1g0xgexesgrj0wcs05e6d8saj91h90fxqdk87zth2vrvpjyv4r0say40bqq74bxyk3sp 33y3voy01bjfu0qtzp7r0zhz8nk24gx77g43ib72c217y96whdlq9btq5e21r0fuur9u 1m \
-xef2p1hi1cxqiebtcfydbotgy1capr58davf8b7ny8 3pvfe2jambh7jubdvrevmyysn4x9hfjoj8tzq9xljel 24 -1582szyatxsomvam7g6zaah9x8puct98vfj0a3xdmgw 0 1n \
fld09klwpdqat2jtthi2j2p1i6cdp62e75oq0ef29q39a30u7efps0kf0nfx10jx887s3ps3yiwm97h2lap6fo8v5m1u65tep181s \
1p9bs9wfiawmfu14hvk2hatzb17yi6jfqhhn30u8pvz18fjqavuyrarlx7op632rlkq697ceb766cll0ky096w3in9slcq8sgvjlav 1w \
-z4fkny22ox557lyt8weocurnv34bafmgvzvlei505k8yaxzcjtw8uhe1tndztxj6d11czvsywp7kxtpmuohm1zpaatoh8t8qjitc0 0 25 \
-yakxbx70wohc138tkkkyrpe7u0ja0acm39fvx350hzzkdbo7z28iht5ppiehjkq8odomwmxa0t2r7p5dg856t8fapojhdlfny8 0 1x \
-5j2idu0tgsxzievqvcw96xpw2940cxr4bg432np2moa5eehahrkg1itygjorr5r88kvqmg9pwnixo3ywplahc5f7drkyvfb1bmjh2vcgyrdlf \
5p3o68qcjy086ulh9b8y9d0klxvdygk800hwb8hfmqoli3l35zameu41rowyn6w5ay9ljcr245m7firk4orzgsa4jrswkeoxt7m4mt66jzsy5 26 \
g7yuqxtv20xkcgh3vb968vvbexi8shzb1yiiauafil46f56o1ey0mk4q5lc0nmvvik3boop7by80by9fjggl6rg99nufk4gszdhicyppoj2m8 \
h3b0iq71nu0okjsfrxqus31pttm5vdoo01hoxpgaw81siar9hxvv8ic5b2qvxkofwussm296cgumakaoe2byecudnbepp82tfmudwfijnzeuf 27 \
-10mn7ia3out4osghvfsn8mgeh2gofitkr7ljlv2phj1xuo3rd26i9s5rosu6drw2z1zqv22zv785akifxqx36qrfu7pnya4jdpfzpbkt82mh0knn0lj4 \
1iw77ohrz0fszhgdfv0sfgi8oqkt8492c6s4gtvexuzpcarm6h7hpcfv8xuigzabg395alnd34tsxx28m0iz9n2w1khfpopltyu67t2clh0ojqtil055 @1y,1 @2d,1 bab7edrhphp 6eijwnt2nzls \
@18,1 1r7yelzkmc1y252gg7b0u8 @11,1 7vdjxakjt8h15u6ml1qy7wr3i3vwxiiqgne9s0 @u,1 k2tgdhk3ekoeab36qbp7kc307etmsdn19tp9vmmvhts @q,1 \
d3xonma5av9lz92w44y5eo4lxl83cnifgxobm9vl3jremi59ylelmlcpvbqpbafneh60helx3gjktorzjdbjd9ptues1wb3usmc2yo @g,1 \
cxf1k9dfcbn84mokxgpkaakr6525fbpl2gkqjlp00cojfdm20vu3312051q8bakxnlzus6z17eybvsbgtsupedza6zserq9c4ve5lpgr2bxmqb8jk \
4koln1hbx1beygd4bl2dadiq27qfocr70kcdehm8tkz40waujfmh41blqtjjexuyc9rfvsy39ehetr6pu1kxsx8o4pgb524thwiinf71sf21n8gjr0ff \
atkf2e1f5bor9ywr53dvssh2sqiydt1gjiumiwsgrtee9206u0cltv1yvar5z6idmopagaxr57e11d8ef9joohod01vlboz31sugz2hqfwsqb9lah6deflkw \
442z6wq55von5jyxn0xweg7w34t8p96x9dyzjjx892v6wg77g72odigz9861lrp9mebm8cnl71ep1vyr7e9op40k2dw5tkrsezvjyl8nn2ew1tfye471e0mjqj \
a0cb1hs9itm9nqvkiy76k13l4r9hx1gm9rpnwwx9v0wdko4smkarzx2pqkxvvn7jvkhmgimg4ed7nsn2k069ddwu2k1dclvlqm5iahb1ihypp7ua49c46k5mrnuwao @z0,4 -3tm87p @2r,1 \
-1fknqt 0 2m323 tro8w @4,1 @8c,1 e9 @an,3 -cq2p5l @35,1 -2kbfjp 0 7mxyd tro8w 23i63 evu4g @a9,2 @ad,2 0 1 @a9,2 @ad,2 @ab,e fgzalf7bghvtqa0d \
evibrxqu4iiv7ssg @ab,4 @a1,4 7v 8w 1df 18g 2j @199,3 57 4g 1b 2s 4v 0 @ab,3 201hl @92,2 5jeda7 0 1 2v 0 1 4ybt @9w,2 10vri9 @an,3 @k7,2 ekni1 @6,2 3 0 1 \
4ktt89 @l,5 3 @1uo,2 @62,4 @az,2 @7w,4 @19,2 1h @r,2 49 @88,5 1v9tt @f,5 bdzlh @f,2 wua4v 0 1 97y1 @1wi,2 ee5w9 @9,2 g4sqr 0 1 20lld @1u,2 @1b5,3 @1u,2 \
@1wr,3 1 1 0 4 4wyzt @7e,1 1 26o3qv @23,5 @3,3 1h 0 1 33 0 1 2t 0 @db,5 0 1 a gjdgzj @19e,7 e 0 1 p 0 1 16 0 1 24 0 1 41 0 1 97 0 1 xw 0 1 1gr2ln 0 1 \
f2maif 0 1 108 0 1 dr 0 1 7j 0 1 4w 0 1 3i 0 1 2o 0 1 25 0 1 1r 0 1 1i 0 1 1a 0 1 14 0 1 10 0 1 w 0 1 t 0 1 r 0 1 o 0 1 n 0 1 l 0 @12x,4 i 0 @m7,4 g @3,5 \
f @2r,5 d @3,5 c @3,5 b @3,8 a 0 1 p gjdgzh @fk,7 4 0 1 6 0 @fb,4 @l,3 @12f,4 z0sj1 1 n @r,2 t 0 1 13 0 1 1g 0 1 1z 0 1 2s 0 1 43 0 1 6c 0 1 aq 0 1 ke 0 \
1 1zp 0 1 4ammto 0 1 c8qk4e 0 1 3o5 0 1 10b 0 1 hb 0 1 ak 0 1 7a 0 1 5f 0 1 48 0 1 3e 0 1 6 @1u,2 2e @1u,2 22 0 1 1t 0 1 1l 0 1 3 @f,2 1a @f,2 @6f,3 12 0 \
1 z 0 @53,4 u 0 1 s 0 1 q 0 @73,4 1 13owbz 1 1 gjdgzl @3o,4 7 @49,5 g 0 @5o,4 y 0 1 a 3b2ozx 1 24 @o,2 8 @u,2 5q @6,2 3q 5ighnv 1 t7 @6,2 18w @6,2 gjd6e4 \
@6,2 10r @6,2 py @6,2 cv 0 1 j @r,2 5h @9,2 42 @2f,3 @i,2 2k @9,2 @80,3 d @1f,2 1k @9,2 1d 0 1 18 @c,3 @l,2 c 0 1 w @f,2 2 @13,2 s @6,2 q 0 1 8 @i,2 m \
@9,2 7 @6,2 4 @13,2 j @9,2 6 @9,2 h @6,2 g @3l,6 0 89v9o3 @bw,1 -dc4ln @dj,1 -3n42uh @4,1 1ni1b7 0 9dcv3 @cg,1 fzsh9 @d6,1 -19vy7 0 q 9 @c,1 kx1n5y i \
-cjvypq8n ptop1k74 r 2kd19awlj9y7 4syzyvyapse8 10 1lwlgi5 2ehhzfz5cw74 19 4o9psbtinn5w8xeqc8refv9whps269jqgqbkigi5rcp \
p1u78to8p7d2vk6hf1gpsgor2xfj6gejqfp8e9t0ppn9xzuv4 j -3179cwejxdnn3 thqvw1xn9d4w s -8ewj89xkxihkav27 2qrro6144rhg714w 11 -yxctwm8d0lfn 5hjjcc289iywe29s 1a \
8rndam16sv0wl7ujufhrjxmzhfy31st57z2xs68y7ocep9j6sn 5k9lx1h8iinwifri7zs07z2q19tewk4df6evqh1v9m5aghtgqhmha8 t 1xdqckovftp9zy5hbvvebxg7 \
3lcfkaed2lm8tqnuagqp2ygw 12 -s7qis50089a2vu5la1xhm0x 0 1b xody2kpt053df4iim6qnz0o3uz4noh4ef88gtim0a1k2fqcjw3fkhhz \
10vojqxkrk25xwdmewhufvof2rmhvrg6kbhfcteffe70a2a968rgf2wbz3qfk 1k -iomkrllyyurn9xpl4w 2prghty7csap4wistjv 13 -vp1dmfd96zdeoenqz0njh6nyygqecajsudt \
3y9fbop9poz1m4vy5wdlsvpk1gnwxrrj9d3b 1c tu5trpw959es8pjyk3yu0dnpor93eq6immlq0i8aq9fvfuzl4ut9z1o066d85rhzoibk \
vq921ie4ij6jolyn8yybxaes2hyko3ru0py6voryqktwvxpa0c427tiniv78kh2f29oqy1xcj 1l 2vdt5ospqg5d5ktl5fx6gf0fefoe6xkuqcjk 8oz4wwqskixwcp5hk6fj5xrfaf27nwa6deeh 23 \
-9ytupeopyqz7gcvtpcq2vag27gcq7gn0hkw sga9jc954zt4fdl8dobk6cb7hqdscr3uo7v 1d \
-1kuv1d3s9edrfwgmnkk6srhqpk0gsknb2tteojzm4olj8rxhfyltt4jwl3e1f7lzge5g8f6uj2lfrofx9ea981 \
9pns3f3oh6dgrhqb29ojm7qfjud826z08i2f60nbpc1e2v146acqr42zf8paamskbuhhacnnsiztkvjqd1jtm6 1m -27r54njq04yevitprbgr4jceewdk2g2nk6kb8f429ilkzos4 \
1bwir19hbe3o5jliou02vb3rbwv7guhfer6gqajjhy73dsfxx 24 -7u3gn6tp96exlkpppgpevlbzd6lgvgngwe60sop5qiwps 3nukt7j4w8kl4jt2tgg29a3cc1lgcd2x6mt1bo8pb7oy9f 1n \
-msoq1gzbwdvpit5v91o2it6lauccbrp85kt3xpclvt23r5lci4p6zyy7h2ot7layfygiighmt4hjwjmq1zo5parlhc6nyxhcpnjcx1ghtt6cojbmbiktt1beogsohcc64r3grur5s \
193qs7w253wbakhnukb4qsxi7gm156lcbnr10h0xoisem3k1nm3i0qxw4glm9ibb0kift8ia3ecr5fa1kjfti7fsgukxb8qt5sav9cy9yvqrtgdy3cn5x0cql8tw3q6gbqmdt7p6zmb 1w \
-hazwwxm3465p3bvzebaszq48up88mepl5yc8uw73lgtdgud4szqkd5b1liezgtsvih5lmbtx86188e4x0kdc0z4jxdo6n5gau4g5uryhawi15qu9oidhcvvxrxzw4zgj0in7i4u800 0 25 \
-h599va0vko5mys5l2u032kdy8awpjidvne4hppu4ze9laen4p4plwsvcavfmkwq9diqf9fxm4eczvddktmvi3c6im72poxqn872sb7tgcf267t5olok93e44alvm8zo4nrmjqbnif4 0 1x \
-6jzfcuhztwb1xyxmr9j95o3kl64z7xgvpdg07lmb87bpep7j09ey04cb36l5uwumgg2qd1het4q5s62vqvp9xqnrrsswzitik2g5thbfcmquq8tf08e96mi9g1zwzyw2ev5a2rylts05bk3ev5q4gk \
6x88wne2uz2b8zt1z2wtr8v0snigsd4j2b8o37f6hua9bmrqf7skwd97aa3ffhqrc11o7vquqxyuez1x7z0fwgbiwddli4qm7aqhtxkwcqnrlkl2t615pr0kb5o1d0hkl03q2b18qi305firx29wxv 26 \
743mnkvpa5bib80ywxqsi253glftbc8o2ypv199ljteyf93ppxnmrd3v47snlb8oky4edtb9zyk0n0aaa4yl5muiank67z2kyv4q7fgu815mcuz9bp5xsohejikcv5scnog6o4p6xa3wz8dgwxixqw 0 \
27 \
-csb3u8ingkzkvvvokfskmc5fgoz6zn9x4ghey1zotg4lwiv0p4by14xq3vcvhyyn97dcz3pq3i59othey69g44v19d5kr5xxk4v8tor0h9sqs9hlhb0qdkv29ccz96rohrp6j4rtq3kd5n5wrdsst2xjg\
0exs \
n6afcgsi5czbf62prllxuvg3cf1jy5h2ucxap83a9vy5c684r5y90qsk5eswq54v7wp6ym6bytz37t1zhsf5xbakmhgwh9sl1mu0bq1hhm41c5kk6znxd2wr54xlcausgzkpctw069t2c654vmnzgh4i3a\
xoz agitkz @2h,1 nw0jcn60hb j7vzvjt6v5kw @18,1 9epzs7n8aluyaz7c0e8 @11,1 2p229w5he7wl7ww5wz4s1jlcudf6odl62ws1s @u,1 \
bb7t8vins9447esbzdd640vif0qc5ptus1f8dz894yti5gp34 @q,1 \
jvtuhkygcxs7r6209zl88x13r4x6y325netfhod5t7bi1v6r7dhgma1c890n944j1eryelou16478quvl32x3zz0u2esz9pystj9tztd2vqtvlpiaqi2fzqbixyhojse8m7jj27fzeo @j,1 \
kcyadi7xknty734j3228im7cwf1xtk2agfhadvqav53muablekdvv2tuu3e7iyt0o0n0htfd9yhr8svkcvb4xlbxzqd5k4vbzybe1mqgqa8z1ol88pedv74fgnsmyjwhoegeq0kxa34qvhmmf9bn5ds \
@f,1 \
1glixm3r0gewu1cz87q7bwhzmf3uuprevab88cj4sqk4er68pdp8nouzdlvlgn5ozo02a7di7u3ksbw9rs26201fyl7wrwzpen0w7hamxig4bhx5zzv628p6tfml4tf43ubliginum1po28ikoq06hcqt5\
ow1odkow \
j8g1m6zs1vpw8dq45gdl0c879iia0sibartvh0fouxyzwjoyh8s1ao7rec43gwvbjvsm7mxgwtjdygkh2g33fmi7111daxkey7ozvkqcqd2mu2sv7q2n77ks9yjn8nsmkkdgxzg8tir7s4bigipeben2px\
rbz9xn7ub5 \
180mvjpdfp7esjix8efeq5t0txrc367octr8x9tghym50bdawi1eijb9pf3hpbzlpjmln9b2nkgrpcs1tl4gzjexunu48b5vt1m9wpn809f4pht47qrfe5s569mwtstzj0s86iqtm4t6w13947gevh9ev1\
pr4jmnaqcq94zuo 7v 8w 0 1 -rc9l5 ntc74 1q0ruz @2z,1 -26hps5 @q,1 @4,1 0 @ty,4 -hnp32l @8,1 5e4tvt 0 -mo2e7 0 o4sbh @g3,1 1psp 270g 1vu09 1ivb4 0 @ty,3 \
@jv,2 7o839 @c,1 -28f4kp 0 -fm6zwj @m,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds \
6w2c7wjh5ot8e39h1 549m2c942qd9avbi8 pw5sillrohzracxp @7,1 ax9spj @ty,3 57 4g @jn,4 @14i,4 @a,2 31 5k 2s @ty,4 9vy4uv @hk,3 @gn,2 3 @hn,3 @5d,1 2 1kfh6t \
@c,5 6sz63 @jb,1 5 @hw,4 @1td,5 ovxb9 0 1 1e3jzv 0 1 15srv @jt,2 yiirz @i,2 e2h7r @19,2 e2ha1 0 7 3ka6d @ty,2 3jgoeb @c,2 1rph6b @1je,d 3 @1q4,7 @20c,2 5 \
@1qp,2 89op7d @1qj,2 et @21o,2 n @i,2 3 @c,2 5 @o,3 @2ek,9 @3,3 @2en,p p @l2,5 @lz,4 @n8,3 1 @3r,2 7 @6,2 7ohdo1 @c,2 5au6r @9,2 13 @o,2 7 @l,3 @49,3 \
@ya,3 @l,2 @4o,2 @10,5 @1i,6 @1f,6 @3,p i @33,7 @3l,2 @2ie,3 n 0 1 127i9d 1dm4et 1 y7ufk @4i,2 h @3x,3 @9,2 @2iw,g @4c,s @3,6 23s0501 @32,1 -ngpg7 @3j,1 \
2pbexb @3f,1 1pot5f @6,1 31elox 0 2q7lu3 0 lfsx 0 q 9 @c,1 27bgtec i -ma98o4yn ohbeun9c r spxlv505i2b 4jz0xb5d3aio 10 luqvv c59egtqaws1s 19 \
3ng5eaf99zqbw0qy0f0y0tj4iqubyl1d ramukwe600hnpaiefg30w9l81g114sp34 j fb31euq6mdan 3vjmoj6fleds s d3srfqpe00d5pxcdt 3tqxpiau0x8u6rg74 11 1sky78c52per \
ulzho2eo7dypi3lkw 1a -pq7dbc7upa2qlg6hboud7yjpsbfh96o7e2h9t9 1wsfpu1akbc52y7rjdyuxtor5jyzzhjk1zo6yrk t kknr83civyqqi0i3qewxyv 23dbuupg3128pqsk2du65xs 12 \
-atn5tb2vpp2yb0gpweyzzbz gqymutnko8hxpycgj2pdbi8 1b 30p8t5wg805i436gexf40u0jc30vbguxd7fkrhy3s4j7 9er1x4h5lzo2jdzhp0wg23z9bzv2k2cayn2k8hfc5hs8 1k \
-tyv55m477xjtwb3la8 2t9vpxvxyrlxerbrnfh 13 -8m0fplpwkd1ylvp2wlc70rjs2llwbm6j42o9 6tlu5yp0mu60lcfvn36s5am2ni4ow88u962w 1c \
34e5k7vpt4wj0j707gy70924uiqzwin3fjs0ni260m7z6is9jm90oqzjc 7nywlrnbjo9hirqbisczj5dsrsx6wrrcy3el6hoz68ggkm1n58svx0rg1 1l \
7r4wy28bzfdn7x2jfd6cl52t2bzkwls6w3k up89qu4kurr2o1zgdwcintrbxrl4113s59d 23 -fm6cuxt7d11evoe5dowymmtc4m3c67l6874 0 1d \
14e6huljxe7ytyidew71rlwqcoqhob8x5n2359pg0lm9rnx2af2gf9vx31rsfqynyb6xyh 286cj3c04tdp72ek1kscy1kjdglhivfqp9j7qitlnwwrqiqaytrcns4gu04q365o51gbj3 1m \
-1s8tjw1szeocorqn8mczr8dbb4nfxpnc1x1mvyrcmr90fsl4 8x3ixdsjvn900t45ifiea1wtt4ct2wivxdmezv11kwoin6b3 24 -1d9esfcrov9153e9szz6npvohfmfcd3e8p04kbf5seblsqjc \
2z16b4limjr009pdu564rcmxxpg9oyuan4jgzycciyw67q3p 1n \
yg9dkmpdzmgw98ix7m4kl3tvbuwmrck3tp92ik08xg4zg6s9dhql2xbxs0k10hhm8un451mz5y2nasfgd01bvjiookgc14m2696lvcb0n4 \
2uf122j4v8fjt0jbgjdyuq0fu7o2eetiwou2keu7qtv5jllg5eo3jfyn8dz2fn75aplswa9l1unyfehgmo3rv68lihzy351vqn6gyvfn037 1w \
-1tmc12wojat4w0cvf8wh6i8c1v2an1c3z0p485kys0s9wjp6rrjgba2uczlr3vl48qr954dzkrq3yojxuth2m7fo3qzjp66stq7q4g4f2tc 0 25 \
-34rpy0v21phj5033i4lers0kvkutbqzdhflds32veoac2olv17934biafdzfqwtpuglttv1qn4b7blphfpb07sg1mkevaasrk2yr3sw0 0 1x \
-n8idnbam8jkr5zk2fvgkt6b0x8uct062dalgr4xqo18xjftyiw60croxoae4y3q48gnuwcako3moiddvmui91g8ww0q08hvh55bhgt82iz4ur5j0do \
pn8kxgq9grmf0ghzphrta9sik1eb9x7ecva86kku6uei7djd505qb04z3yg5fv39x7gbnsyqtvc2xmwxie74ip08wbq9is4lgu3dwt61iwrz2h04ed 26 \
3i2pabl5ox2jdb6y5x12166gqpayuslbayh8dvz6alez6povw9bqz2fo6xxz399gijl1y9px7ahfifdbzob4ehikhm18jm8em1zd7z73a170by4h3u \
3nw2zmylx937acn53n3z1gtsd5cbw9vwwp1glid9gemn672rlab3raazvf7g7eq6k67h3ef8z4h5k8ezn765sduw4m8w7tqdcovc9tvpxk3zv7kl77 27 \
-nmzygfwrihcwrsesnala9ayk072g3enh5c5c5l8axpdkavnyznp8be24cbyk67ohussileab59g20heqdsyh03nw66raxmoptemoj14h7insw65dm4mqmtnuo \
11het4kc6qe4kyonrupkj1d8m5qr2a86xg4l12q25pgnsstsyg4g1uc3rte3goee6vns081qkirfqvccvye029pvd5dfbjfbwhhj23u0kmiz02en9esjt0xmpt jtv7cl @2j,1 2ny8xffm1hb \
1ggyuthk11xc @18,1 9w58r7zm2vjpbu4k4jk @11,1 9dkfpstek1hvo0oy2w7h4xylmnnziz33ssu8 @u,1 1yaxgxo12wxupfa2cemnbv6bl2f8vez4cg6mr0kq79kkz5v5s @q,1 \
vfy7ol6j9q7l5i9nzdr51gysbjug4ds7h9ovodadgtxjmfv79he5zfsfoxza77ce0pu5a64goo5b4rqi1asan04ep45krf8oom3zc11zfuo @j,1 \
at25rpzoga12j45m8qptm5h3r199xa8dt7248vs5rt54cpwhscj22yqsmqedmr3k0s07u2tje1jmz13dai913zqz622evo39q4s42fz17g8aaro2h9f85c @f,1 \
2pf5zcezd9hv6kp6qqbniskc1z6x2pwnc33v0cmzr1010ab7avkfrrabu0omwtcxz0fina9132di3gabc67jt14te6ar9h5rba59gz0culra9yk5bs08y4vyfn9wjk \
1n5rbi76fvmilzq8ifgguo16ukut3arojznkf18zpb5c1ha1tt0r5t8mpda4jem33hawhvz7r5cqcyzeylfubyk6ejduzrvos5lskhrx25wzqfhlz0lqlkuzgk8r9mkyv \
3ye3ia3jiqm5vitnjq0ndi9dqqwysx34456w8vfkda895aejt31chuc6903e1y8tv3pousxd4cxjh7v51cye74mvc6gtrw6m1kx4r9nzvzma6dbsxzjjgq4woc4ezttk9faio @de,6 -5e4tvt @33,1 \
-nd9l5 @q,1 -2p2exx @4,1 @de,6 -1q0ruz @3h,1 -3rjhv @av,1 48vyv @de,b x6h19 @i,1 @de,1 @e,1 @de,2 @x1,8 2djtdrpe4nciw5wk1 @17c,3 53zbjt @18,1 @d4,4 @dc,2 \
7v 8w 1h 2s @2es,4 31 5k 46 1 1l @85,2 2mcop1 bwo3k 1 @de,4 @v4,4 2 dq3 @dh,2 7lqb1 @c8,5 53cip @v4,1 @vd,3 3 3 0 @uv,5 @3,4 2 4w029 @x,2 7xnfx @9t,2 \
b0rdx @1c,2 14nrn9 0 1 au00b @9,2 lnzut @2f5,2 6588b @6,1 4 1984jx 0 1 2hmjln @18x,2 @en,7 @7h,9 gjdgxw 2 @9,7 @1qj,3 @1rs,5 4 @6,2 n @c,2 a5 @9,2 44ud3r \
@9,2 31 @6,2 11 0 1 j 0 1 3 @c,2 @2om,4 @o,2 5 @1sv,5 @1rv,3 @y7,6 @1s1,d @26,4 @ah,u @3,n gjdgxz @3o,4 @20s,9 @ta,3 4toggv 0 1 bpp0au 0 1 1s 0 @y7,4 d 0 \
@1mt,4 6 @u,5 @1bx,6 @2rj,c @21d,12 @3,x 3 3 @2wg,2 f 0 1 d0q5h5 0 1 3inbdj 0 1 3 @2xd,2 1 @2x1,2 @2wy,c @2x1,15 @3,u 4xo9trb @ak,1 -1zngof @ap,1 5q593j \
@4,1 aufbr @c8,1 t544z 0 3c00h7 @6,1 -3oqc3 0 q 9 @c,1 a5ecnxy i -7dnnv691 90sr9a68 r 67268fngq5j 1ofhm459xwcg 10 -70xxaj 15yr8cvnwjgn4 19 \
3uc8ptsh9hvsdqpxpb68x0m0ix3gm2ah3 1ge4x1u1t5x004yvt3hoo848qk68xevvugw j 1jugn22rnd0mej h7j2gj40oekm8 s e7ajr8sfp7e53102d 379l1rj57lon75h8g 11 \
fhciy71jzh2z 4g3b8g8l8k487xlxq8 1a -14uyz53r9134dk4lhnj98d1eg1ia7tpdx46r1bjd 2rxnz09zmvqdu638qw9znfloiy04b27yvl3lgk8w t 92iq5wryhnc8pwu9vwke1pt \
l3u2v7nn2ftvi7ihesl056o 12 -lbywdgqrq99usdw2dlp1qkqz jjjunkf80xbnu6yg4d4s4su8 1b 50qcjlg4qa20h0ycmz4awmf9fjpl21tza3leieuiw6dn \
buvuume5xgtpgbi2g2p672r1eemipab0pyug0gp9xxro 1k -k89ooc7a89rlpjw3r4 2d2yftpc8vdqoszj4d7 13 -rh6ots985r9dtrbusxz55b5xsvmmhh1zujl \
10nkrkyo9fk3twcaazqx5d2hq3i9sqjgqllw 1c 13e4uiko89gyanacbhx4wgcrgdyxuu508kurp3bg3lkzei462kvnjxau8 \
2adf1d095at6dmdvg7p9l15evbbhqet7qzn6i0u5m6p4xg8tf8wpkvdft 1l 2cmz03lszxn2nwt379qwcf4znn09p5xedc d71prpfxmvpux8qqzwqc0duuztm8wlenz5 23 \
-83sbntbc9rapzcpmycxnbolvbk2xz3ctmo 0 1d 8sym304en51vms6njtlek5om5i21nk3ddqtwac3dblm2784ohwo6suvz1zw0dtqrmyyyrw \
i33k867kvib2agk3li31dq0uxins6up14tvy5hn1gu6xlm9urhbqpw6dh9mih3kb8jrfgx 1m -15bcwt498l2a1jotvtvelpcnxhw1pqurgpnxe2bh6mygrk8w \
4tu797lai3x7k9tg7jsn0icnbxi9xwyw1bla4dbb1n1l4kkv 24 -1nmqrryc3ixre8j88tbqkly8mdb12hy3sbsj1wpffrksu5z4 0 1n \
20kuocl510hlumpcas866bmh5by2x8kvwtsksg6sif73rkiizwyy0aw216fzl0g9uta77a17jomc5mlzib2x749i3rwp3dfxnooqdk0wnpc \
7fs88sy1f0xmlalscf0dpizb83msf4n4vf25r67s7ifbinhcc9e7z6pzt3bihwgp9kekicwc657mrrrs90c7cql119uuht197b4c6b87ehj 1w \
-4cy0x7e2c4znnqrze5sxab07si9yf1jioo03oli1q9uxq4x0prr5feyy11fgf40n4d0o2ha71zmo3g3vsmnn80drwnsgebrxxo9dfkef400 0 25 \
-78rd4k1o8az0frbrtp1z6w6tihwaljunqgiza6ku60zvrtehbj5ryjql6sqdft5d2q9er9g6axac71blmub1oyy7yn959q69r16wfxmo 0 1x \
-14pjhkkv9elr59sms0lhr78pnx5tajn2v7kgda6eeqw8k2s5eou0anczgu070yvd2viynp9gs3bi50j8xfzl7mw3upmur5mkpnozzy9w50qcb66ovxo6 \
15mgau7hlxtmbzbv6xe46jcce77bkmqk212rfmzwe3pki9tp223k0bbnnuipfqqbklkoeyknjvnjet3f72unx2rxa4ozmtekc7xtwia1atko1zihrjwt 26 \
16ibm2v1ok03834t3k1xc4ykh9ny8bj0rzic99kl0xksuu7dkqe4injj6wshbq2hzvnu7uol69rv6tcclvha0iybnqgfzccd8yoho4nkvs5uuh7bcxk0 0 27 \
-hez17qb5s6vo58e2tyb7eu63p7we2qiw1m8v7qbt8k5y6a2dc6uj1pjmpewdn1v0n0wbmkolumwnjjpajcfau8e98vg3a3ssxmpit5i1x9d6cxrwpgxrfjdko0 \
puvl6wgch6zton5z19avwqqev4o35icmq02oacd0t808npuddjyevu7g9sdofnuvwj2mtavx7t3i81r4dm5pk757ulxmsyirlguz15iioc91or4a8llzv41s4j 52p6byz @2b,1 jcyy9li0rge7 \
9bq1uv1b8bp4w 1f1rv3f7cituevsio7x 6bopkthtekm0hollkhs",
  "@11,1 2umn0tlmxk8rkgqot2mn2eighku1d0jcmio ehilrmrvibrmotgcmndx1j1xzsittqwo3yrud3xx4x4rdpql 2bxrx5ygbtgnvtgfjpmz1hncxu5qjhd3rdn7uf4oj5z0nqtq8 @q,1 \
1ru3gj2918lesla8pcbwsfdu2b842zi02ton7v1qaybs738fxzud41dicv9ycylr4b9heoarjvvgek2bz72l3as7p772hr1k4t0j5ggfe51c @j,1 \
jmf89el46u14obnboir3qaa1ab7jviunet2bsm4lpqu7rqjjndnktndc69jtzj3467pjouh8f9g5nzhrfrc4whzpfuc0lrgpja7oof7bl57n1ofcvifhl34 @f,1 \
1r8wpaiolfrz6e2gpxo7ikammw4jbe22r25e50p1fcmd2o2kov3ec10epitln9uzauf6fcxgiz1zndorglb8p0artln5312lzzkl41dsoflu62l97dksh0lfrbkurcw \
16tki3ub37gra8ul2e24qshvv1xybefqcu7ig5kbwp5rqyb2arop08rp64v1bu28k9y8l9ydlti67hdngnwcon9iw4zynoo0ovxabz28422ybwe6qwfyu1nkjb6oxpy8z \
2t17w0i1apwk38k34b3lemr9b7ch39ax3q0dk39hj7p9ktu2g6ec4vlnqanwsveicdiea8l1ois8s7gslxg105ccxprztdpf1ty4wy0dq20b6eo1qlj8c0kxhppukgy17c9a8 @fy,2 0 @1el,3 \
-7tf6r tro8w 17oulv @q,1 @4,1 @ha,1 @1ex,4 -e1mkzz @8,1 -2qnus5 0 2n3w4x 0 1aum65 0 @hi,2 @hm,2 0 @2dx,3 @hm,2 @hk,e 8b4gptrpk68ptwbud 89i6jiqwqiahcbzsw \
@hk,4 @ha,4 7v 8w 5v 5k 11 28 @8,2 @1u,2 1b 2s 2h 2 18piz 4ng5w 1 @2dx,3 @q4,2 2 4v4bd @1ci,2 5ejy3j @2wg,4 @2dx,4 b1vv7 @g8,2 gau35 @c,2 2r7fr 0 1 fbssz \
@9,2 iokdv 0 1 9ca6f @c,1 b 29brt3 @9,2 a5vph @26,1 @39f,e @1wy,b h 0 1 g5jz6b 0 1 dthp8 0 @cz,4 @2du,6 @2dr,t v @2df,2 @c,7 @2d6,6 @2c3,3 8 0 @176,5 \
@c,2 gjdgpa @c,2 3s 0 1 8 @9,2 b @2dr,5 4 @x,5 @2cr,9 @an,q d 1 gjdgxq @c,8 89oqgv 1 5 @c,2 d 0 1 15 @9,2 89oqeh @4c,5 b @f,2 3 @c,2 @1r,a @16,9 @3,d \
1ndamj @68,1 -1oqos5 @6d,1 -le3p9 @98,1 1jst6d @4,1 5eduj @cj,1 l8s4n @4,1 -1w96x @6q,1 k 9 @c,1 33985v i -2srn8dv aqb1ccn r 59awrv97tl61 73jvmyjhahvk j \
lisft3d cdbdx9bs s -ajcu39id9kej 21naqk0rvhwxs t 16f1vz1gey791c662iep 1zbcio44c4orucjrg9ds 12 -1sf67xee9pd0qq8 bz7rpy9cxk0d7u1 1k -25skszf4tl2l4kg 0 13 \
-4db1ge3krvhrfcsmytm0p0ogf64g1kw 1hmp47tai5i0ivtxnnel1k0ypfugx7cb 1l 1d0q8prfoymuclia4h2d0sr5xehc4kcg 4gw3cnfvigi1knhsyy7r4o2w4bjerm0x 23 \
-1gfy1h6zx80biuajcf1dkqx6v7nvri8 44ijpiv9pcgnltztieyukxaz6r9lxsn 1d -ggqs03u9lz12ka8w0r9wde5b45qbg21wohv5 29p0b5wdxh5wr72g1mbyri065xtb6qew2anw7 1m \
-724knmjj9mhl8jfxnje72jbbbndnnjmguww 39n1vwz47vwznbm8pdfsgk608jw4l7sn4qvj 24 -3xex8et1emdwy21i7hblhwzrkygq4sd1lhc 0 1n \
-r38tc71pjaoypsbdw59sux7c29yk5m2dcqcyulds 18at1jd6eqv69awzao9dveug6t2hoymnb2ox9zrgzx 1w -ys74xzj9u52du0jxf1xdbymt8c4j3fpkfceyv4pqt \
2glm32qcthqciltylcirqtowdm4zdx9am5dujzixzu 25 -ymma766monrw03ilrmdo9qnnkadev92npn6mnzyhj 0 1x -1mqcpq1din4yeltpu8wkqyx3fzf4bospx99siwhn0i81tlo8mlrj \
1riimq9ua3j54dqj5lokt2xukuk2gse2j214dqgm6awyz7b8y4co 26 88n9s8kgrriykef5jylgym9bdifra4m1t66puo2ugk6w4pgpu8k \
7xtbua8a9fw51pte77klmv8bltib3jrbdr51pt2rsd4deewm9jl 27 -iihntyn0lj30der0wfic5u6kq4g11wchvizmrmv7tlsl3xuvpmxi5vrkqi \
vcb8rf04i5mjwftnvdm0ie83anaxouhg76zffq1bffxn0h6sc6wiaa9y61 @1m,1 @1v,1 285ndwn crzs5brv4hs @18,1 13gnvcprtplcxssg @11,1 15t1yg9nb7xxnpit3dfyhn4acbmapca9s \
@u,1 zh7i34tit7adku5yhkxbzhz9llkfwriq2vi8 @q,1 irjgap2k0emctuzcb5a2w25d3ogjdhkcgsrdr90lq8 2n9ry3erf5apoklsqeiv7merv9u3p6l3sl1oklox9gdggsyvf6j \
70fg1ap67qgrgxuyhhck3cmnw7wc17iajlsqlaw7e3gc3qi3nba8 @f,1 28fbbvdc4bp4jlrlriqzuf9z8ulnauvcs8rnn3pac3j0t87bxnsmk6gf51rwg00 \
tfrl5lqygi15cwfq9xucrszlw4j2hbzvzaz2ckokqysxfxjtt5gdlvkf9ns5gmjk7 1uyzff9ae7emccvzph6uqg0u9544d4swu92l83k9c5dvwv2jbkllht0aba0132fbzml940 @tj,4 -914lzj \
@2d,1 1muk8r 0 -1puzxf @2j,1 @4,2 @tj,4 -3e5i85 @y,1 uwnvh 0 -1s6t3 @g,1 6umm45 @e,1 @bx,2 @2zp,4 @bx,2 @c7,2 1bynt3 @e,1 -ohcux ntc74 -1vini5 @3n,1 \
-18tjpqy6x 2cp5i2aah 1zv8jkgm8 0 866xp7zh0jkwaz 9q6upso4wv91fk oikt3nyf1mqowx 1cmy9kzcokc975s 1iq4o8v6nr7yhu3 12wrev6ojnh05q8 l3tx8ubk7r1uyz \
worqsvxw26bl7w 1g5aq1 @sb,1 @bp,4 @bz,4 @16x,4 @a,2 17 28 1o 2 o1lwun @rm,4 4 mwds3 @td,2 33msrz @20p,4 @bw,4 gmyvn @i,2 5l98z @sy,2 ah0yv @6,2 st5bd 0 1 \
rg82d 0 1 dq3yl @sv,2 3mwkb @sv,2 2ktjxp @f,2 4n2q3 tro8w @2pw,e @1xg,2 3 0 @1lz,4 gjdgwf @a2,5 @2bc,h 11 @cw,9 @r,3 c 0 1 e7r6w5 0 1 2bma01 0 @1nq,4 6 0 \
@21g,o s @30j,6 8 0 1 7f9v5k 0 1 1tmbju @207,2 b @f,2 @2dr,k h8x6d9 @42,1 -1lt659 @3y,1 634w95 0 vxjmh @6,1 11nwx7 @6,1 5rwrd @50,1 -jwed @4b,1 o 9 @c,1 \
225btce i -2ctoaw35 3za4e9og r 30mby1j6h5w9 6t95tftz4ohs 19 2a7tohuta9l0bapge4byivuwmwu6fi1f 9c2d9pagn5bom192qhrtd1a909jbwrz7k j 11v7twynnzyct7 \
a6dahy90xwkow s y9jr9ecttbqk1ulr1 9ugez5denqvvggwsg 1a -5yujq5txyc55n5fkgus6lqhmcjpymw6rjjenrqb fd5rssk95fptkkpcp8390ycahpoxmc21fvi16kg t \
71jciobmbnv33p03f6yb7n 1snp88jo7mb8nbhifbpq58w 12 -d57uizzd2ylva48ec4jk 15wclr4yzgrfyzdngjz3p 1b 1qp2thi2kthn96azezwp7pv8lt5534dspxqsd1vnz7pfhb \
4v6klm473yi7ri71zr2k3ehajbwqclc878lt8g1snjlia2 1k -flwwebjrnjmqdiafzim8 @6,1 13 -cnn9jyjf1yxr7souaj8a5zmhn50raqt7m4q9s \
jmkiotf9eig94vaszx9d90qwp8yqi5p0363pd 1c 3djnogfb0ch371twhmkrt1tirt94wv78zxqc6mze5mjtkkox15szh9le6m8 \
4wfcrn6bfkdjp8rlkap550qseaumwve192ozyql4n2atz5hnxbspxjwbgk1 1l 2hlfs2qini9ptnygdevzd85ob013ck867wnwg @6,1 23 -f5jixsd414o2uc3aw53m9w3p9ubluflx4vaps 0 1d \
vpfkz2bp9hac33z22dw1fvcnn3yodzzz8x30jkymk7tratgqrf8lwvnd0iqmwgagraz 3i94m03238evocsqod5kt1ft0lnoerdk5dbwsflfy65xorzhbohv2352n5c51tvw87a6 1m \
-5xqg90kurxoicx7rakgqfus642yvs28d18667r5534 u72aapcawksrw7m1fi03fy43rl5g64qy2p8mpeisv3 24 -aff85hcs6bchtj8uwykrr1luhi20vcwfg72o6ushz4 0 1n \
3fs7xmqb3tngv1e7ii9qp1zcmp4g70sr4mfsst1gjm5rufgq85klxp01zmk5u1bev8p7894oyi3doup3puezyhbl40uugahsvhwxs \
9gj73zdj0pomajp8l3ac0l2rmvj7t1u1nmicecg662r8r3nhcjl4p5c939wzr1l31gzb5lsyv650429nsa0jpqrmj3pz9ntwc36wt 1w \
-6fsliag7z6n7yhu4m1g8679zyb97dkyy4kt6v2vuhu29ang4f5x1182djtjkmfuy23dflyf55ajsqqghqqc2a48vzml43o0vq9g5c 0 25 \
-af8dztq5lvlsmu0ulmjh68m7rwcav1ll3pi3l4txv2k0ce7ry24w3gzs7mywqvc7ze0thnmsryspra2i12cr9kllvfvhagiha8 0 1x \
-3omf7wfk25z4n0u29lwr25wdb2vuy6u2pi510bhbacjd8yb2ghvuqf7daza0tsrb06yv70e9516bopzxgxa8n4ivb3top9kagmdprlvob42rt \
48jckq9kft54hftgmxvd3ec90mw0zb8n147sbygxjxw1lrw70iefjqa4jutsze0rkfo9vmi3t14w2r3gb1zx72xq2i930devimyzugw8f5lrz 26 \
3wpoq4khi0gk596q52t2hd3pfce4xglvxapzejksto5k6jma6sy178nu7l2wp1ohbyh77pz8vxyeecxnwil3mhsjbn7r543vhwnuofmxe3280 0 27 \
-6zoi8pu2kfzk37ijp5xwjja8tf0lh0si6oocq6ya9eg0rgoaomsvwtw3teyqcbhf6235vkktw3tbqenp9wsi4hp3b0cg323xgxwvu17en2rpz7jgchkw \
bw161tcaui26qcrl256so6ypb4912paywarerbm1ff88wo8lfx056nej9k9xl1uedvb1cchetl6hdzyge7b3zgg5ntx70x1ojz5rl2x0pczvn9002s09 1hdwzj ntc74 2z5v8o5c8u4z \
1w4jm6ebrasxs @18,1 5rscb31qvlabq4f9cgi68 @11,1 8g681nxpzw48905u8pac0uzey9wl9ijnwil24g @u,1 90ldiqzxzab98o7e2nhtsngyg3s2h5z9o9ved6q3wn4 @q,1 \
3p27nnoafsmybm8x8scwcg0025slfag5hqf955cb5plvyz2t1iibo7tvml0ir0jjuzon5vxnsrisypx35ftodidkkgowbl4olo8d1c @j,1 \
1zv7muzcruvefsw7dcksoyl1sxk92epbcvnsd4s09aado6187vluoz218g936p94ny28nw5ygkyqqo95hymfez57h6xdkoyxx5244esji2jamwvls @f,1 \
w6wp466cosdh4qhrzv1gyxihn1ky7et1r1m1wg4izw9sakqfrgeussf0vmtp1eamm3ev6wqia84t22srhq1d23a7o1t6j9cx0cjkcbynj5e2i4soznaokmbk \
11v74pa6wafre001r95nijtxn2tdgliibxbys091e76nv6dl9jnl3sk7ukg2iwdxny56c43geulupe4tlufyqoh5ym2lr4dy149pgd4e1y7bi7uyv0waup8278y5 \
2ibzmu64zpofiyqz7vz3xfjwsneclml9lgko3d3hqw00ph58p7hlrr1tt5gkqbmqm7yo34vzelk5i583nthxct1b2s9438te7fpr6xqg9yf5lyh7blyuqs9yguxyzy80 @9w,6 -uwnvh @2t,1 \
-2bh9ax @2x,1 -259nop @9w,7 -1muk8r @e,1 -6anqx @35,1 1j973d @4,1 @9w,a 6wj43 @89,1 @9w,4 @lv,8 a66v1jptgrf11pyg1 @lv,3 lkphnh @14l,3 @9m,2 5v 5k @13f,4 \
@8,2 @c,2 17 28 26 1 @11i,3 9rn8of @1ct,3 @1g8,5 15ofr ilsnk 2 h1fig5 @ab,4 6 @123,5 4 62h3v @o,2 39gxf @1gk,2 52kof @m4,2 8497x @9,2 7dqq9 @aq,2 4m37x \
@39l,2 8tz4v @1gh,2 2x8dxh @r,2 2x8g9f @3i5,f @2j2,e vyw7b 0 1 fneko5 0 @1s4,4 @m4,z @3,3 q @3jw,6 @1e8,6 9 @6,2 44ud6z @1dt,2 3d @9,2 j 0 1 2 @9,2 \
@1ih,d @1e2,m n @u,4 @1jt,2 9q5guj @u,2 1pb00j @1c,2 d @6,2 @2xd,4 @1f,6 @1c,g rsehjt @58,1 -22qpd5 @57,1 4m85an 0 2dg67 ntc74 pfpqn @8,1 6x6l7 @5o,1 \
-16lnh 0 q 9 @c,1 3902q26 i -q4pf8rrp 1040u9k2o r 3hpzs6yu6521 dfr09vmis8ao 10 -2nisjn 1hr013ii34x6o 19 1z66yh6oc2mozszk1yqxvnxyv28uyqgv9 \
b6mrfzajpr6sponm56fjuvhu9l11ealdkw j 506h5ziovv49ln 1ilf0mptpxldrk s 16z9srhkgp9qsr95l5 a5oa8shrg9aa6vlj4 11 -4m2roxietxm5 299e9yby3m2a9j0s8w 1a \
-knh52dxtwp4936v5z2lyvtnwlsam0wknz0wv1q9 1eq4y0jbfzl62ukw3ivfpw2qq9rvc93bszi22ebk t b6cj14p8l26a1n1h8ru84fr7 1rcyaolamf3h2bd83hvucd1a8 12 \
-1yvukxir7dzuew5c72f72lw0z 3ipwld6l8u6y4mqg6zrooq2kg 1b 1wymmgmd9rkha15bmtfypgmtbruimz4qrz6d3wnc44ejzr 3ydv9qi9s3wts63yfhh4sli9us6gh4m9ru3w8et14paz8w 1k \
-1izen568q6kc7kclthxc 498ti10ik9fuyfcfhhan 13 -cslciaufdfbd13uj7tjb7umpmj874gzjqa1bh t8ehwdlj21pi1cvnw2dno0jgtuqbh0lf1cmia 1c \
29p8bj4l3kcvkoy9xyjywep8a26jcajr3sp2mwfiiarjojglq833pswfz00 3ne0s9ks6a86dri37ro3v6b0elo56snxnl4tuf4xpgcxuz2nmg6ns3wv0eh 1l \
1fpimwz4kewdxggaj7mm6ui51svfqojhrwkqo em78y6srj0ur0ofty16tu09qexd5qiapiob95 23 -aoqbsiw9q8wph26zj6izzrpaa3p7nk3s1wni8 0 1d \
ib6ltm6votv3dt742d5z316vqx23a54dr8s5ngdavghqqdrczadqgnr5npma6u061a2figee 26p8ekqyj7kyki8l0x5a1n3x5q1lxb82f7n2cnozbuc9cbsvwp8azm540m8lpo3rbtfhpcih3 1m \
-4pu0ojilxafyx9396191fz76clqmasnhge9m2ijdu6sym20gcg l0gc5e9fhmrfpqn5cvm4xw6p470i6r0bzp9w8wp5utl9pa7prt 24 \
-guxzev0oflhpy42wi8mrjad1n92oothbb1u1owqdkm7f9w1fr4 1r1d0g6sagwab57xg2muetok3cl1ik90zz3toqq3hkgrt3un5bf 1n \
etn0ymusecblw57ix0dhky55cqbk6uc4o0h44d8n8gfkfbapdg5jiuwj5bwbo31ojwohw5n27mzwi8r94ie0e2mbv7te6es06ui9ndgbywr9c \
1bgk3w5ia1488xwajlkq8h0iqqb4ib9a0tjkdf8d3ej9vnnfmur3ln2uafq565uj0mau03ncpdq8d61n0exyxz4z3i21g2npq46wh3ncmnqqnh 1w \
-uaukbr6f4664e2ax3qd25zahy8g6lw6xwtke18j22po4p4x6pihzmjqh8ylkullv9v5959y97w9mjrgtpsu5ms48d4t7sfm4wjekthd8qz280 0 25 \
-1cz711t8x4fwhbpr7yp213mj53f036wz7mmkqt4bd8k51z8dllq3b4tt4t50ha49tiy6789mng0lnqj4g412oa6whgh92gzbsrzc1n2s6ww 0 1x \
-335dmc6tkz778tnensyzzffjaphw8co4xgwih1bjq21jz7q9z5orzb6zrm3t2cbdln7d3h2hw0ukmbtmd5yrcuxpmasayl8496j47442ivl0m57j7vqpp \
3dyohlvu987gqrxzplok44qvhzwe5td8538xierlt2uv6i3utx7sntno7663wzpqgpj1w6ovis657ebd3wmb4on0x7fjqsiz15oaevsrfiumxqy0e8bqp 26 \
39v1gfdsblawdrhkq4jqd8qhonjwherkhcbgfnw8mxd5k4vdewiphnxmz2xbztxjcp6a4h9ye0u366pqi3xsf25fnqw6hy8u0cdvpcc3chsqf569h8vu8 0 27 \
-65ftj9tuyq5i7ucryvsjdyw3pnd8qs00uxgfh9gbdt9sy3qv64e446x8zrgrah1923nlnl0aqz43hkh813e3o9ulxkqz11ut4mf6zg36zau3x11lz6szkzqvag00 \
9vjbbdvi0zm4nfpj4xhzs0fnjrdp56pgdyzsiscxn14ctbncdzsinn5powpyijd9xqulh3f5zdnu33ta13y21gxexzc58knnsz4y57obcun10py01pw9fd5nbzy1 1mi1d13 @2j,1 4wvy98sydgon \
2zi0271069udc @18,1 rv8093ulvppzm2u4q6m8 @11,1 44kn7o8f7apcnv9yhq01u1o5p2altvui2phdkw @r,1 evjnwswqnchea4xdr7hqoz9y9q3c3u2zldd8bw3u0fdfdu3zkzk @q,1 \
ffk5wd5ud0em8iv655a54i4o9annn76j0ze3zw2n2wf028wzyez2etfeedkl6w3dldstbkwsrwjk5d64i1tdqf5kljkaqnwx065f3gu75ruqdc \
a5w1gtnirome8btz4t1oce8mhzp6hg3of9qsj8atf8kljibkhrndzgz0liibqz57e4l5ok2mkcifm6y3bpuxe1x2rman8dkx3h0v8neaakjwt8u16oz83 \
50aevu0nfxyhv0emhjb2kf3u5aklwsqvd7lve4qwpmustgswc4f2p6uop0wn85j9ko8mz6s9vf9la3pte8x9txi6azunaktd5buk32z4hs0el8l1o8ud2vn5s @f,1 \
pqmbvpq4wys92lwcpif1c0ul21yivrkhk9qtnma23b8ary5tt3yj02lm10j1w2034uv27nh8rel7h8ft45yeo45lanumuxqs53b9kjlann1k0ilvx15yl3j7xg33bmyo \
vrcmnfjtthnzmu07jcq19cssmwswtbxrdwjaq3b40lohwtq1gqabeec3xl35fh9gpprcolxz8ib5kvd719vl2zv5w2b6otxvpocuq966nfmlhhvr3w2thpspoez7zo2ii4h \
23176tlfrwirnfnwjnj0tkxjqxcpml4ozqujsj2n33trlaqubvy26dtmg36jf5cfl0p20cteu1zmshrsma5396og1r8z8zutgkah4qjuomzxfjdtfq6gxzrk26trr7n68tm28buo @3bc,4 @xf,2 \
-3mtl3l @o,1 kiv9j 0 -2m6wh ntc74 @xr,4 -7zzpp 9awbs @xf,1 @c,1 iqzbj @g,1 u2itd 0 @bi,2 @xf,4 @bi,2 @bm,2 @bk,e 99j2iw2y3mjfvlc3l @bk,5 @ba,4 @lg,4 2j \
@d0,3 @c,2 11 28 1h 2 3boo8v @az,4 @46i,4 15nsp @1ek,2 ypatd @2bf,3 @lj,5 53u2j @b8,2 30lph @c,2 4hqb evu4g 1 dyv3b @u,2 136m1 @2ac,2 4cqgp @46u,2 14385f \
@i,2 g1ai9 @2m2,d 9 @s9,6 3 0 1 6 @su,2 gjdgwr @c,2 b @c,5 @tr,3 @o,5 18 @13,7 @tl,5 @tu,3 5fwikq @9,2 2ts7vj 0 1 d @9,2 @8w,4 @10,3 @6,3 @u0,7 @bk,8 \
@9w,2 1zfk15 @9,2 4unayn @bq,5 @3vm,8 @3,3 9q4d9 evu4g -1h3jp1 @3m,1 -34q0m3 @3f,1 q8vm7 0 cf4rx 0 9qi7d 0 -dvvv @35u,3 -11ko7d 4cefoa i -7hr4zazb \
w6ixfu2o r xdxvuvlfh3v 173y9inbzxmo j 1i1rfhvu9 vjwljttog s -7eyldkyec6ur 169ne6ukei29s t kfvh38y0nh3v35zzii8d 1023eux6d1bz06z1v87wg 12 -2iptjpv42gc6b280 \
f52pgg9agzaa8mmd 1k -3264xvn9n7pe5lhc 0 13 -1rhypj2730kkvfhp2ufpk4uo1yrplx4w j3nl71g6mg3801u8434xsx65gan2m2gp 1l 5lg4jv1thtjun9ry1j9y8xvst8odm1vk 0 23 \
-6ykp75ottn8icpuxejot924oxhffos8w 0 1d -2pjjaoov1yaej3ljek6r8a47cy87xp98is277 d8j1ud3t1bdojlzotr52oj2ia46acr8a035pn 1m \
-wvbl4hxos9bkrzul1xz9sntddxiq4x5jjd34 0 24 -irdontzv79mt2bkiu554aqt73u0bbqvf6328 0 1n -48z8xu7heit8wjb8je62l21x6tbman9jh7b3ad4w \
5z18h38s3lo0azljtv4h084kzbr1c01b8uhuyhl75 1w -54wd7v6vgjoeke7rqqz2742t95u7p8lh3ruhfq8or1 d3vpli49nwjoo44aijatbhu21isbxc2voex6xolinz 25 \
-54savanqkgcnvogu8w7ej5jy54kd23skf4zw57vcom 0 1x -egdhe57vzfmppspacjkh4anwjv17670dxjt9036aqutgfz1bxn4 fdpkheygbcsqf3edrptpkgajx4z5awonj5790vt7l6xq5cuomh1 \
26 fyyk3d2uqfom24stikdv3lyaas8xehu71tzi8anhsz3lcduje2o 0 27 -1nmv8ma8oepef2x535em02yl7pl9yxx8skdrmgdw48y74dg874xp71ypool8 \
2tb35zk68brmnqq5968khvuh97h4k4pomgrmcntf9gxnjustr4qebyb4p0l5 6ilnif @1z,1 cs1i365 1zul3v2vzw1s @18,1 1oea62jkt30fiobuo @14,1 \
5et7a5y30dydo6u7wns3jrsu1dnd77u9s @x,1 4dya36uoyg6yun6q1jtj9gqc5xyt3pomzafny8 @n,1 62wx6k3hndk5egiuo206esnzn3gwmr29p5mg72we60w @j,1 \
19dq9zfi9oomtj9gkeci59q0kzex0b561cu9ypew08da4bpwxgav4 @f,1 74fnn17o3nc7xudwtaolv7vme0g2pwgqsvmhk2bdfh6clljhvt024fg958mlvqbk \
9dbk647qxr45380gt91w2x9mboq1mv8liy1jarzgsgyejz1aud975v4hmbwv3o6jmx7 ldov47pelw4tpwiuu6r0r53zycmgtyhu711sv58h6awv943f824d7ratp1sqpfuv3hdidxc @kj,4 -8xuft3 \
@m,1 42mqm1 @2p,1 -1mktqz 0 ibubr @1ms,3 0 1 -gr6gjx @a,1 2kcd6b @e,1 1dl8d @a,1 7fqcxt @uf,b 34kvhr @c,1 -uaknd tro8w -3pcxj1 @i,1 @21c,8 \
7cthnkqd948i2apwr @21c,3 bv4v2t @21c,3 @uf,6 17 @16e,5 31 5k 2i 2 65d3ah @kg,4 4 rvk4p @8z,2 e0xeth 0 @9,3 1 @98,2 5 @58,4 @i,2 8guqn @8k,2 bnve7 @r,2 \
bb7e9 @8z,2 uvwi5 0 1 2lut 1hl0g 1 5sl93 @8w,1 7 ipsjt @35r,2 1a8s39 @l,2 2kre8l @35x,f @2ss,2 @92,4 @2ta,2 6sqop7 @9,2 4vbe3c @6,2 a 0 @s9,7 3 @35l,5 \
@10,4 @34x,g @3,6 s @20u,i 17dfej @c5,2 4hn6sz @l,2 11 0 @4ch,7 @2o5,4 @2mn,5 @20u,7 @20r,x @3xv,8 7 0 @2gb,4 gjdgt2 0 1 28 0 @16b,4 8 0 @oa,10 @3,6 \
x3pj8z @2t,1 -be6af @3s,1 o6mqd @3r,1 xd37b @35,1 11bsqb @8,1 72de3 @8,1 -20jhv @4,1 q 9 3cx5nt zo73fh i -dux780pd m0ppo7ts r dhsbycacptaf wrwjky2tct8g \
10 qpuir 86z4w8ipc7b4 19 fbm3ufknt37mju7e3rin4vqyoih3y698x 19tjo6ay6w1oknfwrre6ugmr24lgfvmvvnk j de3lgo7xg67ut 4dnu0bpm0xvnk s 16venac90bp4zsjvn \
eo092djywhklijnk 11 -jm1inpt6h5b wlck5a4dk71rt7ocg 1a -39wofugzwqntvgisayto4j4vzyl5tx5b9b23o6d 942r1wgtn7112gwyeyh3kxtto02jqfud0dygnb4 t \
1savrh4sfy9x3m7xui07swy7 hlqd3ut7jd60klenauyxjobc 12 -6yc0wwjfblm8yq496pw0a2xb ngz5h52y1tk0rgjj2hakq8f4 1b \
10lrndbz4ycoc6x0gvca6skefftmkgmw5v9p90017a4u2bd 2qfx2f9bck7ffo0ccavc66r83bv1efcm91jnqcf6y623heo 1k -hillvgcp8cihj0qe3ke8 1bb2zrllyoviimr93xb53 13 \
-5fht0wqwsnuwwtssndt4wndx1ggg4vhsbtcm9 8pxraet6mhjg4vz1fitwj88u9ao3rwq3f5go5 1c chbpfno7of8wy0f72fctcg1tudfjvo3e7slw3vt7rvukf0uir1onn115i8 \
hk0cszwjutrqj5p2cs05p3av63shdjazujfsc059a2m3jjo3hb9vn94qip 1l ebsayf1e51tfnmzdxisb6v3zjczspl0jn5s 3ayrrthi1p7qyfwlrhd85rr82094ua4l022j 23 \
-1dhxfd9hfftdl9jtdp5kkvt58cbfia5a811xc 1qscnok8iwb386e7hi5zb1nd924tjzcf313c1 1d arg2wppf20jwbypsnw1bn5cjhe8oa8rqlp3fk3mah1hr9ci7kfxwxdz1ya54g8b7fiue58xh \
166odntwn799uncs5d0182g6mbt8xubwxcpabgq9naw5b98uj0nvfnhb2sm942wngi64sx0i7 1m -t6diwhil6mmbgdp4klvds0b2k7gcnie8y2i5q1wu0fjui7s03k \
46vh0qast3pzmujowgp9dg3xbgd66ysu41uyeeu5n52ugjw3enj 24 -1frx1knwzazgvpl8qaa1xyep4ilcp2yldu4o7kmlg803yiqmf40 0 1n \
15plbqg2qqxi2kxuawn8fh6i2jrnhgqb35nt0fbeym7o9d2hwsg81pe8wpvs1pbtjz7k4b0sh41u7cend2rijvsteh44sz16opkzk0auvidf8xs \
35wdmszvrv3ln33hbx2kl27th3nn8ht06md0gakuvto7yrqb0e5odhi8wfs6bdfrvg6o9tqjsl1ly7wx6kkt9d89gttruml7jkncel3vmz4da5j 1w \
-24vvs1sh497f7sfrhc11zmj85aa4wrt2aaaak7c0thlxfhfl6ckt9e0ss02mxe1myig7ljj2y1jdtymm9ymduq4ye8enu1t9z3mh4ct4l13pibk 0 25 \
-2exchtzka4k3vb3x69dreb5sxy9cq5utnsco4eqm2j72rqjqyc8f6oypkovtikqnc4l0pr245lzjp489j1kckw10avpeo39voxr1h10yk3cw 0 1x \
-gg4im9wmeyvcuzigff04ap49ycklanogis1tqre6il1ajf2a71eyp8v2pqkyzknx5qpt5qzefhsit8riunp8aibl2e8jf6t581qtsiihym39yzfpx8x72z \
j77pbaj1uqmd02xjkun8szheikoc95brbhplild5vr7rsmv3fsgwalxdfv20cluhbhm6j1eq9w0s73lcaw19bp2qvq2uwngp9gw94bhdkgj4yn88vi8srh 26 \
h0cf3kxh3lk1xkltwsim568ynezvjppvhujdt7z9d2di7qse4wgleoxomg0q3fdpm49lv80fnbd27v54dt6rfvzm5p4f1h18rw66n6p39ck0g20qrby2o0 0 27 \
-2e0nof8jxnmgdc1a3naiisxhmkx8ankwv3ylwq6wm1cc1t9o4clsjs02ocebp2g8840hcmv9o2zin4wtg99itck1qedicj8w25buqd2rag7lup3s35u3dn0qjos8w \
44gfmxnnwcmz9bxfjzpqinrtgz57bn1kptquuo9xzyashbzz4jomn2rt6f2r0q1peyuphqt550bj55jx2ikwoi7bfxrekgzjir9wmqadx7ie9290yympugjdurq5b @24,1 @29,1 8v9k9npri3t \
43hkg49co3nk @18,1 67jnrt5rljy6bvx55i1a8 @y,1 qf2l3q7eoeopxwd42qc0jaipsqqwjh7p4nklc @u,1",
  "18dkc4u6ymcq5jmcc0gl3lp7wiy6k1qqjzya2vkxl14puy1j2i9s @q,1 \
1562s2dyxezqhpueqvss2z0t08cpsm25zan0flizm2rzc7t30mfmiip82o1d9jd2da7pv931ziukz16g2c4pzwmtumnbahmsty7wiesmcrpeaiv4 @j,1 \
c0odl70kukqvylkarj9pnnekqxcav7m0narxj0zfh5jw9unyjrmldsdujgtf5x7empvgn8whmbqgf2eutn3lw1zbvariukgeadsg5x1gfvv6hg5j8cy6fajj7k \
1hlxna5jmokaqdb2m7wakql1n4ovn7bkhbqp52rl9zdwa9bzon3w6c01jbfzr9em6el37eoiut45wv06xwpjsukn4r6w9e4u1ruks7hr0zpn59t9cmi7bzz0040fwz \
41vipl83ptj38y90pkv263qw6u580daky7irowb9vy5iumvuw455vtjc9cei5iwu2lezx1qx13grgzs2hdnvrfm5v29jp4uzr8yk75a1eku0gp2oywvwpbk6uzwk0vczy8 \
cyf8dw25kbzlhe7a9zc4iz6kiasr5df3vfpo4y68a1c39o3ap966as9iqo6moymjpmroq4vf6a99cycg1rur4imcondcthxh8fo5nu8flfm8gbn405mx42ats7d35nqta2av \
vbwi8love8h4rp6qrgabkuc9q4070pvpdntzu7teykyhrgy5pzz8hwjelol0o9skhodn5icvy4hwq7az2oljd6arqli4qpwn736a1tijzbjuixxhn30e8wozmzvbht1j9ajh41kw @ck,6 -2kcd6b 0 \
-16qn6v 0 @4,1 @20i,5 @ck,2 -42mqm1 0 -ap1un @g,1 ep59 2dqf4 @ck,a fhfpf @3r,1 @ck,4 -dkdafdgcfbl j1ap4j7nbf5 dcr9psor08w 0 891cqh0m0a613kru9 \
8qtk8kr5pdpni4zcw or427f1u0ui3aqbir 17q3t6vrsiwk9iowsg 5cg584qdd046eauhj 4des4adkuoutr2hog yrqv2p3163i7rux8 2r0g8to7c3e0d6xa3 1d7ntj @16z,5 @x3,4 17 28 \
@lt,4 31 5k 1b 2 12zui9h @wi,5 aaxxx @1iv,2 gcao2t @9,4 @lg,4 1059t ntc74 1 hrbrh @8n,2 5lepd 0 1 13ya3 @3j2,2 ji195 @9,2 12zz1d @o,1 7 mzv85 0 4 1gptrb \
@9,2 2x02mz @4sd,f @8k,2 @2vs,6 8dvoa 8dvob 1 1c @c,2 @15t,6 @7k,b z @kg,6 @vi,3 44ud84 0 @2e8,4 @ld,4 @u6,a x @1r,3 4 0 1 gjdgxa 0 @1l,4 @9n,8 1irjxnh \
@2q,1 -v8y81 @2v,1 12w60b @cb,1 1rd16b @6,1 pqu1p @6,1 hd1t9 0 -2t5br 0 o 9 5egu1j 37dz6c6 i -12psovhj 1gvb7kao r 3b7v4xaxtpvp d92sohe4foqo 19 \
5vz0jag719bba3i40dfn5i2w6ppu6cfa7 opaly9hfusxv1x8j3ov16vtxcqrzg4eu4g j 4iulp4nqi1sc4t 1o2mcdbwnalyv4 s 1dfij6wykvs5ygyi5p dyyfjxsbuqfzexr5s 1a \
-bodsheeie6u61q3iz9b06vz185kibfg0e780cv3 v91gqrd3etxd10r2bsox226yzo77buijvyvfxfk t cbaebidomk4jit4wi97c64m9 23843tvts40l59mo3z03kf2pk 12 \
-2y2rfekk1rv8556kd83cw 5m5qvs5e5w2y4orvzgxhn 1b 1fzs42wqgoegt57197xfo2nt1wy33k88jet87kbm6dhathz 2x61bmeqrzewgiarhk0cinsfprwrj41bc50acyf07mxedeg 1k \
-2165zm0aakquvz462lgcg @6,1 13 -4btm2vvm9ap7py4mu41r9zegthl9ka9o1ughs0 9wrrc9wri0asfnkt9mt9arfiy6oeqvtfhegntt 1c \
1sa4owmv4byi4swsbssnizjm2ro1sll55kap8rpll49ss5ns8ofck10dnnfk 2rr7bwi7hrean42fr4g1dvqzp5nermd26vyhmuqesuxwlnxf8azpyuajblj5 1l \
yg8izgh1ddelviq8yswgvx16o85jmwnv4xz40 @6,1 23 -7ce3lhsxzj99z1pddfb1jngpdb1wyly48fng1s 0 1d \
18lfyhiho18efkc3si4yqwyl2cczw8azobevjvb99th3jknrt5bglrfdclxd39pv6h231 57p5kzizjcslbd5h6wrgxds92nlxngkl4jhocs0n2rccqss9qui35b3637xa76yfe1guc 1m \
-4fj77xep6lcnrhec8336mk3tdjdtzgn2ywxcubdkxkw k1m0lzls2tgid1sbxysfut0yk2iq1yv7toga6kbk3fl 24 -1sdj0ce0t7a8ymiaeo6gdza64pm9eovy7k7v4d9cnpc \
6ojc7bv9cxti4clfzblha9obiou8onmelw5fe6rup57 1n 5u00xcfzdtms1d18rq5ftfhflk5uggyrb7uial6aafdxlvk0px4u715zly1ql17phhc6uon4l81q2wl3tpcjoem719vtqadtpzbm9ds \
iij8t4whks0yw3d8y99nxxbzedfs8r92hkiyh4vpaancjzlroaqi4m7t2nr5d8gbb9n2vyp8pbuiwzmbh1e1aly3d7ijodw3m9fgpmd 1w \
-bqtlfd3djlugapgbeerqjwgpxaq2r42cdw9um2s3h2x1xv8i5zqto5k6lgnwbk24wx2lsdydc5ojrokcvda2mxj6e5fzsqeyw0dvcw0 0 25 \
-croz2af2ktmainwe97o0ns9m1eed5joqb7o8bqwq1tnz849rnf241wb7m1k1jrhjze0hvbayw9m5o5sxut45lk6mdt3zenp2ozk0 0 1x \
-5aswlz5l4tfoq58tkhcr25k0j4lsdh4egqwruxdedi1z75ndik5itj1800uncytx70z0igk8k1oxslj0ndp9kn309xyb27uxaamzhqpa1w8zk82 \
5y065iuajsf5pmunw4jg65qyh51pmmtfs7mmaw3o9ql1yk48jrntanhay3f7yyxg863zmkseymyohjkqoh1u1dafl6d1auht5h7bh3gyhaniw7l 26 \
1tmegjojfli7h9ti7wm1apon7hb0mr6fimwloa2rv45jnj5kbta9oh4wq4d4fyy1df8awqt9k5p2tb6clfoaig2wegwzvwtjbm38aj248ltw1ds \
1zc21ua3ilh1wjm7ypihe1wzhpokjjlt9ejjfmp838v0nipeul7xrjtrnd52nnn5eq1bvixgzjnk5uiww5om0gfh724cfm5xptqftp5nhrjuaqj 27 \
-3idl8nwnl7hn1fyjvtuw6zbf6rukghk907ugsja83d11yaxd4ax9nobg49iube9njvhwedmd9cbgzqymfdp3o15kzobm8au3llvdytlcf3g8fkkka8vcao \
5qe0xblblynnepuj89tflrqi6v0ooiezy3qxpgi5bdvsyes0jyq6js4y1gu7uzayr4m4i03d8ajzaucfs2i67i7psi9wlghie8pdawzda73qs8cs8lk1od 1lozl63 @29,1 1cnq0nra8se7 \
l7boadfeap6o @18,1 y2jaqqa955fxerchn8mps @11,1 2pzy20nf4czga93gvpf9iy4iyivlmt46qco5r0g @u,1 4jwcarub79rf4w33x6ty3zmyl39phl7pcscxf9f6iqrk @q,1 \
5gwkv3s43wgb9pgljzythhdblnvujhli8b0i65wdjk0szv1l6eyop44np4uoxiqei4d2m1qko7kdbz0qglpajcn560pyx0x9q5libthc @j,1 \
3wo0matlo47mjvmhg6q3vs8cm2nj11ko7b4pq926479vvchhdylnfjtq69gpfox9gl7woncepmcuz9k4mm3gkj8v0m6rvh9lglm0bjmr9ouckgz01ds @f,1 \
f1yw56rdgff1whl8msqds9vlj91u9lbs7luymn71jdthw42d7navu0gyq20u7wupkgrg8jz3tkia6mbxp1ovbdbbycrr8usrdvs9kf9zbk3a7k1d872ct70ruo \
3mqjlz8239oiyowlr3np685bf7zaz5boooz75s6hosevpy7n76o5m2gtw4x3ogm7sxr4g52fgdeskmj40k254bhqv0zsm6gpebxmk2urbxpflnzbg4p5m6tbxus1b \
8plyxm2txiqcqlp68gorc15bh8knnv0kziu7pd9ztnlqhm2rzz2ujca03ae0tw0nfdmp7o1bqiv70wwr2esfy7pao10oqow2rwasnb24k9mpf94560d16zc650t6t8bnk @uc,4 -f4wu5x @1rn,2 \
tro8w 1vset @c0,1 @4,1 0 @uc,4 @1rr,2 -1pgi65 @37,1 266dmd @4,1 cv2n 1uz9k @uc,a @8t,e z0i58v8937440597 vhctnobdc65y7p4w @8t,4 @8j,4 97 b4 @36c,4 7v 8w \
@36c,4 22 2 3wowpf @uc,5 51gkr @1rr,2 @2mm,3 8m9gt5 @8w,8 55gw9 @8b,2 zhath @c,2 57so3 0 1 e3qxr 0 1 42fv9 @ij,2 g9rhp @c,1 b 28a7al 0 1 g20dn @uc,d \
@516,8 @2ma,5 3kr7ub @6,2 146arh @7t,2 3 @so,2 @13q,a @12b,d 12 @3hn,6 @3,3 @1g7,6 9 0 @is,4 94 0 1 gjdglg 0 @320,4 @ky,6 @3hw,t k @29,7 @546,5 @2kv,3 d \
@6,2 44ud7g 0 1 j @f,2 @15k,3 @w0,3 @15k,n b1hye9 @55,1 -dbjwb @5a,1 -1ks8wx 0 klyd 5yc1s ed5jr @5s,1 4qxux @59,1 -2tjdt @c,1 k 9 -ixeyz 27moy5 i \
-2r43pglf ax8ib94w r 4g84ti9jdm2n 63hn60aqzitc j rd9gizq5 g4w6u4ku8 s -110bnqr25dv3l 605m04nliczcw t i3n322ehtwicjfrjwof9 zxwifmfq0zty9x16lvx2 12 \
-1rldi9saecgdxtds0 aqcv6te8zewcndczb 1k -26j812mpoes5rs6ps 0 13 -a2wb1wx3on49z1okozf6lebiz0adx8u80 1my1vcv1ue26ew6umznpnoeajh36wc1ru1 1l \
jfcsg0f7pgpmvkx1wqusr7ytgontlt6o0 0 23 -kr7qq97l0dzask0mtomha4zuopf4zk000 0 1d -gvdb3yf93mbu1okpnstlo59i94tvuofv8jc6si \
2kg6qe715gt6m4dff4bw6248iaftabfftf8yjfd 1m -wtnqn70cwsezaqk5yp6goisljzaajqymsge80 ihmy2u7fhrfq0vhhf9ku0f8wghk99hhka8zphh 24 \
-12ho136a7d1r0qyppxwlot6wc232dva0r9c000 0 1n -bqrjylvvlc9wyrpyi9bwcmob7sfstcv7dj7jesqo00 n3jnqtjz38yeywteuhutyakg6kionezhbw5ldxphd6h 1w \
-107x56raj3x10qoiigo41xplvd77e5s444j30y6qw1fr 2ke6mza7wcztnvn9ndzfbt69sqa2qlnxxbkmdjqtxgpw 25 -102levwey4d6gsbp6y9w7f5rvodlijg8j9rbxp0giy2j 0 1x \
-4sekat1k1tpg7vz1j4311bktbl0e76cq1c8s462zetrcleqbf6b53 55qz3binva3l11nbbr02kse7b014j3h054o7j5ffeinlobv4tlhkt 26 \
58uw0124sno7epinecchnukeeral53uzxwdcq7kbv5xxs4c14ao00 0 27 -3z43kawegvfoh2q9ili1vzrcnnl8tugnnpisnfbe5n5zpjo3beaoyainr04r \
6tf2bwv9u8jmscf6n9tnhs4wt84713iomdb3kcy1lyptkrn83g6bvxgmxsvh 6mw2uf @1v,1 6j9fq8p 10kxv01shx4w @18,1 10ltm7hrk35wv5dou8 @14,1 \
hz9upjm9uu7hmuwu65t6u3tdwzz9m1l0qo @u,1 5eyyzoczx6qa9lft5u4a9xxi6d1o5ttkeny4bnk @q,1 am8j5ngykuycb5ra0nwcxoxswz436zb9bufjjckx1qps @j,1 \
emh3bhrsu7yjidruqh3ww2t718qxka6123htnpw7l7yo6etcc57z0g 1pcrkz7tgk4wp33sntgevg187b11r9vo5lbrw38iehoge6wt0v1kyzd5qg7v9 \
4csxzvyuimwcgn9vjskyaoj6vzt1duckb9wlr6jziduwh0tbqveie9qlkg36jirr4 b77av9idrx16pomjayvxfj8dp21bved4wieb1ipzfqvhhe8vggnmg6h1wsklrtbqj65 \
pwac8g3x3k7oqe9cu640njuk2slcs1bozu814fle1w5cdkmkaof1dy5gnl7lpr16whzaneo @3rd,4 @2xf,4 -2nf8ap @2xf,3 @jv,4 @2xf,4 -qcqr7 0 h29ut @9w,1 @3h0,2 @2k1,4 @au,2 \
@22j,2 3b9fxp @i,1 -gshigt 0 -gfsl1 ilsnk @w3,8 7k12zd4seot9u9wq9 @w3,3 nxucob @i,1 @ag,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0213Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0213Rows : Rows :=
  SourceModel.build half0213Geometry HalfCapacityData.lines
def half0213 : Input :=
  mkInput 71 0 .bound
    (1352734985349908562125682361817981026233797337882047 / 6249999962500000031250000075000000000000000000000000)
    half0213Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0214Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0214Rows : Rows :=
  SourceModel.build half0214Geometry HalfCapacityData.lines
def half0214 : Input :=
  mkInput 71 1 .bound
    (102632066221169091896458156071571079948786437178175584327825355296274234489617 /
      680661008164316049803401570866658325855975213230081500000000000000000000000000)
    half0214Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0215Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0215Rows : Rows :=
  SourceModel.build half0215Geometry HalfCapacityData.lines
def half0215 : Input :=
  mkInput 71 2 .bound
    (1641610455081528800850526586534373597737517454435500446622707406953413955801495951681 /
      11344350079350183483030355364160841192044726399170090564159875000000000000000000000000)
    half0215Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0216Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0216Rows : Rows :=
  SourceModel.build half0216Geometry HalfCapacityData.lines
def half0216 : Input :=
  mkInput 72 0 .bound
    (66141779101429054904830838336652581444598619459931 / 312499999999999995937500003750000000000000000000000)
    half0216Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0217Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0217Rows : Rows :=
  SourceModel.build half0217Geometry HalfCapacityData.lines
def half0217 : Input :=
  mkInput 72 1 .bound
    (43131586285949648773347744132452303904576804461258307691712702641592054529649107023177 /
      270360793642634099821116562031266594929064522008776642004344375000000000000000000000000)
    half0217Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0218Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0218Rows : Rows :=
  SourceModel.build half0218Geometry HalfCapacityData.lines
def half0218 : Input :=
  mkInput 72 2 .bound
    (220002750141093181960219779160187220667686745425344130251686543378331882039 /
      1544918825449808475327234351874655026647190919991725000000000000000000000000)
    half0218Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0219Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0219Rows : Rows :=
  SourceModel.build half0219Geometry HalfCapacityData.lines
def half0219 : Input :=
  mkInput 73 0 .bound
    (1592630515822921843227787790479108891086024397567809103355181952090994295181316908727 /
      7754549674691572459491357870192778730814654242941366947892500000000000000000000000000)
    half0219Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0220Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0220Rows : Rows :=
  SourceModel.build half0220Geometry HalfCapacityData.lines
def half0220 : Input :=
  mkInput 73 1 .bound
    (21349698384875924021650929387319428860887650145110669752103512189317 / 135180398173121028532619408089682924683429875000000000000000000000000)
    half0220Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0221Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0221Rows : Rows :=
  SourceModel.build half0221Geometry HalfCapacityData.lines
def half0221 : Input :=
  mkInput 73 2 .bound
    (72193037272353551353005091350196890157438163706836043717947911949987471910445678262961 /
      491565092130936048095043403354308462068763614137367144421785000000000000000000000000000)
    half0221Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0222Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0222Rows : Rows :=
  SourceModel.build half0222Geometry HalfCapacityData.lines
def half0222 : Input :=
  mkInput 74 0 .bound
    (847168405417608662565625032633507042136785289084867 / 4166666641666666712499999975000000000000000000000000)
    half0222Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0223Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0223Rows : Rows :=
  SourceModel.build half0223Geometry HalfCapacityData.lines
def half0223 : Input :=
  mkInput 74 1 .bound
    (178160497097003959995437334153263596127013697821564870254265114306654354036117 /
      1081443181059195485639639161962901351493666196997103750000000000000000000000000)
    half0223Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0224Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0224Rows : Rows :=
  SourceModel.build half0224Geometry HalfCapacityData.lines
def half0224 : Input :=
  mkInput 74 2 .bound
    (859336543969323946241371547055649238687121708195366605321889924591276257910569 /
      5407215910703193360530252899672988016575244037988415000000000000000000000000000)
    half0224Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0225Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0225Rows : Rows :=
  SourceModel.build half0225Geometry HalfCapacityData.lines
def half0225 : Input :=
  mkInput 75 0 .bound
    (648172107456110803261911584378684541828713 / 3124999981250000025000000000000000000000000)
    half0225Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0226Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0226Rows : Rows :=
  SourceModel.build half0226Geometry HalfCapacityData.lines
def half0226 : Input :=
  mkInput 75 1 .bound
    (69053216366628237260020384275482552040585680577360683167825935298431420178491 /
      432498751092507612944928466663568995313146070985058750000000000000000000000000)
    half0226Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0227Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0227Rows : Rows :=
  SourceModel.build half0227Geometry HalfCapacityData.lines
def half0227 : Input :=
  mkInput 75 2 .bound
    (185609484224993196931014437587671952368202021552192542013582509287098252054469 /
      1210996505481014336895800463049597138542419082505443000000000000000000000000000)
    half0227Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0228Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0228Rows : Rows :=
  SourceModel.build half0228Geometry HalfCapacityData.lines
def half0228 : Input :=
  mkInput 76 0 .bound
    (3426033878901214910508992389454434935466287 / 16666666516666667000000000000000000000000000)
    half0228Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0213, half0213Geometry⟩,
  ⟨half0214, half0214Geometry⟩,
  ⟨half0215, half0215Geometry⟩,
  ⟨half0216, half0216Geometry⟩,
  ⟨half0217, half0217Geometry⟩,
  ⟨half0218, half0218Geometry⟩,
  ⟨half0219, half0219Geometry⟩,
  ⟨half0220, half0220Geometry⟩,
  ⟨half0221, half0221Geometry⟩,
  ⟨half0222, half0222Geometry⟩,
  ⟨half0223, half0223Geometry⟩,
  ⟨half0224, half0224Geometry⟩,
  ⟨half0225, half0225Geometry⟩,
  ⟨half0226, half0226Geometry⟩,
  ⟨half0227, half0227Geometry⟩,
  ⟨half0228, half0228Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0213_accepted : GramData.Row.Accepts ⟨half0213, half0213Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0213_check : half0213.check = true := half0213_accepted.1
theorem half0213_source_check : SourceModel.check half0213Geometry HalfCapacityData.lines half0213Rows = true := half0213_accepted.2.1
theorem half0213_box_check : SourceModel.checkBox half0213Geometry half0213 = true := half0213_accepted.2.2.1
theorem half0213_geometry_check : SourceModel.checkGeometry half0213Geometry = true := half0213_accepted.2.2.2.1
theorem half0213_role_check : RoleBinding.checkInput PartitionData.boxes half0213 = true := half0213_accepted.2.2.2.2
theorem half0213_source_rows : half0213Rows = SourceModel.build half0213Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0213_source_check

private theorem half0214_accepted : GramData.Row.Accepts ⟨half0214, half0214Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0214_check : half0214.check = true := half0214_accepted.1
theorem half0214_source_check : SourceModel.check half0214Geometry HalfCapacityData.lines half0214Rows = true := half0214_accepted.2.1
theorem half0214_box_check : SourceModel.checkBox half0214Geometry half0214 = true := half0214_accepted.2.2.1
theorem half0214_geometry_check : SourceModel.checkGeometry half0214Geometry = true := half0214_accepted.2.2.2.1
theorem half0214_role_check : RoleBinding.checkInput PartitionData.boxes half0214 = true := half0214_accepted.2.2.2.2
theorem half0214_source_rows : half0214Rows = SourceModel.build half0214Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0214_source_check

private theorem half0215_accepted : GramData.Row.Accepts ⟨half0215, half0215Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0215_check : half0215.check = true := half0215_accepted.1
theorem half0215_source_check : SourceModel.check half0215Geometry HalfCapacityData.lines half0215Rows = true := half0215_accepted.2.1
theorem half0215_box_check : SourceModel.checkBox half0215Geometry half0215 = true := half0215_accepted.2.2.1
theorem half0215_geometry_check : SourceModel.checkGeometry half0215Geometry = true := half0215_accepted.2.2.2.1
theorem half0215_role_check : RoleBinding.checkInput PartitionData.boxes half0215 = true := half0215_accepted.2.2.2.2
theorem half0215_source_rows : half0215Rows = SourceModel.build half0215Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0215_source_check

private theorem half0216_accepted : GramData.Row.Accepts ⟨half0216, half0216Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0216_check : half0216.check = true := half0216_accepted.1
theorem half0216_source_check : SourceModel.check half0216Geometry HalfCapacityData.lines half0216Rows = true := half0216_accepted.2.1
theorem half0216_box_check : SourceModel.checkBox half0216Geometry half0216 = true := half0216_accepted.2.2.1
theorem half0216_geometry_check : SourceModel.checkGeometry half0216Geometry = true := half0216_accepted.2.2.2.1
theorem half0216_role_check : RoleBinding.checkInput PartitionData.boxes half0216 = true := half0216_accepted.2.2.2.2
theorem half0216_source_rows : half0216Rows = SourceModel.build half0216Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0216_source_check

private theorem half0217_accepted : GramData.Row.Accepts ⟨half0217, half0217Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0217_check : half0217.check = true := half0217_accepted.1
theorem half0217_source_check : SourceModel.check half0217Geometry HalfCapacityData.lines half0217Rows = true := half0217_accepted.2.1
theorem half0217_box_check : SourceModel.checkBox half0217Geometry half0217 = true := half0217_accepted.2.2.1
theorem half0217_geometry_check : SourceModel.checkGeometry half0217Geometry = true := half0217_accepted.2.2.2.1
theorem half0217_role_check : RoleBinding.checkInput PartitionData.boxes half0217 = true := half0217_accepted.2.2.2.2
theorem half0217_source_rows : half0217Rows = SourceModel.build half0217Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0217_source_check

private theorem half0218_accepted : GramData.Row.Accepts ⟨half0218, half0218Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0218_check : half0218.check = true := half0218_accepted.1
theorem half0218_source_check : SourceModel.check half0218Geometry HalfCapacityData.lines half0218Rows = true := half0218_accepted.2.1
theorem half0218_box_check : SourceModel.checkBox half0218Geometry half0218 = true := half0218_accepted.2.2.1
theorem half0218_geometry_check : SourceModel.checkGeometry half0218Geometry = true := half0218_accepted.2.2.2.1
theorem half0218_role_check : RoleBinding.checkInput PartitionData.boxes half0218 = true := half0218_accepted.2.2.2.2
theorem half0218_source_rows : half0218Rows = SourceModel.build half0218Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0218_source_check

private theorem half0219_accepted : GramData.Row.Accepts ⟨half0219, half0219Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0219_check : half0219.check = true := half0219_accepted.1
theorem half0219_source_check : SourceModel.check half0219Geometry HalfCapacityData.lines half0219Rows = true := half0219_accepted.2.1
theorem half0219_box_check : SourceModel.checkBox half0219Geometry half0219 = true := half0219_accepted.2.2.1
theorem half0219_geometry_check : SourceModel.checkGeometry half0219Geometry = true := half0219_accepted.2.2.2.1
theorem half0219_role_check : RoleBinding.checkInput PartitionData.boxes half0219 = true := half0219_accepted.2.2.2.2
theorem half0219_source_rows : half0219Rows = SourceModel.build half0219Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0219_source_check

private theorem half0220_accepted : GramData.Row.Accepts ⟨half0220, half0220Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0220_check : half0220.check = true := half0220_accepted.1
theorem half0220_source_check : SourceModel.check half0220Geometry HalfCapacityData.lines half0220Rows = true := half0220_accepted.2.1
theorem half0220_box_check : SourceModel.checkBox half0220Geometry half0220 = true := half0220_accepted.2.2.1
theorem half0220_geometry_check : SourceModel.checkGeometry half0220Geometry = true := half0220_accepted.2.2.2.1
theorem half0220_role_check : RoleBinding.checkInput PartitionData.boxes half0220 = true := half0220_accepted.2.2.2.2
theorem half0220_source_rows : half0220Rows = SourceModel.build half0220Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0220_source_check

private theorem half0221_accepted : GramData.Row.Accepts ⟨half0221, half0221Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0221_check : half0221.check = true := half0221_accepted.1
theorem half0221_source_check : SourceModel.check half0221Geometry HalfCapacityData.lines half0221Rows = true := half0221_accepted.2.1
theorem half0221_box_check : SourceModel.checkBox half0221Geometry half0221 = true := half0221_accepted.2.2.1
theorem half0221_geometry_check : SourceModel.checkGeometry half0221Geometry = true := half0221_accepted.2.2.2.1
theorem half0221_role_check : RoleBinding.checkInput PartitionData.boxes half0221 = true := half0221_accepted.2.2.2.2
theorem half0221_source_rows : half0221Rows = SourceModel.build half0221Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0221_source_check

private theorem half0222_accepted : GramData.Row.Accepts ⟨half0222, half0222Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0222_check : half0222.check = true := half0222_accepted.1
theorem half0222_source_check : SourceModel.check half0222Geometry HalfCapacityData.lines half0222Rows = true := half0222_accepted.2.1
theorem half0222_box_check : SourceModel.checkBox half0222Geometry half0222 = true := half0222_accepted.2.2.1
theorem half0222_geometry_check : SourceModel.checkGeometry half0222Geometry = true := half0222_accepted.2.2.2.1
theorem half0222_role_check : RoleBinding.checkInput PartitionData.boxes half0222 = true := half0222_accepted.2.2.2.2
theorem half0222_source_rows : half0222Rows = SourceModel.build half0222Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0222_source_check

private theorem half0223_accepted : GramData.Row.Accepts ⟨half0223, half0223Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0223_check : half0223.check = true := half0223_accepted.1
theorem half0223_source_check : SourceModel.check half0223Geometry HalfCapacityData.lines half0223Rows = true := half0223_accepted.2.1
theorem half0223_box_check : SourceModel.checkBox half0223Geometry half0223 = true := half0223_accepted.2.2.1
theorem half0223_geometry_check : SourceModel.checkGeometry half0223Geometry = true := half0223_accepted.2.2.2.1
theorem half0223_role_check : RoleBinding.checkInput PartitionData.boxes half0223 = true := half0223_accepted.2.2.2.2
theorem half0223_source_rows : half0223Rows = SourceModel.build half0223Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0223_source_check

private theorem half0224_accepted : GramData.Row.Accepts ⟨half0224, half0224Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0224_check : half0224.check = true := half0224_accepted.1
theorem half0224_source_check : SourceModel.check half0224Geometry HalfCapacityData.lines half0224Rows = true := half0224_accepted.2.1
theorem half0224_box_check : SourceModel.checkBox half0224Geometry half0224 = true := half0224_accepted.2.2.1
theorem half0224_geometry_check : SourceModel.checkGeometry half0224Geometry = true := half0224_accepted.2.2.2.1
theorem half0224_role_check : RoleBinding.checkInput PartitionData.boxes half0224 = true := half0224_accepted.2.2.2.2
theorem half0224_source_rows : half0224Rows = SourceModel.build half0224Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0224_source_check

private theorem half0225_accepted : GramData.Row.Accepts ⟨half0225, half0225Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0225_check : half0225.check = true := half0225_accepted.1
theorem half0225_source_check : SourceModel.check half0225Geometry HalfCapacityData.lines half0225Rows = true := half0225_accepted.2.1
theorem half0225_box_check : SourceModel.checkBox half0225Geometry half0225 = true := half0225_accepted.2.2.1
theorem half0225_geometry_check : SourceModel.checkGeometry half0225Geometry = true := half0225_accepted.2.2.2.1
theorem half0225_role_check : RoleBinding.checkInput PartitionData.boxes half0225 = true := half0225_accepted.2.2.2.2
theorem half0225_source_rows : half0225Rows = SourceModel.build half0225Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0225_source_check

private theorem half0226_accepted : GramData.Row.Accepts ⟨half0226, half0226Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0226_check : half0226.check = true := half0226_accepted.1
theorem half0226_source_check : SourceModel.check half0226Geometry HalfCapacityData.lines half0226Rows = true := half0226_accepted.2.1
theorem half0226_box_check : SourceModel.checkBox half0226Geometry half0226 = true := half0226_accepted.2.2.1
theorem half0226_geometry_check : SourceModel.checkGeometry half0226Geometry = true := half0226_accepted.2.2.2.1
theorem half0226_role_check : RoleBinding.checkInput PartitionData.boxes half0226 = true := half0226_accepted.2.2.2.2
theorem half0226_source_rows : half0226Rows = SourceModel.build half0226Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0226_source_check

private theorem half0227_accepted : GramData.Row.Accepts ⟨half0227, half0227Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0227_check : half0227.check = true := half0227_accepted.1
theorem half0227_source_check : SourceModel.check half0227Geometry HalfCapacityData.lines half0227Rows = true := half0227_accepted.2.1
theorem half0227_box_check : SourceModel.checkBox half0227Geometry half0227 = true := half0227_accepted.2.2.1
theorem half0227_geometry_check : SourceModel.checkGeometry half0227Geometry = true := half0227_accepted.2.2.2.1
theorem half0227_role_check : RoleBinding.checkInput PartitionData.boxes half0227 = true := half0227_accepted.2.2.2.2
theorem half0227_source_rows : half0227Rows = SourceModel.build half0227Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0227_source_check

private theorem half0228_accepted : GramData.Row.Accepts ⟨half0228, half0228Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0228_check : half0228.check = true := half0228_accepted.1
theorem half0228_source_check : SourceModel.check half0228Geometry HalfCapacityData.lines half0228Rows = true := half0228_accepted.2.1
theorem half0228_box_check : SourceModel.checkBox half0228Geometry half0228 = true := half0228_accepted.2.2.1
theorem half0228_geometry_check : SourceModel.checkGeometry half0228Geometry = true := half0228_accepted.2.2.2.1
theorem half0228_role_check : RoleBinding.checkInput PartitionData.boxes half0228 = true := half0228_accepted.2.2.2.2
theorem half0228_source_rows : half0228Rows = SourceModel.build half0228Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0228_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0213_check, half0214_check, half0215_check, half0216_check, half0217_check, half0218_check, half0219_check, half0220_check, half0221_check,
    half0222_check, half0223_check, half0224_check, half0225_check, half0226_check, half0227_check, half0228_check]

end DiskCovering.N19.Hexagon.GramData.Block012
