module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block019
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7164, String.intercalate " " [
  "g fv m8 5v 5k 1n 2s 97 b4 e9 0 v 1e 10 2 14xq0p ntc74 1 1 5yc1s 4 hue6j gjdgxs 2 399v3n 0 @9,3 7 1 0 4 10k65 1njchs 1 29qdmh @f,1 1 hlamv 0 1 15j8i7 0 \
1 vhp1n 0 1 fqukl 89oqgw 7 15rbhd @f,1 4 19rm5j @6,1 1 19re4h 0 4 @x,2 1 1 0 @3,6 4 eqddyq gjdgxp 1 1t02yy @9,4 19 1 gjdgxr 1 2 0 1 5ighmw 5ighn9 1 v \
@9,2 1 @6,2 @f,3 1 0 13 1 gjdgxq 1 1 89oqgv 1 2fc9pj @6,2 720llz @6,2 @u,3 @f,4 0 9io571 @1w,1 -aiw2r 0 i6gn9 44ud8g 18l8mt @6,1 1px41 @2p,1 1ka1r 22f6m8 \
-nnrl @2b,1 o 9 i6gn9 asfrck i -12y305s9 12d418n4 r 2rrs2dtesifd jts79vf8ioe8 19 3cojfvpma3g1sr3k7h9bmxlt3z2up85lgv 1x7suuq4qdfqsxz1h9qwtw9cr9wye33buv4 j \
17fd2xbea5zcd 10n5z6m03uvsw s od0z0bqqz7o2w4mp3 ixro2mwtvi7jgm0hs 1a -r43v45pb3hffgca73sxykzd0zip0mpasj3o0gkr 1u41e0ijzdukxfkbf9ikgicr4ayk00o11yrgn5kw t \
1gbpuqlxdtujp9npf3cojx 1oms42xh1hv0xtpt6l61uzk 12 -fk8icc3pw4cp9agikg 5nogtxhw8ondpxbw8dd 1b 38wyrlunh7yib69yvk1eng86c7jgl1l5zvfk6adgt5y809 \
a7h8esrssccfg2bpzgekwxzhp42iv8enz7yc29nwp6paj4 1k -21y75j0yizg6oxdzabk @6,1 13 -6f1w2nzjdrzgxkuhv3ykak68gnetwj4auuio heyyrt33xez7g0cv383ke7hiqlczx0gi3nb5 \
1c 1iaigzpaj23dhi5kdixjtz1dnspqa4avchup7yf71a57wwgrfqez2fgb3y8 1osqq8d0ecvtpbl4p4iya6b2e37dmx7rq2qqm8zisbyorwqort7ir3h6a3p 1l \
11fiws6n5bheluf5kjy8jypmc4vvryviw8ao @6,1 23 -h26q90uv94h77zxftw18ebgwkeb5z79u3280 0 1d \
j7w1qn80cz5mmurrvba7mj9nv3wty2tpdizihwuf8wp6okhn1j8xzclojifqkh7bgyh 2z4b3sgh6i88lvevhd53xl62gzm2wopsj7yvhghfai7klrrqabnhfdblhcnool9pb0ao 1m \
-c0toyq1a6twed9vk1gl0a5ns667qlqc0y5pnbvnk 227rbcyeqd7l6x0ugj90yh0ii89nhgnrurjcgmd9l 24 -8li3xz13vnqu4uj9x0t3bda8kux9vyu1g4shhq80 \
oql3sbgwsej2b0a5if0bho662r7ttjxa96g5jgf7 1n 8d67dc4knujto5t3fe6gleeh7hu8yizvn0obprxhgb82koj7ie2v2wtfyfn11w864hgwtj4atjp1e0pzkha7r4oyzymn2afq1bncw \
jr344ppn289cihj64ih0m2jia9et6msafycbylxhg5q1xk1nh2ykxjhf2kt12sby5tjfkyj3qfbxm3dzimtru7n33a401ryia65h5 1w \
-dri3mgey64y0e7dz875pc1heklxr798y0rk3haseaxmcl0g5b1tnw5xw43k8tnwuroavc49z6t8hwyejqf2ftwffk3hqaa81adslc 0 25 \
-3mlpus1k0ayg9mbyimg2tugnjfxl94nl6mj27p2m05c9wkfu01a9iz5zhrjzm7h5zyed8yhxggnod9hyk38li3xo7kmf6x222o 0 1x \
-m3zrwykgwckcpfevzjs2hltcohe2rfxqo11q0fcfb1mybb4k3pwvicvgqlobmp2t82o73foz8v3yx5rdukpnge5d0awvrqaqo68et4rm5u5d \
uedr141aiy3iygus5ddh3y32t12wxkcasiwb8eubz46vshl1qmm15eh59rdbigji1fp8px2hocqy0mutv1ggi5vgxcx4muqkkqkz8z0ewppb 26 \
1miu9wq566h3d72gydx5ntdbsjdu1p8v8n64duz6t76oifou56ko1sqx7sbfnvijfxfkkar8ho40rsafydn5yv20fgtu23wo2ihn62w4mbrwg \
2j7593c3vkuakvekcg44fbu98f38qsp0wdkoxp8izxckndgr57vu3g7ffta3yjdmi4b3q5r7h128u1wkhl4ddihmes2rdwk7pq7qxqx18q53x 27 \
-3zowvt22noyak89b54s675pokoathvhfs892z7oju9a3nkbvbkrxv4g4bjqfdq6vhhlozhg64taz78dihxx0jfma1xlgc2ebf2tnvpjkm21v2rls00 \
7ul3hdrr4x1vm0nbh6z8wrtzqwi2s0dxdhfm42d62uupo8qnhdxmwxu53bmodf4ru5swd5whmceixlmx75sr6fqgvkc8ah10v7wju590vqvidacz8b 2p3xu5 @25,1 ab0k0qfs327 2h80wqfekc1s \
@18,1 eyoj0qzpts5yhki61og @11,1 8ryb7pfxkp3clzjc0htbkxd2mjkp67ekdisxs @u,1 1004bahv5xsq9rghmri43myora4he7ydgbemy1ztj4 @q,1 \
5hasbutptrrryrnh3klp1m9puz6fxmfu5hp2h1a05xqk98nz9exp42tg89c1ksrfvrnstd86k6eyk9latk39inkvmwwfc1kxup1edc @g,1 \
462i2lgh3hfn3qu3gitraepr6iofnivl8zqj4nq10q1q7hmscg76mkua79sqqf5wkaqirlypttadhjfdt6yly0qy3llx2v7f8ijn7vufzpnkn7668 @f,1 \
mgzkqagsgvhhopt5ws0lamtmezwuhan7b924suvyf8718jfluo7vbayk62i421cttpjdukftbcznpqg3iy38kve08cjjvzt397cedu5n2tfheui7aea800 \
i337o46bgtvwe61og9kg9zf8hjtwdfolqspijumubg3bhd8p0zjdlwoy6bf68jfj3p1yyhty4lnzg8wszwpl3jvyg8hae4doo8lgn3lxtx22yc5tckpz90mjth \
19yy158eljss9o6v50f0eu705cvwyeh89gl7l3tjxmuwzblpiuw2f25sqni642u0xdbwheq9m7cphs78rjc8v9q2li715d8r9ipkcta2r6nysblxy0j5qrzyktv2txc fv m8 0 1 -8ycmf7 @2v,1 \
-wo2ix 117lb4 -814nsf @2t,1 @4,1 @s,1 97 b4 0 1 -cpvnyl @8,1 -9cka5v 0 ciwt bwo3k 32vszd @i,1 6zkp dpts ycp uv4 0 1 2cjd 3fgg 5n29 0 1v52ad @3r,1 -ethnff \
@k,1 -29pay3 @4,1 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b 3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 m9ownh4dhnqjk5ewv \
dthecqsgfcsdecc1s ldsbl5m67wowt1s4 @7,1 5j1r1j 3b2ozk @7m,4 5v 5k fv m8 1n 2s e9 b4 97 @7w,3 17 2 nasg7 @1u,1 @7n,3 3 410jj @4v,1 3 92ou9 bwo3k @7w,7 \
7j341 @1g,1 1 2yrx7 @l,2 i27qf @7z,2 qzaul @7k,2 1snyh1 @6,2 wb0c3 @7w,2 kkl9l @i,1 4 2es8qp @9,2 2evxqv @7w,e 1 gjdgxo @9,5 5ighn8 1 gjdgx5 @9,2 7 @9,5 \
@i,7 @3,4 10 @r,6 75ntc1 89oqgu 1 qom33 @o,3 44ud8f 1 1 @9,2 @u,8 10 1qjcbm @f,2 2eb0ws @9,3 @i,7 8o2hhl @2n,1 ya0h ntc74 40hvt1 @2l,1 fjinb @4a,1 4ks2h \
@5i,1 aeba9 @6,1 -do6kz 0 o 9 @c,1 13huffq i -3d11s4d 5hh856m r 16ekz3udgcv 39kne25y1z4 19 1evnpc6vy9awe188kp8ogwgw02xwh93gmf \
fu2c75vu471v1p0xkyj1wderuj0hwbn01s j pc2jfe0b6iyz vhug1qsrl477 s 1wnwuwfm9uwfyfyj1 11i4hwosw4vffwrcw 1a -18wj5wdjemoyzx231j1q3qbgo0u5jtc5cpvwgh1f \
2ix3dvqkioqv8xh6y4xtzhkqrqg2c16dwx8gzon4 t 2uubza04fzykv4jw25ogft 1z5zhqir8wstm6oobcidm9s 12 -28392t2y7b65gtsjq4 7gy3cr88orfss26m1d 1b \
1k32o8v7h8yyxhbrl8lmkt12xn81d91gc4j1mjifrl67al 2e9hxjl4ykzxlmcnux9a4rler974jhd5wgfdtuz8pvlmv4 1k -2vsmyuu1ws9ve6igmg @6,1 13 \
-2c267okuanlzvkuiz4swv5ajnbiy9ybk r0o7fj4ek91rghp8o23t65jhyjv8lwu1 1c i374rhsg3s9q3qsfh1zalgtn8lq89wco9br54kqpt7cg8a84rdcoju \
rqp657l17a21ljgtmfwea514txcty9minf9zwaitw75nemfznuqyht 1l hxpoxlg4ozlgbbdee3iq6dsdeedieps @6,1 23 -w1phmx9s1luz8cajhtn54oyihyl21a8 \
16afz3ymjnvdprdmafqrvkl71i2x8s1b 1d -a5pad6sfo10bifzxg7livry1bhklvezmb136ak46jcmijxkewvapg222n1dmxj \
11jh5z5tiuw4q2zll7wt92uk5i0uolec821qoshc1dm0i2xzd2yen8fq4uv7e8k0 1m -3hsjtvsvfppp7x1sq3rj586gv6ayjedr1cem8 gdjqbsjyc999t5n0g4tsnv3t3ujg1obbuof9f 24 \
-52sj04tbzrmrb1p3ixdslbelvon6bw4pgrjls 1d4n6zdnv0rrtfgx1cehdzlbfbjmc50xzk19s9 1n \
47016q1we60t5rrubvfnjfz1ow58uj77m6x5sne2zyk46td9e35ykgi618r7mdfzxqaff9bc6myoe9wyppdmv8899w94lxmo \
cj4zcb5m3pma719rfebwd4t6g9higmf8haaxe4mz4lbekrvlg71k20s0v6bi173st8x5rwihgiox6ekh4tq2gcmyhdew5on1 1w \
-7o591hdnhi7qm9rn116hsf06ayhx1dy47awqhdsrrtdtk4m32a61b3a7guwla958eu5ujo0f10lcjel3zk0jiuijotk2lmo0 0 25 \
-74s4i9eqgu8pp3dpv37o37829hnzuzn9njeg449kf5upc6o1pj7kuknwj0w3te57oe7cz13xl11tpf8ezvddxei2qa68 \
1sg51rb35o8bqpw9276uc5tvs1cscnrw2gwf20nuqdbwxtp32baiakokp0wi065ooqzle9scs2o4qmnhvjoamwnun1wzg8nv 1x \
-j0s5hnzy4veffkzmu9w02t3dfdqz16e8i95433109x45vqtm3jdd9xrppu7oicdj06orte41sjb2312pm688je6c3g95l2yq6933jlw \
r3z35c6ui83rxxcv2j9c0rmqnb2szv0wta2u9uffk9vob6ooy9otkcxt6j6gq9mf7t1yaf25utefofxfjroru8fp6pradon4f1qqy4r 26 \
18eqaquwkwst3zu00fixxhhbkcnwxzyi9vznin2b4dmxlrs8961olqkhetth786gy89vo3a0v89g6rw20wbfbqgplvwjqyerlihysbnk \
29bx9g0kjiobbts2l7ls02aw7xx8ezl2qfu8itjaaotn0xk22ut2gp2tfjlje6sv9nf5uv96hkg7b1bsanb2bipb3k59v51xd9588ue9 27 \
-21apn0on0he5xrvddzs8syzp7uezkr30kqvnwmwtp4yypc5phuxnuwo76ahx1glhw1akikdjuxsbe7lik43mixv3cmih2lxqsutqc00jt4zy8 \
49686nbzw5g4vouukml86m0c7efrnx6vddcdtfmlatcyutyzur7e097rn6amcfhcpvj2cucwjl9to7vouru0drlbo7kxx7uglb9z2kzacsjwr jqx7pv @25,1 6arot5cybf8n 10adfw822dy4g \
@18,1 1067c5t177t7a6fhxj4 @11,1 4bpupnzwuk85jtxazghco70ed2dzxyfi8 @r,1 ceu817ro8sj96dbdfq1908kwpo30h18i2qui9s @q,1 \
2cmtky3t6ynv7tjzxpd08mmm7svqsa1f8usfp6b37h0fqu5gma64egkgxwcn1kdk3tr5dsgf4soax198m6co5jfwm63dtjb40 @g,1 \
4eok9vnrb6m606q2n40x20cvjznyk0coq9fzdurx7ebehjqiepu5l049wqbc4qw8c1ylcs8w0p0e9xofd4imdf2fq6shcrild12f9bu75xj4 \
h0owqlbzklsjirfeaicwqg1ctlr2norhhhdj9qid79fvfbvzf0tk10v2kp6hdpxevi49fdfm6d3aovirf3c1j2daoubrovdud93wabx5f67n \
1dflkx8d62tkzka7auxd8use7jif9gsj1m6m1573pv7dgjqta2sgw520346y68pdf6cl06b7wi41l64jcvaof630rtglujppmcqa7ylxefmypk7b4 \
3ld0fdiwueks720nmjfthgi6qpjduud8jq4cqomr96f0mhjxxqlvxdligxnupm3upxyj2tzr1et8rd8fnmiwwbrcofdxvse6h14beclssuvib8qnet3d \
9p4cr37n9jfn015im6s074jursjsrmdtyqt1ureh9y17fj3gxfsaxn6ddjvo0ejyr2518ofpl6srwbzf51qqhxodvgygwkpo6pm4rl5yv1noei95wf3pog00 5v 5k 0 1 -bjz5zj @m,1 -9d99fv 0 \
-9l4mn 0 -2cbbcz @37,1 e9 @8h,3 -8lrv3h @c,1 -35ukr7 @8,1 35g525 0 82nt0p @6,1 @8f,2 @8j,2 0 1 5n29 3fgg 2cjd @8h,f hvotc9onynw021pmn @8h,5 @87,4 3 5 5v \
5k j 1e fv m8 @c,2 15 2s 2a 0 1f @g7,2 dh91c7 @7t,2 7 tro8w 4 fa397 @9,2 5fcb3 @9,2 @8k,6 1mpmn @7z,2 2viwb tro8w 1 aaxj @5g,1 1 4dvkn @9,2 1rc5n @8w,2 \
71csj @6,1 b 2r7jl3 0 1 2qvjbp 0 1 1 evu4g 3 @8k,d @gg,2 2 0 1 e 0 1 gjdgwr 0 1 9 0 1 3 0 @fs,5 @3,7 x @g1,2 m @c,8 @3,5 @gm,2 @6,3 3 @gm,2 5 0 1 4 @c,2 \
h @9,2 1f 0 1 27tcwv 0 1 ebk3v5 0 1 u @f,2 l @f,2 b 0 @ah,4 2 @c,2 @10,3 @19,6 @3,4 @c,1 i 1 @3o,2 @1x,a @4i,2 3 @f,3 @43,2 1 @4c,2 h @9,2 3 @4l,2 3b2oxv \
@5w,1 @59,3 1 7 @i,2 3 0 1 7 @r,5 @x,4 @5l,3 0 1 @1l,d @3,d 10hbtp @f4,1 -2qphvb @s,1 -fvod evu4g o8ny7 @4,1 28cyz 0 1rs1 ntc74 -1b8j7 @18,1 k 9 -8tlj8 \
cw0tu1 i -aximtn9p 7yfmeza8 r 4m6s845093x 5x63bptap69s j ze3wlhv 13ltzb54g s -2zmgytqmsvs1 gdilmr1o903r4 t 1xrwrg2fdm286ajrjchp logozq2tq51xqhwusymo 12 \
-25yowapiysz1pts 45tbyler16x8g3r3 1k -aul8ikbbmjwcyvi8 t4pbq5v98cgn4q9l 13 -co8si9tasy91ie3eunt4akd7slmuttds 6xifb2dzgldldw9cbfm46o40j98grf8tt 1l \
1r80broi4u8lghx2w47em169gr0unhngg 0 23 -3asrxnsg9ymo7m5exxq6vtcbqw49o9og0 0 1d -baxbd4nqdfkjk7dlxalby55yn955tw99zjzrj \
yprmpqdx7fvs5ba3ee3xwf5atp2ptkz5klljr 1m -3y9zsvz7baeu0qvh1qiod79sq6jphqlwuh1j4 0 24 -14tedw7pk823xb52ni38c9gp6h7q8lpaixnnk \
bkl7kksn2haldrrd4spbat1rlwcwluzpuv76l 1n -6g1e3eug87kp8rn081ggjjpgyrjnhicwqaowqjfnk 9jn01qiihlatqc8dyag6013ct0gql996kdinurfdov 1w \
-488tlcli8wn0mp7po6i9i9sbtwgbuus1b4khkuizm9 0 25 -4er86dekbz9lvvchzfcvho9nv8ne6g62m5ndvsp03u 0 1x -aeg7fmzwa0igruzxzeud3x3kf2523pbu881wik6sc97p8alfvwko \
bub2yl74td5z7k9sodpsgqg9kws7bllx1kyl9z6uf6l49mvnj421 26 a44fqctyjtdlnq6b40562o3aafram9ljxm9fiz1tsl2iq4buatxc 0 27 \
-frn90j3k4et39hh25hoouzmp82up41rkpft89218xxwshchsf4xpefxt94c 10wgfevj0v6u5fgww12xqrrgo10u0cs2gz1t2zvd07fu47n896frscw0mbyz @1m,1 @1x,1 htmhotb \
2yl1nuwncl4w @15,1 34bbod89p8k9qornk @14,1 5ncho155fefl90bgkxfx7fen03nl3igfeo @x,1 36mgw1q8a92r5nxsenybt5s72dj9f9i9jrao2rk @q,1 \
fy4vbfevdud8legcsm1xltypmn6m7jjujbcfk0s2v40 @j,1 20it2gf9pldt857och4ujvnm1brw6ookl8z5t6l3o3upzqaitni0hs @f,1 \
2hyvxor84ur37qwxwk5s9s1mapotdy5piic3cnceka4w0r8nslva2uf3j6rg4ni8 35tqrw8l83wxwyzsqp9lri1qluj8912oewxqwn1veuu3eaf643834e1hbh9o0ttg1e5 \
7sczl1dhdod5jqyh0eczvzd8ha7nezx7u7dp82bdwbdvzcocjnkbcfdbb1nvt3si9aknta8 3 5 0 @jv,3 9cka5v @o,1 -1bwsk9 @4,1 5ops7 bwo3k @k7,4 @jv,2 wo2ix @hs,1 9vaa7 \
tro8w 17oo5d @4,1 9 p @bg,2 2ocxkp @k1,3 @bg,2 hdwufr @i,1 -cs5lkf 0 -dqicx tro8w -2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 6sq0oubyy5hwy68 \
en84al3oa29jsx3 xzm3g7nuqrhkqv4 5560u37vidmzyvc9 2cz18mj5muwpxv5s 4qb06mazm3kcuow @7,1 xhtr6h @i,1 @b4,4 @be,4 1n 2s @a,4 v 1e 2f 0 @5h,2 2 2cgot qsi8 1 \
2t @qx,2 1 0 2 9v79h @k7,4 @be,4 psxd @5w,2 3daj7t 0 1 jsd5t 0 1 14vmjj 0 1 1nwir @6w,2 1nwjh 0 7 byyp @sr,2 2vvrjl @l,2 22tib @kv,3 @6,1 @bh,c 2 7fkcv \
89oqgt 1 g4ic7j gjdgxm 1 2 @6,2 @f,4 @9,2 @78,h 10 @s0,6 2 0 1 6 0 1 2f @c,2 gjdgs9 0 1 l @f,2 7 0 1 7 @bn,5 3 @3,5 @aw,7 @sr,4 @3,x k @a8,3 @at,4 0 1 3 \
@bh,2 c839 @3u,2 z36ql @50,2 11 @i,2 7 @gt,3 @aw,3 @bq,2 @be,d @bh,s @3,c qchexp @12,1 -2heb 1uz9k 103 4xs 34d0fn @6,1 3oep @c1,1 58v3 @1u,1 -c1d1 0 o 9 \
1of5uf t8d6ha i -1whv86l 1mgqcyk r 8e6unnyujfj 1ofiy90qxny8 19 10sn2p7nq2qc31i5lbouh7ozti7ob3u51 xr5jqw4j9lfj1bkm6dm22hj2g4pdi0hds j 5q77zmej85g5 \
3ja3qe6ha1xi s 1n1pci6ahead61v7n 17uqpodcx8uw1kzeo 1a -4is1z4mz4eocbdtb2wincsxplshre374k3p emm8ufhn9x1hd4yww33gsfib5qjsufy7l6o t 13pq9x4ueffprt3gh8dpl \
zfsos219fd5zntm7l391b4 12 -3m1e02gi18tvnon0 yaa44aa3lk374we4j 1b 3oetjpjyia0160e6xrq2d1ehozkyccpi3g8xfvx75o3 grm8t1tndg8g81bax5m2md0ld5dr4ywtyl2z1j97tog \
1k -bwu7aogii130p5khi @6,1 13 -qnp5weom3nxn9nhcpo4ymvo5yybzr9c vp9u3swh2ur0qkm0jkvwt4p005i4y7e5 1c \
4fuozel5j3tfmu79vm8gckhdbaa5tj6w92ay73lnktf0qkpcfswp1yb 4x2njvjrnk01lguk9wyccsl59r0p9n283hor8bp3bktfttjdnh0dg14 1l 3ub4mhcmri70zfirk799ihg6jby39uo @6,1 \
23 -zkbcwimej9pv7acf1shoih1ivvlededc 0 1d 5ewhecadhavf4xc7y7yfcaoo8jeezj7d225p1fka8rc8g8jd8t1nx2tgracqav \
28me2tdmh6w9iycvv3ztvwgp3pcx22q7sxtnnldd94nd66qx3imu5alizzrttc0 1m -7g7op92t67y9c1b9z3fbrfel2ugazmyf25f 1fpwllm9k0eeno711hfa3pvl458uw0qylhnh 24 \
-1o42yt1ikzoukliw41bnwlkf4ss9u90tr4w 506mzrpb861f2cajvvo7bsls9sq7qs5o56x 1n \
31sjavurjaiigq97cfm2hjyy1x6b2yc5cajjkyogg9p53j1sdxp1jve45jm2uddp3awl3te5px1otvvx8urgyc9tkq8w000 \
6atc7xas1i7tw87svty8kshyl2f1uon2jyec43bycfmgadtvryykia53o388b8xtolj2vovhzurf4x5to2nmlunjnme6ulv 1w \
-4p4tewl97xg8k454az9uc20tqkd44uw3mizaslo4m7julhv424nq8l0tka0e4y0t1o0oy2z9g09bz2pnejidydx7fwml1c0 0 25 \
-18pia7b4b9t04orbqrrm6vrwizxmqacte5oxgixt5x8u6d2yeysz3z5ujupough23meh5u0elnwz5dxav8qgozd75ds0 0 1x \
-gbftqfjjw4m9e0ewg7w27oyxq51soh02w6os235vuszdvv64lhd94zdsshwxqv9xll43nufplmbdo5cvtsw36eaeosnkdkpqdnaw3tq \
n7dnokbopgpypsd8oekm9em7h0f1c5z6kn3n74d2ejmxrvdpy2esvviv19z7ehgx04ijdtu0y4afm2pq4z2diqfjp6roatzc88dw7sf 26 \
54xfmq0p5gtlokfce0200jzpkwh25g5p97r7ks5wx6qbhwota1k6pmuog60omrh7so5qfs2mjcgmpnen5s5uvg4i2dv4rw2hnwg8xxc \
7qgjw6rw8hknklgew4uvf4veho50g1zq6vp7qdgcsujn9agkncsxmmiacfbqgttn01i6gly0bdfh7cwkpnosi8t6ke983lzs2qsmqlh 27 \
-3jwgzidvwy6jxc7mezm4j4u215ljs3905ow5cyjlmjsd2xwfcupadhuybwvjncorlkhlj4ikp9h5d9sg5a8l6um9cz863e79njxyx9ukwtks40 \
7d9zh3pyjteemhbokg40hx4qs6nn220plmzvxin46owl1i6trqd390qselw4mv4bfk22gl0ch39tcbq6pqhgcexd5g5ykfx68irhicq07h0v1t em6l8n @3q,1 cq7kn0nbszr 2ooublmsp2bk \
@18,1 1mgzm8ht8bt6q3z7k0 @11,1 gtt1fztgnfqgamwvx14wv1fejscunhngg 12sfg77p60aszr59s42gkseou3xn60k7y48lr 7a5ab1yk1vm1xrfmwikv57xld7asmz6blm8gsg @q,1 \
1wfcgf5obpimrvtteaqlbv2715wg5iysobu0harfdwg1f0v3d1ajz9vvcsq6pbri9sw3lslquf1jm4knipcr1xossm9kd1c0 @j,1 \
x8ouio9z62djxq16xgkj6o3d7tto549kjow2u166utu1k2zz6cckgd7imljtz0mc0k329st6zl3nkve5jne2djxcvn6q6h1ym8yn5ix39j4 @f,1 \
m1cozktdrbxqnsli89bjwoizwf7ryp0q5vaf8hspzhbreaq8yuo6trcg64vgrx6tbiueqsnq34h7smx2oc8m1vzlvift87bi9o7do3g2wrypbg9qio \
mo6ima2we0gu34dw4f1xtr32fmeme2otdf0v0mx6d3ijr4zut22efh4bczkt2cbzglvh83mu5q6bpq99ry2unz3pknupvm83w5o9279nythn1etvhfa4d \
1jzgb8fz0f6cknl0m2sm5gc1dk7bx8cb2fkf8cb3uoca7sk7bdxalxhjai1w8hj7uxt86cbp6acif2r78anexk7jmzplsrdzffgwe7nidu7q443ovkdd72cwzk @c5,6 @w0,2 -9xl22l @2z,1 \
-t26fb @2x,1 @c5,6 @w0,2 -20fh7 ilsnk 3qo0jr @i,1 @c5,4 0 1 @c5,4 3nkmzp @c,1 @c5,1 @k,1 @c5,2 @nj,8 o7cecj8yh5sis9x9p @nj,3 5i8kmb @16,3 e9 b4 5v 5k 3 5 \
@w0,4 @c,2 v 1e s 2 6eg97v @n7,4 3 2fwjpv @6,1 3 hge2np @68,2 70pw3 0 7 @c,2 4 14sm6r @9,2 atv1h @72,2 augb1 @o,2 1rsxmr @9,2 1s7fb 9awbs 1 3658d9 @6,1 7 \
3609o1 0 4 4npzj @cb,2 imv6t @l,1 2 70ptb @oj,2 @nj,d @9z,2 gz6ps @a8,2 flf3i5 @6,1 18 gjdgxk @ns,2 4 @i,4 14 mr2zb @15k,2 10s9ih 0 50sb5p @8p,1 efbit \
@1p,1 1ffjbv 0 i4a9p @1b,1 7ojdb 0 -11a4d @a,1 -525z1 @9m,1 o 9 @c,1 mobodc i -30tocpn 4kwwk5c r 31qedk76l9op af0ig3aloidc 19 \
3zne9g08ovb3odx0cbb1xsqj7a27p5wfx5 10d5zcg8rczujjscb76py1vdoxke66ild6o j 32wrd6jz4e80j 4m9pcazqeqvxs s 2rsau9rqlngv17qat 1dhv7cxnn00hkz3sw 1a \
-1xajaqvsr0q6xc3r9vgqd50btsdlrq3276o0j3qb 3bzresopwmrtxt9qi4lchfi5lb3bfa03gupd5c74 t -1srbkrqxzhntkmxashmic81 3f6ef678suud0c1ifvos4egw 12 \
-ay7bawpuyh45e5t1ou8 15dm8z6xj67wuq7drcn1 1b lkq8ioq11afhvc0iijotij7mbzql8xd1car2bhqqarbpaz tv0z8wkv3y08jb6nkutf36f88y4jyevgjoioso8b16olr4 1k \
-ffquwr9lif1axsacjcw @6,1 13 3h3mya5ni65kmqx50aya14u8zjazhe6seznk 6h22sw5j6nntexjtw0l5coqo9l3sc5jmxmp29 1c \
24yt9q91r573irzkln2srynkm8j010juy4fc3208lmam5di1113kz2o5uvk 4ipwwso8ttyj50lob9nrptmxuo5ma7y19zyqg4a5tlbnwoit71etwu4g729 1l \
-rmdcin648su58fhreqyjfwi25wfcwk9jcow @6,1 23 -4615n4t6cedn89pp9l8tyi4qcfrw3fu18gfsw 0 1d \
-drrz51h8x4jtec9czdsmzyjco565x6gp8lf63hskly5uj9e50xvkeo86c85c29k2l6zz 1ol8gj4lx5g96x72fw2djsijseadw2mze3csz3dcowqvvufsbm8ad72xp47upk1m9081s 1m \
-1acectf63bj6etb3o2bh34911vk35sak9edcno31ts 5tw3qxcmuq8odk6l92f0loxczfuitalcnezmqrp4iv 24 7gnz7uv64f1bcq3o9mkf6cga99e17bu8vq20mo3y8 0 1n \
1cwu7upggwsiha5gi9hc7dmy01txeitcbkgrwukp93e9p9f0dcqdwq3lceuf2xbm71n4uycz5pegumphvrr5azzxjh1r116tr5sbgg \
3zvb379xfjqppg64frzmb2jl6i2dl6g8t2t023z8opq4o523gotchrunvea5khdtvs1hx23wbv92l9myaf3g1g8zrwctfn4ynargif 1w \
-spatv4iu6h6eok1tp1rjst6f9463mu12e180d9simg6845eww7q96zur0p3w48ev9ysmdn5dqyoq8x1izsf84bvlmg95fq240uadc \
1byfp2fb56kwkhe1h9bvfouj260sj25exoxo0pbqw8kpk1op5k9s5xa7ygrdutslylchz0paryf0v37nfh15chezxas9t7pnjrl5i5 25 \
-3k41jp12900r932qunt5az1ms19nezyfr4bfbpqy69dx1m8z956d9b9r033iyo9ozmvc69hmfxhol98jvxv4jsfjmg806l8cu8 0 1x \
-96bzo7e9st0scbd8xhnyy0pvpywomhsrt3acd4r2i1t6l0np0a3gsccc8wzj5c1rvq8cc4kwwzuez42mz8k0ykjm2fpr39e8j28eerq7ai1jo \
e2z6eyk70ribq7wz3sxstz20yy83zcvvi6qxoc4yrma5x06kqhqg3wn9unoavln0wt1i6njkv1jgmk4nk42r7wsepzs3345o7be1y9bsphd2d 26 \
6n8vf8r9m6euhdganz3lvgd5f1xoxuaujyuimfdg6d21o03wi514lhfzdhcd0gh773c8d1jsdxsmhv0qtkpcvl1h3zh0lwmacuiil9th2ez9c 0 27 \
-7oovu3ivsxfhkmvzzz1sdyjqi7hdairps8smogt1a7zmeip14oz8i55q4a1zn46yar6lcf6cl1lxz3jiswp5zytjcsi634tw49rm5l0ui9demswkqeio",
  "hnzanyf7ddqfalprv3t18k1iprdmn28tj6eet8ympjh2reybmwyj3v57d2woz8j5jy8d5ydbxja3q7xcnvde7ok1taq4h02x4s6hlhh7gvxodps9fvsj pid4x ilsnk eypoi9p21p7 \
2303otgiqi2o @18,1 4pqnjyc0h1rwap2wzv28 @11,1 g1olpgnxawa25pj6koj2smmicooprdb10afb4 @u,1 1hj69v2n1iojinflztkewh8cw8svqdsrfw6vtztxs00 @q,1 \
mbi8lmyak4ve6e2bga8teovwwv84smtq92gtjgit8lm39e4u6du9ime71xc63oe30gi2cwomo5x8khcasxo3cgf1zn4vjpa5yfw9og @j,1 \
ud1ycmgjvgwk8jfhjogld497xd90uykau3fu688obt6gdazy5mqexnanciagewjoaz3c8dwzv7kw9e2q2k7gt1q48h5n7f0f032tv12plbbgm79xc @f,1 \
1hhvy44k2dzbf9r2ze4mrmx7cev5r71kwrmltvaoonb61az2l8bd51vuev3lfm5pbb5rum8b5ig6pnc7kx5c8dltb3ew4sof344amy0qufl86ba93uc2pa48w \
4tij769h3er59n47dypubueds7u6va2sgbue0y7wo6hmf84c4e04nsdjvpx1l82xxdwbnoyz2lvrm2o10heb7oii88mlu9apdgzc2f2paelpw7aj8410gtosrav \
df6rth1sgb3tjjgo19ia98l2plrsu7en96m7et5fx662j9y4ej71i25i8ur0yuezykt8nxufznvejxt44c9yg853ydwx5w7255sln8hrxna1fmngdukufyo7fd0jn5s @ur,4 -4zebmx @2z,1 \
-82wap5 @45,1 7tp5x @4,1 -iy68d @4,1 @ur,4 -wjton @31,1 -1buozn @35,1 345xqz @c,1 a3h5zv @ur,3 9 p 0 @ur,3 @7a,2 @78,e 96plcv0h1z9f483cb \
6wqp6de87oe6p660w @78,4 @6y,4 18d 18g 18d 0 2p 5k 5v 0 5v 0 1 2 51 0 n @6h,2 3t29f @6q,2 9gt0mf @6q,2 33 @9,2 8gbc9 0 1 vll47 0 1 b @c,2 2ley5 @c,2 d 0 1 \
3nno79 @ed,2 7 @ev,2 gf @f,2 n 0 1 13 @i,2 j @68,2 b @6,2 qb 0 1 r 7fx28 1 h @1f,2 vmjr7 0 @f,4 cwz3 @85,2 kkc1 @jy,2 3f3it @10,2 nqm7p @c,2 ozlmr 0 1 \
ozlnl 0 @fy,5 @fs,5 7 @9,5 @g7,3 @142,4 @i,3 @gg,5 5qyxf @29,2 973ox @20,5 3 @2l,2 2v @9k,2 3n @9,2 2t 0 @3,7 1c gjdh4n @16,4 p @9,3 0 1 29 0 1 3o 0 1 62 \
0 1 ac 0 1 j7 0 1 15o 0 1 3lh 0 1 174t 0 1 gjbr8r 0 1 5pq 0 1 20s 0 1 12g 0 1 oe 0 1 h8 0 1 d0 0 1 aa 0 1 8f 0 1 73 @1c,5 5b 0 1 4p 0 1 47 0 1 3s 0 1 3g \
0 1 36 0 1 2x 0 1 2p 0 1 2j 0 1 2d 0 1 28 0 1 23 0 1 1z 0 1 1v 0 1 1s 0 1 1p 0 1 1m 0 1 1k 0 1 1i 0 @yo,4 1d @3,5 v 89oqkb 1 5 gjdh4m 1 h @9,3 0 1 o @c,2 \
10 0 1 1h 0 1 4d @i,2 6j 0 1 a5 0 1 gp 0 1 ub 0 1 1tl 0 1 2y4 @r,2 eelenl @l,2 12dogm @6,2 3m7 0 1 2ir @9,2 nt @9,2 u3 @6,2 l5 0 1 7y @9,2 69 0 1 a7 @c,2 \
8j 0 1 7b @3l,3 @f,2 5l @c,2 4z 0 1 n 2d1xay 1 21 @c,2 @3c,3 3f @f,2 1l @9,2 @2c,3 7 16iynh 1 1a @9,2 2f @f,2 15 @6,2 b @u,3 @9,2 5 @i,2 1v @6,2 w @f,2 v \
0 1 j 89oqka @rd,4 a 44uda5 1 17 @9,2 4n gjdh4k 1 95 0 1 jt 0 1 dl @f,2 7o7 @c,2 44u7ni @6,2 647 @6,2 wx @o,2 wv @6,2 54 @c,2 3l @69,5 8j @c,2 1r @c,2 \
@2f,3 2j @o,2 4f @c,2 3x 0 1 3j 0 1 37 @73,5 o @o,2 2h @i,2 2b 0 1 13 @r,2 21 @9,2 1x 0 1 1t @70,5 t @f,2 e @1f,3 @i,2 @70,6 1b 0 1 19 0 1 b @i,2 l @o,2 \
15 @l,2 13 @1c,3 0 wfoaup @bk,1 -2hi7yl 0 -1j4iuf @c6,1 uhrxr 0 xzlwd @by,1 ostbh @cu,1 -n4in @4,1 q 9 @c,1 yzntpd i -4v4bejiv 8n0zs1fk r 3jjfficahes3 \
81c9246wd2bk 10 kw3abh w5d08grlg9a8 19 -48w5kfthttztxo7oaandp4yb8jmf6sgch09szmnkur5r5 t663whrnxlaaz18s30pclnefoozfdip2240qcchr59t1cjiry8 j -1keb0345l08b \
5mx08q1r3sw s -4e4qfzybs44w94sh fqaxlbga4um562o 11 ofak2nmuke76d 1qx7qd9t4jegkoao 1a 66ulycdwm3unbpc2chs36qyizsukogtbwj6ktkwg3nkw2q9ob95 \
1l3f07xz439a3p21dr9yxxa8dfe1zuxlky3rjf5nzasg2ajoxstkao t dw1ozpph9jqc3c5gupdatl fkhmgfkjufgl0754x31p38 12 -jk3cfvqjr415wuv6ff4lv1 1q9yhtqa7dpuc0skjoc6scw \
1b a97d03e0fh5j2i9zc38fl4vr5qzpuepg3e80450bkiouqgwmmfhs3pg7 1kibb7mkpdhr7g4zn2uvhrtpir7sf0omc40divi4tum0zu4lhk0hqadessl9w 1k -13r1x9vi0v00s9ci68 \
gqi0sty02jdzjeljch 13 -abq1xwc96gy2b2w9ww3gbprlet6gaoqnb 8u0ovfxs82r1mexa7rquxmw8gqahos0684 1c \
1c9jqqvfjy7f9wccx5l8my3j09lwyhakjb5bcm180dezmswcta966njw5ge2r0bb4x7k 80kceqxi3l84qtmy453c78jmp912nog52acnb0ftfep96ksb8ulivrv9cv11u11m4dax2y4d 1l \
yzrkntakvzy94tgwhrq3ody1upv9rsw0 36hj18m8py3z56t9fr9o3gvrizduuipzd 23 -11ueszy9aqs9e1pb2wnsn9pklu3no8r9c 0 1d \
-4fa4t98owe43z5k3nywakpnp5fecghfyga7vrxo106i4sobf7a777ayw4c4ea47jct57di8f6wpl2eb5ckavz \
1a9sous4tumjbqqs48ji826m3p80eqr43n83r697h0p5o2wh8caymao45mkqqhvi6x505vznrhlxeu5t1gnjv0 1m -3w28o6cm7i0ix271zwifjfb5bflianodbvbtobeifuz8jj \
36qlwy2pu5g2unv7k1vdib1lpd8sbwrdo38lftvp23xfgdr 24 -fe2zk4rszezj6krip76wxp5gyj66qlf93uejh1dn0gcrv 0 1n \
-9xnbpf9v0afviir4uprq8sa33cd0i98rrz0yhdxwdjy9cntnr9prsbil93wxxx1wf3naexw5ze2azy9iui2ft9jehz71uoiagrtth2mpl2m8azabqf5d9oef6uuslh2dv85l3ptk3k \
npy3802qmw5f6bfkhklcr8r9koc5omq8s366s3ddnwl5a287jklrt7e1zlq2fn2292c4ksvcr81t95omnzngvxh65eos0lc9mhptzk84eu1xaocg17m3vk0lit251yril1mlbvo81uh 1w \
-8ewpk4h76ua72etjoqar974je25mk0g95jvy5d1z7vftk5hsdhwlh8twoqw9r9hfv452b191d8to6yeeil7iipcqi5fz8qprlf061su6l9xkt87joozt9rvzhngi91w5f6a7j6ifb40 0 25 \
-7z5ou8091u48nfl8o7y8mgkb96o6b1t01z1m1t2wzwhoky316oe0u93fvs31i509993q90k0fa425nbkw2z9qljklc9xtel3g7q8zewga60vqv6e7cbdowou9nr1eemmvsx11yh0ni8 0 1x \
-8m4ptxs4v37oe0evm0zrn5jyg36og2cbg6kxr966c72i9ifw7w6alfk3xfkgfe5pzuddw96mhfnroo26kwqbculfprsmfqlgvzyxf230s7g32m2u2sryqtq20ebodnu0xv8fp72o39zrws37pe821k \
8rwbmbus9w9vaz5hlqbytuu0nuco5i4j1ge562j8ghaodov4bqaek1temi14o8s6bw8d1bnx2hbk5wg2eh349tjhg62cjfyeeat75mpua9ylxlui7kogfbin1wntdjy0ujqicjrle7rbn7rq1wdsdf 26 \
1yvvwmah5j5il1r6xsf1aihnx2v1qt04vuruygpique5y8udstavp5ws17gl5nrhisl6y5lye3nqmwx72xhmlndpb7d6s1kg5ijldbi7h483a0bgtdvyuthp8y4xc2mj6buakiqghcvk4cxspt1vi7 \
1r6gq2dcus1z2713iqv6yrrlqd9qfi0wlw2tu0i8w3gj9xrtny22wt5vq3ltqg5mv6g2lv4s7p2b8dota3f0uriaou0gwosha25u8bqrnnlbl4daubc3a9i4lzbyob6sywqwgwr4a1jv4n5jlz9yh3 27 \
-4jt2noufuqheo4cj5hzf7wp6ebngntvcxqwx54slgupbch6rox7ab58ojdcvar2safbstyx5ud1ed12nma8wygq86ksffk6mxenr4xb2d8k4g0pkb331t1dyzkc1b4f2pvpa4awmkfj1k4g868tv91x58\
1wvn \
7cde9ji3ktf4demxcuqdtbtmelsx34k0jh6mwfgvpgsajir2xjpu7cey9p2m7vz29vypx3ev0h23muccz7wf079ieht6znqlgfo0v3z02kwdfqui06vc451v5bs1334p99uecwlafwfirrjri3w6iacpcg\
qbn @24,1 @2l,1 3f9shwduf sxmi7mafpfk @18,1 n0lzlrdgvx4hys3ksg @11,1 mplmgysg2im4nqncb9y5lcm9hzwjhy96o @u,1 \
7wh0vb3fozq7iheng8tmiz25j2k03cjwz58jeql20fcx0cg @q,1 \
5v0tz80ris4bkt1g49hrmjzdlslo9u7qia05j710jd96pm4h4uvr8xl2thhwuf6cwvnsjkrf4q7cjzaeb8i81ssmt6xpene6f4ffcfns2dxh1l0gj9n67mx7rip0hwegkdkm19flekg0 @g,1 \
406b8e8wtzb1jt4z74tj65lnvs9jsu0oxvdhd114pkz08526cahdnd17p4epjcpu9nfdji0psxk0s7an9fsw2jhqx7ri2wh92imr6ji2xxkfp640rygf6yn3vow0dm7s9b7dxqr8vixces0p0e2g54w \
@f,1 \
go0edujbnl19lstm52fdp8az8ays1y367pzh60em66o36736k4362p8ghp97n01p91tk0i9mq0b40e1gvw3kx9w47kt53cxha4umy938dezkc15zciu4jlks0vzzzw0li9prk5exntoy67hyas65hbfpol\
uvuup6o \
cii3y3l8zudts8aitgm8za3xpsnlyhhwh31sfvyjoz1kdb5dm1ou8lry2n2j1oocjecg1x4z2y24ikn7g2kv1vz9ankl08elrwaux86yunux4139s6ecoe9w8mh3301edj27ovmcefxv9nij4rdt3t40lg\
wpn5pqqlx3 \
rwad6nmo628rklxb4dtvxtfziz0k8v6zw91j6ur0x48ui1afug6yt8vjf4lnqozy6otwgumrwtahi53fjewqna55ozftibruvpeohkn0oj0wzja0tj9ncwajdeiyp8thrrha76u2mfgc8l0lpkx9iotdpx\
9xvxlb1q5wdh4w @ij,2 0 1 -8q25lt @33,1 -1 0 -gxiil @q,1 -1 @1m3,3 0 1 -3abo1d @39,1 3p00j @fk,1 a9odz @g,1 266i9f @e,1 1inwp 1ivb4 1inwp 0 0 1 @kb,2 ycp \
0 9ov3j @c,1 -97bzsl @g,1 -87979x 0 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 \
6ug7n68qqm5jqvvat @4,1 2xq8qshidcmjnqsxx @7,1 kz8xv ilsnk 5v @jx,3 @k5,4 1 2 @a,4 2v 0 3h 1 j @gt,2 2bq9tzj @rg,4 1 r @ht,4 2 1 0 2 jf3w37 0 @f,4 3x9mh5 \
@c,1 5 7 0 1 d @z6,2 @ih,5 2 daw8j @6,2 7pbv5 @16,2 sqcp @i8,2 juqn @jn,2 doqlx @c,2 rdhwj @ry,2 nih 2z60w 4 5gy4r1 @ib,2 13b4un @3b,1 3 @1bq,4 @ry,c \
@zl,6 @1ch,6 @k8,2 @jh,3 @1ge,2 1 1atgh @lk,2 6to03f @i,2 1h @m2,3 @r,3 @1x,2 @116,1n @3,6 d @9,7 @2u,5 3 @6,2 d @6,2 15 0 1 l3 0 1 1njcf3 @2l,2 d @2i,2 \
@q2,3 @3c,4 @59,3 @2u,8 @16c,4 @2x,1g a @1ry,4 @1s4,3 @1sd,2 b @9,2 @dz,3 44ud6w @9,2 2h @9,2 b @i,2 5 @u,3 2r88tm @o,4 @1ua,4 @c,3 @10,3 @6,3 @1uj,a \
@3,u 5613b35 @3n,1 -2p9eal @3y,1 9j9tr @4,1 1ldgjd 0 59fok1 0 hiwaf @4x,1 -7691 @4n,1 q 9 36f9x 3jo0yk4 i -16g2hgirj 1ba8css5c r 63bnfm233tyf \
1mndvlzmat3b4 10 29far 0 19 1614s53hxeruqst8ngcss5trdc0zp 3dgmy5fj0fjprx6vaw9sj3dvz1p2c5c j sv7g0dj07gfqj 1rpmopyqfokrk s 33gsv023ygy0kxvf1r \
6l2sud3ex4f54lqm8 11 -d5efzdr9zsl9 0 1a -565mu3mq6qxl3tvwpi7yqjq6nt8si531ctl 4jnsuh2hq7mom0t9kg8bmukv3d8s03dbg3k t 2vhmjs1rxo0zczzz42be6ccr \
59qr0y1zv7zv66x9jtfhxh14 12 -cu1p2op9bixiovpjtkqnr3bf ajhi1w3zqfzqcduj3muzuy28 1b 1tx4d8owne11sncs55xeo5njkzw9ixncdzy277jgt7 \
79ywdofiynov2fzuduhuoaedgj55wkazrwfkk4e1l2 1k -k74ls3ltsopvf9ilatc 2tzdeer23xlu6xjpprtb 13 -kn2k94r1x8fdp8cnyak8gixa3vntkph8k6a \
hw2mdircm330het50wwhy9wg1dhe6h96je3 1c 3tmd26ais4vp8hjprdo5hrhfgv5ceqk9ienosovydpagsm171xl5z4 dq0trt8s1ifc99rmfb9xjmaes39z0swgh7p6elq9t9o0f5k3t0bxe3 1l \
1lvjmofry37x07wr72ucaxwx8f8hwpdvoqo 5yovgi947d105sxpoaytzfatcghsq5r26gp 23 -2rrb5oi37se4ag0jrrazcqjc9js1cahfbb4 0 1d \
2w4kj9ft1frh0tnrfq8vvy48rqgtuohz6vpudli7p05xd1f9oq8filfmizul9wd7rlk 5gqwzqtzgxwgsbw3xlpi7mek0spmkmwzw9fgit81uao9wc060usdbb9c9kdoqctn4kx 1m \
-jyjbqnzlpkh68h86zoal9ki7aqsv0wdwftiywafvov4lbcw 2di2kki7r5j2sh9s6l4rscntgrufdc87d2pk2r2hfsy4pq6z 24 -10spqiysk8m2pvn7tbjt8lap9w8ovzj30ngl3dv25proregw 0 \
1n 4jdm5z3nruspbpt662po6eyhet81ffx998ye32a7tksa34mggr6f74sg8gsapx1zhdpw98fgqjohfd28lawutuzjrdzrmx2wz5s0 \
fpcm8z87jw0s48rjv06p9tfa5c18og4k8xi9vxog86aiu7bm5bbxu0cx1xs0ejq74fkezcv0f7xf0bt0lj3kbpsw2mi8m6j6my1d 1w \
-9vohqkv0me38i6eassykijmu08x00za229aetj5zgqads1mgbvat5y11pqg06km1zr2qrac1njlp6n6dawwusvw5ol8tgs0s9xxc 0 25 \
-a92kr6csbky1imbf91l1goyh6eiox4824mfkmea4qiqi7sjzbuy1pgh7mmt24tkg6s4i5e5ossv80oq94sxaxxaaixrslzlwqo 0 1x \
-sxrd7i4mstadyho7j9lwrfzwejqg8nx2mv3b8josigv1b7o3ds6j9ptf5yqrb62u8zlq7aqt68eiqe55jyks7dj35rxyohc0l9jwq3w1s9og \
t9f4pci716jsesnffte0td2bd0iaem5wko6jztfnx9oxoxj6ujcpwq32tervsx3bi2w7x4oirivreead2x9ccqq58bxze9i1qvth6pblbyb9 26 \
av673u10vnjzlwaqyo6xcnaxs2cjxv713o15n94ih9t5mhcwer3wgwqmssaaddf91czxrwxs51lzmzizf020g1tqfup7gydw7d4e5qy4wf0g \
9r51kg62ce6lgxjt59so9scrsc63gvdyuw26nxt7z38b8b6ea6g8mwp0xsxaln13u0yqn1k696al4srgcz3448wpqrzbsr60kyltq8fv3zfr 27 \
-7q8h6cbreh8psvg0ml1xawiert39gsp2irtgnoce0l56yagtnbzllbs86sud1cqta045h74vi5fz9hoazrsi8n3pivjv1ss9n44rmbol7jk9ard6j9c \
bb70lkikfgge9n052enziub96hacgo1m9dc1kqhfhlt60lnoq8vf4buvssh02ddejfvk3kcla9vcpe83mfaelref20txa42elwrqpqiik3eshsxi4iv 2nr0px3 @2j,1 ec2ek8pqxfh \
39arr7z8lm6m8 @18,1 au91zwnzo5hynvhlbjeo 1ho7v4ka1u991g8ff2qphutpc44g6jfrjm69 e8k7knrfdfmrhst051wtnp3orh8qcxqh28e8 \
74i7ppin9gl8dftcjrebd1zgebja40om384o897gbeue56kx 1imj6qo8gd74gng8o8ml2b54hwniwhbfj4fr7l639nndc6xog @q,1 \
5xbkgegs3f1gp7cns8pkxv5ii710szy4ah41ogqbcabu3rq8xk2amef4qrtse05mgtzd0zfmq8iyidi41si5od7m2lwctj61yb11c @j,1 \
ttteup9x47vvwsv5x0bfpv67kdjyxowdhcby3wh5ksap140ajdplo5rqakk4rbvsfejod9egj4cdqdwowpcq48w2lan7rsxs058pwm8rl3sk8hs @f,1 \
rsf9r7vqfw8d73lxjwhw7cis5jjjaqe54yupz8r5oyn0gredtbwrcl39xqqzxvny7vcojnk0l2j5d3gk1zlu5gjt5dfv3998bebl201fopfe8uf654w0000 \
imu1bebot0cq0nhnizxk98h1evzsolup0fc1anea9ulkkilxdaonm5oimxse724avr95822q64lt09bd41r0bphgzxti6kqvbsfht1g82uzadvd4vlqqxdqisj \
16yu61j1ksy9ckwfqy3sf5ce4t2jz66q26absgw29jqb8mklzxino8ug1yyp20ancampej0wuna18dwceur5yw369844adlzu415fgopd2fb05uci4i128csau4xudc @fh,6 -3p00j @f5,1 -3udk1 \
@7j,1 @4,1 @31,1 @fh,6 @7h,2 94hr7 0 c5mjb @7u,1 @fh,a 2fj6z @g,1 @fh,1 0 @fh,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg \
1mj5w3yxdstvt04x 30mq4ef7r839oku8 iu86tr1y7gxf7td hdps2b2oikol7nk 9k3gry4x423jqh5 @7,1 90l9wp @i,1 @fh,fn kx m8 @1f3,4 @8,2 1 2 1x 2 4jnvdx @dn,4 4 7lx7 \
evu4g 2 dnql65 @8z,3 5yc1s 6 @95,4 @f,2 3t3tz @l,2 2s4pr @ae,2 biqd @1cf,2 jik1v @f,2 clpz5 @9w,2 6auxn @f,1 b 2hm6zz @9,2 2hkdmz @2ib,d 8 1 gjdgxn @9,4 \
2 0 @1m5,4 e 0 1 7i0qck 0 1 91cqjf 0 1 l 0 @1xs,4 @2a3,e @3,9 w @1xm,7 @290,5 @i2,4 @9,2 22kvwm 0 1 ce7p1z @c,2 r 0 @2ac,4 2 0 @29o,8 @1yp,j l @c5,7 \
@bk,2 g @bk,2 gjdguz @c,3 1dm4et @bt,5 @bn,g stg9wt @4n,1 -8s22h @54,1 -18oyct @4x,1 1har6p @6,1 yjw1r 0 53v8t @7k,1 -1zkr 5yc1s m 9 @c,1 vb2gws i \
-2ayunsz9 3v56z5og r c55wt9oel1c7 srjb3cw07abk 10 -8gfcz 5r3v0o6efuv4 j 9q65fwxb au3u84p28 s -12trgj0woaqr9 28n8qrwtcit0xs 11 -wfpfl26o6un g4ncjzd2i5szk \
t 26goydgjc99ac06yi665r 2fh57ondjm59iacg9lza8 12 -9k0hf1hakvde8768y5vd 0 1k -117kear3116gdfk0 br5c83savio5y15j 13 1cpujv6bk0s87mevi9i9xztlmcnx3ggf \
mzgfh8z3xovwjb0on8t5vicg7ng76xkq 1l ma2cmug21bbcy3kf620mo4covelts00 2aquciwb6yvznj3o2boil5fn7yqtioyh 23 -rfwz38mtkfy1xgzr1q8o585ah021nnk 0 1d \
-txf5xpai8oljic6vzbbo0p4fc8assqclb4pqq8s9tlitq8 3vxkp260nnvdftoxiplmaoaqcp5j90ngxzhtt81pco4nq1l 1m -2y9c13xvg6w29lnozrtx0r3ch4cxj38mu14o62ozy2gy2o \
1an6wcq07vygh9wb68j7fk3ks8duf07tnbtxxqokg81jwoj 24 16ni4bmlevhs3hygbl4916ucpx6atkxlyvvyd1oj9bgoow 0 1n \
-c9h9ulnt6xn50a234rcbanu7z5swjqqaobjx8pxjl603hhz7k0 i30adu0wd8fbbooxvsb4p1avshkryts4hu4j85gbxsirlsl5vkj 1w \
-23uunglo2stu9jh6nxr06m6z9phiy3d0v8cpwhhc6p4qfry0j4y3 5ix36869w1kogkjmcpnefnebppdcjn3ldg7dvhnznbpqfnqgsn9t 25 \
-2309pki8ekx1b9s9fz43527crclrfb73f9rbtsu3u2xx2319xw5i 0 1x -1k81ii9wszant3iuvzxcoynircy49bv2zbxopwdgqcb7shk0348mq6zbp32dk4 \
1pbb4h09vwusoxuvxghc9e7h2ikir3r3ow17evr1aa7pe1uhfvg343ban5g341 26 1uo15t936y1yj6kev0ote9gb03fo904ctill3lkcpvoyntr7mzk9u86p9048w0 0 27 \
-h51h8pi8idm4zyp611crag9n3zh6bw7fxip3g81mkkvxoo1ss33ogea8y0f0i4bu4e36i rb0pl4j0y5x1j72lhfeepu3lifht1nv0nw2gd11frkouv4l74k6zj7m3og3v6lsch8hvp 1kcq1n tro8w \
2frv3mnn edrnjog03n5s @15,1 m4i04w43mseodlvk @11,1 erokwouvxq6sz17uixmpukb8ee6yelts @x,1 whnkbsf7ghynkcaowq3awojy9x5iy645uzchfnn3bilqfwg @n,1 \
1sa8a0voh2hky9mrj5ypzx435cqrphe841vhd9nr96fgwu25lm1hc @j,1 3te1xjb0qenf6mqao7nr6uvwxssxtjuxxgislwi8ykkldvyljgm09z5bj2hjugw @f,1 \
1z63jlki8nqfh75ywko2jwow7m58nbzbgjro520vwjujleycxyg50zp83xr44wxaqpcpfl91q8 uzcmrzqlpdfod0srstjt6dvpcgo081fwzbco0ivmefskeg1y4c1go398m91at1s2g6i2i1ghwkux \
1x5i9znfm0508x58wumv572tccf732uk9ezkrs5eh9viygc93k1vswd8ksyfgra3qt8k3kw54qe35b6rk @ah,4 -gi9a6h @15b,3 @2,4 @ah,4 -7qycyl @33,1 1jxaad @e,1 2n4st @av,1 \
54ta9r @15f,3 c5i9 @2kb,3 @ah,2 @8,2 1hni2h @c,1 -hexwvp 0 -fgv27b @15f,9 7mky64i51qdgz4u55 @15f,3 ar1tvf @ah,3 @pw,3 @ah,3 @py,4 @8,2 2v 5k 2j 1 @a2,3 \
qjgqof 0 @a5,4 @296,3 247cph @k7,3 @ak,3 @qd,4 4 hh4zl @o,2 17zg7 @31f,2 3rt43 @c,2 2b9o3 @aq,2 rqzb9 @c,2 rqyql 0 7 m3d @pj,2 2og72f @9,2 2ohcmh @an,d 6 \
@98,f c @9,2 cqm3jx @9,2 3srdar 0 1 z 0 @2iz,4 3 @9b,c 0 @9e,l @3,6 o @326,5 @bz,5 @32i,2 5 @c,2 a @1u,5 a7rh1m 0 1 6blzrw 0 1 g @i,3 0 1 8 @l,2 @m1,4 \
@c,2 @13,4 @33u,5 @lj,t f @2on,3 @9,3 3 0 @2ok,4 2h 0 1 gjdgtl 0 1 k 0 1 8 0 @fb,4 @ew,n @3,6 14cseyn @6b,1 -nly8v @h3,1 cebp @4,1 1f9b1v 0 9zbpv @6,1 \
thcad @6,1 -58m0b 0 q 9 cebp 2e2h824 i -119bqdiz 1mum8l4w r 1vqw02xjl8ov 4xxe9a7irqww 10 -5l3ap 3ycbemkf0lj4 19 8fmfdeeuuanuhx4r2v25hws9ruv \
5ed5qlzxn8k91861yhoa4jxvxhzsw j udyh2xddilwl7 2etvxep1nrpvk s 7udj1h31cnvxysp9x k6zbvi1bts5n5gow 11 -8k51s8hqaodr 28rxbi05bb4mklurk 1a \
-1rmk2vbilip1woy7g052qsw2bgkdayuyuup 1jrf2mdrl3rjwi0bb0l164t973t3ui63xsw t 1vlpujj2myw29rejxq6icw7 b69nuirhmtepnl8xhf0fs4z 12 -5j2lyzjodhyfcl0h5e08c1i 0 \
1b nd9kv1iku4o8g3zszdck74kvj4hm6kaw4h6k49hou 1ppkmlo6xommbkl9mvioygugkmrqvptaj7irwdwvw7 1k -i6vbfswo07tdtg2thj4 1c1ohx3q7s0aeznvmjrn 13 \
-1fyccqq60owcjl7716uj7ilw9k887ac8e6x 2wfl9ha2i4kirf3pk24vhi3n61nig3z1yaw 1c 164ppvh6phlvm7e84lu3z5oryou0j1zz9e7yr4pt8fjoc64yzik68 \
203cg8rrh5x7mg0vj8t0v8a24vxkfgj4w1puo8b28bhvrbqiel2ah 1l ajg4dgkdk9uc07xt5dps9yxjr8dk0o934 2lzmqj5gniigvvlc794dxr3a1uad03kqyh 23 \
-1vqhfe87y1m9g9ghwi0iclj6asoinwu1og 0 1d ajk8qslfcj007hfcrzu7r22mro3fmptnt5lvfmtb3a1brm607r31yt5mg7iee5spwg \
1hpy4zw98dqr5hpcig1r76lg5aa2txr8vxm2zc5lgkjne5ldq2s7h6ytlea8drprd43 1m -5980guq148f6dp051zvgcqmmaibd7ymrvhqtkap8efd88fs \
ncg62qix36341u064r13p58eb4hf8p71pf8blsrq2429jpd 24 -6v75u0bprkwbdp4jbmk0bsakz82oj1ftqnpw1zy8ne5jzcw 0 1n \
12usgdwfl1xrba8yy2viqkp3itzozqzj0bzlrbuoks873obe8k35ecporuw6s1z1j5x0gpm6motj89hu2hr958mb6xexbybtxedc \
3b86mc8tg5wbvo386oopkm46l77n8ml8gfwkij0947nzyhjw88kf3tz1d04p6z063u63dpnx0u14xk0be1xhtek0et5y9howej77 1w \
-29gnimshdvol1xm42wjvtrmky7xayh8n0bxfefgtr3vve1q0pq2yp4t1bfm02lizj848zwgdr3jjnqt8ap5st15ag2uxn0406bk0 0 25 \
-1epoz1qf25mbb2bihdeagijawdfbg2ixb5ufug6dx71kv0g831fzr7she8ze8ktav0n4c4sdir2h18dyewu3429ftvyharzsw0 0 1x \
-drngkfaklmzw222poplsyhs9eyjgehpmovaqxiciascyt07m1si4778a812mw543niytjwglm5rln2xdubs6saw7xej1d0bf76d97k7z8f8c \
ev85rxa7i69earx4t1zk99i4q2rwaakvosbdeqnspm98su1jlos241awkpabowu2p1tw0asvbxbl6otyvvg3g3udnz0fi9jap0063n7jmn5v 26 \
8un0irsg2e7d1j8j73znviv0r5mxjyyqgexqhxrsdifoamkugk0rdph0tx3w07ixtzm5d6f6zjw4btpeqhbcu62shev11e0cyddmvbbpmds \
88flh4l5tg7f4b16jey3grf0ydpz1toawk42zutsn1sxo9zqx23cstis0e06h4c850gjxy88hojpkvh5h3kjmrlt62rxif90xs8ye7bdn2b 27 \
-dohyumzts27to82hs1503sfcv36ij2nwabkzzop4k9qdm87xoyuxtaihm2jmlrxehzcxwkk2vgdjd55u8goefo4aci593n35xwoift5xqi7vsjpe300 \
lnuuhk1ey50lq6vvtkgflggklg1mnb7s2faqlw4f1qyxzx5arfvs2ks3m7vkntedh0ar7nlwxdypetp82v02zr9nyeg8idu1x5on7bbgu7075xftqyp limb0j @9b,1 9rnub3pu4gv \
272uc4jccbym8 @18,1 9ukk1amvbrkcyjzcd4hs @11,1 xyhyaulaf7wco7z2aftxfrjdpmk08135kw",
  "1y1ci87kr9i9c5i0ie93b3fp6xdg9q3l549oyteb66c6sn43 krc2skqaok356qliaiq2zl6eb3y30c4ualt8lf2zksfkeu4g @q,1 \
1m8uz89h37h5vypok66v0v5nv0vzbxqo55r9wdyntieee1xqqaehtf5rqepwh1d1sf0l7b1cfdmre1vt3j8upwpm4y87b1r8x1nuo \
2z1mr6nn3muogjzfd0eb91wfceydnnprxr9h2y4rcbng5rlwpxr7mens4522c6kext5z79cz2dv48jd6z6af37yvj7033ni9c778f4n3xbtz \
516009gu29ln5j1ykf4evh2jnb7whmvj4ldzfp9kgc8aqao4dctwepatjavm5fs62jvtbgpf9qhn813ovqi48q6rd8lgypb9y788r29u7sca874 @f,1 \
1kh783epeg2ot95v3xi9t24mksaw0rm83msak3zr2ogvg0l6icr5rod6mchg912ltow335mlu3tnhcepde4zgh354oq88kxrp2kp2yqfhcg19spx70oky800 \
20yzkbk7l66aw8gy4grh6204g6qogs82ney8p37qw632w9bekhi5c3fz6icobqck5nvegb7pow533hpp0y8b1qzfqkusjsho7xwyhdtqhk2q6d1qihq3b17eu95 \
4kkziva8211zgolq5vxq3qdp6a1784aves3if998yqzbtrye27qlc2zy9wla56i2t2rzlo04qkstl7ms1oddnvnizjfxyh3rl7o4rbx4pwkc4gq8xk7uj52jngh0074 @cn,6 -1jxaad 0 -3l62v \
@q,1 -ryn57 @6,1 @cn,6 @b5,2 z3sn7 0 4cun4l 0 @cn,a 12ieqh @cn,5 @n4,8 1gppbol5b9426spj 17gag5ropafph14w @n4,2 kqso2t @16,3 @cl,4 @my,4 @4,2 @c,2 2v 0 1n \
2 nza52n @mv,5 32nhp3 @wl,3 @n1,8 t2hx @mv,2 xx4df @9,2 rx0d @ce,2 mcyc3 @6,2 ppji5 0 1 ppj1d 0 7 3gmwj 0 4 nexj9 @nm,2 1asz13 @2q,1 @ch,c 7 @n4,6 4 @3,3 \
3b2ozj 1 gjdgw5 @c,2 h @l,3 @9,2 2 @l,5 @3,8 11 @98,6 @o4,9 5zugws 0 1 ajizzi @9,5 @2le,6 @98,h r @md,6 7 @6,2 2r88qf @mg,2 id @6,2 5 @m7,3 @y3,3 @373,a \
@3,3 zf0lir @45,1 -2jfq9f 0 bgq5 @hb,1 1g8scb @6,1 iqbx9 @3y,1 5mvht @50,1 -9dr7 @jb,1 q 9 19uwk 120obnr i -1ley33agh 2lvg24f40 r bkkdghszg6h ry0mn56xgjk \
10 9mph 8dszlccvmyo 19 1pdb8uo71svbyre1sj29l5f081l5r1 xhp1nqw2tgm63hqf8hihddxtmx2hfk0 j hjbr56dityncd 1eym5qzdm2en4 s 2m3gz51hnpv1qqtx9 7l2jlqv81ii1cdts \
11 -1v8iph2py6sl 11xcq0qc47ki6px4w 1a -1u8kuw12h52q1gbfy3a99m5soyp77t0ly97 1ni4wjgyweoiym4oskufnsynlugv0w3zs1s t 2or9abu6xgk4a1952x3h02f \
ilt4gpz05mqkx935hbash1k 12 -2pg8cn2p1rihaj0kri57rihz 6gkm1t0njye89jnleif8vx1g 1b 67lkevr9bn8mcspa43p5ftwvyyz9fdh11yi4lk8p5j \
hu7cop5ktqpczcj1nxvcddtfcepye4bprxevxa3jyy 1k -ai86rklhn1iakvy5mo roxxh3hhj3isaqlbhp 13 -6o876mfnsjzzokedv2v3m3kq4fv0d0p3wbab \
bwmcxkc4zwwq6dui6u0k5mt054ugzx65cr0h 1c 13yqzb3erud3vopb96tnzur5arbhxeklfnxx3ql55bmk2phgdqvq5xc 1tr3ww8snq723kru5dy8lm3mpzz1mjstromtaej52t8yot7v850ch9p \
1l 22gexakz3hv41sxog1xqfrzp0ovg237bb40 h57ptm32vk11p17xe5s5zh007e6fu4kdgx5 23 -cm0rqzfulpmmnu4yrp1filskalki9pihp8g 0 1d \
63toj5exfhrt652tgrxab8y91b0p7prf2giyzkdpxbia150tb7m3mbmb1y6752hvl4 ucj5c4p57vek0d3us8asbjdn355ve7safu0q135zj65ty0f6jws1g0xwq16b3yoxw1 1m \
-h0hefajdv4ejyj2ntvx0u8k9cd9o12q4gmnyvjykfy87l4f 274qfoo6nuamko5xmge06gxnu8g90bnttk7xrnwhuuighug2 24 -cf8np4il7hqm4782tvxutll9x21y4h4l3ele41vzu3ny1bw \
13kd7uc3bx5bac2yt87038gtx484i5twws3yvty8xf988x81 1n 3f4hdhacksr35jbmaxor37sjz8sznz5hdk6wh92lw2vk40tatgeouh90fdt0vktwxrhcj4thq3t0pocc5f9bbxk1n0zon3pj9kow0 \
9vay18tp02x0jc3gbunc64nks6o82qbizqa0m2378f296w1muof4gjz03bx9iwgamqgco5ioihv9smxjsz9tuxc2pq27hydf4m8rv 1w \
-6v5hfz4rvobdff381wktedc3zzr31u12qkvypru3e7gl4q9twjch7hvigodgoenp7f6uu7ytv853s357rsxc5w7n1j1o7f2r50lxc 0 25 \
-3ssjaboixh86pvg76dfav9ysipdtvrxvrbatcevan8d62o9uzdvjyw2z17hwsqff7r2i15p3mpkb5fpuntd73h2xi6uvg7u4f7k 0 1x \
-nnxwb4oa0qxai7po0acczgqiijt8w49uqdqliweu1byta9wby30s641re5drtj4u17jxyopaxnxqxvoetba0o3dwv7sjt6eqpme5vqyqatli8 \
q1ikrj8fzygg6ru6ggzdnxro575rhjavohz5arjdusltfijlsqmvq4z8c5ng47vg1fkkv5cbmm0skryvhiai77e1ttsrdlswyl7m0xz8afygz 26 \
5fhfbqg81a1aiae5ya2wx9he3gh94vxv18vx0cnfxu4ns9p1c9bzac2o2cq2zzbieizbagiinvlakihczaotqg12fll8gzfiq0w14ox5wkfnc \
57i45i8vzzow1crmw3e9xl5j88mr3i9djasmnr3vkk4d33pirciz5871o14otn6aeopprtv9ix7cwye6ap9au8oerkcy9x5s6x1iszlg236w7 27 \
-wvyxo74t6i32vxeuf3044m60redqxf7vj6pz2p9wtd8ot18xeq8rcqk0g1lpm8f3utmtvmniily4yvv79i82051axnevarmdemdt7m33e15wzg8ohzc \
1hqgjnxa18jqj1qnlgiydj3svfc5p845k6htlltf77h090gljr0gjyb8jf0ytzrvryttvfy6rv9jdv3je5fc9lava40wmh1wcurx19tbrmmu5arddqo5 @24,1 @2f,1 2ak2s18coy5 hgre5gqtwu80 \
a009369bbw9s7vlp5e1 1ulbtjeoqcsp0orrecxs @11,1 6zax9jujwjqwvyg63i8qfj3x8mzj0wtyqqrk @r,1 c9ooz7lw913l4youpo1iz1w0h383frlmrw5opyqju6e24gsg @q,1 \
52swy8mn2iqjau5gpy5p49jp80fdnfbbnkyuojnp5w908ts7x6zavz1d2uu4u43246hzwi57yjgfr92cb5q9xjlpx7nd4fgv05dxj4 @g,1 \
9lizmi8816ye9r1cvi856pi52wx80lkrfwmjm9oqnreusqmnsggyqly8he0mms6bz7idqxv9orb5ytxsjo4hww5a0gow9vqdmcrviayj5ip4sef4 @f,1 \
3ygf5uo21j8akr5vsjk4fqh603dyt7sc2chxb2u7jqex9r6foorwr3f0ke2dbis3uxijw9kpmdlcvfday68ku0a4fcb7z9oqwnfds7c9ud2nse4fqo021zb4 \
zn8ydkmr98m5l0p8ppfje368bpzew51ks3gfsllp7hru3571ymjkm84spvybjpu81iczkh59h7gp0finsy1epun9qx75y0qh8ilkdhtq93cc9v2epxdtn082iv \
29nf8s73v13a7rnjnsbdsk818vjqv7pbf3c473bnkb4ymjn7ec9j1u62bp5b4yy0oi9payxmo98eqarwoel8qth9fuz21f1s5fjwwa4uwqgao84dyusub2ms8tna96o kx m8 0 @x3,5 -56ie3 \
@37,1 @4,1 @vl,3 0 @x3,5 nqhx 0 ml47 2dqf4 @9x,2 @9t,2 0 1 @4,2 @a1,2 @9z,e dki0s5cmu7wwkob av2m1fx6blxd9a8 @9z,4 @9p,4 @9z,4 5h b4 @a,4 1 2 3a 1 @9n,3 \
n0ksxd 0 @9q,3 2 @9,2 2 3mujx @mp,2 l89rp7 @ae,5 t0mp @a8,5 feukp @6,2 ftubl @cd,2 6x73f @6,2 a52ql @6,2 nqoft @6,2 nqohj 0 7 7bzz @a2,2 4ty29 @at,2 \
c63fh @37,1 @a8,c 5 @mp,9 2 @8w,5 11 @f,2 xeusk @c,2 7c9vm3 0 1 1d @9,2 8 @9,2 9 @2uv,5 @35r,h @j1,o @3,c i 1 gjdgxx @c,7 @b5,4 5ighnb 1 4 @f,2 7 @bq,5 d \
@c,2 6g @c,2 5ighi3 @6,2 1f @33,3 @9,2 h @x,3 3b2ozl 1 7 @19,3 @6,2 @10,3 @16,3 @1f,4 @9,2 2 @cq,j @3,u @5o,d @56,3 v 0 1 27i88h 0 1 75xmar @f,2 13 @c,2 \
d 0 @3i,4 @30j,g @5o,y 41x96j @j4,1 -2obi0n @8s,1 -jkyo9 @it,1 op3x3 @8q,1 11260n @6,1 sjv3v 0 -3xomf 0 q 9 @c,1 llxqj5 i -1j3ut5crz 2ypnxoqgw r \
k0gs11du1kjz 13pimqv9bhlvk 10 o0c7s6wn5 0 19 duhjnatszhz6getwfc2hrrak7ljysv 230axuegsp6n90m8iin2fobm4hi3c2vi8 j 6mn7volqfra1l 2mhk5jo1pwu8 s \
2f08yd7kumr07zx33 z5r0q8yi81cqbcw 11 -14ttlnda2rf8o99p hkvid4h940od5og 1a -aojjjblqffhe6bzkktk273t5elhs3fcklaxl 1ueycsyoo927te3ll1q90u86ge82dm19kdfk t \
va9s3iy58gjs2lhdfuxxz5 a55reywud85ypm5rkb5beoo 12 -3klbohfkw7brtncmsth4zez 0 1b 6kz03yukzbe5yta7csfyan3h89t7lx6jpjwqyx5232p \
j5ru8m8aqpk38ay1e2dh8f3lobr52osfktm1svhowho 1k -3srxboclk94emy00hds 933wrhicm2mai8tspet 13 -1ab6bc42rbz8k44zgdton2x8uybzou3gtxm5 \
2qs2fokgb7zsw0nfta1hvfhqk8s14ik7bhmw 1c 699jono9p40ytlwq27l6udw7pu0lo9w0w133m1nwjo50tuojte84mgw 9bv3ggs2yyyktfgdb9imouuutoay40aakcdq1qeoxewwpct1dbozpw1 \
1l z3vmht57akv3hhjluus6pt3xn47s2x1slc cciaykk1ehz402xh5r6qffptj3i52biwxpd 23 -9y8s4op5lbs6immtuj5ledid4waygwrstmo 0 1d \
w43hlnavbcklstwei3in5si2to36yrnu9qnixr6m2miy0qifauzzbvvtlhn2cos7lbk eubhkl3o53a6gz1i4vijle22tajecr708k858qkfushqfn0qmos4zlszdp2hoaj6z9rn 1m \
-3dv76zss7sqclse3xj76lb7af2oxra76m9dhmc2z27a2o m5f46dt322zloqkoqkhou6hqbfz1un4tm1mdb9lulqzr1 24 -14w1evyblcyahgfr3yh47c7k2lbjb7pr1ctvk6bfekitlvk \
5nntzeoyf45hcegc7gaendhp0z7va0qpc9owoelbwdz6pi7 1n 7ees9bn072xoq7spw30wbwylu1fvn70mi8m6d5endjra36td8vn7h6z9fpdxmuum7z4q375ifk7hq62zxzb61eczm7o1z617tmry80 \
mnuujidqsvg0z1qxqjbu609x7jkenzv37gegm5lzw5lzoshat3g5y31yd4nxdjrxlp3h7rqmix69qgkwqfhss77ip0achh48n4pfzt 1w \
-fjwd4y2b9j0lblho9dafnssah8oxv92wqjrjads4jitmyis45nmmtliypeef7pqxn6ht1xqb3a3j9ky7s3u3hic5zxwjrx5sivvx1c 0 25 \
-crr8lunwlr71b1j9clx0b0a63rwyq09knt7jdod3ocx9hl8u2387spuwzesliv1sqtnbtzhc6to0u185nwmz4h91in764o9twwa9s 0 1x \
-345j13m788t4vc4xd17tcy0x3abrgwo594i6ll1rfdzumnp02kibdfc20v6z40lp0pxwhafk6ca1eftgktdzjofoyywbqjek5f6muudgz9ng0ct6 \
3h30sw911mh5c42t7q5g85b48j6xrt97kt5ag99xj41n941eg45loi2viecm9uixk1x4tjkygayjy1popran7my9zvwxup4n2zdj9afpa1r1h8oz 26 \
4a2sbwvv0pieez8ut0ki0ttb6g26da6s3p08gy8c8dehcip5ssq9laijtc89rwoi969us734lfwki5xoxmqpza8diajnoniang57sqod3ioo8yo \
419bdtbna0jwwnbe6negir2gj76w92mb4f9ml7ade2divhgq2gfsnt4i0gnxztn5aihkp0oc4zybjsp6my0qyf1heyqn1yzkzz9wtda3t370k0t 27 \
-62tszbalvrnc3j8cukb08ufv9ey4jdf43eifcgvawpewpc6hmitd5i14nqrhs1wfu0j0qwpxxbtze36m7zdmqvdc9h3hqhjvuvdrqiajstqsaf71rdylns0 \
9waex26jypnr4o0qhbt4e7mfeioz8keeirxo0sikcanmi74hm4qo5392w4p1f4ocqy33iycz5zs3c9f5y7cmuf8hki88ctid0qkaxwh3e6ca9ej6orxtutp 4bl5b1 @2l,1 129mqq58m7 \
9xdnoptbvegw r9bqagj1u7uviqhe48f 5yctc3l2at5eyyy9z0u8 @11,1 5y2fhc5izi0r292im3ez8ho4f7yjvxt6gmio @r,1 1g47c55qszirenp7ttd4tr57pjyv838at2ekr4two4n8xou8 \
@q,1 cojq2tj1kjgjd3rrohmx5phrlqh4724r37pungr0y9kco39gt3t4rhqt5m4mlo0q52mgwg6r4rnjt5mhdmfgrm916r1mldyuqhhk2rk @j,1 \
4s6hxpbom19tw2sqh058mk1qrom8xl4fhkxjlkvkf4l6s6p3gyc5bnrc7y0rqwxji1irxwne92vbc1d0p7mvfyhlyvy3w9axxd5sr6sy643avrw2kg @f,1 \
qebuoum1ampgugsr0h5igfj7naafcc3noa0wke83elnnwzud0n7m5z5u2snyp5mbdgxhk8cn680hi4e4epunmzjzh2dvv73uzxtj1f30ivafld9xhuk1th6q51c \
xhcdq6w0m970600o2ygpvezsjmnty0lh65j286rn94lkz4pmp3wdd1xdxa0iijqwffa9uicodnpm510xfebfzl8xh3gjgt3rj5dgkodhn5eixhr12xsox1rokqmmej \
236x2zvb5afixsm9y1v0slapbk02xiywyvo7nfcd8hxkck2rwaqgatleocyij9vtlu862rnxaz8ro25pmkcb7xw2a3esnqjp96celrmnxjy5gbmcbg3r16bxt2xgpffcgzk @ew,6 -1 0 -xv115 \
@11m,3 @ew,4 -3apwn3 @ew,1 eslcd @e,1 ic5x @c1,1 1p0z5 5yc1s @ew,a b14xr @3x,1 @ew,1 @s,1 -fiq2n5 0 -izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 36tbvpfg57opp6yb \
3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw i4iqvomqsyo2ip4h ediwreg6as3s56v4 1nn3ckhb8l3vpb0a @7,1 aiq9u1 @y,1 @ew,8 @ov,6 5n b4 1t 2 cnoqm1 \
@110,5 bbogt @et,2 5c81k3 @1c8,4 6 @1q1,5 4 gn8yb @ee,2 gxv0h @o,2 6z8r @1pg,2 1el4x @2ot,2 55845 @hd,2 pq4nd @1qy,2 jl2h @6,1 4 op3lt @r,2 op0y3 @11f,d \
7 @mm,6 5 @6,2 b @md,2 89oqft @9,2 3 @1ks,3 @o,3 @mp,g z @85,a @19,5 h 0 1 79no6d 0 1 2bfg6d @1a5,2 5 0 @oa,4 @1ae,k @3,3 p @9,7 @26,2 3 0 1 1dm4by \
@1bh,2 xb @1bn,c @16,d ldjsth @4q,1 -2p6xs9 @4g,1 -2jmd5 0 1gv5tt 0 jv2hh @8,1 30x1j @86,1 -1zzan @4,1 q 9 @c,1 2izs04c i -ub1pdso7 1k632aoao r \
1oegxm288axp 3hem4p51cg74 10 cfbsh 0 19 6ekaofak5kn2jemx1hyqa57z08ms9 5cdoqee6v84fz1rfk0sig8lhqq5bpq8 j 28ca06kfthki1d 4ya01w6ddmxgg s eqhnamjt6yr24x7b3 \
x63ii8na5bg3jiww 11 -9tm8vgooo2fx 0 1a -1okwmg46rvv5ahl91547i0kf0j0vjjdqxqh9 1evtecrvnh6h94vw2u68g8wjsx4tzyd4lkhs t 7wecupmix70dznqhk0z5z2n \
1ffye10gu5ba7omf76ajogx0 12 -5nchp0uz6jbk0spc6sxp54j cuzli947jbtjx5lsskmx489 1b 10ly5zrfz0hqny06oa01t3nsvepmqiuimpvto65nh1 \
2x80g4j4ny21tknsdcw7q0c7sk39de9ny69303h7x4 1k -2vkk45da9rd6nzrruwow 7ohu390r1mkfnz9ekj59 13 -359ddvxzp9d9j9d649gvdhulceddwbgt6pz \
5bi1yjkxend7uci68i9eiajno9fof89baws 1c m63fk02ogp9br48etzy6dx977bi0cjkj20irf9cpbdqkmb8r15z7i 10pzhzgn7p0iyxld653ihw8mlhumz2x7erbt06lm57048xi2uw7ye7 1l \
63knwzav2baucf1212ao6qviak2i48o5j4 1bvihmw8cnuayl4jk4kcmkmwx2cx3t2btq7 23 -6rwxovf8hh0k086qp2jy0krf9miw632wao0 9b4lfg9mgmw4q3vswvyge0gefgifqngas3d 1d \
3bkmo5nigs1wvekjrktwsxi6i6fa874jwfe69bou1s2ryw5nc0nq5b65veyiubdp12 fi8b7ceagqlladggzkm002lzfoxfxenowa9sh2b9wa5wo8mhdz3bg836y2zkvt8v4f 1m \
-4chquttyn1nz0ezcl6hf812rz4o0o0395quoqbnoptdkm7k k7s69j4s1qfs4iqnh4bvokpro64itux32mz7ibmdimg1x4f 24 -6h2w4mn1gjc8qrlycivrqwp9nkp5s79c5dpijv4nrwemkgw 0 1n \
cmflimu4rszn63azmxm24nrhcxxgo5jwas3oi7k540iuky8m0sxuwek7iujwsy0qtm75n9tav7znnthqc7gw0n9lodqauplow5j4 \
10ndnhisybbdws9hgrey4c1bgosakyhda6yvtm5d7syzkaipwycgq8j8ux03oimgb7nr3q4f0i6hjt0jxviyu3d39atxu84daf5fz 1w \
-pe92vc2iqa1b6ifr10lmqaba7ovqgwvafpms6h9svbayvf0m02r50j7usv6ac2u74ft2zt36231y0kk02lbz8ze1jrggty71erk0 0 25 \
-nj051mzefxcgqjkvhfkjscbvccufmqw7qva1ofwh5ciz18zqqqq8o8i9bsnfb2c1m65esozh8ui88esmwr11gcqi639rbrrm68 0 1x \
-6e4pygtynp7krn2upy5umt9bhvmwnz4r6oe8tje2nh59m0oslvybjv0fv6gp4jh8nrdr2u7bwqyqippepao10yvpkunyor0s93ovlsuxrjaw0 \
72f9qv2zm1b3c5g16wgtzdsjf68u1f5syof45txnrvx4gmy7s6gy3o4r4fbvarj3odq42eglvtgd8o86hqn4z9ywruerb55ht7tye7z1sxkyp 26 \
e1b6ng7ykjfrxf9f54vzwlhcy53v3rk08mr9g5i3jpuhn54td8st7eb1gix53ei4vgu606l35czq6ji92h4h9pwfzu5xpbq9akmyx21romk0 \
de2eodf4y69ndjsheyzolkg6hdq7nj93px07vw3599blpu7zl6kqpwgl2p9858l1a723wyz994nfm47x56wh0iw1grawsox5bs3pdokxqed7 27 \
-cdol74dy0fgwnhqwl60rv24nwbd3kliv7wsl6k4q3ekdxu83380a2mr6bc6wfzshbdie7xyydeae6kz8ngjf5xwyblkyhb3aqlfmqvvdlojex8msh340 \
k5xkm8wwvr79tf1qip2i7m2k7ah1h7hf84nb4eeba559jvglzr7mfuze5tzkaz7q5hsogbzmddc0gxci63o2t1emp8okhyu9vszwtd8xyw2py54bkhl5 mqy013 @29,1 80t5ufen43b \
2blqr4rcwasqo @18,1 1ejzrc1pzxsfr9j1z9pfk @y,1 3rpilk6pgri0j1b0rhz0271d619gj230wlc0 @u,1 639jpsz7obivvu260cvr4088sq7tlg54oablgey71r8kd5a8 @q,1 \
ioi7hjzqajw7xyktbbvlnzhbooielxm10d3bxlsrwfvtpwc2l3id09bpx9gbo5a3nj0qmrlj561p7ykeb2ynttg2mjg8y4ditemtc @j,1 \
7qg0w6rgf8jqkwrz98phkshgpwrz1ao5ayagwye6qj7o8zx5ocqz18klycoaebg3ohj0w6j559bhbbazi6di5anghuvbexfwlwb8hcm8o1a9hlhc @f,1 \
1hozues5s59xznvatswhsxj19d01f0gxibagke105iw5x655q5cggi6sc0p4qwejbptajsoedc9hgtkw3b0mxj4af2j9y81xvj1aw6kzb0mt94umgr1ne94ao \
eqqkhitr1ukrrhpk6iiuzsg8dqyq267t57pqdrse1in270kz6dq376ebgv3webmixji89altowhcr9mdgvtmxo1lorqq6jxn8ulh5i6riprre85z8sih73pzlct \
xigy8gmmjsoxnbg5ktqpvvfh9scbaq9e54w9ny5o8dlvrnai6syulh74xwf3ypd4yz2nbcbq5dj3itfdbgcn2c06u9tm9hscbn2t5b5hypyj70cn1fobukgd21i2kao @ah,6 -eslcd 0 -isxfh 0 \
@4,1 @o7,3 @ah,4 @pd,2 bvhj @a,1 4aq49j 0 @ah,a 10nean @pd,3 @ah,2 @pd,8 1hzc3elugxlit5il @zc,3 abjnb9 @ah,5 @1bz,a 5n b4 @pd,5 5i9nbl @z9,4 @9,4 1 0 2 \
ib4pn 0 2 1bj2ol @3l2,4 6 @1w9,3 2t 0 4 hsmap 0 1 umv6x 0 1 3rx9h @at,2 n9d9z @f,2 dvpi1 @6,2 rrggp @aq,2 pxbr @453,2 cioi5 @1d2,2 2s08tt @3l2,3 0 @1i,5 \
@72,7 5 @21o,i @32y,3 3bgp8p @6,2 39intz @6,2 7 @1c,2 9 @o,2 9 @1zi,5 @1yr,1k f 1 gjdgxv @c,7 @1e8,4 0 @11l,4 7 0 1 g 0 @2u1,4 bc51gt 0 1 578fa5 0 1 27 0 \
1 o 0 @mv,4 8 0 @1q4,4 @1bb,6 @126,6 @pm,1e 7 @42d,6 5 @2r,5 63 0 1 gjdgop 0 1 11 @2l,5 7 @2i,8 @2f,15 1972fxt @68,1 -2qcsab 0 -2ni83 0 1fsw0x 0 56pjv \
@7a,1 7qpld @70,1 -96dz tro8w q 9 -vu2p vzh9ba i -2sie2mg1 4ql81o5c r l5th446i98z 1dlbcqsofgyo 10 -4b29 22dz1470n7g 19 8b2quffdcxn9eh7ajndjn7fqj6ksx \
71l9kql9zp6akqrn2r4stmsemai3vr4 j 27crqz7cwkyfz 57pxv8pb43eo s 1otvx1642n28wq3v 3mz1jv7b2feee7k 11 -1qj0ppjm8y4d 831vg5c8le7zzksg 1a \
-97h48gw8mnlu98uhly4rtc78j3x92c5zhv3 7r21swhlnvdd145wgj5hglggddtk53nwibk t 32m1b12eyygltnn34zw6v hl69h2xiqtt7xseipry5r 12 -1u9e6jtm1lc2dm0h9377okv \
3ma6e6j1muq5s4ye7yxp19c 1b 1ynp8ypwkruizq3zhus1pgk5nwp1cau9hn6ioe0x3 57dbm9284lnwk23ns7glq078s2xxhu03d6ii25f3v 1k -frzh8xge4r1sy720w 160in6rz0tj5ob62wj \
13 -13fn65ouuhrxpilaetjjt0y3bpuqdsuf6x3 248zt3kxd5gs73nv1k47mttdr6traz5ymu8 1c 5bsimipi13d8maungbydawsgmhntioqphfyfcrwocmt3t54ainec0 \
94ze7lormztqij6otcmwte0itgnp44nmr4topk2t8wr53tc49e0nh 1l a0clg4nr3a4gizbjdiufk086x9mg9czk0 2ds4a8j1jandpzmcf94ql6jjz36h7uk7gp 23 \
-1pgmovaeuwznzgc58wa7osy9blfa7hslc0 0 1d 3619ex21bqnp6z9iir87vpa3bcm31lc2owii7d350zhki8k7csnkbdp8cyb4rr1e0iv4 \
ffe7jekww5gagnnpfclxrgvq15pmowgj2bbv7uoyb580bvc1d1eknx3giraemo1hvd8h 1m -wmaquo6uyge7wokhrhyrhf6rweu71zb1y21zhuc2x9fvjfk0 \
40teu5kv2e4vkk29srai3okm0211vr56vnyv3w8md5077dodp 24 -179kp2f2hr704tyoxnt0rxz8nf8yz9owdl67rotl8e71bw8dc 0 1n \
33wdy1j32ffm07uh54m2jniykrspjp4o0ly6acxfzfkcc1ydnjj2xyztdpmdax6hfsqjhyndnbx7v5501dizx6qaazn5tb1juxrls0 \
9l4ybux50muflyu7bbqkus2u5elfx9qr2qgyhrhgr8nkd4qchpaq3h3p0nq9qvf4floj2217nro5yk02d65ypnomw481acl797e7f7 1w \
-6j9esezkngnjt5rhwgc6ued3vk3tsvs6th9o47v8wgk89kj46v5h4xo7oyapakidonox6vn0zmkd6ahwt1rpmso251zkp491yqrqbk 0 25 \
-5sg2btlz6x2yl6953j2tkp1wigmqsgig0tqjtra1o4fjfmcuar716yj5nr56d0miup6n6lq2rwdihs9qzpen15i9gn5wdxohmtj4 0 1x \
-e7c0aea9l54h40cvs7usxlw0fjit56gloxavvep5r9pwbwn7oxd7hixt0gfu57pumb22yesdp1166lprzmmki4uxuw0762qp4m4kud3f3f38xs \
fdx0j7cygsojf1s6e8cz6qjkzlfw5dl5qqk240yskdyobb5sr6gg77anfum3uwh634ktpzn0iisb0koflft5uhml1l8maiq63ib6h6g6h1o1y9 26 \
1uhrspqrrtcip8kmfvql5o92q6e08tsabbyeggxf3dyrwyf7xgu3w7ocwjf6ltmsbxsxybx0zcwi71xqe9qj1d37g9k7yjaqy9n5m5gj608dfk \
1pjo24tftv6q5o74pkxfwqy6bydrklicmyy88g3v69jup98n70ptsst6lregfflwocibavyk223582apqdr8ndyic6cyh62woe18pwpspw6o7t 27 \
-e59y2yvchcvgclj6poasf424igitp8c4g2sn2pbi9s5ig4uoymb1vcztc5v824vzqr69j1zqnaa0mnugqwiasbd4lmp9hyo4h0g5rbyd67mppg8zpgn40 \
mdh5doksimzlhq83fndarb3oiv3qx53g77l7xjvagthuijbzkp5rq8wf2o34erxcftzt1d6v1xnufnjfr9yotis3svsz9ly0cbl69z8ehhhvreh3tvqbv 1bz7vyx @2l,1 l49nrj1p7l \
5vlcfz4rflz4 3i1jxkbx2glh0xi8pl pjv965bkhua66nxgcg @11,1 uxjzpmle6yw9m8ml598v2j1b9vekmdnuo0 @u,1 163patkfmmvifa0r0hwc3afw90ddsjvbnsqoj8f1xujyq539j4 @q,1 \
4n9sufdg4t1o8acbsvyid1hcovdp0xtd5bs31o959qfeibapt0sfb4jnxx6auwsp6uzwopwsr3hlxnkno2syvs92wcrhkkzu36u524g @j,1 \
i7jqr2nns8ia2bo2p2uv1qt3oxmvh1f2ie7aoibzsyy78tnorrhzvfrbpn5is4lwfnpnp37pzs99dm19rxmda6tsoxreqmouoa941gks2qoui0nb4 @f,1 \
1mg78omvzel326rdze6kkmnqiyjouw35ldtvhgjhs3b3kfn34v6r3wj3x791qmxocp2mstvcp5iuit5l5prejqa16ukd1me5cp90fn8iqe3qh372qlwb58pts0 \
11sbxbia779j97dqptuz3fgx12qecvk7gyljtzx3xtu58bnedsrz3o3pxpihz2f2g1zu66mwlh0cyrwj8abg4zq6fs9h6g0qj7n8q1mty4nhhfn0kd0vsnwimu0fx \
2cztdfteuidcdnwqpj0eol6qncs509xqkstzsnkoyqol8y0z0aoyjikoqyb3fe68bxpp2cc5ubdcp9q5c315eeixd420xmev4divj993cn3k2d33tp55vpds46ffu03cw @1e8,6 -rzrf3 0 -1rs2v \
@9s,1 -1qzgp @21c,5 -fjruw5 @9r,2 0 h342v @c,1 @ew,1 @1qv,b @ew,e 1gfdko1jnj319ak7 @ew,5 @1e8,8 2p @8,3 @c,2 5h b4 1v 2 fqf2if @13o,5 3729 2bq2y 2 lf3d7 \
@4rs,4 @1eb,7 wfuv @ez,2",
  "vm957 @9,2 6o15n 0 1 dttd @2gb,2 5vowp @cq,2 niryf @4b6,2 2haq7r 0 1 2haodz @pa,i @9,3 @o4,5 n 0 1 gjdgvp 0 @6,4 @2a8,4 @pd,g @3,3 z @y6,9 @bw,4 @14u,3 \
0 1 3dpzaz @i,2 6ktqsc @9,2 b @9z,5 @216,q n @1h2,6 3 @b8,5 3b2oz4 @1gw,2 13 @f,2 8 @bb,8 @16,e 5gqw9v @i4,1 -179n63 @66,1 -r7pd9 @4r,1 1jpwpp @4q,1 1ccr7 \
ntc74 pgf9d @4,1 -27kfx @a,1 m 9 @c,1 ewilsj i -11o64xhex 21lgrm7ls r 2invimozgrv 4xgkchb25fk 10 4x6th 5h6elv8ae1a8 j 2j14zxwzv 2upq6a175s s -9j99lrjeexd \
b09x7c1iiigw 11 -16dqt0rhm0h jnmv08n9x24g t tf9qm74aigr8wahq6q1t 10r0fhvtjpqo9u4li52zw 12 -z7ldif9oru4dlwm1jh8l a7i4ayu7h5eqqd9z1etyw 1k \
-cdhrrdphkm9p0en0g 3t645wqdogb9sbfz0v 13 1bnrqt4lb032y7xnnevp6ab1coxzmv517 25xuu65e1zpdqvgn0artshuuw5gu3smx05 1l 4ougjnlohdby7v9lggt1wep19r8o4m9z4 \
fl6618a0ec9y6aj025kcwdddmoytk4l01 23 -56d7iojocqmbc6ri8woivjizizebpvr40 0 1d -8ynff4mude9arzgpbvx5n0hn7e5f0z6a7o5v3ff6uozk \
17n8axt3gwi6jn07ac4qqcdot7vxf43ovif7nlf2nhqv9 1m -25ey101nm6ago4c4y3qc5x1umyrmhnwkb4s511g5zz14 0 24 16hgporjcveitt2npl8bcoxghke4xwq7jcwdsupng74 \
4ukx7r8dvm0q6k0t5ciyxdir8vjpogeri1oumdoalyzh 1n -1xrdu6omkyxqiit1u83n9hntn6lk914zr2urrl56671q6rag 3rqxcm03oafllh5a17nrc1k2t31ah350s525lgfeczeorseq1 1w \
-bn4epugswnehgq5qgua3h7grtwwibop0yt7iyv1pvfu0ow5d9 u5zesw0tebgsrt689pa2ocgmgoabsp4694h8rnf6vv9i6b9s8 25 -bipdot0yofqwy7zq44vytemedkftzdbopcw55t1l8l3mgxb49 \
0 1x -f14emnmbg59lpcc3q4680fa4sofbpo87cmjxpnkyl4fmjr3c9u224vz0bjl gq0hf024f7n5ygyper1su7bzgx9bs5cag2p7rnnpfu1scv6nnzd0hqgt46d 26 \
ho1edo756u788vjk9bn0gy0pdcbyleiairlab2r5v0iktg94w8l3r18ov8o 0 27 -1m6qm6fvkjkntvwtmpoxerp182l09bugf7c7lu3e91ubv8s4sgu8rszb23xgkaa0hw3 \
2nqmdlkkhvwj3vc9r369ukz19yfsgwhjz5fn2d3ovm9117upp7iuz4z39o2tgpga06p @1s,1 @1x,1 15lkuzdt 6uh09c1czjls @15,1 6h0pb4k5howjfls35s @11,1 \
32b0fsse72vjq5nikgllaqod8suiqrnif4 @x,1 aa3hmc1xbia726s3wk5jbezmkdhlwf39ecx9rcbqrbhfk @q,1 1942vvnz7kd5rvg5odcifw8jejthuba60b5lyqrg7mc9615s80 @j,1 \
zt6pwfc5xtuin3e3it6nian9q9fvadxvh3o1eqqn38qvpqt5ajxcn5nxck5c @f,1 723mqqa5gxaoog0i186s2wc1ttdxainqyzc5g9ccfp5aq64et7ui1tpa485gb5kwtwax69s \
6giokgnxn2j7xbzm5h36rhlgkz0zow0b8pru5g6g485simhjh42xwzl5z8k9r0nfsmy2inegh ejpsbp0k8mmms8mldl94iv3nzjy7c8j7s5b1ar7ndb2xa4qnlqhbxwe0519bdnzjri6nej21p68sg \
@p7,4 -hff7ir @2l,1 1m1p yakg -3cnbh @s8,1 6zxur @o1,3 0 @36l,5 1s3th @4,1 56bfab @i,1 @p7,a @216,2 -1qmhhl @s,1 @1ek,1 @4,1 @216,8 s8906dbmjdiiabb9 \
ly2wltrhkmyjiry8 @216,4 @zo,8 5n @1ek,5 2v 0 41 1 @9w,3 653gjp @2pd,6 @p7,5 eqb4n 0 2 9l1jw7 @2rj,5 @f,2 5 @nm,3 @4ar,2 @2rm,4 bv6n @ah,2 ybcez @u,2 81lfh \
0 1 1gi97 @az,2 pmwrf @9,2 1lok5 @6,1 7 54fx5 @4bf,2 j5wu1 @u,2 1bx6zb @3zg,2 @bn,5 @6w,9 4 1 gjdgxw 1 1 89oqgy 1 3 @6,2 3 @6,2 @3pb,6 1oe3s5 0 1 6lamlp 0 \
@19h,4 @21l,4 44ud8h @9q,5 @r,2 1 @9,2 @95,4 @19,5 @8n,a @f,3 @95,g @3,10 4 @1fn,2 4 @f,9 @1fq,6 @md,4 @1ew,3 0 1 j @c,2 ed @1et,2 gjdg9v 0 1 3a 0 1 12 0 \
1 4 @l,2 d @f,2 3 @l,2 @1ft,f @1l,4 @1fw,8 @qg,1b @3f,4 @1us,6 @23r,4 @2c,2 j 0 1 gjdgok @23,2 10 @2f,2 t @6,2 e 0 @30,4 @26,4 @1it,k @ta,1b @3,9 7yo6bz \
@ah,1 -2i7zul @ad,1 cb6xr @4,1 angm7 0 12p3tv @6,1 td7u7 0 -3o15v 0 q 9 gex9 mnk8g i -epd979uz q7xr3uo0 r 14khstpk2h9z 2ft87b9w3uo0 10 d9crh 2lnz5efcnb40 \
19 2fs0jeqcfwxaya3wyhnm7f59yr8hahp75 zfwxjiyyh3owvlqdt3vmqq6k02x0qkphc0 j h1rek3818obz 1xygbzryiavk s bcmvm6s4umb578r 1auulq3a3l79fz4 11 -eckg2876wf \
45xx4pw3ion8mbk 1a -1utpq3pfpt6gvn7d7rtpmyl3r2rcaszvtz1frx 2mk6foeo367ywhv5ha0g8v4jt62zu8i8xsnmkg t 190hzbhj722ep670u74q4a1p 8hzdyovhf1h2628diadmuwrk 12 \
-pwqjwxkw9kitglkj6n000tx 1p72sjdhvt3eu0g2p99xddr4 1b 2r9yf71cpb15azcsbki8yab8ez0faaxtdz3ukhfoapm31v 7pveujr62crzc2ofmegsujq8t5eg7ca3on17zou30g8dls 1k \
-256gecq9z54ainjp16o0 5pkncpbrs8o7sz1015lz 13 -sj3qdni4rmeoxqwg4ikokiv5pzgxxlw1vszm 1c3qptqpmqtivc9yaf0hk9laqubb59by79ej5 1c \
5eg51ja1ascxggr6qss457xzbvasgtlllybljzl38u7i6y0depu62bvipk 8qj2fsqz13xjx20w83tgtykjxev5l53x35dndbj7c521014w8626lzs4f5 1l \
630iafdmfojlbzmb43e2qwc7bncrbf02d8u8 @6,1 23 -zbcnmyb8i4r3yn1h4kda4p1gwm6rh8t6b3eo 0 1d \
1adnzxexcqcpy8b8cwhs7r5cw4pr4wfnf1qy1dfs6q8meht1q9v7oqql3iyfsd0oc6cbsyn 5tigswlod8bjg6y1ijwi4obav7vod8ghcdzcqf2t8zvdafl6nt4yuydeyevsng2e72scwld 1m \
-1yswo51tzd063mlrgvueoc2h0e3bx6hkus9vwmaen7ysevvk 987wd70iy8r36afpteyyfa1vgrsmuxat74iig0k8eb6xts05 24 -2yotwmzzrwn5dup1sl6i39k96a8qi785ri0n93c4rfgg5edc 0 \
1n 1ouh0ifsjf1uo2nb1kyluuljq462g1liuie7ux0qjgtpj8etk7edvzv0csxkqqw19ajbgsanld5m5fop7hcm59x18skz6krqap25z0ydlhc \
4wl3thhg6e6tvh930cj03kixt43qt9p9lzimhqvc1a1yq42rzyj0wcuj2tfzymdno4hd073e9cphgytsklxhxd6x8089pjc4y6lr8vst1x1 1w \
-3dfx4um071i43fg3524hqwzx64vdzvpfshhqazf7oq9ajca1pkmdym91mt3y7nhjnvqz3qofad9tzkf7vu1y89xf0ptid39jisyyl766xa8 0 25 \
-xn5q077v757tvycm33zckjed4x2t51olgehexrzg6dbveicoejh01minroiqb7bmg0vjry1ftp1kavmaowggw2hlu80ojraq4mush9ts 0 1x \
-9gyzi1koovyw3fbvpp9rem8vy93ux7azobvijdg4frgu2ip9ict9w8y8yzt0mkx7pafxjahm0naystiopim0647o0hl24fbldx2jr7gzzpssq0brudg \
afvqg816rbvisl2peysk9ucmw0p4mzghzs1alc97gm86cotj79bwue26pq84ma6ku5hp5x4ha3f5gynzg2i4ynlnb5qp2fdbvgeqyl6ydly6y7z8p7b 26 \
as4kw45mforlzd43kfgcxqv68cdyt7g900ad8cf5y7icyfizlp5w9zsvb9ohceuw7gtetyq25c1r7rj4jb48a8zhh6zzft3999wchvr3zx9zaofotmo 0 27 \
-63lp8pft4bxn4o3dl3r5p1uxvdmyaj1h9t3ojazr6y4jt679g4bvl2b7emnym9up20qf2v3ip955r83yyz2k70oitun3glmpwg7rxj43x13ml8a2kfvz7f9dds \
9yy9nrbs2s0oh8k7182x7cdaicf2g18qid5ooaxzuvvz79i1mxksw59c5650zq7rk2tcmqfjum3fgck2vdrbgm6qsmjabdbu08vwlonxku6wythv4e6lgdb6h3 1289e9 evu4g 6ansftil35 \
ktbt77et6gw @18,1 1172qhhoi0eoxb263itc0 @11,1 jxi656mtxsx4hghrb7l2qhyrlshu7ta4itu68 @u,1 2tipnebazcjpq999ne4jjpfftmnqiw7yxhmclaa9wkd0i88ow @q,1 \
2e2b09iwykqdmmp0vz01kbgib9j83ps44ocz2l87jaw41cpggtummnhu0g5vu9joh1k2hg0xdfr9sriizw1yfafy9nppjnqgj50q6n8g9nnk @j,1 \
119mb89t1udfmylcp42o2e99lsj7sy1dvrys84t47tqa6uxo3bdnw538f29bqia00eevk1otmaif4cy5r9meu76c16hc7yaexebgq01hywi690sl982e60w @f,1 \
qfx9brjdqtx73ndvkpzv0ellizxeggiiias9tosn6q6c5p8es6m5g0qrpsquzop2zuj3ty39nptihmxoca34fn0i73pa17u3jp2khkikgbgk77wfgm2r5hle7t7474 \
5hru9ihiup6pmsu6z6ahe0x2pk9xwn684vv634thdg5o6a8pt5id9hm114reue893jzfdhaw29splbydbii2z1950tw8t2s8jsum67gxy2w4jybjxaw1xv4z9q3ep92b7 \
cmiw0tuid69d8lzq81b8muea8k6ej94ot0i9j7gfnai0l5xh9o5fsu22sbrwoh8u7r9p1442z5l0qxxj8mrlar6q94i15g0hp70bcrtv6uym1uu6xdgc5mjip1e9jc5ebzx1c @h5,6 @1vp,2 -153ja9 \
@4,2 @rg,1 @h5,6 -1m1p yakg nqhx @e1,1 zovv5 @fo,1 @1vp,c @h5,4 -9ve9nptyzah fcbocvl9ve1 bqsmceh9gqo 0 1lludeohixfpnln4z 1rflwx0h1ep5s9fgg \
4stj481gksb4ysxex 8t61kl2d71hsxb5a8 8nku5dt0jge7ib8nd 71qfno1w5msn51pts 2y87xbuy859ads0f9 6efdhmpy3pqumekjw @1vp,6"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0328Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0328Rows : Rows :=
  SourceModel.build half0328Geometry HalfCapacityData.lines
def half0328 : Input :=
  mkInput 109 1 .bound
    (2038334670824504280583066620427013258776027223989281716412528340684999995724231923683969 /
      15119660609276037167529392885639455362067242611285418849082792500000000000000000000000000)
    half0328Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0329Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0329Rows : Rows :=
  SourceModel.build half0329Geometry HalfCapacityData.lines
def half0329 : Input :=
  mkInput 109 2 .bound
    (875986550263766378230698514394022340791570984743267998742820182540533 / 7559830319757679200600563839388835658027597500000000000000000000000000)
    half0329Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0330Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0330Rows : Rows :=
  SourceModel.build half0330Geometry HalfCapacityData.lines
def half0330 : Input :=
  mkInput 110 0 .bound
    (26978623715317749866784633978947416026179299 / 124999999375000000750000000000000000000000000)
    half0330Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0331Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0331Rows : Rows :=
  SourceModel.build half0331Geometry HalfCapacityData.lines
def half0331 : Input :=
  mkInput 110 1 .bound
    (6232403058091544812474743367263696160484312070588857595590131604767763724119 /
      53998787782273984938075183121418413557985642149408625000000000000000000000000)
    half0331Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0332Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0332Rows : Rows :=
  SourceModel.build half0332Geometry HalfCapacityData.lines
def half0332 : Input :=
  mkInput 110 2 .bound
    (700757624212580115648595494155079541423137063449095101047049631232667390658303 /
      7559830312197848895962545338782273019815894325458603750000000000000000000000000)
    half0332Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0333Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0333Rows : Rows :=
  SourceModel.build half0333Geometry HalfCapacityData.lines
def half0333 : Input :=
  mkInput 111 0 .bound
    (136166181807519423137191042584173221658646662885845160680001597640910417339956161321111 /
      735636527197830566705349277627471464419253172753350655176102500000000000000000000000000)
    half0333Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0334Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0334Rows : Rows :=
  SourceModel.build half0334Geometry HalfCapacityData.lines
def half0334 : Input :=
  mkInput 111 1 .bound
    (1033130454284056085270622411213779382589638607296041230270345361 / 5933602478214870864188271922079251693250000000000000000000000000)
    half0334Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0335Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0335Rows : Rows :=
  SourceModel.build half0335Geometry HalfCapacityData.lines
def half0335 : Input :=
  mkInput 111 2 .bound
    (1033130454284056085270622411213779382589638607296041230270345361 / 5933602478214870864188271922079251693250000000000000000000000000)
    half0335Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0336Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0336Rows : Rows :=
  SourceModel.build half0336Geometry HalfCapacityData.lines
def half0336 : Input :=
  mkInput 112 0 .bound
    (791131146890278558142813368678112176113230597863963 / 4166666620833333491666666500000000000000000000000000)
    half0336Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0337Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0337Rows : Rows :=
  SourceModel.build half0337Geometry HalfCapacityData.lines
def half0337 : Input :=
  mkInput 112 1 .bound
    (4306658833834487315310307736403216859398442030554560024286773338677977121697273711 /
      23734409865390663702237350655795741813407990446600510159500000000000000000000000000)
    half0337Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0338Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0338Rows : Rows :=
  SourceModel.build half0338Geometry HalfCapacityData.lines
def half0338 : Input :=
  mkInput 112 2 .bound
    (6509290060433377077421802373082428425847145532758210020736552383150611418504983909 /
      35601614584476306764840053090776835676640391711132652392500000000000000000000000000)
    half0338Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0339Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0339Rows : Rows :=
  SourceModel.build half0339Geometry HalfCapacityData.lines
def half0339 : Input :=
  mkInput 113 0 .bound
    (471402169007113250085976456344040997448883992369690333558618971446991887333 /
      2525068517876072085957460795168222668725288427397500000000000000000000000000)
    half0339Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0340Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0340Rows : Rows :=
  SourceModel.build half0340Geometry HalfCapacityData.lines
def half0340 : Input :=
  mkInput 113 1 .bound
    (3249505916630162776015112948452712553830185891743788342211410407 / 17800807434644612592564815766237755079750000000000000000000000000)
    half0340Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0341Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0341Rows : Rows :=
  SourceModel.build half0341Geometry HalfCapacityData.lines
def half0341 : Input :=
  mkInput 113 2 .bound
    (64523054833419310548893022379551544482733335155744639109255530854639053407 /
      356016150116956849114978373548638329127886478588750000000000000000000000000)
    half0341Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0342Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0342Rows : Rows :=
  SourceModel.build half0342Geometry HalfCapacityData.lines
def half0342 : Input :=
  mkInput 114 0 .bound
    (4771104947398373155633339873482980186395144314415661 / 24999999725000000949999999000000000000000000000000000)
    half0342Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0343Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0343Rows : Rows :=
  SourceModel.build half0343Geometry HalfCapacityData.lines
def half0343 : Input :=
  mkInput 114 1 .bound
    (11700670751880199321070464585030890973984787224425751610865032292721675177483 /
      65552937961897672665312257715201277899616425115633750000000000000000000000000)
    half0343Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0328, half0328Geometry⟩,
  ⟨half0329, half0329Geometry⟩,
  ⟨half0330, half0330Geometry⟩,
  ⟨half0331, half0331Geometry⟩,
  ⟨half0332, half0332Geometry⟩,
  ⟨half0333, half0333Geometry⟩,
  ⟨half0334, half0334Geometry⟩,
  ⟨half0335, half0335Geometry⟩,
  ⟨half0336, half0336Geometry⟩,
  ⟨half0337, half0337Geometry⟩,
  ⟨half0338, half0338Geometry⟩,
  ⟨half0339, half0339Geometry⟩,
  ⟨half0340, half0340Geometry⟩,
  ⟨half0341, half0341Geometry⟩,
  ⟨half0342, half0342Geometry⟩,
  ⟨half0343, half0343Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0328_accepted : GramData.Row.Accepts ⟨half0328, half0328Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0328_check : half0328.check = true := half0328_accepted.1
theorem half0328_source_check : SourceModel.check half0328Geometry HalfCapacityData.lines half0328Rows = true := half0328_accepted.2.1
theorem half0328_box_check : SourceModel.checkBox half0328Geometry half0328 = true := half0328_accepted.2.2.1
theorem half0328_geometry_check : SourceModel.checkGeometry half0328Geometry = true := half0328_accepted.2.2.2.1
theorem half0328_role_check : RoleBinding.checkInput PartitionData.boxes half0328 = true := half0328_accepted.2.2.2.2
theorem half0328_source_rows : half0328Rows = SourceModel.build half0328Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0328_source_check

private theorem half0329_accepted : GramData.Row.Accepts ⟨half0329, half0329Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0329_check : half0329.check = true := half0329_accepted.1
theorem half0329_source_check : SourceModel.check half0329Geometry HalfCapacityData.lines half0329Rows = true := half0329_accepted.2.1
theorem half0329_box_check : SourceModel.checkBox half0329Geometry half0329 = true := half0329_accepted.2.2.1
theorem half0329_geometry_check : SourceModel.checkGeometry half0329Geometry = true := half0329_accepted.2.2.2.1
theorem half0329_role_check : RoleBinding.checkInput PartitionData.boxes half0329 = true := half0329_accepted.2.2.2.2
theorem half0329_source_rows : half0329Rows = SourceModel.build half0329Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0329_source_check

private theorem half0330_accepted : GramData.Row.Accepts ⟨half0330, half0330Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0330_check : half0330.check = true := half0330_accepted.1
theorem half0330_source_check : SourceModel.check half0330Geometry HalfCapacityData.lines half0330Rows = true := half0330_accepted.2.1
theorem half0330_box_check : SourceModel.checkBox half0330Geometry half0330 = true := half0330_accepted.2.2.1
theorem half0330_geometry_check : SourceModel.checkGeometry half0330Geometry = true := half0330_accepted.2.2.2.1
theorem half0330_role_check : RoleBinding.checkInput PartitionData.boxes half0330 = true := half0330_accepted.2.2.2.2
theorem half0330_source_rows : half0330Rows = SourceModel.build half0330Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0330_source_check

private theorem half0331_accepted : GramData.Row.Accepts ⟨half0331, half0331Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0331_check : half0331.check = true := half0331_accepted.1
theorem half0331_source_check : SourceModel.check half0331Geometry HalfCapacityData.lines half0331Rows = true := half0331_accepted.2.1
theorem half0331_box_check : SourceModel.checkBox half0331Geometry half0331 = true := half0331_accepted.2.2.1
theorem half0331_geometry_check : SourceModel.checkGeometry half0331Geometry = true := half0331_accepted.2.2.2.1
theorem half0331_role_check : RoleBinding.checkInput PartitionData.boxes half0331 = true := half0331_accepted.2.2.2.2
theorem half0331_source_rows : half0331Rows = SourceModel.build half0331Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0331_source_check

private theorem half0332_accepted : GramData.Row.Accepts ⟨half0332, half0332Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0332_check : half0332.check = true := half0332_accepted.1
theorem half0332_source_check : SourceModel.check half0332Geometry HalfCapacityData.lines half0332Rows = true := half0332_accepted.2.1
theorem half0332_box_check : SourceModel.checkBox half0332Geometry half0332 = true := half0332_accepted.2.2.1
theorem half0332_geometry_check : SourceModel.checkGeometry half0332Geometry = true := half0332_accepted.2.2.2.1
theorem half0332_role_check : RoleBinding.checkInput PartitionData.boxes half0332 = true := half0332_accepted.2.2.2.2
theorem half0332_source_rows : half0332Rows = SourceModel.build half0332Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0332_source_check

private theorem half0333_accepted : GramData.Row.Accepts ⟨half0333, half0333Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0333_check : half0333.check = true := half0333_accepted.1
theorem half0333_source_check : SourceModel.check half0333Geometry HalfCapacityData.lines half0333Rows = true := half0333_accepted.2.1
theorem half0333_box_check : SourceModel.checkBox half0333Geometry half0333 = true := half0333_accepted.2.2.1
theorem half0333_geometry_check : SourceModel.checkGeometry half0333Geometry = true := half0333_accepted.2.2.2.1
theorem half0333_role_check : RoleBinding.checkInput PartitionData.boxes half0333 = true := half0333_accepted.2.2.2.2
theorem half0333_source_rows : half0333Rows = SourceModel.build half0333Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0333_source_check

private theorem half0334_accepted : GramData.Row.Accepts ⟨half0334, half0334Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0334_check : half0334.check = true := half0334_accepted.1
theorem half0334_source_check : SourceModel.check half0334Geometry HalfCapacityData.lines half0334Rows = true := half0334_accepted.2.1
theorem half0334_box_check : SourceModel.checkBox half0334Geometry half0334 = true := half0334_accepted.2.2.1
theorem half0334_geometry_check : SourceModel.checkGeometry half0334Geometry = true := half0334_accepted.2.2.2.1
theorem half0334_role_check : RoleBinding.checkInput PartitionData.boxes half0334 = true := half0334_accepted.2.2.2.2
theorem half0334_source_rows : half0334Rows = SourceModel.build half0334Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0334_source_check

private theorem half0335_accepted : GramData.Row.Accepts ⟨half0335, half0335Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0335_check : half0335.check = true := half0335_accepted.1
theorem half0335_source_check : SourceModel.check half0335Geometry HalfCapacityData.lines half0335Rows = true := half0335_accepted.2.1
theorem half0335_box_check : SourceModel.checkBox half0335Geometry half0335 = true := half0335_accepted.2.2.1
theorem half0335_geometry_check : SourceModel.checkGeometry half0335Geometry = true := half0335_accepted.2.2.2.1
theorem half0335_role_check : RoleBinding.checkInput PartitionData.boxes half0335 = true := half0335_accepted.2.2.2.2
theorem half0335_source_rows : half0335Rows = SourceModel.build half0335Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0335_source_check

private theorem half0336_accepted : GramData.Row.Accepts ⟨half0336, half0336Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0336_check : half0336.check = true := half0336_accepted.1
theorem half0336_source_check : SourceModel.check half0336Geometry HalfCapacityData.lines half0336Rows = true := half0336_accepted.2.1
theorem half0336_box_check : SourceModel.checkBox half0336Geometry half0336 = true := half0336_accepted.2.2.1
theorem half0336_geometry_check : SourceModel.checkGeometry half0336Geometry = true := half0336_accepted.2.2.2.1
theorem half0336_role_check : RoleBinding.checkInput PartitionData.boxes half0336 = true := half0336_accepted.2.2.2.2
theorem half0336_source_rows : half0336Rows = SourceModel.build half0336Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0336_source_check

private theorem half0337_accepted : GramData.Row.Accepts ⟨half0337, half0337Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0337_check : half0337.check = true := half0337_accepted.1
theorem half0337_source_check : SourceModel.check half0337Geometry HalfCapacityData.lines half0337Rows = true := half0337_accepted.2.1
theorem half0337_box_check : SourceModel.checkBox half0337Geometry half0337 = true := half0337_accepted.2.2.1
theorem half0337_geometry_check : SourceModel.checkGeometry half0337Geometry = true := half0337_accepted.2.2.2.1
theorem half0337_role_check : RoleBinding.checkInput PartitionData.boxes half0337 = true := half0337_accepted.2.2.2.2
theorem half0337_source_rows : half0337Rows = SourceModel.build half0337Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0337_source_check

private theorem half0338_accepted : GramData.Row.Accepts ⟨half0338, half0338Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0338_check : half0338.check = true := half0338_accepted.1
theorem half0338_source_check : SourceModel.check half0338Geometry HalfCapacityData.lines half0338Rows = true := half0338_accepted.2.1
theorem half0338_box_check : SourceModel.checkBox half0338Geometry half0338 = true := half0338_accepted.2.2.1
theorem half0338_geometry_check : SourceModel.checkGeometry half0338Geometry = true := half0338_accepted.2.2.2.1
theorem half0338_role_check : RoleBinding.checkInput PartitionData.boxes half0338 = true := half0338_accepted.2.2.2.2
theorem half0338_source_rows : half0338Rows = SourceModel.build half0338Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0338_source_check

private theorem half0339_accepted : GramData.Row.Accepts ⟨half0339, half0339Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0339_check : half0339.check = true := half0339_accepted.1
theorem half0339_source_check : SourceModel.check half0339Geometry HalfCapacityData.lines half0339Rows = true := half0339_accepted.2.1
theorem half0339_box_check : SourceModel.checkBox half0339Geometry half0339 = true := half0339_accepted.2.2.1
theorem half0339_geometry_check : SourceModel.checkGeometry half0339Geometry = true := half0339_accepted.2.2.2.1
theorem half0339_role_check : RoleBinding.checkInput PartitionData.boxes half0339 = true := half0339_accepted.2.2.2.2
theorem half0339_source_rows : half0339Rows = SourceModel.build half0339Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0339_source_check

private theorem half0340_accepted : GramData.Row.Accepts ⟨half0340, half0340Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0340_check : half0340.check = true := half0340_accepted.1
theorem half0340_source_check : SourceModel.check half0340Geometry HalfCapacityData.lines half0340Rows = true := half0340_accepted.2.1
theorem half0340_box_check : SourceModel.checkBox half0340Geometry half0340 = true := half0340_accepted.2.2.1
theorem half0340_geometry_check : SourceModel.checkGeometry half0340Geometry = true := half0340_accepted.2.2.2.1
theorem half0340_role_check : RoleBinding.checkInput PartitionData.boxes half0340 = true := half0340_accepted.2.2.2.2
theorem half0340_source_rows : half0340Rows = SourceModel.build half0340Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0340_source_check

private theorem half0341_accepted : GramData.Row.Accepts ⟨half0341, half0341Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0341_check : half0341.check = true := half0341_accepted.1
theorem half0341_source_check : SourceModel.check half0341Geometry HalfCapacityData.lines half0341Rows = true := half0341_accepted.2.1
theorem half0341_box_check : SourceModel.checkBox half0341Geometry half0341 = true := half0341_accepted.2.2.1
theorem half0341_geometry_check : SourceModel.checkGeometry half0341Geometry = true := half0341_accepted.2.2.2.1
theorem half0341_role_check : RoleBinding.checkInput PartitionData.boxes half0341 = true := half0341_accepted.2.2.2.2
theorem half0341_source_rows : half0341Rows = SourceModel.build half0341Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0341_source_check

private theorem half0342_accepted : GramData.Row.Accepts ⟨half0342, half0342Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0342_check : half0342.check = true := half0342_accepted.1
theorem half0342_source_check : SourceModel.check half0342Geometry HalfCapacityData.lines half0342Rows = true := half0342_accepted.2.1
theorem half0342_box_check : SourceModel.checkBox half0342Geometry half0342 = true := half0342_accepted.2.2.1
theorem half0342_geometry_check : SourceModel.checkGeometry half0342Geometry = true := half0342_accepted.2.2.2.1
theorem half0342_role_check : RoleBinding.checkInput PartitionData.boxes half0342 = true := half0342_accepted.2.2.2.2
theorem half0342_source_rows : half0342Rows = SourceModel.build half0342Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0342_source_check

private theorem half0343_accepted : GramData.Row.Accepts ⟨half0343, half0343Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0343_check : half0343.check = true := half0343_accepted.1
theorem half0343_source_check : SourceModel.check half0343Geometry HalfCapacityData.lines half0343Rows = true := half0343_accepted.2.1
theorem half0343_box_check : SourceModel.checkBox half0343Geometry half0343 = true := half0343_accepted.2.2.1
theorem half0343_geometry_check : SourceModel.checkGeometry half0343Geometry = true := half0343_accepted.2.2.2.1
theorem half0343_role_check : RoleBinding.checkInput PartitionData.boxes half0343 = true := half0343_accepted.2.2.2.2
theorem half0343_source_rows : half0343Rows = SourceModel.build half0343Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0343_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0328_check, half0329_check, half0330_check, half0331_check, half0332_check, half0333_check, half0334_check, half0335_check, half0336_check,
    half0337_check, half0338_check, half0339_check, half0340_check, half0341_check, half0342_check, half0343_check]

end DiskCovering.N19.Hexagon.GramData.Block019
