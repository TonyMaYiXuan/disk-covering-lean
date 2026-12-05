module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block004
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨5901, String.intercalate " " [
  "2s 13bl63ypm8j3 1 7io40otaxn68 1 1svd4087jak1 1 w16jwuadug6s i km0m9xz8ifk0 i chrxmxn2t8jb v @4,2 2stfib6ck8of 4 agrrpko6ttj2 6f 5iju3f627lmf 3e \
7inw5q7lvpcn m -hjmadkb1is5t dx ckn8s1g52w9 7inw5q7lvpcm 1 1 1dw7u7xrmfj9 6dt6bzm5g1xp 1 3 1 1mzk5h98p0d7 5x3hbqf8ylp8 1 1 29t97usjcn1d 4hdkfde9bb0q 1 1 \
2fq57y7keavz 420lfylpxyb3 @d,3 6t4g23rflgn6 -773lftl268xa 1 1 4vm8da1cys1g -3a2og63g7pr3 1 1 3sr2kfqhxqbx ekr804pab 1 ye90gkum6jxl2x uapecgd6ko28qq33z7k \
13r8mztsg38z 1 7iltp4ye5rls 1 1slsyxgvvjbt 1 w5x6o7eylcvf j kmqua5o7zbku j cp2e1gdr9mdx w @4,2 2spvdf3zxzzb 3 ami0w5iwd0py 6p 5fkrs59av2r5 3g \
7ilfnarfb9f4 k -hjmaj6fkia2i e6 cq1uq7492oq 7ilfnarfb9f3 1 1 1c4ivkh536tm 6grymgra1i54 1 3 1 2aj4se1utdj3 4fjqeptybo7o 1 1 2lvanp76wnyp 3lciytfeuai0 1 1 \
2m3u9f2909ez 3kouvhr0b5lr @d,3 6nry1v0z89qd -718ey2d78ncv 1 1 4uesfiyoug7r -36n61qh9hego 1 1 3s7cirz7e527 1qd8jea0q9g 1 5ya4dmy541c38t \
6qdn6rmxglchxxsovtog 146ltjb5k98p 1 7ijjzaxmp6pe 1 1sca0ytuvqei 2 waomhsumogf4 11 knh0582qfe9q n cwbsc43buurj 16 @4,2 2smbs0b90k57 4 as6vqsdni9fa 7z \
5cpk7nepit18 3z 7iizggzwa0wn p -hjmakq9teq1z gv cvdighite97 7iizggzwa0wm 1 1 1buoc68zavi8 6h85y4tc3ueb @1n,g 6j5wyl6llr7a -6veml5bqagur 1 1 4t7w7y7m4jyu \
-338fq0ehs7ae 1 1 3rnq87y90czw 3g00poss4q8 1 9yihgftfduk7689 qxikr2jpuddzrr6rjaps 13r8n0qdikal 1 7iltp4tlte2w 1 1slsywwtzzws 2 w5x6ohecpne3 10 \
kmqua779cj6a n cp2e1vo3wsnt 15 @4,2 2spvdewj9j6g 4 ami0vm8mwwy2 83 5fkrsf4aaswd 46 7ilfnb2i1lgu p -hjmakpr9aire ha cq1upiwpczm 7ilfnb2i1lgt 1 1 \
1cdf5o6m2agr 6gd93qsm478z 1 3 1 27ftsiky6wvx 4nc2k01n3q1x 1 1 2k6gumlirexf 3q00ku4w0ilf 1 1 2l76lh9x2tx9 3n74ugvk9vw1 @3a,e z5udhj5f5hftul \
2oy99wnkl1c76diocq9s 146ltibce72a 1 7ijjzb2y6fap 1 1sca0zg80mfa 2 waomhhmhd34z 12 knh056d9utea n cwbsbn1r2cfs 16 @4,2 2smbs0jkglfq 4 as6vrdmai16r 7z \
5cpk7cv49xlt 40 7iizggnkxaf5 o -hjmaj1w87zr8 gy cvdih84ufet 7iizggnkxaf4 1 1 1c3r3dc6sop1 6gt8fyy9pwkw @1n,g @3a,b a51dtnd10ha0r @1n,1 14lp2ekr7abv 1 \
7ihav1xth3b5 1 1s2sa0x70hr3 1 wfgviov62xze j ko73v01xnx3n j d3k7cvqhyyzn w @4,2 2sisq0bfh4cp 4 axuekfegz6if 6i 59xz5uu6sj7f 36 7igjl6zgujmx n \
-hjmaj29wn219 dq d0mbp557nei 7igjl6zgujmw 1 1 1bkrt1t2z9oo 6hodjgzzhpoh @4x,g 6f1oyf4u974l -6pm7kb7p2he0 1 1 4s1ixjr14eqd -2zuh0w4j1tz5 1 1 3r47lmk6cm91 \
55b43dfwhmx 1 quw4qxnrtg4od @4x,1 150ipl2gh4q0 1 7if2c8y9i04g 1 1rtbpze1r164 1 wk9xwgarz4dd j kox5ff7ugf68 i darpsfm34xng w @4,2 2sfa7cb4919p 3 \
b3gnhtyg1k5d 63 579t3d2bt2v9 2w 7ie41fd78k3y j -hjmahdttgosg co d5sdxctza08 7ie41fd78k3x 1 1 1bat8zkflw7a 6i4leewm674h @1n,g 6bai1cpwlez7 -6jv53enpukpz 1 \
1 4qvnsyx5bcwh -2wh9im5sn0y7 1 1 3qksjxfkd9hu 6uapcjhi3yl 1 k2qcgz2tf9ytar 1olesowqd5c4hhg67yf4 14lp2cki5m7d 1 7ihav28nxbw0 1 1s2sa26z62hc 2 wfgvi1p18nwf \
12 ko73uwjyy5o3 m d3k7bwump935 16 @4,2 2sisq0sg00kf 4 axuelmck8tu0 7j 59xz5a4jdpg5 3o 7igjl6ac2le7 o -hjmafp9j2gn3 fy d0mbqmuld17 7igjl6ac2le6 1 1 \
1bu13tsu03za 6h982ffhvlwv @4x,g @3a,b 3lykmdqmn6wdrnl 5dwijtb562oecr1cpgjk 150ipnhl7pll 1 7if2c8l1r09c 1 1rtbpxu1qa80 2 wk9xx8vic8f2 12 kox5fji3zch5 n \
darptmahgusi 17 @4,2 2sfa7bqbkewy 4 b3gnge1x2r4a 7r 579t41ebay8f 3n 7ie41g7uju8m p -hjmaleu5vxrl g3 d5sdvk1vmox 7ie41g7uju8l 1 1 1bk95woxt3c3 \
6hp7z1onp655 @1n,g @3a,b pt4byt3h9ifgd3 1ch4mybsaio3l6rc6d4w 13r8mzr7x33b 1 7iltp4yrr5bw 1 1slsyxigtcmg 2 w5x6o6mm2qdk 11 kmqua5jvp3oe m cp2e1f6cic9e 15 \
@4,2 2spvdf4l4xko 4 ami0w71nrix8 7r 5fkrs4hav1im 40 7ilfnaqjv1cw o -hjmaj22gza6k go cq1uq90zw1y 7ilfnaqjv1cv 1 1 1chqdmdj6of9 6g63lr00rcoa 1 3 1 \
24a2zj0utkdu 4v2p8c08by4x 1 1 2ihblnk4oe6z 3umjrlqplk3s 1 1 2kahid1f6ez0 3pp09589hnji @9u,e 8jfe4999jvtsr 3d6tldtgqao8yywcfwu8 13r8myrk6qbl 1 \
7iltp540ctnf 1 1slsyy4esgsw 2 w5x6nvpbf26r 10 kmqua3vnexmt m cp2e0yg2t2we 14 @4,2 2spvdfcr5v7v 4 ami0ws5f0anc 7r 5fkrrtotuw15 40 7ilfnaefikac o \
-hjmahdiw6y7a gn cq1uqzirhcs 7ilfnaefikab 1 1 1clye24j81il 6fz2vih79so4 1 3 1 22o6atbfl78g 4yxdxhzhmzex 1 1 2hmm7q5kfek5 3wxgol579be5 1 1 2ju4clfal9n0 \
3qxsle2z2wo6 @1n,e 9abm9m7260ldmm3 @87,1 146lthbkirbi 1 7ijjzb89gql8 1 1sca102kce6d 2 waomh6eqnwys 11 knh054nvi990 n cwbsb60sgp81 15 @4,2 2smbs0rvlsuv 4 \
as6vryu5u7w1 7z 5cpk72bwrbxp 3z 7iizggba0l65 p -hjmahdktnhfi gu cvdihypwt70 7iizggba0l64 1 1 1c85hfk6t5bs 6glyzfjefz7y @3a,g @bh,b 55p4xys6tkqa3z \
f5cp686lac14dd1jzls @1n,s 1ccgmf009seh 6geubf7raf4v @3a,g @1n,d 13r8myrj9f5s 1 7iltp540hptt 1 1slsyy4fcyqh 1 w5x6nvp17oaq j kmqua3vluo75 j cp2e0yfn6hkj w \
@4,2 2spvdfcrdhvh 3 ami0ws5yq00e 6o 5fkrrtojs0d6 3f 7ilfnaef78os k -hjmahdhbmylr e3 cq1uqzjg8a8 7ilfnaef78or 1 1 1cq38u6wm9fh 6fs6v7a2ylxq 1 3 1 \
211i43mzmz6p 52rnr33wczo4 1 1 2grte2nzblpt 3z859n9m6wci 1 1 2jdqqed1tu9j 3s6hequt20co @4x,e 586vy1dfgmi9g9 @1n,1 @i1,s 1cu4zrm4ge1u 6flfj0e879cp 1 3 1 \
1ze07a3c1zc1 56liut0d81oc 1 1 2fwwxd6tg8ja 41illz9l1jq3 1 1 2ixcmjn1otbq 3tf2qk9oj97l @i1,g 146ltjb5qx0n 1 7ijjzaxmo73b 1 1sca0yturknj 1 waomhsuormhx j \
knh0582qqtsn j cwbsc43f0z4n w @4,2 2smbs0b8z0g6 4 as6vqsdjk1lo 6l 5cpk7nerheov 3a 7iizggzwcbd9 m -hjmakqa4mzu5 dy cvdighiog2f 7iizggzwcbd8 1 1 \
1cgok7x0ndcz 6g7ue3ql1zz0 @3a,g @4x,b w9r2bhjgj1ca9 2f98cil7q4sz9c60bgg @6k,s 1cktcost33jd 6g0z5nsx20t9 @3a,g @6k,d 14lp2dkm4h3r 1 7ihav238s7k2 1 \
1s2sa1k3fxtq 2 wfgvid9x95yg 11 ko73uyaxc7jt n d3k7ceaaova4 16 @4,2 2sisq0jxv9tj 4 axuel0vuhihn 7w 59xz5kh7cxai 3u 7igjl6mw9mch p -hjmahdqse3yd gl \
d0mbpw0bctc 7igjl6mw9mcg 1 1 1byip6pi9v8g 6h1unmg50ggq @9u,g @ge,b kc6eket1er6ry3 @i1,1 14lp2ekvgfwt 1 7ihav1xsu3nd 1 1s2sa0x4bg2f 1 wfgviowj73s5 j \
ko73v0252xl9 i d3k7cvsjx3tl v @4,2 2sisq0beh1y7 3 axuekfbxxugs 66 59xz5uvep4oq 30 7igjl6zibtjj j -hjmaj2h15iee cw d0mbp521t3s 7igjl6zibtji 1 1 \
1c2wzv5trgb1 6gum24cc8ti8 @9u,g @1n,b n2mbwgg5rdg3 @ge,1 150ipn7d0ut2 1 7if2c8mlldhc 1 1rtbpy0mdcet 1 wk9xx5ir8tld j kox5fj003x29 j darptha551eb x @4,2 \
2sfa7bsrg43e 3 b3gngk58vif2 6f 579t3yjhnzjl 31 7ie41g491l86 k -hjmakxteddv4 d9 d5sdvrnmchm 7ie41g491l85 1 1 1botzs7pa561 6hhqm943ka4c @3a,g @i1,b \
7f1ncy8y3cm7j hg8vax1jmk71v8egow 150ipm4u2glx 1 7if2c8sfybvr 1 1rtbpypds8bu 2 wk9xwsvvy8o0 12 kox5fh3sj9e2 m darpsyesutht 17 @4,2 2sfa7c1yhm57 4 \
b3gnh73fyoup 7f 579t3ns5s05z 3j 7ie41fqp74b6 o -hjmaj5p59av3 fo d5sdwkasl00 7ie41fqp74b5 1 1 1btbhc88g5r2 6hae3j6bi51p @3a,g @1n,b swygqdxm0v467 \
12s3pk9ffm4vo5eo53b4 @4x,s 1c781sz3l6mh 6gni82koamc3 @9u,g @4x,d 14lp2gl1wvxv 1 7ihav1myruui 1 1s2s9zndsxub 2 wfgvjc1u56jx 11 ko73v3jza671 m d3k7dun66gmm \
16 @4,2 2sispzuek41d 4 axuej8fe2uji 7j 59xz6fkbe3kx 3o 7igjl7om7cf2 o -hjmamfd2mdza fy d0mbnneldsy 7igjl7om7cf1 1 1 1cbfww4sca0i 6ggj3njnu91v @9u,g @1n,b \
10lmtcm48svi2xf @1n,1 150ipm3b57u7 1 7if2c8soa7vy 1 1rtbpyqd313h 1 wk9xwsdvhmem j kox5fh13alf0 i darpsxnwdxwc w @4,2 2sfa7c2bljqf 4 b3gnh805sfoz 63 \
579t3nctllkc 2v 7ie41fq5vn95 m -hjmaj35qm2a1 cq d5sdwlfmmgh 7ie41fq5vn94 1 1 1bxpok5pxfaw 6h36d118l6q2 @3a,g @4x,b a910we5x7firh @9u,1 150ipm308fju 1 \
7if2c8spxsjr 1 1rtbpyqk3h8h 1 wk9xwsaao50i k kox5fh0jz6co j darpsxijzx72 x @4,2 2sfa7c2e7arq 4 b3gnh86nroe7 6f 579t3n9rwoum 31 7ie41fq21hka m \
-hjmaj2nkwyom df d5sdwlnqnh1 7ie41fq21hk9 1 1 1c20ndjc5vlh 6gw3cwsva1ac @3a,g @1n,b qhttrzyttkuxz dgradj9ux6ozvvldrncw 15f32efoujmg 1 7icueqwuj3x7 1 \
1rjwcpltbs8l 2 wp3tsuclnm1w 12 kpn4ug0j6etl n dhye64dufg9z 18 @4,2 2sbs7xdjbwzw 4 b91oipb5x94c 7o 54ov2kaic96g 3j 7ibot4yq9p5t p -hjmaj91m5syl fx \
davsesb42c2 7ibot4yq9p5s 1 1 1b0smqn5bfal 6iktiw5esbzq @v5,g 67tddhu6112t -6e5eevlafrs4 1 1 4pqa4dn9abaf -2t4srqy64cw5 1 1 3q1h04tjf8iu 8iyz08iuac9 1 \
86sjbqljksltgp @ti,1 15tefeo4uzqi 1 7ian2fm2fzkg 1 1rai66grqxit 2 wtyjbtx063m5 13 kqd23r8ympqb n dp4atj6mu5am 19 @4,2 2s8arpx8an9y 4 beljlivjy413 7k \
526ynx24qx0o 3e 7i99w8pu8ek8 p -hjmaj3kgw24v fm dfwmcf9lbzt 7i99w8pu8ek7 1 1 1aqpx0sjl127 6j11wudcb9qc @1n,g 64kb7kxvk9px -68gyrqoqjj6f 1 1 4old7c4vkuq8 \
-2pt2d6jr65zc 1 1 3pi8vbiejc4p a7c3gl7a9go 1 1fte5147vhugsz @1n,1 15f32ec38s5e 1 7icueqxedwrq 1 1rjwcpo5sl5w 2 wp3tst556our 12 kpn4ufu27w3o n \
dhye62lg4ga6 17 @4,2 2sbs7xeeoc2o 4 b91oirgj7zp1 7o 54ov2jb8bfoi 3j 7ibot4xg6ogr o -hjmaj337z6zd fw davseuzhr8a 7ibot4xg6ogq 1 1 1b5nopg8swb7 \
6icyczwefq9h @v5,g @3a,b 11ivdgcwc8dldx @16m,1 15f32fcyj96o 1 7icueqrr1kia 1 1rjwcp04rgoc 2 wp3tt5i72051 12 kpn4uhobyy77 m dhye6kwy33pe 16 @4,2 \
2sbs7x5ho3pw 4 b91oi5g6qw20 7c 54ov2tciq81n 3e 7ibot5ak4u4b o -hjmaks2ujsls fb davse3kgco2 7ibot5ak4u4a 1 1 1baf8fxt33vi 6i585r6ym99k 1 3 1 25va76w0r7mf \
4r7lhskf8l96 1 1 2jbxqz99xo2z 3sbefg8pnp78 1 1 2kqu8x44mgha 3og4cmvgbif5 @1n,e nsqu3mj35fk6zr @87,1 15teffpar93z 1 7ian2fgbgmks 1 1rai65s7syim 1 \
wtyjc6njlwgz k kqd23t4rg7cq j dp4au1wzhexs x @4,2 2s8arpo4ih86 3 beljkwn6gr1q 6a 526yo6xa1xis 2u 7i99w9370g5u j -hjmaksowmgzl ct dfwmbnmfwes 7i99w9370g5t \
1 1 1avodnhcrxnc 6it2rxzqdc9m @3a,g @4x,b asa3efcycw6p6ev @v5,1 15tefeomlt7e 1 7ian2flzp5ox 1 1rai66gg0v62 2 wtyjbu3342kx 12 kqd23r9v05nf m dp4atjfktrbu \
17 @4,2 2s8arpx3y4xl 4 beljlikxs930 78 526ynx6ubn6u 38 7i99w8q0lyt2 o -hjmaj4dnjzcw ex dfwmcewe62e 7i99w8q0lyt1 1 1 1b0ja87xao1k 6il8mhgg1tq4 @3a,g @1n,b \
9x8sdx9blgu3 ltb34naxj78tc1i2v4 167h2pykjviw 1 7i8gb65fkgmj 1 1r1569u6dcf6 2 wyu2mya2i67r 12 kr2x7a52rhtn m dw9hzw0lc1ew 18 @4,2 2s4tun8h8g0q 4 \
bk4ahv4gm4xp 75 4zrxytw4fz2t 35 7i6vap9fc4hy o -hjmaj3ryo4ku es dkuynkcfbp1 7i6vap9fc4hx 1 1 1agl2id47axi 6jhak785qlvw @87,g 61hwks8cdjz9 -62ttfktsnoc4 1 \
1 4ngwep04rr9v -2mi1w4c02ff3 1 1 3oz42mqfml87 bve8yxty4fs 1 4acclcylamjm0h @bh,1 16lb9v3ogr63 1 7i6a4u0nr9q4 1 1qrtcx6ubrsc 2 x3qfuxl5qhkr 13 \
krsq4tkjyvak m e3e1svwolb7f 18 @4,2 2s1dgn74f6vr 4 bplywy5emnbn 72 4xfnhziuybtm 30 7i4h0geim7qr o -hjmahdltcsol ee dpqw5ktimxz 7i4h0geim7qq 1 1 \
1a6e1u8e9uhi 6jxjgwedqvqw @1n,g 5yl3q0iukjos -5x7xoiksnkdf 1 1 4mcv4hrln3ad -2j7qy2p6c5ch 1 1 3og2ja2sgjuk dj5lnyu6lik 1 1plfjex0vk7uq2z @9u,1 \
167h2pyqgrmh 1 7i8gb65en7kw 1 1r1569u2escp 2 wyu2myc52eri 13 kr2x7a5dplr1 m dw9hzw3m6o1p 18 @4,2 2s4tun8frmcw 4 bk4ahv0wzjdp 76 4zrxytxnkzbw 35 \
7i6vap9hhf7x o -hjmaj41mw4xx es dkuynk80xpy 7i6vap9hhf7w 1 1 1aqla0x51lmb 6j19d5zz1ry7 @6k,g @3a,b 21wuc865yk9d3r @1n,1 16lb9v488ga5 1 7i6a4u0kn2ne 1 \
1qrtcx6gwvjh 2 x3qfuxs8e8a3 13 krsq4tll3fzn m e3e1sw6xpqow 18 @4,2 2s1dgn6zgdz3 4 bplywxtj2opt 72 4xfnhznuw1f8 30 7i4h0gepv8pt p -hjmahehzdq6q ef \
dpqw5ket0yr 7i4h0gepv8ps 1 1 1agl6k2r5v96 6jhadqd7yrzd @1n,g @3a,b 23v25n4bhw83d03 @bh,t 1bf3c3bn3c8e 6hxmv8y0cjfn @q8,g @bh,d 15f32fpw9dvm 1 \
7icueqproz45 1 1rjwcorp8ivl 1 wp3tt9ucvr0v k kpn4uibl3e1m i dhye6rccruhz x @4,2 2sbs7x2d177j 3 b91ohxq5y6s0 60 54ov2wvah6bd 2s 7ibot5f5qf49 k \
-hjmaldh9d80c cg davsdty489n 7ibot5f5qf48 1 1 1bjo1qps8m3o 6hq6fl1yeto7 @q8,g @1n,b 1s457zv0f0njy9d @189,1 15teffqc3fma 1 7ian2fg5oo7q 1 1rai65rj4v29 2 \
wtyjc70cavt0 12 kqd23t6nkhls m dp4au2ft03km 18 @4,2 2s8arpnvd5mm 4 beljkw0ubx1p 79 526yo776vanp 39 7i99w93kfhic o -hjmakuebeblk f1 dfwmbmuo2ov \
7i99w93kfhib 1 1 1b5aoy37leuw 6idjejdgf28x @3a,g @bh,b 1dv4cv1eou3m5d3 @1n,1 15tefeq4rjed 1 7ian2flrbird 1 1rai66fg8oqe 2 wtyjbulnci6b 12 kqd23rclt6m9 m \
dp4atk6vkbq0 17 @4,2 2s8arpwqogg2 4 beljlhoje46d 78 526ynxl7vs37 39 7i99w8qk2lyy o -hjmaj6uq9r1t f0 dfwmcds3xcp 7i99w8qk2lyx 1 1 1b9ynxzsaw1z \
6i5z27cdxer8 @3a,g @1n,b 2rn19g1f77lhn3 @13c,1 15f32fd0xs4q 1 7icueqrqobal 1 1rjwcp0372ky 2 wp3tt5j02gze 12 kpn4uhogah6u m dhye6ky52uer 17 @4,2 \
2sbs7x5h36d7 4 b91oi5er3diw 7c 54ov2td6a42x 3d 7ibot5akzlpk o -hjmaks6tolad f8 davse3io08p 7ibot5akzlpj 1 1 1bo5ff7bwcgn 6hiuswe2nbbr @q8,g @4x,b \
2nd4axo6bdiyqqn @87,1 15f32gduxnvx 1 7icueqm3j3zn 1 1rjwcoc30b76 1 wp3tthvmbecr k kpn4ujinpsiq j dhye738zw43v x @4,2 2sbs7wwke7nk 4 b91ohjf6fhic 6c \
54ov33e40elm 2x 7ibot5noh6zf n -hjmamh4b6xe6 d5 davsdc4l8ww 7ibot5noh6ze 1 1 1bsjj3x3z9qk 6hbnxcrvpvu3 @q8,g @1n,b noeq671k3e9uhf @1tk,1 @i1,s \
1bej9aqsf3ol 6hyjjlxvlzes @3a,g @i1,d 15teffpc8hkd 1 7ian2fgb8e36 1 1rai65s6tsbk 2 wtyjc6o1uqd9 12 kqd23t4u5bof n dp4au1xqbdrd 18 @4,2 2s8arpo45fp4 5 \
beljkwmam9g9 7l 526yo6xo6np1 3e 7i99w937jkug s -hjmaksrc6gsh fr dfwmbnlcax9 7i99w937jkuf 1 1 1bj0j14qc0la 6hr8swoyquhv @3a,g @1n,b 25qngf25du5rk6r @er,1 \
167h2ox5j5bj 1 7i8gb6b9yh6m 1 1r156aj8d9jq 2 wyu2ml6an5jw 13 kr2x787t4tmq m dw9hzcvv5uyu 18 @4,2 2s4tunhrgr1l 4 bk4aihjzto8h 75 4zrxyk78skmo 34 \
7i6vaovu94ok o -hjmaheko3zgk eo dkuyoc6l6px 7i6vaovu94oj 1 1 1avg15blb11j 6itg81uv9qed @9u,g @ge,b 12be1jiac33k7lf @9u,1 167h2pyosw3g 1 7i8gb65ewk8z 1 \
1r1569u3ivqx 1 wyu2mybk3guy k kr2x7a5amre9 j dw9hzw2rkjxa y @4,2 2s4tun8g6h78 4 bk4ahv1wvrq2 67 4zrxytx82p4s 2p 7i6vap9gvokw m -hjmaj3ywydrm co \
dkuynk99hee 7i6vap9gvokv 1 1 1b07as8oao1j 6ilrzbfm9ig1 @9u,g @1n,b 2g3ynfpwrp8z1r @87,1 16lb9v4co32n 1 7i6a4u0jxwos 1 1qrtcx6dwk9r 2 x3qfuxttijnf 13 \
krsq4tltf8in m e3e1sw98ibno 19 @4,2 2s1dgn6yca6l 4 bplywxqv6a93 73 4xfnhzoz8zey 30 7i4h0gerhsg7 o -hjmahep74iil ef dpqw5kbi8he 7i4h0gerhsg6 1 1 \
1aljbgjg46ow 6j9dbpvihze5 @3a,g @i1,b 7k6xdyhvli4o5d o8kbh5w59c1sldo36kg 16lb9v4dlcbl 1 7i6a4u0jsny3 1 1qrtcx6d9zx8 2 x3qfuxu5ey0r 13 krsq4tlv5oyo m \
e3e1sw9pra13 18 @4,2 2s1dgn6y3xe5 4 bplywxqb717t 72 4xfnhzp7noi8 30 7i4h0gertzk8 o -hjmaheqp8lgk ee dpqw5kathjq 7i4h0gertzk7 1 1 1aqdx2eajc7l \
6j1l6uqiizel @3a,g @1n,b u80awilkrz8pxf @d4,1 @6k,s 1b4v529tcxmc 6ie8l308o6l8 @9u,g @6k,d 160gto12w7gb 1 7i9jm6fxlltj 1 1r5tiwj4hl16 1 wwe7927qa8pk k \
kqpzx935np4h j dsozghkx95aj y @4,2 2s6k8smn2gdb 3 bhd1ymfvpg04 68 50z3pcqjidq5 2r 7i82k20d3tw0 k -hjmaj4667iy6 cn die3ivoj4id 7i82k20d3tvz 1 1 \
1be8b82sqkx1 6hz1ctrv7vqf @9u,g @1n,b 5i4pf6caxc902h @rv,1 167h2pzehn12 1 7i8gb65aw4ky 1 1r1569tmbnbk 2 wyu2mykjz4jk 13 kr2x7a6m6o7o n dw9hzwfwe3j2 19 \
@4,2 2s4tun89t0us 4 bk4ahumihz82 7h 4zrxyu3vl2n2 39 7i6vap9q7g10 p -hjmaj54xjolx fa dkuynjq5hfz 7i6vap9q7g0z 1 1 1b9fm1xbzc7u 6i6tzhtastt4 @1n,g \
600uwjl5dz08 -600pwi7lt566 1 1 4mwtv47sr8l7 -2kut944d1qok 1 1 3opkwgkrjfup cpb9ji77h5o 1 3fdg4xgbuiemjt @bh,1 16lb9v4fmi9n 1 7i6a4u0jh4pq 1 1qrtcx6bwcra \
1 x3qfuxuvlf8o k krsq4tlyz3jf j e3e1swarpdn4 y @4,2 2s1dgn6xljnl 3 bplywxp38oln 63 4xfnhzpq5m3b 2l 7i4h0gesktlv k -hjmaheu0ades c7 dpqw5k9b1ho \
7i4h0gesktlu 1 1 1av51k3cx2cv 6itxx8xmpqo5 @4x,g @6k,b f36050z6vskyd7 @19w,1 16ef7qwoo7ij 1 7i7d5e5apzos 1 1qwh49y7kyom 1 x1a5i5o6lbo7 k krftxtupi8u5 j \
dztup5oa8c8k z @4,2 2s33l9fmqwe3 3 bmv9eof0e71z 65 4ylgs7p42wy6 2n 7i5o469jbabp j -hjmaj48dl4h5 cd dnb82uc7ul0 7i5o469jbabo 1 1 1b4mfdlavsnh 6iemowh1va3x \
@3a,g @1n,b bhvysrcncs9a13 @102,1 16lb9w6b5opm 1 7i6a4tukipps 1 1qrtcwgmq35k 2 x3qfvberyl1k 13 krsq4vl3pajn m e3e1tfxyui7q 18 @4,2 2s1dgmxf15iu 4 \
bplywaxxyvs5 72 4xfni9agq340 2z 7i4h0gsooddc o -hjmaj4gnlw80 eb dpqw4s2mrh4 7i4h0gsooddb 1 1 1azsr1x0ao2o 6imfh1eyt31y @1n,g 5x6jo0piuhim -5ufgoghmta48 1 \
1 4lt0490xr1yq -2hkux8jjvrcw 1 1 3o6kyr1flmrq ecxa379z1zt 1 ggr650wo28n5 y31kn0etw92iu2chz4 @2d8,s 1cy3olrzxs0u 6fest5q923i5 1 3 1 1xpm3z9t1wij \
5aezeaewkg6l 1 1 2f1wm1rhbzwk 43stsqnzomqk 1 1 2igxzspwwgyi 3unkm6cnxau5 @d,3 @2d8,d @1tk,s 1d1zd2gqdm65 6f8anw38d2wq 1 3 1 1w0948g3nwi2 5e81j36h08iw 1 1 \
2e6s8bsv90f5 462tx1e0jdcc 1 1 2i0iswprl5tb 3vvz2wgepnty @1n,e @1tk,2 146lthbkc3jk 1 7ijjzb89hq7b 1 1sca102kgjxd 1 waomh6eokqwh j knh054nv6tq7 j \
cwbsb60pakv6 w @4,2 2smbs0rvncjw 3 as6vryu9sfr0 6l 5cpk72busqar 3b 7iizggb9yapm k -hjmahdkif7kd dv cvdihyq1rdl 7iizggb9yapl 1 1 1cov1mff7mk3 6fu8kb0znd2p \
@3a,g @1rx,b 4l36v3ici643qxt @bh,1 146ltigfqpia 1 7ijjzb26y22o 1 1sca0zd1icgg 2 waomhj7yl8yv 11 knh056m0j4rx m cwbsbph0kga0 15 @4,2 2smbs0idvfwf 4 \
as6vraljkgkx 7m 5cpk7ed3rof5 3u 7iizggpbz90q p -hjmajahcy0kz gb cvdih4clcd3 7iizggpbz90p 1 1 1cstorxi9o8v 6fnmk9xn7sqf @3a,g @1n,b yshyni6nqw3s9 \
je1us4ppt2fu2pc2jnk @6k,s 1d5s2twvvsp9 6f1x1h658ck6 1 3 1 1u9u6vletev1 5i0peocso23c 1 1 2dbjk5helbyj 48cm1xs547ie 1 1 2hk30mde0zjz 3x4a619kx7vf @6k,g \
13r8myrkk1zi 1 7iltp540av6h 1 1slsyy4ek9mo 1 w5x6nvpfi0k2 i kmqua3vo1ft8 i cp2e0yg9248j v @4,2 2spvdfcr2tct 4 ami0ws574ewg 6c 5fkrrtoxw1ix 39 \
7ilfnaefn3bt m -hjmahdjitcfl dm cq1uqzihkza 7ilfnaefn3bs 1 1 1d9hviv8xkxd 6evnw7jb08us 1 3 1 1si9xkhyym2c 5lsz6g852ndh 1 1 2cg6d73ftrrt 4am6agn5sin3 1 1 \
2h3mlo1ep487 3ychwuta90h0 @1n,e 9a8621iz3opnue9 @26o,t 1cwpbuucrlbk 6fh53txrl9fc @3a,g @1yh,d 146ltibdothy 1 7ijjzb2xzi01 1 1sca0zg77i6d 1 waomhhmvz9nk j \
knh056dc2u25 j cwbsbn2d96zi w @4,2 2smbs0jk5rkn 3 as6vrdliuie6 6l 5cpk7cvi053r 3b 7iizggnldbna k -hjmaj1yetwdb dv cvdih83vs3o 7iizggnldbn9 1 1 \
1d0i0j5uusoy 6fas59bpwmge @3a,g @1n,b b6z53gi9pfbfp @lb,1 14lp2elvw8xu 1 7ihav1xnd6jy 1 1s2sa0wh87w6 2 wfgvip87vsea 12 ko73v03wlymu n d3k7cwa5av4m 17 \
@4,2 2sisq0b5w4ui 4 axuekeqa6rj9 7v 59xz5v5ura5c 3u",
  "7igjl6zv04t8 o -hjmaj4628md8 gl d0mbp4ayqbn 7igjl6zv04t7 1 1 1cfkmyuuekcs 6g9on2l5y4yr @9u,g @1rx,b j3xzitk4t5xt9 @i1,1 14lp2dkkn7c4 1 7ihav23907ft 1 \
1s2sa1k4dp0r 1 wfgvid9g65ig k ko73uyaurc2t i d3k7ce9kywqf w @4,2 2sisq0jy7tft 3 axuel0wq5gfu 66 59xz5kgs35hl 30 7igjl6mvr392 j -hjmahdob64he cx \
d0mbpw1eyay 7igjl6mvr391 1 1 1cjm9tnyeiph 6g2ysjxsyoyl @9u,g @1n,b 2ltpcnu6h3v8v9 7r7xwuooq0z4tvqff28 150ipo6zohfu 1 7if2c8h71wkz 1 1rtbpxdpzox5 1 \
wk9xxh7f483j k kox5fkr30ujb j darptyqeb814 x @4,2 2sfa7bk9at3h 3 b3gnfyx6grc6 6f 579t48hoz4ul 32 7ie41ggs7d1c k -hjmaml42l9v4 dc d5sdv15zp88 7ie41ggs7d1b \
1 1 1c68fo2pgti1 6gp51diprl9v @3a,g @1rx,b 1cez1gx9o745ufb @19w,1 150ipm5cdjj6 1 7if2c8sd6d7p 1 1rtbpyp20mqm 2 wk9xwt1w3s3h 12 kox5fh4oy5du n darpsynrog1a \
17 @4,2 2sfa7c1u4ay4 4 b3gnh6sjcrvk 7s 579t3nx9u51r 3o 7ie41fqvmxzw o -hjmaj6jm51s7 g7 d5sdwjx6kif 7ie41fqvmxzv 1 1 1cad39q7z5w5 6gibcn56rm8m @3a,g @1n,b \
19girnzqoc71cd @4x,1 @2qc,s 1cnkv7fnzgti 6fwdicqdu9am @9u,g @2qc,d @1n,s 1crggtgf5b4c 6fpwqqzbwmsp @9u,g @1n,d 14t52h14fduo 1 7ig6izbeaw15 1 1ry1unmqkmm9 \
2 whvb0zh46m34 11 kok4wv70md0q m d762haqqtnbz 16 @4,2 2sh1e9l0b0zc 4 b0nonacvpgzb 7h 58lh76aukefd 3l 7ifbrvbn0fw8 p -hjmahdtxbwen fr d37ozk73572 \
7ifbrvbn0fw7 1 1 1cizzgujcc69 6g3zu5fz05ht @3a,g @4x,b 14dsa8t0chgx8qx @bh,1 150ipk1z4djr 1 7if2c93sp353 1 1rtbq01huylz 2 wk9xw4c1nxty 12 kox5fdf96w98 m \
darprxqso1b5 16 @4,2 2sfa7cjtq43w 4 b3gnifosrero 7g 579t32vjvmkz 3i 7ie41f0da2ka p -hjmafp421zjo fj d5sdy3yfk1s 7ie41f0da2k9 1 1 1ceenyr9qlwh 6gbm8yj0rde6 \
@1n,g 69itincexjvq -6h03tsmk9ula 1 1 4qawtqggdtko -2usxtph4w5fj 1 1 3qb4ch724u8r 7oo8q2qx05y 1 4gs1egerzqowjn3 @i1,1 14t52k24unkv 1 7ig6iyuy4k32 1 \
1ry1ulp61xu0 2 whvb1ytvknas 11 kok4x0ijo7wf m d762irr83n3e 16 @4,2 2sh1e8v5v5dk 4 b0nolhhn83dd 7i 58lh81564947 3l 7ifbrwdrs73b o -hjmamftp4eoc fq \
d37oxb5oww4 7ifbrwdrs73a 1 1 1cmx1wwccd1s 6fxh64sh2uav @4x,g @3a,b 2kbmnzhmqveo5up @3a,1 150ipn3jzqdp 1 7if2c8n6dkyy 1 1rtbpy32fxa0 1 wk9xx49td6bs k \
kox5fit9hxlq j darptff0uxe5 x @4,2 2sfa7bto5k9h 3 b3gngmevhqah 6f 579t3xh80d1t 31 7ie41g2wuf18 k -hjmakrhcdk3b d9 d5sdvuhi0v0 7ie41g2wuf17 1 1 \
1cid7hsd5k66 6g51olepnw4w @1n,g @3a,b bo1pbvs0vljn4x @1d6,1 13r8mzqxxc5a 1 7iltp4yt801m 1 1slsyximyqas 2 w5x6o6jjuylr 11 kmqua5jetgxq n cp2e1f1nqc6a 15 \
@4,2 2spvdf4nfbuw 4 ami0w77koc8f 84 5fkrs4e9zxn7 46 7ilfnaqggr9r p -hjmaj1li6lb3 ha cq1uq98f650 7ilfnaqggr9q 1 1 1dd4sqmn039y 6epj6eltmfcg 1 3 1 \
1qpgid76rnkw 5pkuzqd1o42f 1 1 2bkoeubt2idt 4cvipl94tbd1 1 1 2gn5irnfj341 3zkmcmhgvmo3 @lb,e k6mx95zjkd4br @3a,1 @ti,s 1dgow13mebim 6ejiuen2do5d 1 3 1 \
1ov9koqmio3f 5tcczro126j9 1 1 2ap1g5iejdsf 4f4ne9eclnh3 1 1 2g6nqmp6ccrg 40snil1bzfop @ti,g @lb,s 1d47sfedlh4u 6f4jmv8svm1n @3a,g @lb,d @3a0,s \
1d7up4mjam49 6eyfizophing @3a,g @3a0,d 13r8mzrqfabn 1 7iltp4yp19sa 1 1slsyxi5fdyq 1 w5x6o6sa6ghf j kmqua5kqycgl j cp2e1ff1273a w @4,2 2spvdf4gwcge 3 \
ami0w6qphf9p 6p 5fkrs4mwgnds 3g 7ilfnaqq5hdd k -hjmaj2xw32z3 e5 cq1uq8n8xdn 7ilfnaqq5hdc 1 1 1dk66wu5fy9g 6edmukq54269 1 3 @3ex,e @4x,b 1k80asjo8mr4pz \
@ws,1 @2v9,s 1dnkqv355ywy 6e7v5ardr5q0 1 3 1 1l26ibng3zee 60u84qc4wrct 1 1 28xbgb8u7r75 4jm9vs4dqeu5 1 1 2f9lxept0rg0 438g5ypi8mfj @1n,e @2v9,2 @2tm,s \
1dbes6ix1ywk 6esfrzh02bea @3a,g @2tm,d 146lthblmpz8 1 7ijjzb89aswn 1 1sca102jnfof 2 waomh6f36xej 11 knh054nxeudz m cwbsb61bhfem 15 @4,2 2smbs0rvciot 4 \
as6vryti4wx3 7n 5cpk72c8ixs4 3u 7iizggbaebxq o -hjmahdmp149e gb cvdihyp342j 7iizggbaebxp 1 1 1dew33fppa3e 6emkc88lrv5x @3a,g @1n,b 2agmsdhb5ygnygt @ge,1 \
@2n2,s 1cv94bhialzr 6fjkg1k51trr @9u,g @2n2,d 14lp2i1edx2f 1 7ihav1f3w13r 1 1s2s9yq7pf3h 2 wfgvjsu67qih 11 ko73v638pkor n d3k7ejx209py 16 @4,2 \
2sispzi2s3zg 4 axueidb8lxwk 7w 59xz6ukjlv5a 3u 7igjl86tpwvj o -hjmaov1ali2c gk d0mbmkhuj4w 7igjl86tpwvi 1 1 1cyyvbsx7h2a 6fdckk6ubnb5 @9u,g @1n,b \
4dtvubirk3aaov3 @bh,1 14t52i1fgixo 1 7ig6iz5x2t2b 1 1ry1umzkfw70 2 whvb1b90cup2 12 kok4wwyt0sgj m d762hsed5kmx 16 @4,2 2sh1e9cef7fe 4 b0nomor4nise 7i \
58lh7gkn42bk 3m 7ifbrvoc7pvj o -hjmaj2fzw3kl fu d37oyt7g3mc 7ifbrvoc7pvi 1 1 1cqr5klzpk1v 6fr2zdcti1rp @3a,g @jo,b y5doyyhaja7 3vlyyfccd0hkexv7pj4 @2n2,s \
1cm8rjv5z45c 6fylludyxkpq @1n,g @jo,b @2n2,2 @3a,s 1cuic2vof6m7 6fkt86q7i2c1 @4x,g @3a,d @my,s 1cq1dsif1x4s 6fs9z0x62nol @1n,g @my,d 14lp2fvrod3p 1 \
7ihav1qreu9n 1 1s2sa03ekqlw 1 wfgvj3xxjkd8 j ko73v2bwcvmr j d3k7difohg8n x @4,2 2sisq00cwtt6 3 axuejngg1zub 6i 59xz68bdj3o2 36 7igjl7ftks6i k \
-hjmal90k28wa dk d0mbo676irv 7igjl7ftks6h 1 1 1d2lrf9536f1 6f792nfgxs32 @d4,g @87,b 1bkl233n3jz7dip @lb,1 @353,s 1d65u5atu7x1 6f19wonjo01k @d4,g @353,d \
@v5,s 1ctr3trt0aty 6fm2qhatk95r @3a,g @6k,b @v5,2 150ipn3k6e1o 1 7if2c8n6ckmc 1 1rtbpy32bn8p 1 wk9xx49vjrz8 j kox5fit9tpxc j darptff44bfs x @4,2 \
2sfa7bto3z24 4 b3gngmeriyox 6g 579t3xh9vaju 31 7ie41g2wwrby n -hjmakrhngf9g df d5sdvuhd2og 7ie41g2wwrbx 1 1 1cxdz89pzmfo 6ffzukn25l8s @3a,g @1n,b \
io642baqm23qbh @er,1 157u13n3bq5d 1 7idyauejobqr 1 1rolw0fciwg6 2 wmos5ei8vteb 12 kpa5elpjto49 n ded5kx7rn2cz 17 @4,2 2sdj58fgk31y 4 b69bdmmehy0s 7q \
55yxzirqdd58 3l 7icwduiz9tj3 o -hjmahe2esst7 g0 d8cexyd3xny 7icwduiz9tj2 1 1 1c1jngs3nunf 6gwvctuqzliv 1 3 @16m,e @28b,b 8u3ug85i5plzzut @ol,1 @29y,s \
1bwueq48wyfq 6h4lr4yjcqku @1n,g 665xjk1xo8ph -6bb0ras4csiw 1 1 4p5rlw1uzqyc -2rguauy54p81 1 1 3pruij8d949j 9d6wzmwh1u7 @29y,3 157u14nqtekl 1 7idyau8yj7ta \
1 1rolvzrmilvg 2 wmos5qnto4tf 12 kpa5enixrlux m ded5lfapn93l 17 @4,2 2sdj586niw3n 4 b69bd0rjvnfq 7e 55yxzsvi7yar 3g 7icwduvxxe2r o -hjmaj2vo6efl fh \
d8cex73zd7g 7icwduvxxe2q 1 1 1c5ptu9qdecg 6gpzr3a2gd0o 1 3 @189,e @3a,b kldldn4ol8yg3 @1wu,1 @2js,s 1c12458lbjju 6gxo8gm91lw9 @1n,g @3a,b @2js,2 \
15m9urdq99wk 1 7ibqny34hnpm 1 1rf743d5blsm 2 wrj2uz59pxtf 12 kq03qv5jwucs n dljftvxfga64 18 @4,2 2sa1ff5uh3bd 4 bbtr69dby4zh 7m 53fjjw83rnjf 3g \
7iahb9zf529s p -hjmaksfkq78l fp ddeiqojiovh 7iahb9zf529r 1 1 1bs4pbfkwj53 6hcc8ahc7j6w @4x,g @2bl,b aoti2g4tulhzo4x @2ww,t 1bnej405z9lc 6hk2sa2h086h @1n,g \
630ck5rjhf0k -65n8cx1ootca 1 1 4o12tv56yxwe -2o5gwvitzm5d 1 1 3p8o24vwkqs7 b1ej7442pn8 @2ev,3 15m9usf7eabi 1 7ibqnxxcs3jv 1 1rf742ojzs32 2 wrj2vbun4j1b 13 \
kq03qx1f3m8a n dljfueollby6 18 @4,2 2sa1fewq22my 4 bbtr5mz33hg0 7m 53fjk6aqj7hu 3g 7iahbactf1d1 o -hjmami8u6rwh fp ddeipwo4a0j 7iahbactf1d0 1 1 \
1bwdy24c7d8g 6h5csqsp15rd @4x,g @3a,b 49o7vrsavzc9lqr @6k,1 15tefeo4oc6g 1 7ian2fm2h0mn 1 1rai66grvbsp 2 wtyjbtwxvzvf 13 kqd23r8yakos n dp4atj6jhefq 18 \
@4,2 2s8arpx8c9yu 4 beljlivnxf8v 7l 526ynx22zbqk 3e 7i99w8pu60h5 p -hjmaj3k5y24l fk dfwmcf9qa6i 7i99w8pu60h4 1 1 1brpbgc8f5l1 6hd1fxgf2c2u @1n,g @3a,b \
g2o511j9qqdzv @ge,1 157u13n13uhj 1 7idyauek0i3t 1 1rolw0fdylng 1 wmos5ehie67u j kpa5elpfv600 j ded5kx6o8exz x @4,2 2sdj58fh39zk 4 b69bdmnq4sba 6e \
55yxzir4cket 2z 7icwduiyhkil n -hjmahdyq9l1q da d8cexyerbwl 7icwduiyhkik 1 1 1c9swkwknehi 6gj8qrm2c6ly 1 3 @1bj,e @9u,b jwybesdqadfzst @1n,1 15f32ed62iib \
1 7icueqx8frxf 1 1rjwcpnghnc2 1 wp3tsti5uv3u j kpn4ufw009b7 j dhye634qmfo0 x @4,2 2sbs7xe5aajb 4 b91oiqtctoky 6c 54ov2jlss44q 2x 7ibot4xtzobd m \
-hjmaj4vg4nxa d6 davseu6mc0j 7ibot4xtzobc 1 1 1c56p6z1kn8r 6gqvbkbp72ov @1n,g @9u,b 3so7n15weq4lyl @i1,1 157u13n214og 1 7idyauejvfgd 1 1rolw0fdd25f 2 \
wmos5ehtfiv5 12 kpa5elphijjp m ded5kx74niov 16 @4,2 2sdj58fgva3k 4 b69bdmn6a9pe 7d 55yxzirdiwde 3g 7icwduiytc9r o -hjmahe09hl94 ff d8cexye2kz3 \
7icwduiytc9q 1 1 1cdsxfzrc520 6gcma4ga0209 1 3 @1bj,e @3a,b 13sw8wpr9fx0unr @bh,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkRectangles StaircaseData.rectangleRowsPart04.toList actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block004
