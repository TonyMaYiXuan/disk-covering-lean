module

public import DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck
meta import DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck

@[expose] public section

namespace DiskCovering.N25.B15.PhaseArea.Block009

abbrev Row := PhaseArea.Entry
abbrev accept : Row → Bool := PhaseArea.accepted PhaseArea.arcs
abbrev blockSize : Nat := 23

private def shapesPayload : CompactData.Payload := ⟨3135,
    "n 1 1 2 2 2 @4,4 l 0 1 f 3 0 f 1 g 2 0 1 2 g 3 @8,3 h 2 1 h 4 i 2 2 i 6 j 2 3 j 8 k 2 4 8 9 k 3 5 k 9 l 2 5 l b m 2 6 m d n 2 7 n 0 f 2 8 f g o 5 \
      0 1 9 f m n 5 0 7 8 f m @e,3 7 9 g h o 5 1 2 9 h i o 5 2 3 9 i j k 5 3 4 5 i k o 5 3 5 9 k l o 5 5 6 9 l m o 5 6 7 9 @3p,5 2 1 1 3 m @3p,z k a l \
      2 5 a b l 3 6 @3p,5 b c m 3 7 m c @3u,a h 5 0 1 2 f h o 5 0 2 9 f n @7,3 8 @3n,a o 5 3 4 9 j k l 5 4 5 6 j l o 5 4 @3n,9 m n o 5 7 8 @3u,35 o 5 \
      4 @7h,4 m 5 5 6 7 k m o 5 5 @3u,2e n 5 0 1 8 @b4,7 g n @7,3 @7o,19 2 @2,6 @3u,c g 3 h 2 1 3 4 h 3 2 @3u,a 6 7 j 3 4 j 7 @3z,4 @f7,4 9 a @3z,4 a \
      @fc,4 @bi,21 @3u,33 @bi,r @3u,24 @bi,3u @qu,s j 5 2 3 4 h j o 5 2 @7v,b @qu,d @3u,2a @bb,6 g h i 5 1 2 3 g i o 5 1 @bi,36 @3u,e @7h,z n 5 6 7 8 \
      l n o 5 6 @3u,8 2 @qu,d @3u,z @yi,2c @3u,33 @bi,w @3u,1z @j6,1v @3u,2r @1du,y @3u,2a @n0,1p @3u,2d @n0,1i @1p7,d @3u,14 @1p7,c @mv,1w @3p,2s \
      @b8,u @1wl,g @3p,k @1wl,w @7e,1t @3p,2v @7e,2q @tz,1t @3p,2o @tu,11 @3p,22 @tp,1j"⟩

private def pricesPayload : CompactData.Payload := ⟨5081,
    "47relxc cj4997q 6mlsu73 5ade3bz 6w8zmwc 3oiayak 6q0293m 4kiec3s 5sxvlo6 amb5zsv 69lmbau 7uagx5e 3lvarf9 6g5uuk8 4mp564l 4smpsa0 a0alh6t 5ai4v10 \
      b2trewy 3ofwu5w 5br5mja 4khnfld 67x29s0 8048bct 69ma0ji bexi3lj 3lr3tgn 4y0l0dm 4mp2bgt 6e2ko6i -5oukqi -1he2w8l 945etp -nayhkw -aj71r5 6mt4a2 \
      -1felba 5963ew -oiccx5 -np0hs5 -129eycw -42fmoy anu7mg 1bwci8 30hxzd 5btrzne aj9yqtb cdmgtzh 1zk3vx8 4m8feqf 2c2qz0a 1wcinfl 24cm2e4 p59bxc \
      uq2x6t baxxvy a4aev8 a6jf48 adhuv4 db4hbu 34ahht 42s5uo 401qpc pbr6gi 80he003 7pw69vp cciu2b 3rhi3q0 bw7f6u 60g3f3t eft1laj e10pcfu 2in35fy \
      5vhiivo 2g29dvf 7lcgjnc 7ly4n6k 25j91ed 3buf4wq xzsci8 xx3jms 263anwt 39naib8 1z61swq yf5u27 vdas3r ktlrvi 3npretv 3w0rpsx 5su22ol 12dku8d \
      1ouhpee 1l8k0tr 7vzeva2 ace17ry 6ikonyj 3ap2z9a 2q1ml35 22ropjt 6bzl7up fazo8p8 ec7gpk1 2ozmigz 63lo4km 2iv79tg 6ubr9tz 6ts62dz 166dkaz 35bciwk \
      jehfbe jg13fg 16t0die 1fog6ex l47z67 j4wb5q 9funkw 7thyry 7s13s3 dfqiec fyfjx9 2t85dl 5rnb5d 3c7e1i gf1vxq gr8knk 1rvb71 7vdwm8 umffn u05q6 \
      dydumz4 dsk7rnj 9qey88s 54vjnmt 3ky9om0 3mgpj0b tsqv6y 1i75zd6 1yst99d afljfs oserp8 dmn7u0 3ceo1qk 1kyw9g8 3guaypx mp3n6n nj6yja 1dql0s5 jr4kod \
      1xdvhy jcf85s xep3w wptug 9bbi1f cxujntv d8u0qvs 8gkquk0 4y3h0p4 38fvshu 35rb579 iudu0d 14iv8pt 18f76mc 7cvb6p hce7ld 82cj75 1gaz87a q5485c \
      1k7dfo0 a5kmm8 awtvsh ltyxx9 27wvhf 8jmihw 1zpml7 1x8fdw 3bw6bj 3dxhpx 4xq2p9 1pcn58 2gt5au 1ykizp 20lgxn 3w30jo 3vlshk 4aejs7 1vng6i 2bignc \
      3hyld2 2eqcqc 2ehwzr 6spmqk 2czeae 4d8dhw 1qncv0 21sy0x 2sjygv 37i6vv 6wmdt2 2fs063 2qpv11 36hpbf 7712et 16hu42f 7t669s p679qj 7yrv56 3ody7z \
      4pa82i 5bl5q1 bqxzza 14b3lu0 bmw4lh wuf5ps 3zu8mo 3wxu2m 4wg6q9 0 pdyur46 llo0ck2 f393p6u bng3tur k4w0ihp df7u4v0 k3r3sso a71x6wu i6332xd \
      dllw2m0 anrpxpx tzrcje4 c3iyc5k 3y7z2vx 3xgv1e7 h44kimj mecbogc bn8sxqk i5e3o66 df72fn9 o5cupek a6exq59 eikxteo dndbd03 jazze1m ckpclm6 uxaw9jn \
      3wlfkk1 3z0qe36 dcancyn -3cyye7y -2km37bo -lha1hz -15tviob -zsrvfz -2v0yrg0 -1uo9vbe -1j6vkn -1ald0ov -uo0ocu -15uqxht -5zah188 1krpdmk u8o4ca \
      zl0vra 2kccaxj 5nmv0jq 5y96mds 10ur27t 2diciod 12ry0sz aizpr3z aiajq95 lztzl 5962d2f az8cu azynf 6tsljv 63ly3d 4wazi9 2c47yv 1oc3r7 1vj3ad kbp5b \
      jqfitul jpp2ew3 a5w5h 9uw2c2x a5iiy iuj30dw nhvvw02 evk0nme 7qmhj57 63wy5qb 4welv7z h3mn6oj vd1b8if rozk5o9 71irnbk bekgcd4 67vbub9 i17xu0n \
      i2zbznn 2pfoxrp 8ee0cbs 19dsc81 199d8mm 2tiwxjg 3fnhpw6 1wpxesd 16pqpie swv1i0 nqlqqi gsavtph mvy6pq6 rnfbojf 5pfr7tx 9eeiqdv 6w6x6ol 6h3oy93 \
      824ufpd 45fgug0 2sji5gi 1sg9ry0 1fs6973 8fxiq7 5ax3ba 9in8f6 1xa9zb 263zsp 3gcii9 2f1tmgm v8xa09j v5jkulh 15yq8ax f0nxvdd 15u6sl0 rkqcie2 \
      scmayq2 ak239h8 brbvfat 4i2fx2y 4dn0q92 bz1ry7 4rt5p0 cn4pnw 1xzz2z 21wrbb 55fi7h g8scerp i2ycehv gjivo9w 5rveo54 5vot30d 5a66ooh 7iap498 \
      c4cdjwa cp5s1p3 2tcbt3f 4reie4c 2y6dnuh 7o0xsl5 90wqs2d akn49hs 2jd77z7 3hzu0z5 2z1emfp 1n86bfq 17hbtii 1q2fiw5 fmn3sf gdmiab mb56y4 f33efp \
      4wzb1n em15ul 254to6 22pl39 6d9foq wbdhjg5 xm3a2un ru4wkjv bl1qotj 9z8wlk0 9ldmcyd 8hzi78 9nfnzt cuf2et 2n9uxq 3zzc77 3isyum 3te972f 61mcrto \
      77du54w 1cnyp4m 2jvgn32 1m06iyw 4ubw3n 8j3kx1 31j2t2 315rxl 2a7d51 2a1qxd 7140np 7nh9gz 3hr3d4 1he97a 19q093 2d3kbr 3q1gcg5 1pgorz 1jhifc 6wdos6 \
      u7msiy 36gf9u 26szrh 36r8kw 4onflp 130ovrs 2x4o3c 1lb0r7 1eqbm7 2nl1yf 2wq4mz 3gxvw9 1u2lei 2b0jp4 3lt50hg 101mewm nz17hw dufx17 4tajlgl 2rjvfvx \
      39oudm 4wx2zm 1vipml1 3gsnavw 20ek5rq 37r4yq1 5i8ihe 3zw7j5 2go3sum 0 htc5ki2 bqa1lst 8nirs2p 6jr3q6n d3fgm2a 6k6qycz ahqqxt3 6k4pr63 bk03q6b \
      6jturdt ctwmz7u 9woh9hd 7szt0qy 3f1dvcd 3etf43v @4,1 @6,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @m,1 bqa1lsu @q,1 @d,1 @f,1 7szt0qx -213gznp \
      -1c9uzbd 3x1tkr -qlonsi -g9zkxq -qpmiys @1,1 @3,1 @5,1 @7,1 @9,1 -213gzno zb04k zqd31b @2,1 1lp30ro 5blc7ua 5lv94l5 oi2n9a 2dq6fcj ptdoy6 \
      1ya1wwt 1ycxaj7 hzg6f z19hwz 8yrfa 8ye91 6exasl 5gd97u 4agdhl 25y54j 1g4w9t 1pb6we g6a3m bb72jlb bb9ku95 82ydi 5ni4cr7 83061 ekntbwm ig7oab3 \
      cl87hen 5w7x64u 53bqer5 40t4hu2 amng0og ebw8tsn @2,1 4a2wt3y @1,1 36a9ls8 @a,1 ig7oab4 @e,1 53bqer6 @d,1 @c,1 @m,1 @o,1 @q,1 @n,1 @p,1 @o,1 @z,1 \
      @11,1 @10,2 @z,1 @11,1 hzg6f @1c,1 @1e,1 8yrfa @1d,1 8ye91 @1n,1 @1p,1 @1o,2 @1n,1 @1p,1 7zn542z kp7zuxd jr77wyf 3ewnfgf 8fw06qa 39anhs5 @4,1 \
      @6,1 @8,1 @5,1 @7,1 @6,1 87ow72 47jc1w 94zgre 1lq5r2 1s85h0 3hbnqw becxjae cyzgsi9 c3nungd 41y5j2h 4ay4r9t 3s5qhet 1uaxoc1 3fu97vj 3qy35e6 \
      p9a474 1fen62k rittlu 1by82zl 1gy6ke5 1vfyefn f2ycjl l7o6a2 j7kph0 68z3a3t @1,1 8ew3t8i 1v8aa3x 2iiipvy @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 @y,1 @10,1 \
      @12,1 @z,1 @11,1 @10,1 @z,1 becxjad @10,1 41y5j2g 3s5qhes @11,1 @10,6 44ykea 6qtfs5 2cn1kq 29so96 2nrb71 @1,1 @3,1 @5,1 @7,1 @9,1 1pbw6n 251pdy \
      qe37pl @2,1 @4,1 3vsy4z 74fnj6 2sc3tp 22o3rf @1,1 @3,1 @5,1 @7,1 2byqxl 1t587h 5oay43 34y4eg @2,1 @4,1 @6,1 2t3ufpm m1ntrs 66sry6 m1ntrt @4,1 \
      obu6ts 2m28t0 67hfqm z81lfw 10m8l3a @1,1 z81lfv @5,1 @7,1 @9,1 0 wjzdd2m ghsu8f1 ycxgxoa lcm17bt padhkw4 jnqs9ss rsa157t fy29gt0 p3dbqds js8uvku \
      dmosczc 15a4yu3c l28vo5l 6hl4ccj 6daf4ah t5ww3tn lgrqgwu l8iu5ek px5rdhp jna4gcs umcnqam fwv513q l4w1nha jy3p4bk tp9fknq fsb9vrb 17cclmfs \
      6cyna9w 6gi3xqj ib42bqw -4mjk5m3 -397x0z2 -2769be8 -22e9wbb -1f81ngu -3gipr0a -2yhgbxd -wcg8m1 -24iflkc -1dydu1f -16mo8i0 -8jkrk70 2653l95 \
      hfjme5 26iggvw 3g3ww8 4lmef7 3s4r76 1c9m4l 1gxy8h 13o7y5 28c63a q506p4 poguyt 12uo2x cf2t21 12637r nkvzxoj l9jadmo stanhne 6t2hkb1 8bglkve \
      982euk1 f6g1dzh oj800y0 lht9om2 6315hmv 8m61irz 5bwdmsj ff90eud okhx8ko hus7rhn 6jts2t7 7l0606h 4rdpgcj lp4kgcy 11m7zng3 vhonrqg 8zl5obm d1myalv \
      7iw2qha nlfrxcp nop7ryu 3rbodyb ay6z12k 1qsrq2k 1qk4cqs 41pwhi3 4n6p490 2x5x1vn 1m9u1w2 161zjtn 10nlce1 rca6jf7 xwxik7z 12owt57t 99zobpx d4nciwe \
      al1bx6d 6gq7940 7i4gcxl 448q9r4 2ojx4ti 1pi31rw 1gzkeqx 2wp93k 25bv9j 2z999n rzk4t so5id 12thv5 305su3n 17lberme 17r2awa9 1g6ptz5 l3y9aeg \
      1gdliju wm3et4p wpqpe70 1xv3st gbh0ymq yygpx yukfd 3zhamb 8frye6 9mk09v 1iwnne 3ombmp 1qn0om fl7r2e jci1pm kt99ok 5eriqc 780tet 5tilre 13ncap7d \
      16c6dlcx 14avh10y dq61n1s dybcmy6 d2eglth hcbnzt7 hybwiz0 n3a9cxm 5bz3jie 73m3ldq 6uws5r4 2ju14za 237u50u 2lgomj3 qijeoa qzh1sz wy30wu h3h94z \
      96sqcp go3v1z 3nntcl 3kdfob 6mula6 164nd4dp 18rklaoq 144wxf1f eugsxr3 e56r50t db721ii juv0lf oc7gnl u15vqm 6iecb2 9ui878 8186ei 2hpmikm 25i566j \
      2wpahpw pkj280 tucjxp yjkl1h 21u6vd 2iqka2 8upmc3 8u2mpb 2brex7 29d7dv aaytp9 akdbny 4ltu2w 1bf8gz p0nmd wwsvn 73tv8ss 42g4q1 3e43nr 4re068 \
      9ll8pm 4gg2jd 35rodr 38hpef 3ic50f 143ctxc 2k559l 1017fq up1d7 19wgwo 33yasb a97q16 27q6wk 3g5c5b 4pfjp5p 1jsexi4 65fxnf5 fnxa67 5o7bv1x 4qj4711 \
      3xf800 55eejr 2re7tfg 1tiq6cv 3jtj16t 4plhoyb 98j5zp eypuni 3j8v80o 0 efcyg5e 7sgx4zf 5r3h77c 5meau4n a84uqhz 6fbsmab 6409jxd 7ftxlcb 5sf4v18 \
      67de8xe 8v537q6 5jskrhv 60uyz4z 2zdrfjy 2z3pv0b 7b1ijui 5r351a6 7ht61zg 6iq8qv2 6fb7fzc 9kajqi4 4z5ijje 5sflrog 7uijur7 9vljkmg 5juwyop bqncags \
      2z7n6qq 2zakkcf 6l4tz8h -1vied8p izwz0d 9v5oof -ensuss -44npci -jxadqr -dh1srf fmqdm2 iqw4tq -wr2hov -h0bpgy -ptb6s6 -2km3wj zb7c6b -3vy41m \
      oksmi1 215w1xy 275di7q a5yjqj wqj13v azwe08 3drik5e 3tr7tb1 1eef5h1 1i4f2gv mehk1z jsv4sv 1ehyg02 1za4r6o 1apc4e1 ld4rzx jrbyfu dzxrg4 4smb30k \
      567mjyd 713sqnk 1gj0a9g 250pm2x 1zebm3z 4g84w8u 6jn52lb 4gwfxep 1vt9bo3 1w3jnyr 1aaxoyc 4d43l3q 61lb5qq 422b5i3 1tn9tze 1p12d3u 182eo7r 50w3dd7 \
      54lz57k 730525z 1htgabm 23v8m06 22c7vci uudont 17411hs rumjdt d27m98 bskx3y 8freq7 rtjvsu 1noihks 1d60dvl c5czmg lgxltc a0b77s 47xapyj 2mlyr4p \
      4ychub7 xtvay0 13pocna 1rrruv8 5rydhte brn77zp a36dvax 2gk7ppp 4anz2j4 23x5oug 7c6mw4g erewc9u e7uraku 2zdlgkp 5s1jvru 2vfbf85 gkrs3cz hqkvrjp \
      7ll5hi8 70jw4l5 37s538j 3078zfu 9gpofv 1trwrv 9imv1l twyo8 u31cs 4bu39l 9rf6s0t ao9p33e 97a80gc 3ikaynd 3bb7j9m 3141xdp e3robf l67gks nn6yj9 \
      52gi06 8hv1iz 5nrcwq vfwj15 1e2eibb 1olmv92 b2s5pa lcm43o deoqvt 1in3896 xvglsb 1skosf3 c395bu eadnlp n1qh6k 8ntukd 1q0mab 8lxbx1 sa632 s3yd3 \
      3xc7si a2wgmgb 9qoompq 9b9pnoh 3dc3tlz 343if05 38035hm as1lb0 d43zwd gbcpoi 3ik8pi 5bkfs4 4dgf2o 5q63moh 6fujjyn 7s81kk8 1ujusm6 2igf76h 28fqyot \
      ffj1p0 7fqqmq 24fjpt 35r54w 305rmq 23l3b8 82ho1g ctff0x 1wabrx 2amt1q 1oce6o 1xxdz2 cdg7fa 1usvd7 1dj4ot 8chjil bq9yak 2cyh54 1zcpby 4fu4o8 \
      65x1wu 4gyl2g 4fncid 1dqapl 1me23f 5v9zop 2tkc1l 2c4hpc 1k3fr7 2003gq u0ksu6 4mverg ejmk99 gitt85 1j3uee6 7rkujp 1p7jh4 4h7j03 12czybc tkm3jt \
      8aoex3 ex2hsa 4y8ovp 1rdjn6 eeeysy 0 1v7sakaa uow3t9c mwh7orl n59tshu 12kkbueq k8qsejw xmmr9x4 oaiuux0 f7ohbfg t1k7r2t lvxftkx fb0gui9 qwv7p63 \
      41vqgr1 3z267tt ukmiteu mwgjxtt snxiopm pvqj942 k8n22on puezl85 1aytr105 f7nnqgd m93p588 13gnrk23 fb8k6as 1n7nhzrl 41gjxn7 3zgak9e mqt9b9e \
      -ap9q530 -spr2rg -1zv516y -43k5yic -1rwy9g2 -18p1kox -8vytdz8 -alo4ot -96d0yz -5o8cibf -218mjiz -5wnx6sr -nyzdnr zadcwj 1nbhg0n u8rupq 35z5vbh \
      3dgzmpp cz28ny 1g3xbia dtryf9 i2tntke k6udlad 6ucs43r 83a4h4y 329agtn 2qq59w2 6ufe8n3 9jt9xhy 6bow2ld 2vl1h6b 2npilrx 1wlki0s h48irhd hz2e6vl \
      ox32itl 54kknko 7goto8c 73vyh80 jyooc35 rqatmcm j25fjpb 8ajww8e 7x1czeq 5p78sgc lvppj6k o451q34 59t8gw4 aaiiw8l 2ha4kkh 290d4cn a7l5uh 6zvdmz \
      azh1l0 2j80nn 2q55ax 3z8d4o 69vlbbs 1gyqamb1 1g10y2pg 2ziqi8k orkztlw 2xmbd1q o7llhxt o7m5cw6 51r21 c3roa2n 2ivak 2iv8i 4xs06p 41rq47 4gqc47 \
      1hifea 1cdple 1n05f5 899ul 14ifej5d 14ig7hqh 44mgo k95u6yt 44mjm 1n7dzvmi 26p18lvw 1zbpdz8h m9o755i qts60yj k6la6hb 23n6ru0f 28a341mp xlpehxu \
      w1hovs3 e8epker detftf4 bf3y3z 23sb8r bj0fdy yjmib yvfgs 5966er 150bflcz 16dqydbv zbon3cm en1vmpn clzwego c7ae2no 16o8k3w 23ofogc 2ayp9yd g1i3tp \
      v6rfhz hl3gfv 4aylohv 8d8j8mn 9fjua2w 1mntmhs 3kjfgfw 1u4f987 8ii5nzy 5ncbku3 bn1bq0o 1v3hpnf 2jqc238 3u9ps76 khu7ei cmiaw0 o93gnz 4id3ys 5c4lvy \
      8nw9r0 g9ztb5 44p8ag grplyl 1t3sze 1v2nz6 7cbmle 1j3xs7zg 1gefuwnc 12rk1wo3 jqpr67h dvxq4i9 elrwtuf 7ezvt7g cjene3l clfjcnk 2uummq2 4uo1rti \
      2vb8hjh qya97f 9ge904 28od2n 386tvs efopp0 1x6s85 2n0vzr 94j76l 2c251z 3nqhb2 1idchl 1hd4ex 5j6h3ml 1r730v 1g2zo1 8z3fs9 ejc0bf 6amtb8 23y955 \
      3v2ksx 3pbya8 3j29pw fu6v3j 1s3cb5 1odil7 32iql7 2g74yv 2y4wum 2emfjd 2afyhx 8ad87q2 8wki13 324uatq 1vuw10i ao9o9ui 4a97z1p 52atw7 4l73fq \
      5l7a5u4 6poapo1 1faft4s 4hrv2pg axs7y8 388sxh 72f9t6k 0 20mq70t0 180htyq3 vrhc3e5 2cg31i8t 15arcghy uaxt76i 13xzqu03 1fx0g0ez 143apsrh zg3h2p9 \
      1tjwcohy 1aoqq9vo 1il2x01y 59gn3xm 52wmhqc 1lejkfz3 vuzs4p4 1eabdrau 1ftzuwr8 uadq2jv 1n7ex9hx wyhckii 146fs20d 1jj4izga 1b27a9ul 1aq5w4r5 \
      2kbqseon 55nupqa 55vfo00 16837k5p -btn24c8 -2u1myv6 -6hezv68 -52m565g -2b3yagk -1msle3w -6rf5j4q -3mmz8b6 -3xoquht -5wl2150 -86wh84a -98l8c5d \
      3ogbppi racdli 5wuzr47 2ffz45 37vim8 363b8n vx7o5 15nfkm vfiwp xgxl 1fqfleo8 1flkcceu gr90 ptzp08f gpo9 2gch2zce 2j1cpd93 hb3fg0a 14w24qco \
      80e7zbm 7rvbnl6 8h9edy bbb5ds cjiv96 2yt4gi 4dzh8z 3aeir3 e08bn00 17dgw8b2 11ilk9cb 6egs6wc h5b6wf7 5jcc1zc wb4vtcj 139xrx15 ncup5bo dd63n11 \
      9nuh2dv 7y594qi y4prz2c 10u5zfp8 1c3wyrg5 ak46p8t evsb757 dseydmf 9ue2c71 cbm2z0c 7knn2ap 42u4kay 34yz2jv 2i8ztq3 7jal4oj c3obhc0 9j4blvt \
      34k3eui 3ycwee9 2gn9geu 12kuyu83 zwlsg0e 1de0no89 b6kgvpi ebd93el fdqu3ls o84pspc 1agv7e71 14dl0igw a4vaeue gw4mq1i 8t1hieq 117h9db8 33ex81rk \
      30ulatae g3mj4wm 1b3o69od fqa6o4c 28mrhgxj 28j3xsp0 i25t 14agpk0u 90vi 91a8 2w0o0y r7itpa rngxex 1d0aku d10ic9 1dt0n1 f514g1 kj31vx ol4dqc \
      55p5b3 8dkkhx 66e2qq 2rzsuuqf 2qy6b01x 25231p3x zukb10p rmjb9ge rx1htfl gwmimcr i5lv0b8 rf9io40 4wu96vo 7yuu76z 7f44y5z h7evk7n cztggwh kbxk5b7 \
      4fael2b 588307g 6x7un53 co9djr 4cfyz3 co1fkp 1usczi 1ur74i 5eot8k 1qjwf6eq 1t3smxkn 1qbev22f lfqjch5 lcttjvx kiomx5t ao3e1ek ci7cl26 f924106 \
      3h013c5 4yoqwb3 48g4tfp cm8yasb a8poyrf d23n9z5 3lj01va 3q1qec1 4l57t99 80sc1e 2ejwhx 25nis1 a4gpw91 2hzcqq 23356i gwf3z9 lbmz38 2cj6rq 32fev9 \
      13z8p6 13ttqx lkt58iy 26jgyr 1rrcql 4nfonj 96sx2d 2e7f3g 44ywiv 546jfl 4qojb4 7spf5x v32g28 1n49ms 1gldgw 241rzo 1uys9o 3o94wp 3snsg3 2be0yf \
      ai99y1x 3dllrwy 6jtw83m ak3xsrt 9dvjqw9 ads64md 5qccfz axrzxp 8kxshvz 6yegd01 1sdf227 fnkfz37 auako8 6l2qgz 7rbn30c 0 1ieipkmq 2dbchcr5 19lx0llr \
      z22ppma 1bhrzil1 ycjsw0s rbgxvbt 1ixd7v8d tvz08y2 1drx9ukk 1feacmid tkrrt4k 12ns4kdy 4vhwx6u 4r8vn2r 1h1dz2yo 19gfx6uk 1nltlnca r9atzdc yaui09r \
      18qaibzj y0ecc3f txqkkx5 13wqsxi6 2nmovtia tfjh0fk 1f2l1x19 4t5t9ar 4ua6tyn 14oerz68 -cylq5nn -4yt5nxa -70i5axx -48005uy -32j9pbf -3o9tzi8 \
      -52f378w -n5spag -2owq0c0 -5kpsh6s -7smmr72 -4cwk3b6 4h7wwzj sai8aw 4vhte1m klfz2mm 179ut3gr 1ejpx4i7 7sf6i8c j48j21x 93k3uv1 1bhuld3b 1jgvq5eu \
      t2egsy5 jyc92ic c7m2scb agf8lqq ofy14gb txil8cy ht4co71 a4vgu5d 7due5qv 613l4e2 125oynpy 10nn3d9q 1ddsezyt b9fx72p ekpkfzl f679xtf 3opnt69 \
      4yf0zyg 3e8s2jx 1imxlt3 1ebruny 11fno18 3ej6nzn 599gi6a 42r83l1 1eko7x0 1okljow 137rnkh xb4f3ul w913w6p 17ijhc4d 9ujvpt0 cv6t6ep dadw1zs l4nvjya \
      xuns5jl rthljcd 8mzhk0v bdfz1p1 73ke4os xllxv4m 135qxt7s cc5sslu fgmnsnq 5oe2lnx 4vdgo3d 8u39ij 5utzwj 9kpz4w 24rhia 2b6ujc 3hif4w e2r0bbb \
      2yu8v82q 2xatecv6 6nc01oz 1dqd7nf5 6jvtzgn 1c15u1ik 1quhqn7w 1b5e1axg j3obg7o ir1fr47 ebwxjlq 1csx6fl7 1jcma61v ki5khq6 lo3slqh 93r5gp0 80zhiv0 \
      aeslam h4fzso in4nb7 3uzd4c 6wvbqg 47b7od 9s0bldz a9vvgj9 2a5qcg8 4hxlfep 11smscd zyvgr0 2nsln3nk 2oxj6ceh 1s772wjw 1052fwuo o7yd63o nxq5vga \
      ghx6w1i bltqx37 j47tnm4 41z6gp7 4p5j2n6 6og02xc go1wcn 418y20 godj3h 1srn9y 1sswh3 7fppwc 1lg0hgf0 1jn53s41 1d13cux0 jpsitaj gttm9vo hdfx7bn \
      9pgjjic eopln91 gc3rtwt 3i0azo8 5w251kh 3w5wcw2 fc1v2qc dvuezct nblmnzn 41vudep 65ve0hx 6t1n2wt mwxy76 fkgiuu qcnmtz 5i34t0 6bsk7m 9bagga 33ty9p \
      3lygej 2okvs9 k0u3lj fq04et 2ii2n8 38dxhk 9rwdwwh 1o9d4u 1siwo9 27iexm 1znobn ixrpplx 1d2sc5 14dv3n 4e2lpd 1hcafuw 6fgs6o 4s35e3 795our 6sfu7j \
      2cvuft 3zf74r 243ko0 1rbfbv 8mzklq 24jrhi 1wcsb2 1rnikq 1vh00o bec3w9o 5xpxd5x a3vd5du 5il0dzh 930da4q 5blxsjn 546nn6 ut3qra 2cr6ja1 lez56hm \
      1h36gx0 3wg7b13 jw8dqr 5hldli 6y0uszv 0 1elk1krn watc8hs kan4ipl zhx182v nbfz901 hil41xl 19mjy4jm sdobsay kopsc8g 11azftwv sz47wp5 ls2quyb \
      zoh8luc 4hsvga0 49gagqb 1cp34p4d k701cl5 o97vtwr xwiwdof hl9n6ye rfkxbpo 18rezfx4 klv2m06 pek9sl9 177f3r1h lrd32bq 13fsoq0m 4fblkcj 4crcj4x \
      u2ob654 -aqigeq0 -1kit4fy -1qvzdhe -4pouzdh -yzji9a -124qn78 -964au6l -u5efbz -1gd8g0u -60gaj5p -2ih07ad -3gr6g49 3sfn0rf q5hu1g 7ke08vz 3f6b94 \
      3qvhs8 4i7uth 13j30m 1g25pf 1bjl5w gx0e48v 1dpmzhiu 1ap1aytk 7f5l68w khf6157 6yxye4l vqu9s91 vrai95z 1z6kt fvip6oq zlie zl07 54hd2w 55qjgj \
      4sglkd 1r52ci 1n0y4d 1mml9l 1xwba u9zq2nv u7zlg0q yza6 f4hbt3y ywyu 18nbdxcg 196j49v5 9sq1zlw k8xdw03 4fyn4v3 4e2m3hm 32zgyg 39ssz4 3mih4y \
      10dyko 16sg5c 14bbyt 9fnzuvp 1570p34q 14ag3clp 49wd6hc i96io5r 46iohhl uuxgo3t uwtirfp 18ko9 ffxf6z6 mb08 m9n4 5y3pkf 5jluu5 5n5plr 1xa2id \
      1tqkui 1yig1g 21ynp 16hy5ycv 16h0zp8y 10zpe l8q9u0e 10ywi z2lstet 1eq7cee4 148bjqcn e478tvb g6y9sja b71jii4 1dek4pcw 1egoc1ma b0wcs0v mhcw1bo \
      50m445q 4wtotmw cggehm a61m4e eys45a 3daujx 41qe6y 4yjk51 dnaormk dsmksoh hvxmllv 45imp8a 5fyx23t 5dv74yt ah609s 4jrns1 afxuop 1vd8th 1v5cw6 \
      4anas2 1l7f3yvb 1j37j2up 1it1ti8m iuxosan i2gmz6r irghno6 28754gf 39a1csb 3m3ggan spnwgo 1aksb0d vumq76 4me158y 3ly6x8a 5hfobr1 17sflkw 1fykjdc \
      1uj3w91 e7e6kx 5a6ckr eh6g0m 27jd9a 2925mh 61z2k3 1cck1fse 17i5mgg6 16e3fxpy fo22znt dqk36hs f9moba4 id8pwis ma4ueq8 kf7m5he 6p8xizy 7g8gpky \
      654c51a 22wog9 6yxtxn 38sw20 7s5ur4 2xxrgn 1jxexy 3ae6q2 f6br28 2f6btt 3ffol4 2b4oq1 205wzx i57jrl5 1ahtqe vr17v 38v1vm 1v5tb67 3pep2y 2jwczo \
      3cuwpv 3afxtc 47c4j1 169cqv1 2todw1 2am114 5f0vc3 24ntb3 1i4dld 1f1z5h 1h13r4 79crkck 12sdt79 4eoc0bf 577w7hy 54psdaw 5ob9kq2 6rhomq brnmzw \
      4nzf4w7 6ktyejf eulfsn 3uw0j4m bcvvsf 3y22mm 9dntx1q 0 38pv8xmd 18gpxhp2 wm5e1wj 15obuco5 1o9khwzk 17xbzms6 rqn4owr 22c2hys8 1kpxmzte 16zcidxn \
      1r5doznc 16wtyh83 1a8lmlhm 57wpcz3 534f4h2 1iqqs593 wjetgu2 1zuvng15 w9k65u0 17xd9fck 1lyqxqiw wue2iw0 1kwr6fro 2szpnz8r 136mdume 16tdjiku \
      1yw64yvh 55530po 57fgr2b 1mlkw7rr -4g08dil -2z0pnq2 ewrkii -5ej32cr -3rz8yjo -5usmdxh -520ht24 -7r01be8 -7etg9rn -8wmaaml -73ylbyu -7ayoteb \
      6vgrnas qmtu0q 3tuw57x 3m6qen 63adqy 6fgmfr 1d548h 2fdceb 1fvbrj ft3ldyu 18x6guwv 1254cp1z 76kcctn hbv49nn 63jk91v wi89avl 12sciubr m3h146j \
      di0z0vr 96dpm8d 7ovp1wq 1bmhtxzx 1ekeapuu 1tlqa52h epaofh3 k93ylub j2ozdt4 1i1qm6x 1vyva3j 14we72y mjrbrh h2a3cu dkh11y 14w2jwd 1k7xihn 13z1jqf \
      grpt2h ge66hd bx91ei 1dqrsagc 1lchbzwr 1ybdiqyc g2v8yrb mq9o4oj jps5uhz emz0elp nja8xvg isvickc 61okl65 7rlrjgl 4twg4on mrbq8r1 zt58epk sw544ub \
      9bgimh3 btv9830 7inw4kc 24kpzdez 1g2frb44 2mi7r1z2 hv89d9i m1ucx6n wfhzbxk 9bgtcuk ilrddne elosm62 42rhfwr 6dzemdu 376yid8 deoy7xd 28joe8vq \
      28wl81r7 66cfehq 119n1i9z 67c2je1 3p9dhfbf 3pmxew49 hi31spk 1qm8sc4t 882kcyc 878jctv gifhh2v i6k5bau r09caxj 4v60oc8 7yi84a2 786qg52 12pjdhg \
      vutd5z 1853puh ar09wk c9bhn5 ew9h5t i4ikak4 dkxaogs lah6qlw 4n7pq26 5gf21mp 7a4zbzu a3pn3y 2v5pra a59pp0 1936w2 19a54p 4fnh91 21lcnoxe 22k6ae6k \
      1yiv7dwh p3bo1wm o1nii4x nqf7qk3 b0oxsgl dpt3ljk gi28t8m 3ny8z6n 5hloeem 4eqnl2p xfe7qp opqfg3 11drmos 8ncm02 9o6oxm d2xl41 7aelj1b 1xgkab5 \
      7v975nb tmpwbc vzh7gh 3cu1ey7 39ee20wk 3b6asuhv 2hp10yqf 16vr38q4 wrg8mfv w9vqlzg jmfj6mo 2xuor7 2doedg elzu8i bdh5oa 2kgaom 3tjn87 28tdli \
      1hx514 48v30m 2ox7o2 2c93j3 oyl2v10 12qhwv 134jm8 6oprk9 a1w3cn 5ax5a8 58xwnt be0346 2r6h0g 2dj1sd 3yteco 25koni 3ba94b dm85im 1uort7 1ws5j1 \
      1nth8f 1mnnuw enfy8y4 95f5gdl 9fo6f79 8dtava1 czj4izh 810pf22 5yph6s 2i7goko lzf8eye vgy8m8 36lkh5g 2r37nrv b1yaqt 5mkrm7 6tah0i0 0 q6hcdyy \
      ehfv58j av3c6fg bbpw4oq kiconcs d6kyrtv d38io80 cr8p0id 93py2i7 a18vv0y 7nap5jq sqs3nnb 9cggqqf 3mo5b5k 3mt48cq dxdwxu6 av2xjst e14gjof dn0pa3g \
      d6mp0w7 nnp7cx6 9h98ayl 93qqy4g dlk7ta4 7nf6avp efxqly6 td2uqhy 3mcjs34 3n6p64h bacyifi -3oefn6k -68xb5d -ai2vh5 -13n4z3v -phdkyb -2oqz8p9 \
      -1k502vk -1v5mul -69nyfi -8n1wu7 -jwo860 -5z5tos7 q2u7ss 11ytfb1 79qg80 11s6q62 33h7l6x 3d61y1g fkpdp5 1dy5jpn gxfyvw 7h35vu4 8c58kvb 3612dlr \
      3a7egs5 1e3a7wc 18wosfc 369jmqd 4dl4uj1 2qa0c7o 1cndyeg 15uchim uc8nd4 8q7d0uh 9u0v2ee db9gsp0 2oxs3jg 43v1dkx 3n8birg 9lmvjw7 dwraf0a 95x6gfi \
      434xtvc 3wg4e9u 2oxuxmc 94yi8lk g65z8dk diu6txu 3szofur 5mql21r 36k4vdt c9dv0a1 9px4m99 gxomhph 328r747 48a157p 5c2yt3l 2b7su07 41op11l 2uwgiag \
      10jdeja 196iv68 pt2vvo 2u6k2ia dj60ufl dhrtmjo 1aaus10 6447kzu 1a630l0 upl3uj7 vrna9uk 4ffafkn ekxtx87 23p1wte 216d31h 6tnu1u 5fh6s1 8rhkz5 \
      1rgu2o 29i9r2 2ufkxw 2syhdht v2rzl0e uo3w2n9 1clrhzu erjznas 1bytk29 tls741t vnqf2kz fstwhzl c5u3fhr 6hok22b 62ips20 g6yrkd 2l29uq g5lpfu 174zs8 \
      171d3c 7hlijx j6nrii8 lim9yxg gpx8l09 76swsus 69jv2y6 5l3rwbx 2hace4u 5gqo6wm 5o2foke zucfka 29x3s7j 116ecpq 1p7866c 30lc7jb 3l4csw6 m8estj \
      1awpath qfpww3 1t1goaf sk30ll 1xnjci0 bdle8c c6n901 rr0lvu m0ufhc 2juo29 mheelp 16zjai 17vuk9 aiswn3 tiu3o9o ub0vz89 kwv972h b2xgv2k 7ul21xx \
      7na7v91 9igeih c4mqnq fl59hl 33kfxx 52tbof 3zdtbe 3ui1o7g 7ammp21 8kdumww 1f9liep 365dlp8 1o7572i mwlhai a0apx9 2y5w1v 4inv6w 39tkpn 26n1iw \
      5v6ckb 6545ir 64lynj 3kx27k 1uehyk 3pb5di 1by5t1l 2jsxeo 20o2ox aakga0 12soxyn 3j8qej 2cc5c3 3gp3r3 3p501d yrkwf2 7xpsu5 27ck6p 2j6mxy 4b2zh5 \
      552u96 4lznyj 2qnov9 2q9rnv 2ioic67 cca4h1 91ystt h4iiqn 53ftvdm 1ydzy0y 3o9pvv 92y098 2fau3lo wcy6cy 1o4nlxo 3h7j9fn 63oarp 43w4mr 25oouzy 0 \
      n1rut6o bxf8suu 94qm81g 9sg9fmy fmmoy6l 91chxjx f3aperl bn636m9 66nxuyj 9pj4p8e 74qavx5 bukp16j c4xul9f 3q7cxoz 3nb2nxh bvspgfu 94q5dge bi2gsl0 \
      b80o8qc 918wm0u bp9hdum mbuew0l 66ljknc 9jrvvq9 74qrue9 a2oqczz ou9048u 3pt4mmp 3no1k6g b04d0h0 -36gyyi1 -1f0y6a -46mtyn -yptd7s -5hhauu 37okei \
      -3qggno0 avksl8 420xbf -9jmh9k -46g7n8 -3awpgcy -bum608 117aj5w foqrx8 vnv0hm 2ctyw4i 2ld28v6 csrvpx 11qnzy4 e33vrq 67xzepl 75ik371 30xo0pb \
      2pofqd6 1bij7uu 15bjbmg 312tvb0 47pu7w2 2qzhdx1 19zx2vq 15qp4h3 u0diy1 69ie7nu 6lwwfuj 915eq4w 1w1bt12 2q3j7sv 2kzfe1x 8jsa4he bvuknac 8a0qc7r \
      3jec3qi 3fctmxg 2gqmsft 9oa4nw6 ap4rvn6 2cr6cbd 4jy0fp8 13w9jnl 102u4fz d0u08i 8ntu1u e4mwfh 35e3o7 3f0nsc 54yh6i 2m1bm98 q1vn9a7 pn5hcyr \
      193zv6a cauns6i 18ehuqx amqp3yi b9z6741 54evebj 4foa3vh 24xn7yw 20j4nas 54w04j5 a774l25 7s8h0l5 29kg4cy 3fmrcu2 1q90khv 1irsmyk oou9ky 1u3slhg \
      9afuv8 b7n43i ovfogl k033h4y vxnk070 qv2c2d9 83tow2a avwzkme 6th5xxn qkt8fbv sstg9z8 d7hov2h b5s0zrc 5jnyc2s 549amtt i9e637 2j619y iaiahh 16le47 \
      16nzpb 8jnreh fmpolj5 g6zsbc0 c77rhpm 5qzj8g7 4hk5pkn 4bxtxra 1xf3wq2 43igbn1 4dgbw8c rcog6n 1q1e2u6 t71cvg 1wvly6m 3sx9eeq 48ga93l qbp84z \
      1m9lx6f tb6fmr 3k1i742 2cusje6 4vgjpha rz63wr 12c5lqf 1lukp8l ndmxy9 dtchs5 rflguq 4zwxbk 5v466f 9x9f0t rrb0f4 2metx5 rabwv4 19g0z1 18o8i6 \
      d4uezb omk5hsj na8l1bo f307p8g 93p0yig 5kpipyo 5wa1lnm x108dw 2b6p46p 2dlllah dm3jpy za7jso e0bjfj k15lgb bd69fk 31t0ad 4cnxhq hue1ja 2bs1a2 \
      34ljkt 5e9d5a 5doay8 7e9i1s 1s91pf 29197k 1j7as16 2iqfhp 1yr0nj 82i3wf harcip 990vb6 2lruik 3y7vaz 38zd12 71rqk8 uv17q6 2ew1fz 2a2ien 3a35ej \
      3ykpa7 4yssbw 31fck2 2l9nqn 2vl0om4 ec5l7h b0fp46 fvy1xy 3cswprk 1ddz1p3 4ssnb7 6agx18 1bzz4jh nlqrsd qh7jfi 26ph7tg aafebv 3bkz4h 2ie6oli 0 \
      9c3tppo aoy1m42 6jqcyqi 7mtuf9t 751hhva 5eijeqo 5fs1t7w 8zdfegp 5jz9pdx 7mswxqk 5m2aes7 9rq0ra9 4twlg53 2xa6jii 2wmiy88 94dq2li 6jp5jhq 9avgua3 \
      5dwdhmd 5ei7v6m 6w26z0b 7elxxoa 5jyqws6 8h4xhez 5m4sk4q a68l6u3 9gr3goo 2x5pyf7 2wr04cx 4uzm6qu -1f21fiu -f4kaka -e1f6h4 -6h8fbj eqmdue akvzcv \
      -qhgqik -6phv9r vycrr -2tw56r -c9chbc -1oorvsp cuu8e5 10fo0c6 d8hkzo p1zl08 1bbevol 1kbi1l9 97n2bs kpgs7e ayqkdz 9hsvmbs bivw6pm 65m70dh 40yc1t6 \
      2lzg1xs 25ffsoq 5znmudj 7z1vsga 51vhsvt 2ifd42s 249fbc4 1laky2k 3xhkrhm 4h7qdgy 5zil95r 180kv4b 1v1ncfi 1mub5j7 13msl7c 1hazouw w4e1yz gw5giv \
      dow8uo a6h2hg w3mzss 1it691a 15xtwqr dnkyxt hu8x58 ag5cjf 3se6c2e 31ip65q 4rsxs4h zrdlla 191loga 1k3indv 5md8btt 98tj3np 7dzhsuc 2c2ef6o 32ht8mz \
      1v6nuzd 65ut1kl 9nzo2r2 79wo3nh 2ktj9h6 31ks8g9 1xuxjc2 8hydwxi d9ihxvu a05hpnk 3jr078r 46doi0h 2ocojpy o9swq3 faf6bm ukfgs4 5ai6vg 6nwwot \
      akv8a3 4mv4gt0 9scaebu 8b8m8do 1zu2kzj 3ktmc7o 1p0bj7b 8b95jvc 9nbxel8 4bberyx 3lm7xeg 1v9tw7y 1lylrgp lffnw7 19nrej2 1emwfx1 8b7c6z jn0o95 \
      97t7ui dzomhc dzz42v 1xl9aw 6jn2ul wk1q5 wjdbz blkwbvs bfhnqep 8iyyj9o 4794mey 336taqq 34u1yqi 1zm0n68 1378yfo 2aclaut ej70ui gpnc31 uj2hgz \
      aehrle 1oggez af13hn rya4a rzq26 4te7lz 9umgn44 9g47h2d 8ahlknq 3dfoq9g 2u7o74l 2ykme2k cihwyb iwde3h lq4e6c 4g81hp 7q62b8 546nlr 4bulsw2 \
      4nr196q 6fwlgjf 1b2a4vb 1y13fog 1t28nq2 ku9b3g br4vbm ndk1s8 4djw96 4wq3rg 8pclwg 31iqgk 30pe5o 25ctpb 820j1b anjh25 1urv7n 2l18b6 3tr4ty 3up1dz \
      2lbeb5 1bsng0 3nos6v dreqxh 3lmlkm 1fajte 2r01w8 b4ydwj 5blm6y 2jkd8h 36faub 2duost 60c3tc 65kybe 1gjneu 1jq662 2xg4yh 57bqro 3ub7om 1u6mcx \
      1d1q8v 16hoy5a nv21df 67mmgj qjlaf0 nbr5h5 3j4fs8 1ia55d 3ww8g0 kilws9 izdpyp qkw8s7 yymaxb 36dbf3 1dagdy 5pmtn4 0 1951nyd9 15hgh66y m6q6c13 \
      130rcsbv otlz8jj daip60x orl9a9y iykp1kw e3erkcu 16m9xqyl oqhj8nn 169vxbbv boy8003 3xq4vdr 3wyppbb 11cijkzn m6m1tp2 qps0oo9 1f2z9gqp dafid8u \
      hmj8379 qldo9br e3kntts 10xiah6v oqhg2vf 167k0d35 1a73rvxd 3xg9yyx 3x8rjmc c26wvl3 -98vpr50 -2g9e0na -1w6bvzq -77trlvl -16puf7o -129n06f \
      -58earm7 -8zkjth -1miimzw -5r908mb -3wtt76k -8pkvarq s3xv1u 10c5h7t 18tgnlu belwbf x8pwv4 11eos8g 4mcdvl f5kcjw 576ttt 17yyfsgy 1ex59r8m qkcd4zn \
      ifnjhb2 b4y2t11 9m83kz6 s0u5pfx u9xyb0t 5pjh17w d96gztr 2p7y3s8 2hzi9qb 8uvbo9 6jfvoe a63d7p 29kfi9 2lnayr 3itxkz 7cscy3e 1k6ahlkt 1irlyql9 \
      3hqk4k1 q08rkqw 3el48iq kur18vt kurftza jnv0i af8pda0 9tsyw 9tss0 4y6d2l 4tk9as 4ctzpp 1ot21t 1hitxv 1iy1z6 k03t8 q4hk3m6 q4htadq 9zy11 d23udgj \
      9zy4k 1jmbwrwh 1p1q0e2g ux03g5a n097259 csdzrp6 bnggipi wftgva9 1k9selrw 1919ynrv dncb079 iy4l54g ax8a3zd p53a9x 9h39vg szifr4 3qtv31 4bg6yb \
      bghlqm ie9wwsg 1cac5oxg 17hh3k2b 829x2wj j25c2bp 79erif3 17hgvtyh 1bu21mwo hpnf7kt j2sxvqd 7rr0tnp 72b9a5u 1qx1dyj 4prpc3t 4zaogkt pxdf25 \
      21vty5c rdr22q ia97u8 i9u15s 24yj6h 8mufxu 10cbfo 10d5mx 1c8m5ue1 1d9sqrrw wz26ro4 i7ra6yt cg8px1j c6ughg8 dg6dwkg 6uodltm gv9cdke 2h98jmr \
      33y2jh7 63q7ow2 djdtnx 80do9n ftirrw 2wh6j0 3e31j1 5qbyhw jyhs0m 43bvix k19zl5 1up3wi 1uyesj 92j0n8 1jgth4o5 1iuopuch 10416ca3 krzvaas dizfuwe \
      dofxjmo 3a8suya 7jjxkor 7x4u6a4 1bkou2l 36pz3kw 1dycd3t 359zp2t 19n0f29 3erixoe icqen5 jw2j7j 1ddaw9z 383og7 bjcxh0 224bnb 2q9wde 8oak26 2jl9bc \
      56vpbp 28vaxp 27or8k 35zg5p 1gofcx 2hets5 2mkagb3 2gq84c 1emtwf 34tetl cca1bz 56gm47 2elmsh adocv9 325s1c 78cbdo 3hm6kx 1phsx7 291kdw 2ydps0 \
      38zjnb 2m408s 2382ar 20grw7 5b48vb5 5i8qd8o 11wi5mo 60329l4 6b74sj7 1zxf6yz 4n36ha 4jxita 6c60vwp 5mnlg89 35juuxq 99ykmx7 6dv3eg 33n0l5 39ic47n \
      0 1mixurzz 13ojx6rw m3shlcl 1414hih6 rmlaatx jx07m0w 1l575d8g 11mkpjf1 nu528qv yd50o2x p0ilccb 14k3s5cv 164ohsvj 4wvyipd 4qo2ywd 1kvbudc8 \
      ly813nm s73thf7 11tcpabm k1k6q8w ys3liqv 1m9cie9u nmwsmbx ygtkoqe p5ngm4f 117lreoc 1m333vgq 4td3k4a 4tyb7hv xome9k9 -cjwfnlv -1afyru6 -2iunlaz \
      -4u0uq1x -yfma24 -sflkb8 -dm6eok0 -vnnbhf -1w0z07e -3edugiz -2dy6bc1 -8njjb1p 4bguvmi qim9rh 7wwuo2p 595mmq 5y5577 781j3v 1p2bb6 2by4p1 225i46 \
      lq7ct4o 1omadncj 1jpc3u2g 9jgz9gv ogk2zpe 8rmcwo1 10urcrqh 10tybiaz g4fb8 if2dwpc 822ps 8292g 6r2liw 6w769r 69rpnn 2c4ypd 265cto 24j8n1 fcds0 \
      yqfa2rl yqwunle 7o396 hd872vq 7o74u 1jyz6dii 1ky2w2uk 8kq1w6g q8gl8hb 40pds5w 3y86lsz 42mkni 484st0 4ujak0 1b4ple 1k3nte 1i2k8o 8hm2q00 1n83e5qj \
      1m6qddqm 3zrgk89 rddm1pr 3x8rnaz ziwwjzi 12qpi6u7 jm6ta91 enr6cm4 83exyjm 7f7xwjq kceorp5 14ew8uj9 x350z9k 8rekmhp e8ybl8n 76848nd 4adu9m4 \
      3g2m696 5me96ns 13u2gai 1g81la2 1szcnzw 15x12u2o 1zk6lwhe 1qsu1qvm h0lb745 phscw3f exls33y 1n8r9e32 1p2z4id2 crjog5f r6u4ne7 5uws7d3 5ok50uy \
      6l73b8 66igrs 8cirhn 1xfbej 2fyk18 2lriup iydn4e1 rgzl87j w5dxcvg 6mkmvh6 b8n8evo 7r71sik kw4ewu 5xdunh ktohei 2lkjsd 2l9lyx 94qnif 1popfwo5 \
      1r7jbjyn 1n0h9wnl l796dlj ka6jnti jsl5sy3 2itdf18 3rk1elf 4g4z3ka vumppl 1k5vw6k 11mk3wv 3o2ghb7 2rfl0u5 4hhc7ms xez6u2 14uwa45 1i9o0us v6j4ji \
      c6wone t4f4vr 58s25w 4wbdjh cixrkp 1peb9vpb 1lu2olqh 1fznajw9 kqleyt0 hk78fkl in50k6q 4y4uezf 6vncdqd 7abyxdq 1s3xxfp 2metpo5 1vwsfab 3bhmc4 \
      698cx9 382pnh 822ux2 3b3ggr 1p2uwi 3jmidn 4t00av 50xebp 7bq99w yzd2g yreg7 jepgynm 2tl2mt 1n69ek 498slg 3gao6gf 4pmyo7 2ktmmw 34xk88 2maduq \
      cvzwib 34436ki 1pwsio 1fgfgc 1menaj 253sah 3jbqon 2z6r5e 2do09y a61cnhz 4ltvdlk zpkcfv 54wd4sw 71ejmh6 7j3hrfr 6abogr 4nkdi9 4j5yj42 4jz76aw \
      37uwtk6 7c6n5rv 9pfgs9 4kr4md b0mh1an 0 2so4t6yr 178ropbv w8q976h 17sopknj 1hjonzza 12cl68zv vothk2k 1qhkne41 18d75irq 1iq8qouk woklj7k 1mid4883 \
      13jo4cz6 541ehd1 517cbew 1i0eczsn w73ct2x 1qk2tn4s xpxyz6o 12cyk26r 1ffn405c 12u9u086 18dflvgy 28lylhj8 wmbvwf0 19dfc74y 1yxz1cw9 518xvk3 \
      54yz6ge 1cry1vte -6ojlvgk -3091tc8 -227jr08 -53hj1sp -2wi28q8 -54oej90 -6lwuj31 -64wrudv -5tbm7mn -7n0vk4z -3fmqzpp -bp14ya6 5odqw2x rgam3y \
      3nztg8l 3ovg7j 68gch8 6lu0vd 1e3zl6 2hp08w 1h3ixv f8je3gw 18mrut6c 12cyhttf 6x8m3kb hfgr53r 5y7ls3q xrwnab4 14t747uh msoksal e5k58py 9jxh6h9 \
      7wmwfev 109torq6 12tnxtn8 1f0w2z3o b5yzjzt fpg78pw eoalk1h 8o0beuc az5quys 6pkah4i 3lyes1u 2sm4dqu 27fxxsn 6pdjpxj acwfo0b 84h3q4e 2r9kfep \
      3ca2zbc 25uu0oe 11i0wmix 11jqh6sp 1edhb9e3 b85qgxn f2wko6l f27uf6a lqhhh3h 125ebhsf vyrheah 9101ion d9yoge8 7kbeqp5 yw8bm24 2jy6crvw 2e2967fn \
      f2j98pn 11624egw e3su9j4 1iiomd11 1imbwxr5 -41dif raa42mf -20r9d -20meh 48mfvh 35pisa 46i7ic 15mto9 15211g 1j3uoj -1du3w 255pl03z 257r81hc -owqb \
      12ldjh59 -oxe2 36oda9fe 372to9uj hcpnbot 1heky5jv 82xfj7s 81wvxyc fyey391 ijaz39q qrjgsdx 4ttdsl1 83kbdxg 6yz7s22 17yc1yi 12599fp 1fpe4ws cj3ok5 \
      eqnon1 gzg7i7 hxxejh2 dthbuqo ls0l2qd 4mpuwlq 5mcybtl 7aqr777 eob2wm 4mp02f erz9ih 1zrvqs 209u8i 6d221s 1rh9xsad 1qigvb9w 1o2lmcjb lbsjmed \
      k6ks087 khtc6ux d9n9pjg hlc1o3j kn4ohys 4j5mmrc 71uac34 5bfvvqu 4bpj9eu 329kkfd 4owurpy 13ha8el 16tsuxd 1oh7uus pe6eq6 3r9ype q1x58u 1q85b1 \
      1rubsn bzfptc 2rmn8bmk 2vz1g9e7 2934ufw4 10dwhzp6 tm4799l sdkkdpz ch9cwi1 34zslo 2jixpy h5nn7t dkyu6a 20p2o0 2k0p4n 296ouk 29y6xd chjiao 1pg605 \
      1y9j87 k6wbe16 16g73m 160x5k 7fur0s egnkeb 6qh4t5 3niz3r 4x6npj 2cc4bp 310uq5 8lthka 2929qp 3uso75 403jh8 1yl52y 25ru2m 1ujlqv 1nedvw dme4o32 \
      7j84216 6mbtg2o 7amouu8 d1suv6l 720zwfr 67nqhz 1cbmysl hapcjyg 1fn8svp 2ud8mv8 657973c 83kk2g 5065xn 7ppe9d6 0 5o7lz9b 5ajqpod 42vecxc 3tats9v \
      73fvzy5 4z2uwzc 4x45lrk 52c7jgj 3p883hc 4799ire 2yuz8i4 7ysupny 3y0m7zg 66n8n3o 44rjxfl 44qgucc 42vj96p 5cg7nwv 4tincgg 4z47hii 86qlypj 407txff \
      3p8vm25 5eugban 2yy766p 5xn9kh4 3xxbxeb 5m2fjzi 44s41fi 6ieus0d -c0u9zv h9vpqb f66kok -tz31b -4jnu92 -e9z0e6 -aay3qa aqj3xq 53nr8i clhpes \
      -67oai3 -juiaph 3x6idd 2f3nas -52vofr 2bcxjy7 3001kis 3sndt3t rg3c9l 18zrkmq yq6yzf 10jgz87 1a3t3du ocp1bj fqu0v6 ahrl2o 8be9w9 odwxml 12sssol \
      s07xnk adj1j9 bwyxpf 7hm69f 3j21z36 3ifw70g 4ywwi3a 115hvt4 1gbdpey 1gkjskb 378yivb 4u7oyb2 3fsllmy 1cl1nk1 1g6qhqd yiuqnc 3gfcq2e 5rj8nfv \
      4jp4yu7 1g3itkj 1wjha00 153d938 43xg1vr 3gv5j9u 5qnfq22 12ixyzj 1hti6vl 1rrdmnd 15emk5v 1xlppyn 1bwnvwa i4vect kzdkcy chd7c9 1behp6l 62z1bjo \
      614d949 lguzor 2qbzoby labopg ablp5ei biqzoa3 68kbl1s 48gh9fs 2k4resa 2ajppb8 5oxipb9 7ggsfez 4oquq3q 2dodrv3 1yjrkl4 1hupd6w 5hfdl2f 6vaumss \
      41qdcs3 2aorkoq 1p1bpaw 1cq6jjb 90d70h 1rx71p 90waf5 t2m5c t4brc 43rmr4 754uzx5 7ehbejf 6ud9gck 2gzo75k 2d9j2hw 2a9vinj g4dbcy nrr7yy s2loly \
      5mzjpd 9tgoot 6nptmx pzgbkl 15g013q 1dn9qx8 975bna hkosr1 b0okru vy50oa gucqd8 zp2vs4 6dab4q 746r03 dhxtw0 dxpnlg 1vkzbp e8ru8q vc2sg w0y38 \
      6lr3lw 9ur4ptw 9u7efrt 7coe1o2 3l23be3 2oae7aa 2ofracw htmyno qdbmbp t871am 6ega73 ahwqdi 73faxt 30a5tiv 31p4ewp 4bil6eh vswrsf 19oc1gg 19345i0 \
      95rlry 7mzwfi 27qu0x 358j16 2hhflh 1ocv7a 4i2ve3 3hg9f8 39ik8y 1nojjm 1naf8p 3cyljh 3f7kdf 2htyo7 1vi0cu 4qy5s4 6fjn22 1s81a7 1fpdyc 29t1pb \
      24m8ng 76utys 28x5kt 1lnkeu 1gslqf 20vwpq 36mrgv 1rx6gt 2xs7me 2vin1a 3hfyt1 23luaa 20jigm 4tm1xa 9l0qsw 6bshj4 53388m 3s19kh 31bswd 2giih8 \
      389uqr a4bkbb 48my7h 9g4190 6u2bbh 0 i2013pr l6u55m9 gc5puda dmhu4dg qg9u8t0 ggw5z04 udfuhf6 k3egiux 99rmc2w glbb8wu ak4lxxy g6fioao 9k0u0g1 \
      2qnbovip m6o4s7k dr5r8sr gc5rbht la1888z h8olnry ggukqfw mcmcq8w 2sseqjtn 99pgqp8 fqvjjpf ak53364 hgsi37k 9k40vua ndwq4jr m6egqpo tc70t7q \
      -2d3fpa1 -15rgc17 -10sxgk6 -20oicj5 -2cxkvyj -4c2nf3 -bhig5he -2k511ox -zs4ixd -1hxh6et -1jvnf9u -16zxw2h -3bp5fys -9n4up9h -29z07u7 f7zyxs8 \
      fb41i3n l4233od 4ify523 69ax9ba 6813v4r uqdujc 17e02je s2o6yd d1qdvu bx3h8m 8fxmtr s0nkz5 1a33ga6 zae2k6 bsxo5i ev79fa 91dmdg fo43i6j efcfd89 \
      l0oi3ru 4f7kzah 5xk4if1 6fyuve0 bxzdusy gnvz7a4 cfisk08 4ulbtiq 51ppic2 3m8wt2r j0awvb4 jl2lrsi 11ybejj 9e15vbg iqxm03 i71vof 97y9rv 3obcqu \
      9w1atx 1hjl2a 1lffqv 402rue wh4e8u 33rk8t9e 33ocf3s4 g6fylq 1jmw1rwp g5z705 k4fwo8t lvzlwt4 8f6jkl4 8qevalc 3nkzolu 3cyz6n1 8f66qt1 nj4ysqj \
      lvkepjo 3oj3y4a 9ka6mz7 3f7lq2w 343886ei 35a7elys e6owe8n 1h06xfkx 6phwvrc 6myalx1 dmbj4fy it7vdz1 coix8or 5ogiexh 5ad74xm 3ttuuxc cq4ac8 1nho3f \
      crk5g9 rw298 rz7xe 5zg9po u7aobn0 sdumd3o nncqzf6 afajdov 85urhex 8ooanx6 2ceh3zu 4evdlj4 50yy3pq vluobo 1vrq4ld 1004m36 5a7b5aq cc8ko4g d3fa1yh \
      24emz5e 59djnue 292yxk8 1yth44k xnld4w 2kufkh9 c2ug5t fu3ew4 xbm1v8 fgdsvb 4zdbj0 g42vuf 23ue8c 272onc 6ta26v 2t0tdp5 1qwrhh 2t0rbwk v6ohs v6nv0 \
      1e2sub7 323uowqg 32i8eawb vuubk5i 1c6zd5zp dxz2d2w dw5qozw 9dfvcw 10g0zsc 11c7o26 43vzs8 gd4ej1 47ilht c5eof5 b52bhv 2fcqa5 3kqouy 1aeyhvn \
      1iix85 1m51pn 2x1k4i 2ypja1 2r6yry 2q3mum 1iwz3w 1kljgu 3nzpea 2erp9s 6jay8u cof9ls ahwfyl 2d6d0t 3friky 1yknnt 22dzjv 3irl8q 3jb3za 1y37ub \
      22lpfd 2cfvw1 27ybkj 131z84w 5jf6yf 2hbp9uc 1wucrrw 1c39m4z 1pjwexe m3wwhp 7792g2 lggb2rb 9l62e4 vypr9w wmkrf6 xzgnws 25lt1ui 2p0s021 4tngvau \
      6iidykl 0 5tbcpg5 5bosew5 42trt3y 43z8men 6j8o7ad 4bw897b 5h36tst 31tmqd4 5rw09oy 45bg8xk 323kb3s 79p1pux 3t8lxkw 61a6e4f 426e9ph 48se14l \
      42ttixg 5c7btx3 5hdg4z2 4bxfwve 7hjlhpj 31r2ylu 46fsfmm 5vwapwj 326qqyf 5tiobbg 3t629vq 5iezeiq 42725y9 6ffmi4d -cni9aa gho88q f6xk5d -7z237k \
      -3hk9jm -duaao9 1px8i0 gqwpar -kgusf1 fvwwf4 -3j610m -d8lm0y 4ez5wu 28om28 -5m5ji4 2961cug 2yw3p4a 3ry244j qs01gr 18ul24q y20z3q 169t3is 1i07w5l \
      sxhzc2 i8eb0e ch86c9 9rmiyn sxcn0n 1f4huqs 13ck97y cdvws9 gujlzx 9j6kjr 3624kks 2m0rxq5 45cmezd u03w8t 13ab52w 1bnpzke 3t4lys5 67356p0 4rr2c1f \
      1li8bxa 200y51m 189ubav 4kqutxs 9t37cvq 90epjgx 1x2cxm5 3rzzyse 1rgedm0 5kd6lss 5kd9j1r 6t4cc 2s4ws60 3ei44 3ei2c 4jpqde 4hjwj8 4an6qz 1j40c7 \
      1g231f 1gr5vy 6zbql 5pdsjly 5pdtb6q 3hlq7 2un5nty 3hlqo 93t7460 agbm6ix 668tolo 3p5zx9p 2ia68fb 26n701f 5lkesmi 7d5pc1f 4oyasqs 2c2udlr 1yh39f6 \
      1hkmu45 5ke27u5 7051qy5 41pabe1 2cgjmkh 1per7xl 1ct0mcg 8t79kp 1ua007 8ty4xy tz05f u1jk2 3zs7g0 77jriob 78pk79s 6vttr4v 2g3j3jf 2c4b9vq 2bqts0z \
      hctd8a owr8fc u22wyl 5z77wm acoy1d 77o9ls pbyc6r 148z37j 1biu237 90iz9l gwte3r an6c8r 1ciyn8t u4vdqf 1ieehk8 azn737 cbj3d5 ju7ppz c8a3gy 40yovm \
      c9lkpj 1q5meg 1qcbp9 59ceyx 8w582v6 8tgmxz6 79pilma 350g79p 2kdtzdj 2l5xuxt jb8335 r78u0v uldmtm 6t98og asjbzz 7nufv5 30vfmu5 34yjrhk 4dsvw7r \
      we7wo8 1ayc3ge 1996nud 8qi2kw 81f53l 20a3q8 2o419a 22e3hr 28gsgw 4fdtus 22beyt 42prnd 1uyloq 1u5c30 39afuz 39fxkz 2fs4je 1vawac 42ip12 4lqov1 \
      1hddud 1w4rvi 2y35o5 1zxuug 6cndid 1nrx6q 28r12m 1ym1co 29xe27 2wr793 1ql0cy 33759q 36oon1 3tmpsn 3iosq3 2lcocb 516l4b 79ip09 5dyxyf 3ovpk3 \
      3djr9f 81udtr 2mh4ie 2xvpch axd7ru 4a7suu 8127bz 4nsgjr 0 5kusamr 5a4efn3 411m7kr 45e8c7s 6drmvvj 41z5bz1 5pb90j8 45qcpin 5rw70ho 4ty4oaf \
      3kde0nq 481tgzt 2yapcew 84h1dll 4fxpm55 43jgty3 411jlcd 58msd81 5jn5ak8 41y338z 5r3h1qz 45sx3p7 7hhghzd 4e6il59 3ke3dcu 5678b4t 2yd9mlz 5kv3mi9 \
      4fvsnno 6klwy8h -6g9fub g6x2zs heuqmw -b9hr39 -3x35rr 6jxzux 5ezxep -a9m76u -jjot2f cgx8z0 6ixnq3 ckahak -fqd4m -jui0ul -3phwfr 2koo6bs 33f3lsr \
      420gssm thucoh 1agscsg 12nivd9 12ss0c7 1eo4xgz suwhup gm4lcc ccvmd6 9gnhay supohj 1ftetvq 146mqjb cdcr63 h8921x 9ldfvj 2vewkn2 29ktlhl 3nhmdjb \
      qnn10q xw62bx 16yri9z 3ymbqep 6lyrx79 594m5jd 1nkkop1 26zwx4d 1bcfyko 4l1km9g 6sgq9j1 4qjwu22 1xk1ww3 1zvn4pc 1ciz5bj 5e49gns 7wv1dy3 5qfiftw \
      28odhn0 2dslbvi 1mgplxp 2hf1v3w 2mk6zjy 3vwunoa q3t5ut 14uirgy 12mjluy 1ocylji 2k9agvb 1lx1u5a qg7b70 pdohuo glrzan 1lgesgc 5xtro68 5ugvana \
      pi2jv4 2lf0ngo p3ngu4 a4pfumj au9w29e 4n0lt8j 4adl9kw 1yp3876 1u2cps8 4tg8dcc 6990iid 3t16s9b 20xeby4 1lm60zc 18d6lsl 9bdiop 1tmr8s 9bcsar tw44j \
      tw1rv 48qj9r 744j38c 6yjiy3w 6itot9j 2ejilv1 27ceqvn 2942dfr pzzx06 15wolod 1dh5i8d 9a5xbv hnwaq5 ayijhc hcng8i pp9pgi uaevbd 62wfb7 am4cbf \
      75yxn6 2z9fne9 2z6guz3 4bv19xh v1n4p5 1941iam 195agfa kexiea bp8npx mrg5ni 4cp95i 4uq06y 8gu26l eeza7n 1x8k35 eqkmxv w48jk wu2d7 6u4bmz 9d5uzo7 \
      9mfwoxp 6zc7ftd 3gxnxbk 2l4sqjh 2imzw3q s408g0 1axm2nf 1g46mvl adipej j8h6ol biriu9 8jsoft 96padq 1vravz 2j4tym 40mrew 415d72 26foko 1hxhxj \
      4nobm7 3ijs40 3dc7gw 1xmaaf 1t1wlm 2odkxu 22knmj 328a5i 2uaxiy 1rxlk3 3l7oyf 385lyw 1gzblj 1ruw7m 1sfz6r 7yssm6 2vs529 1urtgn 1d1xhq 1d95ri \
      5fctyt 4g9gat c7uic7 3vksks 2rej3x 2qlfcu 2fuuh5 3n95sx 6a8205 86zfvb 7n1uwu 2bwz7c 1rrm17 2pihr5 57mk6p 89wb8c 44l20d 0 51e8lbc angw5g6 6hh30k0 \
      6cm8v2d 5ma4d2u 40clkcm 4hz4l7g 3bnme04 cki2vfv 6exgchl 525elfn 6n5pizc 3gnmbqw 68x3hj1 4bkacny 6i9z0zh 6hh3dl7 ao3vo5g 4pprncc 40cbvjj 5gixs5j \
      3bq0w4q 5tzegof 98t1drc 529ttqn aco6iq9 3gkw972 4xpwrig 4bjq12w 5vva3tw -fon6wd -lqnl1k -txqqb6 -e17kmm 7s0d3h 81laij emyy1v 2okllh -1omosn7 \
      9e0uu2 -mskxn5 -86mqpk 91xg6z j54eg 52u8w0 40r4pi5 53r5lc4 70qj105 19rfy55 27weh1y 1qxwjn6 69exnvn 7uaxkip 4g58vdf 2na5h3g 1voy45q 1i1v25m \
      4f7hor0 7y2gwx3 6jsh61k 1uve99c 2r1etf7 1j4acoc 54499e5 3zkeqxa 72hihw3 19ekeq0 1qra6gp 28hfhth 1bewl65 2a5q5v2 1ldtdyj ku3v7z p7tz0k ejws1b \
      1kv7a88 5p3xjm6 5mrrg0q p3i2wf 2hhn35b ot7bd9 dthi7b0 e2gmqd4 1fg500x 6mqdua2 oosumm o91sfz 5r3ehj 83tcfr 994i0i 20msl7 38u2ef 2awy5t 1ah4dvn \
      7j9lsel 712pkm4 m33xjx 3c9mxbc klsddx 5wh86vx dqdcvbg d8tcb77 2gqsc5h 5j5atzy 2dlc1oo 6y6wcrm 6yksz3t 1qyf7t8 337lfz4 rzfk60 rxvngd 1riuanu \
      2hdkcl1 1du8mrk s0527s lyza3n fm6fbi hzbnjd 1274185 16bovc3 6z0npg geurpu 7q520f i0j9pi ie6lps 1vwvd4 8ni569 wmbh5 vy455 cr6ja9i ce5pwrr 8eaayh5 \
      4pn8102 33oh7u4 36xtv6g 10hwm77 g9jtas 13hluq0 6fnrln 6yndm9 fmfeac g7v19d 1vjful gkczhx vlqj0 wa3bj 7r1x5v d5yd3ms dh9heso 9d0r5zq 4xfif0q \
      3i61suv 3f8769p 9ct1hu fld4yt iepawp 3d4qrg 6mc82s 3yzy3o 19wxv7r 1yjuoo6 2n6aq6o fb0i2v vq639b knbqc1 2er7vgu 16a20cq 2ibmfnd gpz012 hepyh6 \
      zq0joj 2nuo84 2grrgh 1nfy61 481z1w 49k1io 46j2l3 2cgsm6 1rhq7q 7zi83t 1xo9zu 1w39c5 3f5dtu 3eyhoc 4jrgko 1qvbze 1r4q1l 2rgx3a 2a5p0n 89fovs \
      3oa9pz 24tkfr 327l6h 1sqjz8 395tw5 2ejhnk 2dug2e 5o0b6i 28074x 47tdiu 1xtahd 6ym7ul 169uwxz bc6ujs rhaqbn 4gr4on 2elmn2 2m0f2m 4ro6m7 x8uxk2 \
      729dbp kisf02 a6yfb9 3ftscp 2l3wqd 2ow63e 0 4xav8rp 9yjfgpy 5eh9x8y 8eoyl8n 5p8ganl 3axj9x8 5e56o1l 3xsp1n9 51tefer 9vydk8j 5vf3u9a 7d7stqw \
      3hnif23 60qroir 485mma3 637oxse 5edbsgw 6knjcta cfozv4u 3avbsb7 4iji5xl 3xsvu19 5ip43ch 79rk0bq 5vfyyth auxdj8v 3hjr84k 4vq64yk 4855v1l 5q9a8ct \
      -kidi5i -cng7qu ben27d -1fwrfj8 2hkf1b e3ft65 86qt50 9ezzob -js2r4z -rvjpa5 -u6p14k -492yg5 8yi1k4 286om8 6e4r4w 3rb0fao 4hsjft5 6b5i9f9 15r9wr2 \
      1y3pqcm 1mmk6id 6kkg62p 7ug8ytp 4npkny3 2pat3bx 1wz8yn4 1lruphl 5fkzu5h 61p1bm1 1bsr8jr 2kcddg6 mkg31c k9x8c9 a7g1lj 6g7pq6 b40dh4 2dcr50 2kx2pq \
      4313lo 1eef9yx dvmlqmw dnlmy7k o6b17o 6jsugay nsbohv 5mwlz9e 5q29nkt 1sz8c7o 2g7weog s91uyb rtgvxt 1th63qk 2sznqmj 1r8z60h ssa7sb rt113p i10i9g \
      3eo9mo7 3mypmyu 5gu0hu7 znxcxw 1l83ckx 1hlor7w 7neiiz7 9pan6oy 60tfmsm 36bazeb 2hzvc55 1yyhgxx 5wadt57 ejcoeuj diz0okd 2ivef5w 5sgbylo 2cjzxcr \
      6n2rj1q 6ov559e 1rdf1ow 2xzlgkr s3erm3 rvwfrp 1rvvy4g 2jw6hna 1hux5pr s0551m nlwy3g gevdeh pi96xd 1ppwfmf 1svxiyl acktps qbsm7f avp6p8 ins37w \
      izsyen 1v1xle 8ywb2k w8a25 vnvkl cb76dd1 cpmj8gr 87ppm6v 4pi6l3a 353jato 31j6j9s 22i7cjq 1b2xwga 2tgi0c7 fq69yd lezmqw xw2m3p hglis9 a8v2ou \
      kfr6tu 3ps0kv 4cl06q 7euaoj h8gkbc 1wr0sh gv3qvq wwmnh w74n0 82kwe2 d6amg71 crfxsn2 8xbp4i6 4tmj7c8 39mlrsg 3dfhvbt fri4h2 z7mztg 11rx8f3 695mo9 \
      ezjq9y 6pjpzb 1dl2ggc q4x99p 1ic5fw0 9yq6ra ax3wbb kps6wk 2kflqv d4ww25 1vp394 2bao70 40gkew 45y6im 4gllk9 1lq0c3 290qy7 1yszyt 201xqg 3kbcpv \
      3hxbv3 4gwnnr 1ns0u9 2706a3 3aevx9 23yjof 3elkyw 8swwpm 2aabuh 2lzteb 1hkvjy 1x2fia 2u8992 2uwrwl 5zndgd 1x4ffi 32rve8 2z5ucu 5nxjnd slbajc \
      af5uoq 13y21jc 4w8g6a 29dunw 2jbvob 3xdrai gvuqx0 hh7gtu 725c4g t7fswr 3b4cul 2g7h2m 2hd0me 0 936dxsd 5uq4vcz 3g347rx 65e63vz 4o6ehpl 3gmbrn3 \
      a28f9ey 5s280ll 7fi3vfv 5ywjb57 4e5do1u 55mo2v8 3j4z4fi afqsj78 4za47xa blg7hlc 3g0qyok 4k0llcs 6i9zqaz 3gqcf55 78mky0z 5s24utn 9ywg9zg 5hq3tfi \
      4e6606i 6habg6h 3j7eelj 6p50r2c 4z5fs1g 6afe27l -1g05r67 5kudzm i2v81o -kmwbw1 e0dytj 75xa1 -tdmb14 -kd0yvq -n6j7a3 4vdc51 3k5r6 88q6vv -9tquor \
      -mjjn6h 9dvsei 88rqei 6ammk3 9imx1f 25nrtt 2hnv2q 39ew3h 1jd88oi cmv7fdm cc64nbm qdyugh 5vout2h prmmp3 5eby6tk 5eca22n f501h 2p29yif 7k7nc 7k76q \
      4urmwj 4pg8y8 49yz5n 1nfzvs 1gdcos 1i0i3w ff4yl 6asud33 6at4ajb 7pavu 35an0dl 7pb7z cddo8jy dd6uw59 5wsraad 583iexm 2hvdf66 2b6lcli 63nzjv1 \
      9ndal3z 7cjw1y1 2jrb3ll 32iasqm 1xvrfum 3qkfyb2 3k5qcjp 5m7iaoz 113d8k0 1jqlb2y 1mixk4h 1wh774c 32q3t5p 20ijn2v u4dwp7 vwbjjy jq6d5w 1zzgd7y \
      7evw81n 7d5ohze vt0lqi 395p089 vllool d9wlt4q du2l0rm 5yk1v4s 5jxprbr 2hrfkwv 2e4lin3 71ogbyz 7jxlc5i 1cphff0 3c43hvd n2929j liipyg g075dm \
      a0uqsn j96k4v 3jjik9 49fpqw 6t02g8 1czj52d 201pc82 2pxezcj g49s00 w801km lwptic e836g3 413nli ebk8vm 1rcxp4 1rsers 694fdn chx232r c6i08di \
      9ghpkvr 4gjfsz1 3dhssp7 3gnot7c r1l1cl 1foisi4 1jzrn6s adhlv5 lhalih b8njce 124lib5 i7x4wn 15xiu9p 72gt8c 7runxw g9mix2 h2c3yv 1xrbhp hg4tn9 \
      wnpdz xe3zl 862h1y clnws20 cgfcgb8 8llo0vc 4nw5mka 36ktfvq 37wzxtr 19qblwp 2gsg1b0 2lqln5q hseaqf 10go9st is38qu 2qm5d7 5ve8m4 2cd428 4ik3tw \
      261d05 23c512 2evroo 1nwagx 4pe9nx 3c0mdi 3alblm 1voqvn 1xekdl 7crpfg 1x4f72 2gb7tu 930oxq 26uhlu 3i95f5 29905x 1pinfz 3jjr1p 26q0qd 6opzgq \
      2gqlri 2amlim 2x9xrn 1x5oqw 4xie4o 36ffx6 zq7r1u 78rm69 3kmqem 7h503m 3g8xhp 6payck l26ffy 7kujk5 120jx1g 4empe0 379ee6 6a5nna 4ft1md r4ct6q \
      9374f3 0"⟩

@[no_expose] def shapes : List PhaseArea.Shape :=
  (PhaseArea.decodeShapes shapesPayload).getD []

private theorem checked :
    PhaseArea.checkBlock PhaseArea.arcs blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : PhaseArea.Public PhaseArea.arcs // b.shapes = shapes} :=
  PhaseArea.publishBlock PhaseArea.arcs blockSize shapesPayload pricesPayload checked

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.B15.PhaseArea.Block009
