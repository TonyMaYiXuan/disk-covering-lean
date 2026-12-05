module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.B15.PhaseExtra.Wide.Block050

abbrev Row := PhaseExtra.Priced
abbrev accept : Row → Bool := PhaseExtra.ok
abbrev blockSize : Nat := 11

private def shapesPayload : CompactData.Payload := ⟨1377,
    "b 1 2 2 @3,6 l 0 1 f 3 0 f 1 g 2 0 g 3 h 2 1 h 5 i 2 2 5 6 i 3 3 i 6 j 2 3 j 8 k 2 4 k a l 2 5 a b l 3 6 l b m 2 6 m d n 2 7 n 0 f 2 8 f g o 5 0 \
      1 9 f m n 5 0 7 8 f m @e,3 7 9 g h o 5 1 2 9 h i o 5 2 3 9 i j k 5 3 4 5 i k o 5 3 5 9 k l o 5 5 6 9 l m o 5 6 7 9 0 @3q,2z o 5 3 4 9 j k o 5 4 \
      @3q,2n n @7,3 8 9 g h i 5 1 2 3 g i o 5 1 @3j,i m 5 5 6 7 k m o 5 5 7 9 m n o 5 7 8 @3q,2g @79,7 j 5 2 3 4 h j o 5 2 @79,i n 5 6 7 8 l n o 5 6 \
      @3q,c j @3q,22 @al,n @3c,2i @al,u @e4,m @3c,1y @l6,s @dx,c @3c,20 @kz,d @dj,u @6o,25 @3c,f @o4,l @6o,2b @uz,16 @nq,h @3c,25 @6h,7 l 5 4 5 6 j l \
      o 5 4 @3c,h"⟩

private def pricesPayload : CompactData.Payload := ⟨2303,
    "5fwhzoz ayqyjop 5timhay 88oxspo 5tfxxqq 7r9np66 5zdum6t 488q2bg 4wla8g1 3mcue4s e5n29bu 770yvpb 3mggm68 5rntkhs 488ddjg @a,1 @c,1 @e,1 @g,1 @i,1 \
      @k,1 @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 @l,1 @n,1 -rx0jks -rv3qzg 3s19rd @1,1 @3,1 @5,1 9t52pi ail3ed eudfp0 ejpsdk -2y1xaw2 @2,1 @4,1 @6,1 @8,1 \
      3ig231r 3llb2hu 5g6iozw 108h7d0 1k7wbnf 1iurng0 8srq23n b9dh7td 7a0aqhz 3mh7r7j 2zx6j7t 2cbzcmr 6l8f9gp 9qywhxv @2,1 2svbjve @1,1 1w6jusn @a,1 \
      @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 @n,1 @p,1 1x449vn 30e3ymo 1y7r6nd u8ot94 uq15xb jl8s9c 1xrhm7q 63h11kv 5yp45dm udsv1m 2li6ee0 tq0321 \
      fa4nk9m fdxou7n e4rzf8 7kivs1w 701f5t 6yb2j6 58w1le @1,1 77dbkj 1jzy3a 24w5et @1,1 @a,1 fdxou7o @e,1 @b,1 @d,1 @c,1 @m,1 @o,1 @q,1 @n,1 @p,1 \
      @o,1 @y,1 @10,1 @12,1 @z,1 @11,1 @10,1 9uh2su jvg3oa l2w86o 3uo8cw 88vvtj 433eh6 hj3dpv huntov 1vdki7 8eez48 wabeh vpe81 duja8yg exab16f 9tappx5 \
      5cton4s 3snd9as 3iski4y 3whgtof @1,1 5rhv081 14ejtlv 1nod6go @1,1 @n,1 @p,1 @o,2 @n,1 @p,1 @o,1 @n,1 @p,1 @m,1 @o,1 @q,1 @o,6 7pro15 b526at \
      egcm0h 2kwcgu 4u11iv 3cj2qo @5,1 @7,1 @6,2 @5,1 @7,1 2aszhr 4le6no @1,1 @3,1 1jebkj 4uzphk 4h1oi8 4f6dcj 2x7ucv 1f2yru @2,1 @4,1 @6,1 @8,1 @a,1 \
      7u6e9j @1,1 1ys9vd 22cbes 222tc4 nobtcz 8tfwyg 1vr1rr 1tkx00 @2,1 @4,1 @6,1 @8,1 @a,1 @c,1 bkax90 5mczxg 481zna 17vbf5o ywdk2q 7i5bfo 3wultl \
      @1,1 @3,1 @5,1 @7,1 481znb @b,1 @d,1 67fmzu 0 40kehop 7674rbs 3v22920 5c66607 3iopb91 6mr39m2 4ph5xbm 3a69609 4uqguwg 3cynt67 793jeot 4pkq24p \
      2qghzq9 4lh43qk 39t8jyi 5k7pc6m 3uzm7r4 5ejkvu1 3inogpk 4ra90y7 6u613fk 3a6edjc 4s3ygpf 3cylqej 4u1igyn 929o0cn 2qeod4c 3tfxtu8 39t3fma 4jicp7r \
      -grpr36 -9vrlte 7js2i8 9xkhsh ddveqx -sdtv4a fr8ijs at67yf axle2b hp5f4b -1djc7v0 c4q18l gyoya2 bsgfkx f58jju 2lk5c43 2c9mwbz 3t5cna6 p13q9p \
      10ox8ff 14qktkp 5mpd2zx 7vjaw6y 5ds8qf0 2cimr40 28sqo5t 1lri6s4 4kses47 6oik189 4ibo2gs 1xtofu7 1ws2rzo 1b4hfto 5pk3bz5 65w3hlr 1f9oy2o 2na0x2u \
      nrhz2y m0ixlw 93mw90 8s3zl3 b64rce 2r0xrq 3djika 3hz1lc 1ihhaeu 6k7z86g 64mwxll p64oxj 2txbu8o nichmm 49by9hm 5zhw3iy 44prig2 1ruezb2 1px7v1y \
      1825e47 6bf46bk 6mhk1tr wmunmd 30sgxso fm0hs1 evxjdx 6pb2db 5dgsdv 7xaism 1su11g 24ngwt 2nlua3 wp18ll a3b92ox 9wvey0q frzrqn 4s7ovtr fhxbm2 \
      4x31qe0 51worla 1clf7om 2717io4 lorv9p l42kz4 1cyzzu8 2ads06s 1kqydjc lg4q1f ouqp14 ervknq 9hfiey g8jbt8 i6qu51 3i9be5 6q4c0a 3xf94b bf6629 \
      bou77x 1sled5 5czopz ubgyz tmebu 9ah5shj a1flzwx 7vi3r90 3ffk4n0 2wmd7cd 2otgi0e 3a7hzl6 3p6uhxl 54xzyzl 102ygn7 1kgau7a 1e3p4pc 1a06fxe 14rhlfi \
      1v25in6 c6vkzy hrqhp9 k1zrd3 ts26ya t27cza 18iri1o 8df53w cimsfc ctrq7y 4dk3e5w 4nmppxt 6g4xyig 1be19r3 1xtkqk6 1tmjctx q5wr1d ooody4 145q0j9 \
      73hiwi aw54z6 bjmrhh hkiftc bwt81k m18mgh 428z4r 53eutm 7ijfwa 1y6mah 3cujp7 3f33df 4j6cai 1wffi9 3zrnim 38gnk2 3btmsm 4prll0 1hat29 2f3dr7 \
      3ngqid 3xmdl2 4a74p0 1dng2p 32j9vm 9wwgct 21n7rp 2nh5h2 1uo3fy 7d6jx2 9y33ul 1nnhfb 1lj480 1jnsx3 525bpf d4cvt7 1vnntv 1k8nte 1d5btu 49tlhy \
      452l4y 3b3k12 ax099c 3kqm7c 2h4rzy 1vhk93 26il1f 4e3anr 8385uk ad19uh 2v9ue2 1uimk2 2hngbw 2gwt1z 0 99n2l8u 60weqcz 3fr0rma 5qzubwg 44slfok \
      572tjex a48d7c2 5uwq2eb 7dzy3v7 3qwezxy 70oxdcw 50kqjm4 3maxv4t 9kb1q4r 4ygb2af cs9ym9m 3fot4jg 4rj21y6 44sn3s1 5s4hd37 7dee2gk 5uwtu74 a7z0s9y \
      3qsuysr 51da168 75ih1ts 3mdjny1 6minmgi 4yck38e 6esacg8 -1pc7a8s 1o6au7 dmyk7w 7jmvhk 7eujfs -lfatnu -ro72u7 -l39pq8 -s5azn c1zkbu -u59h2y \
      ctu0e9 -4hn9ff -ejf019 alnipp 83xngb 5tq0mm 9ax8wi 216o0p 2bymu7 38vinb 1hiep46 ebu8m4i e27gzh5 pnwpx6 6qs0d0s p6nmsa 633r5vj 66zxmm2 1te169a \
      2o9z1xs sqe1k6 s8bt8j 1tv7hs1 2upppkd 1tiefvb swfisp sqt80q ifl4eg 3mdcs5z 3t04o3q 5rjxr6n 11lwh3y 1nvg1mk 1kz3gjh 7rixki9 9v2blhr 65oyucb \
      37wo3xv 2jxd8f1 20db8wx 5zu3pzp det6xkx c7ugoyg 2jj4wlx 56j26mt 2bdwmvl 6ln8fbt 6lnduux dmhxk 3aq91kq 6t20o 6t1v3 4n0wik 4kjx0a 4aifln 1kjiff \
      1gb0m4 1h3awi dtd84 6uqiiks 6uqlm2k 6whm1 3f9tsc0 6whp5 bvo4b20 civw4h1 5wqp9nf 4wp4x4q 2fwb1we 2bddma3 744xuub 7mtmvwr 1c6krgu 3djng9h mv46a5 \
      lb5eh7 gj4469 abpx59 juhq0n 3nklmd 4dyqw4 70wc5t 1b9b4y3 1xjwovt 2n1r2c4 fij869 v7ckxp l79tl5 frno5q 1x7jhl ff5nnn wyi61 w8dk4 7cdfjs dt6jd2s \
      d7yimfz 9rq2fb4 4ym2e40 3icuxy2 3nzovqt fzbu30 z02f1d 11mtjcr 6b8qc0 ev4i3k 6sbwc9 1jqnsue v26zo2 1q1ytd0 bmpuvd cy5cxq n8j2p4 fp3j7k 40jk01 \
      fqkht7 1s03ob 1s63m6 6yvfvs bvbpzve bgoj6ma 8iwi2i7 49rdinc 32fh3yd 36cjo4o 1c2xrzb 2ll54cq 2qg2p8c iqne1v 12dc4wm jpofw5 2d462e 403sq8 44jzt4 \
      4f89sc 1l10pq 29jhko 29a4of 2b4uov 56wjgs 25qsp3 4ojc6m 25kn4j 26gheg 7tpznv 1r6htd 400gl3 agxnos 29szry 2hie9x 1lqzan 2mjws6 5y4ic5 272dzi \
      5ze0sl 1wy43v 4aetb0 5hruvs 1ywsw6 2wpls2 22tunx 18mp88j 594ta4 2zh53y 7jnk88 4g0o1i byelg3 fu62ej 5zl69z upi5pk 5cmzn6 6cplpd 38c6hu 4lm4k4 \
      vh2zsb d741bb 0 @5m,1 @59,1 @5b,1 @5d,1 @5f,1 @5h,1 @5j,1 @5l,1 @5n,1 @5p,1 @5r,1 @5t,1 @5v,1 @5x,1 @5z,1 @6g,1 @63,1 @65,1 @67,1 50kqjm5 @6b,1 \
      @6d,1 @6f,1 @6h,1 @6j,1 @6l,1 44slfol 5qzubwh @6r,1 @6t,1 @61,1 @5o,1 @5q,1 @5s,1 @5u,1 @5w,1 @5y,1 @60,1 @62,1 @64,1 @66,1 @68,1 @6a,1 @6c,1 \
      @6e,1 @60,1 @62,1 @61,2 @60,1 @62,1 @4b,1 @4d,1 @4f,1 @4c,1 @4e,1 @4d,1 @4n,1 civw4h2 @4r,1 @4o,1 @4q,1 @4p,1 @4z,1 @51,1 dtd84 @50,1 6whm1 \
      6whp5 @5c,1 @5e,1 @5d,2 @5c,1 @5e,1 dmhxk @5p,1 @5r,1 6t20o @5q,1 6t1v3 @5z,1 @61,1 @63,1 @60,1 @62,1 @61,1 @6b,1 @6d,1 7rixkia @6c,1 @6e,1 \
      @6d,1 @6o,1 3mdcs5y @6p,1 11lwh3x @6o,1 1nvg1ml @6z,1 @71,1 @73,1 @70,1 @72,1 @71,1 @7b,1 @7d,1 @7f,1 @7c,1 @7e,1 @7d,1 @7n,1 @7p,1 @7r,1 @7o,1 \
      @7q,1 @7p,1 @5v,6 @67,6 2ll54cp @52,1 @51,2 @50,1 @52,1 @5h,1 @5j,1 @5l,1 @5i,1 @5k,1 @5j,1 @5i,1 @5k,1 @5j,2 @5i,1 @5k,1 @60,1 @62,1 @61,2 \
      @60,1 @62,1 @6c,1 @6e,1 @6d,2 @6c,1 @6e,1 @6t,1 @6v,1 @6x,1 w8dk4 wyi61 @6v,1 @6u,1 @6w,1 @6v,2 @6u,1 @6w,1 @5o,1 @5q,1 @5s,1 @5u,1 @5w,1 @5y,1 \
      @60,1 @62,1 @64,1 @66,1 @68,1 @6a,1 @6c,1 @6e,1 @61,1 @5q,1 @5s,1 @5u,1 @5w,1 @5y,1 @60,1 @62,1 @64,1 @66,1 @68,1 @6a,1 @6c,1 @5z,1 @61,1 @63,1 \
      @5t,1 @5v,1 @5x,1 @5z,1 @61,1 @63,1 @65,1 @67,1 @69,1 @5w,1 @5y,1 @60,1 @62,1 @64,1 @66,1 0 6yp51fv 4607b1k 32srofm 4mrzo6k 3byyasp 5c7izzu \
      48y8c1g 35f487r 4x14okl 3fvw5lb 4ir0uy8 40qh5k1 36hqq3h 3kro2e9 2klclll 5usap5y 32sssom 49z51u4 3byuar4 47u498k 5wxuarg 35f85iy 4o3pkt9 3fw0e28 \
      5gyw4fa 3a964o3 36hun5m 4e3pk4d 2klinhk 455991q -11g1bmx gas82t 89jkii 5mfw0e esagl9 -m31wr5 9gocrg 4jsfgl 340xpd -5f4601 -3ri33g fk4b6r 7ehwwo \
      dilc5o fngilr tojyk 10izcg 187au8 9ti81 emg0b bvsel 1aj2apz 56ydatk 4nmplat loq544 264patf jg1255 5hckcwe 58mfcxi 3nf566l 1zy2l6g 1bwt1ho \
      1e4lla0 3nfhuel 4g9w948 31kxwp6 1ghrp0s 17rm90v zw20wl 256odq 1wsnu5 2kt1yf m8jt2 qqknk tzyco 1luctrk 5t36z73 58a23kl qkh0kk 2ehb9zi nxa3ws \
      4nf1vhu 622icqb 3s2zyxn 1xzx4ax 1kwa1yh 17oiqaf 4fqsbbh 5uge57q 45htluj 1sou4x6 1ojf6ac 19y9nxh 1scbg48 27jyhno 2x7kcds kjqi8l xllb1p r6anww \
      z6zu9t 1dswix6 ufvp12 f6m1qb d4seuu 9a3uvb uep0k4 4h1wiyk 4d561d9 e1qoqz 20lkktt dpgqv5 78duaqo 7ph7oc4 1xkm99c 3axzvn3 vs46zt ttmup9 1w32yem \
      4lgqewg 5gy1ol6 q63dtv 23p4aag v5c1ek 1d95wl 17my8g 1upyja dgrwi i8onn kl7op 30x3jaa 2icarrx 4cf8ybd rnxmoo 13qauux 1bwfdkd 2ke5hc5 2exnvhj \
      3k7k5pf q48lfm 108q970 12in6hy 1wl11o 14r3ko 21i64t fab6x gdsjw rkkyc 161w0c 6nhno 16gl96 32gy8 33jkj jl3lc 6vsfux2 7pp95zk 5xhfd2p 2l48gi8 \
      2884jat 1zl1jvt k8xnd f3gjo f5n26 o9fyg 7jcj8 fdjwz cs9a5 boy53 7l7nl 5pwyp sikrh 127uf7 j95tu aqn1e 5n4np 384dku 6mz8h1 7i7ko ar76l 7ak9d opcqt \
      9d3g6 4aaff 5qatu cp1lr lo2wj0 37b8fp 60csv 4zutb 5pgnc 2zv2sc h67ab ec79z 9vr8g 5fe4s 4j9z4 4zw95 b47pq 47huav 22tc9p afxrp 5qz4n 447wg 5el0k \
      aofmi 0 5c5a8od 417iv4f 2hys7uz 4kopxz4 36tyiap 3afbert 5bmrmur 3bhjqpq 4i4jz4s 38xfal1 5sgi6y7 44bqs4n 2zai5g9 4mn4p9g 3bd6vbm 6woepgj 2hyo90g \
      3nx0kdk 36tsuum 40vomcj 4g58xls 3bhd6hb 4iozetn 38xdw2c 4cu1t3x 5mt6nq7 2zaiwki 46yh241 3bd1ds1 42c1uov -udz3h1 ersc08 b4k8ap 4a9su3 euouwh \
      -4xako5 -46pn4q 6y9407 6xwaun 8zktew -qz1cfw g09xh4 8iipew 5ibvr5 hrkmea 10p5lm rmx5n 14qkqv 9nhqx apqpg e885o 1auc83z 7otr2cp 7fxpndf lx2twe \
      3hdgjlf l7qkqe 4wohef9 5083xk0 uqo7gp 2a54mff eail5d e0e8g0 urxojw 1f676x4 10bpvyp dbcwm4 fpsogz 9ga4nn 27pjkre 1r789cl 2x4m5oq kb5zve qsbue9 \
      xs7zud 41y4wyu 5qm1h5s 4d2vgm9 1n62h8y 1roj467 18zex3a 3ldeu3x 562fjhi 3mfcq90 1hzm5rf 1ifg644 11uei28 4tk8y6t 5occ436 2eoizjp 24c7rqb 124ixjg \
      wds55w 1swm20 1squ92 2cf55d jmpah pj6in plggt 1hij3al 57cfhze 4ktplmi opo5bx 2446npm lqq6hg 5lwsqj4 59brljo 3g1eljl 226r6x9 19kpmy8 1clrmfk \
      3g1xlq9 3ztoo3a 2d5jype 1ejerfv yowdea tx7vsj 24uyf24 167d7ru 2jgl9d0 fep6yi ic2plg xe2ug3 14um00 6r2qv 14dg9h 34v9r 33juy iqvy2 7uhodjs 6tk0u68 \
      63u65vn 2kr1u74 206hpa4 2b1c6ot xjwos 1gsb5q 1kqqie cdmje kxm40 db0wu 2ken3h8 387am92 46abhsn tx3d3x 1cnqqaj 12p0rr9 81gm2b 64k3t7 ao9zkm 1ze0f0 \
      2mruec 3gdpn5 2e41gyi 4szq33j 5y90yvg vgxunl 26asugv 12z57m2 amsv2 fwgdr o7cqf p5xrz 5lyhg 7mu10 ghunw igp4j g0nx4 6tgxw j7p3c eoy6a eg3r3 ureas \
      642dv 2b8ziv iowjcm 9o7f1 5bwkx 4mkbq d6wz3 1ygm15 7aotp 8bw7a 729dz 2h8993 946fse 5nozh 5i95g 6c0cr x2yek 8fgpf 4twus 55m10 62kxy a6z1z felik \
      ckefl ql83x 9ijmt 5jbmg 4f58g 63kon d5lf2 19mkld 0 6fwffsb 51so1t1 3nn5lsd 5ty1cvm 429wam2 60fvnm7 4repluh 3ph4qzn 4hxhwnf 2nxn5y6 7kr1ahx \
      4dw7yqv 34zxs1p 6yq5je4 41p5aqx 6wkikeo 3no70jb 5mzilp1 42bamqw 6rle33r 4orswun 3pjx42g 6d5pdno 2nxiaqp 4fzkgbm 61yy4eb 351owxv 58iyiyy 41m7aie \
      54is9g6 -mj7mwg auvmu9 7uon4j 3z50wt -6gn551 -hc7gzn ev4w1v -4tnuch 6rk82j 9m41w7 -110eacr hhlusd 40cquz -5p4q2z ekd9u2 elvesd d9ouu6 hc431u \
      4abzn9 535xlf 5ln0zv 1odhls2 6nl8n3j 64kfm35 rsesnn 2titaev pkzdmu 5f7mony 79u1kol 4ufjtdt 28xx1l4 20bqi06 1hx86pp 5m2byy9 7o91gcu 5b47ass \
      2bduxek 26v7rle 1lor4sa 1tq3613 1zmjesq 2seexnd jsthuo u8w9s4 rr6h9r 1p1qcmo 2v9zfv7 1xk1dgb qygzab upqa1d i5ltrv 1wy7twx 84prjw8 88wkshf un9uf9 \
      3nyrf8a v329qr 8s1sb9c 8s1puxk welg 4e0nfwr g79t g79y 3mq2vn 4dg5o9 4ds3mi 1a5j5y 1jpf5i 1a9176 -1u861 5m2mcyf 5m2s21b -x480 2t1t5v4 -x48x \
      9nzk2wc 8wnam85 4jdsxv9 3q3xfr8 1qyr97i 1wc1bq9 4jk1n4j 5a34sjo 35udrxd 1ui5sp1 1aagj6g 13tvg7e 3d8sq8q 2re6dbe 4qq22x5 usiu29 17cwom7 1gw1zzj \
      31f9mto 2xm9okc 47pgzuo vig7dd 17otln0 199hpxy i54eyn b1eqjk k6oay4 421puq 4ihtom 7f1wb6 sqmca3 1sizdz t5fu24 v2lj1 vimbp e1cbi5 7cfa60h 72rx7z8 \
      3rtbw4w 2uumvcx 1gtrf88 1its9us eg6kon 4042ol e2ew2c 1s180w 1qc7db 690jvb 8449kp7 9mm2clk 6yw4guo 35tbjey 2pr2mls 2adsz77 4dam8b 3flf1l 3b2zp8 \
      2e1gdl 1qwjjc 6204de 28z0uk 2b6no1 2fxm5w 1iuohw 50qz4p 2hs8qv 2bhroq 6g5pso 2c3jb6 6n20td 35akqf 1ltq8m 2jt7dv 1rb8fh 56ib3j 2oddvl 1fx6be \
      26pod4 1ltj8f 4jdenp 4oima5 1qrk78 4z5ht0 2gk5ze 74esiy 2ho28v 2zipx5 9e7ytz 507eqv 5d8373 3jev28 3m2mwz 4el10n 3qtcj5 9vm42t 2r7alt 4ewim4 \
      akaoq0 35lckh 0 4x8to4n 9x4o4ty 5tsmebd 70z35ts 3m9lfys 6q89dzv 4v3vpc3 3hlevqb 9dvlyre 4uyb2u7 8tqot84 5u1tyc8 3bwp6n3 5mzvgg4 41padp6 6thnc1z \
      5tsr7m8 a1x5fpz 3m66nxe 4v58sqr 6wfvk2j 3hnxx3i 6djsolf 4uuc8b3 658q7my cisn6dx 3buip07 4mldnv6 41pcksr 5oeh7oz -ic67gu -qifmim -klxpq5 ehh8i \
      czd2w0 -scygl6 djezgt -3iq0bo -e61erh cjlrj0 -1ltygy8 28qgcw dy8p0d 7iwelx 7lkqwe 3qppslt 43mci4q 632qukh 13nt29w 1shxux9 1muxmz3 85w01m3 \
      8xbuxgm 5k1ra3y 37u02hk 26ui19i 2043od9 5jyzilh cylb0ew czn0jft 2a9jgrk 5cdn06f 2ag6t8l 6bq6i9h 6bqc0f8 bfk1k 35s9t8o 5pmxg 5pmsh 4n0wp9 4k1trz \
      4al8xe 1kf2iy 1g7uuy 1h5xwi bndee 6o5c7yk 6o5fdzn 5tjku 3bzs4of 5tjnm bxsi7by c7zx1it 5k88pdr 4wqds3y 2ac2j1j 28fbfo9 6i67yxi 6xinri8 17va1e2 \
      32r7pqn kqy2hl jh0bbn 7khxg7 5fbda2 8fiq5i 1x01w1 24uug9 2z87kh 1c49xo2 e2faklg dw0ahv6 n3vx6x 6o48iqk mtcgnq 5zgfkxs 6324g8h 1o4r5xw 2nf05fy \
      qmohyk q6wxbf 1olyna2 2l6nqbz 1mp38nb qkv4v5 pqntww gqq5dr elbpqt exf3t4 1x2qdo 6xfstr wsroh w272v dzpe4vw dt11e5g abe9fp4 52ghi1h 3qj4oq3 \
      3sc6qgj eaa8hn 40tfy4 ec3g3j 1rdhbn 1rlim5 69un99 cz95iye bs535m1 9jzmg6x 4gf5qus 3a3musl 3m3sx1t 11r3ynb 21nncby 23kqtoq evdimv trqubi f9bqwq \
      1ndrs8d 141r2e6 27no9tv da23jq hta60h qev8pr eviacz 966cmn hbo1uw 3aptsl 3u9f8k 688szy 2as14q 29ty4a 2cal6p 55hw1b 24f0rc 4izh0i 253icx 25u7r3 \
      96ee5h 1rw90x 2bthx0 3y27i6 42pf7a 4b40nt 1l8m18 2l2poq 5rxphu 25qrda 5q0kpu 1v8w0e 41966u 5k197z 1xauj6 2wcve9 222cn7 3uuzr9 9mi933 29c4xt \
      2gpkuf 1ko1ay ahrpqs fsnjux 5qlbpa qy70hi 4v4yim 5f7ahc 2zgmt3 49iwt0 rwrrsm be74d2 169gjn9 4zc9ke 2qjm1m 6fgmhw 47y64y 0 49r6gwa 786j1p4 \
      4a0k04i 5dukl2l 3owhe12 6gxrzt7 585p05r 3vabh8i 595k0fw 36rryfc 5ymj9b8 4ffgy2e 2mvh24s 68k7wb4 3r1s602 57ojgb3 49yi3y3 5tta1h3 3ovub5o 519vyo9 \
      6p43sa1 3vcbjek 6fsb71d 36pv4d2 4c4ehbx 7q24nst 2mvdbv5 4d4yr5y 3qzoume 50gqon1 -dc0oyh -8mknlf 5z4v8t atlmui c43pj0 -ns25we bjkxz1 -3cz8cq \
      4a0p3x inhuje -10hb4ha 9bw7ew 81gbzg -3zgje6 bcr3rf 2z7pse7 302upoy 4hstfno uq8ikv 1adgeu8 1a03gdd 5z7wfez 6etezmo 4fr4spi 2a03a53 1ovab6i \
      1kr7i4u 4fqn8gx 6n873t7 6e1hci8 1or4294 2fhnhsk 1mf4j67 582htxu 5z2zk0e 1wbxm1f 2dsl3tb v66huc r98l25 gz9p63 h1jjso m3eycd 55n4ng 6pkflp 6oo7fu \
      2kh6nal 685ajek 5bptvcn 14ryngm 2cj9xn3 yvkt9n 4q5j8u5 8dwrjgb 7ol0zt8 1wm9n2w 33jepnq 1qv1orm 59ad4q1 59b16hv 74x7p 2mlkdp8 3keev 3kdyk 4hikz1 \
      3nlji3 4dczxw 1b6mje 19yxec 1kf5tr a9axh 8z6dgpw 8z7ao1u 54k9s 4hiuqwv 54ksr 7ubpdw0 7t42b2m 1hy393o 3kjtmsz okaeal oo3oe1 1iiq77l 2b7t0ml \
      1f9qc7r o05n42 mkn88s eset88 hicp7e hw2hyc 1vvxn8 8eggdn wknis vvogr a25wql9 8xq77ke 6jltvfo 3ipwc24 2afqyuo 2ksr0y8 55ygywh 2mh2a47 6c3y80s \
      yjntrr 16dkjpi 2beuo5d xfe2vn 19g9k19 1nhzq0k az9id5 jjk0bw edfh9a 1s2gysb 14u4do2 1xo80pl ezirwi gapq0i pkhu08 nd1se2 3yt15n nrph2j 1tahe2 \
      1ufg44 av8a5a 6o7klst 68aa9io 3tlf3z4 2hhbgdt 1f97da4 1iw7thm 2dme6g 3vpurh 42t09c 4vjlen 25h31f 4miku2 2emhb9 2lb6mf 5oyq1p 1j4gwq 2e6mm3 \
      2fq38f 2d2ilm 4t00vr 1nq138 3dekca 9gdutq 2i0vvh 3xl4bd 1nn5nz 47rqmj 5ffo7o 1lhmru 23jaeb 1fz8n4 2sleoq 4zpebh 1q23a4 296r3j 1lju2s 8cvn24 \
      4agdk9 2oq94s 8ak65r 3q577u 3zzcqr 3jtflb 3i85n7 4ucb8z 4zmvzh 9ajasa 2umsmi 28hp9i 6ttert 3emaxb 0 7717cft 4ed322q 3cd5ggf 4ziin2m 3kgifio \
      5fsqrye 4bhrfsv 365up6y 3p7tepx 2nhnq3o 8h4izv6 4mfkexl 359avv4 4hx9wzl 33aqkj4 6zswiwu 3ce0sh2 51jdf6c 3kicpos 6okkwk4 3uy2j35 36620uj 4fs8lnk \
      2nivqdd 4gihbbo 748yf5s 3595lr3 4ibcid5 33agsod 4b9egzm -tamuzr eyjif7 8y8jeh 82zm4q -755uf7 -fozj70 g5jkl5 apvwd8 fzo1dh e7193a -1ayjeqf hwe6fe \
      af38or ac10yo hrrld2 2nskpl 2oya63 1bgb6p 12nyij j5j3l ixah5 9uh3ww 670v8jk 69mkn2r 4sfaz0 31r0f1k 4ufr12 3x8z4t8 67nloav 4espstq 1obmc9w \
      1vteymo 16tve2y 5i44pdb 7rbjyeh 5bu8euz 2aokyfb 282ayid 1ksc8m0 1yx7ncy 2bqhwtq 3adut4h lr0djf 10b0eoj ur0ce8 1if4fxs 25kzsoj 19jf3r8 ns3qru \
      jwects dyifrh 19ap2pd 4t1as5j 4o8i9c5 k9xji5 23b0emg jpomzi 93lxc41 98iydsw r0hyg7 4ejc4hp d2m2t7 cvnj9b 3gi8o7 43sfgz 4t5wfc 15b2e5 1lg7mv \
      1cedrz r5vyfm 6n1h9bh 6eux1ww d29tb3 330rwmh cm6bc9 3wxoqtr 5ktffj4 3s84b76 1n7nio3 1l8et3u 1460n5s 6nv58jt 6kzyu7s 9v6j96 38smppk 4sy10o 4v1biv \
      5blghr4 3tkxs9k 6vq9iyl 19owy1w 1n2u8f9 2a9u2qf 91r219 5njh5f a7cqyg 21y2jm 2be1th 3pgjqx 7f4gci 17ilab 7kov5e jxdwy kcc4z 3gvf5a 8jz5ili \
      9cok2gg 7b21k0x 368cq7w 2pkjr5j 2h92f4y 9cxx31 dq98bm h7u235 36rqkb 5v4p3b 3zxiff i5154w h90cht rl0bcg 4yvto4 7k0hd2 7y1fe2 55i7kcd 5nxm2n1 \
      7uoid40 1kaaics 2drqnsc 260q50q 3miwot 2mb39n 2c8pco 1a5yha wrryz 38ugb2 3cusnx 2rgay0 1smxe8 zjqo8 319fro 2ebexs 2cqnky 34kr35 1cei1p bqmvxy \
      2g9t2h uo9ax xkiqg 1e29yo fw08v6 5s6we9 11h3u6 y1een 12pbem 9nfefv 9baqch 1b3kmi 1sf54f 1guhaw 1btnm6 1364zu 1spro2 7yoyny 75aox4 2pty9z 1bcp4d \
      114uqq 1dxzyb 2bpjvy 8e9h1q 2chjom 2qlrm8 2ohr6w 1hla3o 0 @5a,1 @4x,1 @4z,1 @51,1 @53,1 @55,1 @57,1 @59,1 @5b,1 @5d,1 @5f,1 @5h,1 @5j,1 @5l,1 \
      @5n,1 @64,1 @5r,1 @5t,1 @5v,1 @5x,1 @5z,1 @61,1 @63,1 @65,1 @67,1 @69,1 @6b,1 @6d,1 @6f,1 @6h,1 @5p,1 @5c,1 @5e,1 @5g,1 @5i,1 @5k,1 @5m,1 @5o,1 \
      @5q,1 @5s,1 @5u,1 @5w,1 @5y,1 @60,1 @62,1 @5o,1 @5q,1 @5p,2 ixah5 j5j3l @3z,1 @41,1 @43,1 @40,1 @42,1 @41,1 @4b,1 @4d,1 @4f,1 @4c,1 @4e,1 @4d,1 \
      @4n,1 @4p,1 @4r,1 @4o,1 @4q,1 @4p,1 @50,1 @52,1 @51,2 @50,1 @52,1 @5b,1 @5d,1 @5f,1 @5c,1 @5e,1 @5d,1 @5n,1 @5p,1 @5r,1 @5o,1 @5q,1 @5p,1 @5z,1 \
      @61,1 @63,1 @60,1 @62,1 @61,1 @6c,1 @6e,1 @6d,2 @6c,1 @6e,1 @6n,1 @6p,1 @6r,1 @6o,1 @6q,1 @6p,1 @6z,1 @71,1 @73,1 @70,1 @72,1 @71,1 @7b,1 @7d,1 \
      @7f,1 @7c,1 @7e,1 @7d,1 @4o,1 @4q,1 @4p,2 @4o,1 @4q,1 @50,1 @52,1 @51,2 @50,1 @52,1 @5c,1 @5e,1 @5d,2 @5c,1 @5e,1 @5t,1 @5v,1 @5x,1 kcc4z jxdwy \
      @5v,1 @5u,1 @5w,1 @5v,2 @5u,1 @5w,1 @6c,1 @6e,1 @6d,2 @6c,1 @6e,1 @6o,1 @6q,1 @6p,2 @6o,1 @6q,1 @5c,1 @5e,1 @5g,1 @5i,1 zjqo8 @5m,1 @5o,1 @5q,1 \
      @5s,1 wrryz @5w,1 @5y,1 @60,1 @62,1 @5p,1 @5e,1 @5g,1 @5i,1 y1een @5m,1 @5o,1 @5q,1 @5s,1 xkiqg uo9ax @5y,1 @60,1 @5n,1 @5p,1 @5r,1 @5h,1 @5j,1 \
      @5l,1 @5n,1 @5p,1 @5r,1 @5t,1 @5v,1 @5x,1 @5k,1 @5m,1 @5o,1 @5q,1 @5s,1 @5u,1 0"⟩

@[no_expose] def shapes : List PhaseExtra.Signature :=
  (PhaseExtra.decodeSignatures shapesPayload).getD []

private theorem checked :
    PhaseExtra.checkBlock blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : PhaseExtra.Book // b.shapes = shapes} :=
  PhaseExtra.publishBlock blockSize shapesPayload pricesPayload checked

def signatures : {ls : List PhaseExtra.Signature // PhaseExtra.Certified ls} :=
  PhaseExtra.bucket shapes publication.val publication.property

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.B15.PhaseExtra.Wide.Block050
