module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.B15.PhaseExtra.Wide.Block010

abbrev Row := PhaseExtra.Priced
abbrev accept : Row → Bool := PhaseExtra.ok
abbrev blockSize : Nat := 32

private def shapesPayload : CompactData.Payload := ⟨3441,
    "w 0 2 1 2 2 3 @4,3 i f 0 g 2 @3,3 h @h,3 3 h 3 2 h 3 i @l,3 5 j 2 3 j 7 k 2 4 k a l 2 5 a b l 3 6 l b m 2 6 m d n 2 7 n 0 f 2 8 f g h 5 0 1 2 f h \
      o 5 0 2 9 f l @7,3 6 9 h i o 5 2 3 9 i j o 5 3 4 9 j k o 5 4 5 9 k @s,3 5 6 9 0 @37,28 n @7,3 8 @37,13 h @37,1x h i j 5 2 3 4 h j o 5 2 @67,2c o \
      5 0 1 @97,8 g h o 5 1 @37,4 @67,10 k @37,1r m n 5 0 7 8 f m @e,3 7 @3e,a @6l,q l m o 5 6 7 @3l,23 @cs,6 g h i 5 1 2 3 g i o 5 1 @6s,n l m n 5 6 \
      7 8 l n o 5 6 8 @ad,1w i o 5 0 3 @3l,8 @37,n @6l,5 m @z,3 7 @37,9 2 0 3 j @37,z l c @32,4 c @mt,o m 5 0 6 7 @dt,7 @at,7 @dt,z @3g,1x @n2,y \
      @6w,25 m 5 0 1 7 @6b,7 @dj,e g m @7,3 7 @3n,t @3g,a f @3g,1e @6b,n m 5 5 6 7 k m o 5 5 @2o,a 1 2 @2o,15 c d m 3 7 @tk,o @c6,m 1 @w6,11 @2m,m \
      @me,5 @m7,z @30,a g @30,1k @lt,6 @b3,x 3 0 2 2 3 c @2t,q 8 @2t,4 8 @2t,4 a @b3,d @ai,j @23,5 e @23,1g @46,c f o o 5 0 9 9 i @7,3 3 9 @2h,9 3 2 \
      @2h,16 @78,9 @fn,7 @2a,7 k @7,3 5 9 9 m @7,3 7 @2h,9 3 2 @fg,s @2h,a @vi,e @11w,14 3 1 @4,3 @yb,r @2o,4 8 9 k 3 5 k 9 l 2 5 9 a @yg,4 @7w,e \
      @15f,e @cu,y 1 1 3 2 @rd,r @35,p @1ey,p @uw,x @3c,7 2 @14s,t @3c,e @1i5,1l @37,23 @p6,7 @1er,19 @37,5 @fj,v @37,q @cq,r @2m,7 3 @uz,t @2m,f \
      @s4,j @10j,14 3 2 0 @q1,y @ux,5 @i5,l @2o,7 @nr,7 l @7,3 6 @nk,8 @2h,1j @2a,7 @1lh,7 @2h,m @si,y @2h,a @7m,p l 5 4 5 6 j l o 5 4 @12c,7 @2h,5 \
      @si,w @2h,z @fn,c @5c,7 @2o,7 1 1 @1gq,s @2o,9 @1qt,a b c @d1,4 @1kg,n @pd,u @8v,5 @3c,a @m6,v @3c,w @mb,e @1qn,v @35,5 @ji,v @35,v @20t,d @2y,t \
      @23t,t @2y,j @vg,j i 5 0 2 3 @20m,1e"⟩

private def pricesPayload : CompactData.Payload := ⟨6152,
    "1c2olmhl koywrr1 ohzssa8 pdx6ner iu0e45q rfz7ta2 ixwyxyf lhwkes8 3vfvau0 3wgxths 20rl4cr5 n7ka0vi clifhsv f4rdms8 dfzy4zp kosexpm no5pptl zfzk6e8 \
      iu3zcwi 11h5ab3c iy1w1qx 1bzapst7 3v1s2mm 3wvnej2 nvddqyk pj5zf9z cld6vc1 dddwnap dg84bkn 11rtthha -5ysosel -1iryjyt -2ynxmn4 -1p89asx -23lkeln \
      -3k27roa -5qqv26u 13pk4bk z1ouie -8ynckr -9ic04m4 -7y4o6a 1xbye -52o8im -nik1g8 13hmidew 142rzjf8 98nz4v3 htjwmix 464j8jy 43xasx1 992kwll \
      ej8l9cr 9vkfwdg 3zt18rw 49ip5pm 2pq2arw 3vjf4cl 2rr3l3f 4hp9ju6 ypn7hn 1484b1j 1k9pfds hmms8wv zshia9w uz35b4s 7h56xom d4whdk7 6gx9h0z ptloowf \
      15yadiju 15l1jt58 9wm4cu7 fyao0ry 9thj4pl 12p5xisf 1pj0ub0d 1ty1f4gw ebud0tp of11vm9 fcviv97 20s1m2jj 2fr2trvv 1evma9nj u7j5pqe l49rhwg hijnqyj \
      o1c4ol 276wxow 2j2gmhw 9sp0zm 1148mxh b9l6gh nf444zt q1z30s6 9mpyops abnq2cg 48u9cx7 3tdss5z 9mxycaw 9b07zj5 7d2yq3x 3eq8kpu 2lrrdd0 2p41nnn \
      7cwe43w ul45hj0 ra69bwr 3g7tcq3 csk8em1 32srv13 lo57ym 23gw49 lffmef 106pij zs5uw a9w2mw ihxlf2k lzfl5av cz95u8q 7luawna 5c5451r 4ho8xt1 \
      1qo8ast5 1s2ryav4 h9bcfq2 rvwy116 7ogeixo 7iebs17 x14gw8 17ntowz 1i5dwyj b0t22h i2i5qj do4ewq b4jyyyx 88xzy8e bp2qrap 2yc0r1g 33s51lj 46s9023 \
      bp79qd3 e4kw8kr e7l7oig 44ma3hn 50if0pd 45hxlqj ev78fd 82zb63 fslcbm 33nkkb 3amcvf 626gtb dnugtw 2qfibf 47t3jw 3wa8xl 41whyb 1qhcz7 1rjkq9 \
      5gjws02 1m0r50 1axpef 44ckem o2k5wf moa0mk 1uxkly 1sjv4j 3fbceoh 5yhdg8 con1a9 2d4mfu 26uixt bnw445 38l4be 23uofw 1lqqyz 21l8tx 5px2vyr 3mop47 \
      2t5537 2dzsk5 1vsbf8 5a5ct55 388qvi l34z8r 5gyrr7c 6ctuemk 1cgkkzr w58zrq am6ihd 47kdgz 336zyp2 ai1mv7t 5yxzyt cbyn9n 13elziz 8vl91z1 15e0wb0 \
      7ungq6q 57zuvhp 4f8xb3q 5pswgeh 45jfank 588u46k 3ldaih8 5fpkpoj 2v87ofb 2uait1f 9eesvfe 5c9rj40 43ipma9 5g919d6 3ul9yal 57y3mn4 5z0ik10 6fvupz7 \
      45kkt0l 6rf1out 3letqwa 6l15g9c 2v4agtm 2udntma 4pvwv0p 6qb9l6m 43iugww 5il5ni1 3ulfcnk 5ic00nf -ahu6dh 9fva4l m74o7 1bekm9 -3zyjfo 1h7o8g \
      -a6g7pq -7sfyew uobd0k 2chd8s -1563oba cw250e 452eat 75411k 5ev315 9z47uo g3olfg a8spb1 4f7bss 4jhtfv 2taare a3sruc lejn02 iizxf5 4bmaqx 7xbdtx \
      3qpg76 373h38e 20569sn 3i3bg3d qi0r9i t15uqm 1abfglc 21vcy57 67fmudz 5na1ru0 wyzvlj 2iqdye5 tzx76m 4pu3vpk 7yxyc6n 7a8s5p5 1vrz7l1 2wnkcv7 \
      1pxy9tr 6kf2kmo 9ndjjsm 94mg3po 2i0c5ks 3h43afj 2d5eu5i aamsvwv akz5hr1 1sgnbuz 4t0z312 u3dhwo t9yni4 2zyf92 4mxe91 54fq5n 138ey7 1v1111 17ckbx \
      3s4u0w9 5i7te40 4k9lnst 1i48qui 1taunh0 18ujsut 4k7y59x 68gwsuw 6f2avj5 1nh9919 2botfkq 1p85rk6 67ydhck 82owhps 3agx8df 2utsh8z 1ie7pb9 15wnbtk \
      2gqo82 s4mdq 2lj8ru bv365 ci5pm 13g6n5 3e42bnd 49q0r8o 4bcpo71 17j8jwz 1jduqla 17zuxjt 5o4jnd 5839mjd 5aa9o5i 2rz12f 2l6zqyr 2t50pw 10nus1o \
      14fohog 1l10sw3 b1wffg h6xim8 fl6hqx 2dykiib 1tc0nxm 2q4f4r6 mim06e ppayqp xtfia3 2r15s2j 39l8z31 3m9d1q4 xkk4uu 185njwj 116rxpl 32stgi3 3kjbgy1 \
      4viy0xi ybumn2 1idshfh 1avn8kb 7tfrhy 15mt9f 1k6ih1 17mayj 14jvr5 nudr0 10xuhb 66kbsz 1i3thi navv3 2p8emw 1onj36 1pi0e1 1dfpzo 197zbg 8yxo51 \
      1d43i7 1ezihi kmsrv khfd7 1kkvzl 2bp7t6 1ftqsz pjth9 lcloq 4pl79e 1yngbi 1aod0s 1uf52v yngwt 1ip2zz gt5w5 11tanz 5rbf5h 7nfvh7 25j6uf 8drkzg \
      1hwfq0 hmhxb 10ghj6 z2nm2a 2dp7si 2tn3lr 2ed9h4 8kebyt 2x0und 9radjwv 7fgpct6 51yicd3 724b3d0 54t1ive 5euz1oo 41n59od 8341m3r 2z9ys7d 2wcs29o \
      dwp3qog 71jdqkp 4zz3v9a 66haes3 4wnb45p 7fhwbb8 b62pcov 5d28w8h 54tihq3 7gz5vuf 41sl5b6 adv5vfk 2z1bjxh 2whnqhj 569c6kj 9075ref 4zxfsx6 5ugjqwm \
      4wp75yd 7mnxjpx -f5c7q1 -yhijkh 30txsn -6sxw1 -36bl2j 7b8n3a -y3sxv6 -if45qa z5imv4 6u9qbz -1r8piui almqo7 g62yiy ertqm4 ffp0aw lc7pun 1502zcl \
      r610t1 9rwj3m cg0jq7 6h5yma qd1zq5 1xpxr06 1y9qah9 b1rbw7 tg8iyg b4w8za 9m3xf5e 5nrgta5 c4dit7e 1zi9vch 2i5njsp 4950xbf 19r6fcf 2icn3xw 1xgzw15 \
      k3xiph uj6k9n fgn0zk 1x04bmv 7q7tpll 7u8b52d uhzafo 3gquq4i uxthsi em1riko gjdma7f ffwkdi2 56q2c39 5hbkkxr 4uce2cq f3i4082 fc7xnwu 2jlt47n \
      70s3bh3 16lsjpb 15xkwfx 53r0kl 928394 9x1zsu 1x4xmb 3qcdqt 23o5n3 5tcgof8 7qo8db1 6moqg03 28a1efr 2jj3asf 1wrcs51 6mpxpdt 5efg38z 6bt8iox \
      1y8003r 1v0he8k 2aa1vl6 6br00ak 96u4sy2 6q70ifh 2m3cssm 2s271ag 1wvrqyr 8gb1yg 1yunq9 98lb2m ugovc xamjr 3z035o 7098clq 5l6du16 5xzr0vp 241aagr \
      1si2ymo 28vnsmv 233u28g 16zv4u 23c9vnl lan20 ld176 11bcy6j aacwdbd 9xqq1ep 31venzq 4e3zzd3 1awm99j 1ck628d c1melr iy5vpj g9xvda 4tto6q 6ivsxj \
      45azvk 4ewrtam 5gs52ag 7225xbr 1fa8b7w 29zoqo1 1u7mhek 2s3xxa 1pz93i 3w9ka7 3wj3s7 3qxg9n 1bgeq3 1l1kop bmpjfw 2l9kpu 1h1h0w 5wjqvk 6s242a \
      6f1ezy 3vj0x4 40mrr7 3wi33s 33jmoo 960yk4 1njh6m 19x613 2f7zpf 3ci5vw 3bdng8 1tply0 1neura pzffd1 amuguy 9b7mwq 2hfvr5 1tol8l i8ehqy 1rtp7i \
      31chah ftwig6 b05ypx 43lphv dxovgo 9t62yl 1nq5ug 8p9j58 1j7kk4r 5q25hl 4yfee1 41iclo l9gmuu f8pkin zycxdim f610isw mvaqa13 gyof7ot dhjaoe3 \
      l02h3zg ebkomda gzo8uj3 3sjndr4 3tdinlj 1jti6vim ht1otfs 9dogrlq avy35ri abhu2pu f5urs28 i59aa68 ru1746h dho419l skb1h9e ebpq0d0 11a34qg1 \
      3s6kydp 3tr9uxa iyg5pn2 iugdzdi 9dicaw7 9deuy0g abr53do uubvyfx -41capp5 -1592qzu -2grqi1f -mtdej2 -13xux9i -2nivd8h -49kogh1 gxeimu yxx9ge \
      -es1fzn -6zyqgij 7ex616 jcqyl2 eqlq1n -4ouk2k 12oa1qp4 17pkw0v4 g2ys2zj h61msa1 750as88 6beaf3w fgi58gn hxn1qe4 64z233t 70h3a73 2s91tr2 2eesg5a \
      emo6va bu9k79 gfm9nb 41cmcx 4j9vr7 5lqes5 782ira9 pfhknnu nubcnpc 3929ge9 aqcfjbu 31r2ulw jd0zb24 wfhhgcy w1je8eh 7hmtnmd ce87ubb 7eev4uk \
      tbgf7lp 1c5ebo02 1dz7unit b2r8ys1 ivr5b5d bhwcd3d 1k8sjt15 1vr2cq0l 11tjjkx4 njrqeg4 fu2jyla d58tn1w rxu16c 2ma8h6h 2zwsojt bg2xbm 187ke0u \
      d3mzfh gwhmdn0 idw84kv 6bng7qg 7gutlvn 2sl3dhg 2kgx75g 6bwnelk 5y2nw0s 45ppfco 2agfaoy 1i5zfkg 1lnzjzs 45mhtnw b4vyuwr 8vud80v 1wx149u 43bjifu \
      1izgk2x 4c1cqd x0b1d2 xl95ht 20m0gb fmpz39 21w3c7 1b1p1q6u 1cbzvimi igmpq8b jz2wgt9 7u6ecd4 7mo349j 99hzfew 5zehwbd c5nqmre 20tcit9 2nk22eg \
      43y3ti5 27te435 2i042nk 3g1ktlm og1rx9 11zp34a xowcsr 9ehc01r 6vhkhkf 9xm6gdi 2gs0xqq 2lsp6vw 3ka7d1l aqjmo5f dm4b58m e060f71 3t7ab0v 4yy9cvg \
      3x4umle ha7f1y 96362c iom8pz 3ie9j5 3smxjs 75k1fu 86mbav 2wwohy 5kzzfs 3pcyh8 3v0z5l 1pg6gh 1r92dw 3mf9ai7 1mel2z 1aqnug 47z9vu wpcoet ud5ybr \
      1vu0jd 1tk7yi 3ae6hgx 60d9aa loq18p 29a196 22rotl by8ja7 3htxnp 25wauc 1khcdp 1yx6vi 59pgtbz 3o9aio 2v5x13 29c9wc 1wz1gb 3jqnzu7 34co3u ntsrco \
      3ez8zc4 4kbj563 pi5496 kogpg7 b46w6a 3t2gci 23ednh4 7uck0bp 5rdr6h 9xwh1w n3nhja 6mf0iri z4as96 11n6imkn rb9i4dz rq0cqrg tiujrvd mbpaax2 r006rqf \
      is8rt2s ym1wal1 4ht9hpx 4bt1naf 1vl0405m vr93odc jkhf266 v0fzekr ms080v6 rbllh3u 193mkr2l q8r8v1z mb4aj1p 12agzino itd5l9z 1hleufne 4ggjsq6 \
      4d3fbe7 hsr8i8j 1asw9eqz jisf0sa nrck1m5 mto2fkv ywzuiq1 -3z1ia9d -6c6irqj -227bxa6 -2iy7ssa -2kih6z2 -36a4f7i -6jkoyie -bq1qux zebltj 2c869xd \
      -bz7dt92 -16njefz -1os9amk -1vzio97 -1sqb2cl n5a7mmz xajevyp jvmnzhf a3iberw 8o6m7py 611n38p htkpgwb tyoz9qp o9miycn 7esyuni a3az62e 602zl4j \
      ohfvnhq jlhsy9t xiymqet 66kp9cm 8gru2bc aks5gai 7oto43b dyuhxa7 a3vzhwk 3dq42xg 4g0c5pj 2g356d3 9yh4orc 15ugc90r 16cwegyu 4fb3agn ito6hmz \
      4h9bds8 1p361ewt 24me6j2z 1vw2otp6 mrkkslo paub5gq k66j10c 1yyrc02w 1z7qi88v 7cc6ftk xss3y9c 3hwd6bu 3hghugt 5909kf 9gqaaf ak2xws 1ys7vl 3ycayq \
      26yimh ddl19m3 19vjs5w9 15rcgx3a 62ptc2x iyrfq5h 5j392b0 sa7rdga ruocwg7 8ic9k50 c6oy7v4 3nzh0ve 3q13wub 8m2ia8v e8049r0 84hj3yq 3yfstb5 3qd0wp3 \
      29db1qw gpx75h 20chxty 24l4osd 7avq0u xg4zi5 7qabs3 a14exq c7a61b 4kru5d 4kcw1a 22zrfu 1pnejr u3ke9c1 13i609zs 10uc9ysn b64vd9o do8fkw5 af1f0o5 \
      89bk8ys 3xmtw83 8yxoenc 1j9ruir 1o16yec 3i0tgcu tkr3rf 4qbzx6 upw21o 25h17i 28gsfy dyzttg 1kxgwl8r 1imp93tr z8hy2qk l6pq6ae d42ol6c dnxwe65 \
      6gran6a 9r677su 98v3ubt 2h5mv8f 3ji1v5u 2ciawde ehkb30r bcke2y4 i17kkkk 3qxbmuo 4ny3alu 5ye9krt op5k8m sxv4rc 13v25q9 7n7k71 cc6eq3 aj2mpq \
      3u5fcv 2ld2te 8qrhgn 4x3jo4 4x6ryf 1k2bmk 1kkmim 6d5lno0 3650q8 23ni31 6b9p3q 9mmctd 9bx6rs 5l6k1l 5v59jb a6zpft 5h1esw yg4crs 2ar4mc 1wwgi3 \
      2ookmq 2ydsqc 418isn 3c1cft 2u6mu1 tolb4c jrlkeb oszuwc 46rcfd 36h1q9 5t4zods 711no4 5chya9 4leytnm 7gq1c41 1i32du4 4cjeaii 2k8xkab 4xbmxl \
      4r92mb1 ckzlj46 nfjdum 1o56cfk 1thiwpt 68bbll4 rezfn3 2s7jt1q0 1asmwnqg 1zlko9h4 1l3g6fdl 180bh520 2m58jun5 1oi1gihp 264zqrpl 5053eb1 4wh79l1 \
      3d3cykj9 1xx3n3xv 1d6yboqj 1webrzeg 1h1mnyd0 1ad1d1v5 1jjzomwa 28layez7 186dpyae 2pj0dh20 1oltq49t 2ownubue 4x5o11w 504bk5m 2c7a9jzz 25r7a0tq \
      1cx7t4hh 1swd68qk 1hlox82i 2tyq3uv9 -8287hmj -4a5e0up -9lh1upq -5rcyubg -3i3ftjb -cizu6my -b2qkzp2 dt207rq r7u1p8 abrfrsd -fzrwwc6 -4j2r5ob \
      -69vinhz -6e061sk -90hntno 4p6xlv 2al39viy 2bnxaj7h 2bzbyf 15j0lzkt 2d2tlk 1msi7o2i 1mv12cgg eazo5 tes8a40 75mhk 75bfy 6n7v9f 667cj8 56rxyi \
      2a062w 1s0zew 1wxh93 bgvbr 223894ey 22730chb 5q9ur 112hx95m 5qkl2 2jdfjg4i 3gckn0na 2lfktdbl 10r31v3a 11kwp1gd rm4pfiz 1rr6w5fi 392qz85o \
      2utpxbd1 qbbbvze 16fudjg7 n406x99 3q9mub5s 42gaev6q 21ofxvef 1jhgjds7 ug3lly8 rwwk4z8 5ke3vcd 7aq6udf 93fqacb 1ulhchg 30tg0oz 2azz87w 1m0h1jpw \
      1z8lo8o5 121yp7m4 op9ou71 g7bu3m0 d714ru4 10zialj0 1wfs3dev 1oiwgqir f94apx9 oyl5zqf dhmk17o 2khe4bz8 2jnpmt9s 3z9o9g 1a08y41q 1z9r0p 1zwtua \
      3ygx4e 5dcji1 79kjjd 1a405o 2cnpul 1qdqb0 4n9nvn 6ilq9k 8ma20i 1j3po0 2u7qte 20vlgt cuurdi 4zcguh ddhg2b 21vgu1 24uigi 5ibryj 2uiwx79q 2sr2yms6 \
      2rtkfsvp y2vwtw7 x6izvk6 xrjsot9 c79fru c3mca5 des8d6 3wxw7e 4awm5x 4c78ep 1su3mil1 20rfil73 260vte6a lvn5x1q qbuxkye nglz7hi c6tx5d ao6f18 \
      det3pm 3l3tua 3y1lxk 4i92em efeuhd 6n46cg fafez0 2mvufp 2sjteh 62f1ae 2tnd1247 2wgxt4wa 2miwvibh zbl28db wugzwpr vyj9uye c2f8bb 365nvz 55e0np \
      2apecm 2hqqy2 1rsizs 1mggsl 19953dq6 1kd6sz 1dr8km 5szaez 605pvm 64ec19 1u49hd 1qw4k2 gzt6p2u 365bw1 5dl28g 2f94ji 224y2a 65zc9r 232b7k 2dqt4e \
      2ann0s 2n4xkk 78a9xgf 3i1kux 2sj0wm 30n5x2 276lwz budfpzs 4r74tl 38rd6hg a9r0c97 gx7yiet a7sid47 7mdmcn0 7bna18r 7n7opt bidrswc m5gz17j j3ry1v \
      1y693gp 6ffpru8 eb8lkrl 15wqzcp 3qhn465p 3gbhbj5 3nwwlyx 1x2vgebc 1fbsihb5 3f6jmnh8 1vdki1ni 28pl6n7x 4lqxof0 4ir26tw 4jmcyskn 2b5uew65 1kaj2hn6 \
      2axe9p51 1m897res 3f9b6aa 3jaspb2 2zyfcpq7 1fi94jmg 3j38788c 1vcptihh 3daennrh 4jmkbqh 4ksbvju 1oxt56oz 35ojyo7a 1k6hpcu5 29njqyq6 1mfc0478 \
      36ftk6pz edl7r7m 10licu6 rm0tumi -683oqur -90anddh -h6y6l2u -fsotj4z azh3tkq weyiyi 6743ux0 -pc9jz0x -3crpr1x -7yer9k9 -8j69wb3 -8fpoim8 2wk97m4 \
      34lu4hb z97inb 1an8bgh fq6xza elqwv9 zxcs52 y34jri h597mn e1tadg 6peew1 72ffu9 7u14gt 6xbfyj 2xhbps 32exfl 15an8s 1appkw h8mkvd 2ydk3i9j \
      2y64o23j 8lwzxl 1h0mbgz1 8lbct3 3vsv5krm 52dusgho 3ic6hmss 1kuiyrlp 1fdfrqyq 13dmsbuo 2gosb8f7 498nyzbn 3xghhcul zg5wimu 1kjh7jlp wq1ecen \
      4tt8emvx 4sw78fa6 jjqkmqu 2a1skjaw 987gd8f 99yxany 33gw7e 51fzai 58slqa 15zj1n 1z429w 17ori7 uktpk4j 2u1kioqt 2mfurl35 dqpw4vd 16fx4y99 cpuw00p \
      1rz38168 2mpjotrk 1wywbk9s qm550py soy3yfj jdqkhm2 2mtm5wpt 51w3htpl 3qefafdq 15yaw8eb 1ngorhal uzyy9bg 3qqjqmw0 488y3eyi 2cg6tiug 1j878n3c \
      ym5dnu8 umtl2vy 2yvpkc ak9fva b2i6mw 19w1yb 4r3ola 1c3b6n f8yc64 ezwodb ioobeg 4o949l 5q695p 5tmm3v 24adx5os 25z0zj7e 2gardklh oiuizoj sdu61ng \
      rrrgwpw kv0lp3x lbpft2y qr3b2yz 6gbb00x 89wywlu 83ft4xd 2ww1hm2 38ljjfg 4fzq6z6 w24uwh 1cwfx84 17zny9q 1yrqlc8i 1vzz3tax 2mtp86tb kln816m \
      rlq50d3 sq825un 1u5upvm1 3p7wkx 46w8kq 1y8ccx 1zo4fh 1rtfp3 1ov6mn w6qouyb 1zwzfl 1oi860 6cup7n 4dgxr3 4lt2ij 279m45 1t1rvr e47bwzk 2yv4ae \
      43dy5g 234b6v 21u19b 82ef3t 2lz3mq 2sis2z 2igrtt 367uh5 3ix75gq 44sak1 20tute 360pn6 20gqjm 95b1oe9 2nv4og 64d4ogl g8zex0w pd7goue gmk8umx \
      b25nkwg hu0ok2r 9akv2e 83kdpa rtfwqqz 69ukdy yaw8tf 60qeskb dyurqy1 1wkt4vt 2olf354a 1axnrcsj 1386wt6u 1oq7ttf1 173bi6m1 1l9rntl0 154bhzy0 \
      1m18k4p3 4nz0tk9 4odb4g2 2k1fy5ti 1e5xv9dp 1j49npdl 5ro0pax 5l3af5i 1aptmp5b 1ixbd6cm 1i3qo94f 16yd1j2t 1xvsxxyr 158enq9a 1zmchuku 4llbkgv \
      4rjwbg4 1ytid5a8 1e5zvgmx 23a7tvnc 5o470oj 5oerfvx 1ibxog1i -8620u6j -3tri6rd -46xw2pi -76fau5r -3qhixkl -6bfbkrn -8lhbp43 atoi6o4 tcww6a \
      76bfhy3 -b1nyf4l -a1qulmw 8ujawwo q9qqpg 9cgud80 gn05yzd i3f0pf4 8qc7hho 6xd9fjb 3muzmnj 3cby2q0 8yxlw4e e0b4e67 9ztf5dy 3t70azs 48v44p1 2pvwu5p \
      w7s9k6j qteb23o 11r36fma 8xcfc07 agkefbw cke1uzg ovk37zu 1facndhf 19jvpm3c ahcza2w j6ztun8 9b5tmnn 12utiyet 22lv69ih 1u452hhl g55g9n1 rgukloo \
      eb00mk5 1fn8h2wq 2ixlr438 29fknkmi kyq1fli x20prls irva0cx 2q9rdfjp 3agz0d1w 22k07666 13yt91oi ubl7j43 p5gpvhr 1hktjt2x 1h7rq5kt 3btx87 qoazlnu \
      1nns2x 1o2esw hwtr0 1lq8osqb 1nif8m7g 8th0y taspzds 939zj 1mlczzr2 2ue4gfre 23tnzjz1 pc1t3ov ws9bw9f ire91yp 26uqm3o jvxny5 244ri9a 8ytv0s \
      8noqyu ybv5kc 1aj82d0a 1i2w61pa ztkkvq6 ig0vzhb e75r9y3 c7tz5md 3b5b73u 3b5jmfh cmrld 1nhk6i2 6b1ze 6b1jc 1zuqu1rr 26ews92t 179x5grx t40oaf3 \
      hj6vguc g2dvgim 4ll8rq 45nnmi 2oitpu 1o6lps z2x33 12tdg2 8hvfih6 9ar6hg0 bofvqk2 2ohz7z5 3on706x 3d778y7 l81l2zv gunw4cz mzr8swn 5uu4tb3 6cf2drc \
      7zoaffj 12qcdcka 19vdbp9d 19uqh9x1 dma3i6w g4fli93 dm3bbz2 11pms2o xn172q 140cms2 be3yps c33i85 djrmhy 4gbcoe0 34r08z 3qop21 4hhmkd 50p7fb \
      1r5mfc 1o6olz x5wm1li 1eh9fh 1i6t2d 2m6h49 2az7nx srljrw6 1q4je8 1q7pcr 7eilbch 56ebko 9xcl6o 2xau4v 2b1vir 4pvfoh 21r5z7 3f176s 1sqpc0 1zn39i \
      eemcqg 2foc0k 34vxc8 2jtzev 251tfe ex6t5cm 4d31gb 2u6tm86 8sd5mzp bk7e7vx a6f4kur 99i1k9 97zqkl 7g7spm bkk55gz cp4hdtr 1t0e280 2p581wt 5poouf \
      drq6lil 15xlrno 27uwdkm2 15lek54w v6l6law 1ab43jxo wsm03ep 199j8owc vmajufs 14xslnju 48wf8rx 49bihtq 2apn7tnw 19v4qddu 16nas0r1 4pfb0r2 4jtukgk \
      15hmnaan 1bpmasaf 18d855tn ws216dd 1n88u3hz vnj0klw 1t39zm61 476r48n 4b2ah4k 1069r4hp 19ylq6vr 27txlxdi 4nh5uv3 4lbu58v ubhrvke -8ryppqo \
      -3wpgi2y -3fts3y0 -53js4a1 -2mkkmy7 -4tlgl0h -95ck9c2 4doqbf3 whjdfl 42gj8w1 -9cdiwoa -bd7id23 4bh7au5 wovxx1 6rpc2mo dvu6de m3et59 g91jc7 \
      5vfzro 6vhkby 4bisfu g8mnwu 12s2fd0 xsaq5j 73aoj5 er4u5w 66f7m6 w0coiit leh9w9m yxf3lpi 7r6hx3a 8gmv4sm cnmd456 c0u2gx4 160a2y7r 132s80gl \
      5fa6fwx hmp7j9z 51nr84y ygysfqg 1uv3wox4 1mw6sws4 eduvsbp okrc0x0 co4plyb 1apdm66n 2cenuvjf 2846220t invss3k w0iruta hpq0rm6 2hek5zjb 2ixncbir \
      kpjsofc 14frc2sm 9d7oeng 97je6vp vs83tey vzuexjg 1fonyek fldhcdp pcvcz8 p6tynp 9gg4a4 271x8yhy 27m4k9ok 4pcai8 13lmu86y 4qjkhv 264j8wgm 2f5d7fs8 \
      ng73vqm 102rmb9g atty908 9pgx9r8 9il8kk 24wd7w 9hllkp ym4mm yiizw 49rj7n nibsng9 wb3smjn t2as1ag 8y4z5t5 b294oq2 81sc75w 1hohkbw nxl8mnw o4it4sy \
      pxet1a bni6pqf q4x6h8 ck2z51t dexsg50 j04zbzo 3qu96y2 5o1ynhh 5b0m3ia h4urgay dbmqn5n k5o0jav 4idbh2f 5b0fe2j 6tnrykz ueislzl x9zq7w1 10nw1s6h \
      a2z9jfw c5pvyc4 b3wvqxq m2gmngz n9eqfpu trek3cg 6u3s5h5 97w82v4 8qvg4hn en9j3j 5lacui gtbsym 27kdwj 2jcgtr 6na04q 1it43t7 s3kf2di se2peub qjpa4x \
      dr1yzzk qtmoe7 1gihvps 36nvp1 44rrec 3ndslm 452u5p 1g8h3g 1hgiau fxp9jeu 1zq44m 25ehwe 22mn36 1ze6rq fg4acgf 25yfyv 21r6uo 5cr58uj 4qcur5 b31t3a \
      25czyb 1qivvt 34u4lq 2mhqty fdcvh1 1udg70 1uum24 5zrx57 2rp7wp 4l8hc4 2vy4o0 23iqx5 am8bot1 3qtjgn bcq6yf 5t4ml41 b7vgv0d 8ol7way 7w5o14 7fkfbq \
      5e3e06 74szvhh d52ubz8 2b6bcn0 31fc1gz 3tw2xw ap0kqvt 14ssbkl 3fb98eei 2ail0ds9 4u4031a6 37vhgbv6 2hkhfj9t 43w9ov36 2tym3knb 43pzkhqg 7nohbvm \
      7iw7p80 4suebh9j 39mz12bb 5ale42x4 gtu8e2x g85ey7w 2a9iyvjh 3ao9ehlg 487wkhi3 2hqozigf 44nxumai 2typbmjt 4ndr04bu 7i43qdi 7ow9qb4 439h0wfs \
      3ac4ftqq 4yf8mmac gdz8x0q gk5cu1e 46pfm3ac -eelaiqp -dvwvje2 -mu2d5cw -cb34jp0 -a16zv5h -j1vzqun -gxt2qkk mrb0jud knlsic scarj3b -k2d1mqw \
      -qh6j8ol v3v3wc1 -7upknq yds1qi8 ycnt1o 440ao90n 44ctlhhr h3mevb 21uprgbx h52ifi 4t9ssbxe 4thuj0ij 49v3d75 2dmwvade 241l9tg 23y29zn 3xrsd2 \
      4c4zyr 3wb3m3 1eihup 1dzq19 19e4fs 4g5bjjy 3oyquwmn 3oml19ac 26us1aq 1tay9086 26nkdus 3tk7m7a8 4ymaws2o 3ih2vvu7 1jib2qlc 1f1914aw 13axmkp3 \
      32xti9z8 5ss1h81z 548f2anz 19yklp8n 24bp6enp 14k1w9e3 4zwfaeup 5qokav28 2ph7gr31 24t9yh3z 15mch7ov 1086xpqf 3xvo2dyx 549g2nvf 2wpbbv8z 1oofh3g7 \
      18s1pe8j yh97g83 1qj4tnm9 2qy5b2q5 1t4u5x7e raxj0op sfughp7 hz12avk 1vp1v4pr 1uzttmpg 4kid85z wkersyq 275475i 27ywvkx 50h69kx 1iimg9j9 1jficvfd \
      2dl3wbu qabe0kw 2f0qi3r 4qb9yy 51oho5 3hqy3v 1srnrp 1btjtj 18tu86 4r32d9z 13zavx5 4omh02g i0jcuh hr7ite 23zaydi 3ypfrc30 41fs9tr2 2yu5aakj \
      1gjojfpf 13c7itpg 12llv14b 3c6atlyj 39o1rb1d 2abrfimw 185zp5p3 u98g5yi uwfw8xs t9blxgv tac0b96 um21fko 9lzx17n a207t2u a1npvxl 1psm969v 1r8ej3dw \
      1sj0eu8y km3o83d lixad3q l1anp5h 2lyjcr5g 2wzgbv9q 3a4070oc v41h404 133xy6q6 z02xvqy s162pk jkpn47 w389b9 6vverz 7vqxeo bac2t2 4dpuws 3kez9z \
      2d45w9q 3ov9h7 3v6caj 2918ka 23d5qs 2glqdm0u 2rw28j 32zzde 3v8ygz 39x53i 2rq3pt6n 32vzaf 3h9cab 1oua2vj 4tvi2y 5cej7f5 3fhyu8 2m7y0i 500efa \
      359c1h glplfw 3nxi48 3pw1c9 b6s1nk 3dj9vi 7a2hpi 3davnr 3uk0qr m7nx3u4 dailxl hduti4a 8qjxtln gne8xd7 r44rfhq 13k9ete 2hpatm4 bp9ctx kzwapd9 \
      xfnekw6 e3brhbc q51d5je l0h56j zmd99qv 30cs8o2 1brn87x2 s8xywer mftnp16 kvwgb1z fq9wzqz m39d7dy h74dgvs lli2o81 3tsuhpy 3thu5tk 1dv74nwr oup69hj \
      m5w6zhd 41ozpk1 3uooc97 s8u1o0t vprz2tn tkg7y4w fqd7fld tp9c7d0 h7alr2q 188bqi4t 3tea07i 3tsskgf cfblaj0 ouot6k5 1buqmg9l 41acc6w 3uxch0c \
      a7pg0l6 -4mk2kjk -2xni39o -1i4wwsl -1lp8wdj -g8b0v6 -1ijjqta -74vqva8 jybm2i yzv3qd nsf728 -5cdyjgg -6ichjff mnl35c 112knn7 2gg82bt 2903wp \
      yzmlcp 104hddf 12ms4k h88mvl 13vw1l zqwt1a 2jj4ejp 2mijquc er38du 1306l0i f8ejsn gx3ilqq 7tv40pa h4gixkz 35w3qet 379nmjt 6x38waa mgzimf pcdfht0 \
      p6xflrg b4r4s7 ch9silg b2d1j4 nuivs4z waugl14 wl0xzah 8oixmqv bv0gun4 8r9fhda xjkb9y9 1ni4pt0v 1ww1hggd cbpuxls pbae7s6 e9pnjin 1i1ywu2s \
      1hw3shmj mqcphb qtv74wu ba6l5x bbesds nq8mg2 uofgiw co28jj aupdjw 5sl8h1 4hc57f 19lllxof 1mcewiz9 1cq5ocwm hfcpj8d imd8tld ejxl4v2 1cqcs74c \
      1cp8kv5t 26o7c7 occojgm 13arpf 13bo5c jnmblue czm03oe pxwov5t 4cvu6mo 5r1y2bn 8pbsw82 3sguf3g 2z7v3ts 3sko1by 12h881g 12ib0xt 1d0hsik ilb4ic \
      gzunx3 f2y1wx 68i48l 5248ra 5j7x5z k9nul7 1qb07a jmhoza uc7ny tdj1f 9k0q4l 163z056i 19ca7kus sg9il6e gh1nq00 b4ov3ga ac4zskx szyape 3d8cdk \
      4plvod 3q93qj 4kyawj 1gk6g4 1po7qb 2l1y97c 29o4ul 25omu0 1wdg1v 20g868 37pbjo2 2y5o6g 2eqxjy 2ymbbwb 5a5wfa vu014x 1xx2a3 1k3ayz 36svij 45bevv \
      1fd57zm 1lq27g 1gy9di 5heqje 3qhl07 8m7b6l 363xqm 1xtbrv 60fhjuk 30gwp1 62dhzr 1oliuk6 55zed92 4l7uq6g 6p9xrz 3rbwpf 3w9xpn 2cphz6n 93n4ua9 \
      1if0mbz 1ta2nyc 2rjzk6 476ab65 2tfxxwz 6cid95x 4wsty9r 3t90cv7 5qji7il 42w7a2i 4mcaoz0 3e5ed57 5ep2rez 2zw1rk5 2zu8ckr 631r47n 3c4r1d6 7x378at \
      4nbpz5y 46hce6l 4wssxzd 5wvxd7s 5312olr 42w82y8 63bs51t 3e5h82d 5ry12bk 2zvu1ii 2zug72v 5f23aoj 3c4mv5e 4es3gje 5nmribd 46hezk5 5oualyn -47v42h \
      6gvnw0 -3oag9s -4949dz 1chnx3 5phbq4 -8plpc3 -ccw17g qoidb5 -c7m6d0 -5tglzf 8js0uo -f5ph0d l90mr8 6pva7e 31af0f 458ah2 1u6bj4 1e89gc uex0n m9v74 \
      1tnke5 3f66a0 2x35lc riias 181f52 nh300 44ezppq 2s1j8nd 4qki0m3 zfmtdm 14q1dcn 1oewxb4 38ajwh1 4qm9k0v 46y1uep 19bcyw0 1mtgvmm 1439ew9 46xvtam \
      6coq5ek 70jnvxd 1iloscy 2jcvlh5 1oartls 5ju17il 8sflbkx 8qlhu5n 243u0fl 3btajkw 23nxpou 8fdm698 9293270 4zrq59p 3ea9tn3 20gm6ov 1vdpz1i 7xj27gg \
      7ezmjth 19y24rr 3jdqgdi khwyag lx5mry 61jp0 6kl6d 2fyna 2mxzs 12e0t zasl 19xvgmq 2jd37jr 2w3ir7p hdxwt6 13ebp69 jt6of5 2w35dtf 62sr5xq 5rc022i \
      16yabqp 2dk2ka2 14p9bz2 5eblz 2gm8d 679lc y0nz 1332s 2dpgx 5tyiepx 6zdwvha 7ujj4dc 1yyaklw 2nhbs8a 27qv4uw 2vw4h1j 2aqalyo 33161fs svj540 uuz2yi \
      12r5kuh 3lbu27c 5d7nipa 5y3yqlt 1ak99fy 2534kao 1flk3q1 c6kn8 2rz0q 40r87 4nxbz 48q17 1u8p3 39j14 1cxb09 3m2xc 1worw 47932 42c5b 9o7qdn 617nq \
      5iimu 7d2ah 3uk4j 4xwat 1lnyq 1fm7d 35sfp m8zcq aapvf 26ln7 1gr86 9vksr 5235k 486jxt 8lxiu 2ub48 3ei36 17tq1 27t06 b74di bkicb 15ol5y 5tsp1d \
      3wqbl 19v43 21t1g jaxzc6 8bd8o f92xpu 6llc0 3q60u3 5sbyj 1hkpt5sh y81lov5 1uh2apt2 1hq5jdo3 15azr3rr 2mv831pl 1mk8c66q 20ncb24c 4isze1z 4gdosc5 \
      32h6haw6 1d1oxpgd 3l1icltn 42gpct5 3x3fuoq y4ncul8 19qeqqik 276u9go3 15fg6xg9 2ig5j6hr 1mmfhp3j 33exei92 4gmdwbs 4ibvyur 1snkm7au 1cwyqbk9 \
      1tnbg6h1 3zwxz26 3y5lsfx 3k71fh05 -5dgogpw -5f5yl82 -9ers44v -5dpwg5z -5x6g7ow -dtot9hl -dki3of8 5v68bpn ugy81v 5iodg1f -9fbzu16 -7wd4amm \
      u6dbnbv zo2amu s3b6l44 1srjhf 3p5impsm 3p6c620j wdga0 1ukiie76 wdngj 1p5n27r9 1p5mx37q 6le9t ukruh9h 3aoyd 3aoyn 4wbu6p 4tf9n9 4p5ajd 1mxjis \
      1kj4rm 1lh7wi 551m9 24e6amhl 24ckuzu6 2kjos 126nhztk 2khr8 364s7zk7 3lmgphps 2f0nucd3 18q5b8la y3miuet u0wx5ay 22cu2386 3x22azfk 3xxdrdnd \
      tcno4f7 1k0vue1i tj69v88 3mbrcxnw 3r51607h 1q2vsgxx 1hrqh5qv pm2luci op8cnim 3da40gj4 3dv7z3g8 j5rzfw 1onjgzqv 9kyr1z 9jazuv 7z61eu 9q2vln \
      3h539b 3nv3qg 1lgolx 1b4xa5 iatu07 l6rw38 nbkqqp 668uoq 7v7uye 6smfls n6jv1o pzyhsn h1qha2 93m045 6oxebg 5ytoem hz5fwo ak1knu nksv2e 3n3ndp \
      4rya2i 84t0jy gb40xc 4c7z38 gdvleq 1wsnjc 1x4bk0 77rly8 42quz6ma 3c0q5qep 39ipu3wb 19txwetl 10pc4cve 18vkj1es egybj3 hgqw0t gqkcuq 56xewb 607mzc \
      4z572h q0uq4hy pvxzgi1 q1ixq1i 8n47nnq 8nc93ql 8ozapwl 1ptjaghy 2nvqwdai 2swptqse mx4s5w6 11eusa4t o4e5tps 4v33mn 2kf4fj 6wmqji 2i7ima 2oahxx \
      1jb0o3 1ekpho unfzq2c 1jpyjk 1nx1hg 4ske8a 47aoyb 2bh3lsky 2bc99m 2kliwd 18277ph 4ejxrl kqatn6 2x67d4 1w788k 4lrdn5 2715r8 45lpw8 24slmp 24y37u \
      knez3a 2dg7t0 4eg3e6 2iz241 2mpwna 9ssu3dh 6u8pmf 4gw41h1 9smuq6r agdci0v etq53a9 6082yf 4l5ko3y 3lgphm 59vrnk4 lme5owq boslb6 g2zybdb 5svbz0 \
      obz2ohl tkq7wb 212vjahe 44kq78i 4hir5xn 17it2idf wn7ir6y 271xy61q 19mjdcmw 1hmlknni 48v9uef 47qmtx8 2fxlkn4p zmsa0l6 25g9fazk 1dsuwutj 13us5sn4 \
      43ndfbm 48rkp6g 1xfvplnk wqsti8a 267juwel 19m3ynvk 2e8yo43f 46ysgik 49fccsd 1b24eexr zm4575d 1baiguso 1oodilm8 13w6oo71 205vnxqx 8w9zdec xdicbm \
      fmmuqgm -4si6s52 -5103ydz -c16wtaa -avni0li 5ipkbz7 vt72zv 26j4eb3 -6bf4j7v -53h3mof -8mwpquy -44vhmx8 -576eb43 5x4duk0 66jx269 189krud 2qtramw \
      kiyg69 jnn2pt 1900udu 16ov1y4 k1py2b htx3pt 7xz3xz 8dg6oy 7g7pjt 6lv481 2uzkzn 2wqxib 147yeh 19cpcv k0wllx 1wrvb1e8 1wldipdy 9zgxrg y7bmp8h \
      9yizsr 2okj7tzl 367qqj0b 22dvs77p 12oefxvj tsj3216 p6u6x7k 1ob1ks3w 30ojgkvr 2zl33dzl np4jn51 169ydwi5 ngiu3bj 2z3iij8w 2y3p3nh0 1i4x9fxo \
      16i7dal4 lhi44nm lor84ne 1zi8di77 22mgenvt hbsus0b wn7vbqs 7ws9ita 7kvzmsc c4uw3i fo10fq gv8zgv 497yh4 5wze67 4kyn8k v7jnep0 1b79t6ok 138w5v50 \
      ciqottn fqtk6ud aerzyl3 131y5scb 2r0comvh 2pmuge9v gelgwyw 150h9z6a g6e5v74 2rrtcziq 2v72n5b4 1q44qgb6 12ua8u03 o6iq9m4 ndmzatj ih6vl4 k848tn \
      mw5a94 62f4sy 7im4lx 6v869o tf24z4y q9rkkqp t5vx61n 93w6u8g 911y9ov a3zqc1k s5k54kv womrv5m wi199pp 9uwutt9 bdpdgkz 9sx7obt h4dk69m rf7mm7v \
      x2rbrmn 61rboj9 boojrjg 7ano098 12op1h6f 3mzz0g 4chp66 26w9ar 28ojcy 1lyvko 1jgxqr ksb42vs 1mvkpa 1sp14i 4nitoj 2w3411 ck5sa5 2cihno 22fby1 \
      2w09fkz 3b7bwk 5qhiui 2e84ud 1waenl 6gcmrb 2dc3uf 44kykm 20oddz 2og6me 3riad29 2zn0hz 2s0o1a 3k0nxt 27rieq 7ite9is 2tpsry 3nx6blo 74zzv2g \
      7vice9d ag665gq 7ctoun5 6ouihgk 5zgeua 8bc8s7 g9rc3k6 9ymyw6 e80uag6 1h7z6eo am4gq8t tbz2gu elfph62 43xbiq4 4255ijb 4qb7wju 3tdj6eg 4ojqono \
      2uf25de 2uwtdx1 ckwnvx9 70esnej 588ncl7 43tbtst 5kptc30 2u2sv1c 2sikow7 43u0uk0 44zdo01 bqa56r4 3tepwwj 79uqjso 2udnc45 2uys0ly 5q77few 70dum4j \
      8yjyc3x 43u78al 75go3v7 2u0uvpp 2sjnnvn 44hfi29 1vdcy3t v73tod 1z8l1cg edaq31 1xud8i 1ben5c vwwpjb -21aofr -1bb420t -ams1q5 8vghar -h4q6c6 \
      -44ssdt vom48s 93vros pr8pr fexuvz fssw70 cfn3s 7mlkf3 cqtng fr8b2z b3vp9o gcg5zk 41tcou 479ppc 5ykqw8 31c3a8 2j3tpz tvh9e 178zy8 btfdl e6jut \
      gn58nw 9thjxi4 a3tjd67 80k8mg 4v82nmj 88zwfw a3r83i1 8yhugst eu5t8vh 2o4fg2s 3x5i1ml 4f7mv0n eu56xmc ex2znxe 8snsx0t 5qpa99h 3ejh93s 3dvc91s \
      m7n7r nue7eb nn449c b0dhu bpvyi7 ax0h1 nfu2pu 7pmajmd 7whhyq7 b42vr0 3qvpj5p bdz4sr do6kjmt a73p1wb el4yeik 3midf1q 3v8yn7m 56ozjw1 el6ddsa \
      eksorey pagtw 7abg0yt cmrj0 cn3dw 4dpx9yh 5nrgz 4drsyie 2ttav 2tuik 26u0n28 4fjyklw 4fw0lh9 308r4g 2746kpi 1ho8d0 1hk6nw 5il2f67 1sb1e6 1yqa4c \
      m6tbp t8cvr 468aci oqwue j5tws 25jmnv 1yeuvq ibbhf pv3yw 3k5z3b 1758hm qxlb8 oba51d kk71v qjs8a 1jhak2 vf7qd 1afp5r iae27 o05n7 lsip9 hu9cx \
      11b6qw ydwby 1em5jh 1d96b9 mntzj hqlwkm 2f2gib l3nmjd 26off6 9jmp2j zbw0h cfz1w ynevg 1930sni 1xdcze 49lbg2 4b61vn cynwe6 eto3b fcrq8 3dyb5t \
      f0p2iuw 4q7w3k4 4vhxsvn 63jlaxa 4gna5my 51nz77s 2wex2sv 2wz2pgk cwy6017 7k0ey3b 6q0ls0c 4rffkjj 5lfscm1 2up759k 2sh8z33 4q1r7i9 4tw4n7w dcnw1bv \
      4gowltr 7ukekan 2wau38f 2x3pjtl 5rlfntj 7jz9rtz aom1n8v 4rgo512 87sg3eb 2ukkflo 2skhomu 4e130bq 1byoikv szj43v 1gsjsrf 4ps092 -8xjscf 2pcmz6 \
      x15l1e 2dekvy -1a0bjuw -m61ah5 -d382t -ks8j0b -pk5lf x0miue 9ezef9 pr7x7a uvgts1 s7luoj 9df24s a9kz1t 8kbey7 s8w75y p5rzjj jn5g70 9q8sbm 6rk6r3 \
      7lftyk 3kiqx6 31lli7 14e42g 1ekplm fw7xp in07u jwalmj ch0ua0n crbetl9 9mhy5q 666stqn 9ufwof aes0mi4 9q40ptv cld18y3 33d32fd 3qppoou 407e53v \
      clfrh29 cltokto 2scil3 6a4clhr 1e1hr1 1dzyhv aqx34 5wj20eo 5whll5v 5dcbe 2y6h8iq 5dazp 438zrbp aqpciuf a9jtbqt 1r0ulqc 4e63fj0 1o87g0j ce3hn2t \
      axi4pxk e6zdqsb 3lz2cgp 44vn9x5 4orzfnb e71hhp0 ety604s 1gxjnua 6wj6wsq pqpuyi omyjs5 2z5yit 3vrciz 4s3k4d zqroa 1lefxw 180iks 3xtqinm 660n1jw \
      71ieezv 1f05vcd 2j63r0w 1m8mggk 1xht5b2 @1,1 0 yqwknj 0 0 7dgk1gj @1,1 0 3oqa0q9 0 0 54uoxq5 1t2ea9 22q2kp xql1x 161hpv a3fjo0 13xdft v653t \
      1sfl0w 1pnw5e sy3cl 13ozqg 81t05y 1mzyv5 12vuv6 a8bgwo tk5jk y5pca 2vhpk5 1914cp 2rc5h1 sy111 vcl3r s9642 qmyjp 21d72i 1hv1zo 2cqjeq 1r819b \
      u2p3r frhmp4 3z8adj xmmfp5 5jgsd8 dah7le 1k97pw hxxyw 1gi9wc 1b9uwbs 3b7gfc crj6k4 91k4qm br322t lex7g m4aoe akbi1f 9se58a4 6zhd9fr 6s6l9jq \
      5rdgf8h 48ycw1z 5cevgx7 2xxurb8 2ya71k6 clcbelb 84hnznm 56ua5pu 2x02r08 2wa71el 9022xw8 431rn7d 6zg0804 7xh1p6t ama7fmc 4903y6l 7kuwj8n 2xtmk9k \
      2ye7uiy 52urhhx 84hzyii darotn5 2wvxiar 2wegwxa 5c8f4qi 42y53eo 4zlc22p 3rpxqp 941u6p -q9m2e 2burgz -c711ae 2vko4a wkicn3 6smpwe -12f8t8h \
      -146te37 3t2put w7jf86 tlxzl -78i572 cdfm7k cfm58o 1c4x5lj 1b70ys2 5jxuv6 l2x4rg 5g12ot 1b13klc 2o23m7j 2n2iu0l iyw12v 12cfhzp irv3uh 203i1vx \
      yea09a 20i527v dur9hk dxkj94 t7bj2d uqjl5d 9ytmxpu 9swlewh eurz0g 4qjy72k elygmy aw4i46z 9sfo3i4 cp4w337 3703xfr 3q2i241 4561jaq cp7nyq1 cqeledu \
      d776as 69nftxb 6ij0bn 6hx1ni du13bu 3ah007d 39oyngm 6k0ekc 1jrun0u 6igjt2 39f6mmo eog09rz g28cziq 1eovo48 6xmfzrr 1jgt7ja f6v2btp b9jbblw \
      7sf0ptl 4zw30ag 2k8roit 3ge150y 7sloatj 7uq7zm6 di8oyg 3tj6ttg 6mbo6o 6kj5ak 4jv7jgv 6g6hq2d 8fnp1ao 1idicyq 2srf2qi 1z450ap k7dafz @1,1 0 \
      a3on7z 0 0 kcfbr5 @1,1 0 a67nvk 0 0 88hec88 @1,1 0 448p644 0 0 c4m95l 1i9mw1 1xi80l wtsc8 1eb7gt a6tjut 1hxok7 110vux xob20 1bvx0x 8sw4t3 1bkhhh \
      ufhyz 2ofz3j 31eddp iaisjx svt1u t1z15 37bpe1 2f87en 7u5b99 p5j0l p0xd2 6xorao 2n1rns 2ait7n tllzb utefc 1gzegwu 2xnbk2 4eamxp emyvlc 1bka9tu \
      3jhom7 rcs08 1adctg tsl4j 3a4vhp sez9bv 8lljeg 5sazwl opjbb 3m4xre 3pbevg q6i20 8a6rw0 4c7b7k6l 3sf3jj1a 2zsqtgj9 3r2xqd5q 2rjimbiq 35m9tnwk \
      9vxjg8g a0kdcie 7lblu4i2 9lq4tu6 90df8wj 4b4qlbd5 2q87zcx0 46j8eosz 2u7dsbxs 3t8qt71f 6le8od8o 2ts7ew2j 2rjwzz2d 46t135hg 9sikpqi a940cga \
      5og77ip8 9e5fqr1 936l0hb 3vwoq0cm 2pscb08u 3jt5v5mr 2u4h5s26 3ecfqoon -e3siq7r -ghe4e4e -nxb8045 -dftktmz -ft1jxp6 sr8iev5 hyw368 7cgcdox \
      ms505bc kel4jx rjoygco -fj5guxc -ck5q6er -fi3i3yq -arz025u 2wdl1b 1x11s3bx 1xgbui0i 1fzy0z yllwmtk 1gbgds 1vzmknr1 2e02r3ii 3044fmme mb436zi \
      zh2wf63 s1lt786 4p0lfapd 2p5e454c 5fvt6c8k zjc3crf 156p8b53 1znj5bwf os93oev 1pi2fe6o 1fcbjxwn b2pve89 mxycrq9 98uq4b0 1agaimjb 4k7jd54u \
      4kahpho4 kcdgju7 1zy88lms kcqmu9t 89pki2gk 889kgund 2qsdpq 44h2es4f 1d9mzj 1diaar 3rh3nj 5dnk20f5 5g551q8h 1vac0h 2pf39qsw 1w5gkf 49uoqzxv \
      51vexpiy 3eqzi9jl 1p158us7 1coyy0rq 156wdh2o 5di7zcvo 4e5wweve 3353v8mu 1u4ofm34 11zd1z74 1agwf0xe 36ssyfu7 367ciq0a 2vbxpl 1l8b1jju 1fihca \
      1fs5rc 2o36mmxu a2i63p8 2qtxqaja 4px8mk0 4urvhj6 1abrx1gi 5tddbri0 4kzfgept 3w6849i8 1v4v6wlq 18y2t4gd 1l1ekpgn 4wuiwx 3wnt3s 5335iy 1dowuo \
      1fg135 1sohfc 3916vs 9monvv a064fq 1d8vhh 47k16v 1f5u0v 2nhs3u3o 3sv8czrw 3yqxj0fn yucsgta 1g325zin 10c8ygq3 425pho 2gszko 6gyd92 4ucotk 44y3dw \
      29f75cun 1g4w6d 1gaygy 2p6v6479 4374yg 4wtlwe 4wjls2 4rrqze 2hcpnie 3z84atp 6mqc5e 37gj3w 5f0tvg jujgpf 2fbhur 23k0za 25dybp 2lpq7h g8qhaw \
      4gkbn3 6zc079 1ygvdg1 1kh6y6p 19gha0v 5gidxc aai1a8g 1sasg75m 9gqmbj b7o9y2 4ah9e8d 9nb9z2 kuux47 m88899t mud94a5 u6uatg liu698c szf4jt3 r40mz7z \
      py127g2 fv8byr 4wvte7x 27z5izkb i6dh61i nxuybm6 wda3xba mg6fzsm nsvfm23 4d2kwal 4aahzoc 1y1mp6bw 1a42dmug zik3tbe nst04px qzesylz 4hwk7rb \
      4dubydn i36j6tu jxwom4r 1qu36gdb mgrp1y1 1c53tnzx 4bjlr3m 4c2sfgk msqnqzh 1b8392qi 1pptlc0c nqxuj8e 15p0r1iy 4gdvjns 4fpr5al obs4gio 3ht3jr1 \
      -vsvha3 4jrjfbk -32j2i9z -3knt48n kp9f5r wi5udc 29jggq9 -9bjcibu -7h0ea5e -36oaoif -57jiyg6 2d9myu4 wcve6y tzv6p3 m4j7w4c jlph15t d7g4ijd \
      7w8ayhu 4pnmecy 5bhornk dby4tyw cbj96ba 5uopy7j 57ovvgd 2ae4grc 2h5mxc4 5mam7e 4rcdwa 2vzo99 20kjvr 11azy2 181lb8 5rrtpsh 1obxj3xb 1qa4ixfi \
      2pmzhtx t9n0y6e 2ssl3s8 urafkjw 1l5gf4ct 1lm5196z c2v3316 mmkltpa c6e14to 22uw9dys 227xvpek 3l2w4a8 10e68fpa 1qr66q8 1rakwld bk5iys sfr8oq \
      q14378 4z8dca b7lqs3 4k2ag0 8xnj1ri e4i57yd 80d9215 428a8aa 3n3iua0 2axbtv5 3db26jw 22ai7qu 307fftr tnwrp8 qgktv3 177eyp0 421f6q6 1pk7prdz \
      1pgt7ezh 1yqr7j2 trwt2c4 1ymufe9 168jwdhp 1gbv30ao 1faxlrkv f5hbxs4 iekeoud eusdhqj 1fqv20me 20elzqng t8kx826 ofc7con dsuu7q2 9v35rru 6x4o5v \
      9r5q75 478egm 38eqgj 1ynyz6 1e4tiv 1chtlaav 1app2bs9 1a1x42n9 g1bn3i5 f896nju ft5sm8s 1as1cdfg zclnz6r 1c1wirfd cpafttg d1qt1kt h9m44mr 6sc0bdz \
      7p2od7n 8q369wa 29109tf 2w5s54n 2juonlg kq24ty rh3crw 143oacy 6g4x1p ch771p 9etpim 8zkrcdt 7cs07l6 b0k8a1z 2ezki17 2ylx469 3ma764j noxmzej \
      33hlw1 3sh5k4 1npva4 1k3z6y 7sqhit2 229d7n 29xus2 4k60ng 46iihv 1wsy1m 1tm2u2 89z80at 1pj5hu 1qzavs 2hafkev 2c1kqj 1x25dp 3b14dz 25c0fj ebb33o \
      33676u 523rwt 3so5xs 2o14m3 60jro1 24lwpn 36inj0 2iel37 28l4hh 2oah6mj vje7r9 bv5rzxj 4t1anb7 65q22co 1yn5cxy 2pi42u 2jjmzlp f9u1hzm 1pfx208 \
      234ni35 uysfhc 52ay6g8 54mm3s 4wi327 1hicu53 1qu1l5az 13qbotva yoh7zpl 1bkkj8ss v7i42g3 we6387e 4e1q2hf 4e5xvpl 2bp7ghdg 1jk1pmo1 w86uwto \
      4g2flgg 4d3vgbg 1re7evcu smd0bb5 13p047wh 1arw7m9h 1qzrt5ja v6jl271 1kulhwpr 4ckj1vw 4fzghkw unwck5t 1pb90rw6 23dyn5c9 4e6qttx 4ej57f5 zpbud42 \
      sn11vgj 13hacdxt -3bvzun0 -3qbpnm4 -1ulolv4 -5tiptbg -7hstphw 47bvx9l wby5z3 40yjxfe -cjx4cba -bn0mwjf 4bthu9e w61unf 420ivkj -676am4j -41omu77 \
      2sf69z5 41o7439 2h491rb 17n1cle 12q79qk qp46km 2h7ms96 5mnlkwx 4wris7o 12ku9cf 24fufjs xnejcf rdw82fh fit3hqn tptg69g 5upubxk 6cnkraj b7ethmb \
      k42zaaa 1u8u1lca 1qc6p5vh 8ykyyi3 rrsnw43 8fk2yhh 101n7jco 1x8skg1y 1wpqygx0 ece0rxn rceuteu e8fztyo 2grubfcy 2g8riikv 66uoz4o 16rb2211 2zc7dxd \
      2zzet81 6ed72a cxlabj ccv3hu 2m0m2l 51k2i7 2htxng cxlww3l wxdkj9t pparekz 5y8cae0 btqncnl 4n87ndm 6mctmgg 2v8wv04 6njocap 16ch3o7 16k36kb \
      2q8ymot 78ff55l 28vwum0o 28hyytkx 3gxd404 12m5d7ql 3gbtytr 2jmoiwwx 264zr8k2 18ufb5v5 xd0ki8b gbsn35t j5a7mya 19cnhn69 1p2314e4 10ubqyeu jbvr5fx \
      fpbf8b9 bnw96t9 6mpodg 2qglmp 6uu6sf 148ucr 15m5px 2sw757 12f4hn4j 17di8gz7 1d3svp5j cqb6k34 g9ryvnz eeuxxqx qrvl8b khg6nk x85nnc 6tbitj 8gfs7x \
      b1wwa3 1663p8iz 15v5hwy4 1ako1mvq dim19c4 exfs9z9 f1ccsd4 8z8v1my amtnnpl coykvs4 2yee9ps 46evrq5 3j06jn6 b2ytrr 8btwtl fym0cz 2lxsv0 3ramlm \
      501254 ub9rh1i 1fo7ixvi 1oic9790 azq25jq lxx9jba cveepxa 3ufys0y 2foeal 30tm8y 1qnb3r 1rm961 cyz7cqj 2b3ure 2dn54l 29z6nv 27z5kq dsbykr0 1o014p \
      1kz5uz 3y1wtc 3x20g1 11at6am 1y3rwh 1rgftf 4gjc6s 35nuhe nx62yl 22mhpk 23tmzr h1vbhf 318f24 37efp5 1popzm 1xo7ey 7tuotzr 3js8xg lfyzke 6pfm80m \
      gnp5tn5 7mgv5wc 6a6nwp r2m45z 6fwykq 6pct2h7 dwahhrt 19psfe0 dpn4e8 3jog9l 8lo6aq4 7rsgq88 3ndzrf 27du2yo 22y9qesu 1prkz7lx 1eqrxf8x 1wsmpvyk \
      1afe545y 1ccfazpj 5dt8n4f 5amj7pf 3yb6w5f3 1sbhlzdk 16ygt58b 1oo7dgvp 14nycgd3 1s6gia3i 1adhfw82 1pyoqsq8 3de5kzy3 1bslw2lt 1ad8tlf3 22qsmf0q \
      5bb8k3y 5edtzzm 1ppg0yoc 2g5xmjbd 16q13me5 1nbkm2ls 14lr8nw3 1l2hnjq4 1akwcczn 1qcqoki2 -5xjbeyz -6p61evw -c6dib22 -8cdbehs -7qgm3ne 8a7fdj3 \
      r2henf 40oe28o -jax5fgo -3ejja49 -6khg69g -5iwkhm0 -59ebxeo -7kvqylm -7g6rr4m ckkl1di osqqefh hm5rfsn 5o3yacl 7y07uzr 40zmcry h27z20e 17us88bh \
      18xz9mi9 72gdavg ima7fiq 78rsduj 2h5h44q7 1jhez7pi 32js9f5i jdtkaei o1b0m1t 12mdvo17 crfd729 pwpkgce k3zfod2 5mhyhpy 8v3tpjb 4d6kvkp ig93an6 \
      2cvxq2hm 2dlfwoik 8ag0wgb 12gh47q5 8cxp1g9 4ge2y9c2 4f2awbq6 hi61dgc 23povxxj 89h32oi 8byfuf6 2930af 3nepok 3s57q8 uk8hp 1fbddh vnw1a gqh4a62 \
      237p1m8e 1yx33hp6 7q87224 wr185g2 7ac9qdc 1e6mq0hj 1xzj4uke 1evkjauo kj7lheb ktey8iz exd9o7y 22kbzkxj 1y77svwv 19bcq3ss rjdjjdi gqhnm6o hry3fbz \
      19sktzs0 1lyawm5o 11ef75hz isvowhy fcti99z c4u00f7 3k5ntek 17qm39r 41luknf hnksy5 k247na 1mrtmex 17yenn17 10deeqrk 13oytudo dbjlti1 c11mg7n \
      ejc0u9a ui8gw2q 3g607xj vjnf22u 1ltup6d 1nss0tc eowyyhr 38pdwse1 34ju8uvr 1qhipusa 190uhu5l o3u7md7 ozvb130 1a7juh8 1p8rdb8 1pzuq9l gp91lc \
      menf8d gwn13r cqvcgx2 eqr9arh khxchbi 3wz8u3t 6apok3p 5g094ba 1bcntxfm 1k0zokfg 1xjw80uq fcabpf6 mj86hwb j1lxuu0 2b9ug8 1e9tk3 301cz1 2dr58n \
      24tgbe qs6wk0q 18nh21 174w29 cavrph 39cl0v 39hd1v 3er66w 3bxo6x asrrcf bae2qh 2tzkm9 1ss8r2 2oxu4t b9pr7d 1y7jnk 216e9k 1yhm8z 21cxb3 r14yj9 \
      4aedf9 3r54m5 6m4we5 7t27rd 67ws4q 2lhaes 9szbcw pz75dno 34dgrpw 3yrbf7p 5fz5pr2 jporfz 6wqc64 8pw9rlt jkrx6co eijjgcg 6swtvnu 7bh4si6 aqyhhgc \
      9mjo38c 5gdgao luczau 2h9v27p8 21sdnfj5 1y9p0uyc 27yforqn 1jgjfljd 1nc9vcj3 53uvwze 50f4rx5 4z2hnab4 27f1124o 1gy90dky 22jeb5u4 1dbrltne \
      28opb8dq 1nfabapv 221r7kk0 44ppb2x7 1pfrgw1q 1jf1r16v 2jo2pd85 51m91oy 53z3n4y 234y69f3 3330j47p 1gmvzd5p 20h9k0od 1d6zhv35 1w3nqhuz 1nq2sfg4 \
      29b5bman -7f951ip -8h1lhsz -gsnhasv -9d1ty10 -9ojixrl a7xpmje s6xwpo 5mpbav6 -p0aunct -4l893hp -88cu22k -6wn2edi -639n65e -9s0i8e6 -9tzou9z \
      3fb3qrw 1hy2t2du 1gkjw3t8 1oi6bl1 psmw9g9 1mymnon 1a0dpe54 27wfa1xq 1v0m0iir j1zgzho rr6cajg fzdf0v7 2k7cvgk3 1o2ijhyd 36szq243 kqkhic2 ptkeew7 \
      13mu9e48 fwniwa7 y7n8j9i qm9h8rk 73b40n8 bv85y5c 5in08ml oanrliw 2xom1mhv 2z4q8k8c atuiznn 1bqzvpzi az6rxch 5l44eon7 5jtdz5cd kn9dkii 2nbmk2oe \
      9saaerq 9ukom8x 21k20h 3dwfdq 3j0jfy rt0it 1c0i70 sz0ek j69fzkw 2n79vs80 2idtf1rl 8wxmj5q 160ugmr5 8govxae 1pr3gnxh 2dsdlfb3 1p340xxb pe579qs \
      p4a5jhl i2xcdse 2kg938ud 2d1odbko 1blq84od yxglh7m hzgyc5w jjufg08 1cfxsr21 1jkl5us3 nqi4aqk l2m7s27 abpl5bk 900wmtq pow6fax wgulb7g 1d1li5hw \
      7s45xqw euqebz5 br4k67r egygsd8 7w7lew2 fkudcaw 30e17um 38osbbl 5xw0t0q trgea25 478g2zw v5609m8 1x4u745 20cb7j6 e8itofa 49axwm6j 46usy4xi \
      2lhl2dxx 1m5pwudl zgsuivl 101itkph wcqsis 18seg0w 1ally88 bpkvhn gv7mix c6mnlo fqf4wxl h8b28w6 ouopi30 4ot0ap5 7emwl5y 6rh1bv3 1rhuteda 209ybq63 \
      2kkf1rnh k3jk6z1 tat8ohl pqo2o8a 24lidk 1f5ave 3t9m1b 2a8g0z 21rvzx xfcd2np 18icr9 176npv e47j3k 3h6t4a 3g1c3n 3uq5ob 3qqlyp 6v20hk 7602um \
      30x4sv 1t2f0i 2wefxk 9prci6 1x0fcm 213koi 1x803n 20xlkq 14mik4x 50iq5x 4btkhu 5xn1sa 6ydz8l 4f09j2 2hwa40 a0ubiy xlumtbt 476zmz4 4kd67lr 6pgju4a \
      ke98uu 6fibis c5w34vq nq66ygn hpy83ut 8vpn60j 97mbjul d93nvvu c41asxc 539ezk tysg76 6vjhrnm 3y4lcnu 56pb7hy 4962sj9 370swjw 53bei8p 2zyqfo8 \
      2zxmxcg 7txg6fq 4n77ol9 3qzkq8l 4u4i4ml 2zj3v87 5k0bptf 41fpw9a 3y41got 4cf0n5h 83y8lg4 370zp2q 4zcdob2 2zy3vsi 2zy5azt 4mgdueu 69izco0 3qztmwc \
      5p7f2vn 2zix3nx 44sgpj2 41fr0rs 5p6yujl c1q64w mhuu8j -5mii9z ajeuq7 vg6uk -59yknr r255hn 1z1x2g -yg58dp ilbzd3 -5p5e1l 2tzxgy 9jvrjf -ulow0 \
      -3nhj5h 5al1fex 5a28kpe 2jhjh1i 24pz9ms 10tuihz 10xho4s 2jipto8 2a5j5eh 12ntdpi zeqt45 eyi1xv gnw8ma k4858 i64t8 7lviu 7yq6d 30fgs 3c1qh 12ojzo1 \
      7p2fhyp 857inum hllcku 3pem1c3 imi65c 4p2sf79 7dv38v5 6lwtzbi 1ut2cy4 2m07mda 1ns7iks 8pa27lt 8p7y8jv 1fucqrs 40nko2c nxrzbb nxxsce jdypp ojerg \
      o5qr0 6zjy4 8pgqr 6vnug 29484u0 4h3mohn 4aw6bit wwohyd 1qu5d99 vn1ah5 4avbg3v 7bsngcn 84769w9 1lgy9zf 30fkocu 1rnpxej 5v596pd 5sajbgc 1g8x61a \
      2l8ncu9 n2ljup ndz5nu 1gcsmnk 2p9ehgm 1nb5dkw odfcao rlz17s ev1wpl j7y45 nnama 8v933 8s9q3 41x66 3alvc 6s9mlcg 7s9ev62 83c6wyo 2bwq91d 2s2u1zq \
      2f84e6l 5tl95j1 4ttpkkf 6uzks1e 1lsi17r 1w3qbj3 2a46kpw 17sg0wa 1mdzp32 1xwaeoe eux2kq nptqlw hscled 104g6l3 c295m cik3k 6m2kk faij8 4betho \
      hefwj 62ir9 vaw79 8ilk2 98wqa e7nke curpu b6des bwbn0 11v7zu 4rrff 77t70 ym8r0 217eix bmsmx 6asip 4h52o hksdz bs0gb c7f3s bxe32 94m5y 1713cb \
      c1nr8 d4kdk 3y4w9j bfr6tp 12m80o 61lf2j 668pv 3sdgn b6h0f ftj4pf inomb 2p0j2k 1biplw jopo3 6gpvo 3yo38 p2ell 2c1urx8c 1xcqnoie 21sdn0zy 1thiouuu \
      1abz7k3t 1nt8as94 48apsjh 49nwqim 4e6mvqxj 1kikmw18 47u8o44 42ljmk7 3q1or7vb 2roadrha 1kxpvd9p 1xe5riu3 2brt6v00 348g61m6 1aez5ygk 3qb1shle \
      46zacz9 4bkh4nw 28m3r5jh 3j8qyxg2 462ojkt 44146dt 1396w14b 2fdvfifc 1kq9s5bl 1qjfkmz2 -75mbua1 -51i0dmp -c0gjo46 -a08u80z -66nuov8 7yjx1gj \
      ygzw3w 6q3dfc9 -12wyayfi a4z4ocl y6vz9o 52bysto -fwumugv -ami168s -2p0uitl 2arofo qdzgcaf qhq7ajb 15946z d7coi7j 15eyui q9trea8 147fsnsz \
      16sk89ru 9o0hvzv fqueots aaejbhs ja369d1 ajty78k jjeglyh 44c0kox 46bo4rx 7mp1q79 fi65phe 2zb5f9sg 2wwnthts 7b1092n 1dfoldhw 7550gph 2ait3cn0 \
      4b8grinz 4jascuv9 vxw8bxl 1r7gzkzm xlmrw2y 5102y9im 59mb4exc 35rv3gtc 1yurbxrf 18jcm1gs 16ihgc0v 3wgjyh 3u3th6 5vfbje 13l7kh 1nla4o 1oludj \
      1uheqz32 3soai1rj 3gx8nc5s rp2byaq 1g1hstt3 pbc3oon 3h3gy2re 3v83icow 1ehlhmxx 1jbnty7e mbtzo88 k29d9xv xmxo4q 2v92zkr 36rlwmy dsu37a 1b35tha \
      fc8q7x 3l48goa0 3623npe6 1mb90xf0 1cuib04w m26lfal oz1g13m 1mvof64t 1mrl9jkx 29y4mo te8wrjh 14wukc 14zp0h 1mcfihvn um3mutu 1w05edmc bdnxxcm \
      d9heva6 pa0bc9i 14yuqod2 ze8vn0m 12g2ds9r cmozwfv bupdamk dpvqowg aw1s77 8q540j 96j1i6 3asou4 2s5l89 3gzs2n nrij5b 39cw1l ng76ma 1j95x7 1iiusl \
      b1gsfk 3503fw4z 40xr63ju 2kltubv8 1aq02iav 12aescma tup3o10 awb3qm 2v2qf0 3vc6jt 28mzl4 2a62gb v9ztjpc 1ci675 126aob 2i1hsv kfz4njd 35mx33 \
      1wbcu7 3m9068 cf8s7y aqadm5 4tarxo 210gvv 2iaahx kfannl 3fo655 1mwh6o 19zpi4 2dzg6q n8eq28 5dpxfg 2dwwll 2ndh2o 5v6e51 9i1x0qh 3rhtq3 11r3fcy \
      igcf6zt nmc6gyj 4iw7mc fptjbl 1xsv8mx 9hh6ht h8ni1i4 f3viutp 9afb9p 48e5lr 5cslmk1 1d90qxfd ac36qka 2y7rau 5ft9g8q ea1wsy3 5ytplj2 78hj4wi \
      5kafhx8 498k9z2 548gim5 2vjf361 2vue3em c7msfjq 7p9d8hv 89lo5in 558nogk 4l04mso 2wswt60 2wua4y7 5yqfxj7 6ev44px bonnrgr 49acgt7 88lgtr8 2vg67m4 \
      2vx6k71 4zd0vdc 7p97ime bsyd1gk 55845dg 78p30j1 2wqb5x3 2wxr0av 54yo2gx -4p2vfu gxk7as 2yk5cg 7pg5k1 -7b6yip -21yqc vwrvh3 4b5z94 -zrw3nh \
      -y87e3g -97sxtj -7iwte6 9s3sij wog138 2fgcvv 50og80q 4lyew0e 3edxj58 1rxhtxs 17ayukh 1b59y35 3egnx3b 2zpvea4 1rsuc5d 18vdvjo ndl865 qks85r \
      2j5eiu 27splp xgva4 zkyd9 d2cbh ex98a 1ry8xbf ak1buh7 beiej3s sfx4i2 52kny93 uq0xn7 7psx7hm a9qp1u6 cgl8ew1 2lpg81o 47bd0wo 35ouhug fy40hvq \
      df7mc5t 5bix560 664zhkc 223tlcb 2g1ojny 5bobs53 5ggwl11 pq0jl0 2izoy2g c7ldkx bwv8nj y1zume b4kl9jj axk0g2a ggzfg3 5acpxit g6liy8 6cmu2w4 \
      7z8woey 9mzbm5p 2441r0l 37id72m 2jxuiuc 9n2p2ai byu1s33 3guhnl0 4ln0gej 1nkysf9 1bzygo2 5zi42vo 5zllx6g 69jaw 2zqd4r4 34qxd 34p3k 52mead4 \
      54bba7q 4ppge5p 1qq0y2i 1mac6u8 1lr2oiw 45yzdu6 @1,1 0 22zhox3 0 0 1bnnpcc @1,1 0 nttuo6 0 0 1yv69dz 1n8c2d 1um5p7 rk5z1 11vhnt 7wzkns 1524mj \
      uf7cp 15e18q 13pwwn 126zwk 1lgbt1 99fkeb zjm1t si8mt tv8ino p6mnb qkmun 1vwwxk 1cyw0j 3ygp1y pmxic nfdml q2y1p yhmua 5z1a50 1a7r3f 1j1x2u w4nk5 \
      qsmm6 5yd5nx 53bljp wbqbgv 73t0tr ddnjxa ze2fb g1avh 1hl9oh 1ct2ekb 7qocbv m7c3p4 47trsg 2p6g5u i2zr7 iwpla ey3dl9 19txf8qn 8n64nhr 8knlw55 \
      c0bnfh6 9fbor7x 7y2d99k 3edmrgp 3eppyh0 v9kw9si ex23ge3 pm9jqtl dv21c27 6gefc53 32tzpzz 322ufjd 8moippv 8q50jjk taeql3b 9fldm8m rp0q1ed 3e2yl7k \
      3f41ryl b6rhsxg ewzg74v ozg6qyg duzxgx3 lin1lel 32kd3ox 32c53op 6bhnakk 2bsld57 pss24s 4a5xxdp -ap4yfh -1qc9ys6 -7s1qtm 10unl5m -3lpx9j -3lw7a61 \
      -2udplsu -2fvoivh -1z8tnon ejq5zd 12tktw2 6bmkf0 12pbrw9 1av6aym 15mwlyn e9c6sh fc8ilx co20gf 15pa1ap 11j0s68 x35gi5 dxm6bt b1zsvo ca9avo arm8lo \
      90u2qc 36zpvt 4863pz 1955lk 1hv97z y2fzew q8bls7o qrxvxas gk9sw4 d0ncttz gwnrot jnbk0a8 v9pthuj 13zvv1nj 6ra5ibs dr8vazn 8n6ednp 19nsaikk \
      117wm0y5 p2yb2ad fqossol 8nafamm alvyb25 p31yia7 vqkl0ft q11mxmg 9lxl4r1 9yycah6 7vpfhwk 102hh11 65f4eq8 5jlot59 hh00bg 2ootp4v fr0s99 5ijgnx1 \
      msclqbo pd6fb82 2case7j arqdc9w 2lu72k4 191pvpk2 1apxko07 3slc98x m0uuq38 1us30he 1se0lqn 9i6ht0i 854vqps 7hvy81c 32t59oc 2fecr8k 2u0rv1f \
      ppi5hx8 11i25b pq2v1cq iqfv3 iquyd cumvr13 4fz5qv6 @1,1 0 27zkvfl 0 0 460mkv7 @1,1 0 230bafl 0 0 d3vlr5r 5y2w79 6wo0xv 2dfa8q 2dm4tj t74yyz \
      2ewiaw 2fji3r 3tgfxi 3ogbtw 36ax5z 3d7505 hrmkjn 2rnjzo 2iudap 3ekjj70 2t59z0 2hfwwb 4izvyh 36pwzb agsfd4 2qvi8g 38gimz 3ilmc8 30hzv1 gbglne \
      3csvbd 3vbmzm 32vd9o 2m2e0h 22fvoxi 9p359e 2twatut 1k0rx2l 3ibim15 6ewedq 1s4sle 6pr6us 5ppaeob k5utaa 2ovwhhn 9c7wv5 rokh1y 2ecfqp 2k34bl \
      18m1648 f11k1u6 8xhesyj 8s7c49q 6r0zlc7 5l086ey 6lkfp24 2vp4hym 2vzuj8j f3e2y1o 9k1uhwv 8jnxpw7 36uocxt 33f7a4g b73st67 57c4g7s 8xdjfpc 9s6ue6k \
      d6pw9tc 5l6v1vr evz9ku7 2vi0adu 2w4ylss 55oz3ds 9k40jte jfzu4ii 36m2ubi 33kroy8 60cr2bx 577jmbc 6krrdua f0ao2x 8van75 4hlzz5 7lj3qa -12a5y86 \
      w2nq0 zvuhk4 8rr711 -1cihnag -2c6hbku -54issk zxq8vk 8pygby -i26g3w 4j8vbh 246p8a 22s7019 23v3lct 11anfy 114yztp 11u1y3 23l1bvj 3eqr4hv 3nuq7en \
      s3j585 1d0klnc u6lzwp 1bx2w92 nsx5xf 18igpri 9t9tkb 945uvj icmn9m 1bn3fv3 bajtbbz b9bdq42 mj8v92 5bprx16 mgs7da b8664up ibm8mq7 n1abuj6 3wttfy0 \
      80ycpo8 4x1w6e6 gbns7y0 g34x6gx punvt2 7xd0740 cjx3mj cqkjzv qppo5j tt8phf 6qgkun cl7m0z 369dpa 2udxe9 eq9zw5z nhqkown lcyvs20 5t2xag9 8f6zcq3 \
      5a3owlr ld22eno dihdlxq d5548ko 60fd3w8 3p5fh7z 5uhpeey d5dg4nz d4arzsi 23dm8s 6jw8qb3 11k9un 11nckk 4i4qwcx 1z8fvy9 4ukjtsr sb7wt5 uheyti \
      1xdr2jd dny34y bcngtp 74cafy 4trinu 2ijlh3 30zzur 1ioo2dd 14kbmi 1i8ys53 k5kvf jzsj2 qyct45 bo3w76o ddh7xs6 4wn977s 57lhh9m 26vorkb 1wtqhkb \
      pl3gng 41zecn 5l8dde 1k3e3m 20psz3 ao8uk8 2t0ffr 27ewlb 1nos47 1xdxiu jvw0le 2dq4oe 1uzdi1 5cbw7q 4scif8 2881ich 1o7282 1i5g79 32rgd9 3ykgli \
      n44oq0 1g5rnu 1alnco 5mhur1 41r0f2 5t7nj4 1z0isr 1y15tz 1imt54k 54ds1z 6a027l av7vp4 1dnoo7d hzvo0r 2p5y11 3d2cc4 1setkn 5m3332 1im425r lytnsu \
      nvy862 1yka1w g9aeqt a8c6nd 1k8d9y 2f9ygur a54fa2a 579jvj5 5jymz6v 4h2mwta 3jddk86 5031aop 3033l0e 309u6vd 90xgzla 5wl3uqg 5vgwt3l 31y88jg \
      31c4wis 5n5v56l 43e5kd1 578v6km 5mgygb9 90bw9tl 3jdrmit 681ieif 302h2ru 30aeh38 4t767rh 5wl7via 9xu36l7 31xfgkf 31cmhqb 4i8p9dj 43e5ipc 5mpm1ph \
      ij67f6 fxgnya e3v7sp b08hj5 -1kpdd9 -2w6l75 sqipq7 -cwijs -jae0yu -w63uyy -39cc9t u4zyk0 6qen7b -23fpib euguu 158ccv2 1t4kmkx 1htgxk2 griuqt \
      lvrfmy duqabf 1ht27gd 2blktbl 23ar440 l5bkmk tlekqm j1q8lc 49cvqp 2anq21 3w5wod xp44d usqwq 1l52f2 y52mfx 7rw21km 7r4qo2u g3y92n 3nplvyi g2dngf \
      6jw91a8 87twa93 9tfubqn 26u6omj 3a4f5pv 2m6w19k aiiip46 a9d1w2d 46wpapc 4bjx43p 1q0ly73 1rjxerp 5ebgh40 5ebnzt0 wdsg 2p5k0sr g6v6 g6uk 1e3l4ve \
      9y8jhad 9p8cusc novioa 4l56ld6 n3fprh 9p84s42 6cjmel7 7atilw6 2my6tj7 1zggeup 316tbl4 7atubrq 8mwav43 3bsr84n 39tlvhz 1hpch2g 19effob 1xa84nt \
      19mcelc 29dxc3i g3ouf4 iwyae1 sq5t1d 22pgp37 1xoydma 1vsda1b ojcp2r m9jcqh nv7djj 1jc7jp2 27n3z1m 2c98mxs k3pdnj ulvl5a l9mzu2 1b4hy8j 1e4ven5 \
      24taxvz dklzaf m4fs79 ksm6kz 4332vhd @1,1 0 21jjfqo 0 0 1m90nsj g9hoa hxckd 6pwl5 c65lc 3i4pel bgq0e 7c1e5 6ajw9 8lro8 4zwkvf j5dh3 9r1d2 dagpt \
      dry7n mkvpni 5pmm2 6c1ag j7k4b ni1yk 1n1kl6 5a92a 4qt19 idot0 i7ur5 3rl2md 8v5kn 6to88 1lq2h9 impfg wf7xg 1mox0z r0pgub 1id7iv 73zfi 5obn2 4t3on \
      jhhmn vrcp3z 3c4ra4 cjqifs 6d4ib d3giy ae4ck 4silw 6iluig 2o75q0zv 135ieaya t59dadz 1eflqnu6 ypasznt zd73vfo 4yria1l 4x74j8h 1w1syj8n 15blb086 \
      1b18py4l 1huxmc4s prj584y 4umirrz 4qfktog 1303s3ln 19kihrax 1ivnek84 ynnhf8n 1pzezvly 4wjui3i 4zrbdmf 1aau8lt9 15e6ty3u 1rur7i3c y6xvov4 \
      1ogjjdbl 4svoldt 4szn3k8 t7b7yjv -2qr18iw -3taxgse -42a1qw -5wh18x8 -4phfpju 2x7yx60 thch42 51toytq -8zjrjq4 -7jnjpxy -5n8tyn7 -9k4r9uc 4docmi4 \
      utyswa 1hx90iu g9yc96 n4p5zt fmf79m 6uaim8 6kefwy 4mcmon foxk7r yfr3ui t96wo0 6t2h4y covkc1 5s6uj0 vo3w3j5 knv1u0q xs10jc8 7lkptzx 83sjnwx \
      cf86d8p ie4eor4 1i0ex1ic 1fa63wkn 814x11h me6rqqz 7mizmzf wqhovf2 1xyo0lz1 1yvrlyfv d6zxib5 ski6kg6 dd8nkb5 27x17wef 2bdcu6wf 1bdm08gp vmkxpu9 \
      iqzqv63 hz1744v 1b2vhtlv 1gdqyn3m rmwkyhq jeisrrm be1ddod a8j8itc wdcc3zw 12gxzpgd 1a1wcce8 anitf87 f5mjrc6 cr3yi5w l9q6mu meng51 39iykk a5ib6i \
      1k3l3x 1h94jo 573acb 3gzmrz 3ysfe0 1feq7v 138hop 1mqahl 33xo86 1p729d5w 1pa2pp5e 1jw1h1 uli9e34 1jysiu 2j7u4oa0 2t3h6j08 12oocjse 13x5xqcz \
      gxi2r40 f9xybn0 7zhwa4 1z6n7h 7vnq7h vuzbx vfo3n 3iyjc0 13slnybv 17fdtfii 18fajfuz dje5bha f43qiy9 dul5s88 qhtcwj lqphd5 vyztdr 76jos0 8nzu6j \
      ak7893 u44kan1 s1n6ax1 skt3stu 9qjcx9q 98ng4h0 9x6w8rm a4r21c4 bkayxsw b9cfo95 3jznb8a 3y8fvek 3gmclxy lxlwgay z6ws5ur 13h048ns 7znyia2 edowc84 \
      8ynjfuj 1icbhgok 40m5a6 1iccf1lx 208dwp 208f5c r55uxb1 cfp2jsz 2y0j8v 3mwz52 1wq2hf 1q2mhi gglf7w8 1t0ypm 1yq43g 2laxxm 21o20r 2ejbqf 2t7o6i \
      boizz5o 1p9j0v 1rmuye 2wmwkzk 2r0lbs 23k66d 3yaqkd 20y7l1 6puvdl 2ap20u 2mh1y8 3pt3ev 2pmezo csdxr6 2gnmct 38eqt9 2liaj6 2ea5em bfc5htj 15sdgrk \
      629ulil 5dql1x3 bl5ey41 36qgwfs 3885co 2ag7bmr bnggkak 694yoad 891pq91 3dpwyhl 35lsucq 6layyf 70qje0 2eniied fldfl0c 8aav7nt b58kc2d 7owskd4 \
      5sxgvi7 5oq3qxg 2vfthvx 2v93a0q eswlbz3 6rts6c8 dck0ni7 d0ehg89 47z7w9c 2t4nh6n 2we3oe3 8a74xzt a6ixve5 duld7uu 5t2ghg3 dxd584a 2v9u0dj 2vfx2nb \
      6bjkudj 6rpo53t 94kr1bc 9z8mmc3 e9li4jn 2t1c6r8 2wk4tw9 5kr71g3 -10h1f5p -2robir -1bxwk3c -hdzk2 -uoml16 -4jejdd zggx3t -4sd05t -1e1oagy -ajb1j2 \
      -115484d -1m6i1n8 oe92lo 12b0kjp 5t7b06 18zzfd 5bjfwn4 5b3pozb mg9ya 2nckk80 mefkx 6nli8ig 8360y1c 2pamd6e 332rosq 193t49h 1147idf i2aru5 c2wqel \
      ixpv6a 4g2arr 4nspdn 6ywdp5 28vmtn1 ctumerp ce479eh 11rwp62 5sd2wpk 10hkvwq 962n29v grmvcvo iguu786 3gn0fd8 6z21tfb 3ta37rw jj6uzg9 ia8n1op \
      ac620ei 7ezxz0t 3xb6mom 46ykzln c39sxw1 c8xw4xl mbakh5 5xlrkrf ay7fpp at4z8m 2uclasu 5qxz1fu 5v0lq4y 14ph73e 2bxeo5l 15ibk9b 27jacdy 25apey5 \
      xzpj2h w7tvmw droqgm e61hbs 5norun 4e0001 2egca3 1ztair uhb37 13am0r yq45t4 d926jyi dt2418v gf5hfg 6j1qfub h3xl7x dsz5pie eoy966q 4x3b3nl \
      62ihy7p 25v4wjb 215orf5 4xn3a78 5if7rmc 8l4sws4 1ffx4f0 2hiqae3 2857fuu 202x9c0 1nqdesl 31lwtlk hu18ce r4alw5 wq4jmt 1r820kv 1f6lptc 2cxedh8 \
      g8faty lt1ug1 qxq55q 57njfrr 4c2rjbt 551se5e 1jdznri 1imbgw0 1to50px 2mty473 39096wh 39xqjf5 xnam1m 15uf4fd xwx86u 50sp34f 7zunvfm adg4ceq \
      1psun4p 3jnkhvp 286fpj9 ar160h 2t2v43 4d7db3 1lyrpi 1r3n37 aq3cyi 1rhvan 1jxo4f 4620vx 32fdeh 2un5ly 54zmz2 deyep2 2411pq 1x68yq zdtg9i 1ps30s \
      1mm42n 38ac98 24yfv2 3kx0fc 1ni8ia 1qyyfz 2n37q7 2oacp6 axldkc 2rc7uk 3pp5af 21dk5u 1uhr9s cwrhg1 oa700l gorp90 bbd4fh 1qq7tp3 2tybty 12vmtl \
      4736cm 1kj6g4z cyyx3i 25fx36d evele9 5qoi7d 1dwozz 1ekhu8 hwg5m3 25def43p h8xrmwj lwvhvvd y566i4y oij8j33 xvkauem 48fbj17 46mqgqu 1rvgd1oz \
      ul7s1bf 1f3z3ily 1fur20gj o6dm26v 4ia8rwi 4hiz99f h68mqx9 j7acx7a 1o7ive61 okff1nn 1tpydh69 46oobmw 48aqj37 y4tmltd uk7o4wv 12wiwko4 13kgv15h \
      202h9n3t 4gync8t 4jc7jw7 sfkfukj 3uuiz17 -qn62e5 4aktmmm -3ndvslj -4gr7fbp tksxbz vr9fvj 20iqjbk -6z3x43j -3hmz06e -4r4a6ef -a8ea1pp 3lq8drw \
      wqfrcn 1m5q3ac 6pvg79l pfc0ofz nu3fi9m 31uunyy atqmros 2uzjjwq b0tpvno b18encb 2qjeq8 5htz9b2 1d4iph 1d2pbc 70ssb4 5kdnym 4ph70c 29crbt 1ijg5v \
      1wt3e5 2mg8gm 1mq5accl 1mmet1zx 1b8kbv tbhe8yl 1b5k5o 17uu1bsb 296ynbbt 25mzsjon hkgaefv v3mgulg gsrhi8u 29a8kze0 26qqffq5 yx02p9s wtzahvs \
      e3qfpcs ek4ghp7 18zlzrvw 18zrwwjy js4i95 mcxixu6 9tx3mu 9tvt2d c237j48 kjmqgeq i0xnqzs 4w5i41k 7bc4tq7 4ajvse0 119dvaz 11zqggq gt7b6y fdjyzn \
      6xr20j 6sxuas 5vxs9x 46rx12 302muh 1vvj8k ym0vq 1cnhcm hms383 21z8mdll 21zcg641 8sc497 10v93gol 8sckmf 22z4kffz 231aa4gr unt8w9 11ahb4so f90cnb \
      f8kk1k 729q6wk 1gqtnq9o 1j8oy86w 38kknx5 pbq5s9w 3e36yck nix0pzc 4n0lf5 ndypdw6 2biurl 2b19op bp25svm 17fql5fq u2c15bm 198mtjte azxi852 bgd11br \
      gjrunns inegvmv jswqmk0 k5lgwpu 6auvjll 6t63cqt 6ew7pfz bfa3kqi iepoknl lot6ha5 42y5ixu 7qza9ib 4t4vduk l82nmg0 3av4a1 47l1ju 1if15z 1en3n1 \
      bz0ksw8 1gz05g 1jo1lv epj927 ckmir4 2lwim4 2hqnvq a4fl588 1rcgh1 1r901i 6ap876g 28j4p4 1vz4fg 333yp0 1xcj2y 3r513n 2j3gn4 40t8o8 ctd4tg 4to3wv \
      d8lxv8 2f3hoj 36tvr2 2jh93t 27jk9n 2q2nkvo 191tv74 5o8ep4t 40guha8 czuz968 3vrocjj 2quhoa 437sp3m d6uvvll 15r2ffv 7x71aq9 1fz4wgo 22csyip 59sb86 \
      4njyoa 1cs9mh4 29jarlv4 6esbueb 79a2ta9 17c74zdg vd1lmpj 1ukmo17m 4m0p0z4 4hgd040 1zji4rdm yxoonjg 248vchsy 18neb4an uv0ziak 1bp964em z9qoq0y \
      6d5qk18 6zct74o 1xad6q4q vfmp2l1 2frrp01e 4jln11m 4jela9q 1aswwwp9 ywfw5qm 1ax5kpx7 1rsdqby4 utmo332 1bjkpiot zf9i931 1sulhgjh d0g2ity kwaah1 \
      e0rmxjr -51hh90o -8uhy642 2ej9oat uv27nv 5svjx4e -6ccmhn9 -5ju02xn -bg5jc1i -1ra0hcf -2gc10gd -5oinorh -7kdrgbr 95iqy7c 9r8vftj 253a4jg 48q21pa \
      zq9l6m xipfzb 26q5p2k 2vt3goj 1q10mdk xezxij qbu2o6 jyto9m k3551r ennlfx i8a6v5 5k2wml 51ky2c 6wuruf 17qtl7n 1y2dv4zs 1xzmw65g lp2aky ypnuuzc \
      lo7nar 2d8evbtr 3ghxvtlv 2xt1uzpx xmnz6ia 15qw2dae skwk8ik 2dsxmdgn 2h0k2dxi 16db1ah8 z60b9ja hd5g7fq gqlfk5m 1z7j26bg 210v4rcg edjdh8f ws95ksf \
      6m9x8zk 6gcqhtm 5g94hh 5ztnln 6mlmbe 1t3fp6 2753hq 1zyqyc d0b2we7 1l7mrs2u 1ic4hafs 5z3r9wm oyhpzov 5oal940 11zpd3fv 1iipjqkr 13jp74y4 fondevw \
      gbrljwi bdkymmq 1ic0bk3g 2rkvo19w 20c51bzz nwwena6 vu5ux0x hddlrta 68zv66 33ftmt 6dici5 18axlk 196xds 2j8rie 5g2gitl 1pelik8 56z6gbd r375t3 \
      ptzchj 2ahfv82 254e5qr6 2g3uoais 1g87v6zy v8wpysd l5t19w6 iitqyto 32uphl abhniy aqznyj 1bdc7s 4lddtp 1dchsf zwk5dz 111m27d 14lvvhh bpnsj1 d8wcl4 \
      cu7uli 1e15uqcz 1cg624en 1jnix1f4 fq5p2eq hhrlsv2 i2cg3fg 2zual1w 3pry3n7 4oqhjoe z5myjc 1j0aqq2 18cdtiy 9bklgb5 8l045hk d3diyfr 2kx2sjr 3mit19b \
      3xqtllf 126qhq1t 11oih0z1 1eots8rf bdb5o3q f3bh976 fam8cw3 12mawrej 3fdstb 4ecdep uvwyo usuzm ma6k8ut 20kw2a 27hdua bclr2z 34f4gi 41o18i 6w1rz2 \
      7kmame 2nyi53 2dihg4 7rd2vnk 1c0m4n 17r7iv 1a2oy0 1xw363 8gv6x3 3kti8r 2iqr4o 2m8vgjz 85gvm7 2ft5riw 49lzpu 341mph 560x1n 2pxvlo 5zy8mb as8px1 \
      6boa8x5 6yeccwz c2ugjpd 6wtwwa6 50rv0c adsgctv gi0r2tg fgxdt8 bul8dn3 bm7tpu 3yogbzr 6qst924 4y8cvo ok9btq"⟩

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

end DiskCovering.N25.B15.PhaseExtra.Wide.Block010
