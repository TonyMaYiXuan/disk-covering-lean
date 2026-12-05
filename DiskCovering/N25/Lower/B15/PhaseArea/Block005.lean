module

public import DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck
meta import DiskCovering.N25.Lower.B15.PhaseArea.ArcCheck

@[expose] public section

namespace DiskCovering.N25.B15.PhaseArea.Block005

abbrev Row := PhaseArea.Entry
abbrev accept : Row → Bool := PhaseArea.accepted PhaseArea.arcs
abbrev blockSize : Nat := 27

private def shapesPayload : CompactData.Payload := ⟨3737,
    "r 1 1 2 @3,3 2 3 2 m 0 1 f 3 0 f 1 g 2 0 1 2 g 3 @8,3 h 2 1 h 4 i 2 2 4 5 i 3 3 i 5 j 2 3 5 6 j 3 4 j 6 k 2 4 k 8 l 2 5 l a m 2 6 m d n 2 7 n 0 f \
      2 8 f g o 5 0 1 9 f m n 5 0 7 8 f m @e,3 7 9 g h o 5 1 2 9 h i j 5 2 3 4 h j o 5 2 4 9 j k o 5 4 5 9 k l o 5 5 6 9 l m o 5 6 7 9 @3u,6 3 1 3 n \
      @3u,1f b m 2 6 b c m 3 7 m c @3z,24 3 1 2 @3z,1c 9 l 2 5 9 a l 3 6 @7y,6 @3z,b h 5 0 1 2 f h o 5 0 2 9 f n @7,3 8 9 h i o 5 2 3 9 i j o 5 3 \
      @3s,4 l 5 4 5 6 j l o 5 4 @3s,9 m n o 5 7 8 @3z,5 @2,3 2 3 @bs,10 j 7 k 2 4 7 8 k 3 5 @bs,b @3u,54 @bg,7 m 5 5 6 7 k m o 5 5 @3u,2e @fh,s @41,7 \
      k 5 3 4 5 i k o 5 3 @fh,k @3u,27 @7h,6 g h i 5 1 2 3 g i o 5 1 @7o,18 @r4,12 @3u,l @r4,b @fc,1w @3u,2x @7o,2v @fc,1w @3u,24 @fc,1p 3 2 @3u,1h \
      @12m,4 @fc,27 @3u,2y @7o,2v n 5 0 1 8 @ey,7 g n @7,3 @3u,b @f5,q @3u,2c @1dz,1t @3u,2t @n0,13 @3u,25 @n0,1o @qv,4 @3u,15 @1li,2l @3u,2z @7o,2v \
      @bi,3u @3u,16 @iz,7 n 5 6 7 8 l n o 5 6 @3u,9 @166,17 @3u,g @12c,25 @3u,2z @bi,x @3u,1y @fc,1w @3u,34 @fc,p 2 1 @j6,1b @2k5,m @bi,1v @3u,1z \
      @1du,1p"⟩

private def pricesPayload : CompactData.Payload := ⟨6033,
    "jxh59my 1h1c0jty r5iyy0t hvpbviq utlma8n j3v644u 114dlskz pzij2jq wbdn91y qjg2hfv 1423u5rn 5kydm3w 5i140i4 12f75dda pfc01f9 koh56or 15zxvoam \
      hre9n71 lonjv00 voi4d9v rc9ysl6 pxrw9hr y9z4wvt qldtb9d 1drcckx1 5gntwlc 5leph0y syx88dx pl4zt6j 10g9xyz6 -38yj3wf -7j5w4du -iqylgo -wtfyrv \
      -42d3a0u -2npadc1 -3wbt56l -362wbg6 -305j6vf -3l2kmt0 1f7s9vo o8iewv 4w0sni0 -3mf9qws -39rhp0f vr7weh5 13x7an8o 1bvhtrsi alr5ars fziwd0f cpssriq \
      egrlrci fmkrcs7 6lxl9yv 65qel6h 2tb2w1z 2ls18vl 5eiohi 5dsj9r 60n1gf 1qb9m6 1xedju 1xnqlz 5ossrw5 113w9f2m 10a24sg1 2o3txr2 h0w6qcm 2lyk21g \
      po0ozo8 pq8ywrd 31ai0i ctt43bd 1ime7g 1ihns8 73v64t 7sjlna 4bl1d0 2vqc7o 1r2qnd 1liznb 39srha 1j3jr0i 1iuowty 1lbpj2 qoyfw4 1l2ht0 nl20exf \
      khrrx4o rvgea02 6ptw9a3 7xt1too 94x19ty fsxk485 u4dbcs5 rd0n6a5 6hu2u70 b8uljkt 5wesr6z jj17x94 xjv8s8e ptq8a7e 8axrias azbx0ic 6e3md24 srtmy40 \
      1qvihhof 1ldz9xs2 c4zpi8c o7lcr3v b2utoru 15wxlty3 1666fffh 6ig3c47 jidf752 314nvra 30gqmem 7ehi1rq 8ue0638 4h0fjsi 35r2rzh 1wq9fkd 1liwxo7 \
      vk4kvx 1akcl0z 1hbtqg5 b6gfq5 iw2jcc cswrlp 4zthuc6 5d54g64 1qc5o6i 27saftk rnqdkl pr1opc 1la467jk 1lflt8eh 18sdc6of kmivh1z g4kwbe1 g31effs \
      4bcd11b 3g5l46r 5jexp91 149s732 1fp3bjh 1sols00 8h5ava 4bb4eu 7jrwwp 1sq0sj 1ln7bj 359b4p 14u0a4j4 12p5r9c6 17qavy7b ctiijj4 dq9acfn ehis39h \
      14um185 1bh7f8i 1iydtb2 djapn0 i7juev fo1gis laxo93z ln2e1ik rz9ts98 6i0dulq 8jcd8nw 8ek2ygr 53xlvlc 4isimh4 4ztpiau 1kv6k8s 1jlgfyj 1qtdpjh \
      19p5bk 7o9lck k79hue 82ahwz 1uygd2 23nbhd ale4hl cr4vfk 168m7p 12zcoj ftrau5l 2spgr2 37qbf4 51gszr 16x78z 2nj08v jh7yug 39hx1a 447vb8 440188 \
      69stiv 2edfd0 1s1uq0 1zwbge 1ot0b6 urdgee 453qcq 1pjhuh 1vcss2 21gzvz 46f9y0l 5f91u71 7a7dy0v 3zxhmpa 9l1db5 kbe3ak 2ncokwd 2cbotg4 zy4goq \
      8koqep5 d0ymy0 5pgsig 5h1yrrm 5z7hru8 49i9smz 0 2yixn5k0 38iqq2rw 223qutrc 1ekmh5w7 2gat72oh 1vaw7zh8 2ko68uh0 1rc09ozn 2p59bmmj 6crc490 6avdlnp \
      3zn5b5e2 29m785g4 f87iciv ejlgefg 2kdmj9w3 2qfg4iqt 1e5q8lzn 1v2zuazo 2ffn67hr 2rufbkal 1rfkihzm 36m2nra0 68jqn8e 6gzi1lu 32i7aqzv 39bols6c \
      euwisra euxpfbb 26fzzlfr -bdf280w -i40pehm -3o9td7c -50vqzk8 -cfd9ywz -8sq3qdb -d03bakv -5aedwiq hlz89dt pymg3p g85hi0o -teduhr4 dcx8at2 4sje7z \
      9wbd2po e064p92 ix4zi6j lulta37 4u5eyjw 7jpj9h4 5l465x4 2imvhhpj 2vjgrzei 16xetlvg 13kuyvwh iqv3ej6 geqybt9 g0ofqb fuwrve h5wkfs 56hc0d 5jt9bx \
      5ltxsz s7laka3 2iu14ota 2dkx6apk cito30v 11zmp08c bsr35jr 28y6xnlw 288csgpt 5jtbbx3 12ybgsz9 2o5g15p 2p0eqa2 9fjvuh a5mbqp 5mmj65 3sr87p 29lwoq \
      23sfxa 616ii58 18lq4dst 17qbe0b9 2unhh8w ko43ckl 2sn75uu ql7g2nh n5ys23d tbaxnke 7sfzril 8l6nlln 9uvi94k 1cmllytf 30xcig0o 2vu08dgx k9ikq5f \
      179pq10t jbeog29 1sgc5be8 3rr8unkf 3apx77ri rfohz4p 1ej8xq41 nzqcg3p 49n3fiww 4uz2peka 2q3ufsc5 1qzzdgka 1487eovh zbn352y 9zjnpe 9gpthm dqdn9w \
      2ujl5r 3wzysc 44sh5s 26g8bimi 3izkkqbc 2qxgb6j4 wqbl7f0 159wkgmy phypdhe 2s9np5i6 33rxxaiu 1i8myi7o 16375n8t mrn6h68 kf99wep 30u7cgf 3jt8mjw \
      4rtd7pw y217vd 1hrg11c 19s4wgp 13h9x1l 13j0xo1 ge8kir gcvh1v 6sjvlx 6s91qk 3azw0xor 3auvfake 2zk75xpd 14y3569n 110fa5tn 111ziqxh wmf1mdj rtm6a1q \
      15d4lvtm 8wy0ud2 bay61os d95nt72 k5ntb8 aa7m4n hgleqc 4bsaw9 3qy494 7ciizi 2d8dgglt 2ftbczpk 2qacupgn rl1krjx vt5cdzp uvhbwtu fq9tda ebnuzv \
      hz1efy 4ow0vz 5cz7eh 5vx1gy 275hms0s 2m5qfb39 2wadudcm quion9q zdg7s4g tqhpz2y qg0uvp nzg18u tejile 7y0o23 8u0q11 9qn7qu 8bn33w sbayxp bhg9hi \
      902k4c 3ehpb5 3hk30e 3x56y1 3n9bmp 1qeeb753 2fy60r 1q55fj 39m160 13najii1 4gptv6 3u8leo m3gty2 b80g7pe 4pb2tk 4fsikp 3f4dto 37iq2e qmb40q 42rm3j \
      37ykrj 32bu17 4lsmf3 7nbef2 bmv3ou 5twwng 82py3m 15wi9oq4 j97xfvr 787y41 17pjchk mgy1xe3 l9tkwzn iqhkta ralgzx 1dy2dt2 ijcdag kl9nj14 egjppvv \
      1w86mdp 1fd0ioc cs84tmr 0 3b7vbfhh 2dq8h9px 1tgouocb 1ejdz9lh 2pymgnu5 2hrcxu7m 1t6hg7za ff7y9wo fme9t5b 2uhd49i4 2z0dub3e 1x3sd8fz 2ki4p1nm \
      78699me 6vsi80y 21g0jnsj 2emw6oad 1ew0fi1v 210upxus 39wcyxp8 2jn6i1l6 f44agpq fzbi2ew 20hexecb 3e9oboak 1wt1naxf 2sw2ef7p 72jki4u 713i3bv \
      2d0yz9fc -abxtp1v -bg568gq -5hjmbw7 -5icvvrm -ddbqt88 -fbio25p 7mvo6ob bh8isi ae2ljyx -ngjle8q -da24n6s -cpdftpz g94sz7x oyr9ta by50a45 5i7sjft \
      7891jtm 7qsbw72 1xyxrj7 2qetuav 22yccpp 1p8jyufm 1pr5262z 4rege2g tlnghse 2aupp3v 2a5rzy2 agauyc 9rjek6 5msvyd 3y55re 24ltjm 2a0306 4gnsjsy \
      25iooxnz 261oyiee 25tph0v 11t182br 26csfw0 2dlj3stj 2ipthlex p7vmjl1 12j3knk9 bcnzgrr aplsn9q gfuo8v g9kumw hypepo 59zt1h 5rlqap 5ttsgo 12wdd6q3 \
      2txdkg2f 2ibxaigu h5hdq60 13twsjcd f78f7v8 ikp4rcf ck9dmt3 kqf1keb 4hya2fj 50rwn2s 7fadva2 1akfbe3e 2np2og6y 2fikl1nc je6jp9q 10g4c34r hqhx0tb \
      2ek8az1b 312gxcxs 1rerg1c2 10g309xr qp5ihhq l6tdr9p 6bj08l2 7mxvhun 9wv5hfz 20som1b 366efs6 2mhkjs2 2h0o3efu 3z0s0kwk 349vn3bt 10z5o378 1amx1vzp \
      t0zbv2f 20f6tfa7 3hy1wuyv 2vf5ptaf u827i90 175sg1pm otgsr9j 3sw5k7ss 3udrnyii 1k9bwovt 1l50bp7o nhde2xk n89v5zu e6tdrm 7rjdia g19sn8 2weq6g \
      39zq7x 5zm48a 2byzmesc 2dw8mdz6 2lefiids rearn8f uh1pddl tsh936l 1ky3e3q 1m0abxv 1rwgfq9 igwerp kq3kxj kcgcfj qahpzp2 v6yvvri 147094ca 8e9aobx \
      cu3fqef ath58xk 1b6rmxc zjnqlr 1ovv8dy bog5m2 f2hpr4 k05zzf 18fzezp gsy2x0 17n5gf0 74bpfk 6zpf4i ihpydu 37110rtb 37ty7m6v 2uu525w0 13xf2o6h \
      zp2nd4d zg5s3hg 78b1v5 7rjzrg 9iomqn 2agdg1 30jr0d 2t2org 2c2grvm9 2af7l16s 2r867zn7 q2rtxfi us1m08w ve67hjf jb3weu d3uezx 60goeg 4ubl1i 3ftxsn \
      3etb1e tc0xn8b 2ycfhj 1nwxxq 305no0 2jjcor 2fl0ix 1cf2cdoo 2m1ceb 3580wn hyhd6a3 ph1fxa 56m62m 3wgx83 8v0qj6 4fy9vt 3d2u9e 2y4ydh 20c9r5 2o5pfs \
      7uoswy 32m9ta 61s8jm 4cmf2c 79xb6v 2cxgu2i 14r1rt1 9yq3y3x hoywc91 mmjio63 qhb7uhi 7phxco 9ta8wm lyl9qu8 o2788wb 4iyjxem iastpa 2ogkva9 ll5vgp \
      ch0pb22 0 1nmv9iew 138v9ts4 qs5gy6u kthndk2 1axz27is t4yxrck irs1znj zmjbkjp t3wl3pr n1lgnr7 1bgeygov shbnws1 z6nkbom 4dzcw0m 49bcmv5 z1r1hx5 \
      12fa93r5 kv64gkr sxwmnd4 1fejayeq ipoqevl o9p8npt 15cjqqq0 n2cqxmn 1bbzho9c sh8odpn 1bf2ewa2 4by4xp1 4bvkz3t xgear8d -6rtejx3 -4la7igs -1cpamto \
      -26aouof -7jjtzw1 -2q1w71s -1qghy5k -43ad2qw -302clua -38j9j2x -6vjfqjg -54f54at 47xzyzq t6govx 30zwlin 10r17fv 1qu0pe9 1whgea7 dqmgwz plq4d0 \
      ez3wj7 s1wvbvl rz1fctk cq5qc e05ctq3 6cpo9 6dd60 6tk6c5 63yu54 3zo6on 2gnz84 1fvjxv 1lwu83 93ljd vvbh28k vt9x92l 4jxdf fx323j7 4jmv4 1683rxs2 \
      17jj6my2 82efz6l jldtkkz 3qr8plj 3mogkue 54kjv6 4q5mtj 5yrwba 1j59kx 1s6577 1xluc1 9h70x0q 1fsv00ao 1eudrk2p 4dmu6fs nhncnri 4apx22q vifft9g \
      vkjiabd 3bt0a frpvxr6 1nyf7 1nueq 51qjcg 52wm3t 4thqsh 1prq9p 1myupu 1mlad5 2guao 1290pwwa 128zqtih 18f4g j4hhz1m 18f3c 1d8enpwb 1t7m5sdd \
      19va0fye k0yw7eu inp3h8t e34af60 ulgnm19 1kvf2i5d 1e49vjf9 cnaogfj kpt3mnd b586gui 1v07jin5 1xf1bal6 skdnwnj s6wugk3 c0ohgtj blnajlw 6dsbz6 \
      3z5eqe 79j7qr 1fueyg 1n09ve 2mpx1s 16axg64q 1aca9f6b 1d3wsrb3 e8bo66d giqka8f f2x30m2 r19zt9 uxbdi0 z14a2g 8zo8qv bnebra a6n6nv 5egvhnf 6icwy10 \
      8jettdv 1pwibyk 2pus0je 2976311 1iut2pc 139u5de 1syrivq djhnil g1c1x0 meeki3 d6p9mt 4kvyjf d6vn9s 1y8e0x 1y9c01 5m9spk 1mcv2tzh 1lrr9xgm \
      1j1afjn9 jp2vfz0 ikpz5be iria5g8 cpwosc d9l9df ewwi66 44j00u 4u5fbi 4mz1r9 y27i0ja 11tux0qp 15pkizo1 bcbw01v dw0y7e9 ci7xk4l 7m8461 hezgsk \
      4c8g0i 1vsnso 34xctb 6314zs 2pcklu 5yqys2 1nvywt 1ni73h 1x3k63 1r7xqn fuy3o1d 1ggjla 1hfsly tpxnlv 4biheo 4473q4 2gt3l6 34wcqw 21tujvk 2h83nm \
      31bu4s 22diuw 1okrqs 8oi5nw 21esxx 2rdhf3 23v3v8 3f4m1y dnsvsib yhlanf 3dw9a4u 4rzci5w ac39y1n 2yoc5v8 47ovr3 j3p7q4 3dcyg0z 8sibaw4 29xkhx8 \
      lvjdcp 550j809 5o8sj4 422jsrk 0 uiflb76 ie1w4xy clc9mv2 9mpg7gj m9onir0 e0uixno bz1yqkz fpm33bt fq5it40 ca9sulp fdi3zwr apbnpuu j4lw1ct 3yp9bhw \
      3t8qwsk fvfhll7 hzmg0gm 9n2pk7u dtha5h1 i7icsgf bzfzww0 kqup0u0 eljgrd7 c9gyhfl k97lz3h aq0n5ns qefiqvx 3x8c63x 3uxin2q eehho5c -3f0bclv \
      -1qpw5qe 4fqdlu -xdcsny -1mb9qt9 -jja13r -1zd61x0 -158fbo9 -169r7zy -13w5eql -1pigmn2 -2efr1ip -5db11c we7etw x0iy1n 1wd8vi9 4ileclm 4sdpl6m \
      rk63x1 1xhmj7e t7vyho 81n3dwc 8187pq7 kicpq 40kp9tm a8jt5 a92rq 8vbk8q 7vagw8 5gmm4c 356lqs 1xp0kv 26k4im iwcah ecxekqj ecij5z6 9g4tj 7689dse \
      9fv19 kukwwhn m3ujes6 68oh1e6 9d9urir 2syk2ke 2n7tqna aj9bja cxd797 eoivjn 3kj66p 4z4al7 41z5hf 4w58ong ehldmpc cn7putn 27ori4d 5pxro87 1xjodq3 \
      chgn8m4 i0jraxe dsq0sx3 52sdajb 5m0acv8 3vzwb69 99gjt3c 8xo90g0 dbyohlk 2mhycus 3s0l049 3wzzs9o 5rywx2e 8z29gac 650xpto 2hc5w3z 2my2kxz 1p4d3ny \
      5y1yjdq memp72n mffg7nf 2mg5ecu 9w9m8px 2mjil7j qwhgs8l 103phi7v th60y6u ai2p5t4 bi97ttd 8koo8q0 xteu7jt yuwijj8 db26pvu edmugrc 5noy7oq 5hlvgq2 \
      9wrqos 5es1gh axzxj5 21hra0 295txf 44ntv7 j93gr8k lv2e3go lhxnd93 6q0c7i3 7i8hpt8 6lyz8p4 1g32mex 214ifey 27y6zxd ikby3q shvh33 kapdeg wxyajv \
      10veoyc 1d9uue8 a77079 f97z1b dmoyux 5nutr8o 7km0gb2 a9ez01j 1tp5odt 3b1zs84 2h10xuo 2okenci 1kmoym2 2wb8zq4 l8ika8 mxu5f3 13488uo kpqiuq 5sccxc \
      lw1q6g 2h6lye 2m8rs5 9dbyvj r73gx5j qf2ovug jg7dx91 9u0k0tb 716bre6 78mv2qn 6uvood6 9j9ogd4 993rd9z 2jsh0ei 3fuktlb 2h2mhw6 c3s5wd gtwvi2 4mit4x \
      3e9i2j jdjdur 2vjxrc 26w6yj 9sh2gh 38uajs 38dn9w yc3bz y2cvy 4qjsc7h 1pgyl9 1pk1lw m9ahzj 9oq0tp nwdkyn 2mzvr6 3f43n3 606rs2 3i6y15 e45ymy \
      1jaizv 17wu4b 1jxynk 1uhape 4hpccw 2g82xh 39gmf1 5wh5g1l jkx2pe 1fh5ph2 t5spa2 5hrna0g 1l5o6l6 4kqdwn 4cyoah 1e4vyc5 2whn3i8 eoiay3 ie7nk9 \
      11vkcjb 39z8iy 23djldc 0 1h1z2ys1 272x8ojl 11cf04az rxhvo5j ze7kgp8 14374kz0 vxe2v56 r2fpkdc 1iy62wcz 149wwwl0 1gpp829f tlk7sx8 111fc0p3 4r5qzcv \
      4m5gdte 1eg6wikk 1ajdckh0 rvol9ux 1dzbxvfo qe97clv vz1l4kk 166igl33 11z63zx7 14bilidb 29erxg6l thhyv3u 1eull9t0 4ol3vaa 4p3rk6j xtsdc8t -agsh2x5 \
      -4hv6apf -271w1as -27g7b8r -39rtu4c -3dpto6f -41n25e3 -3bbaglj -767e179 -5q83ph2 -89190cy -53tk1v2 3wsp87e sv8upy 4nqdgbd a8f0vvm hsdp86p \
      l97tmwx 3oznshi 7o85r18 4ewz30m 1v7ip5z0 1zbmkef8 fvpfjb0 v1kmgbd 7c2jbct 6wu6ac3 ahflop d35io9 eapwxc 3mftk5 4xvv4d 3yi17s bqdfz6d 109qvzxl \
      vhhyxub 5cq6utd ed7mcbb 4naxs54 s63vnj9 y22jabd ld3tgu6 bh6dlt8 8pcts1s 776ln8o qyih3mi rzftldp 10g66ce7 8967491 b5sdndf ar27gm2 5yjzqdy 7r7zm9a \
      55oob61 2g64yb3 24b19jj 1mmu0m4 54q06e3 7p253yk 5uqoynt 243lpm9 2ethnzo 1lvuab4 uevriez urado8u 14wl64q6 95wv5ul cbq2ms7 c6r3meh k4037ls \
      106fhudo uchq9pe 8ec37wj co7oj0p 71lou3w vm9a65y 2nfbwahu 2itsv5xm dujnsn8 13s549gk d6iv81t 1bbnbwv5 1ql06ky1 1ac3zvpu iyebsox ik5w07v e18r93e \
      1ckq72fo 1j5v6fus kvddp2t li4tu8f 98mc0hs 84wfw7t 7cbyhx dlgklg fs95ns 2pv32r 5udu49 35m8iy aukapha bfrvd05 2qeu5dt 4yjlu4g 18zld3n 16o62io \
      2bidvk42 2bvfeyeq 1j9sv7ti vghgo9q ktjm7mq kqb23n3 f5iq41p g5n7mvf ody77m3 4e8t7v9 72occhl 6mux1ty bk4jrxe 7xqhpw8 ctdw8gh 2u7rjyq 35bzpds \
      4l1tmxj jyi4so 57hyi0 jyak6v 2axtuk 2awydq 8tqh6h 1erezbqb 1gx5oqil 191spkbm i27wdjv g122jz7 fdid4pi a7phzgu eeuf1ij gnd70po 3ke6zjr 5ta78k8 \
      44bj3mz 59w8gv6 3n0o38v 5matbb2 1bjv8n9 1enp22h 21f82uj 24ykfe 88w6oqg 3avzya 2lyqri h5xml0 desli2 2gb3o5 3bdluc 1psx2a 1qdn1f 1v62ha 1q2ity \
      h57wn90 1z0y7b 18r8sz 2y0450 7ulg2i 8y9aj5 4c7pa6 4ld7yd d1d8m3 2g785n 2kbuq7 26ffv7 1mo543 6gf3bq 2ee7bw 2ajbbw 1w60ue 2e320m cz1vd1q 5v95wfu \
      79tizr6 65gsu6d ae4twik 5hbbupr 5jqtc0 boqrzh 3n0m6h2 j5xdwe8 pobhdc 1h7wn9a jlkk6x 4zy4na 5cwnfct 0 2ufr71af vng09jp 1lhkg8iz 14t0kq6q sx85ffc \
      1th2u19l 1agc282p 15les48h 1g8ag7sf 12sisg6q 1cav7qv7 wa12hbh 1mlq4q6r 4jg0gbe 4efp52v 27tfu7ws q7h7eqr 14s3opuu 1fpsusvs ye99dk7 1aigwyuc \
      1yxp7szt 14wpsga0 12qxu6vi 1viwt0uu wehy62a 220vyf90 4hc4cty 4ghw4el 11wdaxyw -hygss1m -3dxc7vm -3bgqrb8 -4r36icf -2kijy1h -87ku7pp -9djoy57 \
      -3y941lz -583yjst -4oxrpkc -6m6o7ai -94b1h38 304s4rf uw7qgi 7142jdb 4vhd3a 917xqv 9nqc8z 1v9k7d 3paibx 1zx6dz 5k3b937 9ok3kkc 713h9xh 2ezmnqa \
      3217a7k 1r5ya4e 1tzq64mb 1cs8idq0 22ua7ih1 gz7x0z5 j96doku q1oq6ht 9bam21 f6c6v9 bpj57y 3wkhah 4wq0ul 30ggau bo2qg6 kb1g0n fp9jjr 4yx2ep 6or9l2 \
      3ucg9m 17ofi6e0 19a1tqbp 1po3gjan d4ogrjm ijdceei hvs2y6l js3t1s9 tn0az94 mqmywse 84hq6og 9c8zrlv 68ep02i orj5zsr 10yavb1t rqud528 a88x1wv \
      bgkm30s 7ohtivc 17ua04go zhxk82c 1ldw8o9n bdrq69d ewdcs2s iefj2fj bwz3j79 lbgc39a g0z6f5n 55n3wjw 6xovejf 3vkep1r fl025y0 2300hzk2 23gom2b4 \
      71e6g10 y32ouix 72yhyuv 29m9vcvy 2yvd74sy 2dz8tdc4 vs381y0 xh7k3sx pkfj6ss 2yt2i428 2yp2q22h 33mhx0e 1gm11mfg 1izggrv 1j1ik75 j77wqv kcroy4 \
      tmsvs7 5ncmps 8pudu7 881qqc 4xq3jma 6r8ihqq 8ehntlh 1nr59a1 2tpa7i2 22b6hnd 6zizai 1pobpj 6ynrux rift1 rf0xa 33tb68 27dnsjwj 20jdvkpf 276zave8 \
      owxczad outvm6m r77wyw6 7f6ohtb atox76e cib2ixu 2m1gcwj 4ehr75j 30o1s7z 4gddb33 369x5v4 583vxbk 13lpmm9 1agaid5 1t6umr3 mzhu7m 632nih odx9jq \
      2m73zu 2rxrop ahhnvu 2chm3chm 26p1mzol 1out3cpo todvvjo ldj9bmh my6rlmc u1u48r8 17fzpycp 16d7psy5 b9neirc fvwfl36 azlbnze 3wy8w8 8pfzfl cw5hvy \
      2o7hh2 3wn388 3dd5ow 265hoy 75qvr6 3d7ctj 3iosde 11fd7a 111z2y jxi4shj 2fwqe5 1wxk1v n84i49 6beo31 gjhmzi 2mtqyt 2hziz8 9tnmx8 3y4i6w i9rrku \
      1obmj3 1e3x1m 1t4gna 20t833 4gpjbw 2jbdtv 39fsiz ixx1hxx m9fl6s a10lt6s 38k2ykj abkiukn aj8m92j 5d80lh 4jes97 9f7l3w3 8g6m757 362nqk1 5kc84k6 \
      304opk5 4bg0ad ahzgqcz 0 18pjarh0 172t4s41 te0d1xh m404q29 1fezl3gl ycm0yr4 mpnl5y4 16fvyrlr y49e2if q4umesz 1eygec1w 4fxnh8b 4brrwcw 1hyqkeu9 \
      x1oazhe sl6e6t2 15p1rwe2 m6603us w9yrgpe 1l6fp0fq mnjptzv tvxqaqy 1dktuki1 q5gjo2j 1mkekmx8 4dhcc3r 4e3ach4 13w7tqvd x4gxq0h 1dounka8 -3zlaaax \
      -53bftqn -1691fux -1e64rez -b5464od -11acln4 -1zcfi99 -5y58zf1 -3w8cdfn -58052j3 3cw6wvt t3igvw 7asb197 -6cra1o0 -6sop2jf mjksimz u5gwbhd \
      yjm3clg 7shur39 bxtcvhg 8xd158y 1be7b0k 1bfq0so qhn92 niwr09 d5d1e d4xve 7uu9o4 72827m 4jvr0i 2ukyzg 1nfrd2 1u4mfy jal4g z3funzy z22i8yn 9neoy \
      hj8rdly 9n14h 1ao56g2v 1c461j87 9hmp8w3 lj9gd98 4dmy0c2 48wi46e 4m7gho 4dm59c 5bhkzx 1eu4jm 1mki1d 1prfv8 b3uifri 1lkvsg3n 1kfu5sye 53zz185 \
      pyzxbnp 50ct7t7 10xvc1aj 110chc28 3euc8 ihj2vxd 1ph5b 1pd18 4gpcse 4a3two 45i8yv 1hc5gn 1dmd0b 1fqubw 2o7mi 1bmarjov 1bmqwk5q 1c3jq nt8qye3 \
      1c401 1jo35p7v 297t4iqr 1uzp76cs m6cm360 qoq6g37 iainn1x 1lhioic6 1r3t3bcd smodlpj ob70e6q c3vcsjd b12593j 1ah78139 1eoco4va lzu036d jrn3x53 \
      9cs3wn7 8kvln46 7b8kdt 4kju48 8fl8q7 1n83v3 1waxvm 319nid 1df1xewu 1f1uy24v 1koc85w6 g1ygovh ieu9mzf htmquso d8jftk dp6hv2 hhzs4u 42wwct 5e80ht \
      57o3fj 6073jm6 7djnent 9i363d9 1xoq9nr 329jy51 2hruvs3 1uvx53a 1educce 28aukio h2295t kh7ujf r6oamt bpdaxd 3x9o7g bv4juo 1o53w3 1oyosa 51u7oc \
      1t5wugj3 1r8hyux7 1nn463ly lwwbzg3 k21n2gn ko27vur 4p1ojc6 5a3gta3 5anrv8l 1mg56qk 1tx6713 1mmdynm 1060xztg yeupn9k 162ti3jq b1psvdl cupsm88 \
      dib89g7 6qynvs lbjbne 57b4x8 1y1qcw 37m04o 5wzuuo 2n3pkn 5vlv22 12y4sc 10vrgk lh6v3a9 252g8z 2c7erd 2txbdu 263b6g os3z2l 3itgvq 41ru3j 2rznx3 \
      414gyl 2xnggsh 1pnjtr 1f2r8q 1tuhs0 1sk40t d5h464 29knlu 2f3wle 77dljj 6d5re7 bob3vq3 2vhnm6g 5r3klt8 7plnbb1 5t0pm9 5ho5qa 2vg7j18 45duoax \
      25bc6lg 7tykdxq 12cuak3 4l4yxh b1bxcwu 83zinpu 38gerje 0 k8d6e6x psho0l6 h9p19db dfgwuax sihgfam k54447t i7pu686 ml7yxmc p1fls70 if3e8rc lcn5b1d \
      4gzud4b 4dmoyem 15397h80 lu0o4wu eyhe4ak odkklq2 dgjpvwi jex0om2 oz8ipst i9hjxxx z45vl03 k26qhug ic1qhns ti5mluz 4euysrn 4gf3dkw qgzh2b9 lvof7lu \
      t0b6v00 -20ku0uz -2ta3c54 -8tcp9p -16wcjvu -3uzk5j0 -m7ywcr -1luu3y6 -3x0zkqi -2f3i6fa -2wzjuj1 2f5zpo7 s49ghg 1unxscm -3swpvj5 -36wxpkd hctaqny \
      jou7q0f ndgbsbh 5nm9yjp 7m7vodt 6ppo7az iwbwtz j1yd48 1edou8 95f2jf oe70v o6zu0 6kvj2q 629yck 3wgzd6 2et22e 1fh7sr 1jv4nb 17zm8u jy6jyjy jxo348s \
      lzf26 9yno54c lyupj qjwjws3 sb4m19b a7zeazc bjs8c0u 4g257jd 464odu4 l9hq0c pg71kc s40t3k 78d1kr 9k7o99 7zle19 7tk4kb5 jx2ie17 h6xhdb6 3gtdqy0 \
      7mdgn55 2zqep0f hy6ttyt pm2yumc ke46m5z 76sipal 8607llu 5q1clcf j57xiw3 hdbjcug q5ylfv8 5azv999 791a99s 7zpkgfe 7afr8d5 bz3rc3g 8l45jtn 34u6a0o \
      3owoivo 28wpfju 7pfx3em xji5bka xgjoajl 3gka9xr f0t12a7 3g9avai 1b8fyoro 1cb1obtw ev62ip3 ko01eda 6i5jvsp 6cyfmsx htny56n jvtlrzi aau8pkh \
      7drbfnq 49l9yiv 3togjmb 6vq7uh 3wjzv1 7ojdi2 1gdh1o 1mgqwm 2v1lud seucb1d tcjo494 vrhmusp 9bbcq02 aev799h a2wphqg 3fhewad 461egwm 4w4c837 \
      157d5lt 1mro7t2 1cd7zvp 19ta1l8 1e54nx5 1s1f9hg ecvszn k2ioqv ic4zj2 9e2wh8f c4lcsna g114tym 3174s5v 56dlsic 40bnkde 2n4rsp5 1rm8jrp 2rtoexr \
      nelrbw ok5scc 10q5kzu 4km5zjb 1j7elu8 4yu3g4r msnegs orjhvm 21ugacv 170c4anl 16zajdwy vgcon5m fqmxand biefwu9 bioi93w 5w26cli 78mp7lt 74j47u1 \
      23siusv 2joppzg 22lltfi 9b5xxt ef3w02 4jwv4f 3hvy85 1akndzg 1ihc1w 1b4tus 7d2pkt 2ot3kh 2bq2w9 9ufjzv1 12f7bg 13a5me 2rdesn 2jf5b0 as2nta 6f52cn \
      la6rij 27dxd2 2rze3m 2xb8wu 1x0els 3fk0nr c0ihet 1qrqtr 20bbcn 1a8t6u 1ksjce 8xkwg5 6xl1ha 3s6hazs 2n0c7cn 2qxb4a8 2x2zt11 5l95ym 8e3s2v 6f6w8q2 \
      1rgpnur 128a327 30937yg ayjtpe 4egqys 4tgnz8r 4fcc5yo 35qlus9 0 acjmokv smtk8gd e9zw96r bs4qgr0 c4dxn04 grfasey cz1y7v6 b0wqmcm kgde81h fl8yrko \
      iqep6uh 4c4jgva 4ckepa5 kusaqwy d8on6h5 ava7um4 iu9z85a brgbbo4 iqbrwin a5uzzju czlnutx goiktfj fmj4dy1 fjlmwyv rqashn1 49fyp1x 4ekoazi e7pn7id \
      dbi6vsw iexy6mg -1a8hz2r -27j5ala -5y5gxx -pfhna9 -194qpdq -c9e78w -rp67tc -1a4j24l -223clcx -2i44w5l ofsfx9 rp65fm 1h2wdk1 -1xzmg40 -1juwwia \
      gsetqvk lqu43u4 qua4x4l 5l1gxtv 8xen70w 6w5gdav 8bs6u3q 925nlrz 3retwp9 3kfabzi 1m0c68z 1hbgvl1 cizb3a eos0iw g4smfs 48t679 5gsofe 4nubzj \
      3cno0dr dhbsvt9 cd6oo95 1jphaah 5pjjye6 1f3lqy0 96f8b5z b2wbaa6 75ykk36 3pi3vx9 2w843uk 2ec10w6 c1e1ipm dbdpi1f gto5lrg 3stnjq2 5b7p34o 4svag82 \
      2awsdqc 2ufe17z 1usrxpz xoj2qh r4woei lyrku6 1uqg66c 2yr3npx 2c9zla6 rmyw5j ywipvx lthpko c9r576w b3vg2qz fabe2zq 3iwlvz8 4e3cvbu 4unfrw4 \
      8rb1gds f7zvnnk d3gg4rt 3lg9fc7 5dk6cnd 33dcqsr ajkropd wr1gi3y vy90x3p 4l7majy dwnd4rv 4h6e1vf mu21pzs mpk568p 2u3saed apvd9hk 1bxejv0 1c6w8mb \
      36snvfw 3ut8r99 1yl74tm 1d5hpa9 u82jgg oztl8o h2oy51 rrt4uz uwfuth 69ddr5 bbv6uh 6yrdj2 1wh8hy1 21fplsd n3osnm uh2zvy aa4at6 9l4sa7 x396gf0 \
      wd4w287 nlo3ge2 c0x6vhb 8ks8413 8rpf4vu 3f5dovu 3tywm2y 5laeiih 10qsoas 1o24gem 1hlvkg3 7cfpok1 4xw9y54 7uw76bz 1sv5v5n 1xe5r0w 2v5f3ou cx89pd \
      4f6elk cqzvor 1wcpxe 1vfr2o 5h3lh8 koe2jjb lylgmxo k0lr7nv 78wuxjj 70kpsoo 6ltazew 20lie3b 2hbaq35 2vjdbj6 ofck9u yu4cvr sbe82u 5q97q6x 4fkr0tn \
      5ffck3y 1mn4m0z 1jka5dr 1zteof3 1ijaa1 1zof3uw 3u5ajh 2sabky bythih 10w6qvh 21lc9w 2efmg3 151wmq 13hi48 5l8h4fa 2rv1qk 3341zg 4lml6u 1ak1nx \
      2afydr 6hn62g 72y23o 62tpcl 5b3z2f 8j0iki 1hppox 17u93f 23qnor 1t7lh3 ge4anc 2yz37r 1umzgd 2o2d0w 2p2ot5 1zsxkqd 2kjz1ss 2djefrx 2iq3n65 4td9is \
      avvuti 17uprle 1696y7e psto10 4k19jxc 9n79vi 4ps6km 1tduoi8 2bikhcz 16ryu31 0 rpy1iv4 aq9qle2 kt27zmq fj01zyo a7jzx5a omy01db j9ac36q fg2id8u \
      lgqbree fwlbzru i36uhuh 4hdes7g 4cd1rsy t14nbhx fo91lqr rv73ym7 9cnqakm fiixvat jqbkue6 cndn4jn jauriz2 u7lr3rt e9fph47 ft3t3mt pqo85pl 4f6xvyf \
      4f3oekg lz1edct fq9vs1p ibugf7h -4g35n4w -tlzdql -o13fyv -1dbs64e -15mp68s -20a9vkg -2jwnn0a -24f01rp -1u7q43n -2fumbhc 1qll3lk qn9v9n yhb69a \
      -2d08bfv -13lkx8s 8wqwgx 9qyv4c avv8aq 2xubpu 3lb77f 3a6cm1 3f0lced 5jd5922 4dnm5zl 1f38ug7 1th5cp1 14egglx mr22cnq j1ziork qdsgv9j 6cvody1 \
      7deukq8 8swcadb bj1ffq h1ej0j d16c38 4pzsos 5c61ht 3m0vaf cyh288 kmsjxh g783as 5dawe9 6polkh 47rz2s hlydo8m iddzimz nmonze4 5fdo5qv 7a69sky \
      6zas9cu 6u46pwx a5x46jd 854etmo 2rhtmuo 3ahx82f 27p8r3q 95lw4bl d9mv6bh amu6zcz 3oac082 49nfmxu 2y15g0b li7rg73 heispp5 qvbak4w 5ou412q 73xaqn7 \
      8s9764m 3f6nv6s 6i7wxmz 592z0oa 1gsnpdd 291ergc 16mdjp1 4mxo6i9 t0kmmsd t2om5ev 257wa72 dg5xuy5 25dii5u ywmn6sg 105836mu dkam7ww ewsm1a1 5sl2ddk \
      5lfpq36 mcjt7tt my9vuwu 3cvwn6c aji3rai 1l0rx4l 1jisygb 1ky7937 192o3yi 1z9dgy2 etah2s ijandh nf3zzd 2gw54j3 2pbumew 3u3566o qoegkw 15fwfc3 \
      11ul2bg 76zyy7 2938hv 76om61 z2pra z16eb 33w66p t0z0wmw rgs0qzc spr053r 9cu46fi 997vthw 9s5myj2 3i8fetj 4r90tjy 5bmn9o3 18744or 1v3dtcg 1dggc0y \
      1cyhgoh 1151fth 1hj91hr d0sikq e8m7v3 irqc4f 3tfnadz 190ypze 43qb8o8 iqor4j k58emh 1phmbfm ya26ull we2wsea oi87oq2 c6ensed 8pezz6p 97orut1 \
      b09qno1 edx9ni0 d2fn5qp 4484xd1 4vytju8 3qmus1c 36ydh6 6qjimn bzs2a9 2jl523 39moo6 1x4ouk 1h8sy4 6392cn 211tdq 1v3a58 7hyte08 13rvl1 15ixik \
      8v5726 38gri2 736lhv 3pb3aj 7i1mk1 28w1y4 256g6u 3u2vdu 1v78xd 2gibyr 5cxd7u 1pkv9p 25p1mj 1janc9 1q54kr cf26vd 7k58kw 3ne4jnd ssqa09 3pj4qrr \
      2b1yfe8 4h9nw2 1bzl466 3uumij2 e6y4l1 2qvbk0u 1bx0tsm dinrf4 598ox3 25jw5w5 3ljf7mt 2shok7x 0 12m58x1g 18kxim0f ugz4rmp o24nph5 1in1pdfv \
      13k771sf s15hgp7 1eaeh3b1 12129faq 4sylsoz 4t3mcnd 1t0ofe6h zciiqb2 1b0geedb zf53f8w qts9j5p 17zd4ntd o6ohbj1 10n6zk89 1tjb9s62 rxg6lvk zgjsqem \
      1nwzcree 4pomqsi 4whl9jg 1exz3bw0 zap5aw8 180mgxym zih2i2u 1f6ebugl -358lsoj -6r08zzs -1t36e9i -150zt4y -a5dkbhz -4agxmcc -301tm9d -8el25um \
      7n7cl3u q84ki3 32rhuag -5dhtf1z -480g8w6 -4lvr4pb -6bi9a8x sg03fm7 xf6q2se 13ko5s0s 9ddp3jd d1e0yjd b3hhsqx 2i8n81k 2ict09m 2hqvqs 18j8b7x \
      18agq1 188fav 6iv48z 5w2pjg 3ujgpw 2d2neh 1e6kxd 1jkpnc 29918u 127tlzli 1250elp9 14mt8a j2n6k3p 14jtmj 1c01rdyl 1dzxka60 ceh7ggr lql8bw7 5m75ehk \
      5e4g08x 3vglkw 3hew1c 49x43x 15rhh4 1a3cz7 1f982n elzya8t 1tevefgs 1sgb7zqk 6m5dwsj t6jcnys 6ink86w 17jwisya 17otwdlw -25c4z lt72miz -12qa3 \
      -12lwu 4t8ths 400kr6 4the73 1eua9s 1ewsv5 1p8s3m -2becp 1r7or4ml 1r7xol50 -15p46 vlx6rvr -15pa3 22fkr0uu 29fz2l9x 137am7xj v2p5nls gd7auax \
      eyhc20d 100cpu5k 1anhf9r4 r6321jz fan6ywj bjge2vs 8woh7rx 1216lsga 15xc9xoe kq8iexd fu4h9lb 8mqb94w 7tvjtsq 6ett8h 3uxnve 7b2fm2 1eodpp 1lr6uc \
      2nydx8 1h0stitg 1hsl71si 1nza7ay8 h3m3zic jcec825 j2elqob 2ptimae 31avo0r 3oct2bl vhtte0 16m4re4 124yxkq 860v6gq a3p3f8q cps060v 2nv35jk 4594y2c \
      3cnt7zf 1ntqw6u 18unabe 1vppcys fkcbxg hm7x54 nhz2hz j2utxw 4fqhy7 jjrm4o 1yrn8v 20idb1 8nsg46 254nvfme 2570v3kv 1t9b5ndc r456b0q mxwmupo \
      mx7djic 7pw2qpb 8il150h 8c6xf90 2oaxx9m 2w168ft 2manumq sqwi3gz tn64wu5 11ydn6lt 8uf1rl2 boemlo5 bbp0al0 63uml4 e5sta8 5zkfg3 1hbjr2 1vlvny \
      copclh 1w2kpu 239a85 n6zpk3b 14oibf 17j4ox b2ohbo 9srszd 213eof 1pufeb 9tl55f 312avd 3az9t0 2kc5vr 23tvpg 53g7tb 5da8wq 1qqsz2 29521j 1tnpy5 \
      2ou8lz 518i0o 3hus1i 3g5kaj 2z4p3r cfagb18 89rl2ha 4tdra0 krvpdh 9o58cy4 1e3jqa1 3nixnxt 5scqo8m adit06 6mhr9z 61sil3c a3demtj 7x2qoz3 5pom9zf \
      3848qgb 0 i2cy03v mnxtwpo f34p6t0 cchkmsd qdjyfw3 j1qwfbu gvhy5el syl5w48 hglof4x 4dew8sa 4ey89bw pw3v86n fyh2k7a zk9ip3e k05x94c d3dalcc \
      lm17own cdt7rlu is93s1n ppr1gwd gwvxl3p u2863tl t0dvw2x 4algkpt 4gxlqnu j5250f4 g096qd9 pmluu9g k1jgukr q1zmzyz -111axxe -2yahmci -51qovg \
      -hhonen -3wo8bhw -12amoc5 -1emjvee -69eotds 2gtnt9n qv96xg 1a50z08 -230eu4f -35yuax1 -2nctc7k -2r6uiw7 fq5ilm3 hdyj0vc kwkwzww 528eyaq 6q8onpp \
      633hic5 fwz2m1 g4tjov 1sl8lf 7l57gk ush13 udhxt 7duxcm 6rp37a 4d5dw5 2p6ej2 1lfws0 1qnyw7 1nr67y h1ulr6w h0ywlnf tuwjn 8iagbga ttd1e nvai6m3 \
      pwqff6g b1mccyz a61bfn0 4pdjr08 4c1fo57 ebq9qy fdow3p hqy7tn 4n5f0s 5r34mw 5cvzw2 7lr5oyr l6vtbjk j35tt7s 3d5hpj3 8g3yex6 314kxt8 lfgg5c8 \
      10eb9l7d v8k38cz 8r9m9t7 crkf0yz 7iknjie 3qhy0qy 2iw24iu 4nv2qj4 v33g9d 12sph2h 1letsdy flfh5w4 upb6lp6 ppldln2 6ndp7fn ayngdhc 5kgiiil ny0usi2 \
      ufzp8v3 m34fzhb 9j5t4c3 8sj1rp1 6wyh9cu 126m0hq0 14bacvbe eiya5ci gjpoz6z 6amq0zw 5yno60b f05y3ja h183owx 98ev86r 66xsdlp 3t700qv 3cukdpt 9diaf0 \
      4d6vp4 a6iwpk 1plodj 1uwcao 3zmzuh ori8cnj pmk8gqm pyfmw2m 8b8qu31 8pnh487 8f3dl6g 4gyvgf2 682v6uy 6zxwzbb 1kmiggg 2gmloxv 1rnzgy6 k62on0 lqi5tq \
      r4rmv1 6clowx 8jj67s 7xcs3i a15mlzt ev8ed2h i5msvl6 3gpjrib 69pccov 48aowbp ts573c i4d3ur uqmpz5 6v1qpl 72ztic bn2t3o 4yh2p6i 23x5kts 5dzbaze \
      u7x5or wug013 257ogf8 10os3mp2 117guekm qk6hze3 dl7282l 9u5jpfy 9p7oa96 34gg025 482rmfq 4dr0xzu 14hyna2 1kt6k6e 160cvn0 c5t6oi f5y2k7 4tqfj0 \
      37od2r dq6i67 1io1i8 wb4uo 1huzy4 7lwb6pm 267j93 2io6ep 1rlgfp 1r8iq8 2w9asu 37ory2 8sb1t2 6tmhwj tgaj4j 28m9y3 1gatke 19zw7d 1iwrk5 2by9oh \
      9q9sjd 1r1gbj 2jelfj 28jkq8 2uuy9e b1qob3 5qzyx3 538k53z 34e1s2f 3qxdfp bsskob 24tsgsb at3p3b 6hzv5nq 2iioz36 92v6m3 67b64d 1udk9q5 3x6wt81 \
      3g7wnqi 37ca72v 1qlet8k 0 ph5fr0h bzxldqo ngor8zc fx8wpan g0xwory j2z838i ew4hh4x jsrtf63 e0mmkpk 3xb3xdl 3y13zqc zgv90fd dwdfwpj r8pxw6l \
      cv0rfsk jxhi2xm e8u358i fxb3xcv qej67qd e6fhysz ew5f502 k8skz4g 1bpmk9z2 3wa10kt 3yz9ilv fa2t6d4 dw7wjct ntln82m cuu67o0 fplkh89 -1ivvj5j \
      -1yiwj3s -2d2pp7k -1b3wc7z -22scf6v -xsv616 -35jvu9 -6iltn38 -skhno 10940me -2etx41 -3ne3sx2 -2vi80oi -2coofng -o5budl 5s05xq 6qrux5 4x61bz \
      28f1iy 1whukx 1mop5d 13txac hl6qhl hd0fxx jfh67 8gvum7 j6g2h ejflmgg dkzew21 io2bawb 47y25ln 5f3ayon 5su3ul9 7qv1czi cqzjkl5 9x94ut9 38vmqph \
      45qg5mg 2iz0olg agghcf4 fi34qtn awfdox0 4ebshle 4l1ksdj 33bw67r ed2s8yy cp5q514 j1gbm18 3yfex1v 58t20e6 5xjx88j 3e955ho 58yap55 3vep873 1f9htrz \
      1mgg7xx 11tlhuq 3v6t6hx c6ma46o b0y76ly 1qmr0oc 4ym9i5s 1kojqwq 3uc0n7m zr8d5l 42sotrf fex8k2 gcvf6u 1ra7vtp kdv38rw 1i7wro7a 1fd6lmzx 8rv5iby \
      m3wxosa 8b8p9k9 16jip861 17gxsuj2 n9f644g gx95zje 994v1x2 920r4lu vcq9dk3 11q21av9 qyzmae2 cbba9h5 alcz1ul 8syn3so mp9k3f4 mpaehsu ijkmu bcict19 \
      99opc 99ocx 4z938p 7qop89 9fpdaf 1qmmi6 3aos4p 24c9za 2upnebu 4a33mpp 55ldqx9 zrwc15 1sn4y32 1738zu7 mud0moo nk5luk5 purnf1o 7g4shsi 8fh96f4 \
      868zube 2r5mc1s 1s3owpa 3bf3nhu mhh7mb r2wgf0 15w0gcg ch3r18 2z6u2l canprn 1c6u36 1bhxri 5j0arh sk1grch qlskhbk pu6ybq3 9do2gf0 8hj2ic2 93xrqv1 \
      ma5e4o vkvc60 zyjzut 7u0svy cn56cc 8x506n jv1h559 glr1ufh lwdmk6x 5nf27on 68a577r 7gafq4x 12lvz14 15snbq6 1ctm7jy chj5nr fsgt0n el3y8t 3f7gj7 \
      4zs0hs 4fwkyz 2zja8m apf8dn nohls0 1xzq7x 27vfr3 2nhxwrf 26lb5j 25rfhi 2w91p9 2xrg8o 8sf9i5 4cyp2o 38lzf3 3reyjl er9h8o 9jp9s2 3be8bx 2tp54y \
      3o0p2n 3cpi1f 6py9w5 27rxhc 2fdtag 5ggung 4x8jiz 7carxc 4aqioq 8g4izrc 1ubmdml 4jju53 bb7zrr 1rrht0t 1cw75tn 44anpi3 2i9etti 7xq2qe 44al26 \
      2dsfqvg 66bfg5e 1svalv3 1fvmtpx 8ohfzq 0 gm5m27i 19cjar9h p4z0oc9 ga46u4w tspvrhy lpt09yb i5xggmt 1876yt5w rtpu1si 43ic2tk 45jvxk6 121wasy7 \
      kzzysdd yeuz9e9 omvah79 hci722q 181o2zey g6sptft ksl5mv2 vjxxhwf i9gugf0 sz3ir8l 19tb9d66 409j1q0 48118wz xlnotf6 kxr7e95 rcu4386 ot4bxn9 \
      xntq8cc -zowyhi -8zk9zbc -qzn0x6 -olddu5 -3rv71b0 -1kpwr9s -232ftic -8yu8p4m 7cspypt rom9ub 3q94elx -3rl3znx -2facl2d -35zzjoc -2jppxdo ub04j0q \
      11lfqtov 16s7p31a aakmflp ej5hx3x bppndx9 6akibrq 75ctytm 3ntnw2a 2mp2821 1j3h859 1ci78ly 42mcne 3f5v0h 46fji0 16z206 1839jz 1ghky7 42qa1py \
      161zammn 15xkw7s5 1y2kd9m k0wjj1w 1xv8g0j ppawea5 prfk9n8 61d32 cv531c9 30son 30jow 63clgb 5zj00s 5e7doe 235fak 1ujaie 1vprow 66mre s3skwg0 \
      s3yfmzo 33apu e1w7h6p 33bd1 16l83h07 195xgo3m fky1aph im4cbq7 6t64miv 6f6w7bb 2ofr6l 2impq2 38jfn4 ssd25 yse1q 110mot a88qvii 18yd5i9p 17xh3e4i \
      4n0tp45 jxazct1 4j7rgvs 10os6quc 1c37rnip xq2yb2j evzi36h doooykn afvptrj yjae2lj yijmd02 54h5h2j g2iwv5m 2du929k 2dw3n1q 5kvlsml 6cgnovb \
      3o2vz2s 29qsziq 1hqxrwo 1b9b8d8 1xw7ijo 2j9zgmp 32rn87o ngkld9 116goqx sgwx66 18fwu3x 1aqpvx8 m1nxze icgb94 93mnzo 8ni8xy 1bko4bru 1731ga89 \
      12sylk3v ftyqtv9 cwwdit6 e9cfdzc z9ros2 o21ipw 14ibq1l 8hyob8 9rebgk eb7kpz bys4ok 54kv1j c2cef0 23qxtm 24dhsv 4y8wy7 1flefhi9 1fx7sv2y 1dc3iahf \
      hixumze grblsbw gnib4ke 933wbu beitq2 dbcz6x 32cbe6 4hp86b 3kuekp cf8sf45 d6co2wg gkxxa87 3vpgugt 56gw657 4vt9sus ije7b05 etroa7f gscsqlr \
      5hawqee 4yo01g6 67e7p5v 1io7yj 3mgcha 8p46be 3chqzv 6gvv25 2axz3p xgb8r 1b5t4d hb6sz9z 1y52ow 289y64 7aycd8 6ic7oa 3kgel9 1i4ece 2kvu3j 4pvut9 \
      1l616ng 36x6li 1hl1be 1jby04 1n58p6 1vabgy 4uz67v 2nyq8v 4bef4d mo6e86 3ansaq 2ck6wo 21snvr 643j45h 8yax14w 3nxgdo aajkzb 3klmedd mbvzx5 3omus7c \
      65bu9dg 9852py 64xv19 5hhvwn6 4l8bjrh 4da9g1f 33bfu0o 1fzjwe9 0 u9m7bn4 1xceknxj 12va5f0t u9vyyiw 11y0rzbj 16z1xayj ww4i92b 19d6qr27 117646ok \
      4htbnw7 4kcxs9r 2alyc9v9 prcwnvi 1k99w65k xcw1kax qjr3kb8 1hj3sp4u uaa3t16 1i9fglpp yzj99sy wx9zqcs 17tr7w4f 2mp8oep6 4g6vd6b 4lzok0o 1d704d29 \
      poqad5z 11ii2oug xd4152a 17s3shq8 -wmpxla -d7d2hgn -1x5rvhh -2b28fkx -6e7h8uw -3az5y6c -1z7wxki -d6q76d0 43kel1b yy3u1a -15m69q -8htmu8f \
      -4mc5nnc -4lso67c -42ypizm 101xo1r0 1oboo3kn 21cnrv2p ctb025b q2j35wk fkxa4lk 9dl7jr2 aka9x5w 44fhv7r 446xyzp 1t5nmg7 1luarxv ng6j5e oozwt9 \
      tepm6w 7gszs8 9d46sv 8w4doi 3yh7ek8 12u0jd31 117dstty 1x5xogh i26zac3 1u9icl1 qh1wzrq 10wyrys6 phakru1 azw15wu al1a6tu 7l973pw qlybvq9 oqpkahx \
      zuyb40c 7jrs46d a68ruqo axw5clo ct8ccs1 id0x3yt db6898e 5adt2c9 5hsesqb 3u0a297 d9xrt7n x4b5nm9 sxlwtrn 5u4s9ik cpyjeyw 53kn00c 3ogtz2n 1f0njws \
      40ldmvk klkv4l mhgqhu 1mdra84 194eglju 32auwgzw 2wtepa18 j4hrtgj 18fc6g0d i69b0ml 2o4t5z3r 34xamy0u 2cgyez5y 10zf6m50 whwbuv4 rnxvpwd 1pigf3rl \
      1otg57is 8idfd8x slbxr36 3yeql99 401an6b 8oh8obn ai9nzrp 4dhpsgv 3vcjp1j 1y8dthn 1m0n13t ocool0 13ujq9g 1b479mn 8pttsi gv6wx3 ab2hnl mxtk8y \
      o070hz 4atb0f aquk43 20irmi 1xau7d 2avjx2cx 273gvyhu 1ktrznaq tyk1keo kjjsxz1 liw6tqj 49fq4dl 6cnfmaa 8v991li 1e0u04c 2w307bc 1xufrsf nx1hrsi \
      cxd87w8 qv77jma 4upb8s0 5g8q8fo a33fzaq i5c2vz 3x1767 hw2hba 1s21xm 1r5cfv 84j944 1jylkvse 1jo6gc9h 1bctkp29 jlflm2p gkylvf8 go2cb8k 2q88j7d \
      486vdo8 4neoj6y zs1tr4 1oz6fbx 13cu5k7 mx8mw5s ekxaqvm mol6dzq 5jxbc57 5htuyhh 8n0cjy3 39mvhn ya7hrc 511pwl 3fyu13 exm1r2 1u8lfmq 22nlnx 2b22ad \
      egn69i7 1l0yz3 1myymh 4ldsf8 4jgr90 8aphwm 2p6qof 3je67f c8h0ub or2auc cg2z76 3iftmx 3s5vha 4gqlmd 2rm690 2sj6be 1zek1d 2jn4qw bzh4ta 4oqdcy \
      5dgmnc 45qtia g4vcsnr afojesj 4w3lhn ftyoal 68fjv1g 252l053 8p5nuy6 7tjjswv 539yw7 7rj9cm 7ltvc3c fibp7ch 36tur0p 4lbhpnz m7bnqx 0 1oj18pnu \
      pp1gzoy 19dehfw3 zf0vntv pu21wb7 1occ5oy4 199fbxk3 1ij5grvx 164k1me1 4qf6egc 4pty1kw 1kmtivo8 vqdahzr 23auo5i3 zvytcit 1q96gpjh ln6mobf zgkno5h \
      1d9dhf7l y18d7i8 19g6iili 24xl51iu 1m9se9ny 4n3dmhb 4sgarem 1866g49c vtlvjiu 1kbo19cg ztma4dw 16xveiai -8t6oqkl -3a1ld5q -3udskhj -2yvkaz6 \
      -45pn19n -7cfzaij -56s5xuc -bjptcp9 5kgil9k sbf9gw 4wesrnr -56cu9pj -8qndruy -4a91if0 -43z1jqd 12fn7sq 1445rf8 1a5enu1 cd41v0 eugtvg e82kop \
      9pa6giy ge1k4lw cuirtpb 430itvo 5eodllg 378orjc 1aw9zkky 11x4ga23 1helagvo cv5ycbi eng40ov i4b01dt h9x1dq rps02g lq0yc2 76dd12 90vxs3 5mi409 \
      liz9ht zgti3r s3w8hu 8yz8sm bpprgd 73yqik 15gmsakc 14yc9uvu 1inkfnxi cdyv46v gbvamky gj5v6hp hemu1d5 u2uoqx0 p91xy7u 774tfo1 afx90k0 61jjbtn \
      v512bys 1jlglwj7 19ti3y44 d26hm82 j7txuog arhydq5 wv364fr hnvk4nf 12l2j73l 6ii5l9k 7nbzcxb e89uy19 l49mn15 1n10fw40 1gn09hkz 9dyssxh neeee81 \
      8ddwha2 1ea59d9g 1zbpaia9 1juodxa1 k7jhkmb mg511mb ftpmqmd 2fc2wlhq 2l7k1e4h 117g1vxq 11du6u1a fxctkgh ex7zdyo 1d2g0qxw 1exldkaj 6wio6vk ndlkh2w \
      3aeisy4 362f7xm qxs7jw lpinaq yt33m6 709k2g 91yjs0 b8hddi 9vbepni cvga2l9 hjslpd9 35itvdl 5luusw9 4arb7qh bhkb79 2kt5rq bj05i0 15noxd 15swx2 \
      569xzg 1qahg0a8 1o7eelf6 1lenm5w3 kugfhlx j7m4lkt jvknws3 d2qk4qp iwi0zl5 lf5ili0 4mmuq3o 7kz7aj0 58tzj1q qpsfbv j84wn9 uv6tnv 6oqucq 7q53z6 \
      aqi6aq g5xao6u 44irskb h1rkplv 1saofqk 1vtbwjv 7dpfdyj 23tujcwe 2143fhk9 1fickcv0 rnozp2y isd0nuc jhhb9i5 hhynk9r oop1fkj pmgy07g 6dc6ry3 \
      9btr1xx 6m1ytbr 38qcmc b89mnn e3zpbm 2d0nr8 2z4x5p 33j51h 18x7i1 1nyvat lo98oar 1mug7r 1s0ilh 1p1i7v 1o7h1a 1izzmzy 3odfyt 6hpfiy 47qe7n 9ngbz3 \
      34ikdb 1wydhx 23cly2 2ajcj4 23tm93 5ajh2h 1m16fc 24ww1u 4do1q8 2nmvxn dzf00k 7j0s7v h1rm0sv 5bq0hie 5ajqmj ioms9v 3zklqb7 2uw4ro8 g61tme2 \
      19l4qyn 201gdyj 5em0bb 6cjcit8 a5gqja3 4x3j6v3 8a2jy62 6slmx8n 0 2xc2rcfr 1rsz7w50 1938vyk8 y8d195y 2a0l0xcy 1gdhlehl vb5f93g 1dexxv0e 11w18sk7 \
      1iod9ppm 2b8jd0nn 1ca0u5ge 1jzvonf0 4q6mwdl 4m01bme 1kibx4hq 1qam6yrz ybyvlti 1dyyj5yi 2qxfwpzf v6482ur 17ds4tnd 1208pxho 1me13igx 2b547ari \
      1c7npzp9 2e19ne7p 4o1jo8h 4o7twa3 1funbj1i -bz3zu47 -7n4hre4 -2zccoet -3uv2rjh -ec1ruxu -6ay5nbs -3zx4gma -3qxcuhv -32l60vc -bd1sk09 -c8wqjvz \
      -9libeuv 6cnitzc uqz8a5 4kr3dvq 1r71inq 3hovifv 3qt9z1w ojdxqh 1gci360 qbi0wi 15txbxet 15un4eol l13fb kwzusi1 aikb6 aidtw 7aoq7x 6lbwuq 44v8d1 \
      2o2tb5 1ig5bz 1o9keh fi92q 1feniucw 1ffjygor 7r0x9 ppfzpip 7r5ta 2350xpal 25agfya9 9ts20la zsixnfr 4oiraph 4jtxj08 4vce4z 4aluoq 5si5wh 1ech9k \
      1nv8wu 1vwbt5 bn9j5dm 2wfzebtx 2ux4pzrb 5jxyh3n 1d2xv9ef 5h0y8id 1fgho42r 1h44yezn luuh9db lm993l4 96kcg7k 8w94mz6 mamv3hk 12cr7q8a rtvx1ux \
      9nxd0xj c2aqoww 70ghsa6 qavurwp ne4angd 10n4x9df 74jrbxe 9xen5l1 b5vcd65 1p7ixoyj 2ui2orf4 28uhifeh pnkggzi xvvlwj0 k8g6i8v 1iext1gv 2y0037e1 \
      2oxw7tz1 meuj86u 13xf2f8g khwa0u1 3ca42b0j 3ew8cm74 1bib55vy 1euog2zh k32ymps jnp6vxv 7g3wkt 445lw7 8dj996 1jc6hy 1q8k0c 34mlhp 1vi9xk5c \
      26n1k1q2 28ei71ln nflfncf rwqkye0 nyi7n3l ifp2gf m5vwz7 ojd2dm 69tt2b 8ckkek 6y0qou 7kvpbnv 8zw75q7 cjhmnbu 2cbcbz3 3vi2jip 39j36lf 1831781 \
      t0367e 1gq5yqc a5ub02 c5kaq5 ih3sa9 l2py35 5pf3tz juodw5 2ku4jg 2fg484 8yzmfk 2xu00h6f 2v79awrt 2dbmdn0q 113s75tx twwp453 uodbuqm 83144n 9v62o1 \
      brb57y 2onasm 3wkp9s 376tjg 1gxb2bf7 1l4tt82t 1uyfc60v h2yo2um llzvrr7 k0ombxr 8pg74x nle3tb 4556zp 1szt36 31x7y1 4wlqn2 5369gj 5l1wcd 1dyo51 \
      1qk9fj 1uonft 1qjm5b njicvy1 1loslf 1kvo72 5ndmxhr 4hqeh5 4a3zxg 2azo7n 59elzb 2kxb29g 2iwdq5 2t8asj 1nkzmf 1qbzgs 6az12d 21aea1 2rx4uk 279t9x \
      3ikjjw busaf5v 12smyv9 7hufyni aroderj kqq9rou 63uaihm 4dcr2v aauyr5 f5aq0z5 gx8b7kb 29t05kl cy0au4 8fg5vl9 6c4yl4 82p9u60 0 1cp1nkzw va28dl0 \
      lkmbagw g6c1b58 11vaewej mr2l21d i4u88if qhgv9zj gttzjt2 ycrd196 oeq3yf0 hi39zc9 tb4ye7x 4903bkj 43npuc6 r31h0wo uzxm00g g71uuw7 nfsx5il xg811ax \
      i3z2py2 v8r0bcx gu0dhq5 o04gbbs 13wi7ibd hiby7yh 13ina3qe 47g01w0 45hhte2 o537b5h -6d30q61 -3fajn7g -pqy6oq -25uhfeu -4c245j0 -1tz644v -3fvl9tb \
      -1uq5wps -wxqkq3 -62w5f43 -2nnf8hh -3mrle3b 1090lo3 v27fyz 28wo944 2bziwwg 53v76zg 5gxc7wa x83t1v 25wjglh zl278b h8e2390 h7s215f 8ssab 8lzbr2t \
      4ea7k 4eftu 6ybwei 65ntlz 4ets8h 2fynvp 1jt5k0 1r10d4 6izfw pmw1r4i pmg210b 39ibm ctae64t 39gab zpb71r8 11vgkpz1 a6ztx5u g53pb6f 4lx7kky 4ceudqd \
      600w5e 6m5i5c 7yraym 1xfnta 2k64sj 2blts5 7zwxax5 tmlb7pr rawvi4i 3ndmx09 cgij636 3d2kqgw mf7em5v 13mx3jrc zaz3qqh 94m0yxv edet9at 84p5jux \
      vf6mm1w vfmm5n2 275m8 fpordir 13l1s 13khn 3zpvmr 3m6z0q 3yffbf 18xx3x 18je5s 1d5ymg 384dq 13hu5385 13gycvr8 1m2ru jqobdhg 1m1h4 11qykohw \
      1h9g0k18 19qbp8cd epbr5pm ht99nl1 cmhc767 1inqjcez 1kiupwjt mm24c48 n3amavc 9jwqfrz 98kdkj1 6zwbs6 4dvl9w 7w0esx 1lbkw5 1smnoh 2v48w9 xjb4zab \
      12plbknx 142jkriz bk3rt88 dt6gj4y bypyctx 1ib90gl 1y39997 266ude8 isg9c4 r1ubpn kyme9e 1l91sgc 1qemwpw 2dqtzge he73y8 q1usuu nwdrys 8g7qlfu \
      9dcwvg7 df39qae 2j94izg 40wr367 3mo8ewi bt0vw4y 8qa0zun cqqstbe 33htaue 3cc965z 4iqv26q eo17ux 3otlp2 evfjcg 1mmkhn 1ng4z6 6kc3m1 12cadsjz \
      11637y6w v3wj3ps dd6wi99 auf0qfp b6q9pgl emuhj4v irde03k ihgkrgs 5aih4h5 6omxyck 57ptnnt 77xtok huu945 4kxhfm 2t6stg 9iwm99 2k45cn 2oo88l 5rnszt \
      26s4ou 40ab4c 171zjd 15otsb 9mocj6c 1lrpj1 1icl8e 165guak 9la0pq k4pzzr 2gfyh2 4mtdmu 548r5e 30ygew anj6mh 1nd978 1jhgcd 2955bj 1u8u2g 30hzhd \
      25eoqu 35btin 6ds35k6 xfihuq 3pka1il 2oih7p6 9jk2swx 2zq8ayu 4kufka 6azu7v 504tp9q 6ytiksu iw0byk j8ndu0 252grtg 48f2cq 4o2440o 0 335q4el2 \
      1114qstp 1w2aww2l 1bog96at 108pbb9v 1ze1wi1n 1ae66259 1kxuescj 11iujhw6 1xsjgh5t 1hv4uhfn 110j32j7 1pkbam4e 4vb4l72 4qf6lin 2jg90ozk uovv857 \
      1bnhxwjr 1obt95r3 1cefek9n 1acwrm84 1y8bcwe9 11hb7u3d 1fzla97v 2dzrqgcs 113zzwmn 245fnw6s 4swpv2x 4suxnkh 19fu8rdj -kflcnuu -3pd0uj3 -44muvoj \
      -5hqxzkx -4e1ty42 -9rha549 -8um8z14 -43ykq5i -30zdk1t -c5vei4y -6lpr85z -91bz9li 5aqs74b t56610 87r4bq0 5x61yc a9wm3s b0vakd 28gs03 45t4ev \
      2ebxid 780jq56 ci21776 90em0st 354db9l 3x4uxgs 29jeskf 23ng29r2 1n2ju4j1 2gguqu1r k0sx2q4 nex76ty tzip9tt cm1f4x kd226s fly3do 5aao9q 6jitb3 \
      41vl8r fk1l58 vmecic q2zrwu 6pqcyv b9aqws 5je16e 1e7ev830 15zys2ks 1soy6mso dftch8d hbf70l9 kp8q2qc uxft9qc 1fxfvxx8 17we6w88 co56bic hzfweeq \
      apm6o5y 12tpye0x 28uy53sj 208jab6f gcvonjy ufn5wob em312iu 1qgr2fjt 1qi0clqo 6hrzu v8n87b0 38x07 38unh 4ggnq6 3vphx7 47j8bd 1dmo15 1av93n 1htwjn \
      7ro6m 2ftmy116 2fvcmip6 3vsk1 17x6y2k5 3vva7 24pj4iz3 2yzdvhvk 2heujiun u1rrllc z0wylaf p43sex2 380fh5dz 37zkb3tq 3zxui4g 1l0mfje5 1yqrhkz \
      1yrahxv lotzhy n4ht94 xyd62k 6d8g69 9yuwta 9cl7g8 6dce3fw 7qqzow3 a1gnk1i 21ipopb 37ven8q 2nc2fhn 6rdzp4 1ykgit 6q01fc uw620 uptss 2xxz70 \
      2m37tmji 2c1xhzz9 2mtr8blk sz0320o t769z5l wooj08v 5byaxof 75jjlwf 88ero8r 1u9yga6 2uccox5 24a1an8 jbdzu1f fmxsimd mntouyl 58qe4ru 65f4n7s \
      7lilpc2 jcdp2y 3x5s87 jpmagu 1rjbmf 1sqt1d 8veg0o 25iauviv 20gjo1hc 1qcu561u qg8of7k la3ak49 mrgxj39 14x7wkwr 1i64l6o3 1i2uflfy euzf0cm jmz4rjn \
      eu303zn 34miyu 8kgi54 ljehtx 25cr58 2knial 33pdag 369p7g 715jsi 27ck00 3sxb9o 1a88gh 190qx1 o51ea6k 25rp3i 1mmghz 1kh14gi 52kltd 7suxzs 2aqbt0 \
      2sj09e bauk56 3ni2nd m81dm1 1ofb0b 1nofjk 2ixdfs 24qnk5 3543nk 276ttb 30ns6s fl7jr4c nzgopp eg1t020 6b6wffd c47kvzg aq3v7pe 56i4vl 6lwib9 \
      d2undjr bn62lci 26u5rnm 4hsjyqy 4gxzz8u 5k3nxi bsgji7r 0 3mv6o109 145t87ne 25ajk2c4 1ebfxbg4 zo2v00e 2954xfu3 1enmdblx 1n7xw6y6 1fu6rx0i \
      1uv0ddgb 1zrtx5bt 1dhm6gfy 1njl1rr2 7043usy 6upt304 2sjg10s6 vdwtm4s 1e6iu5tx 1rhnbuxr 1k6qyb1u 1ej9eq9m 1mni5grd 1g8lwed7 31qc2cjc 1mnibazu \
      1de638wj 21kk5cca 6vysyk4 71f2xea 1ywavlrp -ipcpdcv -39cr1uu -3g01v4r -5k9a26z -3bpnqsn -7pwkd40 -34xdsbu -3lmzzdu -38lpvcv -et6vqlq -7yy6jy0 \
      -8caz1sp bzr7s7e joj5f7 7wbkf7x 3lpydb 5a33n3 5e4eee 1bz9nb 1zsscb 1czxxz 6cygm2z b3panva 8b1vhq6 2qn8v8o 3kugbkt 21szs6y 2dc3pssc 1wuibi3u \
      2nmy02pg nimremv qctxfo9 wo2mvhd 10w8qnn 1knhfnq 19ety17 f1ibkn iii25j c22gv0 19brbi8 27rbyyn 1szxbou j0opvn r9u0gs fhyweu 1gg4ednq 1ai8cnw0 \
      1t7qiugu euvgu63 ih2pp01 ku1hvlh x2wyzsv 1n5jbf0u 1gkerl2j diia9h8 lh2uw8k c0c1r77 12ipvbq8 1nzr9nh8 163sx0xt gfmj8q2 hyp4zev bj85k9g 1kwds97v \
      26vyjr87 1kb8wsdf nd6u68u n4idkv6 gogse73 1l3y6wxj 19lnwht1 22b06sjg epmyc4y j543hlc nz0llxb mfvrejc 13awrvp7 sarcm4y 9smtfkq ccohdcb 71whi36 \
      pa4pwjj 2eggwtco 2dajy0nf b3d4mgy 11fctp62 axziegq 3ynq2ozg 3yh5xb6x 7b07iub 1xi41lc1 3k4vz8g 3kascws 6hgznov 6da722e 9m9a0wg 1u62fdn 2q4sq87 \
      2rxc65n gqo2rh ethxsw joje2o 4uam6c 5owv89 6fhb8h 9dlrbp 3fj5i0 9bhsor 1gcnrq 1g0vpq 3y6gbj 2ovpbepz 2frkk3st 2nxhxb5h uayxzo4 u09rbgt x4glblt \
      skd7hf w6cfd4 115gnmx 9e0c1s c7lrkl au9y8z 14xhbvo8 199jqw44 1mxofgby crkg9v2 idqhzf1 gmcxwco gzij2q e8hlwm jrfse9 4qquy8 5ina39 6l131w in53chw \
      5jt5l99 kc3mg23 2bnira8 2j91z1u 8ii67bx 3aodtsri 3a5yaa9l 2oevm3jy 162w7piy y6p4v10 yc13oq4 38r77s 8ss5gw 6zqap0b 1wa1hr 1yzz7j 4ez0fee 6xofscq \
      1pivv7 19l0h8 41w3qj 2k5ocg 26oso7 100qzlnf 19dln1 14ow0o 3o85pz7 3an2cb 4fuac1 3iisu6 4sx5n8 4yq5yl 2nlw7c 2qxruq 1sgp5h 3m78oa dg45ns 21jmqk \
      1z9yb2 1stjmi 276stu dtzkhws apor0jw arzgc7g 79l3h7r ak6yfx3 dfm9rvc 7gtxqs php8ag rrdp6qr 3zem38o 5k59znr 4b23jss 15rz89i asz0z2 ap1g0wx 0 \
      2scnjqi6 2gs0fjy9 1qyyvdax 1aken7xz 3651djzn 289x57gb 1br8tbr1 212tsrgy 1h3o2a00 2kngvmv8 2nxtgyhy 5gtyid9 5bzwny5 3gsub6d3 1veaqs4q 1olw0r8u \
      2eqn4b8v 1aq6rclq 1zhj1ua2 3tcogtts 1bkas9la 1zh67wor 1hab2s7x 28phudu2 4elh4uux 5dveass 5easfvl 26jlwvmc 1vd9i74b 2vhocoxh -91r2a86 -awb8w9l \
      -3bo5i5t -3khyyl1 -rmwvvbs -2vtc9id -58inkbv -7xbvy4r -4wnqw7b -opmf9nh 7912mjq vu71ff d3qrxnm -epkk8m4 -e18q0ed 15oaxvth 1nfgmg9d 1unuizmx \
      ergqjyd nm48nhk gk5bbkq 19rkfpc 1a0umcl 1bzvj3 mm9qy0 npylo nl6cx bfy97i ad0yim 6eb9p7 47crfq 2cma6o 2lg5qa zscp6 1zlsa6k6 1zntqh2a hvsph \
      zt5jvjw hwb1w 2vlbpwe2 2z033w6h g9dxptz 1cv195dn 7o42tqs 7fbauvq 7ac3ef 6o1lxd 8keg4b 25o2la 2jb1x9 2rsarg iz43h47 437vpy1m 40q3ck76 8zg98kr \
      1wiyh366 8tyzgnj 26ks8115 2byuk2so 163tfsxp w8n6gcs h9xpytm g60bdyp 16v7k8jv 2iajtt4t 20qj9cp3 isr2043 vwbhkgs f5629er 3k2rsyf 29k8til 4gcbkgx \
      s8fyyw zci8vh 1ji7mhd 300pmbdf 5kft5nqd 4w4gv90p 18ohvd0b 20ume6of 139ddmfw 3zlje7qs 48bwer6x 1w8kvyu8 1o2er6os sjl0d3g qwoempi 2x51xqhk \
      35lzjw3a 1arwq1wz 18zidy9l k0hsaap iirypf0 bqt6h4 6f0ckq dcnk0r 2e3fz6 2pvgzl 4z4wt5 2odfhisc 2z7m62gl 34z6mhgn wn0b2by 129gaopc ye7736m fx5jpf \
      gi2egn krfygi 4xu0gh 6fwsbg 67qvzo baejsq6 dq4hwx7 io3h2d7 3joz2qm 5v6b5i5 4toov47 2rr0ym3 1z9hcn1 3e1xucm o97ev9 tog0p9 15jjwsp r53jnx 7mkjg4 \
      pjzfix 3fjdpr 38bf28 bhxix7 43mryruz 3vts6oyf 3a1sg79i 1ewmtovs 14pen8vd 16z7htss gw7bqe n9ckbt pau32a 604kb5 8zo1ok 6j3e81 2b9yf8dv 1yoxhtfm \
      2m46u659 nq9vlkw qth06uz vlc4xhw 9na8f8 pqod8s 7zowmo 2p50e9 4e2f6z 67d7rk 6k1bmg b5cswd 1owmkh 1sgzlq 13b7appc 2voy15 30r7b8 4gz3gb 3h7hrm \
      6xa8ajx 4wvtg6 5kqdmc 3qt7si bh029g 86gzwmp 2xiyb5 2hzq29 2ksqg1 308k2w 9eg3g4 34lhr2 30loxj 8qbdzn 9ibnqu 7pajobi 2f7xoqw fhzuv5a jpmfwpr \
      c52lro 8tovs1 74sited 65s79hw jl3jofl n2wcjdv hvxjz9 6iqai8 obq7bxh l1h79hr b7prf6q 0 su92abm 127srlx5 ppxowvf jbc5frn 15p2phwp sw8ujq6 oe56rg6 \
      z6g3quj mft1asf 16n79ond sj7nxwy 4qsbyh6 4qn3rt6 1ftn09ub tyo1z8u lqhp1br 107vv17w jd2gl98 sae69d9 1301q5f4 ocssmb5 16boebzz mg5a9up um8j3lh \
      1drp0ktk 4o273ql 4tipuwo y4ka6d2 u18rp7l 15nld6h0 -3iduj76 -4a423mz -qf6p0o -29h4eo0 -7dxnisw -1f71wvi -2xfbe90 -4a2w70j -1xpexmq -8hjio48 \
      499savh q0ce4w 3tjxap6 -5alsj7o -4shnfej pckw7ta tutlgvm z0qdbf4 8dz60cu bl6jr73 9u7jb8m nh3yrz nkvq4x zrc2j biqo2d hjrik hgyh8 5rq776 5buc8z \
      3kzmxf 23e8jw 1atf8t 1eoza9 sv2ef ux6pxax uwxyly3 efeic fgbyg9o efaf8 134wrlp5 16216l1e f5v3nac h2y4re0 6m94q91 65plo92 ab1yr9 bhhqgw dcj7jc \
      3da27g 4d29cu 3wxy1a brywti5 y9y0k8f uv6ssmg 58xbxwc dr5pqh2 4q4puba qvoqj44 1eb89dkp 18wci7n9 b2rr3x7 ii2pcym 9vv4fs0 134c6qr3 1369yjfe -603y9 \
      jkp0x3p -304vq -2zzj5 4k21o7 3lpw96 4q9mza 19uzde 1blhhf 1o720j -46uv7 1fx43wj8 1fw1p9d8 -23gak pybhwoj -23eqr 1m95jvzf 1nxxf8ja kweqkp6 p3qwu8d \
      908ra71 8r40k5h qvje5lx tkct4b8 ew27clt b50ruku 666n2j6 5lz25cr 5jpt84 3l8kxq 6azsqq 1afdft 1grnec 29jlnm 16dz9q45 18oc8hxw 1e2eb5hi dt5fr44 \
      gb7ef3u fh4w1r5 43rj6e4 4mfau5b 5jlu76y 1bv28x5 1snkye2 1lelraq 29k0r5z 2el9zp2 365hyv5 p0kt4a z0iuz8 wz89qo cstvwi7 ek7v5lh jwf7tp5 3xzaojy \
      64q782j 5e1ck78 bkgob6z 8w924pi bv1fc8e 36lt4s7 39il5as 48tk76r pdp49l 4c2o38 prq2p2 1ze3lt 20hjz4 bsczxk 1irldwmq 1jsomhpx 18x66it4 jniqcat \
      g4c026f ftm8ght bicrqnw d53f0y8 d9q0dj5 3zlchik 4ljwg5d 40zwsi9 5aqcwo ggp8ud 3vet0c 2plmcw geie8a 20qmrf 21nz35 7pyfcp 1junwu 1t10z8 ey36wtv \
      1abh3e 1bf9e6 2lifa4 1y0c3u 89c7hh 5fainq aevijf 2jrljo 77t4u4 5kohzw 21cznl 2w03a8 32rpgu 1w5naq 2rvrvj 1hw44t 1j2jfa 4k262x 4vr1yy 3sxyrnu \
      3usn13q 68ra4wp 4tyi1s4 6rkh2g a3jg36 631msdh 28gbvib 3723ym5 6el3lr4 7gr3j3 4burkk 7tq0f8d 6r1979r 5es7wm1 0 zme6wat e8epmlh rezxs43 jr1ci4d \
      e89uncz ttwa6i8 lajgpth oq9nzg3 h6kmm30 u3ua9fn ldno439 4kci8hn 4jfp8ck xap8hxa j0ijjou zyli59d c3suvhz jqcit8s payxyj2 im356cr l8uzdrp w4ug7t2 \
      h6ofpcy lhltrdl 12g6mmmx 4howog5 4m2mmu3 ozqwagx j35kxuk n3b8u1c -656zgih -y41tpi -10call3 -22lexr1 -2bxy5uk -2k3o8q8 -2rr9lf9 -2c42n3h -15r5bc8 \
      -5pwesje 2dgd3bt pqs72m 1u8b308 -31oqej7 -1kq3czl eylz95 gwy3hr is9ggz 4zu163 69sleq 5jpp64 466usmi 6sr3klp 59e2lua 1qwpa87 27bsufi 1cofrk5 \
      tobp62c ph82ld5 z74csbr 8d9amcc 9xbeppy bk6hkb9 gvktml p1v5dy j99u8c 6wrghd 7vukdc 5b85kj j4p2n4 10chtp3 uok14q 82j50y cxyqxc 6t906a m7snpjk \
      jkx18bi s2p3vxh 684u9tx 7v8jmq2 8xcy7me bj6y8ip itklnn9 g0o4mdz 4oii6ls 6i1w6lq 3zf3kpy f6fd4sj xs0zyyd v1ywi98 6eonjoh d3z0tgv 5w2zcuh pq2n49k \
      pr640qp -9s51i cvdmmer -4w779 -4vzp8 5d2h1f 3ytnum 5k3pyd 1fg1za 1hbjbc 202tie -5rsig 1567kjhk 155ih74s -2vxc7 kkyybyz -2vvkv 13bsl3hy 14xibh1x \
      h1w68p9 gjibnf4 767qlna 6w3n2l8 tq2mt9t ue4519k 450gs8g e24py06 1yhbp6a 1wxkj75 26c07e9 1szn8r8 2tt29y7 krngs3 qzp3e3 wj768w 2zr9hsx 2zcfvq8 \
      4ezvbtc ux4qu8 19mfi9k 19sqarg 7wvyk4 2ra658 7vh0fk 16d4fj 165jop 3cyjqu 122ktkp2 z0u7cw8 11s3g999 c0xry0g bxmkm5f cz0qeci 4eh9ml9 5wa2vjx \
      6ji83bt 1jhntke 2agleci 1pk8d65 5g8vnq8 4cj3ht9 5soxanx 1iplig0 1m6i8x7 20xxwy1 tdet9b 53dlut u1bo8p 2bi5ag 2de4nn doec3p 1295z1cw 10o6swi2 \
      u4z4v22 dcor14v aip8s3m az1modx gj2410b kbzk7df iveb9s4 6136jf3 6vuudnm 5lhozbv 2ocef3 dl7qib am56z8 223z60 2l2rf6 2m4706 2ou3aw bvs9zi 1d92lb \
      1gq2ad 9hu3fsh 1ayycb 1d5aa7 apvmz6 251gqk 7a93yz 3kk3yv 4ozbud 2ctun9 36uoe4 cim1nn 1z56fj 2aprk2 2ieefy 1ubhrd 31z6w0 210d43 1n0n4n 7i9ef8 \
      6s5mhg 41w5ygy ntuyxm 6h4zb0b 34h2mde 4ntc9i 1hi4ctr 39biw97 htfehe 401c22y 39gis8z b8k54q 58w9xt 3ec299q 4r0uo57 3uj2ae1 0 3bo6mgyc 137ax71n \
      1yevfzrn 1a5bcf6p y4al5b8 24nu431h 1ewsni4p 1p96w2m2 1ek9dwii 23x4g8mt 1p34ms4m 6tsr0b1 6opt7l7 1u2abu9f 18ix4s54 2m7lbty7 ujh05up 1a1nvlet \
      1lm7x8l6 1hmvjnpd 1eulfqwr 1rd6kmd0 1eyqpxxl 2uxh306z 201f746w 6ob5z4t 6t5ytoz 1lmt0bq8 18u7ndjv 1yanqyv4 -gn3vafs -3d8kbx6 -3e6237c -4nrcm95 \
      -4dvnqnh -81gl9wg -4ad76vf -5sz5ujf -49b6vjm -hlxw778 91ruw85 keer6c alcpl45 -6rbmd56 -9ft6p98 6jvt24 8hmmul 8xqoqj 2bigom 35wrmg 2fwynb 6ol7ce6 \
      cagd0t0 9c6uxp6 2wfvd0d 41xws5j 27cv622 25xgxo7v 1pbdk36c 2fej1dn2 l2yyfqe nn8kzdp u1vsxl4 1z1wf3x 3430ci7 2imtwj1 t380c3 113tq9s nitd6d 2ifqrh0 \
      49a7x7l 3h6mcs4 11ksmd0 1g0jpnw uostyh 18694dou 146w8jnv 1igu8rsk csdd535 frnk63x hbwb3p4 xyc2z55 1ne67zgr 1gz1zzk2 ds5tvyk li3jw31 caj4kai \
      131npl9b 1re033vv 1a9ccsav gn8ipld jpxvj9n c5b1cfy 1p9urnju 2jpg46vv 1x3lpuki paw6zec sj8nvuo j2cjmlv 12lmc0bw pv4f7vj 1ccpkg9l 8ukyp16 b32m6gs \
      gjkxku3 wpps5a8 20c6qqit 1oqft8du e9vkgww qi0lcoa bzfz8s9 1lv6hvp9 28d3ycl9 1oc1lkkf nf45cae of2wl3i hkzbgfr 3f30g1x3 3fp31qiz 83f088j 1nqgxyn7 \
      3xfitqq 3wqaav5 7glmbyc 6pb8y22 aq0x7ri 20cf3bi 2vz0368 37q9oe7 f6iv47 c10jte idyflu 4063dk 4umayf 64e62b hh57v6 5tnyu6 hizhp1 2hqwee 2i0cqj \
      7i3ccx 2ht5m4vy 27awqosd 2ck9z3xz s2qf1z0 qfoqwda txry4jm c4qib4 e8rxwj frz8o1 43kss2 5bxc31 4jgqwa 14al0k35 1b23wiie 1npxscpa cw50iwz j3wr95g \
      gd0vfus b309vi 8n5fhp ckx6jf 2yqrx3 3d60h1 4bdo9x k6dxpif 601ia00 lbb4nvc 2jsanzi 2oyg560 91zrjoo 31fiexwg 316gf130 2bdv44zj 13k8kjkx u594saq \
      u7r58gc 3lmt2k c2ui1t 4ikg1cy 1telsv 1wcg9p 1ksv7uz 4o1shuq 1zdolo 135k06 1nlgg0 wxz9wln 21oiq9 2ah51j 20tc4g 1igs12 384384f 2zl9ew 3u8yfr \
      3c8m4a 50waao 9hlnq6 29c2nt 1swbkk 1ssc0y 2gyded azdlwx 22fkwf 1vtgg2 3ai0wl 35owqt ab60yl5 9e4l7x0 ez7g1qt 9rpzx3q 9mj2ur 3edp766 3t9cort \
      2u28y4w qx3t6mc 45elffh tq8v2u 7qvoy6 9vin3xb bbwr8je 91wck4p 0 qb6hrcv f1viwm4 aq5hs35 8andqvu knn2lug c07grjg 9s0w1en fh8ggc9 7ln2gj0 df1sxmg \
      96br2lc ey0t0cp czpusaa 3qih4gw 3offvdr czprrtj f2heu8n 8aoi56i c1r8ewd i7y2r42 9s5ties kdnwckt 7ll5qzs cj6uydw 96b2ga9 chs1zhq s7mfz66 3q70fxj \
      3op6a9b amrn87w -3ayiy2r -1g72i62 4bmcs1 -e74ow8 -24hm7om -fyjh3a -2g0hhr7 -p1k661 -cvz2nw -rslg3w -lazfep -43s262q -78tk5u zm2n1z ev87i0 \
      1thob8p 6pwflml 720mmtg s7vmur 31g9212 tmrgrn 2fc1t50 2fg92xt t2w83 17hu6ei ehdy6 egowa 736o3u 68xer3 4ab4x6 2ih1f5 1ipilo 1q2gdy rwoxe bexrlvd \
      bf1q0zt dxt0b 5pawgtz dxxu8 jf7rtu7 kf44vvn 48er0kq 8zxqedc 1ylxo93 1v5suf5 7uxajc 8qvo62 ajv3mc 2j4ecx 3ecd9u 31xee8 38r998w fk7rvn4 ei36eh7 \
      1ijt905 6rxc101 1eu5o83 d6a7gzq t6m62nf ryz12on 5gt1nix blul1mr 58mqcoc fxnf8ix gkt5hd7 6p1q91y 6qjrtse 2tx3akz 2pypns5 6pgecse d5ictlb 9y3ij9z \
      2yjotr8 4e0mpwh 28ksc2e 16x309c iz3bxi 1fajzyp 770pau 8lk3z4 jg6t1c lmsmw39 zlk326d uabsber 8ss2e2l cbhw7rc 7hidsri tveu568 v7kebyl c4cw5jn \
      cqhxna5 561fizb 4y2e026 9cqd2p 47wsxt a5pw6h 1nvfmy 1t0zb7 4053xi g8frn1u ix0zh2h gkv0luo 5xpycbl 629i8sx 57b329a 26zddxb 4pds3jn 4zn50t0 v996hb \
      1z3ckdk x5exhk k4p96x nx3bka wig2kl 6aeose a5nyoa 8jqvye 3obfp2t 51mjzyu 6vgiipk 16t2uoc 2823t3s 1mbnnzt 3t81s3y 22wr2h8 41w4vzf spltvu uiwjui \
      1jx127v kmaie1 23flg9 k8fiv7 107q5h zjdr6 9ppm2t q5t6yam phovmj0 gghasjf 9shivz7 65qt4a5 6bkmeu7 15gnq1l 2poa6ra 2tvvp5i gswemb 15aepw1 hiz934 \
      6brbo8 cpagk5 44662l 2dcpce 6ihabx 1si84j 1xijk2 3hwur6 3fsrwa 67gp70 1e1igb 1rzkzi 1r078x3 1y7l1a 1m57op lzvtw4 7tghog gojfet 1suanh 2g4bg3 \
      2hdyo7 3kwvif i454qp 1tv9vi 1ug4hm 2wgjkg 2zofgt 4r5zu1 2320jh 2dcbkg 3gwneav l5fmc8 7xrm5x cund2j 5czv55q 1asnl7d 41ui6w 79by0n 1vui7yw 1qygejg \
      10hrgy8 1e2yj6w tqiwa6 2oxke1 21sts1y 0 2ropq370 18rlzi36 2xhb8qd4 1zypit56 1q81ggpe 1wg5kt4w 1ctt4bh0 1n4iyrzd 16wfn9rp 2l1dccjv 1kxny8p5 \
      2o8sz8k0 1mdshe7d 5kobps2 5hoh2ma 2aeml8g7 1e2msyg3 1zzd1fb0 2wmqssxe 1dbqyjx7 1cptggz7 1xzwqoso 173wxncj 2bvfsmfk 1l0x81qc 229j5er4 3lef6iom \
      5ha3fbt 5k3ll2u 1cqv2dkw -frcvdd4 -6nkgj6b -awewsnp -cv9bziv -6p1rzm4 -7ovjqmc -8a9nd4x -4qaphzr -7bm2lzf -c0go8zz -6sdkwn0 -jmzlpwg 68iy74d \
      r3id3t 8pmnuc6 2vgv4p 4aav4d 3ik42q 15jh02 1et7dm y2l8l 1hkz4y e3twqs dizjlw pydai 6jw1bx ow0og 1v1wrdqg 23wlbysn 2mfbpt71 lfv63mz u6yjw7y \
      qo71e4z qzxi74i 14qb5svo vq3q7iw b21r8s1 czqpt9x 8m1e8jm 105jon96 1h2k2u9n 127dv0m5 f221pzy fwt3oiw au7wi1e 1thjtq0b 1dir84d3 2azp0yez gdmydak \
      kr8nrg6 rg5xyhf fryryo9 q43yqo3 jpahxhp 6osxqpl 8cq09y6 51oijhj j3ajv2h 24ph5802 23srh911 8j8ebme xvt5jhf 8fldh8d 2ytapclz 3efjco2c 1sc3vjza \
      18jldrkc qtvon5g neo3blt 20mozjsf 2a4qyhgi qlmw2t8 ww341bm c1o8wpz ani4l7y 5hv0tm 3ca2eb 5w7ta0 18vfbj 1c4mm1 27675d skz3k5r 3zh7oaik 3yrzzgmf \
      d0x9s50 1t2edilq cymv7oo 2ya9qp9e 2y2rzoxl 122cz8 1h2zuocy j0ewl j1r91 3jvc7m 8zlfot ajp8pv 1ds7a1 43tsrf 1mexs5 coupmat hux93db kiduyxh 4fsh42q \
      769e1rd 53ilpk2 2yhnl60w 34bnjd7u 2xuq5zuc 10ub7i5q 10mdn36y ypwtkhz 61a3w7z 4gzgzcp 78nmbtx 1iqvztz 1toc032 2gn4hbi gf1n3k 58l1qh habrnx 27i61t \
      2bpndk 7ad46x 3bv5ebhu 36oyb34h 2p56nlhx 15g1yj37 xl84hq1 z3r83jz hr3gl6o pvy5i2w s19j2vn 6etrmyc a4iu6tg 6xz5rec upc02j5 mzoeqcz 14wdvw35 \
      7gnehgn 9xv0sy0 d9wssal 64rc21o 5r03edz 7hqo6ur 1til18a 281wgn7 2ddf86b 2hekom 3fzolm 39i256 1wkdnb 4xvl86 49o6v3 4ftpl4 1xkbn5 1x70fn qmi2y8 \
      1c036y 1ez5lu qn9p7dq 2azbs1 1ztxau 3t6ss8 308h2s 8meh9m 2r31jn 75lq6c 367kz8 3jx9dl 4zzqi9 1qdl63 2cfakj 2emxfz 23jyfv 4t5mun 2czw32 36g37t \
      ejf0uhy 9y1xpvl cezqjy9 44msdwr o1z78ay b4sinh6 6q2ucf 9ghdnm cwnpyga 5za5i8n bdbrtbh gydssfl huyrop 6gal18 as3c4gu 0"⟩

@[no_expose] def shapes : List PhaseArea.Shape :=
  (PhaseArea.decodeShapes shapesPayload).getD []

private theorem checked :
    PhaseArea.checkBlock PhaseArea.arcs blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : PhaseArea.Public PhaseArea.arcs // b.shapes = shapes} :=
  PhaseArea.publishBlock PhaseArea.arcs blockSize shapesPayload pricesPayload checked

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.B15.PhaseArea.Block005
