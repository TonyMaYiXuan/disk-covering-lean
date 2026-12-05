module

public import DiskCovering.N25.Lower.B14.Annulus.Shapes
public import DiskCovering.N25.Lower.B14.Annulus.Codec
meta import DiskCovering.N25.Lower.B14.Annulus.Shapes
meta import DiskCovering.N25.Lower.B14.Annulus.Codec

@[expose] public section

namespace DiskCovering.N25.B14.Annulus.Block000

open _root_.DiskCovering
open Classification.B14AnnularForm (Row PublicBlock)

abbrev accept : Row → Bool := Classification.B14AnnularForm.check
abbrev blockSize : Nat := 27

private def payload : CompactData.Payload := ⟨2925,
    "2891zm0 21qrame 1t15urt 4ebzpqc 212oiw8 1jsicpg 6kj2yai 4p1xw6h 4qefpk4 4qcswy7 4qcul95 4qd0q92 4q7klaa 4t6x24c @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 \
      @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 @l,1 e5a6c0 kkfk3u -bkr1vx @1,1 @3,1 @5,1 -lpghmd 5fetve 4ps4n5 4qlvn1 @1,1 @3,1 @5,1 @7,1 5ktwwub 10gqzmp \
      5f9saey 14bgxe95tzv 137aj98cvzl 5zwmvae2ugo gcpk hvi7 9ov0 fumhrbvn 9e56txh5 8lcmfdwh xdlr8n 5bywi83 5f3yvjo 10ajb3sdflu 5w5cixakkdh 10vwtva103w \
      @5,1 @7,1 @6,2 @5,1 @7,1 hvi7 gcpk @i,2 @h,1 @j,1 @t,1 @v,1 @u,2 @t,1 @v,1 2hv0 1vvn5q0 0 23xbdu9 1vmwp0l 1g454g4 6ivaprh 22skshe 1vninp0 \
      1gboe78 6hhnndw 4udl16p 4v4djqq 4v3qfu0 4v3t28p 4v0yxny 4xafrhb @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 fe5ypf \
      kgn9t6 fse34d -15v6ifn @2,1 @4,1 @6,1 -h80jb3 7w6f6q 7fjflt 7fwejg @2,1 @4,1 @6,1 5mbl3pc wt58m0 5iazfon 10h0n455lp6 zqy7n7a652 64g1ayf8wfj c02g \
      bz69 6g5n b90wstub 61mjlwg1 622sl95i wwf2a4 5mikuyu 5ib2foi 10l1olfyyoo 64ihecnknay ztoc6zj0ts @5,1 @7,1 @6,2 @5,1 @7,1 bz69 c02g @i,2 @h,1 @j,1 \
      @t,1 @v,1 @u,2 @t,1 @v,1 1why 1dw0lkb 0 23s50r2 1vlmd5b 1gas32o 6ikqojv 4xikgz0 23szpsu 1vlm5dq 1ganhe7 6imx5ic 4vbegf7 4w1q1va 4w15xno 4vyen9q \
      4y7lvyp @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 @l,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 fgv8s5 kj1607 fgk7m3 -gwr9x3 @1,1 @3,1 @5,1 @7,1 -hcvbx1 7wn1pi \
      7g7myh @1,1 @3,1 @5,1 5nfsg6c wpgm1c 5jbx8ny 10dzaidsq5r znj5ciywzl 65rjoir19n2 c1s7 c1sr 6eyp bbxpzc69 6179twid 616ztef6 wpeyw4 5nfo9qg 5jbx88l \
      10dx7ckbxoa 65ri300d2lz znhtzq5q83 @5,1 @7,1 @6,2 @5,1 @7,1 c1sr c1s7 @i,2 @h,1 @j,1 @t,1 @v,1 @u,2 @t,1 @v,1 1wgt 1d9mgk5 0 23sgnjs 1vluge9 \
      1gasymi 6il31ty 4v71qb7 4y6mchp 23sfzwz 1vlugs8 1gat2um 6il1i19 4v9s63k 4w06tom 4vwsqlq 4y618vc @6,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @m,1 \
      @a,1 @c,1 @e,1 @g,1 @i,1 fgqc3u kixcb1 fgqkoq -hd0pzk 8cppfq @2,1 @4,1 @6,1 @8,1 -hcoqnh 7wlyo5 7ftkfa @2,1 @4,1 5ndu1br wpowu5 5ja2d5f \
      10e6pizc2tm znqsln33yi 65p67kxerwh c1rr c1rr 6f1v bbvq28eb 619eqsjc @1,1 wpoyqz 5ndu59s 5ja2d6z 10e6rv7tnlw 65p68xb7842 znqu7jxbzb @5,1 @7,1 \
      @6,2 @5,1 @7,1 @i,6 @t,1 @v,1 @u,2 @t,1 @v,1 1wh8 1dat3uy 0 23sg9uf 1vlu7hq 1gasx70 6il3uer 4v9wflx 4vxh4np 4y62xjt @7,7 @5,1 @7,1 @9,1 @4,1 \
      @6,1 @8,1 @a,1 @7,7 fgqifs kixgql @2,1 -hcon97 7w9q54 @1,1 @3,1 @7,7 5ndwhdf wpoluw 5ja4ohj 10e6fnqvvtj znqieokfp4 65p96l7dmgf @1r,2 6f1q \
      bbvrx29v 619b14s9 @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 @i,i 1wh7 1darf88 0 23zjty6 1t2il38 1c4di80 417b7jo 1vq8vb4 67cv5w8 4mswaqo 4nux0kd 4ntrar6 \
      4ntshlv 4ntsab6 4ntxwe7 4noe5d5 4qm8snk 1amuwz1 1g7dq4r 2ky8108 2p1ifcj 2fs7yb0 4qbamjk 4nprrvb 4ntwk0t 4ntsbs4 4ntshzj 4ntqxey 4nvb08u 4mh4o3p \
      742i8ic asqtsm leh4x7 avlsz3 -4tkik7 cr6ipf -gohlom 6pej8w 64m5em 657qbj 6572h3 657xvb 64faux 6w7fwk -sjgywt ub1ryd 30543xj @1,1 vnhr45w1ae \
      34xz0n251oc @2,1 49lcfo4 18jppxr 4ghvu6w 19fnpyq1cuh 1bh6hndhaim 4joz2rx6k98 10xdy 19sil 182mx vrecsxh6 11wno0jz3 ukh9g0zz c5gwda duiact gev4wc \
      9g5jmqm0ef crfcub1ve4 b768ib6xny 6u92bg3 4ajcsmp 4z11pz6 4cayohvl3w0 35mw7ykuga3 512qigcwj5h 8tvn 98ip 6n1z 7v0g3sw3 5wu11tkb 5ngog2zj 1g5y1d0 \
      51qxo5l 4tim2ug 1jf14c2n0r6 54c2prd63l9 1gwofadel60 2t24 1p7r06k 0 4a4h1xg 203mvzy 1iwhi2q 17qohfy 5slxjoh 3xewwwh 3wwr4pi 3wx68wt 3wx4x03 \
      3wx4yml 3wx4yc4 3wx51wv 3wx2c8j 3wy8fzp @a,1 @c,1 @e,1 @g,1 @i,1 @6,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @m,1 -jhxeqq f2d7kt mysi4f @2,1 @4,1 \
      645z98 69mzkx 69bfd0 69bvkb 69buok @2,1 @4,1 @6,1 @8,1 twzcdq bar4zw sti1ge bhsbe88el5 b2m8kuex82 tbftf1rugm 1i75rqi 3v0xa4m 408e3x6 1h6c661ff9c \
      3xieg5rxeei 1j61jbas3ng 1xf4ysl qrj5n1 1ywq6aa qhbsf35msh r1rpk6l9p3 1y5ow51yd85 i9ea i9ea gd6x f0k1k578 dgh2qxcm @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 \
      @m,1 @o,1 @q,1 @n,1 @p,1 @o,1 @z,1 @11,1 @10,2 @z,1 @11,1 39yn 26fqks8 0 4wgamsw 21swej7 1sgq0kh 1c25om6 42se5ne 1w415xi 65jtjoh 4lrdshr 4mthyed \
      4msbgqt 4mscon1 4mscpup 4ms9x8p 4mueup1 70pw6qf 1ad1pvc 1gpuyv7 2lajglo 2piudoq 2g65eqi 4p8zp1s 4mobm8c 4msgthl 4msciy1 4mscmvc 4msdgtj 4mrtez8 \
      4njxuai -rz7oix bw4g81 l7z2d9 adf52f -5bkwrl conwin -gb4ba9 6q4at1 65ckyu 65yf2v 65xrxf 65xfkg 66bmc0 5v8ell pr9kyj 9if78v oaoeey 9smmk7y5t2 \
      98mo6kxla5 p0qy1w7p16 17o3b2z 3m8kv6t 3rsykpn 17qdkbjspb1 3s02dp8lzyd 19lnuqes5f3 3j8imh5 17553or 3q9fqiy 16wuaps9oim 19a54bzp1ko 3pjlueyu5yh \
      147we 1dq4m 1d4lg y8wdmbff 15tz3fhp1 xu2i5uk8 e1ku9z fwz3gt j6wh3q atvsy1zwgq essptnehnv d24lb3a4y5 6t81sto 4blfdgw 4x1hcr8 4d8xqp8jt8q \
      35iyjek2uae 4yx70atu7w0 8tn5 98of 6ord 7uf4wc9h 5y29mqsh 5odzao2g 1gb6y4l 4zmxnli 4rfomdi 1jh7ctz6enl 51tbrs5hey1 1gy0r9wiz28 2kg7 1plmrg5 0 \
      2gbn3es 2tcoqla 2xgktnb 1esr2yp 1knkydj 4hvqj9p 1z7dwup 7bixwvd 5nbqwdt 5nptlzg 5npnrvp 5npo923 5nol72r 5pf3k57 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 \
      @k,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 dmmbo1 -9i02ki 44trb7 m27s2j @2,1 @4,1 @6,1 -jvylvv 7p5dvl 7ezzlw 7f3xgk @2,1 @4,1 @6,1 63rwnbx 1frtnb0 \
      5rychp9 1kifi3y64hi 1hh05e8c4f8 6azm8qmuvs4 8ial 84kt 4wox 7n6dklzv 4eqp9w0y 4m6luyvm 5ut2a03 53n2o0r 8idjv9s 3njuqhpqil6 5b6uex3xzf3 \
      63h1cqrggj6 dpj05b buw1b2 hkn85d 8z2avtalvt bi4ov3oi18 darychh6vf jkbl8j @1,1 ojqn6e ebcpve7n35 hymterqcot @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 @m,1 \
      @o,1 @q,1 @n,1 @p,1 @o,1 84kt 8ial @10,2 @z,1 @11,1 @1b,1 @1d,1 @1c,2 @1b,1 @1d,1 1sp3 vubhbf 0 24zacex 1jqzur1 17re6wa 5rq0uni 3y6twdr 3wvtox8 \
      3wxjwsh 3wxg978 3wxgemz 3wxgffv 3wxfsjs 3wxsye7 3wpup95 3zh585e 18hzta6 1ia4d4h 1yf3ejd 4ekxw6m 3x1ak9c 3wx8wo6 3wxgq17 3wxgduq 3wxgdzq 3wxgobc \
      3wxasxe 3x0uy73 3v23fuq 5sipdew d0a9gd n6ljt6 g81mrj -j1z890 5pzkzr 689lrt 67c4ey 67dlr7 67djch 67detz 67g591 65vgx9 73475e -jm4dxh vv3c8q \
      r3go8v @1,1 nw5h9yrejr kbgdqee6oc @2,1 19zpuqy 3srwztw 3m5q34i 1bvgof3rwuq 3rhg0rtd1ao 19k3arunumq 29g2a6z s4y9gb 2b8gp5i sayt4v27oy sxcin7zn1l \
      2bq99ydr3v5 ibpg iawc fyau f6vlhv1f d82u11cm d8nv8xs3 ojdv66 1od7w80 1p33hl2 o5wntu5gpe 1o5jmfa59p8 og9kc20de3 47dk2mr 3zgztz0 1o2b6db \
      41qcg8anf4j 1ltofqs4u9z 1p0d8fzzjm9 z3p0 2342w 1yrqa yp049ie7 1xy401zsx wosabi8y 1oevcp6 @1,1 11ga1e0 1iwxqzel05k y1kmkhy7zj @1,1 3e8b 26s617z 0 \
      25o08kp 1juk3ue 17t8v7m 5tliab0 43hujbd 3shylc0 3w33s8m 3vwh79i 3vwsz9a 3vwsg1q 3vwrsgh 3vx5hy4 3vp3sca 3yevisu 18v9luw 1j3qabz 1wyfz6u 4kjv7kf \
      3xt5h55 3vilfq1 3vxg91t 3vwr9up 3vwshfp 3vwsqs4 3vwmeyn 3w0cspl 3u0i5cz 5pxdcvf czn9d8 n2ix8x gluett -kfk5fh 58nqe4 7lrxip 5xxc24 60x15d 60rstq \
      60rx1o 60utt7 5z82c0 6wojo9 -j4z6wa wjq1we rplhwv @1,1 of0ccgshzd ksdrlxhsaj @2,1 1avwa20 3t7rsyc 3miqz41 1cp43u7xn01 3rkatzf60ae 1abkpwm6imk \
      26c70bu rh6t6m 27x52x5 rllavfwiqi s5nkhxmzuz 289y2em3trm hr1x hhod f55x eobbtobw cip16ny1 cpen27l0 prvcuj 1vwhm7w 1wbrwb3 pq6owzgm39 1w7b2qbhd2y \
      pvz6pfrdfd 3xbujti 3rry5bd 1gps5f9 3uk146mj69e 1fojsf5ekg4 1hsn12hetxt 13qjx 2ffqq 2b34o 13cqnkqwo 2aa8y38vm 11e92jlcp 1lbgl8m 1xijhw5 139gnen \
      1l4o7wsy6a4 134t99s8i9p w9mpr9uet9 rs0gkb ohhpwc odnc9b l4ujmtzp86 ijqyjq85kr l1j3soz40q 35gm 28f8xit 0 25ie7yp 1lf8650 18t3oxm 5p6xwdu 3yl3jyu \
      2q03qmp 4lpiya0 4200j1p 42prmug 42olxzx 42on8bd 42oywg3 42h9h1z 45c9ee5 1964v03 1ieb88k 222km2y 4g7m9xp 3lzx82l 35vawc1 443fcf9 42lyfc1 42orupu \
      42onoij 42oj28b 42rovev 40vszib 62qs5o3 cjgzvc mx2947 fbeg9x -m3cgoe 6xzzd4 bm0bvz -23yizr 69drio 5x6dba 5xpiti 5xqyzp 5wbhq6 6t51yb -ln4mqs \
      uun9tt q68t7c @1,1 n43fdecxba jlxfq6pir0 @2,1 18peyu6 3td1cdk 3mu3o9l 1aqklvf6wyn 3ss79eoy7gf 18imufhv8dk 2jhpyu5 ungyh1 2ltwepx ux8ycz6ppw \
      vpp7t0f0yw 2mntxdqgqnw jfb4 jvbc hkk9 g5wwjte7 emdf0obp ealeb0el n0rjmc 1e18a57 1f688v8 m2xcz91zcy 1d30e4o50tj ml0qmjpe5u 4rrkoh7 4ae3mue \
      2415q4v 4d11lrxzdec 1xibir4xh8z 25bwy71xw10 bomg irpv h445 az9kvhya g2z07jd1 a0efan79 2645clh 2qnchjs 2hc6wnr 1wyqdy2gaf7 26vg2pnicpx \
      1qgfdwwb0pl 28lap 1js8v 1qk86 1hthiwrr3 15s1cpf7z 1ocvctxdn 1cv7zj8 2hxjpzg 2594ps8 1cfwt39y0rp 24kxd4g0w6c 15m27r96d2m 2rpk 24dhm75 0 4e00x01 \
      1ztb102 1iqr1ca 19rlszy 6cadqmq 3mkatqq 3vry8d4 3v9aw43 3va9961 3va7j5f 3va7lnl 3va7y2i 3va09gv 3vdmb4h 5oe0oqa 18u12o9 1lfmhpw 29coe4u 43c89x1 \
      3u5helv 3vc20lh 3va48a7 3va7se3 3va7m5t 3va7gd1 3vabcdb 3v8nh28 3wgql92 -ildj8g gbys5f n7h9iz bew5zm -mgxgg2 9qzdag 5fh92s 5nt3si 5ndz8p 5neqze \
      5nesgm 5nd9rz 5o9lbn 57vw5q 13dexv1 1r1cemr @1,1 zq4po75a4a 1l75i7795tu @2,1 23xm1 1076x 1zx6e zkec4uio xoqvhrtb 1ynw2bb95 1qrba3s 40xmg47 \
      48kylyr 1o4iwjip1ix 426i9dicls6 1raqyb8jft1 1iqg8f7 myp77t 1ixsoia mkg331y62m mnh4czctbu 1hzp3se1du5 i8lg i4pt f8ib f9di3br1 cqxs08t1 ctnyla8k \
      trzds9 2pruo5p 2rivnb2 uj8dnxd0sx 2u1yf9om3l8 v2wyx0y9oy 2zx2x6j 3e52cnr 11ephd0 39d435ujcip 14okpgwnlns zy1katpb39 pb4vg2 15o84g2 101e7ug \
      odqatl5tsv yptu34l5p4 l327f4ggbq kn6rks d8gveb kxilkg bvdt1lw30u c1bmwbxfyv irw1y3l5mv 2we0 2avzul7 0 4erdwoj 1ze2ww0 1idbktb 19kswj0 6cl2c2m \
      3cnzlrk 3zmllud 3vy6ivo 3w4gt3x 3w45a4i 3w45ua7 3w465r3 3w3ygnt 3w7n73e 5qbq0ao 18gd617 1kw7mln 2aasv7q 40o2c6r 3me5xcf 3wg8bmm 3w3iuzb 3w46z3w \
      3w45s66 3w45ocn 3w49i5y 3w2l2x7 3xazcdw -j1zsbg ge1ggc ncmmi2 b194ob -mm9tnt awb9eg 44bcau 5pkdml 5mq5uk 5mvagz 5mv41j 5mtm2t 5nq218 571ocg \
      135rbxm 1qs136p @1,1 zjkwmgahoz 1kzc4o40cqe @2,1 22ob5 zai7 1yovb yqohmia1 wvy4fjc9 1xl5q7pjz 1qic5jy 426ot1c 49xp8b5 1o0f0bdrfr7 43s9ep8hpac \
      1r6yeiulztd 1jk1h4p n062kn 1jquvq9 mnu8zdirxf mqmcpwg75s 1iwze2h2f0y id9n icbc fbp3 ff3t8585 cv4iyq7n cvsl5os2 tdrokv 2oxrn7g 2qthwx0 u4mrb2jxal \
      2tbue3v8oci upokxgp0cq 32x6dad 3fng7gh 11bs3lc 3c4pxbup89f 14fcn5rbn6o 109iv1ay3o5 qqnjoq 1a29fsa 14uaczg pt87imyc4s 13f8gwrxkkq mvw6wn6tdx \
      k27nd0 c61l84 k72ajn b373a8uiyi b5vmh24x25 iel2kz24rs 14bniui 1acfg2j 12o7pah zi9ro64r30 y1xitlpngu tmnccfofij 2uxk 2afgl5c 0 428n24v 2aq8hea \
      1kc7bnw 1aj7dxr 68ni18m 3k6p2yr 3u9agng 3tn6uey 3toenox 3toc9ln 3tocnad 3to852d 3tqhu8u 3sfz65f @a,1 @c,1 @e,1 @g,1 @i,1 @6,1 @8,1 @a,1 @c,1 \
      @e,1 @g,1 @i,1 @k,1 @m,1 -lqy5uy c70xfx o7ejan @2,1 @4,1 9bu6su 4q8jtm 4zv3fj 4zc7xj 4zdbgs @2,1 @4,1 @6,1 @8,1 dwojh5 llrtw3 m1df4b cfmdjn6hyn \
      jpalnb63ba colkwi13zg 12eww6n 18bfu0x qy1yzu 10yrroig2p0 pxh8yy4z1c mh4qtn5705 13r4kbj 3ludpo6 36umw5v 177rtg0l6vf 3guqwyjremg 1284nx0akig \
      2a2iczn opmehw 29w1now plkswl902k pjk7u6ap0t 2ctxvhkrt9l huh6 huh6 cl8z fpjhs8x2 b2z1odkj @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 @m,1 @o,1 @q,1 @n,1 @p,1 \
      @o,1 @y,1 @10,1 @12,1 @z,1 @11,1 @10,1 @1b,1 @1d,1 @1c,2 @1b,1 @1d,1 2qsn 2fug57n 0 436qp23 2a83l45 1jyghz4 1aceqcx 68xy1jy 3bim905 3y6evfm \
      3ufzs6c 3umx89a 3umjk7g 3umkjet 3umg4sc 3uoofyi 3tefow6 6awj5m0 1a5vero 1jupffn 2brqosr 3zbs1yx 3lygqjg 3uyq15g 3ulvdkd 3umlmdx 3umk323 3ummfks \
      3ulg2qn 3v7363z 3l7c2gd -m9szx6 caj6p9 oc95si brrfyp -luf3e0 acqh9z 3fz75q 512vx0 4y18zp 4y78x2 4y5xeq 4yo9ok 4p7m74 9a9c5f dtubxd li650b lxpqz5 \
      cd6wm29sjr jm72zomr08 cm4polnx7z 12766ia 181ff3q qr3tyx 10rannyfky5 pqrwlub8or mbv8ti70ll 13lftbx 3n1ktr7 382pm8s 173jqzcfnl5 3icejvo231p \
      126blwx4jfo 2baj06r oq1tb5 2b3rjtc pnrmc518dg plom9k4wsv 2e93kjlflk5 i1ak i3nc cpbi fx35153h b7n7uxbd b66pdtzj oek8t1 29f5y9u 29e6cob p9xkiciukp \
      2casvcxj9av p9minpd3be 39y6tlu 3nilgng 13qfdx3 3jqnmstvef8 1715wnamsm4 12lcune2o4l sbidja 1cdwd0n 16wwxlx ra3s0dcy24 15c8d7fv8qp o71jfwcu3r \
      lmg22s d9vjxq lx0frr c153dde26k c70qsgvvmh jv5fubahey 156pzug 1beblhy 14dip9u 101tco7d3cg zc95uty1wg upja5itq28 2q38 2fea4y9 0 429ivr9 2a6t5m4 \
      1lk0noh 18wnm9r 5pyf9ny 4355sxt 3q5uqez 3uaksqf 3u2dtcq 3u2tffe 3u2stvb 3u2oz86 3u4qy0a 3swvzl7 69spmd9 1a6brep 1jle3g5 1ya2dqz 4k1vdxr 3x0pjk6 \
      3tml4l7 3u3lo0v 3u2r5nf 3u2snmu 3u2uj52 3u1sn7c 3ulphb3 3l379ky -lzdz5t bd1id9 n3oa37 gr1jrm -jwzzdi 4kfixy 78pcjn 5df9v8 5h1lyb 5guv8g 5gucs9 \
      5hatzo 58hv1i 9n9w3o dh7lvv kz7h4w lb3wyc c2p25p7tzc j38tvhresu c9jo2u7ohe 10wi9y2 16ogpmc py54ow zjjguyjh1g ozplx0j1fy llxr9h11xa 126lwmt \
      3etrcqp 30dqsoy 15gksnw4tef 39olc99483r 10l1m9uhp1j 2m02y59 t2bk9y 2nij6z1 trm8gb55wr u8uz2pfmlu 2ptnxuvbxpf hj2x heb1 edvr eq7zl56r c3442xch \
      c6fj2pd3 o7r9oa 1puvwgu 1pq8is4 o4vphdzscn 1piwj2tdjd5 o32ee93pef 3yehet9 3t5u37j 1j15uhb 3v0quo9mubf 1hq46ff56jm 1js0aj0xgah 150qa 2gbwf 2ccce \
      14donpqt1 2b0yl4mm7 12k23sosk 1nwj82d 2148uyn 15n5kbk 1npxk5wwrdp 15ikcizuten y0gkh5lzfv rzlp1o omzb1n p2g0fr l4y8dso37p ixj8z6lt7h li7u4ejskn \
      2pqe 2co6437 0 48brqt0 29nveu3 1n06xog 19tsf4t 5lwjrvd 3ybblsf 2ozx4p3 4jrapvp 3zrngvi 40jqduc 40idm6x 40id0nu 40k1wsy 3zgan4d 6kkeqgq 1ae8bn2 \
      1iw4ztt 237e7eg 4fwm6fb 3l1soe7 35myt6s 41xcpyt 40fimu9 40ikh2q 40ignhl 40hpcj1 40xsg98 3sb3f1o -o466j3 b1e9t0 mxigva fh39dk -lkakro 6itn08 \
      b8y3zk -2j3tya 5t6xlg 5g6s57 5gs8ci 5h3l7p 59qftg 9etrjc d1dabl kfd545 kkdrwe bqlbv2zmg0 iili1vj2rd bth4tjwtvt yn47y4 143e1a9 obv4r1 xe0z9js5tt \
      ng73zw5kiz k9eimuf36j 109y3f1 3db7znc 2zcnjx6 13k2jnw4czp 3927pvf82n0 z06xob93mu 306ifk5 w5l2nk 32gwgrz x13erldcqg xq90ljqoje 35h5hukg3kr j556 \
      jo3d gqwi g50ntaeh e4b3z1we dqpe5w78 lkecwg 19xrvke 1ak6uvd konhrr5zkl 18nnhqw9mj8 kyquu39exe 4qlky3b 4a5e1jo 25drqha 4bqnyebcynw 1yn4xa2b2jx \
      266it1tejx1 c5bo jeiy hwhk bcmsmb83 gq7el00a ah0r72df 27oxwiy 2tpw1lj 2iz21ke 1yvgu4cp8b4 28wn4l30l4u 1rdxpz7vkij 2esp6 1oa9m 1wtza 1lppoxdoa \
      19rot5qw1 1twaxutml 1dltg7w 2hsvku3 261fliq 1csdod07sp3 24r4dcpjpnl 16ebtk6y7yp 2goq 28bgbzw 0 3xo60w5 4ktnwlk 1xv3k0w 1j79qen 19z5ypu 6a0ngzx \
      3bpdmws 3yfagcb 3uq5m0v 3uwoeeb 3uwc4jk 3uwb7zk 3ux4y1o 3ugd55x 43qxq4n 5rxgkzx 18inun9 1l02wdd 2b68wyp 3zep29k 3lq2qmt 3v8dior 3uvp0ec 3uwdu38 \
      3uwdbk1 3uvydxs 3v3x4bd 3r1if12 4kqgc8 -ke7epz gt0xmn n90t4t aytjec -m34zvg aqv4u8 3y44ir 5j342u 5g65zf 5gb9lw 5ghj33 5cydnj 77fn5f ona421 \
      s19naw p00ske l6la6clkxf lhji6idpvv iw1nwhg0xh 15chdut 20qukan 1nm1837 158j9fclfn4 1ngcbfghscc xsigaiohb6 2ezuq 1417f 2b1fu 13hdwovsk 11or2tglm \
      29wbtukcz 1is33cl 3udx08o 3zow5m5 1hlegipfwn8 3wkxh6pjrin 1jnd2n5nif7 1qs0rh5 o8lszm 1qmuuqw o7r6rmz2xg o5rh6tjqvz 1qknqjuahxw hj1t hqne eh33 \
      evyl5svr cakdsgia c5aspmdu snsx5t 2l5kl8e 2msw727 tcplpeoxvh 2p3a5d6qmu9 tvej6o25mx 33exzc7 3gdvqmw 124f5mp 3chh8m7fpiw 1585fx1ojyc 10xe0aid6h7 \
      rclbhj 1axinj6 15kzu62 qdroqhss25 1441sdype7w ndji3dhf4f knx74s cllk1f kuj548 bgiufxulzh bk6shuqbmx iykfyuvbbd 14fszd8 1al2abx 138kgvl \
      zj5zr6vo8s yh6c5gngsk txfayfe16o 2ojo 2c7rtum 0 3moqbby 40fawl1 2b9dtwo 1jj2y4e 1a0fa64 6b851ex 3ccrqzm 3z5smm2 3vfusk7 3vmo5xf 3vmatwd 3vmcwyq \
      3vlmz4o 3vyhvlg @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 abrcet -mdw44s bvjk7n oggcyo @2,1 @4,1 @6,1 3emsrp 4zrhq5 \
      4wr5xd 4wx9nu @2,1 @4,1 @6,1 1bfl4al 15basnd 149gw1w 106a8gop88a upfjwj3m0a z95qvi54lm d4fbez lewel9 lp98hf bwe9zvt0js jog1840oaj c25go6hiua \
      16przai 1c4tleb s4p499 155k5j567l3 r3oc1dgcdo o1ursmqjwv 13kakxk 3omr2rf 3b3ac6u 16wgkq43a6n 3l502ovknij 12is6v29kyr 2ap4luy og66lb 2annbxf \
      pdaap0zx7g pctyc3sssh 2drlkwo4j1p i9x2 i9x2 ct3z g44e77h4 bal3cwjy @1,1 @b,1 @d,1 @c,2 @b,1 @d,1 @m,1 @o,1 @q,1 @n,1 @p,1 @o,1 @y,1 @10,1 @12,1 \
      @z,1 @11,1 @10,1 @1b,1 @1d,1 @1c,2 @1b,1 @1d,1 @1n,1 @1p,1 @1o,2 @1n,1 @1p,1 2pcn 2exoxc4 0 3qk3fbr 45v5y71 2amo0kg 1mlovws 19jruxl 5nokcb1 \
      3ywfk8l 2pl1u3i 4knn978 40pbf2n 41gybkv 41fnx5b 41f3kxq 41rwldo 3hb87rq 6kufha2 1aasm2w 1infzif 22wfujq 4glr2mg 3lqak0d 363q1ao 42uoxu8 41ctek8 \
      41ftb9h 41fy8e6 41a5hz0 44yngc2 anq96s -oakuha anuq4g n1bzsm fi8n74 -lzfpa2 6i0770 b8i85f -2k6jcp 5smhou 5frtf2 5g8ss5 5iwp4b 3wfpnv 1af5pgy \
      14dhnf7 11xymd0 zs68yfdqmv t8x3xzmpm6 xmllyz58mc bo9c62 jgc0gi jfn5vr ap2odoi7ps ht2ftyqjvd aop0i35zki 13qw8wb 18srurt pua7s9 12eyg8uc751 \
      oz47erk33q m5pxl5bca1 104yrc0 3ejrhxp 325w0xs 1389cw662jf 3bl5tmoxn02 z9j314cs7o 2zhb2gr vugpnq 31wdcrn wpgp4366vs xfyhkjeyu2 34vcjk3oco8 jcus \
      jszi gupi gark3ngc e6uyyaj6 dvavmurc lo77vo 1amucec 1b90fob ktu5ejcrha 19etataw87s l3qlxcaruw 4rzskzg 4bcw3gc 259wes9 4d9odru6h0m 1ynq3qcjm9o \
      268443mt2k3 c0ag j9dw hqmz b8ljreo8 glq7zemu acnhvcgg 27jk7vf 2tggyjw 2iuwtkw 1yp1rt4x78e 28r38mnay1p 1rb6ej8ah0t 2e2kl 1npl7 1vzdv 1l98gl2i4 \
      1981vatv0 1t6sha0il 1dlub03 2i0y4sd 2617t3w 1cv0n5qmomz 24v0rviu2hi 16cp2uei2e0 2fc8 27s533w 0 44k7jqd 2qpvqwe 1xi8rej 1mxo2h1 5lssan4 3r6849x \
      3xtw586 2mdn7yq 4lxucrq 3xyr5zo 3z2d3vt 3yzw5nw 3z3gi5f 3x4icii 6h1crii 1liizhe 1wk3ikn 32m76t7 3aqjb0s 49i5j6h 3jiqj8a 36dtddb 40knfpu 3yw7we1 \
      3z0ig3u 3yydo4z 3zvqcb1 3l921ji -mdayg9 84t0vm m3ka86 4mo2ka -gyk9b9 3zwra7 4uwhiq 998juq -5tbvj5 3pu1xg 38ifsv 3aahn3 2vocd7 9eglv0 19wm9w \
      2l905h 2hnaye 18k0npm5ww 2f0e8apbtb 16u1npdp6g 1edbcf3 1zt9rs6 114bpc7 1i2psgppu9a 13umvf8zyn9 ry98c36fni j4qh92 qg8290 hidnpd j3mye03wqi \
      hhdheelzdp cn7yrytuw5 12ggfhw 3508ayd 2ish0ci 16q0jm7bfe6 2suzz172y9b ybnumh7jrh 2nyqo4t tme8xw 2n4vlwu uo5zmywf8d ueme23o6za 2qi6lv5r0f3 jvcm \
      kcj0 dpb1 huvh3032 cbbriq07 c0xij069 qfo4hb 2649t94 26frz01 qvimdfezsb 27qsqmtacpz qzh3tyxnqs 33joriw 3hw3zqy 16im0xs 3bght6i28jk 19j6226tv8y \
      14ce067rr2q uhmssj 1eadkfu 18brxyk t6qx4jiqwn 16fm1p829p8 pq6y2bntx5 1rq7vbj 15fz422 1utc8um 10kkz9bz0fo 12cco9v7h98 1mykp18t2k7 30pb0 35ofw \
      2taaw 2ix7kf6v4 2cpvp68y5 290dokv2z 2i0ryzo 2ypm9r7 2vb5aam 248wn97he32 2fi2xksafo2 21tecfrj06m 20gr7 1ghf8 1obo1 1cvxo9l4t 14p2bbjlh 1k6u4pwsj \
      1iaeo0t 2qii1r3 2hq0ykl 1gimcmn325k 2eslv4d4vbr 1btwr8etrah 1pvr 2llcz3f 0 3wzrnss 3x9wqlf 3z4pk88 2noma44 1vl6ced 1l3z08l 66f41eu 3hotyql \
      3s86mab 3sv1ym7 3subbvx 3subnfo 3svivux 3sb8a5x 45wfyr7 3htwhbi 5zdgp7x 1klkjuu 1wlwx6f 2tjci6t 3uy4av4 3sqvn1r 3st0o7g 3suid5b 3sufekx 3stob8v \
      3t5p3be 3nxc7nu 14i71z 6z4mf9 -ib9p9e 9mdere ly970j 6wb2ke -l3aphw 996h8y 3axjqx 3513u2 35i6xs 35sfz3 30pw4u 57jiu1 tlq6i9 10a27uk y4ixdu \
      pkpaae4xkn thchxm96u8 o21ksq3wb8 16b0f42 1fe1fi2 14611pr 12of3nm6rvf 10q1d33yqeb u8cdftbs4h 16oqn7h 10adw5l 11hj5bm voc2914i64 rtf158tn27 \
      wpzvyaeyxs g71sg3 oqaqwf ost2r4 eigc3snkl2 m80odsxy80 ejxce13od6 15fx7ji 1cq2ytv ua384q 13xat54cji0 t66gcfxg7q ot80hxps5o 17snr3a 3fe60t7 \
      2yojbo1 1azqoy5c5vh 36guzg0c41j 14mm9d8t7zw 23u32pv qms8h6 233lfei r35zu30sq7 qtpcxvghso 24dsfxan1ke it71 ivb3 d83b glt7ax2q boa5l16k bmz3lu53 \
      tmfh26 2mojshr 2mo9pxd ui4154dfms 2phiwf3atmc ui0sc40vpx 2a2g163 2w2gzh5 10c0ho6 2jfcjqibu6l 14h646c9pox vx45oa8kf9 irmzl3 v9g4yq m481wk \
      jd7pba9ru2 mtne4fxzgr dp9ckvo7f6 xdnipx 1in63ab y2llba zkrmnikp0y 10bcttinvt6 m6lqq5vjp9 v2kak4 j0occk vd760k h9ysifgnht hfvoo2og4t shrwt5n729 \
      u1sww4 yl7g6j t7431p qdng9r338j pmpl5cyh6w m9mkicsxsc 1rzs 2ql5afl 0 3r7ndqz 3scf9cg 2yq17nw 21u2ltb 1oh0fsp 5ux431f 3imhgyl 3k34hbl 3t8y1vc \
      3r87h5a 3rdaft2 3rczxzf 3rczh3q 3re6bda 3fd35gl 5uruwth 1pv0ppi 21r5epu 2lv6v9v 4qj9rgf 36i881f 3vgq5m4 3rjzifu 3rcl5im 3rd1f0m 3rd11l0 3rc1hqj \
      3reriqu 8w40vp -hteew7 63eayf kk20ye azq5og -o68wlf 8vpuaz 6cqke5 228ifu 2yfacd 2wgv9e 2wkwcb 2wrvty 2riahk 10uwqbz v1yv1c viorer rext9aw0mz \
      nfytkowu6r rtp6190c20 je4w4s vgn82b vevx1l hnu7zejzic slz3av0fnd hmuolhjg1w 10v2aok 1lfnjuq z22c57 12z8ud4vgu3 112ik02ywt4 nsipvpw50k n1zs9h \
      w7zdo6 k0hhxi nhxdrlcxt7 kebez2n8qd elf52gkg4m 11zxyrj 2sjxmkh 26m43hp 15wfacfktkr 2eor3kp686p wrb1t3vl6k 2czx3ir tlel4u 2cm7w5q u2l2jstpka \
      txqks9oiif 2dzc9p97o6y hsir hgrs ci45 fhto7cea aw01rdka b3bqvpvm tksgp8 29z5414 286yzxp u43vmj78h2 29nch92y4m9 tgj94u6d3a 2c400l5 3550la9 \
      19vjvlj 2l7q5deyyyb 1euaw6hxw7d 11sp8dcuina eg4ol0 ir7rdm cb9u7b e6f2exngz6 c2zvtnhn3b 9b32qgavgm 15740gn 13v5yq1 1eeqq5v tqztrv1030 10eh3iifn81 \
      11m96kmcohe fh1g1c qrd7tm lb67yc finyr16iw3 ldetdums7m ccw2evu97i 1z9reyn 15a1ax0 1or85qh 14fdzp5tosj ygo52d8r4w 1ni48w2dx64 l5bkzw zlw5jf \
      u0dv7i ko2kkrr9cs tbwlejo85b hf3u8yvib6 1gj5 2swlsaa 0 3xvbmm6 3zxtqy2 2uif0uo 1z06s7w 1o8a3te 5jea4w8 3qmf7gc 3xpiltf 2lzyslu 4l8a7xs 3x5e5i2 \
      3ya1vjr 3y7tdcz 3y5rzye 3npkk0c 6c9ujo5 1n19xu7 1xmms9s 34d9c3l 39wqrz8 498e46h 3j511n1 36ayxda 3zs2pjl 3y3qz50 3y7xsmz 3y8tl1y 3xg4n3r 92qjih \
      -lusvg8 71d5v4 m1thzk 4g3wcp -gbxp05 3v7f2e 4pf3m6 94jhf9 -5yb8rr 3km2z5 3313z9 33fbm5 3cesi9 wxghxm sjvoe2 qzae9c pb7oih67e4 kql8nk495i \
      nx1mvcpt04 jn92m8 wmvrng wk4tj0 hzwl0wc48i tts02o0fke hye0n56wv9 uiyu22 1eiig1t uz8kfm ws6z28fdow x9nzyj8glx k3ryl6i2a2 lf5d1p ust1ec hvvnu8 \
      mety8us1o0 ipo8seqzf6 d0iv650chl xuw2yy 2s2rv2q 26mjf4e 11yob9wwrws 2g5q6x3hv7c ttqi071655 2ujwn31 u6d8j0 2tqeqk5 vfm95w7ade v6krm64grb \
      2xyyjvfabjc k3vu kjyr dgnv i6odte05 c6brbj6l bwstx853 pmrotj 22r8450 22rqwan q1wfki8g7a 23zvxh8v321 q22z7nbdxa 330bcdx 3hm0h53 171ndpo \
      3aqmy7mihmb 1a1kognlk69 14ovjm1cp4g uxlz18 1exxhg6 18rxeoh tmq1iqhwow 16w25urjujn q1ldesvb88 1s7yq2r 15uv4ez 1vc8mz0 10wy1lwdi3m 12phdwuhvse \
      1ne05wz3f1n 2yrty 33v92 2s50i 2h8e7izh8 2bot3a2l7 27vl9oico 2ios2n1 2zrhk4y 2vy2f49 24yqtqk4eog 2g7t3hq00fv 228lk5o59i7 21cs7 1h8yz 1phua \
      1dgcw2f3z 15gitvwsp 1l42k9y3g 1ik009e 2qhodd3 2i2tgwd 1gms2s0lyd8 2ewiyxgcy99 1c4xnp3u7i9 1nm9 2n0uuw7 0 5u6uixu 4e1oxqn 4267d6r 3ln2xkn 3g2t0vb \
      31d77y7 2m0es0e 3yd4wrd 286ab6g 5vhuykc 2w2hmml 2xt0c86 3omy8m9 2941uxa 50nnqbf 43se1bt 5gmsdy1 2pux2ok 4jq2zlw 273aejq 3nnrswp 2wqcoda 2u707nd \
      5shdzcm 2aekvtf 3nwuhh4 2z0dg4e 2rzy4fj -fk5f0p 8ith0s -8bi9in 4jk58e -3u4q2j a91yxz 4kxvyl mwjmm bs4b3d -v44pvr c09tau 5jhqa7 50zgtd d13zpk \
      dhvsg iqj5o hz60m bzsxj1tum fz4x1c03a biaah2qu6 1k1qw3n 1zcnj5x 1dx4uok 1hpkoxi37l4 1bu5ynn93kh 11kt2sx0p6t ih5h1d ell9ul do5bog dqq22njpnr \
      a61pnq28hj cv8tbhq18h n3uxyt 1360av1 z7429g m41tmnc8xm xokfpyffql jvdj5ijbjw v7qk6d 15925n2 o6j3b5 vq9876iwic okvji0pdf9 ilkxqsrtjt t8kon3 \
      1o39mqr 1af6rxr utlqxw800u 1cxqgeyb8m8 nt79u1sou9 2rpd5zd 1bkgj25 2km4186 1b318add1nc 17qhrw0lfyx 2jo6p6cqm46 rvt2 sks8 mykt nw654q7t joauq0pd \
      j73shmho 3f1c4pk 3j3zks0 4j6469l 2i41nhaes8h 3bi79lsxd0o 37obp1g1kgi yabzpl s0ahsc yb0vlv noa3z32ug4 norakll292 szxjp3sy07 46uwz 4o5pk 4pnnt \
      3fmn03ynd 3v18cyu9j 3gqaxgvj1 53ev5s2 473j1wf 4gfkdbq 3pchptw6yja 38n0opzijou 3xl1u7ttaff 10erw xjyb wd7w sfka0zyl p9wg0x31 rfcp1iii 1648wf2 \
      21nj6tb 1w8ezid 145dw8xyy62 1t1m744kqpr 1170wqax362 32e43sp 35l1vsk 1u23czz 2uygslytcz6 1plxmpw7aja 1nvl9n5yjtf xfiq xp0d 11m6q pm0zfasl \
      stgcwb9r slc5wc86 1u31tpt 34c3289 30qbs9y 1pkgksmp3hz 2tat926mzfq 1nlcdasook9 1wk4v91 13j9ji1 1qfky78 11uq43pcyxl ygy9lm43qf 1nrz9858x35 1a9w7 \
      1ibhe 19ojg 14x94bivo 14ed9ltrr yezn8qqk 48cvr1b 3fmkxey 45pmr25 2xdf38cvedf 2vjjjp059u8 3jlt85brdox 19r36 12uie 11e3f yp3y4bb5 scue1tqw \
      xeak3p5h 16mxc11 27q5fg4 1zwwxc2 15o37eqp830 1ya5mhd47sh 11l3m8dewqt 2obllfy 2q0l647 1htekau 2ilrucixhqv 1emem48lcdy 1dqwo2h4py0 1phi 263igsv 0 \
      4tcvoqd 3xipqat 3esktkj 38d043y 3wsk3go 3xi2dn2 3lz86mj 310za0r 3z4ru9t 493ba9i 2rv1n7i 31wpcaw 3kchs2g 26wwulk @5,1 @7,1 @9,1 @b,1 @d,1 @f,1 \
      @h,1 @j,1 @l,1 @n,1 @b,1 @d,1 @f,1 @h,1 -d7yb86 -2fmkyk 8whkd7 7g3s2j -29z829 @1,1 @3,1 @5,1 @7,1 @9,1 avk0cx 50iquj @1,1 @3,1 17lwzlx 1rktdsx \
      1vdxajj 11tmb3nyrjm 1mg1wg38wop 1436oqlggl8 4gw5cm 6698xo 3vemn1 4iyxy1nwfn 3x7fnd687u 2u7xddyjs3 1y53uyh 1jocky9 1znigyc 1b3htxicuv1 \
      1c40y7dj7jl 1om13x6v9oy edv9oh onfwel mstw3q dnnfhfbfzd ln9w3hu1fw cmqwt8chpl 1r6bdrh 10es2c6 1ixoxlm zg98e9aoyw utswq75bmc 1hhlrcsz5eh pd1d1a \
      17dea1d 11hogjc ont8t4bmra 10ge1xa99cx lbfgtl6ye4 zmpew9 12y8lv9 n15fqm xuy5whzx4v lvxrpwbtca k0rqsp6r45 1glw51q 1snqgny 1us4rgj 180jfw44kk0 \
      1jvfow6yfgy 19gjmp5zuqk bewrf1 fj6s1u @2,1 b08n9qq36d @1,1 8364sx9yyd @b,1 @d,1 @c,2 @b,1 @d,1 @m,1 @o,1 @q,1 @n,1 @p,1 @o,1 @z,1 @11,1 @10,2 \
      @z,1 @11,1 @1b,1 @1d,1 @1c,2 @1b,1 @1d,1 @1m,1 @1o,1 @1q,1 @1n,1 @1p,1 @1o,1 @1z,1 @21,1 @20,2 @1z,1 @21,1 @2a,1 @2c,1 @2e,1 @2b,1 @2d,1 @2c,1 \
      @2n,1 @2p,1 @2o,2 @2n,1 @2p,1 m88qrz 1761b86 13o280k lr0oo2ghfw 12tbpf8c64k jzjmmrci4k 2v2r349 1hkhe6t 2pyey8b 1fnd48t1nn9 1d2zx1edn95 \
      2mg0wf59xu0 1ga8s 1snfr 1ktzo 1abquw49i 1ectz2cxo 14q2mg76o 338uay1 343kouq @2,1 2gre8nibrr6 @1,1 2g327269o7y @b,1 @d,1 @c,2 @b,1 @d,1 @n,1 @p,1 \
      @o,2 @n,1 @p,1 @y,1 @10,1 @12,1 @z,1 @11,1 @10,1 1me8 3d4k3kj 0"⟩

private theorem checked : Codec.checkBlock shapes blockSize payload = true := by
  native_decide

/-- Publish the original geometry in its row order without unfolding the matrix checks. -/
opaque publication : {b : PublicBlock // b.shapes = shapes} :=
  Codec.publishBlock shapes blockSize payload checked

attribute [irreducible] payload

end DiskCovering.N25.B14.Annulus.Block000
