module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.B15.PhaseExtra.Wide.Block021

abbrev Row := PhaseExtra.Priced
abbrev accept : Row → Bool := PhaseExtra.ok
abbrev blockSize : Nat := 32

private def shapesPayload : CompactData.Payload := ⟨3375,
    "w 0 2 2 1 3 1 2 2 2 k f 0 g 2 @3,3 h 2 1 h 4 i 2 2 4 5 i 3 3 i 5 j 2 3 j 8 k 2 4 8 9 k 3 5 k 9 l 2 5 l b m 2 6 m d n 2 7 n 0 f 2 8 f g h 5 0 1 2 \
      f h o 5 0 2 9 f n @7,3 8 9 h i o 5 2 3 9 i j o 5 3 4 9 j k o 5 4 5 9 k l m 5 5 6 7 k m o 5 5 7 9 m n o 5 7 8 9 0 @3l,9 i @3l,2i l m o 5 6 @37,25 \
      o 5 0 1 9 f m n 5 0 7 8 f m @e,3 7 9 g h i 5 1 2 3 g i o 5 1 @6z,g @37,a @9z,1m @37,l o 5 1 2 @a6,10 @6s,2h @3l,j @a6,7 @37,a h @37,1r @cz,6 \
      @9s,l @cz,h g @30,1x i j k 5 3 4 5 i k o 5 3 5 @2t,29 @8m,9 j 5 2 3 4 h j o 5 2 @8m,g 3 0 3 @2t,16 c @2t,4 c @ls,m @f0,l @2t,a f @2t,1j @hm,s \
      @2m,6 2 0 2 3 d @2m,u k a @2h,4 a @5a,e l o 5 0 6 @2h,f @2a,a e @2a,1f @j6,d @is,k 2 0 3 @cz,w @2h,b @vt,11 l m n 5 6 7 8 l @l,3 6 @fu,8 @2v,4 \
      @5c,16 @2v,n @2o,9 @5c,1w @nz,e @cy,c @5c,25 @l1,e @5c,j 1 1 3 @wn,v @2h,5 a b l 3 6 @nn,5 b c m 3 7 @kz,c @2r,j @zz,g o 5 5 6 @35,8 2 0 3 j \
      @5m,10 @nu,g m 5 0 1 7 @gh,7 @32,7 g m @7,3 7 @138,16 @3g,4 @101,v @3g,z @39,6 @6b,l @9n,e @6i,1k @ez,6 l m 5 0 6 7 @pg,7 @6w,e @9y,12 @6i,1h \
      @13e,e @1mr,13 @32,4 @y6,v @32,k @5j,s @96,b 2 @4,4 @13n,h i 6 @2j,4 6 @2j,4 8 @vt,j @1ly,15 @2x,1z @1ew,r @1s2,i @2x,6 @r4,g @2x,v @5n,d @1c0,p \
      @5g,1h @2j,f @ba,e l 5 4 5 6 j l o 5 4 @ba,j @5g,1b @148,8 @59,j @7z,h @5g,1b @265,m @59,j @2x,f 3 @1w6,h @2x,l @1a2,o @8r,t @k1,r 3 2 @mp,g \
      @3b,w @181,j @5u,e j o o 5 4 9 @2q,b @bh,11 @17w,n @e0,r 3 1 2 @yg,h @2j,b @1pu,4 9 a @17y,4 @mi,1d @8i,l @c0,8"⟩

private def pricesPayload : CompactData.Payload := ⟨6056,
    "i45do6a anf20ci a5ea2gd 8hfqme4 jjxrklq 83png0y 3k6vu6r 3mx0527 p3ty9sw bdosppu 8da8y5e bhvt7w5 759km9k kzrnzzw b1b4zs2 anbrmv3 dwjkcxv 8hiy1ck \
      d2i2kka q3twe7j 3jwvfi4 3nbzwcs cq0qsr1 di45eue 8dawaii bzh4ip1 75d1ccj ffd4g7q b17kp12 fnw2rja -h001zp -9wtmem b9ztp -dv7809 -4c56o19 opi186 \
      11pwlow -50dv4t -3r7jj95 -bzhuam -kwmgcs -57verv -8x3frs -2t3smux -18zhxro 1y93tki 40yo9ns 2skhwim w90178 1a60dhg mdgc30 2rbd3ri bwdvpu2 c2wp6ae \
      1874l1h 5djmkfl 18vcr7v hk1q2ti j9ngy6m 5wlxfsp 7x02p5v 2nvaq89 2fcs861 94nj0v 5m1gip adxzbe 21efpa 2bikug 3rupsn 3f82m91 s4ht7cl rto3pyw \
      1mde9lz d6hwjg7 1lqxfxb sf3v2od wjv7o91 kvsc0gu bava5yu 8ayxnd7 790nskw ldg158 1a6k7v2 1j2n481 81rv11 kqny2g 9lk8a7 8fqhfje beq8fan 66hq41x \
      3p5ahjv 2pj6hu8 204j6z9 65zmrkv eqeeqj5 e4ettnr 2ldyia8 5xvq06f 2hil1pp raqlchu swun8ps bd932e1 bog57fx 4v3b0yw 4lbdqgi cs5g0iv itkhufg b36h7ee \
      5mv5x7d 4vzh3t9 3bijui3 b1pua1 30u0ik c8c855 19pnvo 1em0t2 54ybu4 ccjl7od foimsb7 dlvkvug 4nf4v12 54hrex3 41a88ps 7biosx 167txo2 187xnis 3anosm \
      jwtiy2 3gacem mx5zli j0i9o7 uq4xmq 5zxhiq 81gdg6 9oxnbm 52ate0b 80eyplk 9knk95j 1shf6i2 3dwufc8 2522x4j 1phy47m qf5uc3 1pxes1r aud30i ax38fu \
      peyqu9 y47d6v 2lj1sn ykasoi 18rlos 19cpzt gjkju4 nhvyfz1 ovr4144 dn5emc0 9fcqrty 5h1fxl0 562k5ge 2bfj5yi 4pa9ucf 534yk70 wekgb6 1z4p3na z20yw2 \
      8vqkam 97xmll 5uba64 1zmcrf 3d4evy 18mtd8o 2di20i 1t3k2k 8xx78l 4noqoz 4n67ej 2pbdy1 2iybge 49h1l8 44zz3o 10j9ljy 2gd161 2u7p4p 4pppcg 4sjye5 \
      3o7ksf 2e5ijq 29wnvx 10ruo0a 5hb8wn 3sl3bk 2ps694 2nrikr d0pxwt dubr1w uhs487 1ubgnqu s7ik2g 17m3ykg 1r44wc2 6ggv0q 49zi6z 1rb81dt 2xdgcph \
      gpkivl 9siir4 kl58yw 3nj8w61 1js77t4 3e42nk 114v3nz 891dal1 532cq5o 4quf0q5 3txg385 83b0avq 4mhgn12 2usv68w 2u9l48j 9urmi14 5d1c92i 43p38qr \
      61nx2gw 3s91pb5 6nvgbeg 4d71kr4 530ly7t 6js2c3i 3tz5pa8 5x15bn2 8n1wux1 2up1l66 2ud76vg 4irz279 8jpirft 43q110t 62i3je9 3s91g7j 60zr1mb 4d6usy0 \
      6hwe9jg -4d88ev 62508b epj92t 6pfeui -1ap1gy7 awssrb xz7rvy bwn7vv -1a76ste bfwn9h -1cmn35 4a7vkt 3v6fus -98cpa4 -6sw5e8 sn61rs 1j0y2ia 11apnia \
      d129r9 gys2zx 8txquh 10qpkio 5th0bgk 5u8kwzm gv0cwt 2ohbqkt gx899k 7i3p8m2 8ln5fv5 3fpg4xp 3aw525x 1igaukd 1bhz7n0 62e36r 4tju2y 7gbyg9 1leivh \
      1yj368 2gr41e 1wgug57 97axizq 8r012et vqh8nw 4207ivx u69cjw ah5tjd9 a7b1ksr p5fqg4 50049ji c04k9v cbpy5d 2ewbue 2mgb1x 1eza61 zbt06 kq4h8 j2g0a \
      p1adq9 7c0h59w 7i27uzr btl905 3jiuodd c3c91g 4wb41pf 7zhafsv 6eityld 2100wol 2ng4w1a 1mjch49 76armrq 8p4timd 4z54g98 2zrdbc0 22qis4b 1pnd8xt \
      68rcanf 8uws15e 4po4m3n 2shd8k7 23uqmc3 1hgju9u 4n89x9 1f5usi 54cwsz l8rtv nf3tg 24jrqs 57zoavc 6zdjs0h 6d653yc 1yoph0u 2e64mqn 1sfwzr2 2si0ah \
      cjsskz dg1a5r 17taws 5v0phn 1axucr eklcs4 at46ne ikp43k 3kzxq5 4kfm4b 65omdh 394vr3x 71n7zke 85e9j57 18qefwj 341nvzt 1fqs6k6 5l1li73 43nyt68 \
      6v0p5as 1du0e2n 1p89m5l 2bd2kv2 2ngz7e9 3llfxsk 4fztego w4qou9 1huidtu 13o2tpn 4k6u6p 4dqne3 28dkqp yq807 3bmb6m atfyyo 3duaqh 154bn3 3lr6tw \
      1wfu4c 22ewb7 1tp4u7 1lqtes 1noqm8 1rzguz amlexe z8rz9 zkclw 2djg72 5aw5tp 3aj5u0 1c0x2g wqlmw 5k7xl9 2yq9l2 27dxcu 1cw4rj 17ynns 318hn7 67nnkh \
      2hkidl ckx92g 34ulja 64s04v gwmo38 26y44u sz01y 2qqnxk u9volo 43x46x 2aatfj 65m79m imqrec 30kpna so4oo avnr0z 9y38abm 4dojnk5 6asrg9m 4mdya8c \
      76ojptb 7pebdiw 34h0zzf 31nji7s e34fi50 7wuii77 60ixwn1 853xnei 4upxu7e 9k7ebsb 7nk59kg 4dkj991 67qfrod 4mdthmp 67w0e75 e32g6sx 3493uie 31sx8zi \
      5rv1jo5 a8b86vz 60jrxgr 8o73888 4unyp6z 6iipclz 7nnmk4u e7jysxp 7cebpx 8z6svw 5q280i be269d -1qiknpw -6ofmm5 zxdjnd cowm7q -1y98aq6 2f9u4k \
      -bsy4i1 4pwmz6 f8du7f -9xlj92 -1qssnn5 6ludqn9 i7cmou7 ekz5fca 31wrdvs 6qlhebh 2g1lxh2 6r8siqg 76i2xm5 385oney 2trfjkl 1clf5op 19q5tt5 38gq8ld \
      5s3mjy7 491gifg 1equ9hy 1uok7lh 11bhj7c uhppgq evlxg9 109lk2z 5k1z4k 6lxvt3 djnibi bc1k8iw ig6jjao ga6gnuz 4jf34t1 6irf1dc 40865la fc7mlev \
      fm2t4j2 2lzmj51 74vs1kn 17q0vyz 16ye8zt 5elwyk 91e2wr 9whtf1 208vvt 3ocfz6 275i1y 5ofur5j 8lczr5b 7b0f2uz 29f0kww 2wqqljz 1x7vswd 7awzg7z \
      aub35yh bjwjv1u 2nze5na 47u1pa7 2u9zv8m 8usw3cb 8tfmeg8 yw7kak 46sdnyq gi5zvq gkq7ub zmu55r 1dj2kxp ohiz4n g3gnb1 b26t2o 7yh888 2q32f8 5dm8pr \
      6dv7bq 10et2i 2dbxjx 1787ra 83e9r2 8no5cg 1y34hu 3qx03v wg7ie uc7rv 6wtrlib an6uof3 8ytvff4 2ruuiqr 3ljzd0q 2c4l0hj r1ezff 1raw1v qru0xl usuix \
      uhxkm d0z570 d5pxkm9 cdcpeii 6v0twm5 50x77bl 2mcbvwv 2scnx53 aydq5j n3l29z n6q8dr 4f5fn9 9cuncy 4fr3cx 65f576u 5awqix4 872y4vd 1nr69bo 27mte7a \
      2kczs6t 3yrb4t 40hyfw 63mmrv 19wwvv 1t90ri hv14z8 2ppatn 1k8d3m 6wvvy8 2z0ums 31193m 58a9ex 5931dx 1sdhya 1xql1h 12qbp9j 1l3f4g 1fqhuw 2a2a5q \
      3t3ftp 4xbntt 2ezs42 1hle24 8ltoih 8ns7hd 9gdv7x 273tbv 1yvi0z 2hvd1b 3vn7hi 3z4cov fhl24s 87rwhh b05h89 18nqq5w 73a1zu 1tbqz8 mnpjfn 1w8l7i2 \
      84c9o2 5t2515 6h4hu9 lho5x6 mo9400 23fcew kyos9b dg668gs 8nt2238 borvc3n 8pwd7oa hqytz89 80drxae 3jpmj1d 3mqjocm ni1e5v2 b31yzsw 7zv6svu ay0khrg \
      6imglnu m5w4476 cvb3ahq 8nsn3uc d05qfdc 8px9wrv cjwrsdj o24flvi 3jfoncr 3n5gwb9 chu6e68 cvxnigz 7zvvdzq bpi937i 6inrp4l c7i2xpg cv8clp8 hr9pfbi \
      -1t2bv5 -91wc44 -gf7l1g -ccch8v -3xnj08q pzga2j 11uhfxq -485t48 -3odu5g6 -8o3cr6 -lpd8bm -3da9m5 49zxjz -2wux002 -1gyxgp5 5p1gf79 hmr5owg \
      enduhuz 2n72b2m 6sur496 273dc99 9ohoeog ebvgup0 aqbik1m 3zqr8e0 4fch7h4 2zn6wwd ew7iqpz gjb2u6v 5q3jke1 6mn29ju 2jq2ved 2am9mww 9nsouz 5uc23h \
      aodz60 25m593 2ds44f 3xube9 3dky3zs q0nbfwh psrsdxo 1lb8l1m c5t7otj 1ktw11l qk6v603 uvio1sk k2dvjkj akxe01j 7zs85vl 6vkg644 oed2yf 1gdqo73 \
      1qtroa6 95kftw nkmpaq azaa1h 8a5h2qi b1m1dfl 5s1q66m 3n5ycwe 2jixtom 1wmqcf5 5rj3a9d eoav2y3 e5hnq9m 2g1ga8z 60526pn 2cwlinz qvc7lez qficxg1 \
      2bmftpi crnc2t1 13qgod8 14e9dbl 2d21tbt 2xnimcx 115ywpu 13fp74s h8c9z1 dverol 63kci2 i4sqlf krtdw8 2ggspi 8db37x 2tccyx g3gyy0 h7hu39 2vvb0c \
      7njc73 1de13h 1a75mp 5zichvc 64jbpvm 4rngc51 267jmvd 1qak1ey 1ovfqjr amuska9 a3ibcqe ejgwpy3 31lj1k0 45umufi 4dtqw7r qxllof l61mxs z27kqk 6usqxj \
      8xa10u bcs7l5 4ss4wwk 7euhkum 8t5gpm5 1ox9r4p 33tw2ws 20eqjoa 1k4p0b2 ou3bkd 1kughyx a45rgp a8swsi n5ii5n stpprb 2mxrye taijcw 191l0r 19ru59 \
      dwbjo9 n7yzyic oxkelpg esgfh3t 974pjaz 5uwnzet 5gfmkmg 5gfght 5ix3rn 76sak3 22tqxn 3fs0oc 17mbmwl 2d7kyf 1rrq00 87xg1b 49ic25 4asyc8 32z7wm \
      2u4h6t 4r6db2 4ok1dq l0rj8d 2b5myp 348o08 56jw1u 4npvja 3ebo5p 2b0wvw 26h6qg lujxhg 65ojgk 42390s 2xkaex 2wuj2z alnicp bbpiec fz2j2a 229k50e \
      x7rlb2 12x2qhy 1op8fcn 5g6r54 495pde 24nlu5e 2fcjxwp fzvk9c bo5q3y jxpe56 32rrs4l 1mk00f2 3emv9l 12h0bhq 6nsfn3o 486fr6j 5kgjmtx 41ph3ue 7jeywho \
      4jwfcrh 2udi6pt 2tyx4qz 9meeeuw 5clav0a 412ofk1 603lyhj 3i5vm1n 75nayn3 573u0cn 485ubdo 65g165b 41puys3 5un817h 88ww03a 2u9qazm 2u2iu9w 4hkmmnt \
      8ikwaje 413sn2s 66rmo3m 3i4gz4f 4zi2zih 574ewwf 7q0t94y 4fr3wj 511tvn 4peorl 7vtnhy -14pg9qb bojt0m ya0mm4 csf5x6 -1a93d7f c2czi7 -3g80zk 3u0uhk \
      c9ndxo -89zfdb -fi63b9 3qfejqk 8byr4ow 6b9gbwj 1oxyy7h 2v13vh1 1a67t3c 4k60705 70o7oqx 51w01qv 1xa4323 24rcvgb 1dvev0c 6i33g52 7lab1cv 3d1p8l3 \
      2tsrj48 1gn2kp4 1938p7i 6spwur 56t3gg 80oa0b 1rh52v 22vkva 2q382i 1uvmafn 8q6v7ed 8btv7bc uuyl0s 3uco6xl tg6i1b a5i1r0t 9wm6tll my9mlb 4uxwhhq \
      azhaq5 b9c0jx 2fe6yx 2moogr 1f71jr zh0z0 ks30a j6h6i mu7wyi 7g3pxv6 7ll1n5m auhhj7 3lxh251 b2gvw9 4x3nyfq 8h49e56 6wh6ciw 21yanru 2vr90s4 \
      1o82pzz 7lux4fd 7huow2n 18fndy3 3hngi3q kdy6g3 kougd6 193khlk 1p07yiq qwjou2 koo0gh cc8fjm 94ehx1 2udbvi 9iw6h2 al1jbl 16hb28 4e4dza 1b7g8h \
      5szjlo 6cho54 1h5pra 2pbqee or7zs mn5dc 45cfqk2 4uw0z0y 473d5nz 1iy6ass 1jlbtpn 1bh0ly5 4khkoba 4ep6890 6jofmel 1apj126 1uxam31 1xd6gkm gb007e \
      bjdh1m kabwqi 3wpvzb 4v2umj 6vf33q 35ik8o6 6rb2vxi 7rcw79v 17ewmyx 2yu9ev7 1duh8zy 5sbpm84 46tz7mm 752hy4o 1ezoswq 1qx7d4a 2ewmlqv 2pwvk7 2l2g6l \
      2lgm1c 114dcf 3lec12 aw2kuf 3odpe6 14y0ig 3e237z 1ntqok 1u3bqs 2mp033 2897bc 1p1y1e 1x26kq 7xczpo xat0h 142zak 2mlabg 5hmrp8 388kqo 1bxfgg v3t8n \
      48pg5v 3r0xt8 2svynh 1jzj6v 1egy60 2ktsnp 4uhjf0 28c63t f41o46 4flrjb 6j154r hv7si4 1vr4z9 t2j59 3j3cmq pb7ygm 4hdo2g 310pal 669b29 bze72j \
      2yvzp2 tfs1e b9lum7 80npnin 3q7ob59 4o0pulq 3olq1of 5krbsjj 6jicp6v 2z4f0il 2w5zkqx brvxbnd 5fus65e 4jf3f2e 65yuqx3 447u985 7o7yqms 5s3mo68 \
      3q35z3x 4rnixbj 3omfga1 52ccbhi a49mnvq 2yxdy96 2wap545 52jmqln 7q23xl4 4jgu7vf 6l9lfbp 447ucdg 65y3919 5s68q7e acp6m03 6glvli gj9073 gwxd5x \
      fte8t9 -159yy7y -6a77wt zdzurx 9o2iln -18pueog ima9k7 46nu9u 89gxnd f0pqsa -6og4i7 -11xxv1r 2fwndw amnm1pi alm3t3x 17vfoe 5agid1z 17r4v7 49nhzsi \
      4qnc82w 2e5wyay 1rvont3 ztln1e w95xau 2eckwjn 4fff3ee 3f4xsu2 11bdy98 1h7pqrn stl6kq zygf8z j7gurn 17qel0g 6zehh5 8hrt87 fwf2df 8f2sim8 dnqhp48 \
      bo50lmg 3enzw70 4q1nbuo 2wt12os e1wuf0f d1grjnh 25ykk7d 69hc90l yqvaxi 11fza1t 3le1el 43lpjf 233mal 1i8pzc vhecw rljnx 25r7lld 528nx8e 5r85z72 \
      ubu07v 28tu9xb yhj2d3 5r17en2 7q8z7r3 8zedqli 1z8haej 339vq7k 2aslse9 6pydnjo 82g4fbe 3r7i3jq 2x9hwhc 1mtmsmx 1d02pm6 5fkxtmo 5h1pz0w 3ezsn4 \
      2pb4sgo 1p6zu0 1oqlqb 3n4ko4 4h7aq7 6b82y0 14onoy 1yi1km 1lcipm 2l5vfx 8wuirf 9ze1nk 12nd4h 453dyh 17ai5s w6sxyp 1kbxq0 w0r6np rkfpp rf97v \
      fo4ywy 9fifv21 93955xj 4h90b04 3q6mqfn 1rqajei 1u48cx2 1vxtx1q 6otit1o 6r0dau5 tnhe08 2y2850j tx6w76 6sh9s5c 4b1cii7 8g8mupg 1hux0j5 1v0v0nb \
      2xouzkt 59dwen 5jpqq9 598uvz 1953al 1y0lt6 canxis 2xqkq8 1oyak2 d9kg2o 3a2ejc 3dcvts 3yymfi 3yei3d 1u4g45 1yqhjc wzhlv5 1junp0 19m2zi 20ma8t \
      3x9wxv 47bsnb 2bvhj3 1jzlml g3e5dk 5ml4nh 696tj3 21mwdy 1qdolm 2hft9u 47gagr 3jxss6 66mc5j 2stajf 4ewsch ign2br 6e5fa5 1k00jt 9qwttv z0je0p \
      38r0lb 2oz3sy 4i46ml e7lv9r 9f62ih 1p07sh dvo72y 7spwo7l 511nox4 5lc6bi9 4m66x07 6hhb7s3 4jhob1v 2w0a6wk 2vw8kyj 6ei56w2 7bk9ltd 4ipq9rc 64r0zzy \
      3u33s0e 61z9y31 4f92d29 510fzpn 6i3gpjc 4m8d94j 7o7fero 6blzp88 2vx1yql 2vzfre3 4jet3iu 6yff4gt 4ionhem 69tp4sb 3u25cyf 5at0ukp 4f9js77 6ic7096 \
      -6qz9zw 7ssqb5 aab7u5 -49n816 -w1herp c40ldk xboy69 c7njdq -xaynja -6hr5fv -1e5evc 5u2apn 6rapi9 -11je95 -745unx 2r4qd4 4gvl1o2 4fpawg0 1dbng5 \
      27gm0pl 1cyors 4l5xo4q 5tdmo7w 4zf5aij 1qfclx9 1vtbqbq 1hhsshf 4zcp4ej 83ekm2d 81yfzcc 1wpclmu 332mkg1 1wd25e6 1bd0s96 wem18v 1nx9ast azj8d4 \
      dwg0mp kbeow9 3c36zd7 6bq4xyb 542m9yk 1feyner 26t60ci 15k5b7h 542msm7 6hc3ed2 3keaodk 26oxjjn 1iw2au6 17avau4 oiqe4s w3eoyx 16f3yzs 7y2kq7 \
      dqwbr0 ai3oyk 85oo2xz 8s7lbkz 5qzlxzb 35olyud 284gvj3 22eznfz 5r073vk 7s9h4ed 7kqhdc1 24c40so 2skprbb 22aat3b 5k0wpq7 6qbmagh 3z9hpvz 2arp0gb \
      1na52e0 1cxmj1i 6gopkvg 6i5ysxn 3hsbhh 37uex2e 1qmgle 1q87v3 3kmotx 3p3c8z6 3qmlj52 1r3r11 1u1o7f5 1rty7y 2khhdl 5phbwq 700xkc yjx3c 2m5ppr \
      16doni 5ov0f5 wou6x 5oprud f54bs f4qe0 2mtqdd adpfszy a2dls9e 84t88ne 3nmb49f 2v4mkb6 2ycow8r 4zf0omu 4wn7mhy 6vrqb0x 1ghincg 20hdftr 21mbs0x \
      3w3ihs 3tcps5 1ethj8 oxcag 3gttct dhujjw 3irphr owzjg 18obp5 1k9ozn 1nvvm4 1w5wcz 1oa5vv 18qz9o 1cc6al 5ru8z2 oax6b qrqif 1xxq6f 5uaogt 2gnp0q \
      tiyac krm96 1r24bg 3s61tk 2nk9jv 18es8b 12fo3z 28kcfl 5aoua3 1gzt56 7uhhhb 7vus1w 9wqly4 aerg6n 161opv jo1wy 1fy7a1 mjtejl bbl8kt 2a6vx2 ei51lx \
      8qm00c 1cpuxd k1jof 6hbvwf 1a7bu6fe 105n1oy3 1a3uij19 qpjfa0v 1ch4g3kz stftz4u 4sfjym7 4pjmieu 2ovomrpp 16b0m9vo tmosl29 15kl582b rnhe4p0 \
      1brpoisc zjieyku 10532yey 20garfa6 qpn61tl 102uxm69 1mgzra4j 4qddg68 4s16o35 yg7pkkr 1sef299i tin0djd 13zb1b8g rltdjz6 12gwoeiy zqm0xpd 1ebi0lur \
      -32a3cal -3yyfb7y -7b16m4j -2fggbpz -9yhdmar 4k5kqqo szz8qn 301gdyi -dwwki57 -1zqbntw -4iwux3w -2xjtxxm -2a9qoli -5u12wpw -6d1r2e2 1x1km96 \
      13x1yn3z 13b4opui xyqncp jc5h3eo xg32x7 wel9r9n 2c2qs8yt 27ebttj4 dwq8p3y y2v361x d4v7to9 17w1t09j 181c2wd7 3dj8r lzbjqfz 1ov7j 1onwj 4v3e0p \
      3j5o7h 4u2fzy 1aqqrd 1agvp7 1rzj68 8avat 1qi6if2i 1qhhze3f 45g6s v8v1pef 45ek5 2u2y9gnm 2sx0cgyw 5knobsp 1de3vvox 2p352yy 2q7hp6f 2gztq6 3eduaf \
      2v6e0z ymicq 1455k8 t6vs6 5pdf972 1gelrcd9 1gq9uqn6 2p3mwjg oxidf07 2pp9a97 wg9o5x5 1apc2yas xz5pzwr deaffh2 e0y6ut5 9qv1a3o 1gi3yvk0 1deslnv2 \
      ni2zq9e konnkw2 99c3gi7 9u71xw8 nyz3xrg qwl6bcy c9kff1c a7psj9k 585in6o 4nmy359 dc5bmpj ivjitxr qsu5fs6 49kt4r0 8klwzoi 621zrfq dgo28jk 87hagoz \
      e0u3z3l 33g5k39 3833w0z 5aevmri dcofvmg 4b5ut3 ddxhcs5 254v4a 25c3bi 6nkujlw 22hppj30 28066tf8 1gxffy7i sqci7m4 kexiviu j0ah0u1 17ejwg72 \
      16rukdlq 1or0okax cmvz71r hoojvrm hy2hv5f 2383fk 23tftc 8humsp 1jobbg 1utc7v e2llz94 19pwea 15v0mu 8xvvjn 40inwz 3yrwl3 4lj4di 4kensn 3jkl1o \
      3nziv5 4rzyoi 1ugwzq 3532mb 3h154m 21syfv 21yqm2 1szz2s 1rpe62 s05wn2 7fkv3i 6nn1nm 40cvum 4av3xd 37de6r 3i6hxl 7zztxe f65cgg1 1ow3qpj 30f9y6g \
      53m6i35 8s6vne 54supa 694tz5o cj4vixj 8xzcld5 2rdbi8k 4if4h5j 8vqkuwb 62h2zn9 540g72 nlyw0i wgcqiwb eic9dri c2mdwa1 a28texc pat75an 6taump8 \
      3fzjcxl 3hcffnd w4kfd98 dzhdhyc 4bzj7vj 4blo40o w8mnbhb 4u95vb0 4ss7bwu ei4t6rs hkd1355 a2arope e1p5nv5 120jgylq 3fqn7f4 3hoq4y9 93gq0uj ve0imbs \
      4bl7mpd 4c2xshk k4cnzzi 4tpjq97 4t5fi0w ee13ay7 -2mu5of5 -lf8j0m -9jk3lf -11cbd22 -4zu15dh 96u0qe 11emo1g e3h26l -788haah 13beczi 10le2rc \
      -bvrijb -o988da xy1w7r -91x879 sacwbh 1qqo1jb 1cxremf cohh4p lxpxqd 9w243g 1bzsx44 dy4yve9 e0aesnz mutec7 6o5ikkb mycapd nifiz5q nd6t9ai 2gr7giw \
      b4tk05j 1612d1l 16aht20 52wl5j 3n1lg0 4nn0e6 1drpyx 19m6dd 1ro2id 25dibln 12qcseyx 13d5ymyr 11cgcvp j00ca7b 11yg54w yjbc6q6 y8p5v8b 9p1qrmk \
      f2igurf 48azinu 49m7f0j 4t0ryg 604w0l 7jxfav 1kkfu9 2gwk6j 1z64cb lljsg5b wytxm1j z4lej14 7xskgp9 cwt5x6n 8giow7a z4qzap9 z3b8hu8 2uzv5j hjatrjr \
      1fes86 1fgw18 2v0l44 txa1buy typs8gw 1felmk eya85vq 1fh2ir tygii2g 10plm4zh qykmhgn bqut6ri akjyrs8 8mjifiy fb4qqh 2ic7dg fw4sy4 150x13 16l746 \
      77tl4o r45rrfl mt4raop l2sxynw 8pl3qtr 6rrf4us 81s7aft 9v9754 bhuqo4 cerbd0 3cx5hs 482e8a 3mj9j3 v6m8vo zrnxkl 111xzsw aq2qao cqr33f b3y9cn \
      el2wplw htnfi0p l01z253 4v82ftr 70avmm5 5qgrtsr bfk3q0 bls2y7 69lyq5 27u0mf 3h8nlv zhvaz0 3hmllp 1vqf8g 435x78 4m6uua1 22pkef 22o6z4 3itb56t \
      2hu8m3 2qhofu 10852o7 2xdx8w 32knm0 6e0awf 6m0doe 4vukcc 240gae 351zr3 3j70nl 3x4kaw 36oo8x 24nmpz 45nnu0 39ppi6 5irhou 1bobfgb 2p6b5x3 16txwh3 \
      5vypff 1zzf4rl 6z28s8 28ylel d28epo 5lalziz b2j897 3v0orq ox8sga 8oatxrv 46d9l6 2xgowo 3igdiga 8nzeesx 50fq9g1 5jx58jr 4cqbrzk 7keoppw 4fcsxxb \
      2ybu760 2z4zqtn 8vhu5dv 52ko49t 32wm6xl 32g23ey 947vqr2 3ddji1y 3d4wrr9 50evnv2 6ekyf7z 4cq6ova 5aj6to8 9t7aygu 2yap373 2z6b8yg 4owviww 9c865fo \
      32v6s43 32htc2i 5q80j03 3dauhi5 3d6y3dv 6yw8kba -dhsla6 3iu9db 5js8zz a724ol -10x9vmn 8pfjnz v6uncm 6vteig -1rnyk4v 5v37mz w9jmp8 -5wh6p7 1o7zl8 \
      x71dvc 1mnwhe ku9wv 8byjg8s 8c7nvaj aem8u 45wcenz aexn0 44b89pi 5x25e1d 4jmtl82 1o6samk 1uemv6p 1a84sjw 5y8fbc3 5ps4vhz 1myiucw 2k1hfvb pbwcbr \
      qdcrqa 1fi5qw 17qqmt z4j5q ha3vb bs9xd dvk42 1j68fpu 9xmxf7b afi5tsu p13mb9 4qctm7w qa4b3p 94qmu7v 9f45c6m 3d2pvbx 3xb0oeg 1g1k486 1eg8iey \
      1mjci1 1nq730 26pmk9 hqzrf nv7tc ne3ee 7l1004f a3kgmfy atns0oa 2oq331q 3u1klme 2vnzevq atp6swu at9lnrt raq70 5ejvlf3 dmm2l dn5pt rb4qv 6lwthjf \
      6mcets2 dmc5u 3avhk4k dn8ar 6mcetrz 6m3ae32 kuhk6 3aypv7d ael7c aezk2 6yu5bvm 3lvws9p 7mdzf4c 1dqdbpm 1iegtaz 2x27c71 52blgr 582wsd 5ojmau \
      1nn4lq 1uwu4l 1sv2yf bw95bh cjln7q cywhkb 3zlr1y 4ckavt 44gwvw 4idacsv 6i4f5mb 7jlzv71 1kwcya8 2n6huqh 1u0chxm 1tyv7l 1ruy7a 2gw1nd lt7dh 1hej5l \
      790igr 1bvgav f7xqw 10hk85 bs6y2x n4gf6 k1zcd 133vefy nvwje pdbll 524w8t jkco3 sw5yu 1ujzx6 1tva2v pa6sd d3uo2 iltg2 vzyom 14angk uiia5 g7ehx \
      13wxxc pirxc yjo3i 26jhf1 bchx7o 1j4m65 ih7ot 1dfk5c t1p6t d0grx 1a9fxg xb0pxg 1qmhyr hkvfb z71rl 18r3bwq jcd32 erjs7 19hw5gs 1fe8o02o fhowvvy \
      gjf10yk cn51it8 l2a9o9j 7gq3bhx 3ho8dje 3hrn9m4 vl47oy9 h8qrfkl w8e5768 etojcaf 7dcw6t4 3lproit 3nlixtx fhgd5kp j5xcxto cn5h30m has9rvt 13ad3svk \
      3hgo9pq 3i2pezl bvdtjrt h8ravj9 xhs53av etl7yaq mf7xtiy 3lj8p4a 3nx78ts cp86drm -40ydipa -x85ssx -lwi8fq -564dqf -4fwmw42 2vtxur zlitbt 8nl36z \
      -3bf5fj1 -4061grj -39abatb -1gh4rms figbyy zj0tnd -hc0tjw jazeigx k336cun c7ljidb 7iio4qc 4r40azy 4kgkz9x c7mnd3i h69llox gsul5ds 4jgwdgj \
      68wjsqd 4fx6vhs egrgae4 h80wa9g 9d703iq 62gp9ep 3xgelw8 3at53gi 90x1lc 3t16j6 98y78k 1k0g9d 1learz 3s3e5g 748oamu 14tr0jw4 15cc5wrj 395z7bs \
      iwji3in 3anbker 18bq98eh 10w3a9ga myhvp1f fp3b71n 84oo8qc 9ro16nt myj95so 118uiqns tqqontb 9i93t7t cbdh580 7lb331e 8icpnnz fkdjss8 a8ys66x \
      3uxf16a 4nbm7py 2jh27sd a8tm6q6 n733usd re7e9pu 3wmq8lr ag1dhv1 4m2w3zr re1w91e 14r7govf jtxc4c9 coshsuc 96q7nbd 669p6vo 1172thq6 10toit7r \
      h3vo0py f1408yb 6wvefv2 6zdxyq2 8ivs3fh 3p6gswh 9a1hpsm 1gsp7di 1lgwqbf 3ofc90u 68n16ir ap4cp6k bhbn61i 2ck7n9v 4bl5waf 2ir52qt 6ic0i2 6p3wbu \
      7n0aup 1oqp0v 2amgnr s8svhm 26d1wz 1zhht3 28wra6 26kr10 2s3bck 2wcizk vhsg5h 1m9mn6 1o39fg 5lvjk1f 29nacf 1zho3c 2s1fme 33v4wl jadb81 24tyma \
      1qgfyh 23d0lg 2km5b1 26n7ns6 2904j7 2n717k 1ma34r 2ihpd4 33rqf9a 9gxsug 246kfsj 3sbml8c 55co73q 4gzdwt 1fudtj 52uy89 6drzwtr 360spbq mvwcwk \
      57rl0d w57rx2 2lbr5h 2k1c5y 150gtl0 yw9qedg blx3ew9 c7qr9vt 9uzttch g25b07l 6bno82g 34er7ng 34azc66 ptrg2ay fqjjmye gfs1np2 9ma1u2o 8r0wrha \
      3hsjorv 3id6e2m blm52pk dm5rs5d 9v172am dl8vxv5 qrfuezs 345nvbv 34ld5hz 721lwdt fqjum5q qhtxvd1 9max1gx hntq42e 3hh6fn6 3ip3nw0 943mmx5 -2oqc368 \
      -75mss1 t8vem -az3y8k -30jv2i5 8yfcx5 12eh0tg ckgw6h -2ea6bqd -303kveo -1ahtybi -1dyg6q1 6opm5r 112bawm -dpyeto evd8t3f fb8dntj alvrh8u 5kypg36 \
      3zckq2b 3v81tsn alyr8t3 b3s9t2f bopzdx0 3izpf0e 3vvkqk5 3pn4edz bonku8o ejb9p86 c9gb1o9 4ew5tud 4mqz79s 3q1djyk evqaw3 674mqz fvupoj 2htuo1 \
      2nvwe0 6e7zog 4fofx6z s27h7ib rreeom7 22cz00k cxens1k 21kbzt5 vayrumb rnlfo0z 7618cbn d3b7qfl 2zwvi78 3e5hoec 76l3po5 789mvia 8kd3hg 3jlspi4 \
      4863ki 476phn tse8r rpny46h rphxfwb ew0qh dul0wao evxi2 g0tzh9u laq5g2o lhznpgl 5suzj3a 7s8xbor 5uu812o ljwbbig qqjs1a5 7pjqay9 aagggqh 3oim3qc \
      2ytiwpu dssebz g1z62e 3vfn7m 6kh8cq 1udf8t 1l1s68 kz4cc23 lq4zd07 hxcbca8 7iljszh 6f9c2aa 679qyz2 bqc44zj e4jay0r i8v3t3l 3r9q4wx 5udxjb4 \
      4uq3wfw 975eie a2q37x dwkz7i 2sk7kl 480hjy 3us46g bj3k0v bex5mx 7k4rzq 24xi1z 34bjgm iuhfg0 35mpdz 2yccpj 3p2hv7 3q15d6 2s54tu 2rq6yl yiafne \
      26mc5l 27s6nw 3kzltp4 2vnr3i 2klzwr 3l8odw 3xbbvd i3wdwv 2txg08 2sxswp 35lpfi 3acrkf e0se9j 2sc0r8 3gwy8j 2d003c 3h1a6h z2ctpn b2jwoi 1gv41r8 \
      1ukvwf5 36lctzu 66as46 1u8k1e 7zsujd 4uneay3 1uinpbl ectq16 98l5o8 15l1r1j 2ul0k0 2ms6jt 13bafpp om4g81y ba50xws 9jlham9 7w0nafk fmzdflc 7p36ycb \
      3bwfulm 3e2pt5p j6zl1lp brgbg7y fd8w06c 3w0zsgi 3r7pwtl dbg4i46 7oksmnn b9xbl3w d5ynpc3 7w3s2no c6xuua6 o52u3y7 3bm7icq 3edjcod 7w2im57 brk4fid \
      qiqc8zl 3vkszy9 3riqmju 9i8ucs1 7ok17cj cikza5u -y0eir2 -3g29rx epwfzs 9t5vq0 -3n2jvm1 o5r3rm 12rl251 c42ivu -1id5e7p -3dgg7l8 -60tspg 11sail5 \
      tn4apf -1af857o -12vfc0k fm7076 21pbiz7 1vk0ifr 7c4okx vqlw41 6q3l92 1ufsqj6 a5pove9 af8jnag u3dtmr 4pyswiq uvlhnv cecfcjt e23lbcy 5sgrs4c \
      5el1g25 2ivpju8 285f803 aldgwg 5vn9tw b7kozg 28zpxr 2dpg90 4afsos 9reakw5 pufqqfb qv91hip 41ddgiq b45bi9h 474fsa1 qv8nsxx lm0fbel f2kftod \
      94xcpb2 54ic2mc 6ddw20q f2ng96g jt5hpuo g8qb6gn 5u9eng9 6akdbb8 4sec5xc 4aq8gsv jejkod1 gu7hxmv 2221wi2 8259nec 1s9n9za gsgf527 h960vad egtx501 \
      5yzlnhz 558uhj2 509focq omx5qqh qnl69gq 63x4e5y bfuy6tu 2u4h45j 2me2d4r 11990lv 268ykd 11w8jld 11p9ag 12cip0 i9b8jx 5cvqp84 6jc9x7e 393kmud \
      2b8nxeb 1ejabzj 15f23wm 3j1ekk 6pnfl4 719gy3 1dcxi9 2qegn9 1fqbgo 5902lex 8dz35ms a7e2z19 1uhogdf 3l8y5uq 28w7x99 no80wb 3lpt15 pis3k7 1m5skk \
      1qpbe5 bfy9zq istqfmy ho24gs7 c5dfujq 6typv9t 4ey11sk 4p4rrow b2k67z b3yb54 7sl8jp 2472n4 3n1njb p366if 386lqp 33ncyc 2b3v93 2gg1v3 1ue174u \
      3afprd 2wkwp9 3jaa2n 3erydv 2wb62bf 2qabob 2jt9km 3ltdib 5s3xdj yahvdp 28w9gp 1xgdjb 5jmaet 4pk6fj hzndau 2n838y 2g1jqa 6ofwkm 7ciw38 smapw0 \
      a3ub2k 16a5ojf 2hqxbqc 6csar4 5qnhej 3orhta lglze9 3dax69f 1vtodnm b4ggvq 3log8l 1wgiftq za8hcq 3bezod 1iv7muw 90w9jwd 5pzxd3p 5f0r18g 4ef3b69 \
      9ejrsu1 50nmawb 2sleaig 2tlxeeo 8ycg18y 6k66do0 75bw5w7 3380ig3 31le4ze 8jj38rr 54ajcou 5py65ok 74g21m0 4egsvzr 6tic8mr apqfnle 2sgqlxa 2tpqty8 \
      4ekef79 6k8qf5s cq5wwfr 331g3wk 31qci5z 5wzj17c 548y1fc 6w9q6ad -j4r8m 6vk6jr hkznbq adq0vn -1r7rsa1 lriyum zdh5sq fbt4pf -8fmqun -16q8ai5 \
      -9iukf xthgdb 9nyfxf -lynexm -1d3oou iwlaph 1vd08j9 1meb1bw 8swruw r6x0mp 7mql5o 1lq66e3 67e93pq 6e164ub p88va0 2sj7mag pz87xp 8ko7a1x 9a0omyv \
      36j3oyb 3s5prwd 1eiqvc9 1aoqdbb 4jpjqx 3fr5uo 51gxxd 177c93 1bw2vm 1rcpok 5a5lu7g b3wuy4o bi14e92 23qgucm 4kwet0a 26eq02a bi23kiy 94ey2c9 \
      588jtuw 423u634 1uf7fhn 2bqs0g2 58evxpe 5k8ug4d 1y5mtpx 2a8bq7i umae3t st5mir l0i8v dgc1b4r dg55afm ai3ly 6pz1mhn ahy8c cz0ehbv awij93q 73x7zn4 \
      4kc3xyi 2i21byc 2z5cmoj 740mzet 8ittpji 55i67xb 2wyvlui 2423ao9 1rgnwme c8icw5 1dl10d cp1v5y n27a2 nxdlh 5wkk6v 562pui1 62zhex4 3s9twyd 239tu97 \
      1j4jx0r 1aub00z 2mf24hf 4f6lhvl 58fy3v3 y00vis 1vuy1n8 1490ieu 1ybhdbm 707xxz1 7ve6gf5 t9qe1s 39yo5sq wvyw80 4gpfez 4rk6u7 2tdo1r 10zrzk 3pkose \
      a6zde7 2xcbua 1txy01 13gacm 1f62zm inw1j1 1z6nj0 1a0to3 2cef8k 2cbgb2 ndqvc6 15f4d7 146sm2 2j5cqt 60y9ly paek5r 12lou7 ur3jk 38b28f 39uf8f \
      6myka4 199r1p 14a0s0 6eo8gu cr31y9 40f67e 6lyqx6 cknpxx lb9lve 1e6n79 1yn5bk 10tk32 2xqcrj pwddom iaho1p 4g56j8 18okor lkqly3 9hx7aq xf1hi \
      kwffle iibsoen 8q6bd2c 7vslt8i 6bpm6r7 as2q38f 66mmiah 2ztxk2t 31gklr8 dznja0x 8p2vsfz bkf6v35 3fhvb6o 3bug8bk 9j22ife 5s0yaby 8q1csb6 agx28fh \
      6bqto5v 90jqeww hj9qh82 2znqniw 31mxh1m 67u4tvh 8p5rarp jqfry2b 3f7mru5 3c0m0ee 6yc2vzb 5s0ski1 9bvn2mb -j8mwnt -awbrw dl8zlo dsc9g9 -28rhgdk \
      gya7o0 10rtzfz 8t07m8 -ycubce -2dljfpv -94e4yl 100t4bv i3s6ty -prc9n1 -ktlhdb 39dc0q 3r0db98 3q0y1d1 1m707r 1ugazzr 1lrqiu 33p2c4o 8kl6lpd \
      8ay2jzr 1bx916t 3k9i1sx 1afcei0 7flongq 8xjb3h4 4b7f63n 37lhga1 1v1m020 1jsr7oi 9dqgtb 4ywnji 9tq1s8 1xf7ws 20pj6p 3t9apr 7rb7km5 iwt6g6o \
      jlpolpl 365grf7 80f1wpg 3abs6mr jlpivzn fvrx2o0 b9rqoz1 6npuz9o 3tu0shn 4q4bzis b9tdchk fbh4kqg cwjico2 4defbc2 506f4v9 3ol6ff5 3lieg1k dyignxn \
      bqvidby 1pozhwa 5lfvwle 1fx097g bpnb8yf c3vcbic 9zzzi8t 46y6n0g 3kvo0h8 3go9nv9 imktfk4 in8y586 29mnzd 9aw2cx3 14rl4u 14q4dj 2f8bla a612p4 \
      at2b2x 11wm89 4p2ed5 14ahqp 3fx0k6 4sa03f 5x5nrj 15wugv 203gga 1fuvk6 1phfp01 1q1u2b3 2a68miv ijo6pj osc67h ok6tfs 56w5f91 6y71wb3 91vbymx \
      1pacmdw 2yv19k4 27tonqi ekfhzh 2klxrf fweq1l 14txuk 18kf4o 70djq7 f9pa56a ei94d8r alianmh 5him2ht 3t2ygwh 40aby50 6q0vto 6v0k0n 6xr84i 1jy6rf \
      2rir9g esge7e 2f6uos 25968k 1ke28c 1q1ftw 112bvmv 2lqj1y 255fmh 2lcxkx 2ig3rj 2fwvghq 1wngfd 1t0net 2piwkk 4b5n2o q0as9z 1ilu8d 19t90h 3ow5wk \
      3g7w4n g0pzvv 1xlz0i 1rhqn3 4k10hf 55o4ot id9g6m 7a2ccl sdvyhp 1hn6kpa 3ghw0n 3oxub7 21gf8q 9evvto 25l626r 1b2fzhv 8mzeoz 29xhv5 wn8ntu go56a1 \
      1vd1ep 1525bjy 6o33aww 4lp5xig 5680wi4 3y0cwk2 742qlai 4mviep5 2vfklp3 2w2mjw8 6r87j3r 5719ew1 62lvpi8 318lrlz 300wwle 707pfco 4p5tlk6 4low55i \
      629xr0j 3y0ja4p 5ibagmu 82lerru 2ve83gy 2w3pavh 46f0slg 572935m 9mxia12 316mnzm 3029tv3 4vpub3r 4p5fmmh 63ggkm5 6bq4m4 5ffc2o bc0et2 clfmqr \
      -13xzviq go8ls4 vyrkk1 c28w9p cyrek -oxi3pn -4hfzk2 v7dwlo 671bpf -cgzmwv 2o7od0 85ua0 4n6nqq9 4n51lo4 42u9h 2bivx93 42suf 3chluh8 606fq3r \
      5g2kpvx 1cw57yf 27ka1pg 18cfhg9 5rwytpm 6gc94e8 2lagk04 2ijfm7v 14mhkx3 10cqtyr 2rhvfm 25hz60 30zjq8 qynsw tj93a 11x1ii 4k2hfrq 8bcbooz 8iadort \
      1rt2u7s 3b48wcg 1tadpcg 8iau5sp 6sc6z6o 46hrf05 2yqr7f0 1gg1ilh 1tqu1es 46jyqma 4hsvi1f 1pevm6i 1t69dgn ql2l50 oqjigp 4qa40 a9fj7s8 a9dtarm \
      2d4pi 54o5kcg 2d4b8 a1afmdd 89xzmyv 48p22ho 3oktb0q 1k16spy 1vy27yq 48smsc7 49jjzy1 3zs2ah 23ljr07 1z4ylz 1yshkf 44br5g 5u184k 7l5any 1dbyfp \
      2iugxd 1s5m2q 2rvnud1 2fmoo4i 3fqv3ma s4b9uh yu7krp 13pj2ws 2q197ni 3xabw26 4w48tpi xc9jgt 1nw9616 15k5u1n 1pfxk45 6pzc67f 7ig38nq pwp15z \
      361dewo syeuba 1lkmku 1nx2ou 1ta15s j70qg 2chdzv 56euar 1z0syb ykt7z ixmp0 pwvs9 8ardq7 17fpfh p870c 1dohya 1f7jip fu5buq ix1k0 k89a2 1acu5y \
      4by0b6 kjk5ny k1o4h eyl3y 1dsyr0 1nhz5v 4mh4rt nwew0 lucwd 32b44w 8gzvza 19xb8w 3u826z 91y3fp a6kmyu n2oyc rb3p4 ge9jr 12ezhh bkmdg0 bddkla \
      2bcjt4 kpuue 5ul9as 336m18 f5slm b1fbrg bkm12yw 5tte143 703gfpv 55r6vxy 9eyvct7 4mexink 2t4q7in 2tj43vd 8jgv5o3 4t6w7uv b6i59s6 a2mt2i8 3w3gwyx \
      2u122c1 2xn5xk3 5tr0yxo 807i7p3 55qzkqq 6sb6ucp d0e43cl 2t14cxt 2tnnodh 5deknnt 4t5b8xh 6ttm343 7z6m2rl anpogv2 2tylz4u 2xte106 6bq4sdd -topnai \
      -5mk3gr hegkb 9j8nja -1kogcbw 79nljs we5ezr -78x84 -fs3fzu -1ahif3 -10l8cpl -q67vua mn16q5 z9wtui 1rj96f lbqml 7g9tx4m 7g3fnlv ankn1 3pxzngp \
      anbht 5ejilbm 8elgvex 5yeoie5 2aqcu47 2j6hp3n 1mmcfwy 7g4hiae 7s2ofny 1szu9lq 3egqkjz topp1b sf45p4 2oc0td 1tj5js 2m30x0 onxlz o371f zesv1 \
      1nc2sth dn1sssd dt3498x rtdsnn 6h15av4 s5oysk b5dzatl azse4um 7em9rlp 45c5v10 2r72goj 2sllbnh at4ycir ax9bcdn iqpk08 5b0n81t 9774v9 93q6qn \
      1tx1mn0 40f9r9v 41wntyl qq1c4s 1n5ftef qzwzfs 1vbhaos 1trtp1z rgkhw9 rktj79 b8zfsj bii4l9 31mw6p 2gzdwq 1740j4 14cvtu fvb4y jjws4 rsa9eh 9eec4hg \
      9thr1fy d2cbw5 4m7r7z4 dnbmjt 9tfxnxi aap6yh7 3007xaf 4dg65l2 1c43idx 19vgoe9 30bnayc 2cldivr 4c6quga q8y4xw 11uhe5k 1cgogba 552feum 52k9x6u \
      7jqbtmc 1gudy6f 25l8qm9 26nk32u uon8wa pmxvc6 14sr6ui 83lho2 arpmya cw1k7o q5fc9m o8mykl vx780c 7p8i18 9ef7ry a53lfi 5adr2rz 5fs9co1 62yg9w5 \
      1plhylx 1yubvju 1wvy6on 2zuh7pb 5v4ngc4 7347388 13ntrkp 2ltlgg5 1bxazey 220593 291ilr 3j0dib rvvac 1hqgng 8xfw5j 14uot6 u2fv1 1hmuu8 17fp0j \
      1slh5m 4iggo0 b5oy1f zbpnc utc1q tw5cgt ti4js v8kmn 1njbmt 1le4df 3ruvz1 v998q mxmqd ybft8 1lse9g qs52ly 1mw0my 1rjfvd p9v1o 12c6ng 7plefc \
      c6xq4s 65lc72 kuy4dx 1qc7nb2 14pbqi hue3t 1s6aj1 pxki10 byq1at dtce61 4n89j5 21la5g lt5xz kkk9r gt0z12 21hqaq3u 1975kzhq 21mdg67w 1b19w1j9 \
      21osjivq 1d0cigsh 5mpmr9c 5m968wl 24lj1wh8 18ija74d 253irasx 1kxok78b 1zzvje6t 5uqoldn 5qjhpsm 193426ye 1yd3cgzf 1b1am1i6 1n0l6ia9 2lon0luo \
      5jdmav2 5q0pkf3 1qju6uey 18erljxj 1qs50zwl 1la6fkyx 2pfztiy7 5q7rae3 5txwcaz 1gpg07jc -62kpn7x -7vhxvkf -7a5kaup -5qrecu1 -b3p9lou 5oj1xob \
      ryf0iz 8apg4c7 -a22izpy -5ratqmj -8fcwwyz -ddx6ssn 9gkymap qpbe20 6v6ijgp 3k8p4q 1fj85kws 1fy05llo 1rszu3 pueiqx1 1sbail 25epuxki 2hwndl34 \
      1d86avbt w50v3xx kfskb54 hlicoyi 1ip7jmh2 1qmrxmr8 pj7rl0h nzaszqq b6zeomk 9ry1ubw 6d8jel 4d3cz8 6n7yjl 1lkfvr 1o2p9b 2fnwko n8a2fp9 2qu0fb62 \
      2qtcb8qp ae75u81 187r8iv6 ae4mjl9 2ai5pvc7 2qsoq0lj 1z64n5pe waa1mp9 rulxm5z n99qjc0 21yutzjo 26hnykj4 oemr980 wtqrbq2 atxcfdn a7gjiec p8dkfhd \
      18rjyicy yu0iyzv arw9alo evhnwji 8du586q 1xljf0bj 2k6qw58z 1ix9bkgp tluhbgk nd499bm hn0jqej 1kj936mw 1iwys23c x72kh rum1tx7 gcpww gu2ro tqphy \
      xrkw7a4 xrsw5ks ev4fx gvn0hvj ev7yo 48h2wk 53z9qn 30y196 1qzctr 190287 11amy0 ez5wuik jqvwo1c l0sxskf 5azk1fo 7g2y8wf 5nbnubz 1jlxsu9m 1hw6h23o \
      vmpho71 l8gshfg c2twblq cgo6qb3 jrb4zwv en7377p ofvdvio 4x0svg5 62yzu7p 87fyt2w ayuf4hp bendhkx d1ywnix 3j4hglj 47b81s8 41hkx6x zmiza16 xrhvo15 \
      xnv66yy bo7bcgw b11vbf4 bmy4n2g papdiw7 54q3jzr ourr9rp 2cj1qkn 2b1t1dw bdfx67r 1683bxwh 1497a2qy pjm84wp fqgmxi1 9ip0zmy 9zgijvz 2h6h2d 2gycgr \
      17n0528 1xajk7 1xwbsj qukg9qr 1j7cu0 1mhdct 7fwjs2 7dwdzl 1ife84 1g853g txmdshk 2b1tsk 2od0h6 8zb9c7 2ndbla 41qjvg 3qptfk 1v144m 3pdcpw 2r1390 \
      3u4tj8 3e0pxu 2hejtu 3g26tx 200y3p 7ird28 2ba5pn 3j6j5c c8bkx1v 7crap5h 730es4q 6j7hc19 eude1i3 4l5hmau 40851q 5q3cnk6 78ctnkd 6zryjne 8zr4obr \
      4855h88 hipoj2a ca1xcb ba42xo yp38oi 27rf53iv 1c1zgcyn 2inbp3u6 1ktv4ujw 2hgokzis 19cbu9rj 4m4zmvv 4mtkibs 2tdkp9v6 1fkfgi0x 2p782ynr 1vqu98m0 \
      2ifrjnjo 5eijlo3 5csfumd 1c0ka347 28q6vpck 1ktw5vqh 1yt1bj7f 3sopjhsy 4kb9tyw 4on9hnl 1mtdmwjw 1fk51ynn 23i8f9tw 1vy895fk 3asmzoks 5bz9j3x \
      5ejdds7 1odb3pa3 -72sxwei -8cb7a46 -a4padjb -6gkyzqk -h32kuqj 361cwtn x4gcji 5mn8ija -cjaqefk -7lkxvnt -ai4vxg5 -gxtm8zk ajlso48 v7bq78 75w07cr \
      3lhegi 1sz3v4bz 1t6ul04m 1sl2cp wil5fl6 1ssred 3923etca 34zni4no 1njj0a20 19o80ll2 n8cf79n o2gdf1x 1o9v6m30 1y3fhqz6 18bws9qu o6mattz hsbvz20 \
      fam13d7 8alvmj 49eh3n 8mgi6o 1o2s79 1qgm7n 3dl365 lywyb0g 415254u4 41nlptl1 a7107t7 1vlbgp5m a8bwd3j 3i21lyf0 3iptinfg 22z6ro9u 1cqixhyk szkqnyo \
      su4xuvk 2lkrosqi 2v1g06jh 1gps8fqm 12o6pl1o lsa779l js9656k 1pr9rllp 2jawvty9 1trw5cyi prlkua6 rfxsszm ik8qn5w 1clw5ear 2a0hqybr 1horfj5f \
      lmnvs5b nw1ao4p e5q8nwp 1ihz1t83 1hxaa4dc cabcc r3p9w23 63ys3 66b64 3ffd0 um7hfj un5i7e 1pla4 fahfnu 1pn6k 4ef80o 4ac8gz 20gw6y 1rgy33 t18b8 \
      tsvr0 3hcglnw5 2z04sdyb 2bmyfiqa 16g2ei8g sblw81e x6dz5wv 10ceti95 rgsjqu4 16f6blgc 9eafed1 ayumyo5 eihe7a4 1dci9696 17f2vkm7 1cke7lyo f5ree1b \
      ex4hml2 gygqv5t jsuwzwx qpcjozk ti6z1zj 6yfuxtw ad628c3 7opmc6s khnv9j 9xnnzy lc657g 3xktzm 43fmgd 8g2w6o 2fhhnn 2ehh0q n5cqc9 1u9rl0 1y36v6 \
      lg90t3e 1idpmf 1k3scc 4vt8be 4x98oh 1ws123 1s1d3t x1pae9l 2ej8ou 2udh2g 829zd4 2l52th 3hls02 3n21uk 1x4c1o 3mdqi0 2ba59n 30e7ud 3tpjxj 2rngsv \
      4veibr 24n2lk 7mj7qc 29ge6s 3p4gqb 9p2oo7j ayukarr 93aqsi1 afdxwx4 je6i319 3mdd851 338yv0 6e4j7b2 apy3elq 72bbvgx 9vllmvr 2me76k4 psj9cnu amoeab \
      7k07op 1talms4 3p3fbp87 1rlbegq2 24cnyco4 1jw7ee01 2ulbeq3i 1o7vlv4j 4zff2ko 4xmnp7c 304j69y0 1u0ln80t 3b5r8f3t 1tcr1ou2 29ysuoqs 5t56whm \
      5r0ndbk 1r9am9zo 2bhxkrxg 1jzk6dks 256nck4w 3yulne39 4wwts8s 50871p1 25aocpym 1u3qvumc 33j6ftbj 1tbjyc7z 2nd4yjgi 5q95rrf 5ubuz9y 2nkp0qi8 \
      -9lacv00 -8ygs9k8 -76qzi4n -59ss75x -jqunqiz 6qt5h0u ui1bnn bd4xu98 -epvcswf -dext31c -chelgdz -awclc4a gkburok towsqo 6z4687h 1t4iu7so 2u7tamws \
      21pgh8w8 rm6z2eo v973k2z jwwbs21 1iwiyyjk 2d3efzan 1p7j5j3t n7wtx1l pvx098a gpa1l0g 2b8gjssp 2jwnqz1s umiw3f6 116dsg9h dog4jyj cdzbt78 574ecd \
      39g1r5 5h9d7t 17sk4d 1a5z37 21jyq8 mgy5fg9 47rtk66s 484juuzi ag6rb58 1yqrynbk ah2b96x 3dq84fvo 3q3kc4is 23qxdzer 1d8awfhn umumo29 rt43aud \
      31qs81fb 4c0lbnoi 35dklxvv 195rfman 1anky9rx wtftytr 28c53he8 27yk14ly 3aq4nc 141ubvhm 1n6tda 1ngve6 ddjbj 1pzi6760 1rf352h0 6lzx5 vceoi4m 6rhz0 \
      1qbeztbb 2j8f4sd3 1ic2zm33 rcjxx0w nugc13b gad53at 6ogdrx bjyfnq cmasg0 2i1rzh 4q4sp9 2qclum 1986cf3 191rmje 80lkn mihenh 3zns9 40881 34zm39k5 \
      3fippq7g 2er1mddh 1769ec6f x5c2o11 ubljufc 4b3pna 46bpvj 2efn44 1ni0bz x5ohb y7m7x 1joetrfw 1p3z15b7 29aerzgq h6e8mt4 p2uj00l mulalxn 9ukevl4 \
      8dsk2a0 d8oug8d 2mfuzn7 3iyvcyc 45660i6 ik44j26 i90ltz6 n7hmew9 5n5xu2k 7227r4x 76cpe46 20xtyd1c 1ymdhp1s 29i6kpdg mvxov6x pkoupkc qewvshc \
      arties a719e1 cswiwc 392yat 3v590s 430x22 697tvh 6d4fkr 5ocj0i 1klegh 1x07x0 w82m8hd 1tr1jw 1yf63b 21ms0z 20iqlg 31n2j6 2l58a8 18c96lgk 1on1uc \
      1uvn7e 84iu3rl 33om3s 2htnrh 2j5tu2 2cznag 7ho6ek 231kk8 28xsem 3f8f8u 2mmlli 4zqgl2o 23dm6u 33bze9 2blvll 3wass5 hj7ikdr 3ivjhae b7y5h6n \
      ja0xdrc klnwddc 6ln8wt2 3erpp6 88y73jo hj6otg5 cr6sw3o 56dsi07 bhjpej i3tnqzh eu9gqy 9uixng 1jh9ma4 15tvdx5z eokd4qu fc1qlek crgs986 jn1p4rg \
      6xu4uyo 3d2ntoa 3dl01ro ux9v5xz cb5y1cv t05bf6a kl80sru cpcf43p 3qxmd0m 3rcwrlz eocstla hxmp84g crhh6ni ggok1ip 18114y26 3cvhmse 3dxw5rn e0x0m15 \
      cb084iv gee098q klaizjx 11wkbroc 3qmhica 3rm6dme 9s78nhx -2ju5o2w -y7tizb -jddwqc -funt1a -44vsun3 -6af7gi zddg4m -hbr3xy -3tl5p7w -13mr802 \
      -2r30ict -4h4z95l 8raj2u yueqd2 -be8ton e4hu4e a3mg3at 9yf4mu0 6z5zt1 4x1dm54 6vklvr bujeifz e7fd7fq b5jjprs 4iupxhs 49b5jf0 3jv2ka3 b5jcaxq \
      f1xqxsx bnv6i82 4fm3jwc 4mwe0gx 3fnsh0n cs1qgs 43lpwj de3h8p 1qb8nk 1tar10 5nisgy 49b15r9 1aebf0hy 1a46p0e2 21i3v53 m3z7z4h 21222nt 15ts6m6i \
      14k0qkey qll6f65 fkcm1p8 9wckwqd a7iobeh r2vulf8 qx6geav 105kitt d94z60r hp10al hss0ea 10y59th 15yln1r cvsmv8 gw1q73 5w0ica 56oqlg ewva7jw \
      16hb9sjx 1275rqyp 6mkxoj0 gz431t6 5yj6jnq 14psjv6p 14xinayh kpqekr k9ohmms ab8amq a9a8eg ki3flk ami00e3 au6ki9s 9vxmc5 585pvc7 a32zbe e7bnvq \
      9taudeq 9ypov1n 6wr86j 4uiftt4 70kf0u b9aw3gr akek0dw fkxj1sv 36hp6pk 4egcvax 4otpvr1 b8boh2o 8wo10r7 bh61zo8 35wy1of 38en8iv 42rx13w rrr0cf \
      1k91ib re0yg7 rjfmk r5tom dequhk fnryqp9 ed58iop 8a5g0mh 5vevrgq 33szijs 3dvx76d 8o7ib1 9nhx5ac 9oi8p9c 49yjnh 4ruxp4s 4aemyt 8ijpgi 8xowhj \
      8xzda9 1jq2bq 1xcdul knfz1m 1om6nl 1jzc10 61unb0 61lt38 21xtnv 252cmo 1dg778d 1szvk0 1tam6b 4w3v7ah 1zcb6y 1z5t8t 2pa5p3 2cmaa4 4p5wdp 21d2aa \
      2d0s3g 37svl8 2vhn29 dai59y 2fbyqz 3kjcif 1y1whi 2ko5ln 36oa0o1 munqqb i3gs4t 2fd206j 6xfgdy6 5owrm8 1krwu9 82we32 4z52ho6 1oqg7vz 1jamlbj \
      bah1j6 2tt2y9b 28rrro 26s2c9 nmkdh7 70edduq 57vowzu 56djetl 408af91 6s7rqyz 4fulz3u 31lzwa9 31m953x 54iqpnt 3efp8w8 6zqxxjr 4rb50qw 6bxsodd \
      35tnu5s 35sdbwm 57vouo5 6wdsi5r 408ae93 551gffl 861to2a 31lyc75 31mb4my 4x6ntan 3efoylg 4rn7zab 4rb5caz 7lf1z5a 35tl1vb 35sev5b 4lwxqe7 -biia5x \
      -1g5xm4 4thzdo b70lpl -xyos0k 2maviy rdoetq -4ira0x 1fbkxe 5esdk3 -8ve66a -i66yga -1ga7rr uj59hw 959roa t91l 35yesdz 35ytzgf emfx 1kz3vpv emhw \
      35yox4b 6dgj1eu 7eozf9q 16uzepb 2sau76d 1dtd7qk 55al2ux 5ortx1j 1vrwnsi 2avgq44 ub9jic rfgi5k 36i4z 2cf4g 3dl5h u5qj w0wm 17fr3 2t8xky7 8mde7py \
      8knb8u9 17mn8mo 3ozzy6z 17dx2ij 7h8jwyr 76uc7oc 6c4r2qy 2k5nd6x 2634osd 2980skl 6xjjk3b 7hmn39h 4byylm3 2rnpvt8 1qaf802 1lndfk7 5lzops5 5lxj5ce \
      -5sjgc 2t0r4af -2wao0 -2wbs2 2ph8i8q 6wv0x3f 6f3sofm 160dhut 2rlkx5w 130gsme 6f3uapm 6f3f3jg t8vh 37jm1cq emeb emfa 5z7dowe 2btwckf 6o4bfnq \
      xglm54 11c26jc 2nueaov 6tjps 7q39i 92hzq 28bkv 2ysvj 2maxq 1y4rb5l 1sjs0ej 1xl4esa m5tx8b lzmjgy nw3cbk 1il7shc 2823x4y 2ggyl3i jl5elk vqta38 \
      ln8whf 2a1bla1 2pf50df 44wbe83 oc8940 186d7s5 1178a4v 1v4nq 20ti3 2h2z1 mzbt 1ljyd lr9mb 1cv09 r2o6 131t4 155nx riuq y8ka 8m6ro1 1q8qv 16muk \
      3wfks kwm0 p6eb 1bl12 1ut6a 3pahj rwde iygq lgwd qqil 3wg74 1exx3 5wiw6 z3kp 11346 1or1u 9y7aq6 6zqcg ai7qin i33hfz 14wjn f2p5 tjd6 26bt3o \
      5prr0c 253fi7 4bdxn ltp9vm jdst fa6v 8zauk 60dk31op 2iajkph1 3dc34ist 21k4xklr 2vsajpua 1t2nc44u 6t731sxk 3mgyseeq 36le9r96 2ix6tmv2 3jwakwqj \
      2a2slx8q 3epkeb9u 6138x3e 63ryz18 2hjr6ta4 3c8kxm54 21esal0y 2x94u1z1 1tds8y1b 38bpfskc 3lugryqw 4qn647ts 2j979rw4 4etbfsax 2a1xm4as 3xwzsm10 \
      5z5idkm 67llc0m 6gakx1o0 -ri33kbc -fodd51j -8sovem4 -dcp7pcx -65m0i8t -gdra626 -qwng3ya -fkk7q82 -cfb92zc -cq6e600 -hn9hkvb -dtci8et jpvjosh \
      vh6szr d1uj5we 28qpk3qv 7lzmcgrd 6vqn9j3q 10pwfyai 34nzfapf x79a1qj 3icz2w9i 3xp99po6 1md59tpe 1iupby7i pc3rvl0 mlcu77o 1mbr1f5t 3fdqhq2w \
      320fpc53 oo2uoaz 1aj1oidv lzujfdt 7gtrtw18 7gnhynyv 99bkno 3qb050rr 4miz0p 4mmv0w 2vj5rsh szbakxz sz5msi0 1dbm2vr dsyhphu 1dbcg1v sfwhjsh \
      42tmuaes 49ck9nva cph3hrt 1wik8pmt d9t3byo 2r185sw6 56ptratm 4q774c8y 14k02aqy 1xp5pp0x 10yuh3sa 488mhu7l 4x30oncn 3vwgofzm 1lgd8gdk 1gsqqj65 \
      19e2ow61 3zrc8hjh 4a5w1evd rc5e787 1w4yc2i8 cyggeqb c2z63am 4dt4te 58avtb 66n03b 1g8ww4 21pm1v 1prw8d adhylqr br99vn0 3073twj 4uou1hp 1elsc5o \
      18nm5rq 2l46ky2x 2vf6t4x5 1kuw0shu 120657h7 n7f9l7u kw6cc2n nxp4z8i 3xjzse5 o57vxnl 1t550hp 1tplv54 b40apz4 6toa92mw 793q63k8 434pajch 2q3hqlp8 \
      1mqye19m 1j9z9tob 1icqgid 2z9fr63 3ej61ae kin2q1 1a95md6 nfsotx 3076j5gl 1vfhbfj8 36tkpgvf p4agtmd qnmvfhr 16ruk3b1 67mhh0 6047lu 57kser 4wxgt6 \
      2sga2c 2v2kol d49d3x dow9zb 4idkzc 4nl718 45ltqq 3i8jmn 23aj277x 1s9ngx 1sv5db 8augqg 81b38m 3azp6q 3dity5 4ckhei 5j0155 pwfcxm u51dqw 74gif7 \
      3x1xh1 vjku33 2xk1jw 36yf2v 2g0xst 2tk7l2 vrbm544 270a5i4 pnwu2ib cez4ndm tj9n4km j4uvqgq gidg4z 6xct3sz iv0wrh6 hrb10oh 6u08p7r 413lbxl d1b4pc \
      6pr1en 1mr4nlgt 133lkgr 603mz74o 2jhqhj4f 3ah8r138 23bc3nk0 2zubbbel 1ui4z59q 6xgm2l86 3nu4oex1 37gd2f42 2is81977 3htcpy6a 2cmqy2f6 3navgmhx \
      5ysdgir 61erv8s 2ioi4r0h 3btyo4wt 2393eb3i 31ptxb0s 1uusuzjg 3ch2ups1 3n2dg5w5 4qftkvrc 2izrvlm0 46zsdiee 2ct4o6ci 46wwypi8 5wnqhei 656dxe1 \
      6el3sysr -r9zbp7q -f6rfe0p -8m22sjb -e3yuukg -694tai4 -gy1ko2f -rhlst2t -ffqxvbs -cj6uy6j -bxrsi6h -gs5fb6c -em1xhew k26af3m v8yofa fdrtt9v \
      4p734z 6qgizw84 6rye55b3 2cbcz8 3dkii865 2cu3bj 3ahswafd 3rbh628h 1n6b6rln 1f8am64c pl0zjio meijzpx 1mv1x2jc 3m8rn7go 39ikyo7r p03v8je 1dx0octo \
      mk5d80c 7m5mw3i7 7m6u56s8 gchgos 3sz19bb3 860m0i 85zbmu 4rk8w27 ufq2v2g u1mwinq 2813bxt e0k76ze 2701rja tiiorez 42j4v51d 48t0q6k0 d5fxi8w \
      1w366nk0 dppri85 2q19z1q5 4tunejbq 49obkghe 141s9u87 1qs2l7vr zegogi9 3tav4ozo 5b8rcbd9 4dvgribg 1hzd4q03 1q2jkja0 18k9w9ry 5kilj1rc 5j0jfpzk \
      50uppo 2ruh7rz0 2i1zmo 2iqg8v 55mj1w 5f5sfj 7iapc8 1jn2l1 290r62 252907 4zoqbb jmmf41 l5invw 251xbg 92jz2k 2b1fa3 m4cdmfc 40d3974 mctwy11 \
      1tuzzhx 1uk9oei a76dut7 6xcj7cwr 7khxjih2 4yy6441t 2oyg1m0e 1xkzb43r 1ro66041 2jltrjz 4xri6px 5s4v3co y3pbgp 25hf04l 13xgg8y 33a8ngyg 1qy0oyfv \
      3agaitel nxlcbvu ph38wav 191drl9x 25q50676 2l4nb4t0 2pnpi8ho qyhelbg xvcxqux s9omze0 6jyoj4 6cq0yf 4zi9w7 4p8gjh 2s5r56 2uohp1 c9e01z ctren0 \
      4s9yp1 4yc467 3ystij 3d97q1 27fwygnu 1sad8t 1t5pj4 86zr92 81nx3r 3a73jf 3cptmp 4ak4tl 5dbwlj t2h3sq 110boyb 7961lm 3xo8ci lqgxeu 2whrd0 38g8wp \
      2h5smv 2v84i8 wdzdc6a 2v79g8v ndhziym c3aij3s viyfd57 kbz2n8s g47kz7 6a6i0t4 hsvnazx gouwvgm 76e7d1b 4vghf6g da6efo 6ng9mc 1nqt6yqq 13js1kc \
      c5lxyj1 6bc4yra 6df3hmu 3woffw9 6k8z0mk 53btt7n 74ijk8x 4wxycey 667jffl 4lw08qp 6kmnvxu 3wem7o8 5m6frrb 2x0zwy2 2whsgoj 6b9cc2h 8r34z3x 3wm8fv3 \
      4yz28ws 53d328i 7jxrkg6 4wygq4g 7k8329h 4lzalnp 91dhxeo 3wew99d 6u42c53 2wv8r96 2wne4qi 5i9sqt1 -11p01qw -dcjoh0 7cwjag eexyxc 6oy3cb -8uldr7 \
      -7q5acr 5w6lh3 3slkc5 -h1oqws -8vzqpj -aagvki -ca2ph z0493m 11qgr0 4m6yts4 5ir3fah 420q9jp 1sn7v7m 1ksqb9v 1bhrodm 41whm80 9qaoztg 9td7hn3 \
      1o5qa7k 41p9kk9 1oopjgr 68dbpsu 6580llk 1jwh0gl 2qz4euh onr6jj p0dvto 1ksfvt8 273wk39 1095xuy q3gwns gnr5w6 byjrqs 5xysope 7k50wao 57oyngm \
      2ef2ffw 23t20zj 1nlosne 57ngstu 87m6tgh 8hrd7q7 1yazst1 36k07qn 20pud0c 6r0t4zb bxt9d3f b5zbzhv 2p6lh3k 4gqzzad 2iw1z1b 98cxje2 9q8mjhd 8rmwvsu \
      38m01kn 32qs039 2x38ts5 8t2eq15 a1avukn 1y5ipu1 491l8yl xv1b65 tpsaca d29p1r ekxcbc 2oif25 6a4bcv 1aelu4 15knoz 5th8uax 6978ifb 4ga8cku 27ag7zn \
      1oo3mw4 1kfmegb 8z5767 24i9qp 85jprv znxv5 wecer 3sua8p 8yw26mh 6jr9s7p 7l3btyu 2jiuky6 25ep4sw 2y0mk91 41uyr81 2t2o7td 4gsj2hh 105p4v2 13uyii3 \
      1liscuy 30yu0o 33eiu9 4vmp2i 4uxfvy 2u80yy 2we52b 3n33fn 3u3ttr 21d1bz 1xlsbq 1q2r2j 27rh0z bieo1w 26392r 1q05o2 5n6qo1 64px09 3vcelv 2nzngt \
      2ormwb 4aeu01 3bzvcz 2j9evy 1dlu1r 1f2yoc 4jc32j 2x33sv 3t2bjc 1dntis 1na4kp z91o01 5259ii ios9uk 3xdouo 9sevk5 3sgzuo 1dyf60 32x47y a5c429 \
      g0mgyb 5hwy9y 4of9di 3bsa3k 1h7xwi 406lvt 8m1c1l d1c4u7o 6fu5qwb 6l1w7mm 4dtcmuu 6mt5q0e 4nqeild 8jckdii 5pa9j6s 5jbiycl 4iy8n7s 7d8l6h3 435i45z \
      5pan5nu 2yh2bwb 2y3hgfl 6fqcphq 8d3dbis 4dsscnk 66bfj8o 4nqsq4s 6xsabcr 5p9kr47 7x45dld 4j380nw 9v7n2zj 435acmu 787hwn6 2ybbdpe 2y9jprq 5wp55qm \
      -18j6wty -5xonel 8wnulh 395076 3ozz7n -4sz8z3 -huuy3t 9ig32f cn75r3 -l9xdci -fdcqrj -auikq2 -1t42f z4ya82 -10ihx4 5edksy1 671vv5w 4c4tns8 \
      23la1el 1opvhrg 1gwv25f 4c23pmn 8r27uty 8p91x01 1qon8we 3htp5ih 1qbohza 5y8ucjw 7rjfskh 574q7bq 2fye03c 24tnr91 1mvnvil 732mhj6 8thbim8 3y5wp1c \
      35aypxb 1r5ecj7 1eqicsg ne0g9i 1uoi08o 1i8qz5f at21f8 p2a1en 8shks8 1hci0ck 76juy15 7c8bzjo nxv9e1 3akvk5w ogsv1b 8edot7h dqi8d53 cdoblwm \
      3cc7mvj 4xd7jpq 30gf5gr 94c6d3o a34taku 8u9kbd6 3a2wsi6 36gi53h 2vhodql 8vlpjyk aodxqzz 2rnnygc 48v7taa 1bnzp5e 13ms3r2 9w0r7p be55ho 2o6rn1 \
      4pbrw6 19qxci 13plkr 7ffne23 871uibj 6l1afah 2qoxqat 2fh2vrv 27abthl 65gt5or 4lxtu0a 7k2gj2a 1jq5e9m 1wgiqik 2jd7ez3 8ub3hg 39yxvl 9jg6hm 1c5q6t \
      1fynwg 3w7fbm bgxgqa 1zbykh c65fig vxkv3 xvsls 5g5698 43zr5pi 5ai58xw 3w772t8 1mw9387 1jslmhy 17cdrth zfefdm v5rxom 15y7ujy a65lhc c1khs3 doy1jn \
      3xdwld 3upgqj 3euonw 3cyco7 2qv02a 2r6yju 5gkgpq 5rtwfh 1uzf3t 1rbmk7 1rs9zn 274pvd cjnvw3 20ozjr 1ngfth 60b92c 5ukp9n 32gx6b 29r36f 36w83z \
      5vwjwu 3uglpb 2ngboj 1csgtv 1fulih 5nkp7o 2vxcje 3cw9by 1ej9zt 1uqc3v 128g09v 48t321 kzyv0u 67hq20 dk5w7f 48tqzj 1iww5p 3e0626 aev8fs k97rtj \
      64doe0 6iq0mj 3rt8hw 1kbcok 622uoo aqgdpi e5whdj6 7x8gx24 66kadcp 4033o3u 6zxvxdv 5cihsyz 7srxym9 571v6an 6mg0zo8 4ve0jru 6ztfh78 4e0nwa4 \
      64j42eh 2vwd33j 2u5bpxf 7x603l7 amtvwbs 401hhbi 55geo1y 5ck2i48 8cv1e6w 572dud1 8a6y8jf 4vgp0fh 90p5ay0 4e2cxm9 8kw1ukk 2vpq9ud 2ua3whe 4y8zdh1 \
      -16bita7 -khkgwd 9dch6g dw96nh 7vwdu0 -dxv69s -e6rk9r 646b03 zdcpz -dtvm0b -9ybwq3 -lveb99 -4kq11p z0zdbi 6ndz0c b0qofj 19irdca 17g16y0 50mh4v \
      js22gx 4sdypr 171hfj3 aq949dg azm3o31 k5iz09 558ou35 kn3yal 6minv7p 6lrqv0k 1dlnlem 2zua8ci mfcihx mhvwqt 1eeuk9l 270btna 17ad497 n28hr0 jswhg0 \
      cmvg9n 79tyqdv 8vexyck 5jq1ma3 2z3712i 29opjxu 1uykkyq 5jp68ta 9384kme 9a1v0g8 23wcaz3 3iyl8kh 25hc6xg 74oy0wh bpinuqy akw0uqn 2u5v347 47lc4qq \
      2kbd5tk 8zy14jl c69st9c bf8fair 3czneku 49lavlx 35ixrwa ezugbya ezzrblu kroag 7htd36b adosl adl4f bau8vc iivjm2 nihlxz 3xak0z 85zb2n 4zcjiy \
      76s6rm 24u3b8 6e0bme z5izl v8tak 2x8d9m b7h6gaf 84ujmuw ags4yao 323vyef 2utmdm9 3xnz3j1 4uavdhj 2y5edrg 57g62id 13jjk92 16ix150 1xttiuq 4ud2vra \
      6oo3wma 6xgux0h 1r5fs95 2icp1bw 1tgjwje 3edgcp 3hahql 4spddh 4tsvw2 2lwk8e 2ml4kk 3i6ryj 3r6m3i 2ahh4u 26mec4 1jmxg8 1zdgs1 9vt69g 2l98nd 1x9zdv \
      6kpzt8 8ld3nd 3w2mh0 2geqee 2duw78 3w5djt 492pno 38v2lg 1fyq3k 1bo7ud 3n9882 375pqd 5lnytq 1krw28 1qxlje 1cr6lzw 60nlf3 eulx8e 4bczb4 iz1f7z \
      7t7slx 1eyygx 2x570l bvexp9 mrmr2z 70otuz 6hxdws 4gefp1 1l92pb 47829d b0sydc gzq2h7l 8vof7x2 6vkhytv 4w37277 7irvzpq 51s8ddp aaseb5n 6lb9fut \
      6corw8j 54ils93 8hjaaf3 50ps8u8 6i63mba 2xwe3o8 2w8y83w 8vkon0w b1wybpz 4w3fv1r 72937tr 51suvoz 831wift 6lak2c9 9iubaux 54n11jl akfzh97 50reqx7 \
      ac40q8w 2xpfuer 2we8qfz 5dbf7kx -1md65fw -ee3962 99aml7 -rjld8 4mcaor -bd9isa -wmwl5k 9osbha 8dcfaw -k14qm7 -kqt9h9 -t4ndar -5i0ts3 z8k7kg \
      4se63t cc2ah0 1awe5fx 18ix8ag 5kpt57 k4isar 5ak0uw 184qol0 a7t0wbz ag8xn1u kldu8t 4vkq9sl l2eff6 6bsabzg 938ywjj 65r5kaz 2nyni1y 2lf6f2v 1t0zbji \
      8sd1s2n bbe0yy9 50plp3e 3yhvdpy 29e9gi5 1r7iw23 s7leb6 1ti1eka 1dlqc9q cw61h2 mo5gpg 9rifms 1crkivp 8pahhz1 8szb9pv mhz5gv 428w9oc mrik5k \
      9qzue5m ejmpnfm cltqm1m 3ucmc4j 4yvs52b 3bwnoq4 92m0dwc e603rz7 d9qo8e6 3iqejp3 55dindi 3apskcf i8gb4wt i8lqfs1 k2qtr 944hs0x a19dr a16eb clzold \
      jxe0r0 pshcdj 4b3li1 8t7bbl 5kqko9 8pgtbwv 6kvn8u3 b8716bo 25sfuai 2sazgan 3oqhqsu a0xhm4 3dk62m b1vikq 1du4pk 1ixs2q 4j4bie 90szgw 20e9yt \
      9p0j8s vifk6 xuzkx 47wyeq 5d8209j 6z24k0b 5puz6ev 22m5b8z 27htihz 1p6k0cq wlfd8h qb0rzw 112xcwu 8xlq36 a5v6d9 clc0rz 72dj1df 9klfhvm afsbc8g \
      2hxcyje 3ouikdf 2q2e3bf 4v3ts3 4pm2fe 399tfm 386mnk 2i4qxd 2gbk7r 58mmaa 5rbupp 2346px 1zjfm7 1jqx2q 1w1pe7 aymxl5 2bkbfy 1ta6vo 71e6ji 8c9c3u \
      34dqau 237f3f 2opxtb 4xs71m 5fp5ik 3mq6fp 1fvd2b 1cboca 48lj2n 34bmh0 4tybf3 1n8cmv 217xcy 1sj8ag0 564985 hs0g2f 7y2p38 uyuoo7 c38zfh 1m2ru9 \
      399p7h ekocy9 z18cwr 9hvfqa c2dujk 54blza 1qbv28 7pkyye dsmc6t 193vmvo2 mmp2tlp ovye2d6 e1wd3pe z5v0kye m12v168 vrh9p9c m19fe2i qvff5hz k2hpb9w \
      k6ww1md 3urm4dq 3tp6art 1mn7ff2c np4449m mml6w6w tmcf9us e1w10rv nzizt0c m13qrom 12phj007 m1awtrk 118di99y k2pbst0 1ty3fb0l 3udqd47 3u11dx1 \
      epj5ft3 np06hbp 11dgpd2a -3ze3c3u -2gaxve4 -a05iuo -28v67fk -55fdgi4 -1y6fngy -3h1b206 -2drguv9 -2cq1hme -8e239s9 -isolfy z5u61x ewszfp -65qpd0s \
      -4y4h8g1 p2yk67p ta07c3f bsaerkt b3o94p8 57supxz 4gvzap5 bs1gbri wfjmnhb uz9qu1z 52wfi4k dd1qs2u 4upmivk 12nhk9k8 1504xrot f0vqbh8 gqm8s2h \
      6i8pjzw 64t4uru l18z0zm l3pm517 5fl0q1 ahvw10k 2pln25 2pa93d 5acmie u9nb1vd u793t45 2n1rq6 f2wluwr 2mu917 jst3ai7 13vc9v4a 10ht9ny1 87j68yr \
      f4plr6v 7iideos 14d7poau 27xeso0j 2bxazdpb fsrev2f wuhen8t gl7cmpr 1ww2hqi1 1tl7b4fp d6aqsrs ulnq86u 5uoopvj 65aid8a d7cvjxy u5rtqxj m5s0r0z \
      62sth1g a77fbk4 4grjh4s p2veyz 239ku7 pboxtv zyic7 10b5ld c3kavo r0d7dxy way07h6 hsonmso bbcop54 7geg3jw 68f0f1h rwydwa sx96l5 2gq2qy dm504i \
      179tle 15riht 10oq5iv3 16xr9p05 meeaf11 ffu4nuq 9fdlko7 81yypka 9nyxebv dx4zhdp go1z8kq 3cbyq1l 5ri87hy 4030tqa lawcof 59o3xv nwl1x9 281ora \
      2htpz1 a37105 5e54o8 ftvvix il2mx5 257afe 7e29k1 2in0ro ku2hxqu gwo106z pknljji 5kahqcc 6tucqtr 8eyexss 3b47vzi 34sc9b5 3o1z5e6 10wvhqd 14x7hro \
      177w07y 455iju 3rihyq 2s6aqz 2n5pq1 3ds7an 3larel 43iui4 4ed2uy 1iavvk 1juw8q 2waz3mi 1w1in5 1tgeln 2ojpn2 2oe1fk 475ff8 2razzd 2ff716 35nrn3 \
      9ouh2d dvjwl9 2g3weq 1negxw 3924ip 2ph75h 7nmzok 1u8qrt 1wxf8p 3kehgd 4k4mvw 5v2obm0 7mlrhx 7psspru 3wb1ll5 4gcmf6 6kymbl 3bek87l 3eovizw \
      4n0bnku 5px5d1w 53tdez 2z9vdi 2v3bcl0 apmvche 1n26ynu sm2fus 7q5ytr5 4r4r3uk 5pdyldf 3umkn7e 7ed6j59 58j6azw 72kuwc3 5hxilc1 5qaq8o9 42f73gq \
      5hkqed9 2tc4s3y 2sq4ac6 9szst76 5gwid9g 4r3dqly 6fy5v4x 3um6uqq 5exyt3i 58j29ow 7az6qck 5hzb6ku 8y43514 42hplts 7zouj3k 2t72d5s 2suilx3 50vegp8 \
      5gup769 7qqx2hn -3dzqfb -ul2vn 8pcf8q 42we6w -agd634 441osm -12ag2s -bdr6zb 1uyq7t -hxj0bu -5xedg2 wh11kt 5t92i -p631tj -azbnrb 2j6rg0 6c94wob \
      6b9dce2 19fv4c 358xpnj 198qsj 4302cna 78aldrl 5q9a4x9 1qd3uxz 2fi3q2k 1df10v6 8rhtjp3 7w7eaw3 3r9f798 3e001dt 1gaz5c9 1m2a5r0 3rfvat3 4ar25fp \
      1kuyxb6 1oe5ttz pcqyl2 m6umee 1lm8g2y 4m4ei4g 420gtno pvws1n 1tlmdk1 mr3nlt 41taa8h 9pjvkzs ardo99m 1lqmlcr 49e8yn8 1rzkksd 6lcbdre b1x0vfp \
      aicx1rq 2l69338 44j6hbb 2gldt34 c6accbv br4fdhy 3sp8lda 55st8kv 1ly896z 1o0zx5c 52g3zg2 53hilsm 2n8loq 2itqp7e 1betuu 1b55wb 2o7b1u 68rtl0 \
      7ettuq 10scie 2u17l4 17o4y6 2kqdzc 8d7g4y 9fwuiq 12288h 3vikfh 16yazl 50fenls 6ziatgw 8u9o7fm 1ohlq9f 2yp7tbl 24jmjoo 742whj5 5btfony 7u59xj4 \
      1va8uzk 224suyw 2qywmwt 1xszllq 2eajsri 2mmwk4z o0vf6u wkiuqm qchq61 2ratra6 @1,1 0 1dnevn3 0 0 2ge6f2 2fg7cc 260yq8 22hb2u 33auam 3ah3qc 22fn09 \
      1xz839 11afdz 1gwcv0 7hg56i 1smmyc 16unnx 1x1245 20orrp 2q7rqq 1z2mdm 2481cy 2mtkkg 3kahwv 35w4sy yfule vjpjh 27xbue 2h4beo 3j0csq 103n3d yffkd \
      24hess 2y3vef nxw1e9 3bd126 fb10ai 1x7gdq rubln 21be0r 9zyqp7 8w1tuh 5bxqg0 84qtw3 1zhvzx rdnet 1znvk4 o6o96m 4y2b10 5z9oyd 8h12jn2 5dblxkk \
      6vioz0v 4ehyweu 7x06g3f 5geiwu8 8nnou3j 6dwcoe7 670f4ry 4dydiee 6cwfn76 2vijgma 2tzuiyv cwbudo2 6y4t9q7 5dajz45 7iahxc5 4ehdtlp 6flsfsg 5geze48 \
      8cninaw 6dxvvi5 abfcqew 4e2li65 a9l9f1y 2vbkdb8 2u4x5xa 53yas5f 6y2dwno 9p6o5ru -4bpokk -5efu2i 7dop3m -17g1q8 -da0v41 3k5rby -a7qs1z -g9o25s \
      17icb6 -tqusq2 -ac2wny yxbidw 3drhp0 -1169fvl -iffmg5 r7rfi 8vcbsz6 8v3b7sw dlhrm 4ff42md dl3y3 5gglz58 8xn80c8 6ux3ema 2all432 2vtaxaw 1rer2ek \
      9oesavq 935bk05 5hoz9rc 3mix6w6 2228snv 26vjba6 5hrd09u 7tpsy03 5l8rba9 29ucsw7 2ba91wv 1mgpuae 13qv0j3 2vfoqxs 270uzcl ii24ud 10s9ovy e4v24k \
      25wwikd b1j9sth bezln7l yxwaq7 54baf7l 104gtx6 a8rhrio eewuu6d db7asrn 3vztfuh 51x5yxx 3la57fk gkh7yh3 enbxokf 4afzx5h 6u2kkgm 1rpq1zi 202hngd \
      4at2gx0 4f0vh0v dzjcx0 233hfl9 6s9jm6 6lsd8n ehg4m2 hik7lo ppdn77 4ea0cr 7svvm8 6ga3nt 71xcob2 746fi47 a7zah6z 222yktu 2zcusc9 2yevl96 a4xg2g \
      28son4 b4pd1u yu1oz 128zi8 4src27 67edsqy 6c7w2zm 5a0921a 27gl4wk 1vl02qg 1u5mc9m 555ynpx 6vma4oo 7d4udhn 1tp220f 2m2h0k0 1yccoij 39e3v3 36sjg7 \
      2ytsiq 2w9ggr 3k065w 3qtgbq 326dgz 304mix 1fguka 1oxqbv 9icjkf 2c1vec 1toot2 38awxu 38vkay 3icdbf 2nprkr 2rgzt7 3h7j7a 4lb7kz 4i6ft4 1mbb58 \
      1b7oeq 2p91jz 2oz2n8 5f4dtq 1nki3s 1ppdd3 3ncgm1 4h8l33 qykgko 53lmt8 smb741 58ekjk 1ev0dj 36ydfk gwk479 fzx6hv 7l4w8t e1cas3 43xoam 1g5ypx \
      3oq68s 15jx6fq 88kgat 9kuu3x 5ikwqxrm 2qgaenel 3ajgmm78 2dewzw3k 390l3ql5 2p3b44n5 4pjg1zsj 63lrcal 5tbwdav 4jpucdyw 3kffd94i 2ikkf90h 3gtwkqj7 \
      5b8y7db 56e5r7w 2p9mccn3 3cid1ccp 2dd3qjrr 384nyrq6 2q6c3djz 53cavfdj 5yjdty5 5wptdf7 35irzj55 4rq47n34 2iex8y4f 3p2bo44m 58keoro 5b3yh8c \
      4yv9t6ir -ofnj7go -a021kgb -b2capwj -c8t2cuz -7kckas6 -oiiobdr lvqipkr qujfns vm94f4f -v06qesh -dfat3se -fr5b8bs skr4gzn q97pg3 l3bk5x0 5i0nsy \
      4hf2lmbd 4jtl9nr0 2q8bxl 299mqgac 2rozd6 30kpe0p2 3gi55cre 1kgm14sm 1aori1rb oa17xm4 l67m36z 1khlswl6 3ebgvr13 2zm81zch o4gga0l 19yhxlhi l82tz2s \
      4ifrfmw5 4k2lgd3o c3jn6qj 26pitb3t 5v1jk93 5sxv6y2 2irfxia 4h5ip26n 4jb0cps3 18qdb4c 28hhlxa4 19bvnju 446ys9gq 4crc6rhp 172ov58n 1uqzjx27 \
      jegrfxj icarfp6 b7m56l bnj2wk dqkt2v 3ki17o 4dglrj 47hkcz 1x1phyek 4t7rf62k 4eaarfj5 tuxl37v 1wg7armr raa84fa 2mn435m4 4fgdsjt0 3o1i0vqu \
      132yj7vd 1iiy2rdp wd2qbnh 5c5h0vuy 58v5hfxy 4cik8d 2n7tbsz0 25k3dr 26wokq 42mo3w 5de6gd 71wmd7 1bqtrk 2aocfu 1qon3t 5oklfs 9ph47u bv4wp4 20v3o8 \
      484wmj 2h20e6 dvlemd0 5jk0zak dzhcvt2 2awdanu 2bjlb4v 5t5l5ik 560emu5s 4zj30bh6 4km9ir3k 1qzmoucn 1jqu0yk9 1lra65ll 6615yu 4v1ztk 7s21km 1lee5n \
      20eerc 2jtup1 e5w0q0o 17y3dzlj 1c4ywsuc 5uwhxrq jwsr0gg 6f0jwv5 26deutxp 1o53zmfs 2nt9s8yp k44xhry ola55pc w1mthvg c5p6r6 bzedny fuewq4 3n66id \
      4qxzlb 4tfv1r 3di2kyrt 3rpugb6m 4asjsh97 140ttmlt 1ezly17b 19nc3v72 6nms1c 6c5ofm 4tsxmt 4v4p7g 1csapz 1bi6rk 29zh6vt9 4eguos 2b4qww 4qg9z7 \
      3309gc 2mk1zm 2c3aksnf 15rz34 16gx83 dhzmdt6 4gnf4sm 23umbl 1rdymk 2bxvv6 27wrno 69uegs 83ryfk 3e8eyi 43mv8i xkqaph 1wma28 211q31 1nxoax 227tyu \
      7l23pu a9h1q2 ig4tbb4 huyx9px lupqvbb wpn83xf 7vpc9q 9k64mq wxylu54 s016ja6 7uq3lu1 4asoi2o am34kx 5i22fm 189y98fk 21uxikf"⟩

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

end DiskCovering.N25.B15.PhaseExtra.Wide.Block021
