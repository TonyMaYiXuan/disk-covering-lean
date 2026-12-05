module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block011
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨5901, String.intercalate " " [
  "2s 17vzysy9dpcx 1 7hyt1ijbq270 1 1pvf9pod5mjv 1 xl2bwx3sxcjd l kuakavvy9da8 j es7ndp3ig01x 10 @4,2 2rpe8s958v82 4 c8m16xarbdbx 5v 4ps6h8zo3dlc 2a \
7hw5gzygw9ln m -hjmaj6h7ajw8 bo e6cogmkbkzj 7hw5gzygw9lm 1 1 1bm1edlsvq33 6hmb2wqkskbi 1 3 1 19cfa8asuksf 6l8rx4pvhrz0 1 1 23yjr05zb2z6 4vuhxi2m7f63 1 1 \
2cq8b203ookw 49w3b52spia7 @d,3 5o47bbfllven -5b4oo5xwkzji 1 1 4i0pxxt9wdg1 -269eok1ozfjz 1 1 3mcrhmf5087s k3aajtk00ly 1 3bpe6a4555cf7r \
3d6tldtgqao8yywcfwu8 182gfxgru9oo 1 7hxr62x20xe9 1 1pqtuw3mxp0y 1 xnkax90fl6q3 k kunc5daxd9sd j evqu96q3nec9 10 @4,2 2rnp5x7vjc7x 4 cbatvdjltk7a 5u \
4or3uwerhdmn 29 7huyzndcrf0t m -hjmaj6sm8y7l bm e8nwljlday3 7huyzndcrf0s 1 1 1bfqff4sktre 6hwl9tgynofq 1 3 1 1aid5yhazbbs 6jeg2y7b4x8t 1 1 24f1fm8u9veh \
4uqq8lfq6jye 1 1 2cykjkzoq46d 49aeuj97hgo4 @d,3 5mwuusx8sdk0 -58emdxiwp5f1 1 1 4hhmfbkw7pte -24nv7xv7az2u 1 1 3m3fyjza5t0m kwhfcao2t7v 1 2vnuzvyextyflb \
2oy99wnkl1c76diocq9s 182gfxgt4sd2 1 7hxr62x1tbzz 1 1pqtuw3m0hsh 2 xnkax90xonl5 15 kunc5dazxlit m evqu96qt6wkx 1b @4,2 2rnp5x7v72y8 4 cbatvditn699 6r \
4or3uwf27j1i 2m 7huyzndd954f o -hjmaj6uojsdd dj e8nwljkenn5 7huyzndd954e 1 1 1bhnmrryrsdc 6htgj2tgam9v @3a,g @1n,b 5u1eh09x7ys5dl 5dwijtb562oecr1cpgjk \
17vzyu1absts 1 7hyt1iczbihy 1 1pvf9owoklqv 2 xl2bxc4ra1er 14 kuakay0vyzwq n es7neadgc5p9 1b @4,2 2rpe8ryx6lg3 4 c8m169om9bfo 73 4ps6hi399feq 2r \
7hw5h0d9rt8q p -hjmakwxzc3zq e2 e6cofti0vxw 7hw5h0d9rt8p 1 1 1bnx6mmp0xju 6hj8aa5c4vgf 1 3 1 185jego7n618 6n30lg4po3av 1 1 23i066wxk4pd 4wy7un7kujog 1 1 \
2chvtbnwcpid 4ahr0rq6qcr3 @4x,e 61rdfmt5mxp3189 dgradj9ux6ozvvldrncw 17vzysy9qzw1 1 7hyt1ijbnwed 1 1pvf9pocw73z 2 xl2bwx3y1lkz 14 kuakavvyzknp n \
es7ndp3povu2 1b @4,2 2rpe8s955duz 4 c8m16xaj9t3m 73 4ps6h8zr6ye1 2r 7hw5gzyh1b3o o -hjmaj6hskhwl e2 e6cogmk1om1 7hw5gzyh1b3n 1 1 1bps9cv3iq2o \
6hg6jhzd3vkd 1 3 1 16xmn1cs6ro9 6ox64h86b0am 1 1 231enixbzhpx 4y1w0chovaeg 1 1 2c9j27hmagrr 4b3dzk4oeymb @1n,e qpifh0v03uhcq7 qxikr2jpuddzrr6rjaps \
182gfxgskun6 1 7hxr62x1wl63 1 1pqtuw3meq19 2 xnkax90pxgco 14 kunc5dayu129 m evqu96qi8twc 1b @4,2 2rnp5x7vcc2e 4 cbatvdj5pwtg 6r 4or3uwexm1a8 2m \
7huyzndd1jnf o -hjmaj6tspff4 di e8nwljkti7b 7huyzndd1jne 1 1 1bjk48taf5d1 6hqcugfiufq5 @3a,g @4x,b wmxeod6i49229 uapecgd6ko28qq33z7k 182gfxgse7ek 1 \
7hxr62x1xo84 1 1pqtuw3mjgs6 2 xnkax90ncdy1 14 kunc5daygu8q n evqu96qelh0g 1c @4,2 2rnp5x7ve33s 4 cbatvdj9qto0 71 4or3uwew2vd4 2p 7huyzndcz0hr p \
-hjmaj6ti3b4e dy e8nwljkyge1 7huyzndcz0hq 1 1 1blfw1bhf1rx 6hna7rd2js8k @3a,g @1n,b eh7ymzv317ssgf @4x,1 17ixfmytc2rc 1 7i0x7ncd92ru 1 1q4myxgwe598 2 \
xg30tm7of6us 13 ktkyz4c7le9x m el4y56mnz9te 19 @4,2 2rssskyuafm0 4 c37rmibssf1h 6v 4rvyr2bczh8o 2r 7hyio1i23fq4 o -hjmakw5qw32t du e1omxjmlreb \
7hyio1i23fq3 1 1 1c212dqdvw8l 6gw2o6wb44cb 1 3 1 15olpn9itis5 6qr8isnk6uus 1 1 22kr5b5dst4i 4z5iexh76sk5 1 1 2c161iy5yque 4bp07n6dj764 @d,3 5ql445in7hxa \
-5gloz3ulg4nv 1 1 4j36p1gm0e67 -29gzdkotr8zs 1 1 3mvgqadchgpd igoiafyh76n 1 5c233wocpv354l c4a5qky2mo0waou1la8 17phmy81b3di 1 7hzv21k5ls0c 1 1q00z3rft3tt \
1 xikkiyzknou8 l ktxrwnsre3po j eoocphyg3pbx 10 @4,2 2rr3gcq2tsll 4 c5x0jehrmukr 5w 4qtslkuiq47i 2b 7hxc13nkk0p7 m -hjmafph5vnjb bq e40xdrhwixa \
7hxc13nkk0p6 1 1 1bxqvzp351g7 6h34dn196ur6 @1n,g 5pc9wqz5uk63 -5dv1i97rvz03 1 1 4ijwogzgim22 -27v41w5bartg 1 1 3mm3qrhvfq1p ja0nrgfcgpe 1 883vkxs4kdagkkj \
@3a,1 17ixflw2sjbd 1 7i0x7nim1gc8 1 1q4myy81dega 1 xg30t7lq4wcx l ktkyz28vj40b i el4y4lt51r7u z @4,2 2rsssl8vdjcf 4 c37rn5px5km6 5n 4rvyqt2rkp3s 29 \
7hyio13i2p77 m -hjmaj5vrlctg bd e1omycgxdm5 7hyio13i2p76 1 1 1c5jmsdahafy 6gq9z88u2c9y 1 3 1 132rmu3k9m7b 6uf3zkeaqybv 1 1 21n9z88wcokr 51cm00fecl2t 1 1 \
2bkf6qewl5ne 4cw6g8lvwuny @3a,e cnwkc9lyg5pit f5cp686lac14dd1jzls 17phn20vnfch 1 7hzv20y03xbn 1 1q00z12yxm0u 2 xikkkf4wv2f3 14 ktxrwv8plvmj n \
eoocrk14i7cp 1b @4,2 2rr3gbqfqo7c 4 c5x0h3ruqo5s 74 4qtsmh46f65x 2t 7hxc1538eh90 p -hjmalszi7rgq e8 e40xaxljevo 7hxc1538eh8z 1 1 1c1at0dc9e1h \
6gx9xa58n1yl @1n,g @3a,b 8xaqu0mrv7gqsgr @bh,t 1btgb0j6z6jr 6ha66pfbhhiu @4x,g @bh,d 182gfxgsy54g 1 7hxr62x1uf20 1 1pqtuw3m58je 2 xnkax90v3l6i 14 \
kunc5dazkepa n evqu96qpjjp1 1b @4,2 2rnp5x7v8tzm 4 cbatvdixo33s 72 4or3uwf0od4d 2q 7huyzndd6lyr p -hjmaj6udxo2m e1 e8nwljkjltv 7huyzndd6lyq 1 1 \
1bp5bclo0h1i 6hh83dml8tyi @1n,g @9u,b 3n15ko5ff7zqsh @jo,1 @i1,s 1bqyz93k1n9l 6he8lbaq22ms @4x,g @3a,b @i1,2 @1n,s 1bsry8i7z5lu 6hba4eymnqnk 1 3 1 \
11poyqadw7ck 6w8x35bdfd4x 1 1 216g7r1gpzrt 52g3754nihgg 1 1 2bc1c94cf2tv 4dhqh0m0jhjh @1n,g 185nzs2jaldj 1 7hx8a9knli5o 1 1poj9fao4st0 1 xotdatrq6epl l \
kutpv8xqel77 j exiececcc7r9 10 @4,2 2rmuo8xl2m6w 3 ccn597i0sct6 5t 4o8rpvx7z918 29 7huds0hq7lvc k -hjmaj71yup6i bh e9tbmnsmljo 7huds0hq7lvb 1 1 \
1axbxdkf6d9j 6iqespaampar 1 3 1 1j2xz2vsvas9 64kljskzrlpu 1 1 2817vhwghqkn 4lurub17gmev 1 1 2et1to8f92rs 44g7ps9z37zl @d,3 5lq76j1j2cwx -55oukoingi5p 1 1 \
4gym2jnbrif7 -232hmfobqv36 1 1 3lu5594qlv18 lpm2te3kdrw 1 fa5xwn7zx47lh1 @87,1 188v3b015lx3 1 7hwpfprz3ibh 1 1pm8ql2sqt3u 2 xq2hlgckau1a 15 kv03g7re3aen \
m ez9xkgc71fka 1b @4,2 2rm07qr2mjsl 4 cdzep0zjtx4l 6p 4nqka8m1lw2m 2k 7htsl2iw75ea o -hjmaj74ql1zx dd eaym0gaeb4s 7htsl2iw75e9 1 1 1av1i235e2kn \
6iu3mlhsxue9 @1n,g 5l548udibewd -54c2kj90mvf1 1 1 4gp527oe6aoq -229v0cmrj714 1 1 3lpi064vmpfu m45h9rhc8gq 1 v4uhu13uc982fv @87,1 185nzs2hg53v 1 \
7hx8a9knwdij 1 1poj9fapgdex 2 xotdatr070g6 14 kutpv8xmq9cv m exiecebbq105 1a @4,2 2rmuo8xlk6cr 4 ccn597j524x6 6q 4o8rpvwsqoma 2l 7huds0hpi89m o \
-hjmaj6z0toia df e9tbmnu03f1 7huds0hpi89l 1 1 1azfgk6u41ss 6in0xjt6c8s6 1 3 1 1i2k85k75xn6 66fna5ili1ax 1 1 27l3td5nwoay 4myy18dsqj85 1 1 2ekrgfq6wdvz \
4522b8v1x3ct @3a,e f0gr6hkcpsfktj @3a,1 188v39wqcz58 1 7hwpfpyf0wz4 1 1pm8qlv0o8h8 2 xq2hl0wj95hx 15 kv03g5kvc4z5 n ez9xjulu8xvc 1c @4,2 2rm07r1hk6jf 4 \
cdzepote1z0g 70 4nqk9znekbyf 2n 7htsl23uo0mo o -hjmahghnn2w1 ds eaym19k98de 7htsl23uo0mn 1 1 1ax5epbowuj3 6iqpb3goroxz @1n,g @3a,b 3vh6uh8z4s3upnn @1n,1 \
18c1qm9ys3tw 1 7hw6mfge716y 1 1pjyaddxqrgp 2 xrbnt7ttdztp 15 kv6gw9pytoxk n f11fy8s37kry 1c @4,2 2rl5semxb9cg 4 cfbm7i56e0yv 70 4n8hhy33mt8h 2n \
7ht7etg3k31y p -hjmaj7abgjfj dt ec3rs2ley4k 7ht7etg3k31x 1 1 1asqylywl6re 6ixshaaxldr1 @4x,g 5kk71p7d2iy5 -52zd5kigyodh 1 1 4gfotl1nerga -21h9ug4j5xiu 1 \
1 3lkv1ey650fk mio9ndavdm3 1 ei05k0re7f8zv @jo,1 18f7xtv3sb3c 1 7hvnuejc8hi8 1 1phnws66z5k6 1 xskvy76pt9xd l kvcu7er09eni j f2sxin7ts2x1 11 @4,2 \
2rkbe8jstc5r 3 cgnrtaxwdlot 5s 4mqjb13twod4 26 7hsm998hmxdz j -hjmaj7ch150t b8 ed8synxhtlf 7hsm998hmxdy 1 1 1aqgb0mzjvp4 6j1hcrnxuofl @1n,g 5jzfg1avuuxi \
-51mqbfnyfv4g 1 1 4g69cevsbyo4 -20oq4j2spx6h 1 1 3lg88y83g0aw mx6g17dfokt 1 21jdseirujjtu3 1olesowqd5c4hhg67yf4 18c1qndear7q 1 7hw6mf9x0jyo 1 \
1pjyacljbvqi 2 xrbntnejvccv 14 kv6gwbx0g2fd m f11fyunukzto 1b @4,2 2rl5secg1xvt 4 cfbm6u81ewlr 6o 4n8hi711mvh0 2j 7ht7etv84dto o -hjmaky2mwypm db \
ec3rr97zby6 7ht7etv84dtn 1 1 1auv8r1t33j7 6iudpfzyqm4m @4x,g @3a,b 67q56h9rt2tt7f3 @4x,1 18f7xsrnltpy 1 7hvnuepu00ut 1 1phnwsyoyj4d 1 xskvxriuyi25 l \
kvcu7cjnvnx2 j f2sxi18w8iup 11 @4,2 2rkbe8ubblas 3 cgnrtyvvgjxj 5s 4mqjas7hq3tk 26 7hsm98tbliau j -hjmahgld0llj b9 ed8szhbh8fp 7hsm98tbliat 1 1 \
1askyosswtkj 6iy24ld8w4ac @1n,g @3a,b 3uglyfai341pz9d @1n,1 185nzs2htfk7 1 7hx8a9knu78r 1 1poj9fap6uw5 2 xotdatr5e3an 14 kutpv8xngq4h m exiecebj1ny8 1b \
@4,2 2rmuo8xlgnx7 4 ccn597ix06ie 6q 4o8rpvwvsean 2l 7huds0hpnazk o -hjmaj6zm130w dg e9tbmntq71k 7huds0hpnazj 1 1 1b1i840b7wme 6ijo65ffl83f 1 3 1 \
1h1mpijhy3bg 68alpvuk0y2k 1 1 274y6yp8womg 4o32dq72ge55 1 1 2ecgve8afkub 45nw4ln6s687 @9u,e 1vstnyh5d580g9 @4x,1 188v3c3ej9oq 1 7hwpfpliqunm 1 \
1pm8qkaiykvm 1 xq2hlvtlwqcy l kv03g9y20b7b j ez9xl23z9vq6 10 @4,2 2rm07qgn09iu 4 cdzeod4576kq 5t 4nqkahl9v8dy 27 7htsl2xypw20 m -hjmakxvxtf35 bg \
eaylzmym371 7htsl2xypw1z 1 1 1az8jmhesm3o 6inc3e1gw1uo @1n,g @9u,b 66ntup961es7bor @3a,1 185nzs2idd8p 1 7hx8a9knqxu3 1 1poj9faosl3y 2 xotdatrd6pkw 14 \
kutpv8xokf9z n exiecebu14do 1b @4,2 2rmuo8xlbe9u 4 ccn597ikx8v1 71 4o8rpvx0cytj 2p 7huds0hpux2h p -hjmaj70hu6uz dy e9tbmntbchd 7huds0hpux2g 1 1 \
1b3k88wdceio 6igciaso4wy2 1 3 1 1g047grzdaqf 6a5gvlj7wa3k 1 1 26oqywzaqhqr 4p74w4rm1osy 1 1 2e462dl37ah9 469p5ztmquzo @3a,e 7kno9t5nzlvfrr \
6qdn6rmxglchxxsovtog 188v3b01pjk7 1 7hwpfprz08oc 1 1pm8ql2schsb 1 xq2hlgcs4vid l kv03g7rf7497 j ez9xkgci29wi 10 @4,2 2rm07qr2h9m1 4 cdzep0z7qsdz 5s \
4nqka8m65jpn 27 7htsl2iwes33 m -hjmaj75mcxbn bg eaym0g9zgkh 7htsl2iwes32 1 1 1b1ax1hedk9e 6ijzz9vgzkij @1n,g @3a,b 4i8o3wnsmxzxf 3vlyyfccd0hkexv7pj4 \
18c1ql6lajnn 1 7hw6mfmv1i73 1 1pjyae6ap00t 1 xrbnss9vs1u1 l kv6gw7j19u5n i f11fxmxgedgw z @4,2 2rl5sexe15ii 3 cfbm86130vhi 5i 4n8hhp5m7k3z 23 \
7ht7et0zrtpg j -hjmahgl8e5qq ar ec3rsvxc45t 7ht7et0zrtpf 1 1 1awyr2rbj11h 6ir01fteeuhe @4x,g @9u,b 4zycc3hnznwmr hg8vax1jmk71v8egow 18f7xv57phyq 1 \
7hvnuebr0baz 1 1phnwr8vsojt 2 xskvyphrc546 15 kvcu7hbqtxoo m f2sxjcw9yw09 1b @4,2 2rkbe87ietms 4 cgnrsiyewooh 6o 4mqjbbi8um34 2i 7hsm99q7uqfa o \
-hjmal8oy451t d7 ed8sxpkwu3p 7hsm99q7uqf9 1 1 1auoug9yz19i 6iuo0apg6hyd @1n,g @9u,b 77d0byu3jilzkux @6k,1 18c1qndf7z7x 1 7hw6mf9wv3hz 1 1pjyaclinyb4 2 \
xrbntnewzsca 14 kv6gwbx2anzk m f11fyuod0pto 1b @4,2 2rl5secft40y 4 cfbm6u7h9cx6 6p 4n8hi71964k2 2k 7ht7etv8h4n5 o -hjmaky43tdpu de ec3rr97al0k \
7ht7etv8h4n4 1 1 1az1ht247wnj 6innh2ea87bu @4x,g @3a,b 6zudm8mj223g65 @ws,1 18f7xtvky7li 1 7hvnuej9es0c 1 1phnws5ukrfj 1 xskvy7dj523k k kvcu7erys6m0 j \
f2sxinhdwkix 10 @4,2 2rkbe8jo8njl 3 cgnrtanhccxv 5s 4mqjb17pa6rq 26 7hsm998o8i38 k -hjmaj83rxymj b7 ed8synkpi8a 7hsm998o8i37 1 1 1awryj2rhdvz \
6irazobb9iht @1n,g @3a,b 11pji5l6ec128un @my,1 18idp2yqmy9z 1 7hv53mqmjruz 1 1pfdlsg80wbx 1 xtu60ztt7dwa l kvj7dpd84lxp j f4keb8mzf285 10 @4,2 \
2rjh1840nc00 4 chzviazv9v71 5r 4m8pntzcz7n2 26 7hs14ed0e165 n -hjmal8hu1fdp be eedpkemhqqw 7hs14ed0e164 1 1 1ao5j9ijs1fm 6j5691j346wy @i1,g 5jetazdzy60d \
-50a61s4p9pmf 1 1 4fwumgf02f32 -1zw7ueg0b8p2 1 1 3lblmqme1j2v nbo0i8ytvwp 1 7780biltce6mwkf @4x,1 18lj0eq4pts3 1 7hume4fvl0d9 1 1pd3dg58ikps 2 \
xv3i0lm19kba 15 kvpkf0072hm1 n f6bubd1f42s9 1c @4,2 2rimpe0gtbg8 4 cjbxctage2fg 6x 4lr0htqo1qvs 2k 7hrg07qzt4pw o -hjmakycmvujs dk efihog3y73m \
7hrg07qzt4pv 1 1 1alunc0lfh65 6j8v63umxgjw @1n,g 5iuchurhchtl -4yxoc9e7caa8 1 1 4fngngyxwecw -1z3qzv7vst3q 1 1 3l6z6qt1j6qn nq4z5gthzh8 1 1khx2mespban1wt \
@ws,1 18idp1osw7h7 1 7hv53my7b7x6 1 1pfdltdic7d7 2 xtu60hhvrfda 14 kvj7dmsj056r m f4keaiyp6ew5 1b @4,2 2rjh18ganghu 3 chzvj2w3xju6 6n 4m8pnjod48wk 2i \
7hs14dvb4p3o l -hjmaj7hs8zm0 d2 eedplcuje2x 7hs14dvb4p3n 1 1 1aqaki05hjef 6j1qkjis0gkz @i1,g @3a,b 47s11cyr7nvgl9 @1n,1 18lj0ciz2cqw 1 7hume4syjk95 1 \
1pd3dhqrl8gx 2 xv3hzpv3rqjg 15 kvpkevjxrxcb m f6bua4n2lya8 1c @4,2 2rimpelolm6r 4 cjbxe5ds9u0i 6n 4lr0hc2ua0h1 2h 7hrg06wf9zj1 o -hjmahgoiiiid d6 \
efihq332ekm 7hrg06wf9zj0 1 1 1ao02636oiev 6j5f1aet10v4 @1n,g @3a,b 7mzb4gmhpwnyt5h @6k,1 18onvxie1cc9 1 7hu3pvhegqz7 1 1pat7qtoyd3q 1 xwcvxay0iuup l \
kvvxbbnfovew j f839k5dyv51w 11 @4,2 2rhseq2rndqr 3 cknxd5871o4x 5q 4l9fr934bej0 24 7hquwpkwcxbv k -hjmaj7ebigt4 b3 egn5bhuoyk3 7hquwpkwcxbu 1 1 \
1ajjn7jza3ey 6jck3ykuz32q @4x,g 5ia0w4ykw0io -4xl96j07q1l0 1 1 4fe3f7yn7rm1 -1ybbkqfei2tu 1 1 3l2cwxgajkdw o4lc1t4nlex 1 twcb3lf2d44x9 \
o8kbh5w59c1sldo36kg 18rsbs15i4q1 1 7htl2vn5ci5n 1 1p8j4nrl1qyc 2 xxmbrk3ib6by 15 kw2a2q3os8z3 m f9uo2yeyg8s3 1c @4,2 2rgy580oqsxv 4 clzvjdbbn51x 6l \
4krzegurirs6 2f 7hq9tw6ps24a o -hjmahgbau29e d0 ehrohycmwew 7hq9tw6ps249 1 1 1ah8ivjeo1bn 6jg92lo12q2l @1n,g 5hpudhffvf0y -4w8wk8kq5knf 1 1 4f4qxgwhhcyv \
-1xixkt4swtjk 1 1 3kxqt98mngd4 oj13a7ke9ur 1 4asyy0c0fdlalf @bh,1 18onvym7gkau 1 7hu3pvat37of 1 1pat7q0o2031 2 xwcvxqzu7zf3 15 kvvxbdwb9837 m \
f839krstlx8b 1c @4,2 2rhseps2dgh4 4 cknxch0vc5k6 6m 4l9frhx89tci 2g 7hquwq0b60e1 o -hjmakyjuay8f d3 egn5ao6o807 7hquwq0b60e0 1 1 1alpfoh32ygz \
6j93itzl0b5e @4x,g @3a,b cm7g835lkxdvaxp @4x,1 18rsbueu43iw 1 7htl2v8xiii6 1 1p8j4m0xtbkm 2 xxmbsit83xxs 15 kw2a2uyapfm6 n f9uo4atevjdg 1c @4,2 \
2rgy57dlce9o 4 clzvhx7d1o4t 6w 4krzezrn3fz7 2j 7hq9tx3yawnn p -hjmal833grzs di ehrog6i7wuo 7hq9tx3yawnm 1 1 1ajep0kvy8yv 6jcs167d5x3u @1n,g @3a,b \
1suimcjfipbn96z @87,1 18idp1ovh7xl 1 7hv53my6vvn0 1 1pfdltdggt1v 2 xtu60hiwvmtc 14 kvj7dmso7u3v m f4keaj055vp6 1b @4,2 2rjh18g9yljd 4 chzvj2ujg6wh 6n \
4m8pnjoxzfhq 2h 7hs14dvc4jem o -hjmaj7lw26zr d4 eedplcsm3gy 7hs14dvc4jel 1 1 1asetqh5loz9 6iybzynud390 @i1,g @9u,b yhho641gy8x6c5 @3a,1 18lj0cj0wsdg 1 \
7hume4sy8kzp 1 1pd3dhqq8ya4 1 xv3hzpvueypn l kvpkevk1ifc3 j f6bua4o3veab 11 @4,2 2rimpelo3t5y 3 cjbxe5cnws4p 5r 4lr0hc393n5x 25 7hrg06wfzn67 j \
-hjmahgrfzgy1 b6 efihq31owpc 7hrg06wfzn66 1 1 1aq4owsirj10 6j200fmt9vu3 @1n,g @9u,b 7mlcrr053p48pnj @1n,1 18idp1oxbnor 1 7hv53my6kx5h 1 1pfdltdf4nyw 2 \
xtu60hjne2fh 15 kvj7dmsrxwhd n f4keaj16an5f 1c @4,2 2rjh18g9gua6 4 chzvj2tf3sgx 6z 4m8pnjpcvzn3 2m 7hs14dvcu51x o -hjmaj7otn22z dr eedplcr8llp \
7hs14dvcu51w 1 1 1auib6zfsplm 6iuyj3krnfxs @i1,g @3a,b z0yp8j164icelr @1n,1 18lj0dmpfe54 1 7hume4me5ciz 1 1pd3dgxw121g 2 xv3i05ssgbep 15 kvpkexsdmper n \
f6buaqxcnc0n 1c @4,2 2rimpeb181r9 4 cjbxdh8r8tuq 6x 4lr0hkxzmqsa 2l 7hrg07broj1k p -hjmaj7rd3vyi do efihp9hdt9w 7hrg07broj1j 1 1 1as8js83rooh \
6iym3c4v35vc @1n,g @3a,b csxjznfj7x973 9p0xe2cuwj7x1co19ts 18onvxil8f6n 1 7hu3pvhd9ug0 1 1pat7qtjpi9k 1 xwcvxb0wyl54 l kvvxbbnub42u j f839k5i0p3c3 11 \
@4,2 2rhseq2ppqve 4 cknxd53tk81y 5p 4l9fr94pt8wc 24 7hquwpkz57am m -hjmaj7pqfktx ba egn5bhpbx9x 7hquwpkz57al 1 1 1anufynkmscw 6j5o1pkldb56 @4x,g @9u,b \
ho0gbd21n69chx @jo,1 18rsbs1dmer6 1 7htl2vn40082 1 1p8j4nrf421e 2 xxmbrk6sq4r1 15 kw2a2q45bv4g n f9uo2yjjk03p 1d @4,2 2rgy580mk0x3 4 clzvjd6dvz7b 6w \
4krzegwk1c57 2j 7hq9tw6sxfmi o -hjmahgo5z09b dj ehrohy6l477 7hq9tw6sxfmh 1 1 1alk2vho5oqo 6j9c3sff8y1m @1n,g @9u,b 8jpdw0fdtyindr @1rx,1 18onvzq4xxk1 1 \
7hu3pv471h3l 1 1pat7p7k73sl 2 xwcvy73au0g2 15 kvvxbg5f2fl8 m f839le9ym8t3 1c @4,2 2rhsephc092c 4 cknxbsr2sexi 6m 4l9frqs8nvuk 2g 7hquwqfrjnux o \
-hjmampvswloj d4 egn59ufml9h 7hquwqfrjnuw 1 1 1apyoa8kxic3 6j29odxtf294 @4x,g @3a,b 70ed9jbeno9x8f 7r7xwuooq0z4tvqff28 18rsbt58g0sr 1 7htl2vghx26e 1 \
1p8j4mya2u2r 2 xxmbs0c3yrpo 15 kw2a2sdd9bkt m f9uo3l220d5n 1c @4,2 2rgy57pvtqn4 4 clzvioxrth06 6l 4krzepp9q1db 2f 7hq9twm9hxah o -hjmaj7tqz3os d1 \
ehroh4hgs8h 7hq9twm9hxag 1 1 1anooogjp2f2 6j5xa8xumq9w @1n,g @3a,b 29c03uioiqi0o9 @11p,1 185nzqz9cfxq 1 7hx8a9r2wpti 1 1poj9g2sdbdw 1 xotdaeev1523 l \
kutpv6riqmrk j exiebsp88poy 10 @4,2 2rmuo97ypn7v 3 ccn59vawwpkh 5t 4o8rpmwzozxt 28 7huds02q86xp k -hjmahgdx64rz bc e9tbnh1srum 7huds02q86xo 1 1 \
1b5lh6mw2iok 6id1xsmar90d 1 3 1 1exze29ld8tm 6c08rwdiz57s 1 1 268i3tclrymc 4qb5ksazwymw 1 1 2dvv17llp9mw 46vhfkkcr00r @102,e 7s8adsny0v6th3f @9u,1 \
188v39wpmeaf 1 7hwpfpyf59u0 1 1pm8qlv17bkm 2 xq2hl0w8t3jj 14 kv03g5ktv16l m ez9xjulfjtfg 1b @4,2 2rm07r1hr846 4 cdzepotu65be 6q 4nqk9zn8i4gi 2k \
7htsl23ududr o -hjmahggh9x5f dd eaym19kt146 7htsl23ududq 1 1 1b3cj652p8xd 6igoyjntu1gq @1n,g @102,b k3gjfqwajel99 1xszh7o66i8s7gxlurk 185nztcxmwv7 1 \
7hx8a9d2cays 1 1poj9edgcgs6 1 xotdbbwue7b7 l kutpvbi4n1ay j exied3wqfyzo 11 @4,2 2rmuo8lbohoi 3 ccn58fdqxb1o 5t 4o8rq6k8timl 28 7huds0zg4040 j \
-hjmal933vmv7 be e9tblp8hds0 7huds0zg403z 1 1 1b7lz4w60o4e 6i9sgfniovnb 1 3 1 1dv6si9gmuv8 6duxfe123ngl 1 1 25s7k815og6r 4rf4g0xsdbc7 1 1 2dnjrq1gcy6x \
47h8xh02023x @3a,e 1fth1e8cfjwnuj3 @26o,1 188v3b02g4f0 1 7hwpfpryvvtg 1 1pm8ql2rteox 2 xq2hlgd2kxg8 15 kv03g7rgo81o n ez9xkgcwrec4 1c @4,2 2rm07qr2a81b 4 \
cdzep0yrmm2z 71 4nqka8mc7r78 2o 7htsl2iwoyc1 o -hjmaj76sq32q dw eaym0g9fntm 7htsl2iwoyc0 1 1 1b5de868ue0c 6idf105gqfc1 @1n,g @3a,b 1kpzocwnzd1xcr \
1ch4mybsaio3l6rc6d4w 18c1qma0t71i 1 7hw6mfgdv0yz 1 1pjyaddwa4bn 2 xrbnt7um9de0 14 kv6gw9q2w7k8 m f11fy8t7rrke 1b @4,2 2rl5semwru27 4 cfbm7i3y1tq6 6p \
4n8hhy3k7kei 2j 7ht7etg4c4gf o -hjmaj7dju94s da ec3rs2jwi2j 7ht7etg4c4ge 1 1 1b13h5t64gbd 6ikc04fgyfgp @4x,g @102,b 87ci3kcvp17yb9 @16m,1 18f7xtv73whb 1 \
7hvnuejbostv 1 1phnws64kr7n 2 xskvy781ani3 15 kvcu7er6xxzz m f2sxin9odupm 1b @4,2 2rkbe8jrxgoo 4 cgnrtavvsgho 6o 4mqjb14kvt34 2i 7hsm998iwwqx o \
-hjmaj7hr9tdk d7 ed8synv0q8k 7hsm998iwwqw 1 1 1ayub53psjmk 6inz2ivewydk @1n,g @102,b 23q69ch3gwfef3 @9u,1 18c1qma0mjua 1 7hw6mfgdw49j 1 1pjyaddwewlx 2 \
xrbnt7ujmvsj 14 kv6gw9q2iw1u n f11fy8t430ru 1c @4,2 2rl5semwtlmr 4 cfbm7i422xn1 6z 4n8hhy3ipbe3 2n 7ht7etg49kow p -hjmaj7d99ddj dt ec3rs2k1g9c \
7ht7etg49kov 1 1 1b34pcrt7vnm 6ih1menlyw6f @4x,g @3a,b nl789shol8dfn je1us4ppt2fu2pc2jnk",
  "18f7xtv7h6uv 1 7hvnuejbmm35 1 1phnws64b5m9 2 xskvy786kl0e 14 kvcu7er7oo5b m f2sxin9vs9ss 1b @4,2 2rkbe8jrtx6s 4 cgnrtavnq3xj 6o 4mqjb14nvplt 2i \
7hsm998j20od o -hjmaj7ices1y d7 ed8synuqtv4 7hsm998j20oc 1 1 1b0vwi5p8ld0 6iko8n44koxe @1n,g @3a,b 47xuufn68bgelf @q8,1 @1gg,s 1b9lqb8z3qug 6i6k20pb3eyr 1 \
3 1 1crosfc15ui9 6fpiuo02q5i8 1 1 25bvao2l0b5k 4sj1i6pkjl1s 1 1 2df89qmubcb6 482znu86d5pb @9u,e @1gg,u 1b7dif766rba 6ia66g52z35v @1n,g @1gg,d 188v3c3d23z4 \
1 7hwpfplizkdd 1 1pm8qkak0r2d 1 xq2hlvt10mgo l kv03g9xz23m6 j ez9xl235vmuk 10 @4,2 2rm07qgnecob 3 cdzeod51fj6h 5s 4nqkahkxqtdx 27 7htsl2xy5jk2 k \
-hjmakxtl33ll ba eaylzmzpoot 7htsl2xy5jk1 1 1 1b9cvyqmn794 6i6yeoh5a7yk 1 3 1 1bnfl09hov05 6hk12bnkjvb5 1 1 24vh9naiad5z 4tmwrlkzb6b1 1 1 2d6wj32i654x \
48opmtawqyy5 @3a,e 66g28l9gmsku5lb @1n,1 18c1ql6mycgs 1 7hw6mfmurok8 1 1pjyae69hxgb 2 xrbnssajeg6t 15 kv6gw7j4lprf n f11fxmydl2nj 1c @4,2 2rl5sexdl9dd 4 \
cfbm8602qw2m 6z 4n8hhp5zrt8o 2n 7ht7et10erkt p -hjmahgnvm3wv dt ec3rsvw3khh 7ht7et10erks 1 1 1b556llssn1e 6idsbpv4ost4 @3a,g @87,b 3uodb64uf76z76f @1n,1 \
18f7xvto8kz1 1 7hvnue7q2kkd 1 1phnwqr7o9mk 2 xskvyz7cw41e 14 kvcu7ioxtprb n f2sxjqinxq7w 1c @4,2 2rkbe80zqd9b 4 cgnrs43z8bsq 6z 4mqjbh0uydzg 2m \
7hsm99zmel8j o -hjmamblmjw34 dq ed8sx7cy556 7hsm99zmel8i 1 1 1b2wqtxzgnan 6ihehttlsv4x @1n,g @87,b 1cj8htuf9opm1e7 @6k,1 18c1qm9zpbu3 1 7hw6mfge1kq9 1 \
1pjyaddx2u1b 2 xrbnt7u6ift4 14 kv6gw9q0oahr n f11fy8slnarx 1c @4,2 2rl5semx2fhm 4 cfbm7i4m8hac 70 4n8hhy3b62bi 2n 7ht7etg3wtvi o -hjmaj7bscyfm dt \
ec3rs2kq76s 7ht7etg3wtvh 1 1 1b74x3vdpaj3 6iak3uw81ljr @4x,g @3a,b 38z0oxa2a33vqx @i1,1 18f7xtv87rly 1 7hvnuejbi8lq 1 1phnws63ryfi 1 xskvy78h4g10 k \
kvcu7er964g2 j f2sxinaal3yv 10 @4,2 2rkbe8jrmu70 3 cgnrtav7leta 5s 4mqjb14tvinh 27 7hsm998jc8ja k -hjmaj7jiopds bb ed8synu7147 7hsm998jc8j9 1 1 \
1b4wuc2aokl4 6ie5tvtrq9q0 @1n,g @3a,b 1708uwp0u1tmh y31kn0etw92iu2chz4 18idp1ox50if 1 7hv53my6m0lm 1 1pfdltdf9ha0 2 xtu60hjkqmgl 15 kvj7dmsrkhub n \
f4keaj12kysl 1d @4,2 2rjh18g9im7i 4 chzvj2tj5157 6y 4m8pnjpbec0j 2m 7hs14dvcrkvz o -hjmaj7oj2yww ds eedplcrdjsg 7hs14dvcrkvy 1 1 1awl13h4a6x1 6irm5qxung6v \
@ge,g @yf,b zer5l66z0h0f r9muwt4nx020o1vlkw 18lj0cj4yxy8 1 7hume4sxkfex 1 1pd3dhqnaq9j 2 xv3hzpxh19g4 15 kvpkevk9qbpp n f6bua4qdukng 1c @4,2 2rimpeln0mwz \
4 cjbxe5a742e1 6x 4lr0hc45pmni 2k 7hrg06whk36m o -hjmahgxw0rwd dk efihq2yo0ln 7hrg06whk36l 1 1 1aubn0dn8oul 6iv99skz90yx @1n,g @yf,b 1iqxiojtugp1u1r \
@28b,1 18idp0lcz3wx 1 7hv53n4piafs 1 1pfdlu6380ug 2 xtu601r9e8hs 14 kvj7dkkxptzc n f4ke9wx3lkjr 1c @4,2 2rjh18qu5rcw 4 chzvjqucy2iw 6z 4m8pnattnff5 2m \
7hs14dg3z1r4 p -hjmahgtbe4gr dr eedpm68duqk 7hs14dg3z1r3 1 1 1aymznsm7nep 6ioavph6vkqt @ge,g @3a,b 1wrxje8n764uhxp @lb,1 18lj0cj5piln 1 7hume4sxg1b6 1 \
1pd3dhqmrezm 1 xv3hzpxroybm l kvpkevkb84ik j f6bua4qsr5gf 10 @4,2 2rimpelmtii9 3 cjbxe59qyuex 5q 4lr0hc4bn2y2 24 7hrg06whucn6 j -hjmahgz27k3q b1 \
efihq2y47uk 7hrg06whucn5 1 1 1awdyt54m8uv 6irxjlozcmnn @1n,g @3a,b 1iptbwi8du025i7 @3a,1 18onvxiqrpoh 1 7hu3pvhccucb 1 1pat7qtfo8e1 2 xwcvxb35aoqp 15 \
kvvxbbo5jwwa m f839k5l4vimh 1c @4,2 2rhseq2o86ic 4 cknxd50gf3zb 6m 4l9fr95y1fn0 2g 7hquwpl1ac6t o -hjmaj7yiiw8u d3 egn5bhl7fof 7hquwpl1ac6s 1 1 \
1as24v9fcbad 6iywenqzy2bq @4x,g @yf,b ae7vki7oqtud3 7kocl43an60k6oirzsw 18rsbs1kth3n 1 7htl2vn2t0ow 1 1p8j4nr9unbh 2 xxmbrk9ponsq 15 kw2a2q4jzsns n \
f9uo2ynlwc1m 1d @4,2 2rgy580km769 4 clzvjd20bzso 6w 4krzegy57z32 2j 7hq9tw6vpxbo o -hjmahgzkhaoa dj ehrohy182x3 7hq9tw6vpxbn 1 1 1apsinkg8n6q 6j2jkce446vj \
@1n,g @yf,b avp9vopb0ecnvl 12s3pk9ffm4vo5eo53b4 18onvwf2vs7p 1 7hu3pvnwtdj9 1 1pat7rmcjbi5 2 xwcvwv3jxorx 15 kvvxb9fl8d4q n f839jj9eb6pt 1c @4,2 \
2rhseqdc0jek 4 cknxdt4ezfsz 6w 4l9fr0d2b9gw 2k 7hquwp5ome1k o -hjmahh1ru27o dm egn5cb53ojq 7hquwp5ome1j 1 1 1au4txno21mw 6ivk8bpom911 @4x,g @3a,b \
1w49qq3bcwc6zsf @6k,1 18rsbt5ecl6p 1 7htl2vggxseo 1 1p8j4my5rf88 2 xxmbs0ei33o2 15 kw2a2sdpahv9 m f9uo3l5e33l9 1c @4,2 2rgy57pu8g2x 4 clzviou6jjal 6m \
4krzepqkn6d7 2f 7hq9twmbsdnr o -hjmaj833svqi d0 ehroh4d2e9e 7hq9twmbsdnq 1 1 1arvl0sj7jxs 6iz6xvhhg50i @1n,g @3a,b 4qh7ykszyk8gcv @ol,1 18idp0ldpom6 1 \
7hv53n4pdwn6 1 1pfdlu62orm3 2 xtu601rk00bo 15 kvj7dkkz7gj2 m f4ke9wxig9wy 1b @4,2 2rjh18qtynnm 4 chzvjqtwt3zl 6n 4m8pnatzm1vd 2h 7hs14dg49aet o \
-hjmahguhmgth d4 eedpm67u1zp 7hs14dg49aes 1 1 1b0o73oq1106 6il0oryo0zla @i1,g @9u,b 1izmhng41rcdczn @87,1 18lj0cj55l43 1 7hume4sxjbw0 1 1pd3dhqn5wg1 2 \
xv3hzpxjp6oa 14 kvpkevka3rx2 m f6bua4qhkpv0 1b @4,2 2rimpelmyuta 4 cjbxe5a32rco 6n 4lr0hc476zqp 2h 7hrg06whmnjs o -hjmahgy6kh16 d5 efihq2yj2et \
7hrg06whmnjr 1 1 1ayfjeavlgye 6iomwk8h899q @1n,g @9u,b h3tu23047kc2jb @jo,1 18idp1oyfiqn 1 7hv53my6ecgk 1 1pfdltdebs4b 2 xtu60hk3aq76 14 kvj7dmsu6cb3 m \
f4keaj1skp7v 1b @4,2 2rjh18g966q9 4 chzvj2sqwcm9 6n 4m8pnjpltxc0 2h 7hs14dvd9i1i o -hjmaj7qkzkpt d5 eedplcqewhd 7hs14dvd9i1h 1 1 1b2onmsnr9t8 6ihrkr7xfxav \
@i1,g @3a,b zcnbh1s35v6fyr @14z,1 18lj0cj69g37 1 7hume4sxcqqc 1 1pd3dhqmcxj6 2 xv3hzpxzopyf 15 kvpkevkcch3z m f6bua4r3xl1j 1b @4,2 2rimpelmo677 4 \
cjbxe59euxga 6m 4lr0hc4g3652 2g 7hrg06wi21qf o -hjmahgzxun8a d2 efihq2xpdak 7hrg06wi21qe 1 1 1b0gczjmgck3 6ildch0ufok3 @1n,g @3a,b 6u4ecp7m909h9r @1qa,1 \
18onvxitq02s 1 7hu3pvhbv8or 1 1pat7qtdir4g 1 xwcvxb4c552g l kvvxbbobjt2h j f839k5mspcdq 11 @4,2 2rhseq2nfm1s 4 cknxd4ynt6mb 5p 4l9fr96lmln7 24 \
7hquwpl2fh79 m -hjmaj8373v3t b9 egn5bhj08os 7hquwpl2fh78 1 1 1aw6rp96hjca 6is956l7f4e7 @4x,g @9u,b h0spgg9ojf4ux @2i5,1 18rsbt5gqxyv 1 7htl2vggjgkb 1 \
1p8j4my40abl 2 xxmbs0fh2m0n 15 kw2a2sdu6h1s n f9uo3l6qv7ks 1c @4,2 2rgy57ptl65z 4 clzviosq0vgf 6w 4krzepr3pe0x 2j 7hq9twmcpvk7 o -hjmaj86wmzab di \
ehroh4ba1tx 7hq9twmcpvk6 1 1 1atxw00872mr 6ivvemz0rdqv @1n,g @9u,b 12l7pv72utidt0r @4x,1 18onvxj9ry42 1 7hu3pvh97j6v 1 1pat7qt1tghi 1 xwcvxbat48ay l \
kvvxbbp85q8p j f839k5vu0rwl 11 @4,2 2rhseq2j49ss 4 cknxd4owhygw 5q 4l9fr9a5vxzv 25 7hquwpl8n679 m -hjmaj8snrvoe bd egn5bh71mfx 7hquwpl8n678 1 1 \
1ay7yds7ly39 6ioz516o42nq @4x,g @3a,b l9r6x0kkhyfutl @ti,1 18rsbs1ovm48 1 7htl2vn24rq4 1 1p8j4nr6vsv0 1 xxmbrkbcw50u l kw2a2q4s9lqm j f9uo2ypwg7pz 10 @4,2 \
2rgy580jit5v 4 clzvjczjgev2 5p 4krzegz1h9a6 23 7hq9tw6xam2v m -hjmahh601row b5 ehrohxy76t3 7hq9tw6xam2u 1 1 1avzfszbbuvk 6iskyfnk1149 @1n,g @3a,b \
7j62yzm3gaxcyc7 @3a,1 18uwc491unf1 1 7ht2h4hadzjo 1 1p6945ahpy00 1 xyvtkck8gbh5 l kw8mpbtq40dc j fbm1xv5p4otl 10 @4,2 2rg3wv7bcqyz 4 cnbrureha8kz 5o \
4kane510oe04 22 7hporsena5d6 m -hjmaj78fqvxn b2 eiw378yl9qw 7hporsena5d5 1 1 1aexabdfft7g 6jjy212f72h2 1 3 @1wu,e 5h5stp8au4e5 -4uwmh1ryjgrj 1 1 \
4evf5ze49uny -1wqkzwfkeyrj 1 1 3kt4vousb3bq oxg8xl9ttjj 1 n83ipl05esc3x @14z,1 18xzwxgalx1a 1 7hsjwmnovcic 1 1p3z6al0irrt 1 y05d9ypsukdd l kwez6vqeyzkn j \
fddf371kzxe8 11 @4,2 2rf9pos98fat 4 conmeme3igyn 5o 4jtfni425agq 22 7hp3qci35sdv n -hjmahfybtm0z b4 ek0djqlv4w1 7hp3qci35sdu 1 1 1aclxigfwe70 6jnn28qbfu1v \
@1n,g 5glw4qrddenh -4tkewmccgbqo 1 1 4em44j4fc2e7 -1vy9ttgf0j6q 1 1 3koj46zqrg7j pbut2uv6j9c 1 1wuklqjdrns0twp @i1,1 18uwc35ehha1 1 7ht2h4nvpaxv 1 \
1p69463ked1c 2 xyvtjwf0zfkb 15 kw8mp9knwp4f n fbm1x8oj5wkt 1c @4,2 2rg3wvi1593p 5 cnbrvfizq5li 6w 4kandwbmsnhg 2j 7hporrz8e8q2 r -hjmahggsbeca dp \
eiw382i7m8w 7hporrz8e8q1 1 1 1ah3u5th632f 6jggkb0eujjc 1 3 @1wu,e @3a,b 3sv6s1pu4gjh3zr @6k,1 18xzwxgh9120 1 7hsjwmnnriih 2 1p3z6akvmwwp 1 y05d9ysipalh l \
kwez6vqslfhd n fddf375d13ps 13 @4,2 2rf9pos7fm90 4 conmema1y46l 6v 4jtfni5id6fd 2i 7hp3qci5qy0e p -hjmahg8u0b6h d6 ek0djqgwy66 7hp3qci5qy0d 1 1 \
1aesv3ll6n4s 6jk548czjxuv @1n,g @3a,b ontyg8dgkpj6x 2f98cil7q4sz9c60bgg 19132emf0mmf 1 7hs1ddjwbcoh 1 1p1pb15gw6fz 2 y1eyxub76zqy 15 kwlbjkk52yzh m \
ff4rln2kyx5y 1c @4,2 2refjnttem43 4 cpzf5j9l7cpn 6j 4jcc5iytu3v1 2d 7hoiplqrga7y o -hjmahfriddet cv el4ji00d79u 7hoiplqrga7x 1 1 1aaagg6orb1d 6jrc38m01qwj \
@4x,g 5g246phd0n54 -4s89um2imx5a 1 1 4ectsvvgopjq -1v602ddb1mqc 1 1 3kjxiqcpzj4x pq8rswfxg48 1 3trkkzceb2vczkx @3a,1 1945soyru6t6 1 7hrivctsb3d2 1 \
1ozfibrj8icl 2 y2omkq5otg58 16 kwrnrhizybf3 n fgw3iwya0uwf 1d @4,2 2rdlerv1bpfm 4 crb634sojjxe 6u 4ivcutdcft7y 2h 7hnxpkq9h2rt o -hjmalo8y3r0m df \
em8l1w65vsa 7hnxpkq9h2rs 1 1 1a7yv3y92o1k 6jv150nreiy8 @1n,g 5figvtolh3co -4qw7aotaigbw 1 1 4e3k6tierh30 -1udrpddewj9u 1 1 3kfc39n6lp7r q4m56lkwipg 1 \
4dwb1dzjg5jwl3r @6k,1 19132fqmca9c 1 7hs1ddd6qgv4 1 1p1pb0btb3zz 2 y1eyyauh2cl8 15 kwlbjmuvab3r m ff4rma0wgz0f 1d @4,2 2refjniw1tqp 4 cpzf4us1y2rq 6j \
4jcc5rp8en47 2d 7hoipm6gjf29 o -hjmaj7ajytsj cw el4jh61rcf4 7hoipm6gjf28 1 1 1achrtbsypbl 6jntoy7cwxld @4x,g @3a,b 43htljidqwsh83 @ol,1 1945snec5ovr 1 \
7hrivd3835in 1 1ozficxa9860 2 y2omk2tvw1hg 15 kwrnreahtvr9 n fgw3i0m7ol4e 1d @4,2 2rdlesaf0mni 4 crb6436r2jwx 6t 4ivcuh6brng8 2g 7hnxpk46iyw6 o \
-hjmaj75e7sga db em8l328c6bc 7hnxpk46iyw5 1 1 1aa6kaejxrc5 6jriaghspdv4 @1n,g @3a,b fxqtn5wljvs5pl @4x,1 18uwc5d7up47 1 7ht2h4alz4p8 1 1p6944h1dkqv 2 \
xyvtksx13hal 15 kw8mpe3uewsh m fbm1yhxfevxu 1c @4,2 2rg3wuwgix37 4 cnbru2ymmozk 6k 4kaneduhus2c 2e 7hporsu9euwm o -hjmakytl8uj0 cy eiw36f130b8 \
7hporsu9euwl 1 1 1aj9lmq10mp6 6jd06o5jnibr 1 3 @1wu,e @9u,b 36g5rif3ud5ndjl @4x,1 18xzwxgmsaem 1 7hsjwmnmubim 1 1p3z6akrkd6r 2 y05d9yus8wg2 15 \
kwez6vr3y4qp m fddf378ie2zg 1d @4,2 2rf9pos5xm1i 4 conmem6on5jt 6k 4jtfni6pvr2i 2e 7hp3qci7wkp8 o -hjmahghl5w4g d0 ek0djqcsgkj 7hp3qci7wkp7 1 1 \
1agz07rpken7 6jgoacp7gu68 @1n,g @9u,b 6tl7edu098ksk1 @my,1 18uwc49in3qg 1 7ht2h4h7lho2 1 1p6945a5epaq 2 xyvtkcr2kvl4 15 kw8mpbuofsmp m fbm1xvf7shpb 1c \
@4,2 2rg3wv76tdjj 4 cnbrur49hox6 6l 4kane54pdz9y 2e 7hporsett4nm o -hjmaj7z0ngp5 cx eiw378m2ur7 7hporsett4nl 1 1 1alekybjb6z9 6j9kwx36uxtp 1 3 @1wu,e \
@3a,b 1174nmmrxupk4u9 @i1,1 18xzwzonqz6b 1 7hsjwmaawo01 1 1p3z68xwq8qo 2 y05davls8gn3 15 kwez70b93cp0 m fddf4grik3op 1c @4,2 2rf9po6h3lla 4 conmd9gtn227 \
6l 4jtfnznvxchw 2e 7hp3qddeb4sc o -hjmakz27e4o1 cy ek0di2pvysf 7hp3qddeb4sb 1 1 1aj4d38xsx2h 6jd8kec2dmyt @1n,g @3a,b iet9rkwps4ejed @102,1 19132ems46ng 1 \
7hs1ddju4n4j 1 1p1pb1578cgs 1 y1eyxugl545f l kwlbjkkw1b3g j ff4rlna27160 11 @4,2 2refjntpugcm 4 cpzf5j1lzltw 5n 4jcc5j1o9u8y 21 7hoiplqwke9s n \
-hjmahgc7ip0c b1 el4jhzqls0i 7hoiplqwke9r 1 1 1aeoam1msd7f 6jkceu0npvnd @4x,g @9u,b 3sey9rls49l59q3 @87,1 1945snejpzf7 1 7hrivd36tm4v 1 1ozficx4nsbx 2 \
y2omk2x0fymh 15 kwrnreaxfzqs m fgw3i0qjp0nd 1c @4,2 2rdlesacyf6a 3 crb64325524b 6j 4ivcuh7ylui7 2c 7hnxpk49hie2 l -hjmaj7hc3q5o cm em8l322p8nq \
7hnxpk49hie1 1 1 1acdgsyk8kqu 6jo0k425ko6k @1n,g @9u,b up2uxj8c731j5 @6k,1 19132fqyvwzo 1 7hs1ddd4n31c 1 1p1pb0bk1z4a 2 y1eyyazmtgao 15 kwlbjmvl3n7f n \
ff4rma82bk30 1d @4,2 2refjnisn2xc 4 cpzf4ukev7y3 6v 4jcc5rryijzq 2h 7hoipm6lfr1w p -hjmaj7udmor1 df el4jh5serq4 7hoipm6lfr1v 1 1 1agu12nzxoqx 6jgw8omplxet \
@4x,g @3a,b 94a8y2vmsy6smv @9u,1 1945sner3mvj 1 7hrivd35l6qk 1 1ozficwz79db 2 y2omk30291z4 16 kwrnrebcoe65 n fgw3i0urwgo7 1e @4,2 2rdlesaay0uq 4 \
crb642xn99bn 6u 4ivcuh9k0dol 2g 7hnxpk4cdgc5 p -hjmaj7szi79y dc em8l31x796x 7hnxpk4cdgc4 1 1 1aejkvzt5kb1 6jkjxrxd4203 @1n,g @3a,b 2m1vqjmx2ehcl @21r,1 \
19783p4ebhn2 1 7hr0elkl35oy 1 1ox5sbi32lew 1 y3yc3u27w0sj l kwxzu892932n j fineru3aep2w 11 @4,2 2rcrb2qnf34y 3 csmvc8i2qw0d 5m 4ieho5vtc5gf 20 \
7hncq6q1my0m j -hjmaj6luv4y6 as encidmdgq1j 7hncq6q1my0l 1 1 1a5n5h52784b 6jyq7ktw0vfi @i1,g 5eyy4g8ojf3y -4pk78ihnoz6n 1 1 4duba3zilhrp -1tlkqmp4ru0z 1 1 \
3kaqtrktt189 qiyxatcet4n 1 72h9v4y972bd5x @3a,1 19a9zncnnhc4 1 7hqhz2xdp320 1 1ouw4wttf0n2 1 y583l704afl3 l kx4bs2dvc6nk i fkepfvr85vu2 11 @4,2 \
2rbx8j549qet 4 ctyiujvvsvx2 5b 4hxqkwxmnu8v 1w 7hmrrhjo9d15 l -hjmahey1s23p ah eogbeonfdod 7hmrrhjo9d14 1 1 1a3bbj4vqcxl 6k2fax2okge6 @1n,g 5efjt2eoa41e \
-4o89nr2rhxmt 1 1 4dl32jc213m3 -1stf5ym2cnlh 1 1 3k65q6vlap7n qxb48eaclwg 1 1ztkwjp24a5or 6zaqx60m90vmchrdvk 19783rcxtqca 1 7hr0el738cpr 1 1ox5s9ubrqky 2 \
y3yc4riqhsee 16 kwxzucvv3pbg m finet4eh91rv 1d @4,2 2rcrb24n1vbi 4 csmvaveago1y 6i 4iehon72hkhs 2c 7hncq7lmkm36 o -hjmampng2wge cu encibyceevb \
7hncq7lmkm35 1 1 1a7v8i83y3bn 6jv6wr6ku6v9 @i1,g @3a,b 32mm81cz2kztgol @jo,1 19a9zpldgn2a 1 7hqhz2jtug64 1 1ouw4v5r5pdb 1 y583m4pa19k9 m kx4bs71ki1or j \
fkeph6byzdre 12 @4,2 2rbx8ij00ex9 4 ctyit6ndk4e9 5m 4hxqle6yzqkh 20 7hmrrife3d3w m -hjmaky5kk1af b0 eogbd0hju4u 7hmrrife3d3v 1 1 1a5jsg6l6tvt 6jyvju7zd9dw \
@1n,g @3a,b cporha8xvqg6nal @er,1 19gciv4m89jq 1 7hph7qnrhnvr 1 1oqd1tolre6t 2 y7rsgbx0tmpz 15 kxgz976yq9db n fnx969nhys7g 1e @4,2 2ra96vi4zj3n 4 \
cwlon7i5xmrj 6r 4h0kipcv941z 2e 7hllw6tuo0ce o -hjmakx9kawa4 d8 eqnkmhz52sc 7hllw6tuo0cd 1 1 19ynan1t8voy 6k9tjxlgqr1q @4x,g 5dw9u9lq4mzd -4mwek2lwgtsi 1 \
1 4dbvjvo9yva3 -1s1az6f0kyln 1 1 3k1ksi9n7cw7 rbmq26gbjr8 1 35celgns8rtahbj @6k,1 19gciu0k2z93 1 7hph7quijc1h 1 1oqd1uil41ve 2 y7rsfv0xf5ly 15 \
kxgz94v7dz4i n fnx95mdf23uo 1d @4,2 2ra96vt6bga4 4 cwlonvyq4st8 6r 4h0kigvp0eiy 2e 7hllw6e1kuyy o -hjmaj68ngirk d7 eqnknbu68v6 7hllw6e1kuyx 1 1 \
1a0wjg1zmfey 6k68wd5sitwv @3a,g @1n,b 1baflwzh286l 1d2xy1gflg7au03dog"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkRectangles StaircaseData.rectangleRowsPart11.toList actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block011
