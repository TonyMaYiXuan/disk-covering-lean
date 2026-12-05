module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block010
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7641, String.intercalate " " [
  "g 7v 8w 5v 5k 5n b4 kx m8 1df 18g 2v 5k 1s 2 moftnf gjdgxs 1 1 5yc1s 4 7ffv3 @6,1 2 55gghx 44ud8g @9,3 6 1 @f,5 7oo7f 89oqgw 1 jwjlz 0 1 1vmp 3pyj4 1 \
n4rp3 @f,2 2zkr3 22f6m8 1 nwlw9 @6,1 7 4z59p 0 4 j6aut 3b2ozk 1 j65r7 0 4 @u,2 1 1 0 @3,6 6 1 gjdgxo 1 1 89oqgu 1 2 44ud8f 1 2rhbqd 0 1 2qq2zn @9,2 1 \
1dm4et 1 1 @c,2 @i,3 @o,4 @10,7 @3,3 10 @9,7 @o,3 @u,3 @10,2 1f 5ighn8 1 1dm4eb @6,2 b @1l,5 @o,7 @6,3 @1f,d r 1 gjdgxn 1 2 @9,3 3b2ozj 1 t @9,2 gjdgvj 0 \
1 n 0 1 6 0 1 3 0 @l,5 @3,d jth6st @4q,1 -2hwhyf @4d,1 11dktr @4,1 rvryp 0 iyz9x 0 3qzs7 @4o,1 -1bj53 @8,1 q 9 @c,1 16atvvn i -1f44zwt03 2wg2ohocg r \
n0hntc6w853 17q1uy5pzmjk 10 2ztf9n 12v5nid33o1ds 19 2ezjee1zhs2j4sfj7ug1pot6pm2bu2i8v zam8b5l6dsvbfb37tgrk9uu40w47jiz3sw j 3pys6n7a09h58d elxflmmwhvrsw s \
sniyx9iqndo6x7ql 3ht4c04myacir69s 11 -8bwx3g3dx7d c8bx60g8c07tn3y8 1a -hq92qii05n8660zjn3oj63vbibzn1w1jizr5qf pe09n5imaz1ye4irq2fbh05ksdy6ppk268ptz4 t \
1j17kedj95cxgr40ky82eb5 bv175cybzxm8gwvsjlgz5uw 12 -e5aug2r0c31s37n1xtppkd0j 13jfztv6fzs248dlz5bkl7iyo 1b h3gwmh45a19w021sxafzwdudezwc7nmqdvscwnbxlp4yf \
1hv0ddvcb0b8orszjhkrnnw1obdzyg3chjdz0bdya7h0o8 1k -4zhschuev43657kvcqgw da61oqt3exjogb8j94j3 13 -2luf9j2jdvdn4g0iwipo926bo52tjhjfkzf1j \
3rdus8o6r0slrlyug7d91hwq0umfu04cvb6u0 1c ndxialydwoqn4ndfuzhteeibemffrtbw00yoj1f076p9fgph5lnmaz53k \
10vtusg0vnit9652ojrtd0w6yn0mj8sv79vhu8kz45bh9fivbflnpdbfs9 1l 2ea9mjofse1t9vcq49d1298teyy69viwkl4w gx8cj30udlkpy8ut0x5moql93tsz90jlwwcr 23 \
-44tsvat5nfrx4l6arynikdjko2hvfymiovls 5n2s6d0a4j6wney9ob1vk8v319xnr06jays9 1d qsrmzwu0o4sqas3rl4x2v3ht1mjrdox2p7cozsgkihjn9653stzpokfskf3hype0tc4hal \
33d127o0eutix6mtfaxtl26fd1a3l8z9qwnd7kjchsbcx2fnptn4koshhutd43v7xizdwne 1m -cirg10s00wt4ja0qboku2s7cct9wvwnzty5gq3gxh1ruhx9k \
1pbapkjtvq82egrcu7oqv3g74ixbw8ntul52uj19gl4bbp0z5 24 -lk526sgn03gs5b97s49pgu35hvnl3lsd9vmtl8w63lpbquzo 0 1n \
3ts150hc06kc6ni7ff9dc6tyq2oz5oe7sbkgsan9zk455p0yl0wjf89nbv0enn6wphvl4ekoae6dfbetdcmopk78lf3oub7ib2ez0fbe51c \
alvbs78qk24sshgl7gr3s38qtqp7kk8js74pzty0jd1aqgdmbf83wrmm5byjrhog35hqu16g2duinckjm4acujxv3mk7m1dh8xe4cxm5fpj 1w \
-7elubtj5jllnaam5blehk97ps65d744zc3poka257oxrava4ddqz0rzeqw7kzcdkgfty2ik3indalb0bq06pnwickvo7cbxvsu0huw7fri8 0 25 \
-1zty0eb9a5hocyva0hqagqyxzfeaf4ljnusbnjv848oqf0clkhz3coc8sdkehavehks5b6j7z587tlf4sdczrkud2htexm2xsnkq1yozk 0 1x \
-1pdkvm2b6t2ecxp0tcz7wqfxnayognepvfvzrxghjecu59ues9sy8glxxtczpk3ucry4m0nto2zo4em08hbvy4dimp0vawy9x6ysk7zl9ed80xn26e8 \
1x0h3xnjqypbz470pfhu91beqyl6403qcbnj2nrfvk95h2v2qgnr74izrhrc2w6qkyoyfv1j1so282mga42vecsuwq2m4vlbupwcvwa23qdg46hnp4n 26 \
1xtzx009ukqj2hn20m0ygef6ywmx2ce4utfpw5cdswot158dp61hf90e2tmhazafuvk0yjqmhx9k9zzu4bjabmij778b193u7181puxifan9bmq98z7 0 27 \
-136x4ezd5bpoltk6gsv3v0szzmes6x3v8bkdrb4z2cm4wo05mhn3r9ol8majp3cezl3uwpv27yrkkzc08jijo3xxs6l9zo29kunt9cja16q2n54sm5pptdl18g \
1t2jvk4go55bq0zhrcw98oiaty2u2ileu36aw5z7kcea45ct2fsdx6wwh1h8txdatxooj6lo63wz1f0u1y9uyylo5hoq4qgynzopnxxkt0b1wam61bequ4e499 @24,1 @2j,1 5x01ghzk01j \
jfktr6jju0ow @18,1 22kjbol914s22ef0cz4zk @11,1 7q5kr2pet9zki4ndcyhqedl97502y9z62rc3k @u,1 jdk2tlfljn0pwpd0p6v96qqpkdda03c9p2dmsg7f77f1patc0 \
vtlzclq7o6eedgdrme9bc9q8h83mpopncle5zhu1m33w7d4uy9obqavufzvnah1c9gh8i3jc75jjy1pmucv2jntlavomu44fqs6d2sugb4l \
fvtfsyzg0dgbfcg3g4efjeqcf7z15yz8fz9e7th80mkm511y103n41tawsfcugkguczgopt8ewiz0fyodnzu2xfwi57w7acm7fcp98sas4jk @j,1 \
6prt8qqsdds9ki3q5hl0sjb274d55tfu5jaiu0td7zqdkf20r4tkyu22sbid1zqyzum9ntdyps0n1z4eaz8wrew5vawj1hv1enwykx73nn2rclxufsaqrk @f,1 \
4uryjdk0ss48ytpaascodh0zirt6sk63ofwxo9c6yh19ul7zp3excq8oge5e034bf8osio1jh15vcv38zcxi2nqd8rggyq4q1mlgrcoln71z2nxsj79ucdoul335z4 \
bwyxiio56bbs7sp3vcwedvddikiztti2r9dohs7lnjv4kb6o990zh8s2ogx9h6eyu0on9gsqszthsc68zzwu5t2weawsuqefywaizhcvlmx6w64wixbpjn089og1zif8z \
rgr84atf4f2j6sl2z6qpsbczy1fjd9k37cg7evlsr3r34b8tmx38wd2gdohhr7zihv5bdyh8thy07k1qhp4f9cmlrnr8ppekuarvtormj7klz9kquntm0ornd14owucillog0 7v 8w 0 1 -gj4e9 \
evu4g -v5d39 @2x,1 -23ckm3 @q,1 @4,1 0 kx m8 0 1 -132zwj 117lb4 -3p5c3 @3b,1 -211wz @4,1 e6zub 1njchs 1psp 270g ycp uv4 0 1 c5i9 dpts 1vu09 1ivb4 al44j \
@93,1 -v4bfb tro8w -3u993x @4,1 -9ve9nptyzah fcbocvl9ve1 bqsmceh9gqo 0 1lludeohixfpnln4z 1rflwx0h1ep5s9fgg 4stj481gksb4ysxex 8t61kl2d71hsxb5a8 \
8wpbe0iwz4nuop7kj 71qfno1w5msn51pts 2y87xbuy859ads0f9 6efdhmpy3pqumekjw 46txb3 @8o,1 @a4,4 5v 5k 7v 8w 5n b4 @8,2 @c,2 2v 5k 3z 1 1 @98,2 136d67 ilsnk \
@a2,3 1 1 @a2,2 @ab,2 2 de5z5 @6,1 2 a1j2kz 0 @f,3 3 @c,2 3 1 @aw,2 2t @i,2 1 0 2 iq9j evu4g 1 5lodd @13,2 1ziu3 @f,2 ctcx1 @10,2 w89a5 @aw,2 w8acj 0 7 \
5xisr 0 4 cx8wb @b2,2 1fraif @f,1 @13,3 @1o,5 @7b,9 gjdgxx 3 @c,9 2 0 1 4 0 1 7 @c,3 13owbv 1 18 @o,1 1 3v 5ighnb 1 5ighgo 0 1 31 @9,2 b @9,2 h @6,3 0 1 \
8 0 1 2 @c,2 4 @c,2 4 0 1 1 @9,2 @1f,4 @c,2 2 @1l,5 @9q,h @3,15 gjdgxz 4 @3i,9 3 0 1 5 0 1 a 0 1 l 0 1 1y 0 1 3zu 0 1 gjdcp5 0 1 2n 0 1 w 0 1 h 0 @3l,7 6 \
@10,5 4 @19,5 @d2,6 @3,c @3i,1b @7i,5 @83,2 3 0 1 n @9,2 8zfqzt 0 1 7jxpu9 0 1 15 0 1 3 @8r,2 1 @8c,2 3 @9r,3 @8x,2 3 @o,2 @u,3 @a3,4 @1f,6 @1c,3 @2o,17 \
1hlpzar @1b,1 -ohpl9 @1v,1 1dqz79 @4,1 1fn1wz 0 1awzsb 0 gnmcv @1u,1 -eqt5 @do,1 q 9 @c,1 34y7wye i -2wsy2jr3 4cvizrrg r 476vwttsud1l cyzykxi2xce8 10 \
-3ekk9z 6hhzagr1go74 19 2pho2x18jcw4qv04anir32k8d7fcooyr9 1b4du0aozqbsalth2mjaae8ebsru0z7mscg j a9v25oxm3ey9b 19pbf6ih8qg26 s 1w09srr68t1xi1605 \
6sw7qdb3a4h1l2ao 11 -u29vy2qpsij bc5ovy6hgvgen3ts 1a -3ejju9wnj86euizolhuc20sih6ramgxgzmmrpqr 4kqkoq2gmwcm3p3xk4xcesq2dev9hcbt1qiyoe8 t \
90v7cq2c18c87hd1ffgruqv 19c1nbc3tcwn6h24de5yu2v4 12 -doivn2azjv9lwzw87u5b6e3 mo0tno1wogbl8j26p2zf1fk 1b hv954ho1m2lzz450yw9hezm799zn35iew5eqjk4hgb6e9 \
1563zsdis5j8qp1uvsvxgemgyeledmx9vpbwxsfsk2cpvk 1k -cci8x8b36jir1rddbf y9jls22bcjy8b6w2aw 13 -j9fxfxmek7izzxitbe6jexhmwytl8ackhbu \
182z14qh1i4hbw5jc9xe8x64eleba4x5746p 1c 28wyldihh0n1wj92ht7of2nq4306hesanhb1vjdjuwxvv67d5gnvrf6r 3y567y5udzcqtqokhz2the1opz8685a2hpcbrq6vm9mth6f6zj3kp08p \
1l 4ha27qxoum86t4wt45bize5feklczvg6o74 @6,1 23 -v5tzx66chxpgs01f2d4zkz74saszskioe80 0 1d \
1t15uacy2dhkwhrwttbabghknol9fsrow6cs7289qrrtzv2f0u5qxfzmgsjeehuxxbxps0n 8ipdcrgkq4t7a4lex719aqx23r9vmpu1w9yzsl9zp1mmdbjiz94hwha5mu4t1gro4lgylzk 1m \
-4wn9z40g01tingyjgx3bhc1r66u6u72rjenhk9weod5dlmfc l3waatzkod3eld6jda4aqbo6vzsn3pib7wiejpjbsfdm4m4p 24 -5qvru560763k4sjvqdp83uee2gp89c7v3x1bqzd2c0db4qo0 0 \
1n 3zg3z6kepaffnswij51q96yuo35q62p1ek18456fshgp6s10jrzgnb0fro537m5hquj0hodpwogbqy9mp7vjjehgfxoyh9a9dhdvqmsujuo \
cuu4syq2s4vl73uzfxr0pau27zov199p9s6q050mqu1k0sfjq71vevfa001305fzury8x6nkfa9ggqkomcgblvcrcmsyc890wb9vqztqadn 1w \
-8h3aopsynhkqlrp2c9l7xggyyqyjgodbnueeun74jcmmxvbi8ezym3i46yhjyhqj1yhlyd20xuc44je9elj9p68t9u92spxvfdm5n6omark 0 25 \
-2a8yasrs1jpcikjadch8cr3mpco2z3hnclkemgulfihucvzy0g69svfrylyhw8nwa5ajgfxsllccv1v04at7xvl2y2l8m14fois9z2juo 0 1x \
-g6c5p56uh146wu3vkk7av0tgdf4zco8cd65r35ebt5azb6vqsgx9evy0fgdq2hij1efcatujda0t6ih6zzrhym759ir5lje8r6581i2fmjujtuyrwjc \
h5a1iv244j753hrkhgvbi87nfgooqdgvy2vpn0ppmn6eopwe4v47l61h71bu3e1br123egoz3puz1ksuve4m1hlwprps2e7nyjgmh05k90ynuiu24hj 26 \
ij2noqlrmqfbf86zpek8k3k45qf0194cjye64j43d0jbxyo2ymqs23tedwj8urdhlv3gjyrxfizmib8kyg2wpqqc844q94l7eji65xnvskzujb6unc0 0 27 \
-5fxthjytsokehyliw1gcpgo04gx1p36eh4ch266wjokn75yhxq5mrp5ueiuy7hi43625c86l3np73k93tteulqx43f3hm479qv64j3gm3h6p1wkcgbooc04dvk \
8fk5dn53ckcdcypufn0v9r4bkhtnubekqhqol16owj6isxiwhtvg5lah89wkgkjr2nr02ulcknc23nvlq7064suq4pzqmbh8efvf7rcxu6slygi8mnvvebf3ov 1kh3yh7 @2h,1 wwmmg7jm4n3 \
2vrzong0ner5s 4a6y809af2hs1ed0ad wt0gug2fjnon16wnuo @11,1 dadjxim4s294aadwdz74cvnwzhtd04j3gf7k @u,1 5lw7bv4jz4cky2rgxkm7h710whulbez9wtmu6d8aw1s1olfy8 \
@q,1 5guuzhmd6barysdzia1u736ndaupds3kxmwa3osszw2wb4snf4mc4d0tbiy217yowfcl70ov3gzxiqi5p0oh32xtvpu3qbenvliolupkvaps @j,1 \
1t4a1whcj9ic84r69k4468nq3jqp99xyxu057kj94lr69msj2xc5r7kcocrl809o4kec348lk2bis953a9fqtpridp49o0t7kok4tffw9zdousk5121tk3k \
paog4xfa1p142w5jax2lt9cyphgziy7q7h81r3k2pljkeskphhmcgrvfotppdpn97z908js1py06azmt6l0ieek6e5z7uyfp7bm9na2tikdtvdipvznm6y9b2l \
1t4wbw8rtarojywtgazs4n09hyspxyoamroqj2tao7vfupgc45gnpsktscxbp3vlbbhwi0na8f1k4qa5mbfpdgg37dk7zbqxdzhaf4se0y3tvnxdb00vfvw39tyrk74 \
73p66jyhi5sy5vuxbv8hssz275qsuv9t835k34lpusc6ltkln9skxor2ycobq324n9cu6kp67s20949mk17ec0jdb5mhb2tdlng2xa0onbljyasg2cf057arlqwiyk5st \
g0kqlqz8iy0d5h7b9yp14cx41pdgc9j6mytk2h6vkh2uerliggs0b6aa50vg60u16zm38ygkvy9g8ud08ol37cb3c3javiuzru27izb5g146u229pm5jv1rk9q2lirmtzlgxs 5v 5k 0 1 -33yddn \
@59,1 -1gqkcb @o,1 ren0x 0 -d6n33 @33,1 @fj,2 0 1 -ek73nj @a,1 -cegfv @8,1 ds0ux @g,1 40cm2l @6,1 @gx,2 @h1,2 0 1 @gx,2 @h1,2 @gz,e 85b61p89skjh0ff47 \
@gz,5 @gp,4 97 @gv,3 2p @h3,3 57 4g 1 2 36 2 9l508z @6n,3 5yc1s 2 1w455 @14,1 2 @gw,3 2izj6n @7h,3 @fk,2 9 4rgu8 5 @78,4 @rj,2 6or9z @6,2 buvj 4ng5w 1 \
77fvb @7b,2 1wxfv @jd,1 1 22gi1 0 1 1ajbl @5x,1 b 2hmgbd @c,2 2hmfyt @rg,d 4 1 gjdgxq @9,4 3 0 1 4 89oqgv 1 f 0 1 gjdgs3 @f,2 2v 0 @cz,4 9 0 @cb,4 2 @l,2 \
3 @x,3 @6,2 @19,4 @16,5 @3,q p 1 gjdgxv @c,7 @f2,9 9 0 1 i 0 1 1m 0 1 7cv43y 0 1 96icmz 0 1 1u 0 1 o 0 1 d @o,5 @ez,c @et,1h 7 @db,7 @eq,3 @dz,3 @6,2 7 0 \
1 1d @9,2 3b2owf @76,2 1d @en,2 13 @r,3 @6l,1 1 9 @o,5 @ew,g @et,11 rkkh0r @12,1 -2f4qzb 0 -czbqp @20,1 1kp4vh @6,1 yji0n 0 e2myf @1i,1 -18op9 0 m 9 @c,1 \
7ijqc1 i -k9fbxymx 1141ftm9s r 4sgx2824ct1 9xy6ru09728 10 4ffvgp dt5henocrt34 j s6kjefyv q2g0zis8w s -8ik0jgu5vnt dyuq257wvwu8 11 -11ywnfd2840t \
9p7c3hmhu5szk t y3avx7auasprkmcvzdq 1h7wsrezcq9dv367vl6t 12 -mzaxcujnhpji43h4znv1 87ny7sb8epw50pmjrhpt4 1k -23dob3fmplyvt3jsw m2kedbtndkp711tw1 13 \
-28r54uwccmokl2ytb190fyoqds4u3gowu r2jf126e53dtvwf5v643b2i7qm2b5csgh 1l ehpu1mjkgv9kz9f817yehk5u3e78yx34 12zc4d1p1n6b9wz5zt1lqd262i5uoozp5 23 \
-cfi34vsc6ighgxns5zf0aau50k6qg8ao 0 1d -2070pm6opti6q8bxo6mpm3zzjh0huvmzd6virdi1bjk3k axdk4cxdzdd5j72n1n70tjzhgeuo0lfiocp10a9anrr01 1m \
-suayja8klzlfofl3vcf4tg5vab73q3omvv1obvcqr5s 1k72vh9wurmg7vv8fnvuz2us7hjt587cyc3kpr6gy93uv 24 -ad004pfiy6y8x3ytdov7xjuoe9qnj4azan55riafgsg0 @6,1 1n \
-166z2rl01s4j3bexp3dm1urnyyd61eic6skixf11ochl4274 88ogqhzcc2ueyz0wloltiyp2c5fj3iwgyey69t0k74afw28iz 1w \
-2wlz3rcdasd8doly653zace5udzn1zj7fq78pj41qvw9m6aw7b 7bpqvjzeyqj1b34sz9ve8uua2stsz4sv2ladkpshybta4hzkv4 25 \
-3617s47mq7o15xkglwhrdb2jqiyvkrq3hzclfrehi8p7gth61 @6,1 1x -rkj12bsg9klpxboax5l9mxrynoi1q0iddkcc70blfyv0i60j16jc4adi8cm \
vvx9fpc4yvqqd8swe0v4xeq28vphm7zq67e0eu4kzruw1o76l1d0vg02z59 26 4lq22bmamexpyg7nuqy6dess7khz4do3xdv1k8r51z8w2rroj96obi3zrb4 \
4jzlx3mazu8ymgop759l9wykw4j2ilpob67579g2zyu4kt6630704hpq50r 27 -nagarcw9bdzfv8v4yw5bo8yd44cx0q18kejtfhhu33yhy54ie9sh4ylhpvvczkj0i8w \
13q3ms9jxy4g4jy8q4ye5am3iownslqa2l0jxgsngbntcflwb2llutxjbp5canoj290b @1s,1 @3q,1 ak2j4b1 1q56obyjlh4w @15,1 tkhehdwnsv9cu8m4g @11,1 \
8vh6uutfahxpjy8m9sh1aolpytvqz5tkw @r,1 2h9kyh6bj1xfhvw1su3cffsjp4i7y1qoase7bl59aw5u68 @k,1 2tnh1ffi8quolmfly91r784enl6bbdsjw2y7gf278iu2q84wbs @j,1 \
1qm15xs8okiy1cmqtw87hgngseifm9q05f3i6hqnjwy3tnm2m5envlqkpqb5s @f,1 2zo67hztyjd4jzmc7n02ufaro8lo5eiumvx79n0x19kd1v928bw5p2h8zrsatxcxyx18phc0 \
wx9icvd0i78eqsgcn83i60n4tqlp9dqsgaclc1teuv5rojgo04pz8euzo8pxan3widvxun15v3 \
23gb4k7cs4nigknjy8hft3554rl6qymc0af1zz75o1qzohi1owhmwylhxv663ldrfrigv1ms3g03lkw 97 b4 0 1 -9nx6mx @2l,1 -1 0 -2tl33d @2t,1 -1 0 @vj,4 -95isd1 @c,1 gdd15 \
@10,1 -d0ml 3pyj4 59j9o7 @e,1 2cjd 3fgg @e4,2 0 1 @ec,2 qzd jr4 wfp9l @i,1 -h3dx43 @e,1 -f5cwwd 0 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 \
5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 8a00qcdmm4asz1dmp @4,1 2xq8qshidcmjnqsxx @7,1 lzwhed @g,1 @dy,4 @e8,4 1 2 @a,4 2v \
5k 1f 2 5jv82x @15c,5 cscqzz @tm,5 1ol3 0 6 1 0 4 3gv9x @i,2 17lcbv @f,2 80j83 0 1 4909r @7h,2 lhl1t @9,2 lhl8v 0 7 1q9ox @22,1 4 5n0bx @7k,2 193px3 @6,2 \
@15i,d gjdgxp @an,4 7g1tzx 0 1 93bmxd @b2,5 @ak,8 17 @13o,3 @eq,6 c 0 1 7o 0 1 gjdgp3 @u,5 @13o,h v @179,9 46qw2z @6,2 85voqv @c,3 @179,3 @169,2 @179,b \
5zbrc7 @3h,1 -17wipz @34,1 s0a5 @8z,1 1j4w07 @3k,1 w6ev evu4g t361t @4,1 -2225v 0 o 9 3414k weuxzn i -bqekntwr k0a7nbz4 r o2aegjhhgat 1hlrszw04xkw 19 \
1rscsaawz1bimb2b70v4k9dy4icctr sjwtfclm1l93yl4rcmuwqg7rk9mssu8 j 430t1ccd3rm0z byoatcm51y80 s 1xb52x2fz26ij831 6xhdl6m39p8r280 1a \
-1zu7uuntcc0qq2yw040ociij38zl7v99wh7 1wagaoy5bxn1drzv81dh9cxk19elg0ilips t ej38hiiwxrgy8254p865nb 3jtks7bzj5xuiboelkkx18g 12 -x04l4841k9xaueozk0 \
2zcfw40e7e7y3v47iuh 1b 16ab11rj3xa7g4uy97fc92havbrit1g3ip4czco3g9 496wzgjl9naigef49hqrladh9jraph6wpxp81kvkug 1k -148myzcbtruopu8bcw0 @6,1 13 \
-k5mottcxnmjjjuslxbjf482ayjufgvyuww0 q4mb79b2ue4p7av5by13t645mc2zao7xl5t 1c cqfp5fdpki2z1vh97blt9ti7aurlry1faf5fumcnerpmtrxe4t72g0 \
k1hebmasyvkkeb2jl30kyritdf76n5dd9dswqdh0url506d2ktasht 1l jz1ifa74d74hko8kwdzxvkiaxvo71vsow 3mqqaql9zhy5g5yhp5faycsxl19g5xj16z 23 \
-8v7x6l0h7ys0r47ms33ifa0vrf0hxibwn4 c7rq9xt0v1govgrnj55nr72es7iox1i7ad 1d b36p05oj37hpo1p5lk3qd0bexlewgbj7ct18dztoanuuq74igol2whhcxc3yfl \
194vzo8spimt2lag4krn55y3zl4xnbb63keisu6g9pmilxcpfaaa4ll4ffzwbtp 1m -6yazdqxrhd6l21qgta3oauj1v9dmwu9o1mqfnr40 z540vh54g7ez28l6d0cgm67519anp4kah489asr5 24 \
-d6lkoe8um2lwpbixmgbz2mxbximwz2dxb873k740 0 1n 1j5wp653x5svd23uv7xonx59nhrpqk8ath4ost50xvj0ohzou071hq788280ati2c4qg0oq0ttln9vatd7ol3tl6oyi9s0 \
42d3u5fs0nchgkawf38qj5sh695fluh0vlsh6ngsrcn72kda9pp2ucbebhshdauqs7ih8u635kubbexahkilrbfpm85huh 1w \
-2wbecnzii3141stbutt199zqcr2dgxo0knqba37jgfytfaxxig4ex4h9tcf90u2g8d0ka0tshsuv99sfjm695mb4sg4qo0 0 25 \
-1cmrfe7gccq84lb83ao94hr6hjx283vtzsjcntugnlzitbe1lu403kfts1fjwmxw77t7u7bikoblpt2vh3vi88enkt8g 0 1x \
-4chksnoz12jncuzc6derc5g2felmpr4wcilc7znc6hgh6fdlbkwct3dwxu20wjxqpcm9zv6wxyain7tr2qdhtb2riwe270m1ekf2w5 \
4ype5scisq6i0epheao52kwlswocd9urvbj297gznxphzxfpa8w2ksr5tf8gbwdxewd2neev4crc00sc0eqh4v3vkujda1ttbm2ao9 26 \
2ywczdphk4zb1wqht7m8jayim6rqkp2rebiuds9f1dg6kt5b4raax676suedqqbsvr2nvrvs1h1umc7kox23a2g3bnzartcp3zzs3k \
2z81ao7ih8iat1mhmz7a8qxyojlt0rigpzpu5ivslk83lk27yy4uch93hnjgzxtyg50n6u8x2m2000h008uaa49iy3x7ytwae61dlr 27 \
-7ebtam7inucejy6cq78pa1x1xkgevuh3cmfcbkvv8z35915titi5uq6d3gxjyrn9wi8l3aw8ir2mehaaum0szmiwvowb42xh51bv3765vq4g \
cj1s93bxrduf3uh84ewyxa0dupjbn4f69ak0dj3234jbj48q5fkeorfdobyf4xom3s92i94hw6tl91d6z4t1e2vj20lyija4ektf5lscgxnx @1y,1 @25,1 yvujfw179 6p7z4hi0m74 @18,1 \
f9kxq8daul9ni1sb280 @17,1 dbki9edgsdecn6a55z76o5tgxyhgbvek9i4g @u,1 c044prhhbig6ilgpqhu4zlgs7tbtxnwz9zwmrko3k @q,1 \
296k46i6z5lsd8k63x6ggmvgjd0hn0nivbg8dqv7zck1voo500k3xl4h9ujusxbcmd422ucxkmios2y9nw61g0mlt9uzjls @g,1 \
66efuni6o7cgo0ig5fzam08ojn682duttk7q0n34faspp4ickk4njju0kbe1hwje21ffcvn1y9uc93bvzwpuz0lxnewrpr3lgd2voi134 \
46clf13z94m51a5qpgyzn3c4m8ifvph233io4id0p1ifudewpt6sw954k3zh1n87d9f0u31hyq9v30gebplogoyico7bi6fdguxt1v9g5n7z \
bbbde0hedboku5697vva79veu4b9haz3fmnfexz5xw8jj76wa018mg3i8wks1rxrn32x7c6ebf5u88awy8sesznqkq87jv2kshdy1d62sbq42eyo \
dp73f5qx9la38uwnov88x8bxsc7usp25y8fi89ujiq6rgy7wkamse41x2ucewhprir872c0923r6yiyrzww9ndfi6xb0wwub9p5rz6681bnrxc81e9v \
vqacwsh6seu3pq1rbtswhi3wh0azwpu1osllc98yiu4guy4nk8r9rxgio9v2d19n4hlj6usotwj3ku4vv34lt190pztexxp6nyrf6lyecvnbbrf1pxyk45c @95,6 -gdd15 @6t,1 -azy3p @kl,1 \
@4,1 @6,1 @95,6 1 0 -1u96ax @12,1 4csjlx 0 @95,a 1e0k1f @e,1 @95,1 0 @95,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg \
1mj5w3yxdstvt04x 30mq4ef7r839oku8 bhami47gmvseggl 8ouw15jc9acalts 9k3gry4x423jqh5 @7,1 1bzuw7 @7i,1 @8v,4 @93,2 97 b4 1 2 @8,2 @c,2 2v 5k 2d @fa,4 \
17br6dd 0 @92,4 @13x,3 h @149,2 n19m9f @9e,4 @1ew,7 2f92d @n4,2 56u6t @98,2 5n71 bwo3k 1 dgwb5 @2k,2 j2ezl 0 1 j2edd 0 7 gv6j @62,1 4 33psr7 @r,2 1jv1oz \
@9e,d 7 @9e,3 @ld,9 @10c,6 10 0 1 gjdgrt 0 1 2p 0 @1cq,4 @f,3 6 0 @ky,d @hs,q l @20,9 4 0 @11l,4 o 0 1 6wq9s4 0 1 9mn72i 0 1 x 0 @bb,4 @20,15 j @b5,4 \
2r88tm 1 80mm3z @6,2 i48op @bb,2 d @46,5 @bq,e @3,9 1womtc9 @5q,1 -31uc99 0 -2ocdz 0 d4m9x @92,1 3f5dh @7u,1 11zs31 @a,1 -4sa1j @1gh,3 @c,1 3zkp86w i \
-3dzmhow01 4x9418268 r 91dmip344x19 wz8fhpc4dgcg 10 -wt4yh d6w672xnckxs 19 v7m3cld22e5jgl3sjf44kw6ybuqvv vmaz1nurkanlgvkhw4wo3oxq0uscirk j 6xhnlxy4s92afd \
iiy8lbonlehmo s 1rwaosdklx4nv5gv17 3g37luqd76lhiqz9c 11 -emukwkq8qa2j 6w6f7pgqed6z1hyio 1a -4bb4be95u6l6ni78zdblw0044oem225exf77 \
3az3rk9mie8wm1b0b9p3lwaz527dlzqm9i2o t 23q05o5awc4bfa602r8udpfh 8vvwntmvdo7wj09ign9edl64 12 -cxttfljonp3u4871ulbx9jhn hrrtbn9qrcft20j0xaisr6c8 1b \
3wgtp14og28vjmrqujgu6lu2t4uwrs8t2en0sxvbyn7 8ipax7pn5dcokka5iip6297m7we8cfe9pwgnq7pfesn 1k -ghiz2tgv0au5h3mjfe2o 1brbd7appo7lzr1qmiinb 13 \
-1ks3myt4ov3esag4r0tdoik8g15qo36ca03z 4f23d3upr6qcsv17k40ger0d6yidwv655ey0 1c 1lo3gjreikbi0bkktdlmmprid6tgb9dne0akc6kcizsbliryojpurk \
31sviddkvidhtn43ep82ub2ljrhbww6fcuekl3sgcec6erdlr71lo9 1l cjcl5qg6motgx83wrlv8xb40s4189mex34",
  "3z5hfe9n6gux4dj37at7kh3xh29cis1xfo9 23 -2pd5yw9y7zwz5h55hf2r04yhaxitazzjkzk 0 1d d4crdy3ada3rs299nbydhm7wph14s511p1fitlu7by5zrbamgbksfcod3kjuru8ve74 \
1rzbmuhi6c6zq0hs48rqf5klblzkwoq5kvf1mdziyni068lmtxtg3t7q2sydtnbjd0f5 1m -kfo77wdencmahr6083fpj8nn603so3b7a40f5577oj2mpahs \
2bewuv2q5a8tbhp9s10y0ep1qwapjw5qk0ausmvvu7z9ihl35 24 -ku44x0d2e8gcu7t6nhyrgweuikq6t9da7ajwougko5xsx534 0 1n \
z75bq7cb5tyjexiro6y2f40qm0lfcn5xqt7hj650z79ump1g2mnt53b41h9plyauo2f0la1fzgp9btwdhs86on2i898f5fvywsnwg \
3d3fig5mvt0kdxzvanyd9rs3klbp0qxws5lejvvb9wxl0gaeufnmm4bm5u5j0pam6hb9qpasx8cv02svaybw64hpcqx29rr3tklabn 1w \
-26gxbfwozgx3qiuz5pvpxgy7jdjkjxr6r4mehr8k5dkh0o1wqeki3m20weauf90rai8jk4052brzqo69cknmvhjjxbv4pj1fqg6jgg 0 25 \
-1ocfsrrk1zutxyaqzr2yqcoijibf534m7fm1btxy2ejf3ktndyrvam0lyzcgedehvxhg8zaw2y3e2j0fqecgb4lrokwk615l7xts 0 1x \
-i6x3x1kft1k1kqroj9iqka250uh85fk4oabwrz6kfpfv141yo5rdwuagb3o3mb2g9y8qalty88d2v1tu1bqlw65g073g7latecdh4lsbsiv65i \
iwqhi5c5ac6alkbsxqwnhz6qonf34h617yq6250jyi1ksj28b2kypwwy0s2sp23lhe4yesxiduzohya79ig0zghkbqq3ynl9hv78ehlnfj6fy5 26 \
31w8ngc255954yudds4n9hlmxqnf8d35bqehhst5zml5mehnaz0xn2gmdy0q3lu7j2qv60qpo8gh8xbhduuh33cfya8d2tn67g8unggdg3p6ps \
2p8xcvmb1h61iibyzoey7plj8nx0g2gagke0v5uxpi0842q16q2ztezkaeaoo5fxxcazrtui1za8n4wbbn7fkhs81oe0kdnlxeqqwxddmsgckb 27 \
-iuyvl0hmek5g02mr4cusw4ugpi2h4jrkjdt42cq8xa02m4svgee4owznjj5ysnloo2d5e0mly3dub7qo2h9ujl0syvnzhaiqm79a8bmhafjog6hwona68 \
s7a1ofgk6ku7ork8xxpqyrrjwtkozjli5jvrxn4qby4zti8y1d80yy6zh9m5hkse7ths498rqbuf6dnmh01v8vrbcud5oant2890255sa4yonbgn0t767 hy35iv @2f,1 f08ak5i65gf \
3nwxpytchhtds @18,1 ai9gy772n83570pldm7eo @11,1 xr68d3fbr68c6ld9gp7egpgtsenn3xven7k @u,1 k8h0zl2hhqb0vq0vkoe3d1kza59t7mdfykhypormh5d921a80 @q,1 \
1c69rrpvqsegco7hoai5f15cxt7atvhxlcdpyeh94xye8thcb2y6acowy1k3mco363pbkttrhr1trn24vo0l1vj58sos0n899ftiqkg @j,1 \
pk0wu4u3pm041qs8v2martqc664teh7haex483ht7wtgzir22xjmmyz9clktgp370qj8vq97wwosbefl6j615dag9uo0uoa0rhgww6sixi4l9jpq8 @f,1 \
1ztye9rqhkhmh7xz142vz2jrpthq90fxacasu4p8uy9g2fj93lktvnp7bgh7egpnw0j8x3ldj0l4d5avn3km666p9i74niulcsybrr0g7f8ltl2c35wrapnuv4 \
2petoy7bf747jtpihe80zz3fwebst7m8rtphw4qo8hj2heern6310b8pklp9pi662qlig5tsigbkhzzpe8euoartzq03fqha41196dw5zehkszo7s94k8jkww0k3n \
5y9m49101z3f5iyrc1v6qiclhmhn96ytn4b02odujxldmz1y63m5vqdorgl1rhl878yxbgjf2rb7kpdp7l8x5f9ipp0mglio6zo6ndyyeb8v2ai7a4ecv25h90srf8oao @z6,4 -emj849 @2x,1 \
-1djue9 0 1pd8uf 0 -orx75 0 57 4g 0 1 -jmarx ntc74 @a2,2 1fc7yz @3b,1 @c5,1 @4,1 @c3,2 @c7,2 0 1 @c3,2 @c7,2 @c5,e 2r5yptuhzsphmisp 2ewkwbjdekvey29s \
@c5,4 @bv,4 97 b4 5v 5k 5h b4 @8,2 @lg,4 16 2 b8zl6h @yx,5 19aah @b2,1 2 11i4ap @kg,2 @bz,3 a92l tro8w @f,4 m5fv @6,2 l0zdn @o,2 3s5ul 0 1 3x887 @c5,2 \
mgb9d @bq,2 mg7k7 0 7 bunp 0 4 2l70kh 0 1 iope1 @f,1 @bz,e @yi,5 gjdgx7 @6,2 d @f,3 @yr,3 @9,1 1b @7q,7 @k4,2 31wrys 0 1 4bqd25 @c,2 @8e,4 @8b,7 x @d8,3 \
3 0 1 gjdgx3 0 1 e @ab,a xhxbm5 @2k,1 -2kd7iv 0 -h65oz @63,1 39c5t @3e,1 o8aib @8,1 htzcb 0 -1r36z @8k,3 @c,1 i1k63b i -nrwvofff 18juothts r 11b8xhps507f \
22lmunbcoeww 10 10vjm9vyfr 1noia492xxj4 19 o0qp81dw9o0967l4tg8ppob6rwo13t 3h9dyh78r6wmlexrjhnej4h4mfn75kkxs j 4slcd1qfcyyin 3hj7njg4hog0 s \
6q88yrywzfzajk45 5u7dj10jny9wu80 11 -66v4clo5sk0f8mt s0zejc2me64dmo 1a -fgg57tnees3b9c57mqai2gffcgy5pwgkx59h 9sy7gea5ahm7iruosp1gltfog0xvws0dngg0 t \
10iugesmnhajdfu7pqcu2b 4x118x39icriotiog6o511 12 30qhlyjohc0gmydp3whrlx 9u22hu6j0pj1dn1cwdca22 1b 453dwhlk31xfaotaxwh6axn3e2m41sf3vd8jh0aei1t \
15a82xlwkz6f2yvmvgu86h3tihfh3w0qvsdjwyi9w79s 1k -511m5k0irdyj3w8g740 eols29k0ebvdujb9uz1 13 59ufdmrzol597i2risumyrmv2pjtrmo4uh \
92hxmctigvxmf8r35c3gh0t1p933e1ev0w 1c 1jx5qg8aqts8nh9po4fmz1h060l6n3hssnk6bgdp6107us6mqjl8e 91durj7cy7mco8viw8w3v2pim216bolxp11fu5ksp26ys4cz8j6st 1l \
404dr60adxn46xrxljbol17ag29kj3s3k kemcnauejzungaoy307s2atcttfyml6ft 23 -5nl9rbasjmyck1te8l3rmkvv2ef2oax534 9mwjz04cvfxh2p1s3f3o933v22wjco01gp 1d \
-5bwbionvhg7rd3fvm4v9c03s0yna3ksp2i4ltoscxfqc6mspx6rflwp6909vemijj9 5lthex2mdmowa6q9bef5j4vrjh74s499cakhozhbkfv1wwol5tpozf6edfa4al99t7 1m \
3k3dbsw2wm9yhm65o24fcu7sgzjoditqk13e5q3rissbk aommg43sx9j8toero75ps4kns232643wp6s5ouza1xxxv 24 3gjgk5rjdwbfhn9wr145jihtiy9igqsr2w0ls65nnsq8 \
5f0tmvhna9wkp6ss87op8omn7muykc82dsa7yeoziqc5 1n dysgd32c1eqr1v28phgzhiozx3vix5hl2th76phrdw0brvu3644twbhjfn5xukeak2fhzw314xix2ews26c8d3vdvlinr0o4ao9hc \
10p4r4okj1fzkatubp62j3jsm9vaxrgerzd8cr1e5idkcvym6vucf6j9vc70rak0wadfq3esf0blne1fhmpf27fckjpym9opju0uyv 1w \
-qttjukkc4zqlqk9x2eqtr3lrq1z13ehwcossh0wzk5n4p3zseoovquefexw0qh5p85k241gjsj7y6bvx7uehdmrzs4d4wsy3pn5ds 0 25 \
-6rs1lgmhr1d5dzydipxdmoafwbd2niwkt58uagbhfrmgwgfbia39tdhdtwu1fkcnjf8yl3xu4pwbi457ixc7dfa3jdtob5us63nk 0 1x \
-1offwytn52u098mb2fvvss0zk6wwq78r2e42c7gpszr5ywvtm22oow45roj3fn6x4v0ahdfhg6kixytpj4vhjr7gz8l16778bx1gieeb75bmvh0 \
1z5aafbc6daoq5i3otmrxvwbobzaoczg3awvykvslrkr0ej2ed6soagq0oqkw129frnt0ijz9sg21xe1x550jai7mos5m7tzahmimve8c62mo8j 26 \
1zsfcey1q8q0l8b87upuz1835zyfl6v2lenl8hbyksifik0dbsjkc2nv9or8zr2wgum5ul9tbabmw6cn8ft7e4fqpmggd2eio9c3ypaso1mdo6k 0 27 \
-343n7eid8arjgei8kdxidzjq8uvlwabjzgh4sgkf87eidbvnfmc541xfkgtcd3lc28coozkmdtd5t78plg6cjrs47ujnwdxhhzlg6qyjppw6v26udmm02o \
5fpf96wm2ac79sy9bhia771s7co1ek54wegk0pitwut2wv4slf0yanc3u5t1kjcqjkfqogbc45qfqz9pejtnkv5s9qt993sca5po3xpkmkxtla68j5dw7v @24,1 @29,1 cpkj2to19 11atfbnoc7gg \
@18,1 1z7306ew354v3fla6f40 @y,1 3lq2o75zgn6n1ewzde0rqy607amnseld3i8 @u,1 7h5rk6k4elfz11ac7g82i92x5z18wa6aglfhszzg67mha8 @q,1 \
mmbg9rmgrqeto29ohu0cjxrhs43r5yyb83rgv1z3um3qm1hflht55wx0r68gffapeoy7lcr80gltg3ftocf17t0vcdzy3u9pwhthq8 @j,1 \
7qtcb3f020cs4g8g2w47axj50vw5tzosa2ot1yvjx7trknasvp2utu098ca7xnlvxd12q6youywj69d8ncc5kzgkcn9slulm3w0oigul2vfkxdmgw @f,1 \
f0jg5oysi9y27pkr83m368u9xg8m6thpa948h5yiays7zjy7htay37motm1vkmsamz55bjqz053mdxu8w5yhekjvrv6kr0jhzuu0m0blhx92pcpcuer22toruo \
93246un3aj30lrn2ls3cn0d9wshyog513zeqaj676v3q8dhn478unk338yz4lba85ny85cmd2txg4mxqpgmguoub0iwk734cvfuur0xaugq06bul4vbxf766sy1np \
knfwvmk2egrakvnj5s3ezwus2c9bn2wfj58591ftk97txyef5v6ozwnp30bhxh0e815f1xfxpjbw8ahuknctpcalbhnm48c0eujcyxdnao5uycyucb7jnm4lrg0dw16gw @kp,4 -96zo4d @tu,3 \
-2cnkkt @33,1 uwqx evu4g @kp,4 -hff7ip @8,1 flaz7 @e,1 -mf24z 0 6dbdsh @tu,3 @184,2 1zixh @63,1 @8i,2 @8s,2 2e3m8r @c,1 -393623 @8,1 -77lgh5 @k,1 \
-izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 36tbvpfg57opp6yb 3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw k0mj8xxqxpl0xhmt ediwreg6as3s56v4 \
1nn3ckhb8l3vpb0a @7,1 5pg2g7 @4f,1 @8a,4 @8k,4 @tu,4 @a,2 5n b4 2r 2 cfuc9 9awbs @85,4 1hzxb @8k,2 7wy6yp @8t,4 6 2royp @kj,5 6stt @l,2 krs6v @f,2 7t9ut \
@c,2 k566h 0 1 b6ga3 @9,2 w6w3 ntc74 7 gwvp @8e,2 2k3jmp @f,2 ieqad @8k,d 4 1 gjdgxm @9,4 @15q,4 89oqgt 1 12 0 1 89oqen 0 1 x @i,2 @c,3 5 @6,2 @l,3 1 \
@9,2 @16,7 @13,5 @3,h t 1 gjdgxt @c,7 @ka,6 1 2d1x9z @9,4 1e @l,2 3iy7o0 0 1 d0f940 0 1 1p 0 1 3 @i,2 1 1i4hwj @o,4 5 @l,2 @1md,f @km,q @3,9 c @ch,7 \
@c5,2 5 @wi,5 1d @6,2 5ighkt @kv,2 w @cw,2 2 @c,2 5 @lm,5 @23f,4 @ld,6 @1f,6 @lj,g @3,c wa27hj @72,1 -2ie0ej 0 -nic1 @8w,1 1gfh57 @6,1 4to97 @77,1 8v50d \
@7l,1 -1ncip 0 q 9 -nic1 hf2vk4 i -qahde0r 1cdvznv4 r 7vhzh20oi47f g05idcvj3im8 10 atniqsm4yn w0b0qpr2718g 19 znm8l2ey6or8vzlt9rz181c7gnbm7 \
ojuphv2zuwanfl5uqk7vk5cxavfrbwg j h51o7z8czbmp 141od46ya64s s 4skz3mcrd5w8obatn d8uqqkk2uoes8gzk 11 -8nb0k8i9yx04qr5x qhphh545pctkgxz4 1a \
-liljqklpziej8jrnlvol0x4fuyr34hms7wh kbisw2jxx390fhu1qxzlqdonb9yx74wb0n4 t rom4pstr1go6rkkfxjggh p6joem3mbehvo19j4b9h1c 12 -fynscyoyuw6wdtifkci9j1 \
2sq6pmgeh9lzio524h91w5c 1b avvmf8g9aoc8jbyv8llv5hbae9ub6h9dx5i6gp347 12mp2fiwevjzgedhor33ksjpb5ldmw0uc9du7toq2o 1k -963e6ivc41js2ii0g lr2s3ql42qqosimdl \
13 -iiqh82cthtk1onzip522xht4blmyl3snhd 1exurw6kt3ie3pjeygm9ns3psudzcpjsg0h 1c 1mbrksm1hemxxa53x4yijmdjmz5xjh7lemvq3a6gdsn0f7pd4lrspd \
2658px9cgigbhobnyxd47e8pu48zncv27fijiuz5wjr9sfenv5o6oy 1l 29j7v2qjoiic5zrhpzd7slsspi9rvp883k @6,1 23 -19sn0f9to5isusay8y4dc21jlu8fl58579c 0 1d \
-la7ndzdfti8tmd3mbykm0x4l14phetoyi69yxbc6mobkxejvvhumimbb104z4jsto4 1lbodrnqzh2439yth6845kpx2g7sgqyqd5ow0wn3hdjc6ojqzvvv12sl115oo13jqhfj 1m \
-s2r27pt1t70f1bw2wtcjlgqjwgpm1qrl2s38vbqei0cbev4 6em1salubey5rul7dez03ndwc7ku1mhn81bachlz0hewxq4f 24 -8bdyjpfm3on8m09n3vrrdnd2wzbvpifcfmgwxs2yeov7ghkw \
18uaci28w7wn4ey4flwt0pjpadh1ubdfik970ff9t3dwek2ux 1n \
8xl7exczkznju7z5n1t0jws9gsy0ums8tfds48n2rff24l6ndqa706tw8kn4cbbjivdc9ngr63gpz8e1swyj3btdc7kj2mv2741kw \
n1yn0zzlgz0vaouvbv0wtob9mni7cd4dgp4lh4qhijleq5mizm3x85h4l74tvo5ztjess74ivf4ynnqex1pif41k9ntxixxf714s7 1w \
-gtmjs4wi5gvlwn0du6jthbif63tmp0wj3ytkrw0o93wwzukf4uwpth5nlczwky7qvc3ie1xsa01e1t67e1s8b2fyv0al3dusxdybk 0 25 \
-bymxmvdt1z56s6z0oyumi3zgyw3gpataq9ajx7g6yim6oly6d3ltnij1md02qpsh8eutkcc8o1vquhbdemkvvafpe9a8n22kkqo 0 1x \
-23mrvncdq7qa4qb78cco27iutyfravyrkba4a95oireyac3e8o2neo30tzeesh5dvgtuoyjuuy4455hi52hootu44jl5sijnyz9v1yfn31alu \
2g9uuqh4sgso1imi7m3eulxzxu7fo8ghyrixgftjd0oiaoyzw07x3ryg84bp60cvdxzlc52r064ryzw5cnk9seu9qxg4cemiylfkcoj0piuln 26 \
24t9n905eswr639v54475flu6fxzam90ijf6ftbyj8oeo93pbrgnogll5nvl7o8of0zvoy1k7rfff2j2worrqllwdfyxanpcqcuuxukg3natq8 \
24zsplw56fg7dbn8a8o6cp51y45a9qksgx7idqlkacskrbs4i46woal1r2z05fwtryn8t6tsr5ckebpfv8jvqky03oruzmcujdhry9e6tgn39v 27 \
-3uw9uchnitlku6cubr5cmfzt0xpmxoweksg88p4ikcmkprfvdof9v4h2nc3nyoxg1gafpz3tn22f92eiqns4w6hch4uc22x9snmdazrphj8wj7nepjb4 \
6r0c72fdtlpxaxvewfea8ppbc1wd4feqs3mit77gzv7mzff71ybknoce3sguq1240a0qxnsrq9rkth3r61z78wxlecec6aydye3ar6uxqtn8fhnj3ynl 4crpw1 @an,1 krd5cy0lv 5rexz1r6vi8 \
489jgq63sj76tjmcn3 pjuuwt7me2f6osbp4w @11,1 tivz87cyq6he4561gtufa6g8wvspkrfvzeo @r,1 eqw5zxvdg5xh7xqizppjm0yxjsjmnv0ijw320gq8hy99mlji8 @q,1 \
dt852unw5r9e5z434222sdfwvdznfdqyqhkv8kkfndt6i4x8mikgazj1etopfg6wuidkkxlggopkjf2r1vdxvzn39ivdo1lyxrn6kg @g,1 \
2x3ec50233x5lsg9lk26dz84g0wke6okx2eg1u7aav4jr8i9lieaqv2xyzcgqexbu9oaqdaim65pa6bx8iht2fntarvatq2sq0ks9gb8mcnhsnmyo @f,1 \
imnv90gs4m1ewz1uxj49sqlidt3v7t064cws752267yaircn9vy4f8sqi3tqcklqj53ny5k1260s5148ik6vjofzpfbtrnezqrt9474jdaxgw4p1591ax9ts \
42cxnvo77uet0ofek3dey5ammybfblgnvznjdubb0aa9v8jxew3pu2nv2d9s5ibdyhixeqw9p620oqckkkyi5q58hhb5bwz81iad66m83rchtqs3mgy6lo5vy6q5 \
9bhoyd9f9c13bqkg0jtqbp7hrbcvo5ujea1mmyccf17gzke33erwvwdz4vqu3dqp6psxj0z8kucdv4ansgl45zgv3dy5jyqvqfajjbk2whjau5rjyshtgog94d470ydc @db,6 -flaz7 0 -2i9g03 \
@35,1 9djgr @y0,5 @db,2 @1bm,2 -clzxb @3j,1 5xq2tb @db,5 ke5 @6,1 @db,4 f8ieb @3t,1 @db,1 0 @db,2 @lv,8 3bhmlkh1t4q2tz9v @lv,3 4ho36z @i,1 @d1,4 5v 5k \
@y0,4 @8,2 @22i,4 3m 1 @xf,3 4jkidp @1l4,5 @9,2 2 1 0 1 oiepr 0 2 brk83t @dk,4 @22c,4 61vfb 0 @9,3 4 4iz01 @17k,2 1psnp @mm,2 1w3tl @6,2 5x7mf 0 1 xysf1 \
@19,2 gze45 @u,1 7 2p7kt @6,1 4 1cq8vl @10,2 odc4x @i,1 @dn,c 5 @226,2 @bt,7 @w6,9 h 0 1 1k 0 1 8s7wvw 0 1 7r5juy 0 1 o @21f,2 q @x,2 e 0 1 3 @9,2 @bh,4 \
3b2ozl @223,4 @220,3 @21x,1q 3 @f5,2 5 @f,9 @21x,c @ew,3 6 @ew,2 dih8a9 @et,2 fk17b @9,2 2h @6,2 v 0 1 g @o,5 @fe,6 @21u,l @3f,1d @rm,2 2 0 @123,4 t 0 1 \
gjdgt8 0 1 1v 0 @1q4,4 8 @3l,5 @1pj,f @26,z 150qpg3 @9e,1 -1bunzt @9d,1 -25gf5 @4,1 ohbrx @4,1 34wqr 1njchs iy39j @6,1 -9eo95 0 q 9 @c,1 2fgeeei i \
-c5koa53j llds00w0 r 32z1pur1b6rd 6p24ofjuk2yo 10 -3oed7qpain 0 19 59ko8bg6p9hfct46dcyo4y83lchunh 4a2zhyc5al2y6rkehkz2ku9wdp2lbsw0 j 43b15mrc8vuw7 \
aysk1wh8tqv4 s xx7zu9ojiw4adbq0x 1zeutm2ybxncqdkhs 11 -1c54866pg1te47azl 0 1a -fyj1nrsrwavuqerlsmruf6vyukumgjmr3vzn f7r8a6llt9gbmggv4k2pgn7b7639a8lvcvls \
t -1wvmmheouz7p6crmywy8vx 8072zx4ygor6cggsoyjyx3k 12 -7vpzsxizd5r6vdjjdgpxtv stiasihugvimug2vanlhpk 1b 6y1yqfi8qt630lxvat0ujke1yw54mrsth2fh543v8t \
fcmzpsv4nc98v3ypd7iiw31x3bnwgmxn93t86x8k2w 1k -116my537zvqgkxguyv4 25g6nohhfi4l1e7xfv5 13 b3xtxdz1aahxlb2sm1970gycy8192bo9rq2 \
9w291tau8mf9slnm0jlonds82oph6cenzvnl 1c 1ez4mk41eb3guplx1pdjhn4vuyv8klqzs8s7hicrb9h90xve3fnj22o 2j1br2k82pbo04lxwetbryjtcrpevpeohdl46lrva21yw8ohs9djv7v \
1l -dwoukn6unydxkbn33xhm1vxuant59odgcg 3aor0lrm2vh39j7vc6j87sleow8hq44vzyjv 23 -2jwfxs585ednlc395c1kwmwqj76fw3viszcw 0 1d \
-c3fgaesi7f1roaukgr2anyj9s9asprhrgz6bjt9e6le5082hqniwnpmur090yoxpdavf 1r7vjm6e3dcci46opybugz5btml7643cdm7igyrw6c0k1zloyiwr5qz78h5ctuhs1baka 1m \
-w4agtelk4voqqhfzuh4ntfagbxjhlns7o7vg23cbg5hh46w0 88pnyfjw3o4je1913yrgl5265ghebkdxzxdfw2t6o2v98die1 24 5si2e3zx6depc4wvzkh2czy795hteapuc2dbeyi0p8dsnjao 0 \
1n pjjwxoh8am05mlzgujpukkbdlo1fpfphhnt8ia2vhwacjwp5uafoweczosueii8tye8k8n23l1xz75w1bqdr22z62h2jb4bjh4ar5s \
281qlgmlysispmmxeph3qxfry8jxof59wszaw4emu7829xayw9vb08i4xml6w3x7bl3y6hq6cxpbgpm5vdk9is2xg1dl0llvw1sjc6l 1w \
-i6krnz14a8po7miat2sx2gumxx2k0m3qgsnqotgspi8amcfabg8m2k689jrtd2szehkrb70mjxyhe8v6tcm07wzyc8y785v58wdlvk \
qokv5jjbli9kjjn4whp8z59beun851raxnrmpgvm2eorb3nmrafo2u1n7j2apb2fv1be5wq4b8ftkjdygir69cz5cgj077amolig27 25 \
-128cptnxtk9azh4vkw17f0xn0hzsgghans9rqusk1m5sxe2qtv1clb996wozn4lvnlc4kj1lq61fa82lahf4r9pjdn5ref9ea5vcw @6,1 1x \
-1qo35os0rskkj0eta080li6pdy13c7l1q895v8yulzn0ctceob1rm4ki39ga8a1xi5gn9m3abor2kx52c75qgw0dibcxsu0wosvr697dgf0dw2u \
1w4j1q26gjoqzdzu7x4bjslpjg4kwkjsxzthunar9u266az8i6jf90iemnxn8yk8b4uofj31lerpcjjmbxccbr5ozppyhsg1kdnargx1psknki5 26 \
22nhg0ui0kz7rbqeyeh0b34uqlontgx01en00xq4v1z3wd8jh7j5hxbbw0scvr2rj8y801gg5pxifyhmuzbivkihewl7gjnodnbts32ughqhuu8 0 27 \
-knwceoeqzl2x388ah6brwsp3pa0o5tcpoizk9a12aazypuvfebfad8nyqc9heklgb31p2vpthdnftxckdx4tglgvo0u6sm71uihxo4ifpgzjd0r44cji8 \
wq7rbcgdrq9yufm9rg3w56jw5megsby0yzgfowmarvv7qyj69fp904snqm0u8r94tsybtcbmoion67zc9i5j27a3li217ng5g5seukvnubxx4791wkd47 17q7779 @2b,1 8mwdzp4kwfb \
28cpk56m6ozk0 @18,1 me2hdb3b2l2ubmtai9s @17,1 2x4grtz7katrrgqa6wysxirfkirkmp8iin18g @u,1 1ys0xibkth0989d4v6tzdrm4x99bze4w73fn6sp0gfoco7ulmo @k,1 \
122vu4gwlsgcjiotg2qglvjocg1g0y5j5zsb1z67ppusto6iumw91azahyw1mhkzieuo79m52zm54nkvicvm69egvdut10q9td543474 @j,1 \
2td0lolas53kw8o5c3vojxi8s9w0nd7eve8lnxy8fqg32k3tz0k3q5i5xp99g3qmodfvdlv6p8dyb0k8eoi98w92hbs3zyk8am6sybwd7orw59yqdc \
2q6n9y1d5b6twjautacbofjnogv7eczu2wydb2puwbnln8vlisb3r0edz7u2iq9reheuzg0yw1k1xiny0sigl6luasi63mycgchd8jqmziztrclr5pp3cl \
76skztxj1zamfstlo0r51mhmo50k8j6p0cptnm6e645rpxxofrkp7xuea2m2dqnzqj9x7mfcoizk0tn8pni7w5ope5hf0hzazezcmhlu4b9butx78fh3fbdkow \
ebwnyrdraow3kwub3zu6km5glwv0sca3wv6vi81lz05uk1175lg8tig4zj01ur0tk6i9ubrvfwrvvjfkdn4vsu56mtsz81ijx3wmuxrltlnqwm96a9cachkervv \
vip8c43lolr5qyv9hfumh2n3yqccy157vjqhj0iqa0lgh543hb7h1hkfpymvy67tv1mu0b7mceyt3giphr3rqyuf0bongg8or5zpfsg6h7n2veytjbafgo8kfrxupa8 @219,4 @11r,2 -33m3z \
@gk,1 1abz3r @4,1 ly3fx 0 @123,4 -1d7nfd @1bl,2 @a,1 gzheb @ed,1 @fw,2 @fu,2 @fy,2 @fw,2 @fu,2 @fy,2 @fw,e 2z0u915d9i5j0ugp @fw,5 @fm,4 @t7,4 2p @1oh,3 \
@c,2 5h b4 35 0 @fn,3 o750d @13e,2 @f8,3 ijbn1 @9,2 c758a7 0 @9,3 @1dt,7 5jlj9 @f2,2 1231w3 @9,2 1on9p @fn,2 8ppuj @9,2 aa76f 0 1 553kj @9,1 b 17slyv \
@9,2 17sg7z @216,f @os,8 @o7,3 5 @o7,2 34 0 1 gjdgi7 @i,2 j @f,2 d @o,3 @op,f @om,s @3,3 i 1 gjdgxw 7 @i,d 89oqgy 1 3 @i,1 @aw,4 5 @9,2 l @9,2 v @6,2 \
2embg1 @6,2 3j6sbk 44ud8h 1 11 @9,2 t @9,2 f 0 @21c,4 3 @c,2 5 @c,2 1 @l,2 @16,3 @1c,3 @1o,a @f,3 @c2,11 @6i,5 @9,3 @20i,5 @2fn,3 1 @18l,2 25 @i,2 44ud6j \
@c,2 9 @98,2 d @l,2 3 @9,2 7 @x,3 @nt,2 @2g5,1b 61bp4l @1k,1 -h015l @1g,1 -2raq0v @10,1 dflnv @6,1 mk69h @4,1 238vp @2c,1 -1s7kr @1h,1 m 9 @c,1 1h5s0w4 i \
-1f5366fb 2mi9tl34 r 1ihsdsbemjk5 31wasae5shkw 10 oab8l 4vu2uv122dq8 j j6zqafrb em6rqu01s s -o2qvr52mz5p uldci7mxfgj4 11 -byed7m8ccq0h 3ryzbkxxwkpgxs t \
1bw2c0hsgxl5dupw51lpt 1zvtsv84o2ess9xe9lyzc 12 -6b874svu5gae5oc27nx 2ztqpau703m76ew3eeyh 1k -95veyizkiqbrq4g 2kq5lww5bhwg2tl1 13 \
-2rahoa588q3e79jo56dlrmwd1rqmcv1r 3c4day7semntuk13bxpnxfiimakde83ch 1l 3rf0534fo0r4xs1zgt29tsw7ical7x1c ax4hcxfo8lsw8d6ujff9l1olnvb1ajxv 23 \
-13cubdkvzqraqpqkt6mfrj9t5315qudxc @6,1 1d -2gy05s2zh3s9txr5oqif9bnp2nxglwkg3k5ypvztr8xcbk0 ax4im10i9imuvlj2bl5qj31qr4swdzdl0nxy8th80b1rkz5 1m \
-d7j6lqbro463hm2vn7zegjv9yhvdirdg9wx8h8woakupu0 0 24 -4g0fp2qpu3g772y8ov6ahaig1pk95hlz7ni71twxe8nog0 0 1n \
-1livt653ffi6w9f2px0gwevnk83e6mh7f0kzs8f928zy4qp90 54g2uld92op24eg4ez66dwfilcckwzaa0tvcdenp8teq3krvin 1w \
-2n5ujbp0ame48w1xc1m0geaw6fjtbzojf1dbgmdvmt51ietzwtpn 6itsym7ddx3wj9q6yeg14p4f6680mnl93e12l2hub23ww7y5mka6 25 \
-a77ju03gks2nzsdlytrv9u9svk2ogefcgfw1tj1vqb148m83t2 pm8e8yu9dfham08m2vuvxi5kypqwkwfe45cpv1ai831mhvvdl7 1x \
-g7rq3rikfa1dh59jgfi56964t74ycnz58ceqaxygfk6ih0otxjdy4wd1s4xc j19ry8j6gtbfbz4wd4l6g13fxc10w4mmbxswnr0jzwpec9usdmzvuevx573d 26 \
j69cb13xgqa0vp0t2dehs1v5uhzzkkl44997a5ep9gfof5k7kkpxur0ndkg0 0 27 -iyde3g0rvo2s10z0nwqbuc93b42ljcpugmlt7lbpuvswub9sb27vke9l73ur4v11rzupc \
xge93ern0z88pkh3x3sbrvuqial87mlhlkaxlcxkw0ock6e9lk7w6x7lcs5p64y2as67d dag081 @1x,1 87zb3udj 1cucskmaknta8 7q6gtqofyhpc8gr3 bxqk2tqttmc1z75s @y,1 \
qyx2khxanu1gp55rj8n984c8283ifkutc @x,1",
  "3onkkj0hy0qpr1vtbw0w0jo4qkh04ny63nsfvttc4njzxji8 4p2qm1l5bgmyy18s1q8nuqq81kbj68cf6rdqcafq52yhxa1jw33 \
1t0kfk1efwguk395ebxja7wojjmoyegc4bup62ej30wef3j0gygw @j,1 12xc7hzh0zbjpiveg5z77tngm81rvf3k9ghof8u9unwcmsondcz3b154n0u39c @f,1 \
2k28p03r1lr0ajme1qq3d3lo9gk8fuxbeqyy5ayke3n8zkcxji47b7etr8px5cjxvu2c9j32tc rzab4j1qwatkle6d942e5rsrfbicccxcr93g095awlfoabpyjyeihys0m4a1cqz5k2t1qprkn24b \
1rjlx38anqxnk96ma1sc6lvyi80460h27mv25c2iw06665rm80mikz9negmauwz9obj35elzcavclj75s @u1,4 @2wd,2 3p5c3 @2n,1 -2bbdin @2r,1 aarvf @sv,3 0 @2wd,3 v5d39 @10,1 \
-j23c5 0 6u9ncn @u1,5 31q33 @3d,1 @u1,4 1cxmmx @g,1 -427401 @8,1 -edgn7b @g,1 @216,8 8mylcexbm2irkupef @216,3 n8rfzb @216,3 @17c,6 5n @1fw,5 2v 5k 3e 0 \
@e5,3 mfdwat 0 1 @dq,3 eab35 @9,2 3p73wh @21i,5 l @e5,5 c28r5 @6,2 8iz49 @6w,2 8906n @6,2 unt9 @ez,2 mpu79 @6,2 21lr 1hl0g 7 4itbl @ts,2 2upqf @2xj,2 \
2j9nl9 @6,2 @e8,d @n4,8 n 0 1 4ni0fv 0 1 60y7b 8dvob 1 y @i,2 c 0 @2ah,4 5 0 @ps,d @b5,12 g @w1,2 @ss,d @v1,3 @v7,3 7 0 @vp,4 12 0 1 11 @vm,2 gjdgk5 @f,2 \
3j @9,3 0 1 6 @r,2 b @r,5 @w7,9 @1f,4 @wa,1m 5 @1bc,6 @vy,6 @1v4,4 @va,2 36y3lj @i,2 dcfd76 0 1 1h @u,3 vc2sb 1 a @c,2 @2in,6 @1b6,1e @3,9 7thnhp @9t,1 \
-16zh2z @b9,1 d33ur @4,1 1ieqm1 @8z,1 c5uln @6,1 2946d @c9,1 -33tb7 @6,1 q 9 d33ur gwmqq2 i -1becmcgvz 2bhl72w3k r gj14oc7ud57 yy7ga6kk70g 10 2d4r0s3 \
v2emh1u9y8e8 19 15n9rutugrnbsd2ojr4lihosfsl68h369 e3tv37vtmau9jiut6jqt6x94emrpfy8kjk j 1crwwyshj8rlq5 5hn7l9n4e737k s ytzpm8tw2atun0oj 4lh69w0l1jon8fsw \
11 -bg9lhjfzrp3x epiyh8uo4y6v5ekg 1a -norat0zv21svp856lt241bxbzs62tbhbgepqur xe758c16448k3bdgt6jl3j3sdbu4xm0p44pnnk t 217awhf3lr56npdpoc3b2ru \
rbdtnl77838zh4q9g5gklch 12 -6teil3tzqn3finv8ukpe68jh ucncy7k00zlzf196hy2evpuw 1b 1eai9swox7jh0qct0s4b5przmf71hr9i7rb99t6kcfapr \
4tem9g75nd8swb3liunhwvvknresqhgalxtsurwdetmyk 1k -w3x8f4nrmh15zaz7xfk0 29kda1zfj4sctxc4zi4eh 13 -yw1x9z9e25buqxl36p3jjz9rlf29ut23q14z \
1wmwflnqv6o5vd69sgl83q9ecd7qn7dyee8n6 1c 1f4bded6p64erdqzu8x9ts4rnxoa46f22milbm2ufwlb3yh34xsja3e9ao \
22soj0elfp5g00ot7lmdepzhq79lwo2t9reqidcp2bcsap61q7s3tagvjv 1l 14z369v3zguh7tfzt95wktmbw4glotqhtz40 bftellyh740z871mqrjcmdke27afv8bqedfv 23 \
-rs5z7hyx7fptm772w2r2z20o625yz78k6tq8 ybg7stvflc2xol4w8am1v4p66lvbloz774bl 1d 6jxd85rk82o0ctp723pnjdupkk76bcfw3pjzo3bn51z89wkrmd2g35lm2chaa4ebki04x6 \
17wz2v5h9tr7zzyr1ny3o6b1n8dd4wjunu17n8f7p3pedgl26t6k209l9thdwu12vkofwab 1m -9giucj3qrkrzvw1w8jltb0dvpvn3hf6vrgd0v5azsbm0udai \
1ccws43x5mbtsr710tmzn6n166ihg5b7bwlkkomjio9yrgiqv 24 -fle9sdz392gxi4bp4dbgl3k4vzrc4pzvko8m7b0vkx0yrnd4 0 1n \
18cm4zheda33g6gxq90yw86pjpl3892e1oqbi37tmi98blpugfbhun8tw8k7m7rew3ko64in19ruzuab5iyblwqyn8vc2g13t8e6tpg2yo0 \
36i38oksmaw74x0dr732nadhnmj8xeln8qnj2cf4tvblf1xzoieh8yn49d0b9bzaj07c80n95u4xp0lma1x8in8x91keg9wt2clsth4yo6h 1w \
-2ay7lkr59406bx2gcebycq2o1jiolg2m1amgnbegul7v0hjkruyyuxr9m71fmbvaqiyeoq5ampdc2jt0xslnoqdbjjcd1jxbriacqq1hc00 0 25 \
-3ur5swtbkczlm1h0fjoo5cxpurlzqpdguj9zma3w1qztxelbyhpjfvl450sfoan9yeiyjdc7cxtz2rv90t5ntj032w2b0mxfwnsuu7yf4 \
m9imos1kc49dyf2oadlij0mfldqqhu7ip6kpgexxt395xdlxrktcqqhttj26tbv1p1fdk4is4uyjv47bydgnmiqgrayt5xdngg8lqbyqp9b 1x \
-lcmd8cy90ttd8fw7n7ru0ku4tgsheuh2d2vehrub6do3ajn22qznsjjycn9rz9zeav3hpmgm2c1hknymcqfzdx2cof2n483q9qqqvdxvgge5f03fmi4 \
ouolwinlzw6500y07pb3fdjp88bze1n9e0inryhdq8y0x3h9gdx0ktt0r7k5ti85utyp10q3jyxgfb86p77t6agyqrxkby3u9mms69wmoin3id012ad 26 \
4vuu1h5t7x8230sfmxp7krgp849e092fy10x2p7n24uzeicb6uenion6pxgnsz0ghemweu2co5y5djpftbiv7s796q8dd35zhzdrs2f7au2gleoz250 \
4yxpzaxiss1877e01jgma9wqn8v72t4nh7axjzp2qul7dthuovl045ylr1ifkaufkke507cf3zsahgn8jfud19alcjzigsf61xbr8gdq4wj0p9st0gh 27 \
-1gyedyr0bz6fglrjjzklvj1ybme1oli66ttq8f25k00krga5dzagfq3mun01zys4pixrr8bqa2d2d9ys2wscpdnyk78wrcuw5wm404gc1hqgrqvjjtogxojl0 \
2k95ueu7cqlyeoi5x0wwt5ph4azmhpjxqhcwr2h5pn2vzitmj7snd9fr7zt53f6uat0j3n5wlmxkc90ep2uu2dni3lcennna9aa7cyuzbdzhcce7jai4quupb 8gbdd1 @2h,1 k0exyv07x1 \
1xwewkd54e0w @18,1 cgdn5jrekramoojqh4v7k @y,1 hsjje8go3118st7bvidk1z3ve7blrgru0wfsw @u,1 jna613337oh0tvigv6b8ikh0wphqimcqr8rp4r8oo7mmwh91c @k,1 \
cizvjabnmeuj9zm2ciyaip4qzobzf4cnoclea848wib3ytgw502wpb1t8nvz2eihkdqg06pd0allrdw8rnqncq54lohpje581vgpdj4iascg @g,1 \
jby5z4m48ohds3pshgamh73w3t43ge70b51fa0xsxs7osiscpk1oh48064xl4c14hvt5oq1vwsvms1c51cfnp9wclxg002xixc1au28drz4t2i511tqn0g \
dql4c1jxfanpgpddq1wfwblks2wzkxzvuz27l49zmgqhhfwtt0sla3lgxuz8bcfofxjuej6nrzxy1ob6sgbb6r7019fiktrtzs4pgiw3c1z7z6g6efb7fzelnz \
11rh6jf5yzq5tf0svvp01ofl0k1optx3qcce5exfldmiu7p1jdeczqwnsgc4g8g22bspql2qvnusfzu0o31nr6uq2154jg74bi9jv8pdnatfohdg01sl5c51aia8ydc \
lq7m1xxqtk1h9f1vjnxahscm2qxp9fdyutrnyzfrej6atjltb4fttphybl9hu9yp9tpub24kaveqwynezyhwue82a79itg0nfz5jlzz3vfz45bbxdgqfukf0sl5rzsr \
1e2bx14tb6b0rgsjajr4005fi6ss9ho3nyksnoz40t5iy5pl4ed6zise9a7vyjdg9gjhpbyhb6kan56ikd8bem2smxlmmot7ewcsrwka07brke8ps6degvhm4u466jkuk0e8 @f8,6 @3bl,2 -1bs9fn \
0 2rygr @2ge,5 @3bl,4 -1edc0x @3b,1 k163b @kb,1 @f8,4 0 @279,3 @f8,2 125h5x @f8,5 @2um,8 4snamfyypd9s3epff 3iv7tu0y2tebkiuww @2um,2 14fbuz tro8w @199,8 \
5n @ut,3 @279,4 19 2 ag2a5 7fx28 1 @eq,3 cign5 @273,2 ly9kr3 @273,5 muex @f5,5 hziub @6,2 sbavj 0 1 7xvy7 0 1 66fzb @fq,2 gxmbb @m1,2 8gt5x @6,1 7 5mvqn \
@ez,2 2ooarb 0 1 jc9qv @1mk,d a @f5,6 7 0 1 gjdgws 0 @qd,4 4 @8k,a 12 @de,6 6 0 1 76w1uv 0 1 9chf29 @10,5 @9b,b u @6,3 @r,3 gjdgxd @a5,5 @i,5 82vfw1 \
@2h,1 -19mcdj @2v,1 nq799 0 egjr 4rgu8 37b7b @5c,1 4wfkf @30,1 -8w7sr @8t,3 nq799 1731i7g i -ry0zqfj 1bvdo89s r h7sm5tdred5l 13l2sih5xw6ww 10 -28nif4yxc3 \
0 19 2nwtpa0b1t4dw00rdiv27csj5m1l59mnv zy5n5d4vb2r7wlde5e8idmwphy5njknj0g j 5r7bn2r128wb r4knxnu51ko s 1jibww0a0y8kx9tat7 5lvu4qrkku9p5hxc0 11 \
-1i24wiazb5de4wmn 1vam1kx6uy38dtz40 1a -6l3rg4fnkbh3uj56oitbohrpmk0k6o0grhseoj 8qajb8ml8u3ydafinvkwijim8zzoopnczjv280 t 14v2huh4no4x4aivb5kcen \
9oosfk48213ipxsgphy16o 12 -1ssz1kt06q7pujn9r1hpe1 41abuhdrcuggst2uymh6hs 1b 6jsb39j0bieaekbrzsed8xuu0u4e2pjvy74yog01s3av \
enragprhuvhhzfb3d4ipq8a8h0aqpic4munyphzcxhfk 1k -7wgzjfvrwz2jl7wzk jisn1a3rg0v5cft2h 13 -muongm9ginpgjux02iditk76hb101kif0x \
2ij9d4b2lx8yksvnrkk49tigucn0bv79pr4 1c 2bf8vlqs43yrsemeeur9mziugsba780i46af2salcqbr2ifm17wg36m3 43zp9jv1xkczhd75n57y3woaqy8u48ptb8dlfssnpvecgddga0tr0d7s \
1l 5rmfsolf7z7v3vy1onmq6pn6u44us3c80 2tuo19cgfnwkwehm8immt1p9y57vvclofh 23 -22bripyned9ikd73op7iyzuixxbcykn400 0 1d \
1gj8utus7qgx3t1rkhgmusv0tarb5oiffgcij4j3zl5vbb8iutoezya2dqkuucnlmbglc3l0 i95ytwr6e7d9h7ujcrhyvgcqxwxc6jxxqyn4n787wp8asb73dixzzwyky3ps36lpb6em9v31 1m \
-3g92vyq3gfa3n4of26pxq1gw3f3zyvek8xlg40ayyobztj5kw fea65s5zr5skid8ksyaonfll2sn1v2c3dhks6psu619cndodj 24 \
-44hnmnn2qhr3pbkz0wle1js3jtm66jr4aecrdhmdsd5mdx8u80 k3na1jrtogkarza75sry6ld6ine3fk1sely4srondvn7iiutnt 1n \
3ovg2f3sj5lkllo18nlil5iu02fdrq4sl9chlag01hgn1u16sbwlfrosgrk79qgyif8122ibss3p5zsrfeqzdi9qwtkblgrj384iyyl798hkw \
bhot3hr7gpd12812j1zz7qq7q2vh5wmw8cbpvefpi1c9d6rcygmaa4j83er1l2dj0zo50ic7juih22hzsvhmzhctu7hdgxeat3s9ghcr23k33 1w \
-7s5xsgpzhcq4ouh4l870j5o94yl3mnbxyxvnaqq990pgtxcmuxs4l5lp13acfqgrqvg618kradty1c7xqff6df2e9vuc7hnue62b2shd4z8xs 0 25 \
-1ttrv7bz8xme1iklpryly63hgu83kp1xmyyyqw7s2upj3c0vpbrejbrweqkkxrfomdkysxagqxxmhrjk5jp6jism05nrsg03lquclxahx4w 0 1x \
-9j9lv5zdubwndsuity6w1py4spk3n63258x1b6hge8o3zn36ytcwutcklfyq0axqyrpd60pe5iiugpjv0eyaj28lrgrjzwzigs3ep589gxvui1jgkfd7 \
ad5i6r5leddw2yyqs7ln9ec7zngqee8y484kam56zh7g8cbdckxdjedpc78181dnx0a7ji8itetejfalhkdlo2iouueoprwldur7xl0vcrm8slwd8fyt 26 \
b4gmgttokjyprx64rq0goiqh1txu4n0b8armuubs37443fpp8yts4zweirrm0t94ibnfgly9gsc8a3x4tkkqaoran9pst26omismm50ziti108kf2w74 0 27 \
-l6su17nnwsxwpeyvps3k1j40heix1e038iebuhmqw1j08nwa8535o9f5qb8ykwwod6irbqegaxlk9xpk513f8iutgqb1z4nzbca0xxwnv65qy0t9vc2xf61cpw \
xq2zcccnjg1qo72lzkywrqra06d476j17c4umseg29d9pj0p9lvc4zf1wgg1z1utuxex2cevf9sjxc5u6pec4uwjpo30glec6w9xjl98q0sezmdpz1g3tppui7 arrdjv @2b,1 63q8zh2a4ur \
jsje98kyy3gg @18,1 4m5rbgjq9qu7d9kgzk @11,1 sqtzlrgfp5b1169q3068lqnbe1ssrgyyo0 @r,1 6bih1kyn0f9lj7bgnwn3os21wedlsjixk6jpvsunba4i3yrc0e8 @q,1 \
57gsdpyfr134001tcc6sr11b9rqv4vkcnhew9djkrx0z5b3f214ynrszetkblsh3lcwjztydt19cv24q7f7i0li25sap9dj022s0uxglh0ozy8 @j,1 \
189n3wftj8s24lqrpm47p34tdqn941ft3pg3kyojv4x6l0v9nhsm0ws7xu7k5u3yf9q575258w4e0o5fi5qmd030tzqueodov9sesqwnj5w8crgauvspnhmo @f,1 \
2glf5ptyngux9ai3w5u1warkba3yz2c8q63vdawg1u88hy7mgme33jhi7sn8g7exeutxfa2n6i65vph52nk0y7am9ltpyxwnj14a22d7a981us810sipjf12cw74v9s \
sruz4gkp2c6mtvo1x3zc9m4vfg6sove2b54clrplm8il0wr9yi9snkfgspfzfwmcrto028m61amda8pfmzy1ie035jpgexo07htnqhp0wxmoasi1bzbg6iix0uvyey4ot \
1s20aej7e7akz1nbcfcq39a8d627eu4ovbcn28tqn9izi5gluy3slz8u297og8jdi4otwwd6ycsfrhocr0s4swr530lc09zj2wsm37gsamuez262t260on4nltoznnqqjvq6ps @126,4 -7az3ah \
@35,1 @23x,1 @2x,1 163zpv 0 by2eb @126,5 @23x,2 -n7hm3 @c,1 amfr5 @8v,1 pfxud 0 @126,4 0 @33f,3 @8v,2 @8t,e 8kl68v8aqypozbo1h @33f,3 @8t,2 @8j,4 @8x,4 1b \
2s kx m8 57 4g 2p 5k 4q 0 @to,3 e1o7d 0 1 zh1tf @uo,2 @3jt,2 1 6z1i9 0 1 1sssgn @5q,5 blt8d @6,5 4kp3t @2fw,2 @l,3 9 @2x9,5 @v0,3 @vf,4 @o,3 @og,2 1v \
@vc,5 dyp9r @c,3 @i,2 7pant @c,2 z5wij @6,2 33bnl @6,2 9261j 0 1 9c2qf 0 1 9c2p5 0 4 @l,2 7 29pir7 0 1 29vwdp @8b,8 @2ie,2 @ip,5 @ab,8 3 gjdgya @9,5 \
89oqh5 1 5 @9,2 9 0 1 8 @9,2 g 0 1 23 @c,2 3k @9,2 1oendb @6,2 euysmt 0 1 9x 0 1 1s @c,2 1x @c,2 19 0 1 g @9,2 c 0 1 j @c,2 @13,3 7 @a8,5 @340,4 @f,2 4 \
@f,3 @6,2 @i,3 3 @9,2 @ls,4 @c,2 @o,3 @3,3 2 @f,2 @1gt,c @30,3 @lp,6 @3,i 5 0 @1on,4 @3u,6 @13,3 @1l,3 @l,3 4 0 1 b @c,2 f @6,3 @f,2 x @9,2 @53,3 1b @9,2 \
5l @9,2 91 @6,2 4apvg2 0 1 7xxnyp @9,2 l7 0 1 3o @4c,3 0 1 17 0 1 u 0 1 19 @i,2 z 0 1 e @4l,5 a 0 1 h @1o,5 d 0 1 6 @i,2 @20,3 5 @6,2 @4r,6 @3rn,4 @4u,b \
@4x,9 @39,2 2 1 @7i,3 @50,5 @l,3 @19,3 d 0 @3c6,4 i @i,2 1v @c,2 23 @6,2 79 0 1 gjdcs3 @9,2 1da @9,2 bn @6,2 4n 0 1 1a @9,2 u @3f,3 @c,2 @7r,3 @16,4 \
@8x,3 @9,2 f @1i,5 @36,3 @7u,6 9 0 @7x,p @80,i 2 0 eo19bt @bw,1 -7i6j3 @e1,1 -3j70hr @4,1 dcgnn @je,1 1cpol bwo3k u7s9z @br,1 -dfmt @6,1 q 9 -e4s1z \
3rhy8o i -r88mo55 1e6ncjk0 r 5c3s5egpkaz b7d13wqfpc0 10 209m5t 0 19 -8vnlelrgkb f7uplg1fn5i1murs j -cq0bwyphkpb 2992dm9f8kg s -gk5zf9pnyot6xj \
3mm2nmrmnttslc 11 -np5d2sxnh q4exiybqd5yio 1a buizf3k2w68az9az 65r1na3p3z6y74xqzemt t v1gfyh10lr3bchajog4h1 1de5fl4mrdg0nxfqlmqzvc 12 \
-1eiaz9mi7xmfdj4nasuy8z 5hklqcij1hs2npqyeizzhc 1b kqlim4rvac9tn8l5xub765c 22jglc1z5m0fxrmjd01v8yskajmhd 1k -te763a73ojmpm7v9c 658amoevwmemoogovt 13 \
-104qzrmgr92xnysho8sstjdb0zioor3n 3ieuh8d20jjmfs7our9ndy1wt0b4ll8g 1c 2520bhdo6kj7bzlrvjobj2pj0i70yrricqrcw 5zmka1sntnhgkbuefc8751qvpbmfrk0j0gc57rdkwr 1l \
69n6kx79f1155n57dw1yychew2gohy8 hrynsql3g8y3cekxkpjlncn6butc1ar 23 -1xwdjdi7a1q3m8vm3nn9jbb0patw934 5xbjxkv15ezd44uz6wij7s7q3y9s0fl 1d \
-ehpqabnpqlwectot8dwpt43r9nluofkoubtxwmvgd2aa6lkjvqps 35wfqhbstn8oscdytt7zvulaqhcwn0zobfwg830o9alg6ctxih3m3 1m -wcbh2xfa6qat0o03xzaqlfci25p9ug51x7wso1gwo \
14ovniy5wgpt2sz6agjmt4ub92fyi3twabjsvtqk6fh 24 -5x1w8vd6pj14ej7df8po1wo54466nwhk1ip1qlwwn4 3e2mykuhpe5f8exivdmwfeixr7bvibhouynenh7ojaf 1n \
-16f7r0yumwgc0p3syhshrsuw2vvqxbc0to0tob4x3wmuyedfjs6ep45woomf9oemivlm2 4nl4bmssjfaokxr3dprwauj6c0cc608mw4t4g2rcvd3b9qnxotp6wjcxll1o1u98vnn5n5 1w \
-1qs3l1u1amsag4khcfp82ci9e451hjvrfqonyjo20vfzfqb2szd0hbanz9srogf7wgvegi 0 25 -1ot6mmtlo0k7av4bpm8mxdzowlxnq1tuwrwp37c36muvtrm1hb3slw8ilhenn3pm4jruff 0 1x \
-zzvp3fco5jp02y9s6pqgxw5cf99yomsskyc5ti1gbxykcf0z7hs7p21in3kvlmcih99a2a2tma67wabuo \
12998araklbdb4pxtzukdn9le92egq5par9vvfwyg6xv3n8naasi5g96dpw78rj7643zqor2je0i2t6qap 26 \
32cvnleye357gy6i9vfsak7zmknx9fh0ohswq1e70esvo98eku4ue6srp0a67b2m9dwwovfpigiyh9948 \
2xxxvaenqk9bxldoglqhnxyvk2ycd37hfxzoklx40j7xieiemzf8q68sqwxsd70jurzza7mckgnjlmo6d 27 \
-1zy4j390nfrd05qc7lyrvcz8hczq3maaix55fg5aum2hd40o8vypnmh2rttgy9q0fpu2yjk8nrldziy5gvytfmjn8 \
3k1alz2ci2clc40idvlinotmctf8jnx286mg77dl0fyqp65xa2fsnwdwz7en3huv2qbzxcgtjpd1gzl3l8hnc9qeb 48fp0r @hq,1 ia519ibj1 15hxlft8ktts @18,1 dtor9hewx2mxrljklc \
@y,1 1kaflvzpuvd4x3u5tdusowvgv86b2sjk @r,1 go9hzcrxev1tlq22s42767v859fxqqmk9bk332qbu9s @q,1 \
1laqyzbca8xtlsvmmoo5qjhavgvv0jbjgrd860k5mx8ogbq5xjiycz0xpi729c124gqh6o0 @j,1 \
2mbbilybi5ra6scej4pknoixl16z9b34hfx3abm1i83kysjs21tr2sqqzvujscggtu9cb3ia496fs40g2dc \
plux70gwevbgtlp9z4axjd4gyonb4s7n8iw1fvilosjqmtzgevyj6h6lfvq7wddey2edvakb52lw747x1p4o1y2v \
1m4qznkfpix1larfks9orls7m3u1ccbz60daopgfit45q5auljr3xm7xwxw08pqxxzapm2lkugdxdll5oswbp6804ncow \
bysogbsspksmjrq1issnrkocj562zqyn7zfqe6ihda6zv1552xchzioiowucfubs35ml9o2w66cgjwbz8z9xnvytzcbkkh75 \
r0r9eeuom9tyi96vff8uuho3s7efndtr51i2zb9tj0fybpizb8w5upxfwj5fvzy8yc5gc68mj9hj0mdx0y0jib6jw9p6a24upczk @rp,4 -j8r6zr @33,1 1k2gd evu4g -adzxh @iw,1 1k2gd \
tro8w @43m,4 -4ikazr @y,1 gaqvb @a,1 -3re2h @3l,1 3rk6zp @214,5 0 @43m,3 @2n7,2 h1k6r @3r,1 -9210ar 0 -2at5x 2dqf4 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 \
4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts vrougdift3frqmal p2pq0v2tpr1t5kcg 2wtc3xf2nakudswof @7,1 a8wzef @i,1 @iy,4 @173,6 \
@a,4 1h 2s 2r 1 7 @gk,2 e2a8bt @1e5,3 @gk,2 @ib,5 @434,4 d1kjxr 0 @f,4 2qzpuf @f,1 @3mt,6 @3nb,4 nsc3p 0 1 5ltzl @10,2 4wm97 @f,2 xfdd @179,2 ozbp7 @13,2 \
zz0v @2f0,2 9tlzp @sg,2 ts0kz @183,2 117lnx @21d,d @1lt,5 @1lq,5 @4d0,3 44ud78 @1lb,2 2n @f,2 h 0 1 @4d9,7 @1ln,11 p 1 gjdgxr @9,4 @2f0,7 1u5hvr 1 t @f,2 \
3pjgam 0 1 49y06g 5ighn9 1 15 @9,2 5 @6,2 8 @6,3 @r,6 @c,2 2 @c,2 @13l,z j @4g0,6 3 0 @1b9,5 @4g6,2 20bgu8 0 1 6hs4nb @i,2 7 @9,2 d @6,3 @23,5 @15r,15 \
1fk50w1 @72,1 -3rjacf @6s,1 32fpqx 0 1kmmzh 0 hx7b3 @7d,1 1udpuh @a,1 6jjj 0 q 9 10t8kz 1zi434m i -vp3c5s1t x3pw44uo r dilr6zs4qsr1 2qjle6y4i4b9c 10 \
3rd1kp 1d9sp3h2925mo 19 ggwgg6v92dkkqxqh1kw3malq9tkj 8vtu8s3ra48smin9pdafxbqnzbwoow j 1drpc4478gnn4z 7oa98j4yfa9jc s oyvki80qy9h2jvml1 4khqsp30y1aj4lp1c \
11 36li0jgx3xt reygs6i5o7r6rm68 1a -11kl7iyge5v5660zpp4r8tg31hz10c2zq3t 225c4r5nmcvbpwyc7qnk5bw08uah03bkz5s t ex1g24hbsngifuov2vqepah \
14esfjqn1zlk986q8v0zalz4 12 -2t3mb661nr71o1f4nes4z9oj 3d8dan7x5ysorok6ql2xvtxc 1b er8v1u3sz2uj4a7745fitu17f6nnpfqk1nlmdcxnd \
1inbk4dpq0f0ola5x0a546vzzbiwv73ajxcwcac0cg 1k -hpfwnqpwbjmqngctzpc 1vvhkondgeyrw0wjaizv 13 -7xw4utl1puh9ngnios8bdw5fhgcjx0118or5 \
5rveiknf8j45ty69x1x3mzt33bm7gqkhllzo 1c 9qtf6yrs3vw2bbjl9755yx2c7rjsl5q6bvozxbnf3nmt28ehjp87 xqdrcnd0wzwl1tpyy46eo9va2anfnmnzffkpw2pnbj4iwlv7dxjb 1l \
4xvnguokskq0vtow3lsl215so2pu91kun0g hbm7jpy9plchhuitr5rawzf99yume7pgstz 23 -m1febufkbb46dipy0e16ydms5p79w1e02rk 1fyumn5ut4s1ghjkh9h9wqy9rtwjv6n4eehx 1d \
z1x6ixp7jltuafmuxs9rrd5chgejbuekev9p7knvdu6jqdukikpjs4o0w756dkoqgtc 1t3oh7bpabiyne64b1157nahlu7xxcp4l2a88cdtyes5udeqjflpbaafpmg0cmxeoo3z 1m \
-9zdxwaj5ammhwmchrk2a1faxcbvlnz2y02neo2hzoc3cob280 1c53jx2b05mx6na4mvn1iv6pdwyjnyk9jpb32dlc99frem5ffb 24 \
-n3l7kldbgtm91vsft2f8iz8w6taqcedw3ykk1azrg8l708d1c 0 1n \
42gw5yduftqsocbj7zm8p8wv16a75qjwauu1icz1pv5b1tbd344czvtbfsjvhphg1fvma1lyqffz2j9256kqxkq2hg5xlm3rsr9c \
cbm8now8ith6m2h9crc4ehnnx2opwo1k7ra7kpo5gua0h4p051rdwsoj44r4du3gd2boudoll58dck9nyd1u5ljlz8suvfzq00f7 1w \
-7y6qqs4wv6lbtg2glui1dvpued5hv7x5duh24lfho5lk5jynyqrzs7pogebwxouu7hbyauqog3voi03aiobweoossklmdh8mrpj4 0 25 \
-11ngpfu158ejv4hz9d7df239g1ts2cw3oet3w9ryb59n04kzposwogmoz4x029j9tf2bjt32n0osmh7i0gi39ue4b1rtz01fcw 0 1x \
-1479jab0733e5701ns4zvx5mrxghkwd0ihovcnc3zixgq32j6igkazuh9rhmw7e34vbxeods9jpc5pwvxdvd2x6unpgazhcrsi1tys3gfalm \
174oytipv7rvcaca8kur0ym0zas88wefvfw5w720w1128g8dn5oijin0b3cyh0v3q0gn5c3e8jzhb3l37w5909mremim6w4pg1ysobbi84bp 26 \
8rnf4e0n8uonl54je6hik9hp3pfizz97ub16270xbo33n4n4g5c3ofgqwsiklzayeqt2gcyntm6ie9z9nlzixe3rk2jmbdk72wsaqswdvr4 \
8mje5wjkn5ko22gg465elblsnr8ukvorvz8dn0ekt07nag2q8c3pi4lntgzp067y03btv7vnb73gmbf1ktulniya4i4fs0xw0e5qgnwg0v5 27 \
-ddt7zmy0vkthavq7p1ekcyl9mjid1umnxslc9s42oe3zko3hiwda0l7bdi9zyr47i8musyd8avdo5udhup3ocn2j3n5q0atnry8dcmqysh5g46800 \
krios0lugf2tu603i1pzk9pi41c8e8c28ls538sxqc1j63abh4ak21ytbt30lk5kthji1g9q5usa017t3j9ibwkb4scf3xaz9s3pkkbppnwplp4pz 2z964ox @2j,1 1zm2ic7umyx 2mlouwl8n5kw \
@18,1 6j1kh9nimutg94m3gvsw @y,1 et0wo1p2763rs3q42lxabatqwp6nisemp7gg @u,1 ba7asgc80jeltk4d5o12eu7t4mt3g2ezfloo2pntht7jpd88w0 @q,1 \
4fai3yp7anm04lkyad8vium0lj6ypxuh7h6e623si6rbulousx59rik6m4ydno2hfdkjssg7x25v1nz2psd7ejcls0wks8uaqzmrk @g,1 \
1k68n1arsqwsgwwekxbfiq1t5s8ialw09ov7lraojcuj1xh7na5hw5v84uw2skgwqhbhd7ixly2fzwx807fecf7rfdukxvr8vs04scl5rso3jls @f,1 \
1h4yuun9mngjg0gnj5pqg06ktirqnasokytuwzyg4sab4ae2ngf9n4fc91z6pja0luvd49dasft472s1uzqnj82c5ouzz5355ooq3d0gplai39kd9c1mo0 \
13py5p828nzgq91a7pfu2tjxhr9plx9rzwo4aevxtyw40kmabsko4ahzbe5lzisopq0wzy5x8wupngnou5o48hly7nsz2j4j6htrquqdj3li712lzfqd11v3t \
2mnkvinuvnr6cyddvrjsze61k2raermsavtlbzim99ud286yruhvu6pm2dw58z04ncmfyawgurqiqnlk0mjs3r67mmir8xiexb02jx18zcm45ixl1fxj3vuupquio @db,6",
  "-gaqvb @31,1 -2ifk5v @4,2 @9x,1 @db,6 -1k2gd evu4g -mgqpf @3d,1 7uda9 @2rq,5 0 @db,5 2x97 2dqf4 @db,1 @g,1 @db,2 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 \
1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts 4f7z3h05db1r3ff 3ugxv59749uqtj4 1izrb9ovcd1r0bx 3j2yaab8l7r1lua 71wyt 5yc1s @d1,4 @156,6 \
@8,2 @c,2 1h 2s 4c 1 3z @c5,2 hjqld7 @wg,2 @bq,3 13 @vd,4 2 @1r4,2 2 29o90j @f,5 rtgcp @2f6,3 @dt,4 3 @3sy,3 @wp,3 @6b,4 @16c,2 10jgj9 @9,2 75qxl @15u,2 \
8eoz @4hc,2 10cq89 @9,2 j8kt7 @o,2 4t587 @3i,1 7 uuah 117lb4 4 2yu6rx @9,2 2y6uqj @49o,6 @4h6,c @4io,3 @1f,4 @c,5 @1tm,5 @g8,3 3 @2i,5 4p4xxx @9,2 1ff453 \
@2l,3 @42g,2 n @u,3 @224,3 @2h6,2 b @1o,3 @fz,2 @1um,6 @1c,6 @1us,6 @1uv,d @3,c @3wj,11 @vp,7 @1x,4 @2f,2 @2r,3 r 0 1 d @2u,2 gjdgfz @9,2 25 @2o,2 1r \
@40,3 @6,2 @3f,9 @3za,4 @3f,3 @i,3 0 @1y7,h @39,1a @3,c 3 2 89oqgz @tg,4 1jte2p gjdgxy 1 ezk2rf 0 1 13 0 @23s,8 @l,2 5 @i,2 @r,3 3 @6,2 @2x,4 @9,2 @1f,a \
@i,2 @2r,1b @3,l tc91ot @5t,1 -5hja67 @4s,1 ljiz 2z60w d40k7 @5q,1 2o4j2z @5g,1 4pmgkh @8,1 -gt97 @c,1 q 9 tx4cm 3cbudj5 i -1depqkppn 1nf6k0k8w r \
xvkbymbygnj b205l5mq2ghs 10 -299w3l m40b6b9g4wzk 19 hr5diy2o7qyndzbgvtg4qkt7mnl gti23ap8rdaio7vlis9ax7mnl0ya8 j 69qptn4aoeo31 16vm579bla19c s \
fhv2ipsd7t2mkisw7 27rypsgr0n5tnyp6o 11 q4avc3szl13 7dx7pyvu257evvny8 1a -g93xxtupqbrnxz1c032c77gmqg5frgqh t4maid4lclyn2bxj7aoy6xv6xdg9sz4k t \
3kzi6b8se6nssx8ume3v0pz 6hsgc675afc4a0321y1uy1g 12 -borveh0vcqvsxfzys6gzzmll 90piowlxchatxw48upakza08 1b 3kk676jaryyy2us77upwv6gpnbvhgk98zksltvfbc \
az70zda8w0c5kbcrygyhcc9oaw7n8tn2evkx6hu8h 1k -xotc2ue89pic5e76rk0 4uiukgovfiaqw4gvctsd 13 -wifihlxyzb8kv05ic120aqmuff3iqrz69829 \
12sut9mlqurtqvkxx74khit5tuujlz2cfaq4a 1c ehhc0a721k1kxwyxlkuwqib8qgzf9mtxltklylunbyyln4wh7zo5c 11s2a066lzy8e96wq0ymzs51b8730oqh15iio1nzdr27n51619mqvh 1l \
t3j2orojeu5lamyiti3nvq4jkmp3m45o45c 3vooiynrvvkz35ozpwuujvps6onk73u1j2m1 23 -25qlq8cuexbkgr73wirxvc3pnwfgsxk67im8 0 1d \
mvegmhvp1rxuerqh4kix1mmp8b1holzg4tqitk9vdtonmz0wcej7rsw5lmh788ka0o 17lw1vap4qtqtp48x88pye2j7e02zkv39uthjepk7wqfj7kzw0vwcad6uf8rquduw05 1m \
-3n66y4aa1tufcv001l0a08mlv9ib8oegz2dzs8vvwicdoeq0 enoiufikuvh7pj7rukzogjo2fg4aaugzko25oq47trcyt7mb 24 -1ndv73k0l94mfknzhefw3fjlab53df4uft6g6o2drl7047o00 \
4h8hraqodfm9csvdicewh20cqpxb5bb6vbcnqjzae3cymxbtd 1n alr9maks22jo2huez570n9kf6rxymuvqt6wgx32t5p94dflihebk8x5gt3fng65up7ode7gt888yikdol7j9goq10td0lqlp1c \
159s59x9kf93gq5ys06wlqpy1yqq3634qtbon76h165g7f08d949hs25wvo0e2jhlvzfoz3n3q2iwch7ofh6o7nvwbgq5s2lokj 1w \
-ofjep399zc3j0kadwae6un4aijtuiuineymny8rhu7jcysn871g1li157q4li3iswx2jb2l1czl50s1d3v3p6h3lu8ti7ha0w0 0 25 \
-2xs7905b2xsr50a3ajwn4wgkzqqh0n2v58dzbhq2tc53sekxz2x4uklxv6np1w3lrddblw95ou2pxtm5ybnkvytuep508xkw 0 1x \
-2lpp13gtszat6cmwr7d8mo52yrfqt5xlyfcjwl8ibx562fn7rn2afn4ckxb2ksf91c9mvtvkhg5v655a97pkg8uy8zm16l8e6v1vwm0bnk \
2jlyrqbwib96ketieqnfspi49qt6r2nlaxshvp4xv8hc5onbeqda3rfkcy0iizi1ep45ucueq2yc0fdlgdkz775z11in7oqo461nq45v71 26 \
2u8810dj59xlvdq5li91onhe99hgmgp45z6742b7pomt97jr7vknbgtq1qkb7ejfwkq5awisli089bbsboq8tzufrombnctyreqp7zln9c 0 27 \
-1x4opyhbn14q70bohj72fha982pvbganmoafk3xrl155d2rynwtqfu00ftyqp6wuu8fkxozmyxx06fbyke94yqwynvaa5kavj2ollzyfp330zpcsg \
2pyn8sztgtz5qul3xzwb2b0h19jaihqyfhgu6gglv27sps78ayguy8idkyj9yelde244ka0oem7imr3w1rndd8jn2z7b39zxnyhoqp7ezm305zv03 @24,1 @2d,1 9nba64sphk3 @21,1 @18,1 \
jgdek3kvrfc9kpbo7fuo @11,1 ugfrsexan7xumt9iq7om261ucr6iiqh5yw3k @r,1 rrlua5bgwekr1fkavwbqck25s7xwz8f2116tbno57bq73cqgw \
3ftcftrsp9rae6hwc0kpt85u5w869i9e8fz1xljf3igcm90p3rcshc6hqn0167mgtnyb2xaxb67kp1fn1afk0mznoye6hc7t1pl \
xcdhkjz5ks06yefm7s9wczn0a8d2d54nr9fp5gdsanpzd5qd9msuog6wp3fs2m52uhn2xz1dndrg645nw49o374re7vu1cl0rgg @j,1 \
jlim6sec487y6rhkopl7giumpt0c6pd5u6pk0wee3k5x6a1dy2w4p3uhx3nz0zdkpye5nxx1ce3xjsvfdewevcrf39sa0fk6bpmuls4ge2134 \
85vxqezgehxh8jrbtzox6x1f3slvjh8vageijddtl6ne5clowvekupj4qvltv7s466cdou217umjw9bo5ay43pmx8xlx9tzszvh283m8yu90hzl09 \
jc0ec94a10gz6m1rt7wiuoz9o4wl3nedycioi4ta7rtd29w246pnuhwp67ydobtiwm0fkrmankmbcqasop5sjmm6hfdyzlvj8v8agf0bq5l2jjp9n69ds \
304esj2uxo9jf29596pg8hlkrzxto2j26yu7il74xjcdipbbo5ew82ycx8urngs93nr9blniotzyt4shr1xalkamupzy7nrix5nfvi2qdvrpzb5fp7xf8q65 \
6w39lwxpb1dawn4vgv3gcktlo53m6eb82kd9z5li12iwgqyr8m0zqyl1n66ps718g258l3nc9jszo3pc3xvcwv024llpabzlvsy4svkyi4wpw3gdaxd32cxp3bwg @1e9,4 -5kuhz 5yc1s -2x0a0n \
@2z,1 n2ipv @q,1 -d4j93 @37,1 @3ii,4 -76lqkn @8,1 -1djue7 @c,1 2hbg29 0 19mi27 0 @1ef,4 0 @3ii,3 @i4,2 @i2,e 1xo07ftd1xzswol @4,1 @i2,4 @hs,4 @59d,4 5b \
@59d,5 2p 5k 1z 2 8pzp8b @g2,4 @um,4 i1ycd 0 2 2r1yft @2ww,4 7 1 0 4 cgzx3 @l,2 z3ip5 0 1 93kz @fb,2 8rhsv @b5,2 kbgv1 @c,2 a5qfd @6,1 b 16em9f 0 1 1p29z \
bwo3k @3if,e @tv,6 @ua,3 @351,2 89oqe5 @ud,2 p @2gc,3 @9,2 @35s,4 @3qh,j 10 @4hx,7 @4if,5 5 0 1 7 @9,2 z 0 1 89oqeh 0 @170,4 d @i,2 3 @f,2 @rs,a @4j3,j k \
@2jo,a @5b7,5 7sx1d @2r,2 fvyps5 @i,2 4 @c,3 @39,3 @33,j kda8tn @4z,1 -125avj @4y,1 -4mxi41 @4,1 1mhe8h 0 17uz3 ntc74 o3hx7 @6,1 -oijh @5w,1 k 9 @c,1 \
19g6yoy i -jnoxq6wj 1k3zphwn4 r 1cy77xaiezxx 235yqdic23gg j 9tnacessd 8tf7gj7jk0 s -sibqrzsmbj9z bt7sle45vum80 t 23lsn81s4hdmayryugtsj \
352dt1yu575xtk9hvwykg 12 -2l9134pd52jw4nc0 nql2dcw5q3gh64st 1k -2zgc7cgdo1ivuk80 0 13 -nx3024tem9pw6wcoffwjbrur9vjprmkg cpea1b6elfnxcpe6el9jco3xmgzpuuadl \
1l dojgwehyfz6ri33fw5fhewh6pwo170n4 15kxn10kyobzrc4k7vdyhijzs838w9arf 23 -1epjg9b8h1yqtn2h0rxcke55d0fc2e7ls 48grcfq4v57z48gq4v36g81b7hnwma3gj 1d \
-4egq249rm7qougrxjtwv9szvmeygey3l0gkqdr mewymu12pxk90bq7ihplhyqltpnik1gaeoup05 1m -x2dnq8m5m3asvwevghejjhvjdq5sqdu71adj4 0 24 \
-frfugv1lwgfr4mqp6eqbwi8jkbgdc5o33yolc 0 1n -8lay9dqpld1wimokfza9gzjwinaq38trllj06g7wg krh2cq1372zgnkepxvaglm329rgwy8x9nr1wyu3j7f 1w \
-5gflfimv6bvyjtr7viu46wi7p0wds0hus5dip9ap00b dubdkhcq4pzn3pltakuz2eq1iib9yty6fu19z82csy0 25 -w1pk1tylaglpq45teqw1gsxk5osyqd8gizqzder17p \
2b1w9ew4csbxum9mvrh5uegc931vnszp2n07nvce4to 1x -56l78em1e1skk7yikdry4l6i637n85vbvzl22yddbawcgijdi7j1 5siajs8d2ol7jc06kznodl8faxw8ifbyv95fwmlrn1x2ppujg8p4 \
26 r17ddxss2jitq4ys2e3k65oklcfw7u9tmchu401kpefgld3udxc q2abh11mu2nfx00tmggjp5jwv8j2awzuwn6hktpydqmu7qbfj35 27 \
-18ibzdca81ptcwi01aaisk0jm5jldrui842fi1sgitubmg2x77yd4wyelx0c 22tlv8ww1fosl04sonk6qkvxapyuv2l2uofsgui5qvdk9etuslf69w497pdt mq3hch @1t,1 7541d15r \
15rbani6p5x4w @18,1 1emrtxkt0acz40sg0 @14,1 2y1vuj3nprau71n4cvx09zefytcykpeiv4 @x,1 5u4i58sisinozup8buxbp3gxij99ck06n3coutc \
1qaf72639l8ydyp85tlvdsu96taequqrsz95qwialm9 n621mh8icisf01aerdhqw1izqwv4428zwalxt4w3qjk @g,1 1n5lx8tn9r877vwcugmhy0wzrg5s328tvdw4oymiayrqo5acs1gao @f,1 \
5i0ntuq2kvvx2lqv3rwwrzjhkxa1vkkg1a37qg14e0f728kbqv28d88wr6wblz40 1qg6ic1dp7eoswefgn331unbczg6h6zuknms027twub41dtgmsepim32ymcdy10kxr7 \
3y46wc9pi39e5t4otts84cnitf81cwjn8d9hjevmys11582u9pumbde7gawwoxhchnk639c @sj,4 -wya1b tro8w 5wstn @np,1 -6mimp 0 5wstn @58a,3 0 1 -8mxd0n @2z,1 1amxkn 0 \
-98y41 0 1fmyb9 @2cx,3 @59g,8 1wg5fx @1g,1 -4b2xa7 @e,1 -f9y9at @4,1 -77imoultqsh cog1e0d4mw1 afhnsau40lc 0 109i6w6xgegngxcqz 15xr6aw30ot758irk \
30sikoksd7dyes28x 5torvigf3g1zq6lts sa2sdffk1yw9xrjl kyvl5g1icelkm9ds 2xbhlz2kudbdyp8sg 51biygyna0b9cmrqv 4fg6dd @59g,5 @ah,4 2v @5aw,3 @a,2 5t b4 2g 2 \
nmyd9v @ah,8 6b0q9 @rm,2 4p5451 @2d3,4 1 @c,2 @4sh,7 g36p7 @r,2 14ngp3 0 1 6gu5 @1p8,2 oxlvf @9,2 chnal @i,2 e1ur 9awbs 7 1jkij @1xv,2 bxhbp @mp,2 2ndta5 \
@2d6,f @aq,8 @3fo,3 3h @c,2 44ud74 @7k,2 n @6,2 @15l,d @15i,m u @b2,f b 0 @mg,4 gjdg9b 0 1 kl 0 1 h @l,2 @b5,3 @1zd,4 @4ub,c @bb,m @3,6 i @4hl,6 @ch,4 \
@14x,2 j @c,2 7mab11 0 1 1s7tyv @9,2 q @9,2 9 @i,5 3 @163,5 @153,q 3thzat @95,1 -a83st @61,1 3stuk3 @60,1 1meyxf 0 127jpt 0 7fzcr @79,1 -ig41 @1i8,3 @c,1 \
29ovb78 i -1h9xin14b 2supblszk r 2bl2t5bym0gx 4ovkqn2zc8hs 10 1ilvhf 9dr5ha5yogzk 19 887st17vcl285zhcktr8c62n19s3 212v2uiz5mmrgo1x5d2x205j08c0zk j \
a653fkmwuk07m9 1m9lzsaqtur1ds s fdswombbc4xzmdw9x 2pkff35qmp9r33oow 11 -2sr5peka7fkv 5f4uu6bh9eji67dds 1a -35dwhc586gojrwpyc5r2xk044c1713e5lr \
614xxe5huthit1mqfvedhz4z2dufjxcg74 t f3fdnclw8dcdmfxvzqets7g 3deh5x62w2puu5dl7u45qmcd 12 -serxumody4tps8frzqckge7h 28xnfy41xdt8k3l2582rtqw8o 1b \
hn418f68veg2yshs1cvikwp1ebdpak5wrcu2u8kvb 1gj9rfqqighdb4i7vvngp85vira9cc1new50rjmxk8 1k -r2r6zwlwe8z14gzxqpds 20i191hn9p2q5panuft4h 13 \
-1bv1lqchi3igpk66n8qbrk0aq688s7iewwgtj 1yn8z9myz75lpffpzuh90eakr8ni7fakh1h7c 1c 3q3c2cystybezp807xg5lvswk07zfnsoyfvve021ehh4c57tpgqok \
5qcs7ojzbj58pqp26z02sbpc50w5rfrw6fvl0tc1cv9e0644m6ah5 1l ei1ovy40kyqavuho22zj9rcleco2p5l8tfk 2xyvgwgggsqek55kzrpvilfv4uz9b4xupk7t 23 \
-6l1tuk8y9qnt84evtmw2rcj0o0w4ll0pakn4 8twmepddee77ofgqzb5mjsblekxrxetk4onf 1d abkieno3hd4aaf3k3hz5louilh4nyhshfk8e4m3igya2xfwml2rx024kx8gyf7ht1 \
16mkjfwbx5eox4l26ww6hrjujzymlxttgc73hqzn59jsmg9vndofbvhkm7s5c3dyef 1m -1h1m5cn1t7djjoqc7dy9ink01ttpod8zsgunz3bkyxvdoxso \
7aoi55dv6zrgkonrl0pxpn2xd1swcy08of42w55lo1uoinfh 24 -mte7099vc01x3md13xr9l619x6z9j337qncojr71u95s5jrs 1to4jacgsqxv565xw96hferqc9g838i263s0q1aef0go4nuv9 1n \
vik21uxodr4qxcse27gw868deb3yypxlxcb4hacynu38xuyifhe9c9rnpnigp10fe3tjwu7c5qg2692iwlr3po6qccp504jk0 \
2fhppncanwca648n3ruqdiahg00nq6606ail0jxugz8s0iy35k9xu0emnim2xtukld94zbe2hfurcs4meyc5otnbibon6aa10h 1w \
-lu875ewy4jyg7332im9ueklh9o9sn4zty2kbg3etulrdjrevtih216pj0z7tlc5o33ex2a6f5avkciivv6vii2uar62g5ttkw0 \
vlea9ffumofo7j4cd23ivlsas08kg8629spl77804q646ub50bl7u5a6hpz27s1fpsasr42waq3vm5o3eee1ypf5m7wd9pmd65 25 \
-88tyt9wtna0y3pe5utyossvep8p7acxj7rfy632w3unsyaa3llonildfxc50z9qs0738btiuugeeqnow6p8krgd2ejdvh0jk \
2ms6usabjw1b0mld136akmtcwc0ppcoi6te4rllo0e6ickixf0yrnifujh5x6nc4b5cwe9c8ow6bmuh0a7765w49gunp3t4v3if 1x \
-8f0d28upfw3vwc01zieuexu1z5fogpolqiwfik1w0w1n91n7o7zia5j5jbz5djf7uhl8hc53uf5yifvx63o2fcs6z0zh3tmibcohsl3gc \
9hdwuhl3fx39jo592fn48d7y6hioxeje11ifokm44urrmyysitc6sjluflia0m8g3rcpwnaotycx4ka03zuwyig1pi1saf3cvjzhve69d 26 \
9cy5d02qx4lw2wtm45ubcmhakdyo2mkrthdsdtd6rd5mjanil4q1alq6yigk6tdonsfg769j11kk5120vuuisqy8nnwniq59uxoao3l86 0 27 \
-q0w796lptwwz2vouhcmialccu5jmvyobm815udtt6ai8ovzri3tcnlvim39vyikips4l9t0zjzx8ucnnjn6rn7hzd1fj3ldhksmfnvmv61h4wuwb \
17hxf1zdtntc9rtrhsrcv492hqror5s3hbay454l66heie60dlrnsf3hudw0aek5tjw1rhs94cdhuxy3cwixnqv5dq1mjq6qagp1jvuj3sikiow42 kf7tst @8t,1 1b72c2egowgv 23217u9bpfrwg \
61i3r4gxt386h3vzjbfdf x1nynxp88pua64hcj38cg @y,1 3yc7aquhaxoysovxr26iqada36u147nlvma68 lw1ifg5lkzadq1zar25t4x8s35ep2u0q19c8ofgt05k1jyaf \
6qnwgniui8w0zlmjxy5f5bweetpjuodyngueerxr5s3mg1mgw @n,1 ehhw6233w2uq5zk52hwcjriqy4wffrpn8u7r8zfqdw3m8qwqtfjf2ynh5rr6qvyucd4iuuas4hgc6uut1imgul4bhw4wl5vxp1c \
q9dlq9xhu8k4a5xxf1s0n65ecfa83vyb5nkl9w5uu24w887qdc0it77vnt3jfk18lhldl6czj9aut92rzzlx46rtnjishry7yrnj1391 \
542s7lke9rcke3x1zlt6dc9psb3huc2nsowfw98pt3n5imtpwreatje3gkmoz86x50jmb07b32k1clzgw63u29i4dz718mpnh2555po5c2dc \
lqypizowtwo4vwvqwdofk4j8vdudkw1qnnh22kal38p97306svtw7jqx6y057a2wry0vqw4k66qxgz1og9gtvfkov0t9v3d58cirxx9jw9a9cg21 \
1mjdk1aier3pt4ptjug9jqswdbw2gk3r403zs9yxz6buc2i3lyi66nmf9z2sm3xhtxuqb9mdk57s416hbuxl4mh12cdhpfz7o4d6osyb8vtpe5p9hbsu8 \
8u7bqwi1tscu4uw7cgufqz00pjmjq9zcfa3hkdumwp08h0bksxhru299kwpk29rdxem8q4pl1r4jpu66n6eaw3xnrzaf644ufms60cmy7jl0bq3klh0i95c5 \
knkoav4pjjckvscwagauvym5s4rwqbx7y6te9nb0yirbz2l9uyz4pcn23me39fibtgat918tp5obngunij94yckp35m6u6nisooizvzb3qaqse2mdxefbijnzr40 @ce,6 -1amxkn @o,1 -26hiiv \
@37,1 @4,1 @5lu,5 @ce,2 -5wstn @3l,1 -uq8fz @c,1 1t6fs3 @6,1 @ce,a 19f7mz @ce,5 @mv,8 4ta8i9tj95noncf @14x,3 1bhlnx @xd,1 @c4,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0178Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0178Rows : Rows :=
  SourceModel.build half0178Geometry HalfCapacityData.lines
def half0178 : Input :=
  mkInput 59 1 .bound
    (23372996665194574882326714082423994844451789458615381913570199910859569978839 /
      131105873563889599941460055179756328091092100231267500000000000000000000000000)
    half0178Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0179Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0179Rows : Rows :=
  SourceModel.build half0179Geometry HalfCapacityData.lines
def half0179 : Input :=
  mkInput 59 2 .bound
    (273433442679523080862827247726613668513336155535625830031603353538635710486617 /
      1573270515805355658344880559557767727513537979856617500000000000000000000000000)
    half0179Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0180Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0180Rows : Rows :=
  SourceModel.build half0180Geometry HalfCapacityData.lines
def half0180 : Input :=
  mkInput 60 0 .bound
    (47135032238579261767738959512328903327380581 / 250000000249999998500000000000000000000000000)
    half0180Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0181Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0181Rows : Rows :=
  SourceModel.build half0181Geometry HalfCapacityData.lines
def half0181 : Input :=
  mkInput 60 1 .bound
    (25760208071652867025205326352169667792344521157893660553283084526927410883095219 /
      142406458337905227059360212363107342706561566844530609570000000000000000000000000)
    half0181Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0182Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0182Rows : Rows :=
  SourceModel.build half0182Geometry HalfCapacityData.lines
def half0182 : Input :=
  mkInput 60 2 .bound
    (20553944888373945024285907068302081327237975485788504804950732160695603747 /
      118672049208281268590873186590288718540244898405000000000000000000000000000)
    half0182Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0183Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0183Rows : Rows :=
  SourceModel.build half0183Geometry HalfCapacityData.lines
def half0183 : Input :=
  mkInput 61 0 .bound
    (294134975567658907455854625016892979964817007024122349280720474657681498823207350133 /
      1578167804734531283280955088582013390863220100895870141096250000000000000000000000000)
    half0183Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0184Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0184Rows : Rows :=
  SourceModel.build half0184Geometry HalfCapacityData.lines
def half0184 : Input :=
  mkInput 61 1 .bound
    (464358198453771960270431661873077407711679095030157027901182766251897341275707629 /
      2542972477948653616076701170792285813310332857689067074500000000000000000000000000)
    half0184Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0185Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0185Rows : Rows :=
  SourceModel.build half0185Geometry HalfCapacityData.lines
def half0185 : Input :=
  mkInput 61 2 .bound
    (1811447221404294337452730647013131032950658870586972272210947849145629705597671329 /
      10171890033857294229765266419941138340022537011339832313750000000000000000000000000)
    half0185Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0186Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0186Rows : Rows :=
  SourceModel.build half0186Geometry HalfCapacityData.lines
def half0186 : Input :=
  mkInput 62 0 .bound
    (11882812249602964977676711719738381467350943 / 62499999999999999000000000000000000000000000)
    half0186Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0187Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0187Rows : Rows :=
  SourceModel.build half0187Geometry HalfCapacityData.lines
def half0187 : Input :=
  mkInput 62 1 .bound
    (281433464953886592357605929111915978536990818372832165964260251809291899574707882634363 /
      1573270501645921110492909922001570179352369590689651222918592500000000000000000000000000)
    half0187Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0188Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0188Rows : Rows :=
  SourceModel.build half0188Geometry HalfCapacityData.lines
def half0188 : Input :=
  mkInput 62 2 .bound
    (2736373929660801491697815656648380222244184919469670279905294397522729 / 15732704922062981493887685646374680445837185000000000000000000000000000)
    half0188Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0189Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0189Rows : Rows :=
  SourceModel.build half0189Geometry HalfCapacityData.lines
def half0189 : Input :=
  mkInput 63 0 .bound
    (1085581050253569905069924804738499572205725571640411 / 5543517831977730304499400250000000000000000000000000)
    half0189Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0190Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0190Rows : Rows :=
  SourceModel.build half0190Geometry HalfCapacityData.lines
def half0190 : Input :=
  mkInput 63 1 .bound
    (3865644897716575781166354606993551434229795387514126230078498097695665273114763 /
      23247098992893409647935554838155417337708986660059532500000000000000000000000000)
    half0190Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0191Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0191Rows : Rows :=
  SourceModel.build half0191Geometry HalfCapacityData.lines
def half0191 : Input :=
  mkInput 63 2 .bound
    (109185110649368171119953216686095486360956650899891509208797093 / 697412980945409897388002922184464207500000000000000000000000000)
    half0191Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0192Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0192Rows : Rows :=
  SourceModel.build half0192Geometry HalfCapacityData.lines
def half0192 : Input :=
  mkInput 64 0 .bound
    (243428466828750742151121017250018227968859 / 1249999992500000010000000000000000000000000)
    half0192Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0193Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0193Rows : Rows :=
  SourceModel.build half0193Geometry HalfCapacityData.lines
def half0193 : Input :=
  mkInput 64 1 .bound
    (606906606807733929090098040799473270073301038843183502809402245841315621620823 /
      3487064845446946594769256926111903075321625873017859750000000000000000000000000)
    half0193Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0178, half0178Geometry⟩,
  ⟨half0179, half0179Geometry⟩,
  ⟨half0180, half0180Geometry⟩,
  ⟨half0181, half0181Geometry⟩,
  ⟨half0182, half0182Geometry⟩,
  ⟨half0183, half0183Geometry⟩,
  ⟨half0184, half0184Geometry⟩,
  ⟨half0185, half0185Geometry⟩,
  ⟨half0186, half0186Geometry⟩,
  ⟨half0187, half0187Geometry⟩,
  ⟨half0188, half0188Geometry⟩,
  ⟨half0189, half0189Geometry⟩,
  ⟨half0190, half0190Geometry⟩,
  ⟨half0191, half0191Geometry⟩,
  ⟨half0192, half0192Geometry⟩,
  ⟨half0193, half0193Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0178_accepted : GramData.Row.Accepts ⟨half0178, half0178Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0178_check : half0178.check = true := half0178_accepted.1
theorem half0178_source_check : SourceModel.check half0178Geometry HalfCapacityData.lines half0178Rows = true := half0178_accepted.2.1
theorem half0178_box_check : SourceModel.checkBox half0178Geometry half0178 = true := half0178_accepted.2.2.1
theorem half0178_geometry_check : SourceModel.checkGeometry half0178Geometry = true := half0178_accepted.2.2.2.1
theorem half0178_role_check : RoleBinding.checkInput PartitionData.boxes half0178 = true := half0178_accepted.2.2.2.2
theorem half0178_source_rows : half0178Rows = SourceModel.build half0178Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0178_source_check

private theorem half0179_accepted : GramData.Row.Accepts ⟨half0179, half0179Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0179_check : half0179.check = true := half0179_accepted.1
theorem half0179_source_check : SourceModel.check half0179Geometry HalfCapacityData.lines half0179Rows = true := half0179_accepted.2.1
theorem half0179_box_check : SourceModel.checkBox half0179Geometry half0179 = true := half0179_accepted.2.2.1
theorem half0179_geometry_check : SourceModel.checkGeometry half0179Geometry = true := half0179_accepted.2.2.2.1
theorem half0179_role_check : RoleBinding.checkInput PartitionData.boxes half0179 = true := half0179_accepted.2.2.2.2
theorem half0179_source_rows : half0179Rows = SourceModel.build half0179Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0179_source_check

private theorem half0180_accepted : GramData.Row.Accepts ⟨half0180, half0180Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0180_check : half0180.check = true := half0180_accepted.1
theorem half0180_source_check : SourceModel.check half0180Geometry HalfCapacityData.lines half0180Rows = true := half0180_accepted.2.1
theorem half0180_box_check : SourceModel.checkBox half0180Geometry half0180 = true := half0180_accepted.2.2.1
theorem half0180_geometry_check : SourceModel.checkGeometry half0180Geometry = true := half0180_accepted.2.2.2.1
theorem half0180_role_check : RoleBinding.checkInput PartitionData.boxes half0180 = true := half0180_accepted.2.2.2.2
theorem half0180_source_rows : half0180Rows = SourceModel.build half0180Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0180_source_check

private theorem half0181_accepted : GramData.Row.Accepts ⟨half0181, half0181Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0181_check : half0181.check = true := half0181_accepted.1
theorem half0181_source_check : SourceModel.check half0181Geometry HalfCapacityData.lines half0181Rows = true := half0181_accepted.2.1
theorem half0181_box_check : SourceModel.checkBox half0181Geometry half0181 = true := half0181_accepted.2.2.1
theorem half0181_geometry_check : SourceModel.checkGeometry half0181Geometry = true := half0181_accepted.2.2.2.1
theorem half0181_role_check : RoleBinding.checkInput PartitionData.boxes half0181 = true := half0181_accepted.2.2.2.2
theorem half0181_source_rows : half0181Rows = SourceModel.build half0181Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0181_source_check

private theorem half0182_accepted : GramData.Row.Accepts ⟨half0182, half0182Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0182_check : half0182.check = true := half0182_accepted.1
theorem half0182_source_check : SourceModel.check half0182Geometry HalfCapacityData.lines half0182Rows = true := half0182_accepted.2.1
theorem half0182_box_check : SourceModel.checkBox half0182Geometry half0182 = true := half0182_accepted.2.2.1
theorem half0182_geometry_check : SourceModel.checkGeometry half0182Geometry = true := half0182_accepted.2.2.2.1
theorem half0182_role_check : RoleBinding.checkInput PartitionData.boxes half0182 = true := half0182_accepted.2.2.2.2
theorem half0182_source_rows : half0182Rows = SourceModel.build half0182Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0182_source_check

private theorem half0183_accepted : GramData.Row.Accepts ⟨half0183, half0183Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0183_check : half0183.check = true := half0183_accepted.1
theorem half0183_source_check : SourceModel.check half0183Geometry HalfCapacityData.lines half0183Rows = true := half0183_accepted.2.1
theorem half0183_box_check : SourceModel.checkBox half0183Geometry half0183 = true := half0183_accepted.2.2.1
theorem half0183_geometry_check : SourceModel.checkGeometry half0183Geometry = true := half0183_accepted.2.2.2.1
theorem half0183_role_check : RoleBinding.checkInput PartitionData.boxes half0183 = true := half0183_accepted.2.2.2.2
theorem half0183_source_rows : half0183Rows = SourceModel.build half0183Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0183_source_check

private theorem half0184_accepted : GramData.Row.Accepts ⟨half0184, half0184Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0184_check : half0184.check = true := half0184_accepted.1
theorem half0184_source_check : SourceModel.check half0184Geometry HalfCapacityData.lines half0184Rows = true := half0184_accepted.2.1
theorem half0184_box_check : SourceModel.checkBox half0184Geometry half0184 = true := half0184_accepted.2.2.1
theorem half0184_geometry_check : SourceModel.checkGeometry half0184Geometry = true := half0184_accepted.2.2.2.1
theorem half0184_role_check : RoleBinding.checkInput PartitionData.boxes half0184 = true := half0184_accepted.2.2.2.2
theorem half0184_source_rows : half0184Rows = SourceModel.build half0184Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0184_source_check

private theorem half0185_accepted : GramData.Row.Accepts ⟨half0185, half0185Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0185_check : half0185.check = true := half0185_accepted.1
theorem half0185_source_check : SourceModel.check half0185Geometry HalfCapacityData.lines half0185Rows = true := half0185_accepted.2.1
theorem half0185_box_check : SourceModel.checkBox half0185Geometry half0185 = true := half0185_accepted.2.2.1
theorem half0185_geometry_check : SourceModel.checkGeometry half0185Geometry = true := half0185_accepted.2.2.2.1
theorem half0185_role_check : RoleBinding.checkInput PartitionData.boxes half0185 = true := half0185_accepted.2.2.2.2
theorem half0185_source_rows : half0185Rows = SourceModel.build half0185Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0185_source_check

private theorem half0186_accepted : GramData.Row.Accepts ⟨half0186, half0186Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0186_check : half0186.check = true := half0186_accepted.1
theorem half0186_source_check : SourceModel.check half0186Geometry HalfCapacityData.lines half0186Rows = true := half0186_accepted.2.1
theorem half0186_box_check : SourceModel.checkBox half0186Geometry half0186 = true := half0186_accepted.2.2.1
theorem half0186_geometry_check : SourceModel.checkGeometry half0186Geometry = true := half0186_accepted.2.2.2.1
theorem half0186_role_check : RoleBinding.checkInput PartitionData.boxes half0186 = true := half0186_accepted.2.2.2.2
theorem half0186_source_rows : half0186Rows = SourceModel.build half0186Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0186_source_check

private theorem half0187_accepted : GramData.Row.Accepts ⟨half0187, half0187Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0187_check : half0187.check = true := half0187_accepted.1
theorem half0187_source_check : SourceModel.check half0187Geometry HalfCapacityData.lines half0187Rows = true := half0187_accepted.2.1
theorem half0187_box_check : SourceModel.checkBox half0187Geometry half0187 = true := half0187_accepted.2.2.1
theorem half0187_geometry_check : SourceModel.checkGeometry half0187Geometry = true := half0187_accepted.2.2.2.1
theorem half0187_role_check : RoleBinding.checkInput PartitionData.boxes half0187 = true := half0187_accepted.2.2.2.2
theorem half0187_source_rows : half0187Rows = SourceModel.build half0187Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0187_source_check

private theorem half0188_accepted : GramData.Row.Accepts ⟨half0188, half0188Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0188_check : half0188.check = true := half0188_accepted.1
theorem half0188_source_check : SourceModel.check half0188Geometry HalfCapacityData.lines half0188Rows = true := half0188_accepted.2.1
theorem half0188_box_check : SourceModel.checkBox half0188Geometry half0188 = true := half0188_accepted.2.2.1
theorem half0188_geometry_check : SourceModel.checkGeometry half0188Geometry = true := half0188_accepted.2.2.2.1
theorem half0188_role_check : RoleBinding.checkInput PartitionData.boxes half0188 = true := half0188_accepted.2.2.2.2
theorem half0188_source_rows : half0188Rows = SourceModel.build half0188Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0188_source_check

private theorem half0189_accepted : GramData.Row.Accepts ⟨half0189, half0189Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0189_check : half0189.check = true := half0189_accepted.1
theorem half0189_source_check : SourceModel.check half0189Geometry HalfCapacityData.lines half0189Rows = true := half0189_accepted.2.1
theorem half0189_box_check : SourceModel.checkBox half0189Geometry half0189 = true := half0189_accepted.2.2.1
theorem half0189_geometry_check : SourceModel.checkGeometry half0189Geometry = true := half0189_accepted.2.2.2.1
theorem half0189_role_check : RoleBinding.checkInput PartitionData.boxes half0189 = true := half0189_accepted.2.2.2.2
theorem half0189_source_rows : half0189Rows = SourceModel.build half0189Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0189_source_check

private theorem half0190_accepted : GramData.Row.Accepts ⟨half0190, half0190Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0190_check : half0190.check = true := half0190_accepted.1
theorem half0190_source_check : SourceModel.check half0190Geometry HalfCapacityData.lines half0190Rows = true := half0190_accepted.2.1
theorem half0190_box_check : SourceModel.checkBox half0190Geometry half0190 = true := half0190_accepted.2.2.1
theorem half0190_geometry_check : SourceModel.checkGeometry half0190Geometry = true := half0190_accepted.2.2.2.1
theorem half0190_role_check : RoleBinding.checkInput PartitionData.boxes half0190 = true := half0190_accepted.2.2.2.2
theorem half0190_source_rows : half0190Rows = SourceModel.build half0190Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0190_source_check

private theorem half0191_accepted : GramData.Row.Accepts ⟨half0191, half0191Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0191_check : half0191.check = true := half0191_accepted.1
theorem half0191_source_check : SourceModel.check half0191Geometry HalfCapacityData.lines half0191Rows = true := half0191_accepted.2.1
theorem half0191_box_check : SourceModel.checkBox half0191Geometry half0191 = true := half0191_accepted.2.2.1
theorem half0191_geometry_check : SourceModel.checkGeometry half0191Geometry = true := half0191_accepted.2.2.2.1
theorem half0191_role_check : RoleBinding.checkInput PartitionData.boxes half0191 = true := half0191_accepted.2.2.2.2
theorem half0191_source_rows : half0191Rows = SourceModel.build half0191Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0191_source_check

private theorem half0192_accepted : GramData.Row.Accepts ⟨half0192, half0192Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0192_check : half0192.check = true := half0192_accepted.1
theorem half0192_source_check : SourceModel.check half0192Geometry HalfCapacityData.lines half0192Rows = true := half0192_accepted.2.1
theorem half0192_box_check : SourceModel.checkBox half0192Geometry half0192 = true := half0192_accepted.2.2.1
theorem half0192_geometry_check : SourceModel.checkGeometry half0192Geometry = true := half0192_accepted.2.2.2.1
theorem half0192_role_check : RoleBinding.checkInput PartitionData.boxes half0192 = true := half0192_accepted.2.2.2.2
theorem half0192_source_rows : half0192Rows = SourceModel.build half0192Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0192_source_check

private theorem half0193_accepted : GramData.Row.Accepts ⟨half0193, half0193Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0193_check : half0193.check = true := half0193_accepted.1
theorem half0193_source_check : SourceModel.check half0193Geometry HalfCapacityData.lines half0193Rows = true := half0193_accepted.2.1
theorem half0193_box_check : SourceModel.checkBox half0193Geometry half0193 = true := half0193_accepted.2.2.1
theorem half0193_geometry_check : SourceModel.checkGeometry half0193Geometry = true := half0193_accepted.2.2.2.1
theorem half0193_role_check : RoleBinding.checkInput PartitionData.boxes half0193 = true := half0193_accepted.2.2.2.2
theorem half0193_source_rows : half0193Rows = SourceModel.build half0193Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0193_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0178_check, half0179_check, half0180_check, half0181_check, half0182_check, half0183_check, half0184_check, half0185_check, half0186_check,
    half0187_check, half0188_check, half0189_check, half0190_check, half0191_check, half0192_check, half0193_check]

end DiskCovering.N19.Hexagon.GramData.Block010
