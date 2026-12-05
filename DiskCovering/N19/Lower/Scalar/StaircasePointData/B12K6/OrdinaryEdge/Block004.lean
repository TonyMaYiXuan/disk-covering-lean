module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (97 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block004
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4269, String.intercalate " " [
  "2p 1udl29dq9nt7 1 7dc1gxvbh45w 1 10q0769pkn7a 2 1kl4rbjb1whlg 34 mw9tbd1iw58b n 15dwrn0z5ow14 43 farewf1lrkaj n 3rtrwy7bjiga 7 n9s2bwm9sd7b k \
2hakh3026e1q 3 6mwfzodx2jm8 s -hjmajbn10e9k 5j 189u9v6w7z9x 6mwfzodx2jm7 1 0 3 1 0 0 0 @4,5 zq8y48h37xq 6yst01haa9pn 1 0 2ao81flqgsu483 \
o8kbh5w59c1sldo36kg 1uds2fholgrq 1 7dbzpuqwt0ls 1 10pnjabljba5 2 1kloa03tcwq3g 34 mwawnmig48uu o 15ehdywt3j5t9 45 fasi8oiiznx2 o 3rti7p0mrerc 6 \
n9xwuzkk3e8r k 2h9y1fmhr8ns 3 6mwife170rej r -hjmajc7dyrgf 5j 189soiu59jxh 6mwife170rei @18,c zobxivuhsix 6yv7g0uq812x 1 0 2phxl2ihgrnk11l \
qxikr2jpuddzrr6rjaps 1udz2hrro97q 1 7dbxysdxbl78 1 10pavflfw10h 3 1km7t09esm6a1 4n mwbzzubrauij r 15f20llanzi6f 5f fatlkwbu69kr r 3rt8ihmj3yll 8 \
na3rdhfl1w50 n 2h9bm5rjpkaj 4 6mwkv638prd0 w -hjmajcy080pg 6t 189r34usa59h 6mwkv638prcz @18,c zmetl11thc3 6yxlvt6ueb3n 1 0 d3wwddhoe4jmxr \
3d6tldtgqao8yywcfwu8 1ue62g7yatun 1 7dbw7qsdn3lv 1 10oy7m3e9e2q 3 1kmrcc04py9pd 4n mwd3c0gydqw3 r 15fmnj2gllnx7 5e fauox2h195yb r 3rsytc14kh6n 8 \
na9lve7idhnb m 2h8p79evjx4m 3 6mwnb0jweowg x -hjmajdpic2ug 6l 189php8wv793 6mwnb0jweowf @18,c zkhma4d7g45 6z00behraoq2 1 0 e26yfs9xljco43 @18,1 \
1ued2au9zyq2 1 7dbugpy9paqd 1 10oljtthcuti 3 1knavzc8321iz 4o mwe6o4xyl1nh r 15g7arcjnj5m8 5f favs96y1ggpp r 3rsp488fcjs0 7 nafgcpw5emdg n 2h82sqk64o4g 3 \
6mwpqxf3idr4 v -hjmajeh78uvg 6h 189nw80kjuj9 6mwpqxf3idr3 @18,c zikbllxl2hq 6z2eqsrlen30 1 0 3054wo9vlkw9hv @4w,1 1uek21ms3wnp 1 7dbsppvlhk0l 1 \
10o8w2rq7nzu 3 1knufy9xc3by8 4o mwfa07qo47b7 r 15gryafs1wvxm 5f fawvl9qqzmdf r 3rsff68fwskd 7 nalatghcavh1 n 2h7gel747f45 3 6mws6wor871w v -hjmajf82nryw \
6h 189map5t03ee 6mws6wor871u @18,c zgmxixqm077 6z4t600h7ji4 1 0 1lf6s7wj1f1itl c4a5qky2mo0waou1la8 1uer1olkicka 1 7dbqyqkccclg 1 10nw8cy19efa 3 \
1koe08to1ikzq 4o mwgdc8vdhfki r 15hcm4cljj5rl 5f faxyxavgcumq r 3rs5q6136yab 7 nar59lylp2ms n 2h6u0tbfs8dm 3 6mwumycvpl59 v -hjmajg1hue2d 6h 189kp4olykzb \
6mwumycvpl57 @18,c zepg1jmm8d7 6z77l08j6nhn 1 0 63xbmduytw70l 17mm69alv2ehmo305q8 1uey164ci9n3 1 7dbp7sf3x927 1 10njkra4ook1 2 1koxkqg79lat9 34 \
mwhgnz7ikjpy o 15hxa4al2cj10 45 faz2917lfys6 o 3rrw19vbhixu 7 nawzpdny47k3 k 2h67ne4qqt4p 4 6mwx30jsi26q s -hjmagoci309j 5u 189j3jt8e7m8 6mwx30jsi26p \
@18,c zcrv4vak1v5 6z9lztfvt4r1 1 0 3h1xdkdq6s1h40l @7c,1 1uf50n24tk9o 1 7dbngu83dhdf 1 10n6x0yzd34o 3 1kph5ss5pof7m 4o mwik0648jlxb r 15ihyonuoaghj 5f \
fb05l84bf0zj r 3rrmcb0cr4ba 8 nb2u45krt84l n 2h5ladyy95qg 4 6mwzj8w6z8q0 x -hjmajhqq2c0o 6t 189hhuv4lhda 6mwzj8w6z8pz @18,c zau6sc9y2pf 6zc0efmnk16m 1 0 \
9jmr1o4ozugxmp 1olesowqd5c4hhg67yf4 1ufbzyk1env6 1 7dblpx730iek 1 10mu9etkus02 3 1kq0r27j9bdlh 4o mwjnc28hxs9k s 15j2nf2wrgpkv 5i fb18x48kt7bs s \
3rrcng6x69fc 8 nb8oijp3qiya o 2h4yxqhjpocj 4 6mx1zhrai943 x -hjmajinytb7x 6y 189fw5iw2yym 6mx1zhrai942 @18,c z8wezdyt6gg 6zeesusywavx 1 0 wdypgecgqcr6ln \
5dwijtb562oecr1cpgjk 1ufiz68iwn04 1 7dbjz0xgc00h 1 10mhltw33q2p 3 1kqkcnab0gdzj 4o mwkqnwp5qz3n r 15jncgcwmfiww 5f fb2c8yp8me5v r 3rr2yn5ytyly 8 \
nbeiwco6u4bn m 2h4clggcewnr 3 6mx4ft0prb68 w -hjmajjstxqmi 6m 189eaekaq7jd 6mx4ft0prb66 @18,c z6yjpflmfnw 6zgt72yyas5u 1 0 2emrmsykgbkqu6b \
dgradj9ux6ozvvldrncw 1ufmgqn5bm56 1 7dbj3l2xils7 1 10mba1vzumjx 2 1kqu5k6ra5vot 35 mwlabtajmjd5 n 15jxp32a5b0u4 44 fb2vwvamhyfd n 3rqy49bt9b40 7 \
nbhg318nzxak k 2h41fgh69fbm 3 6mx5nzjnqw14 s -hjmajk9lt7pv 5j 189dhih7h67n 6mx5nzjnqw13 @18,c z50kxw990a1 6zj7l44q87ij 1 0 2gyhbzbsbyxu6av @18,1 \
1ufpy8h386uh 1 7dbi85tv0oah 1 10m4yd4qzuuy 3 1kr3yfg2j3hkp 4o mwltzgbzr3rv r 15k81no8pekvn 5g fb3fkic2miu3 r 3rqt9y6tjkas 8 nbkd9rumjkjx m 2h3q9j2xm94a 4 \
6mx6w4sjwy5z w -hjmags14x9ig 6t 189con7r4qzo 6mx6w4sjwy5y @18,c z41k8umysmx 6zkes232s87s 1 0 1npprba3v93qplr @18,1 1uftfqz1cg5s 1 7dbhcqd11245 1 \
10lymlqnjlv7 3 1krdri6cyx6q5 4o mwmdnc3fnvdd r 15kieft80np46 5f fb3z8e3ijafl r 3rqofl8xaf94 8 nbnag5ua80l3 n 2h3f3ptlpmu6 3 6mx84cilg1si x -hjmagsk60ms6 \
6m 189bvqbiuuim 6mx84cilg1sh @18,c z32io6uw11w 6zllyyaf57nq 1 0 etttys4baefna3 @c8,1 1ufwxa527ko0 1 7dbghaoevwe1 1 10lsarpjcbx9 3 1krnkse24x915 4p \
mwmxbglf5m33 r 15ksrfhnwak0i 5g fb4iwili115b r 3rqjl6i01k9n 8 nbq7m77gb2x6 n 2h33y0p576xp 4 6mx9cmpunp4o x -hjmajm13234q 6u 189b2rsh1xob 6mx9cmpunp4n \
@18,c z23g7u99v71 6zmt5sqrv83a 1 0 2pr88knllo68a6r @2g,1 1ug0ep3wg745 1 7dbflvzwn9uy 1 10llz3viyra5 3 1krxdwdud1cgi 4o mwngz2d6czxf r 15l3488q556vu 5g \
fb52k4d98ezn r 3rqeqwpkovlk 7 nbt4shyiwnuv m 2h2ssddgacdb 3 6mxaktr80j7x u -hjmagtnd5pua 6i 189a9vbf48x4 6mxaktr80j7w @18,c z14cvq60fw8 6zo0clg5ibit 1 0 \
qbkjvjznt5z2v 6252vah1bc0g5cf0sn4 1ug3w4qswpvh 1 7dbeqh3mgp4f 1 10lfndejnnox 3 1ks777v10ub5d 4o mwo0mwvbckjg r 15ldh8j8gzg3m 5f fb5m7yve7zlo r \
3rq9wl45nn09 7 nbw1yg36bp3n m 2h2hmu6jki3m 3 6mxbt39rd1av v -hjmagu5sm5iu 6i 1899gx7kpwvu 6mxbt39rd1au @18,c z058nrwmsns 6zp7jcekmjq7 1 0 5t6dldmsrki1p3 \
1ch4mybsaio3l6rc6d4w 1ug7djfgpaql 1 7dbdv2e5zl59 1 10l9bn8fj5ut 2 1ksh0m9ikpjav 34 mwokaqyvtdcx o 15lnubjxsgoqs 46 fb65vsyyosf5 o 3rq529yrjaat 6 \
nbyz48x041x6 k 2h26hecetys9 3 6mxd1ddw2mxm r -hjmagutwzx0c 5j 1898nyp4o0lx 6mxd1ddw2mxk @18,c yz63jwsat6c 6zqeq1m1ry8s 1 0 1llptwix1vlftir @3o,1 \
1ugaux5qrcxh 1 7dbcznvkj364 1 10l2zxdg8bcc 3 1ksqu3kxbqh9m 4p mwp3ykn1q3no r 15ly7hafk1wgr 5g fb6pjmn4lipw r 3rq07z9lnz3w 7 nc1w9wgn7dv7 m 2h1vc1uy691f 4 \
6mxe9o3fqcgi v -hjmagvejtwwx 6p 1897uzs74w72 6mxe9o3fqcgh @18,c yy6xk23t4s6 6zrlwp2likdh 1 0 759vxe4tdjvqo9 @c8,1 1ugecbk5158e 1 7dbc4956mtxz 1 \
10kwo4vcck6r 3 1kt0nseazjg4z 4p mwpnmn24045q r 15m8kukxx1wnq 5g fb797p26vj7y r 3rpvdmrc5xpa 7 nc4tf7du0fqc m 2h1k6ti4fx6a 3 6mxfi1a5y5ee v -hjmajp1lfzjw \
6i 18971z8glx1z 6mxfi1a5y5ec @18,c yx7qo55l3y2 6zst3as8ef6l 1 0 ba304ahknj9ls9 @3o,1 1ughtndrzof5 1 7dbb8v0a7js1 1 10kqcfmfdnw7 2 1ktahfk0vfbxw 35 \
mwq7afw3ke45 n 15miy5rhtexl1 44 fb7svhw6ft6d n 3rpqjcyh69oh 6 nc7qkkcljwl7 k 2h191npx9hxh 4 6mxgqd6mxeuu q -hjmajpmdxlll 5m 18968zihsrv1 6mxgqd6mxeus \
@18,c yw8iw37opp6 6zu09uqyzji0 1 0 1lubk0mo2i2o2pr 6qdn6rmxglchxxsovtog 1uglay96bipw 1 7dbadh27n39b 1 10kk0qof91n4 3 1ktkb5n45nh5s 4o mwqqy8bd61yq r \
15mtbjob00hi8 5g fb8cjabg1h0y r 3rplp3lo78q4 8 ncanps0jd48u n 2h0xwlac75dv 4 6mxhypon5iwj w -hjmajqba2spp 6t 1895fzdyn0z1 6mxhypon5iwi @18,c yv9a7tjsh2o \
6zv7gcyttxx2 1 0 6m9t3yxekt47gnd @h4,1 1ugos869ulo0 1 7db9i3azifd9 1 10kdp21gc1n3 3 1ktu4ynfbknqs 4p mwram0bj5f90 r 15n3p0b7jze30 5g fb8w72bm0ub8 r \
3rpguup0jskv 7 ncdkuudx93x9 n 2h0mrm7aqmac 4 6mxj72s3kmh8 v -hjmajr03yftf 6p 1894myux3svb 6mxj72s3kmh7 @18,c yua0n9f7eih 6zwemtfthmsn 1 0 4wiitmv9tc1b9r \
je1us4ppt2fu2pc2jnk 1ugs9h541hmw 1 7db8mpqlht1n 1 10k7ddpgemdu 3 1ku3yul33bree 4p mwru9rwscq0s r 15ne2jocdqi0c 5g fb9futwv8530 r 3rpc0m8gh6o2 8 \
ncghzrgkmvsk n 2h0bmqgs46to 3 6mxkfgh1c7tj w -hjmajrqznokd 6n 1893txxcf857 6mxkfgh1c7th @18,c ytaq6c2ux9i 6zxlt85yim93 1 0 a3riok6xuoveav \
12s3pk9ffm4vo5eo53b4 1ugvqnj898xn 1 7db7rcrownrk 1 10k11smqo5my 3 1kudsoutk700t 4p mwsdx9wmv1xy r 15nog0x9cfkw9 5h fb9zibwpqh06 r 3rp76ghcnufr 8 \
ncjf4qkda7v8 n 2h00hxaszb5p 3 6mxlnsvpetw2 w -hjmagzbehkym 6n 18930xtjsqq7 6mxlnsvpetw1 @18,c ysbesyrasr3 6zyszl59gw6e 1 0 6s48jh8owef83r @7c,1 \
1ugz7w7y9jwe 1 7db6vz6chokd 1 10juq1yj4ol0 3 1kunmv8ct6lqp 4p mwsxl9u2o84z r 15nytul6ngmad 5h fbaj6bu5jn77 r 3rp2c6nr7a7q 8 ncmc95pxlcsh m 2gzpd914hf88 3 \
6mxmw9n89y94 w -hjmajt9jidpy 6m 18927uuokamn 6mxmw9n89y93 @18,c yrc2j2op1y3 70005wdqwg7u 1 0 3pveuqiz3v09lkf @9s,1 1uh2p2bx85ua 1 7db60m6huo6o 1 \
10joeejolbzg 3 1kuxgzxwxfuwm 4p mwth905uwpyh r 15o97m4tzldjx 5h fbb2u25xs50p r 3roxhzjo2fly 7 ncp9dmws0kl8 m 2gze8nbw134j 3 6mxo4p4f4nbi v -hjmajtyj217e \
6i 1891espmv2ci 6mxo4p4f4nbg @18,c yqcpcl2twot 7017c5vfd9sf 1 0 h60w4sghirdjt3 @2g,1 1uh667hp27el 1 7db559dgxewz 1 10ji2rfqqpo9 2 1kv7b7l2bmon2 35 \
mwu0wq2x8brh n 15ojlgeye7l3n 45 fbbmhs303qtp n 3rosnsvml3q9 7 ncs6hyslzeat j 2gz344z1loy0 3 6mxpd573qkf7 s -hjmajurqtf41 5j 1890lq61nxzb 6mxpd573qkf5 \
@18,c ypdb9f53p0u 702eidmbfc2l 1 0 7us5jhgts1g84v7 @7c,1 1uh9na2rp9ex 1 7db49x5xhhry 1 10jbr7l61oan 3 1kvh5dk4jcb11 4p mwukk6ead8yw r 15otz8kp1z22n 5g \
fbc658ed8o14 r 3rontox32bdv 7 ncv3mcpbdpxg m 2gyrzp6mm9ns 4 6mxqljzhi8d2 u -hjmah2axnl6f 6p 188zsog99yc2 6mxqljzhi8d1 @18,c yodw9i2ishs 703lojmfmm0b 1 0 \
q0kcsi33y6w989 @9s,1 1uhd4dc0ey26 1 7db3ekqlcp7f 1 10j5fl3cdo1a 3 1kvqzr21w5lbd 4p mwv47vgyshk4 r 15p4d8bc3qajl 5h fbcpsxh1nwmc r 3roizj5cxr6g 8 \
ncy0qdzotxqj n 2gygvdidvwe0 3 6mxru18yeeb1 w -hjmah324bpb9 6n 188yzl3prslg 6mxru18yeeb0 @18,c ynegcr1pjfl 704sunvsj2b5 1 0 pqhs9oh1mxm2vt @18,1 \
1uhglfn1ugu5 1 7db2j8i33ary 1 10iz3ywgyzgi 3 1kw0u7hlwiaj7 4q mwvnvk4s748c r 15perasherum8 5h fbd9gm4v2jak r 3roe5dtpjku4 8 nd0xu9z2jnuv n 2gy5r56epmtj 3 \
6mxt2j3v984i w -hjmah3w0x9uv 6m 188y6hcnvsec 6mxt2j3v984h @18,c ymezj38w682 70600qeeong1 1 0 talfozoncp0fl 7r7xwuooq0z4tvqff28 1uhk2imafnw0 1 \
7db1nw1rut95 1 10issa28te8u 3 1kwaovgfuoegi 4p mww7jhk9hdcb r 15pp5kuxveqwx 5g fbdt4jkccsej r 3ro9b6osz1ig 7 nd3uxtc5ruvm m 2gxun0yhxnz7 4 6mxub3fvbgz6 v \
-hjmajy28mp6s 6p 188xdbyupat2 6mxub3fvbgz4 @18,c ylfhsftwqjk 70776r6anbnq 1 0 26wxc9u99biyl8n @2g,1 1uhnjhefg615 1 7db0skll73wj 1 10imgrfsv2yb 3 \
1kwkjd5emzf8r 4p mwwr6w750kbz r 15pzjny2sp3fj 5h fbecry77vze7 r 3ro4h4isuvx0 8 nd6s1m1a67xb m 2gxjiyj1k5w1 3 6mxvjklur5ym x -hjmah5kfgdyd 6n 188wk8n4v1d1 \
6mxvjklur5yl @18,c ykfz4py70li 708ecq7gz0y8 1 0 1dmbgsmul51vjlr @8k,1 1uhr0ih8f0ro 1 7dazx8iy4d4p 1 10ig537jyqzx 3 1kwue6zn77xef 4p mwxaussnvzro r \
15q9y3hole760 5g fbewfusqretw r 3rnzmya3ucwb 8 nd9p4uslvuqn n 2gx8f0zfd0rv 3 6mxws64ms6mc w -hjmajztti94x 6m 188vr2gdcziq 6mxws64ms6ma @18,c yjgfjuqsgbj \
709linhy7p38 1 0 99auaax18v3ky47 @7c,1 1uhuhgzf6104 1 7daz1x1s3txf 1 10i9ti8o1qge 3 1kx48z5u4w1mx 4p mwxuifsgosat r 15qkcgwyfdjh2 5h fbfg3hsjk7d1 r \
3rnusuqw0b40 8 ndcm85k9a1kw m 2gwxb602p2ae 4 6mxy0qd4anob w -hjmak0slqa8a 6u 188uxx3eezye 6mxy0qd4anoa @18,c yigv1rcc2kd 70asoj1qx9m0 1 0 4rh5o15eelf6nt9 \
@2g,1 1uhxycwwtkhm 1 7day6m63zbr9 1 10i3i0jcs74z 3 1kxe3pnjz1zte 4p mwye5t5uqqmm r 15quqs7gdyiff 5g fbfzqv5xm5ou r 3rnpytxavpzd 8 ndfjbicgjz80 n \
2gwm7dkxte68 3 6mxz99b7hya5 w -hjmah88x97i5 6m 188u4skajxvd 6mxz99b7hya4 @18,c yhh9mcv2e9x 70bzucuvnnta 1 0 j24f3z0v323kah @vs,1 1ui1fb55ot65 1 \
7daxbanylq02 1 10hx6d7zxdmg 3 1kxnysbah8k7h 4p mwyxtoioatqr r 15r55fz6bj9zi 5g fbgjeqir68sz r 3rnl4p0upss2 8 ndigeb6pzz7k n 2gwb3q1i4874 4 6my0hwm5b4de x \
-hjmak2prey0c 6t 188tbl63j0ne 6my0hwm5b4dd @18,c yghn9ketdml 70d704xcysrf 1 0 i3v28k32ftdx19 @ks,1 1ui4w5699ilo 1 7dawg05ynksz 1 10hquw4r7rjn 3 \
1kxxtoodmibsc 4p mwzhh11s4bok r 15rfjwqs7dwja 5h fbh3231uzqqs r 3rngap3ixra9 8 ndldhdcsg89l n 2gw004aebbzh 3 6my1qgqy2lf7 w -hjmaha5cz2tb 6n 188sifu2u6if \
6my1qgqy2lf6 @18,c yfhzzb30b5u 70ee5v97elac 1 0 8bpp1k9vdzhvp 2f98cil7q4sz9c60bgg 1ui8czvoxgsn 1 7davkpg4nn7y 1 10hkjcdwg5d7 2 1ky7oslm5fl6l 35 \
mx014mddi3wp o 15rpyl4kyiajw 46 fbhmpodgdiyx o 3rnbgncr2naw 7 ndoak2w658vf k 2gvowmn38a9r 3 6my2z3cvvfw6 t -hjmahb70ogb5 5n 188rp8v9exef 6my2z3cvvfw5 \
@18,c yeibrhynqw8 70flbjufixzf 1 0 19hi9erl2232lpb @4w,1 1uibtv9d1rly 1 7daupeihhpf3 1 10he7pzkoih8 3 1kyhk42y8wf06 4q mx0ksgh1eme9 r 15s0dh4i2su98 5h \
fbi6dih4a1gh r 3rn6mjsn8zh2 8 ndr7mftg8lqh n 2gvdt93glcin 3 6my47sftw053 w -hjmak5qgomp3 6n 188qw09qbwmx 6my47sftw052 @18,c ydimm24dfec 70gsh6p1vr7s 1 0 \
awbf3bt9vdmgyc1 @7c,1 1uifao2f7rk5 1 7datu46bowoy 1 10h7w6urzjap 3 1kyrfdvxazst3 4q mx14g0yed2af s 15sasazro53h8 5j fbiq12yh8hcn s 3rn1siy4f48i 8 \
ndu4ouqr9fn2 o 2gv2py3x142k 4 6my5gg8emqhh x -hjmak6sdr06r 6y 188q2si1lywd 6my5gg8emqhg @18,c yciwiwmc6vh 70hzmrt30x3v 1 0 14a8faytxnosx13 \
2oy99wnkl1c76diocq9s 1uiirfxcjxgx 1 7dasyu0zkuyn 1 10h1ko0xt0oe 3 1kz1aqmwox8ih 4q mx1o3l0uq088 r 15sl77lwz44ho 5h fbj9on0xlfag r 3rmwyijo2cyt 7 \
ndx1r4crhyyy n 2gurmqg85090 3 6my6p4mca1mb u -hjmak7wqldm1 6i 188p9kbwa6vo 6my6p4mca1ma @18,c ybj5hyibw70 70j6sb6jibk0 1 0 2at4h5wtrrx9m6l @7c,1 \
1uim86u3suln 1 7das3k2hico5 1 10gv95i4v7sd 3 1kzb66btfdt7p 4q mx27r4o5xax9 r 15svm6yurbctz 5h fbjtc6o8spzh r 3rms4ilc8dos 7 ndzyt8nmmftr n 2gugjm4bv21n 3 \
6my7xtlku243 v -hjmak90xfns1 6i 188ogbrbmv0b 6my7xtlku242 @18,c yajdj4tpbxm 70kdxstfvu7u 1 0 bt79szdwppoz7j9 @3o,1 1uipov68ytpl 1 7dar8aph2fa2 1 \
10goxq8zv0po 3 1kzl1kc1d7st2 4q mx2reeopls4m r 15t6146t6smcl 5i fbkczgosh76u r 3rmnalcohjvg 8 ne2vveyb9a9w n 2gu5gkcg1eud 4 6my96haehm5l w -hjmahgi198p7 \
6v 188nn40mghq6 6my96haehm5k @18,c y9jkmcle5d7 70ll38pspcip 1 0 ksyv5zounma7xp @eo,1 1uit5k6pimpq 1 7daqd14mun47 1 10gim8c8nqkb 3 1kzux5ww7e6os 4q \
mx3b1xhscoqi r 15tgg91ffcgt3 5i fbkwmzhv83sq r 3rmigmakwi1a 7 ne5sx8mnv26w n 2gtudmo1p1re 3 6myaf7g9002u u -hjmahhmep67q 6i 188mtun71dee 6myaf7g9002t \
@18,c y8jqritwrge 70ms8mvmipni 1 0 42un2gih08x829 @9s,1 1uiwm9vj2s91 1 7daphrbyfave 1 10gcanrqpx8y 3 1l04sz2r50hs2 4q mx3upp3sypw3 r 15tqvlj2sqfjj 5h \
fblgar3vu4yb r 3rmdmley9kdo 8 ne8pypolx1fe m 2gtjat332exa 3 6mybo035n0lb w -hjmakcix8elv 6n 188m0jn0gkzz 6mybo035n0la @18,c y7jvykjc9t5 70nzdzaxvskq 1 0 \
bi5wcs5gkvo2g3 @1e4,1 1uj02vdaf596 1 7daomijfex9k 1 10g5z9fn7165 3 1l0eolx1cttrj 4q mx4ecxv2rc35 r 15u1aqzp600qk 5h fblzxzv5mr5d r 3rm8spilp49y 8 \
nebn0g16bzsb m 2gt881ab75zr 4 6mycwpjwfmdl w -hjmahk12z0dd 6u 188l7ap0xgto 6mycwpjwfmdk @18,c y6k07epcdmi 70p6j9zrcg0g 1 0 262wqo9vdqip79t @4w,1 \
1uj3jj5uy935 1 7danr94el8j2 1 10fznph4iocu 3 1l0okkzas85bl 4p mx4y0on2xdro r 15ubq8zh8rgtc 5h fbmjlqn5sstw r 3rm3ypj5gy2l 8 neek1mgj49h7 n 2gsx5eclhr96 3 \
6mye5jddodly w -hjmakf0nzfm5 6n 188kdyw0a3qy 6mye5jddodlw @18,c y5k3hyb5alt 70qdoiy3gigc 1 0 dh3lppt5nma4x2r @18,1 1uj702ree4zt 1 7damw0pj2dwz 1 \
10ftcbr1qa70 2 1l0ygdptbwf4k 36 mx5hnwk6jwit o 15um5jy2b7xa9 47 fbn38yk9fbl1 o 3rlz4uizyg3x 7 nehh3266rnt6 k 2gsm2t71mfcl 3 6myfea0pex33 t -hjmahmjqvd0e \
5o 188jkp56hybm 6myfea0pex32 @18,c y4k5u4bjnus 70rktq5yru5o 1 0 7fx651sd687y3r @9s,1 1ujdx6d2yc40 1 7dal5jmxqit2 1 10fgpfagx47o 3 1l1i8hbhdvnzp 4q \
mx6kytl145sk s 15v70nwrwx2ou 5j fbo6jvl3zkus s 3rlph1bruq6e 8 nenb531i8zzg n 2grzxydy2v7l 3 6myhvwulfhpd x -hjmahp5qpgf2 6s 188hy1zp85b4 6myhvwulfhpb \
@18,c y3k77towgr1 70sryvndu95e 1 0 72aei9062010mv @18,1 1ujku66ew6ky 1 7dajf3bn1cj3 1 10f42k1v3l5n 3 1l220wqef7ter 4q mx7o9oxr1tve r 15vrw2w6vc4rh 5i \
fbp9uqxtx8xm r 3rlft9wvsawf 7 net56ims54bu m 2grdtguqajgb 3 6mykdm1jfzzj v -hjmahrwmgr5i 6i 188gbd8lmnej 6mykdm1jfzzh @18,c y1k73i9qhgr 70v691exfnx8 1 0 \
1nzqsaaoqvubn1 @64,1 1ujrr27h6neo 1 7dahonrmj892 1 10erfq169nnf 3 1l2ltnyxvultp 4q mx8rkimi09z7 r 15wcrswon7f33 5i fbqd5kmkvp1f r 3rl65ka9wag6 7 \
neyz7cxmznik m 2gqrpcl42wm0 3 6mymvdlimrnc v -hjmahuu9o7nu 6i 188eomvw31kr 6mymvdlimrnb @18,c xzk34bfqp2m 70xkj08unaay 1 0 8rzisj4sxepij \
3sc6ak1nbl0a3c9dzwg 1ujynug9poft 1 7dafy8ywkdfh 1 10eesx8i24dz 3 1l35mr18e6cz3 4q mx9uvamy3x5u s 15wxntydebjv8 5k fbrggcn0zc82 s 3rkwhwg0mvcb 8 \
nf4t7ly36kut n 2gq5llkrt9zq 4 6mypd7ielmfv x -hjmahxv6entd 6z 188d1uxnazht 6mypd7ielmfu @18,c xxjv9kdw8ey 70zyss59vk3h 1 0 ag60irbph6jsl \
4uigp16fg9lyioc0mww 1uk5kiwvtas1 1 7dae7uxgluk7 1 10e265nrsx3s 2 1l3pg5xoggvja 36 mxay60zb2v6m n 15xik61nprh6y 46 fbsjr2zdya8u n 3rkmuae1msrw 6 \
nfan79npm66f j 2gpji7tfi0kh 3 6myrv3s6y8b0 r -hjmai11v2zmc 5g 188bf1dve0t0 6myrv3s6y8az @18,c xvjjik3z4s2 712d2d4bitdq 1 0 u2jr50m1yv1gx \
f5cp686lac14dd1jzls 1ukch3ldwvtp 1 7dachhnacwm5 1 10dpjfayhj5d 3 1l499wom0613b 4r mxc1gpnni0md r 15y3gt6vgnkdl 5j fbtn1rnqdfol r 3rkd6q4bsd3q 7 \
nfgh6c2796in n 2goxf7asqd6o 3 6myud2eu8j5a v -hjmai4f9byur 6j 1889s68l4dmp 6myud2eu8j59 @18,c xtj3ulehebh 714rbr63zaim 1 0 8qyxx8afif919 @2g,1 \
1ukjdkhs9fhk 1 7daar54e2g5m 1 10dcwq652rj3 2 1l4t3za6q11je 36 mxd4rcnpkdwx o 15yodre5x5i84 48 fbuqcensfsz5 o 3rk3j7mx1eai 7 nfmb4t5itm9d k 2gobck0k2yps 3 \
6mywv3e8hsvt s -hjmai7wi1nyg 5o 188859huxluv 6mywv3e8hsvs @18,c xrik8yuk0xb 7175kyarn456 1 0 1d22ofp50hsfgt uapecgd6ko28qq33z7k 1ukq9xm7n7jl 1 \
7da90tcqueg5 1 10d0a2968jsn 3 1l5cydqxciqye 4r mxe81xzxau0e r 15z9b0o24nscn 5i fbvtn000692m r 3rjtvqxozb9e 7 nfs52ox2orji m 2gnpa9yg9swt 4 6myzd6qf0ixk v \
-hjmaibmn8m5l 6q 1886ib5ntg92 6myzd6qf0ixj @18,c xphwoytvzj9 719jtyiewb6r 1 0 129c8ka2jfociqx @b0,1 1ukx68l5tm2v 1 7da7ahxoho9r 1 10cnncl0i17y 3 \
1l5wt8rfz0llo 4r mxfbcqxc51u4 r 15zu8pyb3r9sp 5j fbwwxsxf0gwc r 3rjk89quor89 8 nfxyzs2p4km9 m 2gn38dvp0x34 3 6mz1veb0ab5p w -hjmal9qxapfv 6n 1884v9zqhwjy \
6mz1veb0ab5o @18,c xnh55vin5ue 71by2rt64sv2 1 0 m0ew2ms12bwikr7 @18,1 1ul42cj7s5nf 1 7da5k8389lek 1 10cb0u31sof3 3 1l6go6amtvexl 4r mxgemznxucy7 r \
160f6ggcvt7b3 5j fby081o0ps0f r 3rjakyvywp5q 8",
  "ng3swogkf0nh m 2gmh6the5k4f 3 6mz4dkgqhbn9 w -hjmaijkeyezz 6o 188389p3jxna 6mz4dkgqhbn8 @18,c xlg9myvd8e4 71ecbe75qeod 1 0 6q0f9xnwvb3m2l @ic,1 \
1ulayebxxn5k 1 7da3tylc6bnf 1 10bye9tt5aac 2 1l70jkeb8qeyn 37 mxhhxfzyziab n 16104mzgxqqlu 47 fbz3ii01uxcj n 3rj0xnjdwqup 7 ng9mss7tp21q j 2glv5n1vdczq 3 \
6mz6vuut6wl7 s -hjmainuvoyhg 5k 1881l6krjk68 6mz6vuut6wl6 @18,c xjfa3imwizy 71gqjtoi2ufc 1 0 56t530v9sdz2t9 @18,1 1ulhucie7jzu 1 7da23ptawh61 1 \
10blrqicq1t6 3 1l7kfau5tbaas 4r mxil7vjf2kvb r 161l35319w452 5j fc06sxjhxzxj r 3riradr9gtgf 7 ngfgo9xs8y7g m 2gl94tvvqc3l 4 6mz9e7rsp0a4 v -hjmaj1zzotbx \
6q 187zy1qxmpxr 6mz9e7rsp0a2 @18,c xhe6iscati9 71j4s29bjq7i 1 0 l9lopo1fbhhkt @3o,1 1uloq52abetn 1 7da0di9a38c6 1 10b95btcj4ae 3 1l84b7tfavokt 4r \
mxjohytepuh9 r 16261smzedxgf 5j fc1a30thl9jh r 3rihn8cxv5gp 7 nglajelzl03k m 2gkn4d164tsf 3 6mzbwkvv7mgu u -hjmag7cc8ayi 6j 187yawqgnysg 6mzbwkvv7mgt \
@18,c xfcyw1aq2tm 71lj03xqikf8 1 0 5veedz9mxb6al9 @1ag,1 1ulvlx3meotd 1 7d9ynan2ygs9 1 10awisdeqqvx 3 1l8o7q41z4t6j 4r mxkrsizv2y4y r 162r1180n69a7 5j \
fc2ddkzxyd76 r 3ri8006o3qd1 8 ngr4djcvgwva m 2gk14avsfrj9 4 6mzef43zhcac w -hjmaj1yyu0o4 6u 187wnnnywhq9 6mzef43zhcaa @18,c xdbn6ild677 71nx7ypvcrrn 1 0 \
bclgjjfgv1h3v @tc,1 1um2hjqj9p23 1 7d9wx46vd9k3 1 10ajwd57456z 3 1l984flusx1sz 4r mxlv2s6nalho r 163c0fyftocg6 5j fc3gnu6q60jw r 3rhycw2xj4f1 8 \
ngwy7a1jmfu2 m 2gjf4l4vk05i 3 6mzgxnsdjr8t w -hjmaj1uouqth 6o 187v0e8tadpn 6mzgxnsdjr8r @18,c xba7dh3cir4 71qbfmlufn90 1 0 5r5or3u40nho9 @qw,1 \
1um9d2ls8f6u 1 7d9v6yhwjia1 1 10a79z518xui 3 1l9s1h0t2oq97 4r mxmyczou5hz1 r 163x05tegelmb 5j fc4jy1ox0x19 r 3rhoptrgi62r 8 nh2s0fd0dmn3 m 2git58jowaik 4 \
6mzjg9sysvjc w -hjmaj1s4n2ty 6u 187td38j8tl6 6mzjg9sysvjb @18,c x98ng5fmp5l 71spn3ls4e6n 1 0 7af4yepy82nb @1nw,1 1umg8hpf03ej 1 7d9tgtk6cw9s 1 \
109unmcxft0a 3 1labyud6r0h0b 4r mxo1n5ie5os8 s 164i06t6bdg0t 5l fc5n87ih13ug s 3rhf2t88x7zr 7 nh8lszb1u3ub n 2gi7693xtm8j 3 6mzlyy5ozjen v -hjmaj1qylwmy \
6n 187rpqn6338f 6mzlyy5ozjem @18,c x76zds0wzhq 71v3udpss47a 1 0 8icefr95cpunl @7c,1 1umn3t1nmigz 1 7d9rqpdn3pq1 1 109i1askbe0a 3 1lavwjns8gv6n 4r \
mxp4x9oa4kvc r 16530iykma48g 5j fc6qiboczzxk r 3rh5fuh1rvfa 7 nhefkxunpvq3 m 2ghl7mteo89k 3 6mzohoup7cuj u -hjmaj220c7gj 6j 187q2cgmb5jv 6mzohoup7cui \
@18,c x5575l1jv8w 71xi1gy0rt8t 1 0 2yvyx2yu6hd 4d27tq9dwn1rgt3m68 1umtz0lyrcdu 1 7d9q0lyfxxco 1 1095f0h0u6go 3 1lbfukv6eu12v 4s mxq87c347xhi r \
165o1682rziyx 5k fc7tse373cjq r 3rgvsxiohd1j 8 nhk9cb284cgb m 2ggz9dnizlme 4 6mzr0hv8u76s w -hjmaj1o0solg 6v 187oewpd6b7d 6mzr0hv8u76r @18,c x33aqsffhcw \
71zw8dakgdko 1 0 9jjjh94z114a5 @2g,1 1un0u4f8kyiu 1 7d9oajad3md6 1 108ssrcragh7 3 1lbzsy23sqado 4s mxrbhcvpa8ar s 166924ojvvh31 5l fc8x2evs5ncz s \
3rgm62by68eo 8 nhq332tqz0ko n 2ggdbhmeep0d 4 6mztjd88xlna x -hjmaj226ezoa 6z 187mrfcsw3dw 6mztjd88xln9 @18,c x11a4lvw0cb 722af2rk6lru 1 0 57bmu34akdbf \
@1ag,1 1unek0r25gaa 1 7d9kug807elk 1 1083kcteifus 3 1ld3qoafhszhz 4s mxti19bmuanx r 167f4z1zd97eg 5k fcb3mbbpppq5 r 3rg2whbx88t7 8 ni1qiu7uanna m \
2gf5gswdtqhy 3 6mzylaxac4mx x -hjmaj1zmfevz 6o 187jgbx9bgad 6mzylaxac4mw @18,c wyz5a8vm0f7 724olld4b6qz 1 0 13022t8d8pfmx @uk,1 1uns9i1magro 1 \
7d9heg6icwwk 1 107ec36c9vcu 3 1le7pqfc5y9wd 4s mxvokz0fy8d3 r 168l925f41hq5 5k fcda610itnfb r 3rfjn3gryo2v 8 niddw7ymlfut m 2gdxnkl2aga9 3 6n03nhxgjpkl w \
-hjmaj1zgsskl 6o 187g5266pnp2 6n03nhxgjpkj @18,c wuuits3o7wf 729gy1yf5oax 1 0 lv3ubzc3aiwq5 @c8,1 1uo5ykbirkod 1 7d9dyj5sjcqh 1 106p3yf7swit 3 \
1lfbq4jq1xkdd 4t mxxv4hz3rs1g r 169ree1r5hktt 5l fcfgpjz6n73o r 3rf0dwq608bz 8 nip177zboukx m 2gcpvsm7335v 4 6n08py8j5i6v w -hjmaj2dl2spk 6v 187ctm3pa4bd \
6n08py8j5i6u @18,c wqpf6wvzg4a 72e99r3frc3d 1 0 1vmdiov9bdqot @18,1 1uojn7k6w7lv 1 7d9aip62dvor 1 105zvyluipiw 3 1lgfrun1eyb0d 4t my01nu1tzbxp s \
16axkyq8woadd 5m fchn8w1wuqzx s 3reh4x5eo6hg 8 nj0ofucebenu m 2gbi5gwzxhdf 3 6n0dsnswn8n2 w -hjmaj1f3e5f8 6s 1879hzqtddta 6n0dsnswn8n0 @18,c wmju71zn23i \
72j1kot4u1cw 1 0 1f7qy54qbbpj r9muwt4nx020o1vlkw 1uoxbe6ybpfj 1 7d972ylnchcd 1 105ao6nkc5io 3 1lhjus43omnrm 4t my286q4h3qsg r 16c3sncs2al4c 5l \
fcjtrs4jz5uo r 3rdxw6ysr04i 7 njcbma1w8hli m 2gaagkookiif 3 6n0ivks1l269 v -hjmag6d8ivqb 6j 187668b2444c 6n0ivks1l268 @18,c widrni0wvn5 72ntuv4h20t5 1 0 \
gidrihy8gg7qd 312jfn8ino082o7iebk 1upaz92os9wi 1 7d93na8mxuzz 1 104lgdmgpdfr 3 1linzb97jjhg6 4t my4epy1dr4i6 r 16da1uytbn5kj 5l fcm0b01gmjke r \
3rdenjcmyvm5 7 njnypxhnp9e9 m 2g92t63t1xx5 3 6n0nyurghl3q u -hjmaj12bu04e 6j 1872u84g9lvu 6n0nyurghl3p @18,c we77dfdlmjf 72sm4a2f1wqd 1 0 h42q80uqcs0tt \
@8k,1 1upomnc8k742 1 7d907pb51090 1 103w8sih4i6m 2 1ljs51tj871va 38 my6l8prmw60z o 16egc6k43gclu 49 fco6trrprl37 o 3rcvf56114yo 6 njzlreav4e5z k \
2g7v76uo6xwx 3 6n0t2c3gdxwn r -hjmaizpkh7cz 5k 186zi2wbu0gh 6n0t2c3gdxwm @18,c wa055w3958y 72xecxnxep2m 1 0 1whwg523mat8er @fw,1 1uq29l0gq7cg 1 \
7d8ws7t0hn6i 1 10371fazlf5t 3 1lkwbzvuepp7y 4t my8rr1cxeih4 s 16fmnm7hkepw3 5o fcqdc3d09xjc s 3rcc70eeblmz 8 nkb8qod05mxg m 2g6nmmvaobai 4 6n0y60s46zyz x \
-hjmag2tab12h 70 186w5smluy2c 6n0y60s46zyy @18,c w5skttrab6r 7326ktxynrji 1 0 23mkes46m1vupv9 @18,1 1uqfw6zht412 1 7d8tcsi0rqlr 1 102hu0z4fpon 3 \
1lm0kjwuq189a 4t myay9ox4ls37 r 16gt0l4zfxn6r 5m fcsjuqx7h75f r 3rbsyy5vgmxl 7 nkmvn5y18oos m 2g5g3kcguz8s 3 6n13a2gdh1ir v -hjmaix99tm1n 6k 186st9mcwzq4 \
6n13a2gdh1iq @18,c w1ki61eyeh6 736yryxhavp6 1 0 1t5whfn176xkpf @3o,1 1uqtiar9o7zc 1 7d8pxh143amf 1 101smxkj8dg0 3 1ln4u6qn2jf2a 4u myd4rmx7x0ki r \
16hzej64l0wnx 5m fcuqcoxasfmq r 3rb9r7n4m37f 7 nkyihnwksfe8 m 2g48lw7r7qxq 3 6n18e9ke9b3d v -hjmag00375wd 6j 186pgmtkb8kv 6n18e9ke9b3c @18,c vxbwz7f7so3 \
73bqycnfs723 1 0 avyonj5d8zqpd 1w635a0tnsi51o4ozy8 1ur742urq6a4 1 7d8mi7r8caer 1 1013ft12cg8k 3 1lo95fpei06jc 4u myfb9wxmzs5n r 16j5u0nljtwms 5m \
fcwwuyxpv77v r 3raqjjn08mqb 8 nla59dae9mlu l 2g315pevnw9h 3 6n1ditn838bi x -hjmaiumuugff 6o 186m3raoejvx 6n1ditn838bh @18,c vt2t1vcfrq7 73gj3z4si967 1 0 \
c9d2yf6n0a6p3 @tc,1 1uryab1fykdx 1 7d8fnz2ggb6v 1 zzp24o32vtv 3 1lqhvpqh3dmgn 4v myjo9dste0vq r 16lishmyno3qr 5n fd19ufsw9fxy r 3r9o4xkojsso 8 \
nlxelzvvy6wf l 2g0mdljl4p00 3 6n1nslkjbznd w -hjmairyof56s 6p 186fdjz9nr81 6n1nslkjbznb @18,c vot66ftz86n 73lb8uehtzqd 1 0 eluj9zodm572cn @b0,1 \
1uspeu039o4l 1 7d88u2u6vng0 1 zyap2x7awu3 3 1lsqr9ntq63hf 4u myo17u1uhv60 r 16nvvvhejvad9 5m fd5msw1xda88 r 3r8lr69e6ffy 7 nmknp8i4b2qh l 2fy7r7hhdii5 3 \
6n1y3c8tkssx v -hjmafso9e99v 6k 1868moyo7vtl 6n1y3c8tkssw @18,c vg8aq7qthp6 73uvgberi87h 1 0 4k6lbz76rdudeyl @18,1 1utghsq4zxfd 1 7d820hts1wnc 1 \
zwwcep35s7t 3 1luzsimris8an 4v myse61zxfuhr r 16q94m3ax1bdg 5n fd9zr400b9jz r 3r7je2r4slox 8 nn7wih39gvpw l 2fvtakysjik2 3 6n28f78crv3p w -hjmaimdp00wg 6p \
1861v2lec78h 6n28f78crv3n @18,c v7l8ux2ttna 744fkrvuscbf 1 0 mb21wlap2gsk8x @18,1 1uu7j41i08w4 1 7d7v78uh4pui 1 zvi0a1f0k50 3 1lx8z7h9nx69z 4v \
mywr3irp0uyx r 16smifs2lzg0s 5n fdecokrrwa15 r 3r6h1rn8mhrh 8 nnv523molu41 l 2fteznzlb7y6 3 6n2is2nsmu97 w -hjmalggph5yk 6p 185v2refevet 6n2is2nsmu96 \
@18,c uyvyqihxdh8 74dzm81cy82k 1 0 2zv1bhso3xvh6z9 @2dk,1 1uuyiorvoce9 1 7d7oecpmhzzd 1 zu3ov1gh6qn 3 1lzib2vrykkw3 4v mz13zpcdae7d r 16v012plk4y8p 5o \
fdipkrcg5t9l r 3r5eqdk30ndq 8 noidci1jx7rz l 2fr0uekke2gr 3 6n2t5unmo8ni w -hjmaigf0s453 6p 185o9twwa6k3 6n2t5unmo8ng @18,c uq4egeosjvp 74njko2ukamz 1 0 \
7m5zezsvx2pc9f @8k,1 1uvpgnwxegs5 1 7d7hls6hahxd 1 zspdwki5qiy 3 1m1rsk4baa3vg 4w mz5gve5s1tcn r 16xdoywyu6tmr 5p fdn2gg5ux8ev r 3r4cfpiqujsn 8 \
np5ld2b4yfgb l 2fomuufrn8hu 3 6n33kosf1hf1 w -hjmaidfq6n2v 6q 185hg6h3hhe6 6n33kosf1hf0 @18,c uhai1barqwo 74x3g47vhlb0 1 0 ouiqyckqt0zk3 @250,1 \
1ux77ovlundl 1 7d741n4li74z 1 zpwtmc0wkl3 3 1m6b7zirvyhmd 4x mze6khyse4eb s 1725g5rumiynm 5r fdvs5jyv9jgj s 3r27wqhbxpyt 8 nqg0l87spdl4 m 2fjvcpsxq60y 4 \
6n3ohdes6jw3 x -hjmai79bk1iz 71 1853qtof2ghf 6n3ohdes6jw1 @18,c u8e7f3iphy9 756n8knyvufm 1 0 5ctiq1w195imcl @3o,1 1uyos60pw50j 1 7d6qiu1a95ki 1 \
zn4bicujf4z 3 1mav9h4orilvu 4y mzmw6kj3voiq s 176xrzgzzix6v 5t fe4hrmj6r3ky s 3r03gwpatnop 7 nrqeqozqlis9 m 2ff4h5dfflup 4 6n49i1v3q8r8 v -hjmai0o00nq5 6y \
184pyqotw0ft 6n49i1v3q8r7 @18,c tqe6xjxglwo 75pqkjbe84ix 1 0 1focm99y5w8f0qf @64,1 1v06642gshoz 1 7d6d1cu3g3c3 1 zkbvklmzoxr 3 1mffx5d73fc7l 4y \
mzvlplqq813q r 17bqokcwvsx3z 5r fed7anqt3g5y r 3qxz481183lw 8 nt0rtd11vfmm l 2fae817fcyld 3 6n4umpe6vi64 w -hjmahu2f5ezg 6q 184c3xxtjmsh 6n4umpe6vi62 \
@18,c t83urc51cuw 768tklozw0sd 1 0 30rxvz1aqdc7v9 @n8,1 1v1ndjqo6bu8 1 7d5zl7gnc52z 1 zhjht1j53g1 3 1mk174nuorirr 4z n04b5lg6gklk r 17gk60se12f0o 5t \
felwqng9bzns r 3qvuuoba25qk 8 nub3t4qfq3fz l 2f5ol9dzqsjq 3 6n5fvb8qdwif w -hjmahndjmqif 6r 183y6fuyk6m5 6n5fvb8qdwie @18,c spin2s8qk3s 76rw8tgc2rdo 1 0 \
8nixg5aupaphtd @3o,1 1v34ehr0xbkn 1 7d5m6dukagb6 1 zer67noa9zx 3 1mon3jhd659xg 50 n0d0ijhyjcef r 17le8h5bg5fmb 5t feum3li1ergn r 3qtqo9esv351 8 \
nvlepwi4gbm8 l 2f0zkq165nnk 3 6n617unksvc5 w -hjmahggit0a5 6r 183k68vppawq 6n617unksvc3 @18,c s6ly9rtn89q 77ayl88nyh9i 1 0 134g9xo430le033 @h4,1 \
1v61wzn41hlg 1 7d4vgpmrx6vy 1 z96pj9sk42e 3 1mxws5saqykm4 52 n0ueza58dedn r 17v44vfcjuwji 5w ffc0kc5b8tfv r 3qpiktfmx8y0 7 ny5xa1ngizx4 k 2erndxaqz6vm 3 \
6n788n7b9jec v -hjmah2nwidsi 6o 182rxtwsfecv 6n788n7b9jeb @18,c rnd4p9pmywu 77u0lvoxqs0c 1 0 1bzleodj0o0m6v3 @18,1 1v8yptkll5k2 1 7d44wb3qjnhp 1 \
z3mhf24jsbf 3 1n7907qjg0in9 53 n1bt45l5k5jz r 184weybn3jy89 5x fftep7l8fkm7 r 3qlatrretbdg 7 o0qbgq0n8do7 k 2eidmtdirnoi 3 6n8fozmiid61 v -hjmakp1bpd88 6n \
181zeqquhpi4 6n8fozmiid5z @18,c qjs4vps3z10 78w3o33lhzaa 1 0 21xxhyrar4q2wqr @3o,1 1vbuszqun8e8 1 7d3eh73loo2k 1 yy2i54j6rjq 3 1ngns8xihnitw 55 \
n1t6w8ej5akx s 18er37wvqg1cw 61 fgashaem0pn5 s 3qh3fb1ehzof 8 o3al9r9zq1ls l 2e96ahtfzslh 3 6n9nkju5bocr w -hjmaiafnjn2i 6y 1816l6solldk 6n9nkju5bocq \
@18,c peky5ljqpty 79y5fslwi25l 1 0 2anm8jc47174sr @29w,1 1vhkvbx7mydd 1 7d1y2p9cijnc 1 ymz9edpn48z 3 1nzp5lnz0bhos 58 n2rxg1dw0cet r 18ynrmu89wq3g 62 \
fh9j13dyvrh1 r 3q8pngxrklsi 8 o8erm2iumg03 j 2dqyr2uxz1oe 3 6nc4l3jogh9s w -hjmaj76dhatw 6u 17zk2rreef4v 6nc4l3jogh9q @18,c o7jalv85lig 7b05xd0p018r 1 0 \
30izb30nybcwyl @18,1 1vssnvdnmf84 1 7cz30ajw8cow 1 y0vnml54w7x 3 1p2nykq86rhc6 5f n4pafcj18rek r 1a3b8fo5gvto4 6a fj6w0ej446gs r 3ps27r6kz9t2 8 \
oilmlq36hd5s i 2crbmlggjcea 3 6nh7j4gxktp2 w -hjmainicwlzi 6w 17w7nf82ylsc 6nh7j4gxktp0 @18,c lmny4tzekw2 7d433h3pyhxe 1 0 4mg1gsv9lekywf @dg,1 \
1w3pk9trimad 1 7cwa8hub4mhw 1 xevve5xkrse 3 1q6v7d7pxa8fh 5m n6mhwm58dt16 r 1b94i1iiew5je 6j fl43ho5b983e r 3pbk7ae6b7nw 8 osqgpvjgh1ab i 2bsomv0n4rtr 3 \
6nmgt8cnvxst w -hjmamgj7jhud 6z 17sqt3ae960v 6nmgt8cnvxss @18,c f9ea7mp1bce 7hbih93jruwf 1 0 1dxhbpgsfqdnl79 @16s,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .ordinaryEdge ((StaircaseData.B12K6.ordinaryEdge.cells.drop 400)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block004
