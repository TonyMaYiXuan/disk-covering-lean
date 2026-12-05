module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block037
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6291, String.intercalate " " [
  "g 97 b4 97 0 e p kx m8 kx 0 1n 2s 14 2 gv6jh3 gjdgxs 1 1 5yc1s 3 6g3vh @6,1 3 89tx23 0 @9,3 7 1 0 4 7tubf @i,2 1dr6s9 0 1 3lhv 4ng5w 1 uvliv @9,2 \
yw9h1 0 1 ywa49 0 7 30j47 22f6m8 4 2aq8c9 @c,2 2aq4fv 0 4 @x,2 1 1 0 @3,6 5 1 gjdgxp 1 5 0 1 gjdgxf 0 1 2 @i,7 18 @6,3 3 0 1 cb4gmt 0 1 4890aj 0 1 4 @o,a \
@3,3 y 1 89oqgv 1 6a2906 0 1 1zmhgl @l,6 gjdgxq @i,3 8pc7hd 89oqgw -3wfbx @2d,1 uwolt 44ud8g 1tn4lp @2e,1 9uuaf 0 ei69 1njchs -81q29 @6,1 o 9 1ptd7m \
jpenaz i -3ol4f3al 4v5u75j4 r 8htecyruc8p q2l03la0s1s 19 1aktsafezjloljd9xtllvbl14zj8ix 1bs0pcy0c9dxkmyi7bh9ozbcsjdmav4 j 5dohqqz10iood 348f1n6m6elgg s \
1egghb3652q5ltzm8b n79i8e5r7ctsv6cjk 1a -bzye8jogzpf846m7bw0xhbxzxs9p238keyh um37t7hva129exr5s3nq6nmp8jtnfgnbosg t ah8ajq93zocrk8wg4c3lshd \
jkd97ct1jxqq71vq5pz6030w 12 -f6aro903m5mcw4yilmo 59ah07613hwz8rfi5i9h 1b j7k63ldtawz79yrh4kzb4woqwex49ulu8k583xzy27 \
1fmr9u46h644spzxshzq5kkz99er7tnj4whjmxyjjqq 1k -axy5bhgrb3roekwb280 r1huvvpvcufbjci0sbn 13 -h8e9q85axulzyg3ge0i67qwor818ix7fbytc \
6bml1pex4z6nvo7rbledida7givek58b7373t 1c guvzomoq0nlrnzawj3vepceverofda8g0ifkapy8vr3pk2kbqvu7wn4 qp3ibj9aktnuxksq5mvlj4earnb6ev6jjd3dlry6u3tuvtut4ihv7ah \
1l 3a9zwlvgobr7f0kkn95ov0gz89nty96hbsw0 @6,1 23 -5am9wbq06i9aoj91uvllopxgb80v6vnj6ups0 0 1d \
-2y6fhy437lvbr0kop2r6l015s8gxt2elnzpxs5thyfwmbebcqlqtbauom7f8t6a9 zkxvdi5lgbwg9fmlfmz6i2kfiqe9m0k396s4lluto128coxgx0vycpw4b3e6tji8 1m \
-3hvwyt14rm71qldog71zo8xb9ekee0agv2qsky00 ice2n9ppqfex5dhhuawrc48pnwyv8aw600mztcxb 24 -2w2mhovb3z8v720b9iwn714gc0uaz0ylp8ejbeo0 0 1n \
36n5i6u2s7z7go5errzrn6tojb2j9vg11r0yk0g5fgeieoivg5c91w2lafs5z2mvcrqao2dsbazh8knbe7mjiszmegao \
7os66r40ag9aci9nfncz6tac1u3himiz0k2su5loo84akyijvsa9ljruk9zm1l5gdxj7nev8g78j9ms3gzrpkc4du6h1 1w \
-gnd6pg9s9ukvodqtzsnzyj8ec71on9mklrn9oktr9zwpr0xivz3dyrm6psxfz1jrewkpth69gwakv4mjinxru0k0o6ps \
n2cik9c0vcrv1isyay2xkfv05iagjvkx1o8eigt20ocvqvjnncussnbjotyu4rgd5slmy8lpclplswcaezb4p0d5ijf3 25 \
-7aqq34j2a0g4jkuhhy7x2dwzdv324bn0fnknmrsq3wh93aw79x05h3it4fxfs0kcy4k8vh5gropcipxu3nzk02zgg 0 1x \
-z42ba4qumfcsfhv4xegv34sm3nsqonxslq5hvgef0fa2smxxy434q39jz04bjc7ajccfsay0d1veonar97krep4wawa0fjo87sw \
1al8d22egffkwytkev8x5y3yquurj8nr8z12tkbicvm2l67w8x4vulb2rp78ul0p9vyl44bbhownargf7i7103plomjx9ase690r 26 \
axytu5to04cjx95spccnnr5vsbfc3ky169mlavlydiuuzfhkykdpgtywduz9b0m02e9rezd3g7hf1xxjyffoo9jeqxzjds0pq0w \
fj2scosth56yzlusyez1zdbkya96evx2zocxuru4ajcv22mqz1mm73ox8eey708fanj1dfrtwavrl5h2i2cc18j87in33lgq309 27 \
-5x1styu5ez2l82fw17f02mriphnwsat5kwiyyodtxf4nx2x25fjqyfxmcsxl8ebxx3l9oa434gt9egdia8eh14gzbp44s9r7bchh9uqi2o \
caip078qj5x5e572uoxae20fiwah44sgmrwx5a8g0eg418ym2gozxwgp2cmx74nw6vl9k7u4f5nlzwrwaqukksbu6iuovgvfn7ezc3phub @1y,1 @23,1 p93dvbdzn31 91waj8vz9qm8 @1e,1 \
pgm34bl6humc0tvov8cg @11,1 21ep2253j1026btybsw6c9xepqwq8rmw53wvsw @u,1 epdzgdbq78ncivbourk1o47wnlhzwj2t4tyns0v7e @n,1 \
8x0sbi2pkhi1994am0yec0ysm3mciwq4qzvx7jx3b55jahnq9t2iqh154dcsexooo50cwh14135shccymv6rxfxjhk4cg @j,1 \
1mev3tv4ip7dsnzd9w2vusxr51duro1593fv6ead2acwhwro15g2gouvjxhd8a86i83rkihq63xp1y7rx0ut8u1hc62o59t2tgbvyxog @f,1 \
zea62oxjapk0q1j4xbboksc2i1qryjtg2jgey45trh09nvuao5a5xqv7ryenuitto77g557ql7ek4jc2rfp2aoo03whuzlef89k3xggr3h39c0 \
32qgiq6mmd0qga3b4wm7vfs2m9aqttggthsz4dnj8mb9m2w43or489fo39nkseho9759dykq0wdgrpg3zbp49r9raxibtyl4yr7cgzwqmg8voee93b \
7s65uh1wbjwqyha9j4wxocl6qdoa8w9q9od7smf3jxxrcnotj53g3sbka5pprwnzto0ln2i7xjsq4qu8gh56316ecj8f39xkzw0vgzotdezkd1z7h8z11c 97 b4 0 1 -78iruj @31,1 -8c9wm3 \
@o,1 -3kvupr 0 99oyn @33,1 kx m8 0 1 -bjz5zh @a,1 -2iokbx @e,1 yub1b @4,1 8yen39 0 2cjd 3fgg 2cjd 0 0 1 c5i9 dpts c5i9 0 2d6th 7fx28 -dmfjhf @g,1 -9k7y7b \
0 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg 1fj0do66qmoombzb xzdowe22byizqbk 8yteys382copkef \
ws0qnhxv8lgsll8 pv3ie5 @g,1 @7y,4 @88,88 @4,4 j 1e 5v 5k 5v 0 15 2s 3a 0 1 @1q,1 2 tvcnn 3b2ozk 1 1f @1o,1 4 pzrrn @t,1 2 nkk8b @8b,8 15tn 4rgu8 1 3amlx \
@l,2 3mwt tro8w 1 5oj29 @7z,2 biy6t 0 1 5rh3f @u,1 b 2chaip @9,2 168v41 @6,1 1 1 0 3 @8b,b 1 1 gjdgxx a @c,a @78,6 5ighnb 1 1 3b2ozl 1 3 @6,2 h @r,1 1 g \
@6,2 mb @6,2 gjdg4v 0 1 22 0 1 5 @l,2 d @c,2 8 0 1 2 @l,2 4 @9,2 @13,4 @c,3 @9,2 2 @9b,d @3,s 3 @9q,1 h @o,j @an,2 @r,5 1 2 @9,2 3 0 1 9 @9,2 f 0 1 e \
@c,2 15 0 1 2rqh60 0 1 5hy95r 0 1 1f 0 1 j 0 1 l @o,2 d @u,3 0 1 7 0 @d8,4 @19,4 @i,2 3 0 @3,3 a 1 @fb,3 @26,9 @69,2 3 @f,2 3 @6f,3 @cb,1 1 n @9,2 @7o,2 \
1 89oqav 0 1 5b @9,2 7 @7f,2 1 117lb4 1 9 @r,6 @8f,1 @10,5 @19,5 @1i,7 @1u,c @3,j 2einwj @w,1 -kuy7r @1g,1 -qucw7 @4,1 neghb 0 40q4x @1d,1 5ixlh @6,1 \
-p6x5 @f0,1 k 9 @c,1 9hzwug i -10t3sg5j 167zlzb4 r 8jcw90ub0bf 26k09dfz6a68 j exw3bfbj 6ktzhu0yo s -agrnakjykjp tdj50nt4kpa8 t 1cyrizf3swd92ylkwp7f \
3opduyqo3qzj295mblwg 12 -nibgfgtdthe680 3kdx8inplotrjzd 1k -1c69dwawzqj1q80 0 13 -j9exjxqhqiaqd73f9ueqg7jds1ibzsw 7zoqtoneiddq1iispbtz0u9isq2sj1e9 1l \
530ub87oruhbtn4jqii49idmtc8nhfk vyqzaqlm1hiw6236tbbw3d236wb645l 23 -3kvxq6hm314jhzr4fs9xico1f0sip9ts @6,1 1d -w8hwgi7jguip9vv319a981056vj1d635nm9r \
3jiid621a3e5dzjxpjdlz0r57q3oaxolev7re 1m -aff1j4zdo6amm7q98gf4chljixnvclik9og0 1rr96l10n1p2ozryuroszidklv1u5guapflvp 24 \
-4kx8t6dqqbei0gluel351y69dlubm36xpl34 0 1n -5lx2wjci8whn0d5spg2vid3c5wyg0o7cp26fmfpc 3gbbyr2q6eijo3tc6np9tf32awns58qcixzeasgpj 1w \
-6phgxqn0ni1m8kwac61qdvsjw2os0iaxz40vl0a7i h9kntrdmw0kqcj2oxaid33fbijawq7nqmpwzhybjn 25 -m0vlci7fmc9c6y3qtpc9fpst87qfpunhdgulcearm \
1fspzha4wo1q71l82rvj39a9yjlwq6mz7w5qyhuymx 1x -lo2xbyduzw21108a4uru9r5n0rkbvo3stixk8o562rtff7co3m k8e3lfnf42dcjob1wh9oi80mkilm9bho5doa5a7zur95mgp0zh 26 \
lgvo4l0u5nl0hzg1ka3s9kf3lwxivx5mc1cxkd3tx12m2scphc 0 27 -5yt57yxg9vwn3sv57ij6ajqtx6ufcuaf7pfbkfz329359ohr0rv7t5l7do \
afxjkmbfwepl3bn49jput1zol6cpw9odytp9664j1rbw930z1gox9t4ynv 16qzlt @21,1 1hachigf 8q811hrwp4ow @18,1 1ccsjipuwps4z3eo @y,1 \
3gh111tf8cdwzff3sp06a8x6vc1yp6874 @u,1 1u2wtbm8v5hfnq1maj91x8pdjskzzj88eku2o0 acxzw986j7jn0bg0jz3tg996wpzcfq71kty6wde4l \
bprq8ttzdzz2dvjatx2xv331i3zwcm84qjws4kx9ts @j,1 4dewv4ik6028b4ukcxzfbkdnihs56fkdia6zb6mahwpbuafsucxs @f,1 \
lclw3tev4dv5p0rdjvswy544r4kd26dc424hik8gudozzyzlzlk0hetvuj394w om73g30rit22i3cnowm4noj8nrx2ioqf4xxnrul2dax9l258t7pl8mrb8wv1p0kch \
1ni451oxav0wuea3j9vpkz72avnk8wuv7yviox6gsnd2bij6tukkhts5qjpcu1b8ywi1hc @e2,4 -7d63ph @2h,1 8c9wm1 @2h,1 f10v7 0 11j8kr @s,1 5v 5k 0 1 -a7nrb evu4g bxz6x9 \
@c,1 6cnywf 0 7fm4el @i,1 @e8,4 3l4an @5i,1 ycp uv4 ycp 0 6etw85 @c,1 -1jy875 @8,1 -5c975j @4,1 -2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 \
6sq0oubyy5hwy68 en84al3oa29jsx3 xzm3g7nuqrhkqv4 8ti2ggdj25qjgl65 4py2h92b9ptfvqbk 4qb06mazm3kcuow @7,1 67xg8t @5r,1 @e4,4 @mg,6 @a,4 v 1e 1w 2 9gqe7 \
9awbs 1 @d5,2 4 43rx1 @ek,2 1ajko7 @6k,3 @eb,5 9wy9z @68,2 1i5bo9 @62,2 49t2h @6n,2 9h2lt @i,2 54ftn @53,1 1 khrfj @f,1 7 v6ffz 0 4 ap6rx @9,2 16spuv \
@fe,2 @eb,b 3 1 gjdgxn @ch,4 7 0 1 el5y4k 0 1 1y7irq @a5,5 6 @9k,4 @d5,r u @6,3 4 0 1 m 0 1 gjdgv8 0 1 v 0 1 2 3b2ozj @ck,5 @20,5 @1f,n s @pg,3 6 0 1 \
osa0c 0 1 ful6we 0 1 b 0 @ck,4 @2r,6 @19,k 9ses0h @4h,1 apnkb @54,1 1rtguv @4,1 34q0t ntc74 wnr09 @6,1 a0bt9 @6,1 -14yib 0 o 9 @c,1 lyf28a i -bnvavoj \
f8wgjqy r guwsj30uu53 20mexu6rlybk 19 jetngrwdnys98rv3xadji2d6o8muyt0gp 8swkuk1h2spn96zwu867rnfkgspvaktla8 j 1193et6g32yrq 12lvbt9q6skzl s \
2jj0505qrhqsimvrf 1panba308u9ak4vsw 1a -99yd6uiql800d04827qd7clye7vcx7e8law16bj mafl4wj7yzrelquknllxt2v5d0125k4m8oshxmo t 1ryvqhrh3j1gwnzxmobvgor \
sm4fru6x15qcj6y72r2f20w 12 -1cn9j5bnpwzc960husi 609y9qjnshg4bczsdrv 1b 1rbrna9pn7imghw8gne9zcfepc3mmdh0dn9qgb1wh3rrnd \
3gv65uz6wg39abl1qj5dh7wr4pfake8899je384529qo3k 1k -28nhrfziy9d4z0gdasi @6,1 13 -lwabz8gpd81idkxfju4r75ld8vo6ui8000 1od5wmjfxstjbo27vmqfgu4pq3hjncu0udv 1c \
ypap7pbrgeouz0gctyups98zqn344hqxh37xlqwvt71zua4q6s44ix3w 165ak2knbngfqwmsaobzicapvtw5lx6nm5ivnrj7x4afqhc5yajvvhl9v 1l 43c4sqzp5jeytn1mqcgayxy6xf490cw000 \
@6,1 23 -1gnnmf85ink69t79qhpo3e1gqq68kwv59ts 0 1d 5l6wf3k1dapnz6fqpzaeeni4251lfud8obcvq01zcy8o58po2h7uipcuz2gs9bw01t \
sdstj18dnskwe1jjd6winvbbzamo9zif9g2lvj8uvnu4ygiskljvx86e8wgz8o6v28 1m -idkytu4rm59058c7ngbpdn0s8arf8bpkizahz90 2qbns36xfzx0mlc5koi9y9xt9x8e3jgg7wkbub1n \
24 -qbb2lsbybviaz6pnll65ohzhsep5wf6ufd1c000 0 1n xy8j7wcyqrkeqpn3bfcqghzw87in3vlb78j804wth1uwukfuhkdgdv28o0vu7z3d2gtoba8c68zv7ows12zd0kbrn8iabgvrsw \
2m3ykrco8r3rqpksw8nek1sz0ja6c8x0i9peq0xkc1m3m9unm7nywibot6mrypgrnh6uus1wlppvg62enb9nosbw8llddguovhf 1w \
-ez2q1m1a04jobrffgu1oiddyz6va2zv0at6m9swq457936gvfeypq7js0t85vo8nuxwzfzld6cep05nxcw3ss1t3gc1zexm0dts \
nizn6u626rxxoe7825un0g8r4tjl2894kfcoi8e30eiwkgnwjwzq4kx7anozod6wvappp0h5ffgv1ilnttex72z25eccd7o7vcr 25 \
-1775819otkd7kqi74tq5mq6cfzx8syq9751nh6rx51a9zretdco9ut8vj2df67i0m47vti1ri5mo9ox72zthf1a0nfjxvsow \
7ubvqa20q9bb84qeopy7o5ex1luj0qr1it4862sp04uautjyumzwpiz2fjwbw4eayfkkkc5pt55mci77xxsz2czopss44ek2mg9 1x \
-886werll31i9viso19vleo1yo3esqvwj1p06tc17bcuaog3g6e775ia6vaqbk4b2hl6szuma3apeuebfz5ao03ftiv4hgj2a9lz286wf38 \
b5osvppatx0cvu2409kt1xqdyeawfs5tp3gf4094tk4psiy9dvkvlxgb2zwm471vljhfcqfg0p4vd7jznsk4ev00891mvs2gfsv4t0yef9 26 \
2aupgf4xv9grnkb72xia0lwd9leq4ymbhfmfeazmela7n1jrncympz9akgffqculm3dkivm8dbnq7rsaq9gcvhrs1wj169yq3unsrcd728 \
3pw9mkkflz04am0pc36xon8sngrmt9dxwd5h1c31lupklibf4miyjb5fozyvdecmj6ht48t5c8dmgeinvxipgyc02r0jmlcth9mdlobgt3 27 \
-2kje7ivhr8n262egeuya74obbigo9by31latkj35qgzubnht3vsdjq58yjyp74aqja6gvd7bpyjt28r2nwh1wr023foknxu6mfb3ymwnelvshdp8g \
4zi9v9ic7h38a98qypy0l7kr05xe07nm0gfwvxsc4w0d8fg7zo3wz2p7460fnxfyr03zs6bbzxyqmgz6c4bt8xwk5zrazvtbwig7nf4zyurv0ps01 271i81 @92,1 1jleveseo6ll a342p6xu1rls \
@18,1 omsvmd1u1wfg9nbfsao 513hpvmbteglz06nmw7aeie56agmy2i2j5l 1odzxr5ho85m5d3e3nwsprx58wv7m7ue5o8w @u,1 rqc5ruymz2zc8nz8frf1f1v0qf93kf2w6rxzv474 @n,1 \
58796pydg75i4iw235v9r5rc1fi815q3izt65maoigz2ajvzmb8pdlfqb4nozq07ckj4il0cxf7bts78ef752629asgabrld8c1s @g,1 \
6mc1mdvvzzhr4fbpp5ex9d2k0s8kk7zks9h9hehaapsoml726oktxtsviflunhb8ukfxeahjv7ocyblz8pe1q9y5kfqhlgvbcsbofbu95twq9s @f,1 \
e4n2dfq6vzurza299am7edpcltcwps5r8m5nifvhp06ftfqn8nmkg9i4exoys1gu12okjunj72mm365cutnr53xjmd70sanrm45izi8u32je54chf2j9c \
lptbbl9p75z5vyqd22idu9ivz97xmo0u7xq5ui3wzn5mq1n7o7g0r0lhiyrt05lsuurqwdptmgdbxssxngo28kamno0q9bcxogqwxhk80qbo11o3xxwyn42p \
1ktpzroifmazcmfy6g1octb3jr2gwix58g8thwlgt5i5jbefbxdwxpfmrhd0yqpcx1j8u4saa619fng4lhdgg7vcgdr50v3j11fjnw2tbz17wfad2oytq0m68cx6o @ak,6 -bxz6x9 @2v,1 -cz8y7 \
@7p,1 -5yzlgn @4,1 @ak,6 -8c9wm1 @8,1 5hnbl tro8w 4q3p1j @4,1 @ak,4 0 1 @ak,4 2xfjbd @ak,5 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b \
3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 299vk2j0x6b2dx23j 1q6oalck1x3joaji8 ldsbl5m67wowt1s4 @7,1 d6uhnj @e,1 @ak,aq 97 b4 @zi,4 @8,2 15 2s \
23 0 @ql,2 2 60ewrj 0 1 2t 0 4 662bn @an,2 60sf3 0 1 5sx2b @f,1 7 @az,3 1d163 @an,2 45tkn @ak,2 iy91 0 1 5hkpt @at,2 1vjcz @ae,2 4blv 4rgu8 b gx64p @aw,2 \
16b0md @s0,3 @f,2 5swzj 0 2 @aq,b f 1 gjdgxm @c,7 3 @7t,5 8 89oqgt 1 29ls5z @i,2 e9ropz 0 1 h @i,3 @c,2 3 @u,3 @6,2 @10,9 @1f,7 @9b,1 o @8k,c 2 @1o,5 6 0 \
@wx,4 1g 0 1 gjdgs9 0 @10u,4 h 0 @10r,4 @a2,9 @a5,e b @19k,5 1 @zf,3 @o,3 6 0 1 gjdgr3 @f,2 2q @c,2 b @zo,5 @10,7 @x,6 @3,4 uxag7 @55,1 -aijg5 @5d,1 \
-lp3i7 @53,1 9smyv @58,1 6knn tro8w 1nt7d @6,1 -97733 0 k 9 @c,1 daglsw i -7eodfgjn 87ch0hz4 r 3v81xn8w2i9 1iy7vd5ubny8 j lqoooqkh f9c8dcvxc s \
-1f0yvmxlwjsh 8imd7rg7qkbk0 t y95ts2l9h99qxd2jh1 2lwd3ku162vetlp528u 12 -5qejt4ja4pudjwg 1tf76n2tmhe7r8sv 1k -q4ti8kn5wd5t88w 0 13 \
-26vhvsytxptg8ns9xdajblu5neh8n4 a50nsyp3c4o4qq3l19yxuufnxwnkfml 1l 14fbwezan52f7ajbivv1yzaici6o5j4 0 23 -1hpto1m8nz5yyg64dgw9xsvd4xkq134 \
3do7xnkd41k1kwp70fbnaa57zavut7j 1d -g40pm7q90aebkekv0xz9mib5fygqiwgrra1i 19muw7mi9oouplb75e66d14jqnq5k80xjoinj 1m -8evjd4rt1kmf68u1sn3pvlac7hndhzdvucxs 0 \
24 -uxu0t8356hhl34a4g2u87dgrtn7agcnfl6o 0 1n -kmjdcfot5d36x2vew02xevgcr21126y7f8uoq2o ewcqucbn6svkes7e6s1ba7odhvj0l1am1jnbg7kd 1w \
-6ygch2hnpxb5t96mrfj6fjsotx0px132yg5dzqx5b gjy5tpoxrk32ofc7rj5gjcj2zv14ndfshptwq0emg 25 -1hhcy817morkwhuw45j9eh3mjsko29nt8eoh9fl1n \
3b6tyqql5if0ja9n5i8ai9pezz084oacwcd6jloiw 1x -fuugc9u82w3arbzfx4p55vfmpsqut4dvdpjk7w74ovtc9io1d4 fn20i9zz5mot6hxe4dcjpk6awl5md4pn83ll1fr31uaikqx9m5 26 \
gmhhufetucybepw2inu3s00yeasfo105ep1469prdf8v5yez9c 0 27 -xwga2kemobbjxffg395pfi3pngjqp6wtskgpg4f6l9tlt97dawifyn4od7 \
1pul76pme4va1id3anlvykaxlzkkqaeqtos9cui09cja6bb6c1hebeq8oq5 lj3v 1hl0g 225shn5r c7lqyxaqlbls @18,1 pyoffurln11m80sg @y,1 10p41bvl9suy4bgw7f9ep0w6ncivrcow \
@x,1 2ptfgqsr9qoivfl0gur3x9bkw7g14rlbk5lz40 @q,1 iv8vt9r5f2145nhobtvdny1t2n16xmd973wqnxqkg @j,1 356ysnzh5x90oykuu102gbjmy2byp2z77pomnsuk3eeglm83kt8g @f,1 \
3o15ejz9bjjgz20qtcnhryx5z9cfb5a7ytxrow8n86wbhc9ra7zqdzeef3pqnsw 5kgptqcp3l3u0n3lzsu1j4scgzvcnjnopuwc4re7ak2t4ityf819lz3vt6g9bh8cv7 \
d1wktmgmcnjpb2n3lf6igqy3mtjlkqxedx36503zmeyjnye4n5tq0oww0ljeje7w9pt534 @at,4 -d55op9 @2f,1 44hqh 9awbs 15eoof @2n,1 7giyrl @at,5 -4zkkcx @8,1 2nwk1n \
@8n,1 1uryp1 0 3z4qel 0 @at,2 @1ad,2 4pzawn @i,1 @at,2 @8,2 quvq3 tro8w -6xl9p7 @k,1 -9e1jlt @a,1 @vx,8 4ho2asp4dcts42ap 2cz18mj5muwpxv5s @vx,2 w8w2dj \
@16,3 @lb,3 @at,3 @ld,4 @8,2 v 1e 2i 2 8i6ksn @9n,3 @1ij,2 4xvsh @11k,4 2 a0adt1 0 @c,3 @lg,4 gi8rn @f,2 rbzsd @o,2 3jer3 @ah,2 1b4bk7 @9,2 1bflmv 0 1 \
1bfl1d 0 7 1m71al 0 4 2egcpn 0 1 2p8yj ilsnk @lg,e gjdgxo 1 1 5ighn8 1 d @6,2 ffccon 0 1 14146v 0 1 2 1dm4et 1 3 @f,2 5 @l,3 44ud8f @o,4 1 89oqgu @13,5 \
@f,3 @8z,d @3,i m @8k,4 @8w,2 5 @6,2 a @6,2 f7kkud @6,2 1bsw0n 0 @18n,4 @9h,3 3 @9z,5 @17z,3 @19n,6 @9q,e @3,o k 2 @nm,2 e 0 1 gjdgvb 0 1 7 @o1,2 @ce,6 \
@o4,t @3,c l560fr @6n,1 4puip @6s,1 17z9dh @93,1 14ofqx @6z,1 lxhy3 @8,1 16sb7 @ca,1 -1r9id @8,1 o 9 @c,1 brt6kp i -ahalsigb ej8107r4 r 6d3yde9czo3v \
lms7mg3vss1s 19 in9qwr4jsvdesr4806hjql98vytm2yc53 9fu7zzjhemz1xb4ngrp9zjpbkrupd28ef4 j l0j99bi5ls11j kda3zx2jzkcps s a7wuwgx1cqkqqryi9 62adkf85z563fnsow \
1a -4x22869i3ln4raj9eido6t8s89nd2dvmxm7cgtf d89vu3rnxlxeni42b534bj35hgtk3uggtokrtds t wk289a0p25ynzv99eeghbkh ta2mpd6ank3kemiq12ssrh40 12 \
-53tse63v1k17unwtg1ds wsaifl6r3fa6hivggugx 1b axaj4jwa5gkadkuf1dfhhsp0mttm6yjbw399oxkl9rokpn lam36orsu8b5tgf11jl6akmtfvx0zbrdv5bmbhp64t17no 1k \
-126om8ky89a26foonf8jk 2qcvjark9a9ujgkmdejer 13 -19tqu2cz9gvxsv69wez3n59ypsvnk51qlwa2o 98qruvh4un1f85gswyek5ywphv9kb1bkv63p5 1c \
lcpyj1272uy6ejhsk3yizot9c135uo1oriyz1o0w5eaqjrtfhfbfho05c sxtmwrx46bn96yypuxp39je0454b8y9auyu5yt6443je6f4w478rosfp5 1l \
8rfvg5fyp8o56i04jfb75b995zb40lbxdmgw @6,1 23 -7umkq5y5ogju6uitdaaxqzdh7tsninhnah340 0 1d \
7kb9o2qzt6mra5cmq0gepko2yqdhkdg98rdrr3u99m1dfw1wtt11wctgntr8q4fsr3h 780zcgbayz6exzaxj5k5095nlthvxyydnszsnc3ybspcbe9jhtqswmlzrzvzgf97rdt4 1m \
-129tpj52tc9dph9tn9c1b7w89esf60i4chw2d8sq4g 5k661f0lh3g1rcs0anjbbi0py94mchbbx5vxryekmt 24 -ynwfat389cft5a5p0bt7crs1pvvmnari55nviysqo 0 1n \
yswqr2eqs9fek6ffigzsg4jf378qn1j7ji1gqasmszqijklm60o1yyt26w8bwnopzv9samh5jfgxaqnu8szbz59mccmhrza0htxj4 \
2ko8zlb3rfnpkwccs82z3s8s523vdag95ic2rysy9b8r17u0a17kbfhar2s564rzbj015puwg8sovc7eimrtfonsvaqjx3icw7xh61 1w \
-1onawhfwjo28dqws9ptajuauzt9d1231z6vcseccfvfi3gmler85pg9zr7lx3ntw2qzq3abgkihjt5jllsyiq7jepitcf93ouauw3k 0 25 \
-a87pqrax0vrbw64ynshahpu6auqtxns78y8s1kqwr9hqivbf3h2bjplbk6qykegbnce78b6uxo367gjzeydycgy7ym9b3im80 \
1yzfb6d3nb87c6e24rmyjqztza1flo39b434fakn6d7gvkjx5dy4u79f4nksgyapisca2uj2n5yzwfh5rajrwp0m423hjzmhjbfon 1x \
-1zuxhkqdy1aj9rnqcqdbel07e38acxlkbtfp0hwee61sciy6ia4vdjedl3xb0y30stnknf97duwmyk4wbym40gn36fzivtgpqucyddj38f0yl \
2s7ed03mhw5yqcy54y8syvxq5fnfsugz3kh6qxz3ze5f20ovbm1tk9vbes4jroneoyiiv5mn4cy345dw5b4yaaz9hzncs1gh1gsthoqggcoas 26 \
f0n17geczi9nml9ueq1tnthvclf2j0fofhfx21e8999gpxibgl72vshs52exrxd7nb4uf30a8inc2el7ljuqzahuh7s8j5s0vquo8l6kzf9c \
p1ul90wmh1hol8ja8k78pzfjcwuy7m8rw4aoqhrzujcri67twige2gtup14xx5uo8mmpsens38is1ch1bs8kkqtdhwu70d49d77df6m4362p 27 \
-15b9d0uqdq1qajzkolf4d94ot5qqh61u8ctvvwah9llqjp6h9oaujk0j2lnjhlewjqsvll5gzhch6mqh7t0wnp6ay6kqf8zxx0lst1es7qj62czo7pc \
2ddxqorbqm94rgah5qwslf3pl2bkfyzxmqn3dckaphmejyr7kkffnz7lw8glrpd3if6ch2e06ofti1u790jw91z02uci1k7x043w2iwq622ayjwgz7p @1y,1 @29,1 1bilihfosnn 7sd1aylk35s \
@18,1 bjvrboemwb6quuvvbaxog @11,1 2dtn4j1zauz22d7savwrqd7utmp5y07mpujnk0 @u,1 24fhibq1tntlm4wn6uz0n9slbxuu239ywrtino3k2kg @q,1 \
laam48mane5slmaqhk6qfljl25fjwnerl2bzkcwc0662zciu9opgrzeor5vhkv30lz7ahtuuxv63jkh33r8240j9a0heb6m1mvnny8 @g,1 \
1807c4vq3tcf9mzvml3akftj3rgujce6jklzs96m27a7dytw43t2zzafbqprewkyszttype4ufjsvx937cru7mey5jn8zyzb0itpd3xm3oep78y2o \
q39b5kcl4ssgdz78r80qjm4tfpj8voz9y5212u79sdug3mbba8psbrboul2ngr02mmxt7qa21gu0ik87r62urlp0v9tih6f3196srrzzumpck2x6rcn",
  "244qdf2vyq2ffgdd4uxw3a7e245gxvm67wcysiu30az4v06no9egkclpf7y1y8kcooczsf7y0t46gcuga769zifnjaj1rhrkrf7bjhwla2806tz6ltzwpse8 \
urln4n7reyjdvpwxpxnzldz9ndtqom79hz4v0jkvott0jb014w3axa4it6siklpbd0r01vm773rlrp01c28jf7b0agl4yfz56qt5fchyej3k99az5w4pcvfjx \
293ai4cqr1pg1znbmzoex27hxtk4h2br5br9ead6tfv4skdiubt1t42isozl5l7czhwztji4o0vpdvwjp4vdnajdewd1558xv5wef2oixlqz57tqmtfa9wbethqg1s @ce,6 -2nwk1n @2r,1 -m8ztt \
0 -b1zdd @175,3 0 @ce,3 -44hqh 9awbs 1bn921 @4,1 3gd0zz @ce,5 0 @n7,3 @8,2 2jrrzd @e,1 @ce,1 0 @ce,2 @n7,8 4pgghxigejzz6iob5 @4,1 @n7,2 ppy0c7 @ce,5 97 \
b4 @4,2 1n 2s @4,2 @c,2 v 1e 12 2 s7u31 ntc74 1 @b5,2 6 1hm6jn @xo,8 55161 @c5,2 1p902v @c2,2 gwkzl 0 1 46e4b @1fp,2 it705 @c,2 11mdmn @nm,2 1ajv0b 0 4 \
16z081 @9,2 16yur1 @1uu,d 4 @92,3 968n0h 0 1 3okeyk @9h,6 @9e,4 16 @9,3 5 0 1 89oqgh @i,2 8 @a8,6 @16,7 11 2 @w0,2 2ql9wi 0 1 dss710 @l,3 @i,7 8r49l \
7fx28 g3jc9 @2d,1 2cbneh @29,1 14s7ul 0 d5bh evu4g 82bnx @8,1 -3op2z 0 o 9 @c,1 lu7hqq i -ut3zh0b 12tpbji8 r jf4rps0m49f 208hlrtbo64g 19 \
v5n4nk4mtlhixowjqze05bv6ap2ls6hqf hifmbn6q4zuf6ozfnnka116qj1opg91szk j 385bx8wyjoapv 2sad9i57wbcqo s 7wefuvag10ycl1khz 56l90mkydb3v2f2tc 1a \
-53qd770nr3mutjtrx30286sznyvuqar9ifcfxvp f2th26dg9l868lwxcdgf1f6nsk8bktgz0d4lzi8 t 448w8grgwbfzcik1awgaov 56117bns97oqovwjz3mboid 12 -20ckbnlixjftc8vuqdc \
m7w0n81skqaj76v93zp 1b 46axwuq6vd85aph3myoyh3zt3yjl6l9a5gwb2fkwucckqf a0sftt5xaxv4v3sm56xl8vroao1l4nu28gov4l8eaqerw4 1k -8fc9egzmwr2v1un0yyo @6,1 13 \
-1g9s5vo8bspdjj2y9zak6wu9sztiuih4s1s 8ckmamu5mn6gxop8d7fylc0zzwytqdvnq2x 1c 13bw428n8vn01a7z4oyywj80k81yp526p23nph7ocy086sp7ddl8op0pds \
1cktk5ofimoj2d4wrzerfdxvn0r4fl84a62ddorogyoe4iir52yroq0rsb 1l 95l7b0sn2u0ksdnmhtsdugjlymqlh4gjr4 @6,1 23 -7qxd8vdegryrr9gh9e1qu5yjvq1opcqvgn4 0 1d \
e22gfcgfpqa7p9uccfgn7ktr2ct2pajtone0g6679oe073xutrntf6e9unzwjimh0 5pak7226al6yzn0uh2cpz958n852fqakny1i3sltyamovcw4n3r1p2czzkvgo88hm7 1m \
-18aaqyvy48hla1jgm8jcnc78etqnw3sxm4f14xkw 70uwu8cayawfzxjuldy0ilhwexsuan5n35bkhqeb 24 -1nz80164xwxx1xm6u6uz28jddqahlqszeu1s1xj4 0 1n \
rzatwf6g5tqamnzohax8ki68yrt6pnjunnvlo6w7ggwsxpk6pwqowna86z9lnusofw1u4jvnw0so519p7m6083hqg8dszud11wjk \
1x590zbz7r8qpch6r0vwfgbeqlgrpq82crljqw7l6xrk1eng4jv1rzq5wgcr3nhlopgfx9ui6zdl1kletixvgp10di83r4k3fq9sx 1w \
-1b60zrpmco7uoduj3rk5w4clwizkjyvzr6vd805zjfjuoaodhj2ifj3qc1d5unsa24lrwov6gpw2cp7h4je0cb1zeur2njn25tc74 0 25 \
-3zosa0629pkpbzt1y36vu5a6pzbqp3m33y7ljpel67r3pminrvom9uiwdmiapzxf2rewd4y1mxpd93ub6nkj3wrmne6ni6rr4 \
n1r0brzql2wwg5q90amt5fswv5l8kqos976kyqj2b96ogvtdimclbwpytg917tv88hhb3a62bsj0iv4xubahkcc4i2p91ip58r9n 1x \
-35bf9bsyt9efq28nzpnvkhgjlsgtj8p6os4bd081pc5fd8xaai6by974mz6ila24bssh8skfpybwbcdjgk4p02r6o4w5ntf1hz5ywi2i03hb \
4csort9l4skgyvnhq7ocdlgia8elf6nawrvj6s3teqyx64ibcyq0p52bovdf85j09zbgs7b5f8u33acri6kfx598kz425l98tb2ywdjslfca 26 \
1d357l3lhnuhsmy2pgt3vf2872y9je46hl7xi0yfyel20mu0s4ohch77ux2u2f5ffxx8hkrg6h03tuk7qklae5ctsrtu03eu4m4zjt3j01s0 \
26ecdwmskea8hftqv3u66sq9547aplbngdxrle1wpdhgl295ohd0ckj5ufopm2ri4znqe3nkpmf1jn6dr3a7ykmmahk12smmenjhg6rwapo5 27 \
-1k23epzlf3ggd0qxgnnrkwaw5c563rbbii37015bf4hzz200aeub02dboq4bshv401xnqc0zuy5hrz1wo0dzzy1dqo4mgybve9jr57let0ald4myf4 \
36jw5i1dwxubxzrep47a31bbsbvxyt49fmo548um3w6pxx2s8dloqlyvymps4m3xugcunwvv9vj8zit3mmwxjrvd3m7jcvdp0dvssv445yok709tml ax3qvd @2b,1 1ketylgfoxdx a16g0v2mcum8 \
@18,1 29wl55wuowj2tls1tbeo @11,1 33o7y8rf8vr2zjrn4cxv6ihzjsxs5kxzfxts @u,1 3u2x9czvv5w6zolwhfcunfaah4o48kgpc0xzfkmio @q,1 \
io7t1kzpzr9x6h8lrlss61n8ne727psjv75hea3acqj5y6wrttfp01sa0tf0kiu53b5u7j008areaued2ngfkq9hw1shrhziezfnk @g,1 \
3nc1fwvo0p8tewy38td4r6qgpsjlbarondpauezz1lyjz9vnzba1j8zj98k6823gyv1hz2bex8b81o0xbehd8k518tppc0g2b7v6tipzy1z1fytc @f,1 \
9b1lngsjda2ko3qqdzqd8l8awj6pzuunqhh811ol9xku85k2hghtct4u8w4pje8tdurp0f5v87rxg4d7ox0d74oayrxlaaomj21qll8iywlky7mfogwn74 \
l2s9jwb5skdmxd7zpewaplhh4iumri5bcvcleah7w92f6oz2id7uq14vzsj8w8fdnm5qu8a4jt9ye8oymfnalu7g4eah4lp4s67znfwx8kke7hrf7p725nt5 \
1ie7nxnsvs1pztt8yd3d5zaxsuwgpjl2zaonvutan3ycjsgsnrtfpdev8m89eo3rak8pdna0ig8zxrspme9jmicc8buju2z19ug1b7wgzqsr3a6kb5ayqq9pwry5c @1ur,4 @v9,4 -agtsd 117lb4 \
-296icb @1tl,3 0 @v9,5 8tht 4ng5w 1tcv1 4rgu8 @80,2 @7w,2 0 @1ur,3 @84,2 @82,e 2nfekk71wzgqjip9 1tud0mlrl3a3w2ow @82,4 @7s,4 @82,4 j 1e @a,4 15 2s 18 0 \
@v9,3 1ynprd @7z,2 2t @6,1 4 5xlr 4ng5w 2 hz52x @7w,2 28y3p 0 @v9,4 2abwb @9,2 nrkuj 0 1 26p17 0 1 543wh 0 1 axjrx 0 1 2qe1x @aw,1 b lt8qf 0 1 8vcvh \
@8k,2 @v9,3 28y0x @v9,f @rf,5 89oqgp 0 @im,4 @i,5 1j @r,7 @1ro,5 ax9db7 @l,2 2t21sz @9,2 7 @ip,6 @x,4 @v3,5 @jg,3 0 1 gjdgwv @t0,6 @l,4 1iec47 @2n,1 \
-2gd785 @2g,1 -10ukz tro8w ahond @4v,1 1kgdv 0 14yz bwo3k -pe2n @1ol,3 @c,1 uhfjg i -ffgfi2b f1xw9og r 6ieg9nafn49 3w1j4tcm87wg j 4zhfv93 45xz7k3k s \
-omalpy14px 7qz6dvvichz4 t 7pyjf1j3acbfre5y7e9 vvapr5dm0zpgdylreew 12 -6g8lc6wsw9yjgg 3fbupd2es8fi45n 1k -1cvsi09akawkbnk 0 13 \
-ld3yvcy68lubxpv2m4lkmih0jtfxfk qcpnwxstepff65vc33rwbkbptq424jl 1l 1dydi78mu720vd6orv9p188y15roxs0 8s8jyz9lswh521yg119arurwlwpcpij 23 \
-bzeg5tryeoc4t0uuwukmfe9hffiji0w @6,1 1d -1o9nzo15jwfcyd5ga7ev5g632083jdl4i7nf 4zrpajnugrwc5mcx7bu2jldfvm7d2ks1f2p7 1m \
-46wt9rsvosx22kfwromuw78ee7wntpf1kao poj1i8js3zh5y1ugh4andc7esvwq2yv25j1 24 -9u3rirphwjas9irj6cd3gmtnkc2b6f3vfnk @6,1 1n \
-1rkqt8vqv710zqg4k31tuatoheg4oytafx37oqo 1keqm40li2lowipc0z68tkrcsiq2i7fgfm7ij79h 1w -pjd2qixu5rbwjntnb9pvhoc3iyl33aii9wk2e94b \
1njk3c8mp2qwabqqp14lb7wvi3rin7ubchfxk9nzy 25 -r1dvm8en4z88nd8bfcz5xtzb41ovg9mm9qobb4fr 0 1x -uecdpaft2mapqznetil19i2r55pzqr5hvr5jlhnspm6al1cnt \
v98qf9cfswpn2xukifwvldk0e2fyaavxqefmweh5rn290eq3w 26 7qg76kivsmycuj4e35ps2p1xwka4azc3pxmhq5sj80sg95mv4 7tb6ltc3y86erqgn4lz7wce03ilzkkpzfllwq3mafwrk93oiz \
27 -2u5rkhpop2yscpqmem8rvvsahp5x83u8ciszl3wsimc5ho649dey54jna 5mr15bi8gamrbacnvkbobiyps89v6f1gpjaj7n871jw6wm9ex979h04ip 7mcvv evu4g 1666j01 702r8o140e8 \
@18,1 y0la07kmuv77j7k @y,1 byg8arwhw17n2flqh028ehp670iegqgw @r,1 c3tz5wll0a3cyyxwo4s6a72zgugcijqaa3thc trs1o4bcjdg55vdcikanlyfr1vrblx5o8pys4tzz \
15aj2b7mbm1f8j55pzv4icu45d1pdy9le63a3ggni8 @g,1 1hkkq0ffjhzm0rfirtuaowh97861jygos8f143ktfs3zjaxcvi8 @f,1 \
cj783ntilrtd2rflhy7s7c0bktd7mtp42v8vi8rvc2bd3ld11csews6kjy6f4 hvdknmo0sjtu7j2m45sugofnbnu6f44v33hbls521xv04z7zdmnx3izmuutnqe37 \
16semeg6cenlijgsrtusgtcqma4xtspkdmfery6zg3wjzze0klgtz4nnege59urq990jk @88,6 @1ol,2 cviyr @4,1 7vy1fd @88,7 @1ol,2 18x163 @6p,1 440jvj @37,1 @88,4 @so,2 \
@88,4 @so,e 4ma3x9ifuvw2mxvx @so,5 @88,8 @ga,7y @10q,cg 97 0 @so,4 kx @2nf,3 3r 0 1b @so,2 1a4cpf @1n3,2 1r @1xh,2 pejp ilsnk 2 jg8d evu4g 1 3dsxb @1xz,2 \
@so,3 albv @c8,2 noldx @c8,2 15k1f @ch,2 57mm5 @6,2 2ylc5 @c,2 esy55 @6,1 b lopv7 @1oc,2 2erdfr @c,2 d @i,2 3dsvx @so,d 1 1 gjdgxv 5 @c,9 @82,6 @1mi,6 a \
0 1 i 0 1 19 0 1 79 0 1 gjdghh 0 1 3a 0 1 12 0 1 k 0 1 c 0 @ld,4 @x,3 5 0 @1yt,4 @2k0,5 @1l,7 @2nr,16 @3,7 2r88tn e 1 gjdgxu @l,h 89oqgx @9,8 5ighna 1 2 \
@c,2 5 @x,3 @13,1 1 3 @c,2 d @9,2 a @f,2 h 0 1 n @c,2 1x 0 1 4fnxvf 0 1 38dmnp @i,2 2d @c,2 1 6x85f 1 1 dugau 1 d @r,2 3 @13,2 @10,3 5 @9,2 4 0 1 7 @1i,5 \
1 gjdgxw @63,a 1 89oqgy @6,5 44ud8h 1 3 @9,2 b @o,1 1 n 0 @1x,4 2ta0zp @f,2 1bkc6l 0 1 17 @i,2 v @i,2 h 0 @yl,4 2 @x,5 @13,3 @fn,4 @l,2 @r7,4 @1l,6 @3,6 \
@i,2 @63,12 1lnevd @a5,1 -5ejej @pg,1 -jgt23 @a6,1 20249 @v6,1 u0ud @a7,1 95 8kn4 -9ej5z @8,1 k 9 @c,1 hmp1wg i -a2k7v2t 9slx20w r chozmzqb43 7af1ehm5s74 \
j 1erpupxl 1j9dmo3yk s -bpj9ylfibqn 154j3xxz4npog t 9uvvoxy6owowvwi69f 11bi9l8gc7oenqgo5sg 12 -1f7geihgiyx1sw 1e59ejgk2rfjpnt 1k -k72vs26x88fhyo 0 13 \
-3sdph5ax15xgktfzslwbz9patts 39wvpow0fx5bji4aa9lpkgkwwqtb9 1l 1hmk4tzs691gon85p4zpm57alqrk d3niurk1rola60h552eu9ubnmz99 23 -1fvmlz0oojt7ja7egz8hhnrwwivi8 \
@6,1 1d -4tgz73iumgzaqllaftg4pi8r4t2n2jn6r bqb8chp4n5igw6v7bsj11t85krq8uxu0d 1m -7533eel09nsv54uud7of9jt7y1t50la0 12e414vqlqol6763xsrwtmak55skfwj3b 24 \
-2jph7y8ppvpbdue02w81bzanttkntmv4 @6,1 1n -37keux1nyey1pfzeabicrnsdj5ijsldeyesm0 3qo0bosy36x5419jek2n9x3mfjmv2wvo1suqv1 1w \
-1p51mxi850x43ml8asr7i5n7h2c9qw0pp6sbzt 0 25 -1rglicpwtmqj348taf5c8ab2e64xrni58ggwtm 0 1x -2399bs22lpvm47dwq4v1kfpbqlir2oqqnzdu8dl3qlu4viqx \
289jlglwhbbzh7wwobn86e13nbx53w7sy29h9qz0w8n96uw2 26 3ol5kb22vzatw837tjak3kbp91kak4py7wz5fa0c5lrw4no 3nccfhcxiijm1zuxtzf3k9v98q1v9n9hwtvvj84y6xs8hrn 27 \
-1iqitrlbd2yllzl7yrwmgeqwbnjfsmgb9s9kokiu2ja9r3bu2otpxo 3402n0pd30139v1zgpsd5kbxflasgzcphj5ap1gr5v60p7ba2d7205 ju16n @21,1 2rgvqelj g75f4758unsw @18,1 \
e3q5p4e4d2j8w74 @y,1 zfx0z7f1rt7g01mqx0l4qljbipk3k @r,1 1i62kibl55biacnarg30m3u62hhp51vz400 @q,1 5e09npphnmgcc6eud2qz1f3swl4hhlsxi3eog74 \
144rsqay8nnzqlygc5tm370jtnykjy3wh14qmvhig4bmlfg1 73s83jon1hjlgjxdyzurowi3t0i9v0bxwnj3u9duistcy8k1s meexejh0lltgdesoxyh142dvx25ozvcapfgjeoy8dflqn297o8m01 \
1f1yjb4fkqrnghh4weefovhsznyankmzbaydqbt44qyedxrdnezp8sujuo 19tjj3ljyw10y9i9rx0wtn83n0xmcyu9oh9l5r9fnj2n4f4g0tfkhrw5dj8p3 \
2yd842jsd430ntm0n1jq71746070evrms4rfot2pfoo0z0b35aab83ayxqz1yl9fk @s7,4 @1sx,4 2w0ar ntc74 gofcj tro8w @g5,4 @1sx,4 77vgyh @g,1 1q3381 @31,1 @338,4 \
71ej1l @23w,5 glyteh @6,1 -66oh87 @k,1 -896utb @109,9 dhxsig8m1rq62x9 @4,1 @109,2 6mepnn @ec,1 @3bg,8 @109,4 kx 0 v 1e 2p 0 @18h,3 13y703 @32k,2 @sa,3 \
c0snt @19,1 3 v7yq3 @17n,3 @s7,4 3 @l,2 1 50tbt 0 1 5p9r 1hl0g 1 ht4if @9,2 15xz0r 0 1 5hnrp @gq,2 2qtwt @3l,1 7 bbet9 @2o,1 4 lrpzj 0 1 hesnb @1w,1 \
@sa,d @zc,3 a 0 1 ciksf9 0 1 40sogi 0 @9b,4 9 0 @21n,d @eh,12 n 1 gjdgxr @9,5 5ighn9 1 8 @9,2 d @6,2 gjdgqh @6,2 3n 0 1 s 0 1 4 @c,2 7 @c,2 @gz,6 @u,3 2 \
@c,2 @gt,1b g @um,4 0 1 2yplqb 0 1 5az4po @4c,5 4 0 @v1,4 @cw,4 @ug,17 l3fwy3 @78,1 2022x @6s,1 zyx69 @70,1 2cfynb @6,1 16d2l @6,1 z0o7 @83,1 -1sch1 @4,1 \
o 9 1zxuci niisw7 i -8q1t1nd ag8cub4 r iy1x49q6s05 25rzi4mre0ow 19 uxp537zoi3h0j0l7c2l37nohvxlxkbqt9 iuspxq0568ug2z5woezlix85d3953dx1j4 j euez83gcc98t \
d790wurk9ie8 s wwdb5d4hg6uocwgl jndoh4gxihvoaubk 1a -7yjevnbg8adtnw9dfaah6ncjbw0azqg2eku1tt9 ntg3d7dlnpyysaftbwv6z6zobctzt94grvjvgu8 t \
9q2bnzccu5q5ubdcdmcmb 1djsaebmmbbilrs9283c94w 12 -4bciy9wq8owzue3eo 3bucjbth5cl4eettht 1b lyiy5u9nefp7cmk8vummpkbz43u4stnok5tjzxjgkt29 \
1i1zi1lpvp2y2wb2xf6l3x4fi8ppyylpmn07gcusbrfdw 1k -1agr7ah0p26mcfpxc0 @6,1 13 -2sckwtfz5y5ry2rmclxwnx4swxnw0jr4 2i2jmf783ianr5krspt18zn3gwp7nzvp5 1c \
4193y1n5j5ccsmy1plj1xkif6jnjesgmgnrmhy420905tkfc2gy9uq90 62cva0nv2oabal24cs7q6ahlkfvb437oo2yvk7sutv3o3nwxw3ljz16d 1l i42kwuys8z2yq8cg7bgvgy5dagxbeo0 @6,1 \
23 -250d19myplttkxb6iy6epq7bhklxcfg8w 0 1d -64y3nu5w4fbuxqb49uoa3nd9vl4erg2fr56ky38m5ocqr3sls7m1iead4de6lzyj \
1ksgj0fxj09p36zoz3c00392kdj1qopwom8exorgsougq1nwwx6wqysw6vnol5sjk 1m -1f4ljdj4907m0aawq3ho4ylacfh3cu7jp0qo0 7vai3371dqzpj3h9rfbn02w834yyntwsq7d1n 24 \
-10u5x2d4s5ccqffpi96fq6rtcluzfimims1ds 0 1n 7zlhtgpbyyaq5kqayhsc9is0cp06lxbziq2gdxfmu9bnrimi87evn9cj44c3a4u1pxow82r5q3c8lcxfyilmcpb6dj6s59mo0 \
itcnm4287braq3w0fqxkayj4m4i6b3vrsjyh66dkn2j4bivydnvgd2znvvghf0rdvl1o7t0wxy4ubxuc0v7bfkk8dfa3h80qj 1w \
-d9ifyslzha0wgvwzg8g9d5bri1a5uxedn9fl7j45h7qcg6ug6vzoe1meie75ykhxdka07je99kokudljzw5r09g7tq0y4kqo0 0 25 \
-2v3l5m5cbx28udill578kvslejj2zgmvlek4c0jraatnnf7v0g5j2r2ij0zrswac1lyggj7oy695l1wunhh2q395piufi8 0 1x \
-1l8rwr4v653gv9tiy4r11c96gi25en0lq70ii6rxqxyxk7xyffk7fs1ta2fq74ndqrj01c0bjks4ywwj7dyqheym7zcwmndalepcjgz2x \
2aasegivbs7qm5sjcuxvzzia8yor2h896bgmzlvkbgrbhr2nssnim23mgj4n3uttdt4tdy8ftbk85itrsp07pbtxtn14hrfgbrtt9pitn 26 \
1xmxe66s7zbuq49jhazzrlieoz4227j3rd6sjqpte6cts9zhewi864jfc5qwc492pxuqs7e6veyokff2vo269lqb3kisg5f1q5buj9c0 \
3aiez7ydfj12br27ppu2vnrrpv8a6g64km9k570t9b67wrgsifc9isy0nszhfmsj9szqh7jcoxxg26y8ciq87o8jwln7wrz7o5ig87yb 27 \
-ukeqs25eskapwuq3xnjwh8ei792gcihcx238fzcko3lqzptcz9p3aydtywop3twcyhii2wv835ez5ni80meemr5p758kv6fe2hjhauelif4000 \
1vydbuxkn6v2hl83cycltjpn5bkqsel7zlro4n0phmm1i1zyzehi6z983tunsvxheg6alp4pkrde25dakr89lx69k774tiifyotwu86w5dvto4v @1y,1 @29,1 eunniym0ap7 2p7zdnsg8iv4 \
@18,1 c4njzwjc8r1bw0xssg @11,1 o3cnmrrurao3s4crurrjsm41h8x0c660w @u,1 acefwkuyi4fciwmv715ndze2xnr1mxesgl8ha8 @q,1 \
58a3l8p5830jqhnyv9yzcaoyt1n610uot3jauiz9912k102ej3vdicu031v2pyeg4m38jcuzp4jyafgyrel1vzy088a35mr2m8 @g,1 \
5puizfo2ddc5l5ankh17i2674w252gm8yahl6rsnns3pks33824akibv74n5mn4xnrpy49u1rr1nlvyfiprrhi97g70x7kyzhdkztbmc7aps @f,1 \
5msi2nhwtt2oxw10arboopyw26zxf0mlacp5brd4j4i9t10lrj0y00s2s8ao3d8m9lfsxsb23zcd9chd1mcva47ovuvkrufaf5s1nqstvpl2j1vnuo0 \
c8tlywgbye7xzstz072b8yx3egsben2rz6r7js9b0w7ficvtb0jprbgydykyphp0k1qnwo2ar327zu6t98n1zqwvm1tv5ql1fpia4lnwtf6ua048bzqgh \
w9ncbj3wim0yt07agl5z2891vkvr8sy69oeazg1z2eufzxgw8e55tf5jtmzetruq8j7qocegkbfrj30t12ep3m8myrt97pefi95zwd3wnaxid5bdi0v2x50zk @cz,6 @ss,2 -45hnjt @4,1 4vto3 \
@2x,1 @cz,6 @ss,2 j2syz @4,1 229i5h @1d8,3 @3g7,8 2peas5 @e,1 @cz,1 0 @cz,2 @ss,8 kmejlf02ztfi5jg6h dthecqsgfcsdecc1s @ss,2 576o11 @cz,d4 @4,2 3 5 15 \
@1i5,3 97 b4 b p 2h 0 @cz,3 mu985 @cq,2 @1yf,3 ezczn @1b,1 2 1edc4h @ch,2 a6ril @1yf,5 654n @dh,2 dl c21 1 1htx3 @159,2 3yokd 0 1 ay695 0 1 lwca1 @15r,2 \
kk4lx @15r,2 44047 @e2,3 @x,2 a6rft @15r,d c @31k,3 @c,6 2 @8h,5 7 0 @150,4 3f 0 1 gjdgqi 0 1 1k 0 1 g 0 @2s3,r @3,c @2sf,3 i @i,d @3s3,8 5 0 @az,4 j 0 1 \
x @i,2 dcqx63 @f,2 36mjkt 0 1 11 @9,2 n @9,2 b @30,5 @2i,6 @bn,a @bk,d 6 @38q,3 @1x,4 0 @375,4 61 @c,2 6otps 6otpv 1 i @6,2 @38t,9 @3o,h 18y35f @6b,1 \
-539dj @jc,1 -5p6q5 @82,1 4yivz 0 43nv1 @6d,1 pifz @6x,1 -ugm3 @a,1 k 9 -shxmp ek1q2o i -upc7xt zaf37k r ergyjjwhs0n 3cdeakh71p1c j 1q95l3mr zqvthbzk s \
-43y0hiq21kvd ih31lnarilxj4 t vvw9m0knrza5nkz0wtd 1o74guck0pszio058eo0 12 -bbaez9fteuoszk 41liarl6c8nozz9 1k -h4q4adck6vyznk 1cj63l7242vwbzr 13 \
n7hghhwh6wcao2x3dinopshl5x3x8g 23u2xvblo1ts56weop202ghrzo3s40kp 1l 8f9ip73gkkrck865juqlhsrmpr4ifpc 0 23 -u8vislwe14xosljxl479b67weq8buo0 0 1d \
-nixw31bj4hbzq87p0zj038b5pw1lfzio938 1nc1eoz3yt59axje5nhvg4cmbqh4dv57a01l 1m -12pxttihk66a8x9shixpqletfsvdfj9j0hkw 61k55vkqjmva42z3wq5jb3y9v12s2u72oo5t \
24 muewvhrcl4wkmxa41e0spx07jyozzscy9ds i4ofhmq7mwluc8xbq6glxbutl38c8il820hf 1n -cz13u829wl0awlug59acsshoba32pzt8olufpc \
avvwd7l4rarym6iohoezimo6s2czs0m2pshaks7 1w -6j5z50ft8h1xyrnacmbf1ytzpr7rnopkhfrgiw8l f4aaycjclwyu2t1y0jwtbvhleza1owunrtk0ov5q 25 \
-6sh6p2vq5yqb4mmx6fgtvb2en1wmvm4ndfprp9qh 0 1x -19d76gxbqrhkv05q55nn6olronetyucbcp84uvf5serxw87ax 1bd4xz129i8d8i05oy58ybowdfvscqxo6tv8jtf30fhuki25k 26 \
1anmkqfgzf1opgpfi6z5dlpm5wsvwskw5qnb2n0cf5fch91c 16mmg6br8k0bwulqq1xiuw4eqhw7io8pdchbamvkpl59ig95 27 \
-32nq43yns1rwwg74vb8bwxtkfkqxp3qzq4waduijt553rskankqury1g 5g1lpxpblaq3876xjgjvvzy9cqwxgpb4w82jf5nlo0djwtdl1ex2a9md 86ryx ilsnk 28fhlbzz ddhl69ws6s5c \
@18,1 19m6mmc70ty5girk @14,1 e467pwsyyk8exkswimgjak9i0wfooao0 @r,1 yu6k5ds7kjigml5e58ms1puhokuj61nqgvj0g @q,1 9t9fbarjena0xwd01y18y30dkxqamy73n8ud52tc \
@g,1 5rkrrgqow703jw8dxgpi3bb16vr5ze90hfta71h39tjxgmyu8 @f,1 chtjj1q47gn3ovbtc9zu7x6stdlwe3bv9trcsm7lynlasy0pqbr90ehidpfk \
ilkqv1nz5ugigs3rzcfzkuz11buo2qjazoty88g0pkxoyc4zi3few35qidd2vi3 15dgd0796jai5ykjbkfje5w0douhppm7vj0qln5adlk47ejsv99vq9m9dwi9rjkxherk @bn,4 -cq2p5n @2h,1 \
3ni417 0 133p0r @2j,1 6r1543 @2uu,5 -1obmif @2x,1 7bzj29 @8,1 ho043 @2t,1 3go15t @6,1 @bt,2 9 p 4j0lwr @2uu,3 @c7,2 7tq131 @q,1 -2onjcj @e,1 -1ks1iv 0 \
-4ai79u0w9 b7qqfsvih ad0cdd51s 0 yanqxw8ilmahq7 1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs 4xs2v77g05o6t39 2kqkyspm5s7chz4 v7gc7v6kn0i3kh @7,1 \
wmkbf3 @16,3 @224,4 3 5 e p @a,4 1n 2s 1f 2 6q7kpt @1u4,5 4r0vb @ov,2 1nqw3d @229,8 btizx @b8,2 9vyop @bh,2 bo81h @6,2 uslwb 0 1 l20sz @u,2 8f7j7 @o,1 7 \
oekxb @ct,2 29r5if 0 1 gcnrt @os,d 6 @34h,4 @34n,2 8 0 1 gjdgvf @9,2 o @9,2 @219,7 @352,a 10 @1ty,7 @1ua,2 b @9,2 4cnv5p @6,2 7u1ql1 @6,2 3 2r88tm @1uy,5 \
@c,2 @1up,e t @i,3 846hez @i,2 2t2bu5 @1vj,3 @1vp,3 @u,7 3551uh @32,1 -8xs8b 0 1wojmd @3c,1 1kyux9 0 djugn 0 38tfb 0 -ec3k7 0 o 9 @c,1 zywthk i -8agq20rh \
b3nwnn28 r h2ow9kep8n3 1nhjp1qiuw3k 19 5bowzrl41tew3k6hzcwn8snaov28mr 4uf96mp8pdvb27cjl7vvttkmp0aeark j xdv9q2sa2hi75 lqk2xgrwt59m8 s 1n2ejyks0yp3hikn5 \
nan9uswj1swzhc74 1a -4tqpeaouc0pfr30bz2nda9nvuva5f0ppjw8f 9hj0x5787jnvizqcuhz1ubm6crx9allm4rnk t 1j90g38w1wukhd6sphmhwpj 2l6gxkx6ygfvvbaii2vk8lgg 12 \
-93ayhea645hy87r7i4g 1qlosq61t1wl0tfmfka1 1b cdut6wlgrr97g1ztvc7p50it2cl8b8ipps6esmztml rbkgbe1oiwlwh5iq4hp2negjmr0clrxgxxx1p3z6og 1k \
-qjadewxgk3tfobbbugw @6,1 13 -3zpy1bfq3xtvub7zd4v1vc18i3usmrx8g00 2volku54qkkm9k71yaox91l34xdmp0784sw1 1c \
6228r6535d7hx6mych8hyknrapuhr56rre1svvd9xe5hm5khbk3mko c5rxleowh9d6rbhld5u3lj8wt7il7ezj1f0zq21lglm6vuxwqsi75d 1l 4fch01gpldmkijls0czbp3vfxa4jtmq70g \
et884b0od836ibakbt9w5daqf1y3kllqeev 23 -anjoe4tevgyzznun2v126zuuo4oj9yhbjeo 0 1d -1qxi5oq7o29v93y20iof4cxhyjegzp1xy20bp2bjwmg1t7cs4fvns4itdyvqhzf",
  "b46xy02mrg69dtcuyqsu3odg0s086tdj72fsw1cs7ortw47qa3fw2epg6rekvgw 1m -ggyqp0nj88t15ws2r9ivq426n23ujb0gl1trcwsg 24exlrt05ookrfh3bysvi278ku760fn2em0vyx6kf \
24 -2349s4lvdw4twvjk1xnhqdveko62qfo97f3vnk00 pgz799o1w86x55p3zlmi0qeuy2e057osvcann26t 1n \
2s1zrtq0dx0v0dr8rzlsnwypjamvudygur2h611erq3afokhdwmfq0934vo6giw18bhginn7wl9j8797q2eai61d61m2o \
7byq59wfnfivigwftomgtm81dbpiftfxujgkvz1ue8gee2knwgdrb553psglve0lloxyflp8qcaqp30a3bk4zyvl7fc4j 1w \
-54g1aioy014jxmchkavbx4pt1f8kia22soxusffh6hkplrphoblk7xc87eveu2pgwok7xhjkciaw6xbepv437fp37flz4 0 25 \
-26inh4abewz0r03jg72xvfn60j1y40dqnb2ir2pncyvckeu0hhmylvmq8naz3nqhw3mo6v3ej1jkwg6qjrezld91c0 0 1x \
-6njifu5xrtai0gr2biao3t9ija17i8iumttfy33qxbhiy7d8vfnecop9e4kqt7dxvw2cmto9dci8sqrmbqk6r7xvi86lbngrq0j3 \
8vygy7tqc8hfn4jnzu7jz33nxj9ea7dbyk2eiw2t8gve011ins7i27xs95wyhutzcor3ss9dppr0wmhqjv8ojv7mnc2k03gwk1m2 26 \
322g1dczt16xn7o3uaqzvyggnekiib06of7ou0r87slod32wamaiebjoavnxi7wkcbsvi2g4tsk4m24z76wd7b5lyhbg9v47ugw0 \
4fz8h3wv648ptk9tzx3rzjjtyrmp53onza179g1em8fp00irbw3r13yw4kyh8xezocdjwe4ouuvigb8v9xmc9xltbo1a01qga0t1 27 \
-2vjes2147ap59x6lu092n3bu8p2gj5y795d40tqnqo997yhgqm27358obw5yvqho5r2pelpz0qrkwk4yszhw8yv56r7jlhmp497zgql62o0 \
5ybsojz25nwzkv16cr1gdfvpbvy9w1gxxvbzofr0zdl4fzhvllecmjdjni6n7r0to3eefavsmjh0b83tavb48a8ezj7x75qfksd4f1uknjp 4hv3op @62,1 1yfhjkl8cpbb x1qxwyqh5tz4 @18,1 \
b3g30qu4dyfbrpcr48ow @17,1 lulfq4tx0a7drf6vma1qr0qm116krnleq29s @u,1 1bmqdbehvfzvcmr1kvn5ba1ezbfessyw0p5lznt9ts @q,1 \
2r20adgwgeu0w0dr3eq9wps3w0n8twkbdn7g9gdp6gf1xiz27hxwnpl1xoxop7gkkcr3lvdv4yrcqkvijbh133e94r4rnk @g,1 \
5yvf53l2y01kzritf3xytswci2fiim9aaf91i08cf9myzhhi4st96mrapuqwdcko5et2532rihfoipovcbnoq7l2imi7phvo04ozdhxc @f,1 \
gvpzgxkjlheamv4jsq138oridhxnlame3x5oagug71gan3vgma7yfmwj77iiewbeyj7hzhxd3xvol1amaj0wn64flrz7770xzuvnzd0q9csaj9c \
hk35bh9y4su1c1lvwuek2svgcr5z3sdzy6oc4s6j56dz6mka3eroqhamzdrqkok8btc4r5onfzq4c4brxk0x6uuh22wbxjmtvm8gum7yc39lka9eap \
198d07sydu8hxcnln7woeco4cgupuv9yg4oid06iqjp4lcc5qz1b99qmb5oojnzhjb7wm4j1u0k0b9lvs30hsl62kvlx7wjrlqdx6k8m59bnqo6etayncao @95,6 -7bzj29 0 -y4l8v @6j,1 \
19abkd @95,7 -3ni417 @8,1 3s7ha3 0 btlc9b @1qv,3 9 p 0 @1qv,3 @95,2 78kflv @g,1 @95,4 @4ea,8 qczltsjnoqr3gvr gzoug7115z9hv5s @4ea,2 dqmfkx @3es,3 97 b4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0616Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0616Rows : Rows :=
  SourceModel.build half0616Geometry HalfCapacityData.lines
def half0616 : Input :=
  mkInput 205 1 .bound
    (4129908465586540194534611538002736138311639885214438266229993871278891947 / 27218740034663698330852001668536615374834334503750000000000000000000000000)
    half0616Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0617Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0617Rows : Rows :=
  SourceModel.build half0617Geometry HalfCapacityData.lines
def half0617 : Input :=
  mkInput 205 2 .bound
    (4129908465586540194534611538002736138311639885214438266229993871278891947 / 27218740034663698330852001668536615374834334503750000000000000000000000000)
    half0617Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0618Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0618Rows : Rows :=
  SourceModel.build half0618Geometry HalfCapacityData.lines
def half0618 : Input :=
  mkInput 206 0 .bound
    (23979114760790734437238443141358902597595231 / 100000000299999999000000000000000000000000000)
    half0618Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0619Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0619Rows : Rows :=
  SourceModel.build half0619Geometry HalfCapacityData.lines
def half0619 : Input :=
  mkInput 206 1 .bound
    (1540686848323248168171678033475472688193610207933115944621292043675576743828079 /
      12095728463229372662416026699183327519813901801834415000000000000000000000000000)
    half0619Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0620Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0620Rows : Rows :=
  SourceModel.build half0620Geometry HalfCapacityData.lines
def half0620 : Input :=
  mkInput 206 2 .bound
    (1540686848323248168171678033475472688193610207933115944621292043675576743828079 /
      12095728463229372662416026699183327519813901801834415000000000000000000000000000)
    half0620Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0621Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0621Rows : Rows :=
  SourceModel.build half0621Geometry HalfCapacityData.lines
def half0621 : Input :=
  mkInput 207 0 .bound
    (3658654133663337269585308637118035654894448359048517 / 15624999828125000562499999437500000000000000000000000)
    half0621Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0622Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0622Rows : Rows :=
  SourceModel.build half0622Geometry HalfCapacityData.lines
def half0622 : Input :=
  mkInput 207 1 .bound
    (96187120035262986923152211928877083640782161252118791939474993952040533511639398443977 /
      755983026683886703789511263276168078831138628769517408027597500000000000000000000000000)
    half0622Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0623Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0623Rows : Rows :=
  SourceModel.build half0623Geometry HalfCapacityData.lines
def half0623 : Input :=
  mkInput 207 2 .bound
    (13777533995906286590727397085030596642373068945165322470508866921014091197891 /
      104634329580593064303979866280723502004372239798735000000000000000000000000000)
    half0623Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0624Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0624Rows : Rows :=
  SourceModel.build half0624Geometry HalfCapacityData.lines
def half0624 : Input :=
  mkInput 208 0 .bound
    (117150339282263908684688556106705861 / 499999999000000000000000000000000000)
    half0624Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0625Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0625Rows : Rows :=
  SourceModel.build half0625Geometry HalfCapacityData.lines
def half0625 : Input :=
  mkInput 208 1 .bound
    (13777533995906286590727397085030596642373068945165322470508866921014091197891 /
      104634329580593064303979866280723502004372239798735000000000000000000000000000)
    half0625Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0626Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0626Rows : Rows :=
  SourceModel.build half0626Geometry HalfCapacityData.lines
def half0626 : Input :=
  mkInput 208 2 .bound
    (96187120035262986923152211928877083640782161252118791939474993952040533511639398443977 /
      755983026683886703789511263276168078831138628769517408027597500000000000000000000000000)
    half0626Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0627Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0627Rows : Rows :=
  SourceModel.build half0627Geometry HalfCapacityData.lines
def half0627 : Input :=
  mkInput 209 0 .bound
    (711613673305819372492708704945077288102359426987097 / 3125000028125000081250000075000000000000000000000000)
    half0627Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0628Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0628Rows : Rows :=
  SourceModel.build half0628Geometry HalfCapacityData.lines
def half0628 : Input :=
  mkInput 209 1 .bound
    (321297433350616653367284158509804346716106928563291514067509179549034229691129440756993 /
      2519943434879339527921565480939909227011207101880903141513798750000000000000000000000000)
    half0628Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0629Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0629Rows : Rows :=
  SourceModel.build half0629Geometry HalfCapacityData.lines
def half0629 : Input :=
  mkInput 209 2 .bound
    (321297433350616653367284158509804346716106928563291514067509179549034229691129440756993 /
      2519943434879339527921565480939909227011207101880903141513798750000000000000000000000000)
    half0629Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0630Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0630Rows : Rows :=
  SourceModel.build half0630Geometry HalfCapacityData.lines
def half0630 : Input :=
  mkInput 210 0 .bound
    (5434572597318986958178067729513326259432362830294811 / 24999999750000000774999999250000000000000000000000000)
    half0630Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0631Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0631Rows : Rows :=
  SourceModel.build half0631Geometry HalfCapacityData.lines
def half0631 : Input :=
  mkInput 210 1 .bound
    (146935816482726719014463312330940949129317257777915491315015322099217143 / 972097853520357070250083201269179250199547786250000000000000000000000000)
    half0631Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0616, half0616Geometry⟩,
  ⟨half0617, half0617Geometry⟩,
  ⟨half0618, half0618Geometry⟩,
  ⟨half0619, half0619Geometry⟩,
  ⟨half0620, half0620Geometry⟩,
  ⟨half0621, half0621Geometry⟩,
  ⟨half0622, half0622Geometry⟩,
  ⟨half0623, half0623Geometry⟩,
  ⟨half0624, half0624Geometry⟩,
  ⟨half0625, half0625Geometry⟩,
  ⟨half0626, half0626Geometry⟩,
  ⟨half0627, half0627Geometry⟩,
  ⟨half0628, half0628Geometry⟩,
  ⟨half0629, half0629Geometry⟩,
  ⟨half0630, half0630Geometry⟩,
  ⟨half0631, half0631Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0616_accepted : GramData.Row.Accepts ⟨half0616, half0616Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0616_check : half0616.check = true := half0616_accepted.1
theorem half0616_source_check : SourceModel.check half0616Geometry HalfCapacityData.lines half0616Rows = true := half0616_accepted.2.1
theorem half0616_box_check : SourceModel.checkBox half0616Geometry half0616 = true := half0616_accepted.2.2.1
theorem half0616_geometry_check : SourceModel.checkGeometry half0616Geometry = true := half0616_accepted.2.2.2.1
theorem half0616_role_check : RoleBinding.checkInput PartitionData.boxes half0616 = true := half0616_accepted.2.2.2.2
theorem half0616_source_rows : half0616Rows = SourceModel.build half0616Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0616_source_check

private theorem half0617_accepted : GramData.Row.Accepts ⟨half0617, half0617Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0617_check : half0617.check = true := half0617_accepted.1
theorem half0617_source_check : SourceModel.check half0617Geometry HalfCapacityData.lines half0617Rows = true := half0617_accepted.2.1
theorem half0617_box_check : SourceModel.checkBox half0617Geometry half0617 = true := half0617_accepted.2.2.1
theorem half0617_geometry_check : SourceModel.checkGeometry half0617Geometry = true := half0617_accepted.2.2.2.1
theorem half0617_role_check : RoleBinding.checkInput PartitionData.boxes half0617 = true := half0617_accepted.2.2.2.2
theorem half0617_source_rows : half0617Rows = SourceModel.build half0617Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0617_source_check

private theorem half0618_accepted : GramData.Row.Accepts ⟨half0618, half0618Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0618_check : half0618.check = true := half0618_accepted.1
theorem half0618_source_check : SourceModel.check half0618Geometry HalfCapacityData.lines half0618Rows = true := half0618_accepted.2.1
theorem half0618_box_check : SourceModel.checkBox half0618Geometry half0618 = true := half0618_accepted.2.2.1
theorem half0618_geometry_check : SourceModel.checkGeometry half0618Geometry = true := half0618_accepted.2.2.2.1
theorem half0618_role_check : RoleBinding.checkInput PartitionData.boxes half0618 = true := half0618_accepted.2.2.2.2
theorem half0618_source_rows : half0618Rows = SourceModel.build half0618Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0618_source_check

private theorem half0619_accepted : GramData.Row.Accepts ⟨half0619, half0619Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0619_check : half0619.check = true := half0619_accepted.1
theorem half0619_source_check : SourceModel.check half0619Geometry HalfCapacityData.lines half0619Rows = true := half0619_accepted.2.1
theorem half0619_box_check : SourceModel.checkBox half0619Geometry half0619 = true := half0619_accepted.2.2.1
theorem half0619_geometry_check : SourceModel.checkGeometry half0619Geometry = true := half0619_accepted.2.2.2.1
theorem half0619_role_check : RoleBinding.checkInput PartitionData.boxes half0619 = true := half0619_accepted.2.2.2.2
theorem half0619_source_rows : half0619Rows = SourceModel.build half0619Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0619_source_check

private theorem half0620_accepted : GramData.Row.Accepts ⟨half0620, half0620Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0620_check : half0620.check = true := half0620_accepted.1
theorem half0620_source_check : SourceModel.check half0620Geometry HalfCapacityData.lines half0620Rows = true := half0620_accepted.2.1
theorem half0620_box_check : SourceModel.checkBox half0620Geometry half0620 = true := half0620_accepted.2.2.1
theorem half0620_geometry_check : SourceModel.checkGeometry half0620Geometry = true := half0620_accepted.2.2.2.1
theorem half0620_role_check : RoleBinding.checkInput PartitionData.boxes half0620 = true := half0620_accepted.2.2.2.2
theorem half0620_source_rows : half0620Rows = SourceModel.build half0620Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0620_source_check

private theorem half0621_accepted : GramData.Row.Accepts ⟨half0621, half0621Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0621_check : half0621.check = true := half0621_accepted.1
theorem half0621_source_check : SourceModel.check half0621Geometry HalfCapacityData.lines half0621Rows = true := half0621_accepted.2.1
theorem half0621_box_check : SourceModel.checkBox half0621Geometry half0621 = true := half0621_accepted.2.2.1
theorem half0621_geometry_check : SourceModel.checkGeometry half0621Geometry = true := half0621_accepted.2.2.2.1
theorem half0621_role_check : RoleBinding.checkInput PartitionData.boxes half0621 = true := half0621_accepted.2.2.2.2
theorem half0621_source_rows : half0621Rows = SourceModel.build half0621Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0621_source_check

private theorem half0622_accepted : GramData.Row.Accepts ⟨half0622, half0622Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0622_check : half0622.check = true := half0622_accepted.1
theorem half0622_source_check : SourceModel.check half0622Geometry HalfCapacityData.lines half0622Rows = true := half0622_accepted.2.1
theorem half0622_box_check : SourceModel.checkBox half0622Geometry half0622 = true := half0622_accepted.2.2.1
theorem half0622_geometry_check : SourceModel.checkGeometry half0622Geometry = true := half0622_accepted.2.2.2.1
theorem half0622_role_check : RoleBinding.checkInput PartitionData.boxes half0622 = true := half0622_accepted.2.2.2.2
theorem half0622_source_rows : half0622Rows = SourceModel.build half0622Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0622_source_check

private theorem half0623_accepted : GramData.Row.Accepts ⟨half0623, half0623Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0623_check : half0623.check = true := half0623_accepted.1
theorem half0623_source_check : SourceModel.check half0623Geometry HalfCapacityData.lines half0623Rows = true := half0623_accepted.2.1
theorem half0623_box_check : SourceModel.checkBox half0623Geometry half0623 = true := half0623_accepted.2.2.1
theorem half0623_geometry_check : SourceModel.checkGeometry half0623Geometry = true := half0623_accepted.2.2.2.1
theorem half0623_role_check : RoleBinding.checkInput PartitionData.boxes half0623 = true := half0623_accepted.2.2.2.2
theorem half0623_source_rows : half0623Rows = SourceModel.build half0623Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0623_source_check

private theorem half0624_accepted : GramData.Row.Accepts ⟨half0624, half0624Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0624_check : half0624.check = true := half0624_accepted.1
theorem half0624_source_check : SourceModel.check half0624Geometry HalfCapacityData.lines half0624Rows = true := half0624_accepted.2.1
theorem half0624_box_check : SourceModel.checkBox half0624Geometry half0624 = true := half0624_accepted.2.2.1
theorem half0624_geometry_check : SourceModel.checkGeometry half0624Geometry = true := half0624_accepted.2.2.2.1
theorem half0624_role_check : RoleBinding.checkInput PartitionData.boxes half0624 = true := half0624_accepted.2.2.2.2
theorem half0624_source_rows : half0624Rows = SourceModel.build half0624Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0624_source_check

private theorem half0625_accepted : GramData.Row.Accepts ⟨half0625, half0625Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0625_check : half0625.check = true := half0625_accepted.1
theorem half0625_source_check : SourceModel.check half0625Geometry HalfCapacityData.lines half0625Rows = true := half0625_accepted.2.1
theorem half0625_box_check : SourceModel.checkBox half0625Geometry half0625 = true := half0625_accepted.2.2.1
theorem half0625_geometry_check : SourceModel.checkGeometry half0625Geometry = true := half0625_accepted.2.2.2.1
theorem half0625_role_check : RoleBinding.checkInput PartitionData.boxes half0625 = true := half0625_accepted.2.2.2.2
theorem half0625_source_rows : half0625Rows = SourceModel.build half0625Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0625_source_check

private theorem half0626_accepted : GramData.Row.Accepts ⟨half0626, half0626Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0626_check : half0626.check = true := half0626_accepted.1
theorem half0626_source_check : SourceModel.check half0626Geometry HalfCapacityData.lines half0626Rows = true := half0626_accepted.2.1
theorem half0626_box_check : SourceModel.checkBox half0626Geometry half0626 = true := half0626_accepted.2.2.1
theorem half0626_geometry_check : SourceModel.checkGeometry half0626Geometry = true := half0626_accepted.2.2.2.1
theorem half0626_role_check : RoleBinding.checkInput PartitionData.boxes half0626 = true := half0626_accepted.2.2.2.2
theorem half0626_source_rows : half0626Rows = SourceModel.build half0626Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0626_source_check

private theorem half0627_accepted : GramData.Row.Accepts ⟨half0627, half0627Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0627_check : half0627.check = true := half0627_accepted.1
theorem half0627_source_check : SourceModel.check half0627Geometry HalfCapacityData.lines half0627Rows = true := half0627_accepted.2.1
theorem half0627_box_check : SourceModel.checkBox half0627Geometry half0627 = true := half0627_accepted.2.2.1
theorem half0627_geometry_check : SourceModel.checkGeometry half0627Geometry = true := half0627_accepted.2.2.2.1
theorem half0627_role_check : RoleBinding.checkInput PartitionData.boxes half0627 = true := half0627_accepted.2.2.2.2
theorem half0627_source_rows : half0627Rows = SourceModel.build half0627Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0627_source_check

private theorem half0628_accepted : GramData.Row.Accepts ⟨half0628, half0628Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0628_check : half0628.check = true := half0628_accepted.1
theorem half0628_source_check : SourceModel.check half0628Geometry HalfCapacityData.lines half0628Rows = true := half0628_accepted.2.1
theorem half0628_box_check : SourceModel.checkBox half0628Geometry half0628 = true := half0628_accepted.2.2.1
theorem half0628_geometry_check : SourceModel.checkGeometry half0628Geometry = true := half0628_accepted.2.2.2.1
theorem half0628_role_check : RoleBinding.checkInput PartitionData.boxes half0628 = true := half0628_accepted.2.2.2.2
theorem half0628_source_rows : half0628Rows = SourceModel.build half0628Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0628_source_check

private theorem half0629_accepted : GramData.Row.Accepts ⟨half0629, half0629Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0629_check : half0629.check = true := half0629_accepted.1
theorem half0629_source_check : SourceModel.check half0629Geometry HalfCapacityData.lines half0629Rows = true := half0629_accepted.2.1
theorem half0629_box_check : SourceModel.checkBox half0629Geometry half0629 = true := half0629_accepted.2.2.1
theorem half0629_geometry_check : SourceModel.checkGeometry half0629Geometry = true := half0629_accepted.2.2.2.1
theorem half0629_role_check : RoleBinding.checkInput PartitionData.boxes half0629 = true := half0629_accepted.2.2.2.2
theorem half0629_source_rows : half0629Rows = SourceModel.build half0629Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0629_source_check

private theorem half0630_accepted : GramData.Row.Accepts ⟨half0630, half0630Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0630_check : half0630.check = true := half0630_accepted.1
theorem half0630_source_check : SourceModel.check half0630Geometry HalfCapacityData.lines half0630Rows = true := half0630_accepted.2.1
theorem half0630_box_check : SourceModel.checkBox half0630Geometry half0630 = true := half0630_accepted.2.2.1
theorem half0630_geometry_check : SourceModel.checkGeometry half0630Geometry = true := half0630_accepted.2.2.2.1
theorem half0630_role_check : RoleBinding.checkInput PartitionData.boxes half0630 = true := half0630_accepted.2.2.2.2
theorem half0630_source_rows : half0630Rows = SourceModel.build half0630Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0630_source_check

private theorem half0631_accepted : GramData.Row.Accepts ⟨half0631, half0631Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0631_check : half0631.check = true := half0631_accepted.1
theorem half0631_source_check : SourceModel.check half0631Geometry HalfCapacityData.lines half0631Rows = true := half0631_accepted.2.1
theorem half0631_box_check : SourceModel.checkBox half0631Geometry half0631 = true := half0631_accepted.2.2.1
theorem half0631_geometry_check : SourceModel.checkGeometry half0631Geometry = true := half0631_accepted.2.2.2.1
theorem half0631_role_check : RoleBinding.checkInput PartitionData.boxes half0631 = true := half0631_accepted.2.2.2.2
theorem half0631_source_rows : half0631Rows = SourceModel.build half0631Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0631_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0616_check, half0617_check, half0618_check, half0619_check, half0620_check, half0621_check, half0622_check, half0623_check, half0624_check,
    half0625_check, half0626_check, half0627_check, half0628_check, half0629_check, half0630_check, half0631_check]

end DiskCovering.N19.Hexagon.GramData.Block037
