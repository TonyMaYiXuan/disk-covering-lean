module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (98 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block017
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨5741, String.intercalate " " [
  "2q 1ckvoylv7emy 1 7h5u9xvehwia 1 1m9fnk3e5y7k 2 znzw3qbrpmvu 19 l4et5dxnu55r m hm1mlt02lbux 1j @4,2 2qdmvrlgru6z 3 echiyre9jsjn 5v 40u9l6thgkt9 1o \
7gysa8h2aabm l -hjmajllm5fz2 av fw5sr7bszjv 7gysa8h2aabl 1 1 1audhesnuyui 6iv6aw5njkzd 1 3 1 0 0 0 1 1fwbom0z1c11 6ac5w03w7cuw 1 1 21jlr75umo1v \
51l8sib7chzo @d,3 4xabpxb7uj0l -3es6e55znds7 1 1 44x42g13o1b7 -1239s8zn9uw8 1 1 3fsbndktpd11 14lbfupyqb66 1 ysfq2hcrbnw97f 6qdn6rmxglchxxsovtog \
1d5jpmye1tth 1 7h2366csptpk 1 1ls10f7l5g3u 2 zyqpt6v7i02m 1a l5s1eyei3hff n i02isrvnlraa 1k @4,2 2q7a07kvn0js 4 emo1yrij3fj5 5z 3y1gse3kxaom 1n \
7gubj5h6zb3a o -hjmahtk2dquo b4 g3xrxym3bkf 7gubj5h6zb39 1 1 1afdetq2p0yy 6jj8b1tbxh8h @1n,g 4tq81aakfzwt -34oyy7bjurl3 1 1 430ghku5wtrt -w5dizd9ox01 1 1 \
3eswycwdg47c 17n881rtmyiy 1 ppn6ufkobs1il 3sc6ak1nbl0a3c9dzwg 1dpnvhaffnz1 1 7gye3i3ufriq 1 1laquurxwpkd 1 109l8ahfx9f55 o l750tijdcj3d j ie3x9aupjgb3 17 \
@4,2 2q0z35sbm1ap 3 ewsk8t05h6kj 4v 3vd0i8idnl0l 1a 7gpvyhjildjt j -hjmajo8b2mve 8t gbk2sxwrpsl 7gpvyhjildjs 1 1 19n2xtbpxa3o 6ks2dp2ooei4 @1n,7 \
1khm1bxoyham 61xfvtlxq431 1 1 23hydu6uicxo 4wyc4szftmk5 @d,3 4q9qnbm8mvg2 -2upj0xa22kbc 1 1 414nkixato10 -q9l5rk27358 1 1 3dtqas8xmvmm 1ao8wdlhtd8y 1 \
10fy5y9sv088fx 6252vah1bc0g5cf0sn4 1e98zv9t9x7g 1 7gur0yvuh0dm 1 1ktl61xi9ax3 2 10kjgustzwea6 1b l8hrcixoud63 n is60nvhs6spa 1n @4,2 2puq43991tg6 4 \
f6v60xzx7uwu 5s 3sslx8atoi5d 1h 7glhk1hmuqfx o -hjmajqem1qd3 an gj0xhol714r 7glhk1hmuqfw 1 1 1977oc99d30w 6lgws3pusy77 @1n,g 4mwgve9bajsk -2ktquytpq4jf 1 \
1 3z9naet9a3tt -kfukt44y335 1 1 3cura5e2gesf 1doecwj8kyqy 1 5037r35zunks0dh qxikr2jpuddzrr6rjaps 1dpnvevocw1w 1 7gye3ijvp4aq 1 1laquwv7izv0 1 \
109l895swjh4e o l750tclt0mvd j ie3x7lg90ksp 17 @4,2 2q0z36jr72fd 3 ewskabdr9la8 4v 3vd0hue5ctje 1b 7gpvyghjpa3f j -hjmafzy4srvf 8x gbk2uqrcgbf \
7gpvyghjpa3e 1 1 1a07n33uxc9k 6k7ccef6u2r3 @4x,g @3a,b b0uz2f4gua5t07 o8kbh5w59c1sldo36kg 1e98zvbe9rup 1 7gur0yvjtgh7 1 1ktl61w3uihu 2 10kjgutqfwcsu 1b \
l8hrcj1o6rh9 n is60nwn9okzx 1m @4,2 2puq438qpaqp 4 f6v60x02jld3 5s 3sslx8jsj7w5 1h 7glhk1ic4ebh o -hjmajstbw5f7 am gj0xhnekn8t 7glhk1ic4ebg 1 1 \
19kw173r07qx 6kvidzrk4db3 @1n,g @3a,b 5i65e0zn3pnzmu3 @3a,1 1fax4udiep0t 1 7gnmsgjjkcj6 1 1jvn31y0ue6s 2 116r9v8uv8jki 1d lb6hrb6zx0sk n jkczhsjwo9eb 1q \
@4,2 2pidxm90dspm 4 fqv2vd10o4gj 5l 3nyvpdo5ktu4 1c 7gcs9b5ftj96 o -hjmakfsh8eh6 a9 gxj3qkloh65 7gcs9b5ftj95 1 1 17dmbxzpqtll 6o99vi787lkt @1n,7 \
1sxqm1u9z6a6 5kw3jky6pztv 1 1 27c5r6eek3wz 4nl6iu0fwq8m @d,3 4jm21x5pilbj -2b1ityazru95 1 1 3xfdqp2oo6ld -eo3r3lfx0cf 1 1 3bvzif9sw6xd 1gnpgimb3o5l 1 \
y266wkdqpaagl 2f98cil7q4sz9c60bgg 1fax4vg1582q 1 7gnmsgc6r0e9 1 1jvn30ynnpli 2 116r9vwe6ge7f 1c lb6hrdzzndwl n jkczim7ac1ou 1q @4,2 2pidxlw69s05 4 \
fqv2uompljw5 5l 3nyvpjcmo84y 1c 7gcs9bmxvjlf o -hjmam283ks67 a9 gxj3prrwnnb 7gcs9bmxvjle 1 1 17uxgaazr7h5 6nj5makgqi3n @1n,7 1otem65kmx4n 5tg4bo09owof 1 \
1 25ffvwakrt1l 4sabw6t10x8r @1n,e 5qktw9qmno1rm5r @bh,1 1gapovjd7lie 1 7ggq91qmh3ji 1 1iy6k4x5hrn5 2 11teg7zzaaenn 1e ldu8m6l5y1kw n kcoq93l6g51o 1s @4,2 \
2p69cbj990k7 4 gaoj2cv19zsi 5e 3jie9mh23fga 18 7g47m0barphc o -hjmahsy20akm 9x hbhsotdvuzb 7g47m0barphb 1 1 16wotdtcdcvp 6oykewrvq7li @3a,g 4d8mh68a1bnq \
-1rrdcp2hmle4 1 1 3tsvra140dms -3admiiz5u7q 1 1 39z07s7ranyr 1mjvv09inz33 1 wqvuj1bw2oxg27 5dwijtb562oecr1cpgjk 1fax4u4f75b8 1 7gnmsgla1sum 1 \
1jvn326d9dy3 2 116r9v3axsxfr 1d lb6hraj61j0p m jkczhlk1vytl 1p @4,2 2pidxmc1f6b2 4 fqv2vis9ea1z 5c 3nyvpcbwohom 19 7gcs9b1b5ke1 n -hjmak2045wvg 9s \
gxj3qrejrqu 7gcs9b1b5ke0 1 1 18axzij8kmpk 6mur85ttuhfv @9u,g @3a,b 1w6xuslf4hn6nch @3a,1 1esbudy5fvs6 1 7gr5xltxv76n 1 1kcjx3ar53ml 2 10vlgwqh3vaan 1c \
l9u8zu96aung m j68zef6hkekf 1n @4,2 2poj2fhm1il3 4 fgvz2z4088v2 5g 3qbz9wvqbxcb 1d 7gh4botdnggj n -hjmajw50cql8 a6 gqcjh912c5d 7gh4botdnggi 1 1 \
195efwekya36 6ljqew7zz64b @87,g @1n,b 1kdjtx45w01am8r @1n,1 1fax4u494vvc 1 7gnmsglb7hbs 1 1jvn326itrzp 1 116r9v378fy18 p lb6hraiq5agk j jkczhlfdw1rp 1a \
@4,2 2pidxmc3fwp1 4 fqv2viw3mw2r 4m 3nyvpcb0hwpo 14 7gcs9b18eeen m -hjmak1qx2ic7 8j gxj3qrj33wq 7gcs9b18eeem 1 1 18pqpnlglbre 6m80e6quircc @1n,g \
4ge75s59qpeu -21crg8itd2c3 1 1 3vlt4ptjiukc -8yaqa0bws1n 1 1 3axem0vxrk20 1jm70zi3cbra 1 3remvhl57cbxdvj dgradj9ux6ozvvldrncw 1gapov7dydtk 1 7ggq91syhg64 \
1 1iy6k58jxq0v 2 11teg7s4tcr4w 1f ldu8m5ogz15q n kcoq8tu7miv2 1t @4,2 2p69cbndtcb2 4 gaoj2khzu706 5f 3jie9ktapoxq 17 7g47m05q9a7z o -hjmahasn6gyo 9t \
hbhsp2cujl1 7g47m05q9a7y 1 1 17dxjl35djl6 6o8t1g6brmmd @4x,g @6k,b 36jp602yp03mrmp @1n,1 1gapoxj6cyi2 1 7ggq91cmvqbe 1 1iy6k30t3t59 1 11teg9b0jmfts q \
ldu8mc159mmh j kcoqaq11gnti 1b @4,2 2p69cauionmj 3 gaoj132sorss 4h 3jie9wfaha0e 10 7g47m18oqaxp k -hjmaktqwt8wz 7z hbhsnblw3mw 7g47m18oqaxo 1 1 \
17tw6n9cupxx 6nkq4cmcc6ri @3a,g @1n,b 3fqh0q58rmjwgq9 @4x,1 1ckvoxetcmbo 1 7h5u9y3682un 1 1m9fnl3agooa 1 znzw34cnnsqz n l4et5b48ykmq j hm1ml06yrq61 16 \
@4,2 2qdmvryl3w4g 4 echizi6rkkgz 52 40u9kzb07hra 1g 7gysa7yq1awf m -hjmahrk7xe6d 9i fw5ss3hgvsa 7gysa7yq1awe 1 1 1b5ezdtcgsk0 6idcgfxl0xn7 @1n,7 \
1ayl611r1i9r 6iodtm0us63k 1 1 1zka61mfrdbx 5673ccrxj1bc @my,e 2pionl93zlse959 @3a,1 1d5jpmysyd38 1 7h2366cpzt0d 1 1ls10f78gzz7 1 zyqpt733meo0 n \
l5s1eyfhztem j i02iss5wuu6d 16 @4,2 2q7a07kr0f2f 4 emo1yr97zgsc 4y 3y1gse63awrb 1d 7gubj5hdf1cc m -hjmahu6uqbeg 98 g3xrxyayefy 7gubj5hdf1cb 1 1 \
1aqx3xrn35qz 6j0qcshr1vqu @1n,g @my,b 192d9dzn4cbv9mr @3a,1 1ckvoylvxwui 1 7h5u9xved4ab 1 1m9fnk3djukl 2 znzw3qc58pe6 19 l4et5dxpkkx5 m hm1mlt0kbuns 1i \
@4,2 2qdmvrlgjrdy 4 echiyrdt1yzw 5u 40u9l6tm33tc 1o 7gysa8h2lktl n -hjmajlmqt5fs b0 fw5sr7b96t1 7gysa8h2lktk 1 1 1bfhi2r2hp3n 6hwzt14sr2rs @1n,7 \
15jse8jr46ji 6qy6zwhxvaqe 1 1 1xjvdwusnkl4 5arx6sphb62m @3a,e 8pmd1nuo5jmvtr 1olesowqd5c4hhg67yf4 1d5jpo6eg62q 1 7h23664r9ihm 1 1ls10e6592pq 1 \
zyqptu685wj5 n l5s1f1cidml7 j i02itm62b46e 16 @4,2 2q7a0777ocb7 3 emo1y00xzhwb 4z 3y1gsligwj99 1d 7gubj607a4je j -hjmajouklob1 92 g3xrx1q61nw \
7gubj607a4jd 1 1 1b1h2y4hmz0v 6ijq0o9vbnxh @1n,g @3a,b 4ko1c8jjjhwlwfj @jo,1 1dpnvhcseqii 1 7gye3i3eqc2m 1 1laquupw6mgi 2 109l8aiql4sbh 1b l750tip6jah4 m \
ie3x9ciup300 1l @4,2 2q0z35rkqowv 4 ewsk8rivzq61 5m 3vd0i8w7gwot 1i 7gpvyhkjs951 o -hjmajrtvncrs ak gbk2sw58zj0 7gpvyhkjs950 1 1 1ac9tdmi1u0c \
6jo6dnoqjpb6 @4x,g @my,b bsjwdgtdiyqf4z @3a,1 1e98zvckxcp3 1 7gur0yvbueto 1 1ktl61v24cjx 2 10kjguueq0i6h 1b l8hrcj4ngqks n is60nxibe7bl 1n @4,2 \
2puq438cyz2a 4 f6v60w98mc43 5s 3sslx8qi5ic5 1h 7glhk1iv16en o -hjmajum88p2c ao gj0xhmiobx8 7glhk1iv16em 1 1 19xgz8ks32v9 6kboi1qxcxlt @1n,g @my,b \
f8qesudc6j2a5 1xszh7o66i8s7gxlurk 1dpnvg53a7ar 1 7gye3ibhi47g 1 1laquvrt1os4 2 109l89uqpp57w 1a l750tfpluf3k m ie3x8hlf6o1j 1l @4,2 2q0z365e749k 4 \
ewsk9iwyd36v 5n 3vd0i1s7fool 1i 7gpvyh1f9mq5 o -hjmahx74feg2 al gbk2tst76ls 7gpvyh1f9mq4 1 1 1anbhpbe6au8 6j6ig4opis1t @4x,g @3a,b wwlbf0p3cr4i39 @jo,1 \
1e98zwlwnv9z 1 7gur0ymuto0d 1 1ktl60qywoh4 2 10kjgvk7kowe8 1c l8hrcman9xec n is60oui0onga 1o @4,2 2puq42troxnx 4 f6v603qtvbv7 5s 3sslxfv94mcm 1h \
7glhk22yfyfr o -hjmalrkvnaxz ao gj0xgomgcm1 7glhk22yfyfq 1 1 1a90mc9h2gp2 6jtd2d28spl4 @1n,g @3a,b 1gihy0do7nnus9 @3a,1 1esbucqa4yme 1 7gr5xm28b5fn 1 \
1kcjx4eak9pg 2 10vlgw0ljj7ah 1c l9u8zr4i4ugm n j68zdiccy5o0 1o @4,2 2poj2fvzebt2 4 fgvz3qsvmzam 5p 3qbz9q79k2aa 1f 7gh4bo9opoi6 o -hjmai1i9he87 aj \
gqcji5uiipb 7gh4bo9opoi5 1 1 19iigtj8ozna 6kz8oziwdqvm @4x,g @jo,b 8u061i6oiaachx @6k,1 1fax4u4slyx9 1 7gnmsgl7hlm1 1 1jvn3260y3lw 2 116r9v3j4ta9w 1d \
lb6hrak57dxz m jkczhludiozt 1o @4,2 2pidxmbwya47 3 fqv2vijrlexc 5d 3nyvpcdvveyl 1a 7gcs9b1h8xmg k -hjmak2kgl2m3 9p gxj3qr4ig43 7gcs9b1h8xmf 1 1 \
193e56lhkk83 6lmuxigyesi5 @1n,g @jo,b 1x9x9j1ovhmfoe5 @d4,1 1esbucr7l5fa 1 7gr5xm21zldi 1 1kcjx4dgexrd 2 10vlgw159u0uo 1c l9u8zr6w1lh8 n j68zdj1earua 1o \
@4,2 2poj2fvofuqn 4 fgvz3q7rjida 5o 3qbz9qccwoto 1f 7gh4boa3q8di o -hjmai2x2hcij aj gqcji55hopz 7gh4boa3q8dh 1 1 19ukcnmbncvi 6kg9ucqk29xf @4x,g @3a,b \
4ejsmvcp39nt veud592s4lyak7x8g 1fax4u5eaf87 1 7gnmsgl3ck9n 1 1jvn325h1jxp 2 116r9v3wdofro 1d lb6hralq1kje m jkczhmb28kyp 1o @4,2 2pidxmbpq7e9 4 \
fqv2vi61a9fy 5d 3nyvpch2y83r 1a 7gcs9b1r3j0h n -hjmak3hchynl 9v gxj3qqoae2y 7gcs9b1r3j0g 1 1 19fyk8benmzk 6l38r3odt2om @1n,g @3a,b 5ojze62frbcejl \
je1us4ppt2fu2pc2jnk 1gapow3up3mk 1 7ggq91mmt6rt 1 1iy6k4dnlkac 2 11teg8dec2rv6 1f ldu8m852o9gc m kcoq9k9d4hzl 1r @4,2 2p69cbc76wdo 3 gaoj1zstup4x 57 \
3jie9pb95eq2 16 7g47m0ktnuw6 l -hjmainzg5dkw 9e hbhsoe1l6wu 7g47m0ktnuw5 1 1 188nh5vko8jl 6my9fkmcdv0j @4x,g @lb,b 6httempva8iv35 3d6tldtgqao8yywcfwu8 \
1gapour5l0x2 1 7ggq91w4bkv8 1 1iy6k5o03svr 2 11teg7hi1zra0 1f ldu8m4g64f1m n kcoq8gmmvjt6 1s @4,2 2p69cbsz4k9m 4 gaoj2uuktx8p 5f 3jie9ikbhubb 17 \
7g47lzy6jzw2 o -hjmagm78p3ay 9t hbhspeih7wi 7g47lzy6jzw1 1 1 18m9wbvnnzv7 6mdcuy9wh9l5 @3a,g @1n,b 1rj5n91e91r9xu3 @bh,1 1ckvoxeszd7w 1 7h5u9y36agym 1 \
1m9fnl3arqhr 2 znzw34cgw9hj 19 l4et5b483cqx n hm1ml06pwgre 1j @4,2 2qdmvryl7xiz 4 echizi6zth8v 63 40u9kzaxw88y 1r 7gysa7ypvnnf o -hjmahrjnljgf bh \
fw5ss3hqs5p 7gysa7ypvnne 1 1 1bomrlnszpnj 6hi2fwxriv3g @1n,7 zfxp1tv9k4g 6z5okcp9sa9w 1 1 1vi8oues45d4 5fbrnug4ts27 @jo,e odyqpuwwl3utyp @3a,1 \
1d5jpmysl464 1 7h2366cq2850 1 1ls10f78s9pi 2 zyqpt72wlur4 1a l5s1eyfh3wo2 n i02iss5nqm46 1k @4,2 2q7a07kr4j5i 4 emo1yr9g9c9d 5z 3y1gse612knx 1n \
7gubj5hd9bd0 o -hjmahu6ah4bk b4 g3xrxyb8ate 7gubj5hd9bcz 1 1 1bb348n8oean 6i45detjyr9m @1n,g @jo,b b9qh47rlkk3ea7 @bh,1 1e98zu52n5ma 1 7gur0z3gmotg 1 \
1ktl62xjfxo7 2 10kjgu5n4ni0u 1c l8hrcg389oq4 n is60n1u97qwm 1n @4,2 2puq43md6hab 4 f6v61nmh6a9t 5s 3sslx1w1xtfp 1h 7glhk0zkn1n8 o -hjmai0f5xkry an \
gj0xij1y8nl 7glhk0zkn1n7 1 1 1aef26mkkfw8 6jkr5ht73jq6 @1n,g @ge,b 229o3umeelo8iw3 @q8,1 1e98zvdr12pb 1 7gur0yv3z2sm 1 1ktl61u0vquy 2 10kjguv2otqm0 1c \
l8hrcj7lcruy n is60nycynicw 1o @4,2 2puq437zf1i3 3 f6v60vir6qeq 5s 3sslx8x4nbkv 1h 7glhk1jdp5ky m -hjmajweadmrb ai gj0xhln6v5p 7glhk1jdp5kx 1 1 \
1ajkvt8k2n68 6jci4kg7z72b @1n,7 w050nuk1p34 738kxus42xt4 1 1 1ugx8o9zqv7n 5hlc17uhvrnb @1n,e 34j2qkn7ysgzgsl @1n,1 1d5jpo6fjwu4 1 7h23664r293r 1 \
1ls10e64b9ip 2 zyqptu6t7k9s 1a l5s1f1cl1ct4 n i02itm6tnsdz 1k @4,2 2q7a0777c01w 4 emo1y0095vaq 60 3y1gslinljk3 1o 7gubj607rahb p -hjmajow9d9vs b8 \
g3xrx1pccjp 7gubj607raha 1 1 1bjsuxco8t8j 6hpykzrsbc41 @1n,7 s6n0in24pdq 77axj09wm4cr 1 1 1tf8rp14skh7 5juo17m3vtqk @6k,e 44idtgz5xd6m91 @19w,1 \
1e98zswntf2f 1 7gur0zbrhyo7 1 1ktl640tjpg8 2 10kjgtgd0eiwn 1b l8hrcczj87vu n is60m5iiatgw 1n @4,2 2puq440nv4d9 4 f6v62fk6nqh6 5s 3sslwuwhdz2m 1h \
7glhk0fvtixi o -hjmag4ul5t9v an gj0xjg9k8c9 7glhk0fvtixh 1 1 1at7j4sl7r0t 6ix1tmgybbb6 @1n,g @3a,b 2yz4cduorga59 6zaqx60m90vmchrdvk 1fax4u5qs6bh 1 \
7gnmsgl0yodi 1 1jvn3255kmmt 2 116r9v440hdfw 1d lb6hrammsq65 n jkczhmkoeyii 1p @4,2 2pidxmblkbxi 3 fqv2vhy4fff5 5l 3nyvpcix9lul 1c 7gcs9b1wrvcb l \
-hjmak40ar5jx a2 gxj3qqextdq 7gcs9b1wrvca 1 1 19luspoilcsd 6ktzrs8kcnok @6k,g @ge,b 402i5e6knd5qba7 @4x,1 1fax4swkad6q 1 7gnmsgtnk9kk 1 1jvn33amvttd 2 \
116r9uci7giqy 1d lb6hr7c6gyux n jkczgnsr7kt7 1q @4,2 2pidxmqnklyg 4 fqv2waka87xp 5l 3nyvp5v3hl4j 1c 7gcs9ahdsagf o -hjmai7gz50e2 aa gxj3ro84whs \
7gcs9ahdsage 1 1 19ri1lqscspa 6kl3vibye266 @6k,g @1n,b 46ftcuzyv7a31 ywhqlu3394e3qgsxds 1gapow0g8pfy 1 7ggq91nanycx 1 1iy6k4gw57dw 2 11teg8b64lnq9 1f \
ldu8m7vsgzjq n kcoq9hhpgj4h 1t @4,2 2p69cbdddk5r 4 gaoj21ywjzs8 5f 3jie9oua9i8u 18 7g47m0j8q6k2 o -hjmaiitwts5c 9y hbhsoglalgm 7g47m0j8q6k1 1 1 \
18ytp4feniwr 6ltydyx3erqy @3a,g @er,b 71vilnb5kttwg9 2oy99wnkl1c76diocq9s 1fax4u6gbit9 1 7gnmsgkw346j 1 1jvn324i4k7g 2 116r9v4jm7p33 1d lb6hraohr27h n \
jkczhn4c1irw 1q @4,2 2pidxmbd1yyp 4 fqv2vhhy5cca 5l 3nyvpcmotp20 1c 7gcs9b28dkje o -hjmak531d47p aa gxj3qpvttff 7gcs9b28dkjd 1 1 1a22hmzazn0c \
6k4eeo1whm20 @6k,g @3a,b 88dxa3gg6yxto8l @ws,1 1gapoxadujr6 1 7ggq91ecje2h 1 1iy6k396cbeo 2 11teg9598ccpo 1f ldu8mbd5gaqx n kcoqaivge879 1s @4,2 \
2p69caxjpy75 4 gaoj18olj780 5f 3jie9v7fimrc 17 7g47m14lkhnl o -hjmakgfcpr3q 9s hbhsni6x9kp 7g47m14lkhnk 1 1 19acxavr4oqj 6lc03jd6n6on @1n,g @3a,b \
c7oz9c36xcqsg9 uapecgd6ko28qq33z7k 1i5770rzk9g7 1 7g3jfmege1bf 1 1h4pbyzxp0bj 2 13408z6zx5yym 1i lj2rqmsr1w6j n lxv6jbv3rq3e 1x @4,2 2oimf2u7qkm1 4 \
hdue6ky3pvo6 52 3bj5aqrdopaj z 7fng7blc2erm o -hjmam3twt9m3 91 i1xsk5lv2hq 7fng7blc2erl 1 1 14xmmlmwl1w2 6rtybwx9ry16 @1n,7 @1et,9 473e1lrq4cvd \
-18uc52aokcq5 1 1 3q8scfwtezek 7w015suwlvx 1 1 382pj0wfk0kd 1scydf4uh7b4 1 65f1pxnv5vjalrz @q8,1 1h8rl42gtdel 1 7ga1781ng2ao 1 1i17do5sn0p2 2 \
12ghbtuitdebo 1g lggzxki85osw n l56flmo1dfp4 1v @4,2 2ouc7nbjtxva 4 guc4o3g7akls 58 3fdl8k3e58yn 14 7fvrli6fr1t1 o -hjmaimfagcw2 9l hoyb8mctoe8 \
7fvrli6fr1t0 1 1 16xb1gqx7qds 6oxndg3o1tgu @1n,7 @19w,9 @1n,b b23779ibqe21r9 @lb,1 1i5770l27we4 1 7g3jfmfuqvnr 1 1h4pbz6zsnd5 2 13408z1sv9uic 1i \
lj2rqm8cfwmh n lxv6j5kc3ijl 1x @4,2 2oimf2wr7sd1 4 hdue6pf3bie4 53 3bj5apwmrm50 10 7fng7bhz4ef2 o -hjmaltb7zm2r 97 i1xskasukgu 7fng7bhz4ef1 1 1 \
15zxphdbnebc 6qaryodls0r1 @1n,g 414pazutn9xd -q9ql44f2x0c 1 1 3mqrh2k6ty63 ivf01ye0d4v 1 1 3670q44q3wmq 1y32tnmfhwpo 1 5k4q0lqh45qpj3v @3a,1 1j4nfnq8ingq \
1 7fwb8vjdhn1q 1 1g3w5tvlbqf3 2 13vmw83pt9zeb 1k lm1flahvq2ma n mv5bifbicqk8 20 at0psn8xv1b5 c 5cas5mbo8eud 7 9024wseocdth i 6euije7p9frs e 5wd96dmokn6r \
r -hjmaj1ukhudo 44 1ncuawl6gcnd 5wd96dmokn6p 1 0 @4u,f 3vb6nzohx6yw -80xress4ffo 1 1 3jai3pn5f6hg to84er37ws9 1 1 34bv81o5omso 23qena2qmzik 1 \
417j6fpygzyv9 @l8,1 1h8rl50wul7n 1 7ga177utceyb 1 1i17dn7uqg9z 2 12ghbuiohtkcp 1g lggzxn7ygt1n n l56fmgax626q 1v @4,2 2ouc7mzar10j 4 guc4nhci1vm8 58 \
3fdl8olavrmu 14 7fvrlimszj27 o -hjmak2mxcmyd 9m hoyb7wjj4ac 7fvrlimszj26 1 1 17d7q3rwtmx8 6o9vsveji1dg @rs,g @4u,b 101682o5rvqe3xn @oi,1 1h8rl4oo62yk 1 \
7ga177x8sxts 1 1i17dnjwz0se 2 12ghbua3fhioo 1h lggzxm984xv6 n l56fm5rrvrdm 1v @4,2 2ouc7n3ni1lv 4 guc4np79xw1y 58 3fdl8mzrh6v4 14 7fvrligzl2wi o \
-hjmajk2y0ts9 9l hoyb85ps4ti 7fvrligzl2wh 1 1 17rxigfopx47 6nnp68np75sm @rs,g @1n,b e25m82zlclr5fr @d1,1 1i5770arvczx 1 7g3jfmhxjhfl 1 1h4pbzhh7l25 2 \
13408yu31go2z 1i lj2rqle1bu4c n lxv6iw7in5e4 1x @4,2 2oimf30j36io 4 hdue6w27hoxe 53 3bj5aomyo01r z 7fng7bczheyn n -hjmaldor8j1c 91 i1xskiiktou \
7fng7bczheym 1 1 16ww606n03ws 6oy9hjvflw5z @3a,g @6h,b buju87d7w02cx h1isbi7ey4j9f168zk 1jtmt9m0p478 1 7fr4ybt76xme 1 1fd3rl5v0i0g 2 14gfnavgn3pri 1m \
lo7d2w2p6f1y n njxr4gvldosn 23 @4,2 2nvsc7jqm9sx 4 iggkceowrxi4 4s 34l2c0ovcc7z u 7f778ussa12u o -hjmaj4nd0ik1 8m iqlkmz5clhy 7f778ussa12t 1 1 \
154kwvxv6upq 6rk1bswz3ad2 @1n,g @6k,b innkxznulq9x37 @eo,1 1i576zyejb9y 1 7g3jfmkfh9w8 2 1h4pbzu31jen 2 13408yksyj7ju 1i lj2rqkdlaix4 r lxv6ikyi3140 21 \
@4,2 2oimf352gykm 4 hdue741qlrnv 5y 3bj5an41od2m 16 7fng7b6zh0y7 q -hjmakuwem3wt ag i1xskrsjha9 7fng7b6zh0y6 1 1 17bkdv1v5l5s 6occtrtc46j1 @hy,g @4x,b \
46bw7uz937mvlf 7r7xwuooq0z4tvqff28 1i576y9v5xy0 1 7g3jfmwnmbju 1 1h4pc1jrzy2u 2 13408xbe1cj5b 1i lj2rqff8gxo1 n lxv6h1wfzm1o 1y @4,2 2oimf3ra143k 4 \
hdue874uphuw 53 3bj5afnaptcc 10 7fng7admd29a o -hjmaiayhqkqj 98 i1xsm16vqyj 7fng7admd299 1 1 17p4k4mu5khh 6nrxvub8uofy @gb,g @1n,b msqtsdgju44lkr @be,1 \
1jtmtbl8640n 1 7fr4ybecqq1h 1 1fd3rj0gzttm 2 14gfnckf13f43 1m lo7d32c7bn8y n njxr6h7veg1g 23 @4,2 2nvsc6s0xwq4 4 iggkb46ehvor 4s 34l2c8klhdde u \
7f778vsnthm2 o -hjmam5nzp7nm 8m iqlklhohr62 7f778vsnthm1 1 1 161a337jjjee 6q8tff26rirl @3a,g @4x,b 2kvu6l634yz4ivb @87,1 1j4nfnq09v1f 1 7fwb8vjf6pqk 1 \
1g3w5tvu1qaf 2 13vmw83j4z1it 1k lm1flah6e5f9 n mv5bif3iobzw 20 at0psn8l72pm c 5cas5mbuhsvg 7 9024wsf6623j i 6euije7ckc07 e 5wd96dmcboop q -hjmaj1n5el0e \
44 1ncuawlcn31v 5wd96dmcbooo @d1,h 3jz0xnis1965 rjlughd3b05 1 1 3ci5ffeu4k0i 1erbxuxxq5a9 1 1 30mwdduyzf7x 2et8cdma18pi 1 181ay3blxea6jx @q2,1 \
1kx9z620dr7k 1 7fiscdbj0zg0 1 1e52j2rsmnr1 2 15fypgo2679it 1o lrs0v7hyzco4 n optcp9m72ha0 26 avw0flqzhoc2 c 5aw3fbp1do0t 7 9lsh02vc0ymh g 60c8dtkkbmxr b \
5v2tzvkghn1r q -hjmaj1ymf3ry 3z 1o06l7gk4hk2 5v2tzvkghn1p @1k,8 @81,9 @1k,b 9g52cgmfk0fkr @hs,1 1kx9z4n6x07z 1 7fiscdmcb3gj 1 1e52j4dhlo2y 2 \
15fypfcdgx2wx 1o lrs0v2sxx8po n optcnps2so9r 27 avw0fjegymcu c 5aw3fcu7evup 7 9lsh05wuaum1 h 60c8dro1vym1 c 5v2tztg5mgtn q -hjmahqihhqfv 43 1o06l8ir0sss \
5v2tztg5mgtm @34,h 2xqdteg3rzsm 2nesxcj6fq45 1 1 2z6ymwgkhyp5 2j3iv05lt8c3 1 1 2tcjupw81cj3 306y7dd44jsy 1 hd29yi833gio09 @ei,1 1e98zvdsi0xt 1 \
7gur0yv3p6gm 1 1ktl61tzkwv1 1 10kjguv3iyuj5 o l8hrcj7p1y1a j is60nye170ij 18 @4,2 2puq437yxzuw 4 f6v60vhtvnmu 4s 3sslx8xcz9gg 18 7glhk1jecmos m \
-hjmajwgixxbq 8u gj0xhlm39nx 7glhk1jecmor 1 1 1b1y6lbzw6hr 6iiydmhvv39p @6b,7",
  "igcxr8o3cig 7fe0qsvzzlka 1 1 1raplgajcc7o 5ocnifzmehnw @y3,e 1kdqjxounoqzxh9 @7y,1 @1n,s 1b9ubu2lgltm 6i663m78xhl5 @1n,7 @4,4 1p4g98i9tfyc 5str922mfrwa \
@1n,g 1e98zvdsv9hx 1 7gur0yv3mpdm 1 1ktl61tz97d2 1 10kjguv3qi4i3 o l8hrcj7pz8kt j is60nyeatw1j 17 @4,2 2puq437ytqg4 3 f6v60vhljvy4 4s 3sslx8xf28x8 18 \
7glhk1jeihyr j -hjmajwh32zy5 8n gj0xhlltdag 7glhk1jeihyq 1 1 1bn8ht7bhkwf 6hkcnitxzned @1n,b 1mw8qgxvralg 5xa0cnb5p8c7 @1n,e 2tjf12oyvyy959 \
c4a5qky2mo0waou1la8 1gapoxaa6d2h 1 7ggq91ed952n 1 1iy6k399u4fp 2 11teg956trfrn 1f ldu8mbcvfjgs n kcoqaisgthgq 1s @4,2 2p69caxkzhj5 4 gaoj18qxt8pv 5e \
3jie9v6x77dj 17 7g47m14jv140 o -hjmakg9sfou8 9t hbhsni9o9b6 7g47m14jv13z 1 1 19kxg98d9euj 6kvg5sovupjd @4x,g @ut,b re95ivgk8kem9 1w635a0tnsi51o4ozy8 \
1gapoxaacz04 1 7ggq91ed7uq1 1 1iy6k399ntzf 2 11teg956y3a8f 1e ldu8mbcvxktz m kcoqaism74ey 1r @4,2 2p69caxkx7kc 4 gaoj18qtljfg 57 3jie9v6y46cl 15 \
7g47m14jy3qm n -hjmakga2g6zd 9f hbhsni9jb4e 7g47m14jy3ql 1 1 19ukzq0cny4a 6kg8tximhroj @4x,g @1n,b atowfuz46py5qj9 @hs,1 1gapovzzj9f5 1 7ggq91ndx486 1 \
1iy6k4hc1mgr 2 11teg8av6np1y 1e ldu8m7uivjem n kcoq9h43zjv8 1s @4,2 2p69cbdj4r4n 4 gaoj229k0vut 5e 3jie9oryx41j 17 7g47m0j0yjhf o -hjmaii4ljzu0 9t \
hbhsogxt0ga 7g47m0j0yjhe 1 1 1abbahow1kzh 6jppeqsqx4zw @4x,g @1n,b 7azo5p36c7wjep @ei,1 1e98zu57z3q2 1 7gur0z3fmt40 1 1ktl62xeq5xh 2 10kjgu5q5x0oj 1c \
l8hrcg3lofm0 m is60n1y4xg6e 1m @4,2 2puq43mbgots 4 f6v61nj4fmn5 5j 3sslx1ww53qg 1f 7glhk0zn055o o -hjmai0n9z55r ab gj0xiixyp8k 7glhk0zn055n 1 1 \
1c5cr6t7vzwp 6gqlbu9h14f1 @1n,b 1i8vqi6isql6 6642s75ixvlp @6k,e 7ds4ec4pe3mz3d 1ch4mybsaio3l6rc6d4w 1fax4sxb40es 1 7gnmsgtifv3f 1 1jvn339y994z 2 \
116r9ucylh8em 1d lb6hr7e4sopl m jkczgodeh14u 1p @4,2 2pidxmqemtkp 3 fqv2wa3amhoy 5c 3nyvp5z1vfo2 1a 7gcs9ahpz0x9 k -hjmai8lnzbpx 9q gxj3rno298c \
7gcs9ahpz0x8 1 1 1bkmxrjed150 6holhmxra846 @1n,g @3a,b 33u81xupgz3jhat @4x,1 1gapow003382 1 7ggq91ndt96d 1 1iy6k4hbir3z 2 11teg8avjn8et 1f ldu8m7ukdni3 n \
kcoq9h4k4gp0 1t @4,2 2p69cbdixx88 4 gaoj2297drzv 5f 3jie9os1o0yh 17 7g47m0j17rd7 o -hjmaii5fli8c 9u hbhsogxe5w2 7g47m0j17rd6 1 1 1azhnbeen3x8 6imxeettsukr \
@1n,g @11d,b 10hg9hye1ip561p @hv,1 1i576zb5yany 1 7g3jfmp4fmne 1 1h4pc0hrl7s7 2 13408y3ddc31a 1i lj2rqih4kclx m lxv6hztnrhji 1x @4,2 2oimf3dle6jg 4 \
hdue7j1vp2t7 4u 3bj5ak8vstul y 7fng7avpoomn n -hjmajvluhngn 8u i1xsl97wncy 7fng7avpoomm 1 1 181mvjzloxly 6n8yrync6fvb @9u,g @mp,b ero8c142h243kx @wj,1 \
1i576xs8zmbz 1 7g3jfn07p2mx 1 1h4pc21q9w3o 2 13408wy6ahjhy 1i lj2rqdzc2oj1 n lxv6glvonfd7 1y @4,2 2oimf3xqp0on 4 hdue8iib4uou 52 3bj5adh3edkz 10 \
7fng7a52r5h6 o -hjmahk7c9hs0 97 i1xsmeegitx 7fng7a52r5h5 1 1 18d5bw02u9xo 6mrdpgvlievd @9u,g @1n,b 50214gjbh9ogh39 @4x,1 1i576w8vix4u 1 7g3jfnbeahg2 1 \
1h4pc3m5rx8l 2 13408vsmu0mi9 1i lj2rq9g6yx29 m lxv6f7ipar2y 1x @4,2 2oimf4i21seg 3 hdue9i9e3myl 4u 3bj5a6n9qwl3 y 7fng79e7thlc k -hjmaf83rvpo8 8n \
i1xsnjxduy8 7fng79e7thlb 1 1 18xds1hz8h27 6lw6wkwhnwyf @9u,g @1n,b 1lf8kw6kthg7j6j @jo,1 1jtmt9k4y5mb 2 7fr4ybtlbfb3 1 1fd3rl7wn74m 4 14gfnatunartg 36 \
lo7d2vwqmkzn u njxr4eyrlfro 3m @4,2 2nvsc7kgzhnm 5 iggkcfx5y7il 68 34l2c0hdebdn 13 7f778uru57yw u -hjmaj1rn0c9i bv iqlkn0k7ylb 7f778uru57yv 1 1 \
16tcnkvxhgu8 6p3iufh318j5 @4x,g @pz,b e9yfigccwi9f3 @mv,1 1jtmt9ki4rj0 1 7fr4ybtikh4c 1 1fd3rl7ibdx0 2 14gfnau5xkopx 1m lo7d2vxwdll9 m njxr4fc5rbpq 22 \
@4,2 2nvsc7kburzy 3 iggkcfojxdjy 4l 34l2c0itxe2s t 7f778us0sc9w l -hjmaj2btmk2u 87 iqlkn0abl54 7f778us0sc9v 1 1 17haki1zg9kb 6o3r4mc7hibe @3a,g @1n,b \
9halpmj6v1ruf @4x,1 1h8rl596ffa6 1 7ga177t6ab51 1 1i17dmzpi8je 2 12ghbuoh73w3c 1g lggzxnverzwd n l56fmney4opm 1v @4,2 2ouc7mwcwgqn 4 guc4nc1jve7l 58 \
3fdl8po5n35y 13 7fvrliqqe0t2 n -hjmakf5zszoi 9g hoyb7qcitei 7fvrliqqe0t1 1 1 1adwia2yfc66 6jlkrgii1x6n @9u,g @4x,b 2ozr0ph90fe9zo7 @lb,1 1i57710nlwzp 1 \
7g3jfmcpdbey 1 1h4pbyr3p085 2 13408zdi0fmmh 1i lj2rqniae9pr n lxv6jjqwd6mq 1y @4,2 2oimf2r197kr 4 hdue6fcmp0f0 53 3bj5artuynxj 10 7fng7bpjfbpi o \
-hjmamgztw31f 98 i1xsjz3usnd 7fng7bpjfbph 1 1 19rv3o7a0y0l 6kkjafgy2a95 @1n,g @11g,b ds45ub7vhoqp5fr @bh,1 1jtmt8rsoq7n 1 7fr4ybzi111h 1 1fd3rm2ph9sp 2 \
14gfna5la3mic 1m lo7d2tezlswi n njxr3m69hwjl 23 @4,2 2nvsc7vi27al 3 iggkcyfmammy 4s 34l2bxcg655p u 7f778udk4125 l -hjmahudmwz72 8f iqlknlubb0l \
7f778udk4124 1 1 18idly81k7m2 6mjcqgexhcqz @1n,g @4x,b 3r1xxxhp7eyo1mr @4x,1 1e98zu58w74e 1 7gur0z3fgmej 1 1ktl62xdww6i 2 10kjgu5qor7mw 1b l8hrcg3nznz2 n \
is60n1yt0n1b 1n @4,2 2puq43mb61ar 4 f6v61nijm7cz 5s 3sslx1x1ckew 1h 7glhk0znetcj o -hjmai0oobtu7 ao gj0xiix9yb0 7glhk0znetci 1 1 1cdbiwlm69f4 6gdf4fhfbr8p \
@1n,b 17uwgk3a7088 6nj74h5vhfg2 @i1,e 7dia1ztykjlsbx @i1,1 1gapoykmu5zq 1 7ggq915c7026 1 1iy6k215pfdv 2 11teg9zjshk51 1e ldu8mevdhypg n kcoqbkigti3k 1s \
@4,2 2p69cahm56a8 4 gaoj0f718rsk 5e 3jiea1m5k0u2 17 7g47m1q3pbo8 o -hjmamei1hbgl 9s hbhsmjk1206 7g47m1q3pbo7 1 1 1bcvhs9k0n4w 6i18r6yew3zl @1n,g @i1,b \
q2gowpgygmtlzo1 @3a,1 1e98zvdt8i22 1 7gur0yv3k8an 1 1ktl61tyxhv2 2 10kjguv3y1eh2 1b l8hrcj7qwj4g m is60nyekgrl0 1m @4,2 2puq437yph1b 3 f6v60vhd847m 5j \
3sslx8xh58e9 1f 7glhk1jeod8q l -hjmajwhn82nx a5 gj0xhlljgwz 7glhk1jeod8p 1 1 1cdyz0e72was 40b4saxm2tze @1n,b uq4egeosjvp 74njko2ukamz @3a,e mkqgi6vo3psrr5 \
@my,1 1gapovzzpvcs 1 7ggq91ndvtvl 1 1iy6k4hbvc0i 2 11teg8avazji0 1e ldu8m7ujdkrt n kcoq9h49d6t2 1s @4,2 2p69cbdj2h5u 4 gaoj229ft6k6 5f 3jie9orzu30l 17 \
7g47m0j11m41 o -hjmaii4vkhz5 9s hbhsogxo29i 7g47m0j11m40 1 1 1bgy8786pi8w 3xuq13kjzcbh @1n,g @3a,b els4odqzf7xzq3 @d4,1 1h8rl2mvsiw0 1 7ga178bvzwp1 1 \
1i17dpkmihfb 2 12ghbsucf4phl 1g lggzxgfva7sn n l56fkeabfyyt 1v @4,2 2ouc7ntwdjn9 4 guc4p0jt82tf 59 3fdl8dcx9r87 13 7fvrlhhxc467 o -hjmagg8fb3x8 9g \
hoyb9p0hud8 7fvrlhhxc466 1 1 1au20g5597ls 6ivoroum5d4g @4x,g @bh,b 14phqubn2di3t6n @ge,1 1i577056k9nm 1 7g3jfmj2736d 1 1h4pbzn6cyiy 2 13408ypw0u2n7 1i \
lj2rqkxk8l9y m lxv6ir4foewz 1x @4,2 2oimf32kxyun 4 hdue6zo6l4ed 4u 3bj5any4zq3g y 7fng7ba9u6yb n -hjmal570qj95 8u i1xskmpjiqe 7fng7ba9u6ya 1 1 \
1aatvn5n4vaa 6jqh5if71pts @1n,g @bh,b 1oj4gl0mmnw6nnr @4x,1 1j04fh2nznzz 1 7fx8r0t1ful3 1 1g8o79d0udgl 3 13rzkdzjpemqd 2c llnk3dty1qsn r mqrz4hgu8bac 2k \
@4,2 2o73u3tho7lp 5 hx7r3ofsmsh9 5r 37xye0spv0o5 13 7ff9f5bcpvhu t -hjmankx0xlf5 ap ieh8z1yjafw 7ff9f5bcpvht 1 1 19r6ssxpg85o 6klllkmcqa7u @1n,g @bh,b \
114jakxuej8jyrp3 @87,1 1jtmt8lmy2qk 1 7fr4yc0s9b20 1 1fd3rm9egxmb 3 14gfna0bgrwfr 2e lo7d2svhdwe9 q njxr3fwzrwks 2m @4,2 2nvsc7xwcyue 4 iggkd2ggpmgd 5e \
34l2bwnwnbgj y 7f778uage67e p -hjmahky5mbfs 9v iqlknqgtb4y 7f778uage67d 1 1 1974g6qautvd 6lh1t5j54yfv @1n,g 3plnavqfh2kc 9wnq249ylip 1 1 3fvpz1gc0l3u \
14ardfn57x1n 1 1 32h6k4xfoeio 29b2wq3uq9cj 1 geb6p7sfzha5mp @3a,1 1i576ytgakgz 1 7g3jfmsp7phn 1 1h4pc0zteyjs 2 13408xq30ebbn 1i lj2rqh0xwmms m \
lxv6hjpqdfcy 1w @4,2 2oimf3k3c3fc 4 hdue7uhl3baj 4u 3bj5ai290ny8 z 7fng7an4dy0z o -hjmaj4pejxuv 8y i1xslmi3gt7 7fng7an4dy0y 1 1 1ajy4yeiezi2 6jbwwqwygfdo \
@87,g @6k,b 99uvzzfuz10aor @ge,1 1jtmt8llnxlv 1 7fr4yc0sixdn 1 1fd3rm9fv2yl 2 14gfna0ad9xqj 1l lo7d2svdbru2 n njxr3fvowbym 23 @4,2 2nvsc7xwuxc8 4 \
iggkd2haupeo 4r 34l2bwnrjgoz u 7f778uafqxad n -hjmahkw6z5m0 8m iqlknqhryfy 7f778uafqxac 1 1 19lezdy3bz9e 6kuomczibn2k @1n,g @4x,b gewuo61ol2o6br @3a,1 \
1mjy4fyjdl1w 1 7f646fztb5gy 1 1c8701a6horh 2 1735fvkz8kurw 1u lxeo7l373aj4 n qmfo3pbu8slc 2e aypc3sjljn9k c 59j3akadw7oy 7 a7csklzut52n f 5nn1qlh0p8di 9 \
5u1pi1a18bna q -hjmaj76b3dcg 3w 1oip5wigy5p9 5u1pi1a18bn9 1 @19t,7 @oi,9 @1bd,b irx9e387r6amp @14w,1 1mr7gyw2uchl 1 7f4ispj5cv6t 1 1bzcc1lmxy31 2 \
17b3lpi7mqd2d 1u ly4uabof9bjc n qvjyu8y9j52l 2e @4,2 2moenp8uowct 4 kkbj0t76qjdk 49 2t1r06mbnr9y m 7ec8qte2x4wc n -hjmalvl051jb 7t jza6lybsnez \
7ec8qte2x4wb 1 1 15tbth8hm5fv 6qkdyqd0cy73 @jl,g @1n,b 4xy026b69i0hkxf @d1,1 1o1bus9c6hi9 1 7eu9eovhopgt 1 1ad9tbkvhft0 3 18tc5bwupmm3d 2x m2x7wtkz9dym q \
sl8t1fxzuvnw 3b b1glyeshmozb d 587r3f9mu3r1 7 asrcgz4onnm8 f 5cff0h0gkrtp 8 5t8kontux940 q -hjmak5vbgq25 4f 1ox4ywl6nzvt 5t8kontux93z @37,h @1d0,b \
4xc8hj417ms5wm9 @6e,1 1lcrhuy3fj1k 1 7ffh8rwg7wbh 1 1dnc20my8a2o 2 15uro2c7eb6bw 1q lt81hvhk4qck n p73scm0h4gsk 29 @4,2 2n9q38zk1fft 4 jiloeh9omytj 4i \
2yh1buysg1j4 q 7ergql3siv1k o -hjmahbdvduw9 8a jdnwkb8j32z 7ergql3siv1j 1 1 181og70t3b6m 6n8wdqb9lfjh @9o,g @37,b 5kzhnzgu1qpei9 @219,1 1mr7gvoyhdsl 1 \
7f4isq8gxkfz 1 1bzcc5ilw87w 2 17b3llyyz7dki 1u ly4ua03fzljn n qvjyq7580x05 2f @4,2 2moenqmtf3bl 4 kkbj2xye7z0n 49 2t1qzw55xwur m 7ec8qro5po0x o \
-hjmagtwc2lkn 7u jza6ocz0xre 7ec8qro5po0w 1 1 16ueibgsl6fk 6p1yo8euvlwf @1n,g 38umu1pjjvrd 1pzlitngdhxj 1 1 35tmjzef9f91 1z7q73vbb76g 1 1 2wzae8zqvd7h \
2pmg5e371ghm 1 2xjcqnnfk1y8ae9 @3a,1 1lcrhuukvj3s 1 7ffh8rx7d03v 1 1dnc20r0fggb 2 15uro28s5bh6b 1q lt81hv5mv2vb n p73sci0whuzh 29 @4,2 2n9q39104eex 3 \
jiloejl8rjid 4i 2yh1bum4l8sy p 7ergql1yjd1f l -hjmah5xl3vvx 7x jdnwkdvo8ag 7ergql1yjd1e 1 1 18crw3gkvils 6mryat7qhf86 @9o,g @3a,b 316p98nz1d3uvf \
f5cp686lac14dd1jzls 1mr7gykthhrr 1 7f4isplmin8q 1 1bzcc1zfbji3 3 17b3lp5rlmnrv 2q ly4uaajn0lps q qvjytuouxy9b 32 @4,2 2moenpdqmgnd 4 kkbj10pgd82x 4t \
2t1r05lfmrlm p 7ec8qt80vsld p -hjmaldt9k1ug 90 jza6m6svvsu 7ec8qt80vslc 1 1 178cf99n44s9 6oh6jrxo9in1 @1n,g @3a,b 19u8r4128wy2zd1 @136,1 1mr7gykchw93 1 \
7f4isplq9648 1 1bzcc2004gxg 2 17b3lp58tn9n1 1u ly4uaahxhc5a n qvjytu3cbnca 2f @4,2 2moenpdxzwni 4 kkbj110s566x 49 2t1r05jvz1za m 7ec8qt7rqtlp o \
-hjmald2gbse8 7u jza6m75o762 7ec8qt7rqtlo 1 1 17jk0t2gc3sd 6o0chukx9vgx @1n,b lmny4tzekw2 7d433h3pyhxe @3a,e 5ofryqrmxxth09 7kocl43an60k6oirzsw \
1p80yw219otr 1 7ekjz6wgnt9x 1 18sh5okosnzh 2 1ae5w9l1zzvhj 24 m7n04wq11v1g n uczr3ynen8kb 2s @4,2 2ljw7p70cuuu 4 mmlpbj5ziz60 3u 2ju10i3my11c h \
7djcs668cntn n -hjmaljjskmqz 7d l2nasqilpab 7djcs668cntm 1 1 149viarp9nxe 6sribdk482wq @6k,g @9u,b bcon4lxt99xkra9 @6k,1 1p80yt2bgoit 1 7ekjz7l79rw8 1 \
18sh5snx7g1l 2 1ae5w5cjyqbjh 24 m7n04kgdafr9 n uczqz8nvtuot 2s @4,2 2ljw7qmoizes 3 mmlpdk6vxt35 3u 2ju109v9oaxu h 7djcs4h1z3m1 l -hjmaglgqeuii 76 \
l2nauzra9df 7djcs4h1z3m0 1 1 15atxxndnx6k 6rb30vkl32c5 @4x,g @1n,b chi1srpoldbt55 @4x,1 1h5a8uj5m7hb 1 7gaq1wbf3q8o 1 1i4mo0sh77vv 1 12e1qfcn9uf17 q \
lg750ntpyr9b j l26wns4o8kuk 1c aq3kibwuzdmn a 5dr5g1m2kyuj 6 8e57lvaqalil g 6vl9zftzholx e 5xylwdknglw9 n -hjmak8hzxf0y 3d 1mjpd3z912rk 5xylwdknglw8 @d1,4 \
2aj4se1utdj3 4fjqeptybo7o 1 1 2lvanp76wnyp 3lciytfeuai0 1 1 2m3u9f2909ez 3kouvhr0b5lr 1 @d,d 6op4zjat0kwue1 @2xy,1 1kx9z7h8aszs 1 7fiscd0mo5t5 1 \
1e52j15n8ygc 2 15fypi04fpw6e 1p lrs0vc8c426z n optcqtw70ugo 27 avw0fo46213h c 5aw3fajjmyh6 7 9lsgzzsylvod h 60c8dvhm8rvt b 5v2tzxpd20x1 q -hjmakds958e3 3z \
1o06l6e2d5hc 5v2tzxpd20wz @el,8 @1rl,9 @1k,b 1efd0ilnthm0lhr @rj,1 @1k,u @34,d @gi,b @1k,2 1o1busunbu21 1 7eu9eoqp3163 1 1ad9tata78kz 3 18tc5cnipm8pv 2x \
m2x7wvv69ouf q sl8t2a26mf32 3b b1glyfxl4uf7 e 587r3eq68596 7 asrcgxvpw1j8 g 5cff0hmpu1d8 9 5t8kooqcdkjl r -hjmakrl7gqdv 4k 1ox4yw54nquc 5t8kooqcdkjk @hp,h \
@1x,b 7myk7bp1b6ruhpd @7v,1 1qmfo44opmvi 1 7e8u69v241wj 1 16t7nv4zscpb 3 1cje1irvps8cq 3f mdlpbr8ocw3x r wqeqfhcj8x4q 3y b6sunvmc6g1y e 55pxa9b3n9i8 7 \
bz30ii3iuwfp e 4tja0ooap7r4 7 5s69hcr41kkt q -hjmaj2nurm99 4l 1pg07z9fwmgc 5s69hcr41kkr @1k,8 @9f,9 @1k,b 8e0iutk9jhc5f @o0,1 1qmfo5mnfrxn 1 7e8u69id60b6 \
1 16t7nsy215c2 3 1cje1l9dmp7dw 3f mdlpbxviwv3n r wqeqi7m6zkjz 3z b6sunyxrgfjt e 55pxa7s1dfxr 7 bz30if2k5ds4 e 4tja0pw5t89c 6 5s69hf25ctow q -hjmakrmv0muz \
4i 1pg07y4ow208 5s69hf25ctov @34,h 1j2xz2vsvas9 64kljskzrlpu 1 1 2817vhwghqkn 4lurub17gmev 1 1 2et1to8f92rs 44g7ps9z37zl 1 5qt0yl390ahxyr \
9p0xe2cuwj7x1co19ts 1qmfo5ggkvqf 1 7e8u69jtl27q 1 16t7nt740rut 2 1cje1kz414nr7 2b mdlpbx44jbvy n wqeqhwcdhcd7 31 b6sunyk29nxz c 55pxa7ycrnj4 7 \
bz30iff2514m c 4tja0pr4nygt 6 5s69hesmftyd n -hjmakkn29xyj 3u 1pg07y9d6ekm 5s69hesmftyc @1k,h @85,b 3j7h14fxu37t6h1 @1as,1 1qmfo5ox09d8 1 7e8u69htzbm3 1 \
16t7nsuqpr7j 3 1cje1ld4wpo1m 3f mdlpby5jxtfj r wqeqibqq9awo 3y b6sunz2rywpr e 55pxa7pq56kh 8 bz30iexzg3l4 e 4tja0py043lx 7 5s69hf5mv94j r -hjmaku70txns 4o \
1pg07y2zamci 5s69hf5mv94i @1k,l @d,7 ipallx61dailb9 @ma,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkRectangles StaircaseData.rectangleRowsPart17.toList actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block017
