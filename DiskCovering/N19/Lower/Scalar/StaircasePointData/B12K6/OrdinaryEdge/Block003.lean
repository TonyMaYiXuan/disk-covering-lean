module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block003
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4401, String.intercalate " " [
  "2s 1os0sm56rsk6 1 7eo7su65zpx0 1 19e4m3nichzh 2 19s1928dr3wfb 22 m5u52auklw11 n to9m9wdlivib 2p ekbqncunhb39 n 3yob26h2bdp2 7 j9rri2c6koqg v \
2ztts4ipd1oq 6 6lxyh7ys5azp u -hjmaj1ko13rw 5f 18w8r7j8m39x 6lxyh7ys5azn 1 0 3 1 0 0 0 1 14f5rl93dgfj 6sk34d7tose4 1 1 1x5la3j4g8ed 5bnzz1kmoql1 1 0 \
3hyti9nzrrolr 1ch4mybsaio3l6rc6d4w 1os5tf85agrg 1 7eo6nmm0t8ls 1 19dxvzilqvdn 2 19s819js0ih52 21 m5up6o9wyez2 n toh7svtwdxra 2p ekcarq9ztu1a n \
3yo5l2pqfp9t 7 j9uv2bmffwx9 v 2ztcfzbgh51s 6 6lxyl1lx4hcu u -hjmah7fcwbch 5g 18w8oqopy9w4 6lxyl1lx4hcs @18,8 14diirxbt2mq 6smef4nv5be9 1 1 1x50oihdmrnv \
5bpa4xezjx7i 1 0 fhtk1dgnynq7tz 2oy99wnkl1c76diocq9s 1osaube1jxz0 1 7eo5ie90bk0a 1 19dr5pp7qy61 2 19setolvdpfud 21 m5v9bjafwpti n tootk4ax1hhl 2p \
ekcuwlais4vq n 3yo03ul970ma 7 j9xylswwt7t2 v 2zsv441g2iki 6 6lxyp1layxzm t -hjmakvd1qj5k 5f 18w8m5qv7huk 6lxyp1layxzl @18,8 14bv7ukvu0co 6sopppjmlrof 1 1 \
1x4g2tvsralc 5bqkaqhdq5g6 1 0 21wmfjl9gj8iwe3 3d6tldtgqao8yywcfwu8 1osfv1quhq5r 1 7eo4d742o8xz 1 19dkfm3z89e5 3 19sllze8yu353 32 m5vtfw9pdzzv r \
towf65h71g51 3j ekdf0y9s9f23 r 3ynumrska53w 9 ja125tb84w90 11 2zsdsbd510bh 7 6lxysxj48n8k 10 -hjmaj1f5pyez 6o 18w8jnez3tm1 6lxysxj48n8j @18,8 \
14a7usyauqnw 6sr103v6hw68 1 1 1x3vh1q9qh1a 5bruggru8js2 1 0 2anw8db37xz743 qxikr2jpuddzrr6rjaps 1oskvs7gq9m3 1 7eo37zuovde2 1 19ddpgtqztzr 2 \
19ssedwm3xx6u 21 m5wdkewu6p0e n tp40vxl4vamj 2p ekdz5gwx242m n 3ynp5nvj6xta 7 ja45phhg3guc v 2zrwgq5oaqyy 6 6lxywwc007kh t -hjmaj10eqbpl 5f 18w8h38jrcdh \
6lxywwc007kg @18,8 148kfms2dz1u 6stcabml9elw 1 1 1x3av60ogtwh 5bt4m4ae485u 1 0 bo8rt6maza4i9 @3o,1 1ospwfudgo49 1 7eo22t4wzw3g 1 19d6zdrx7kr9 2 \
19sz6s69v5v07 21 m5wxorgs5mqz n tpbml0tngj3n 2o ekej9tgv11t7 n 3ynjom19azxb 7 ja7998yni966 w 2zrf5a05241w 6 6lxz0uko9ccq u -hjmah7iuvpso 5f 18w8ejf5vysi \
6lxz0uko9ccp @18,8 146wybsm24hk 6svnkctxbzi4 1 1 1x2q96qwur5t 5buerp12ea1p 1 0 9nryxat5qa9p59 1olesowqd5c4hhg67yf4 1osux6k3jssn 1 7eo0xlmas1mc 1 \
19d0951opi41 2 19t5ze6tqzcpc 21 m5xhtllqk3c9 n tpj8id94psgz 2p ekf3enltfieh n 3yne7ftwz47m 7 jaacs8h3duvo v 2zqxu3r6lxbo 6 6lxz4z5c2c8d u -hjmakw1iy1ze \
5g 18w8bvilwzhr 6lxz4z5c2c8b @18,8 1459evqbksbc 6sxyu7h95a6c 1 1 1x25n3wushtu 5bvox6zw3sdk 1 0 45ecjnntzn1dfdr 6qdn6rmxglchxxsovtog 1oszxrfr95vv 1 \
7enzsfc02i1u 1 19ctj2l4h79j 2 19tcrvvzze49l 22 m5y1xxkt648p o tpquagk6ncz8 2q ekfnizkw1jax o 3yn8qezkh3hi 8 jadgbr8mceyc x 2zqgj02vhh9d 6 6lxz8zn61hy2 w \
-hjmaj1apek2h 5o 18w89a8tsww2 6lxz8zn61hy1 @18,8 143ltabiq6xs 6t0a3vkn4wqk 1 1 1x1l0xie65yn 5bwz2m6w9tky 1 0 blw1psh0n14dr @64,1 1ot4ycg4kma7 1 \
7enyn8x21fbw 1 19cmsyedp3zw 2 19tjkhchzfh4k 22 m5ym2fbbpe9x n tpyg6ca9nwee 2q ekg7nhbektc5 n 3yn39czx22a9 7 jagjuxnkcm28 w 2zpz83vot8u7 6 6lxzd310173f t \
-hjmaj16mh4ap 5g 18w86n3wsfha 6lxzd310173e @18,8 141y5jahcobq 6t2ldd45qg3c 1 1 1x10enjevqni 5by97ym3xfl2 1 0 2u9iwhii202ei9 @64,1 1ot9yw3mhqr4 1 \
7enxi2poldvt 1 19cg2uhak17v 2 19tqd4jsmlpsi 21 m5z66wubmjyd n tq623r7d3ln4 2p ekgrryuehz0l n 3ymxsbhfnpse 7 jajndzltpia9 v 2zphxdxh4lk0 6 6lxzh7k7wr2c t \
-hjmaj1cgvuhj 5g 18w83z89wtu9 6lxzh7k7wr2b @18,8 140afmdfc4b4 6t4wmo3vdfxy 1 1 1x0fs9zst20o 5bzjd89k3nsn 1 0 2gqvl2yngtdznl @18,1 1otezfw1ib9j 1 \
7enwcwdm5uod 1 19c9cotq4kk6 3 19tx5vitlhham 33 m5zqbk5o6nwe r tqdo4yz81gya 3j ekhbwm5r22ym r 3ymsb8tetls4 8 jamqwp6k2gvs 10 2zp0mvgawslz 7 6lxzlezmfuty y \
-hjmakwewj71m 6j 18w819hdu1y4 6lxzlezmfutx @18,8 13ymnjaileor 6t77vsjuhesd 1 1 1wzv5svftt6y 5c0tif59tj4e 1 0 1o42wrjh3b8rqbp @7c,1 1otjzvb8uh7e 1 \
7env7qxtzxaz 1 19c2mnh6340s 2 19u3yk5r53qin 22 m60afv6iz795 o tqla35hd5c71 2r ekhw0x6lumbd o 3ymmu9wue657 8 japufq8j2isv w 2zojcgqxp825 6 6lxzpk1t7asl x \
-hjmaj1i7ketb 5o 18w7yl9hv13b 6lxzpk1t7ask @18,8 13wyt9rv1v4u 6t9j4qg5htx8 1 1 1wzaj867tkbn 5c23nj9a41yd 1 0 3rthqhqgaodl9 @dg,1 1otp0aulrwj9 1 \
7enu2ldja3n1 1 19bvwkf6tfi5 2 19uarcjdtdz9n 22 m60ukbwkdiz5 n tqsw53okdbbf 2p ekig5dwn8y1d n 3ymhd9vleom9 7 jasxyf14qtnh v 2zo229hs3f0e 5 6lxztrz8diio u \
-hjmaj0j1xulj 5a 18w7vv6yscs3 6lxztrz8diim @18,8 13vawtjimow3 6tbudhsuu5fx 1 1 1wypwjw0nqk3 5c3dsklm086i 1 0 1yfrdufaorwap c4a5qky2mo0waou1la8 \
1otu0p2bv2a1 1 7ensxg0javqn 1 19bp6hl9p1v8 2 19uhk6phviyqb 22 m61eosjuy9hs n tr0i8mynfkcl 2p ekj09ujxtok0 n 3ymbwaa7h6mm 7 jaw1gz6pting v 2znks8i7gb5b 6 \
6lxzy13d8oca t -hjmaj1b4dwt2 5f 18w7t4cuz3vs 6lxzy13d8oc8 2 @18,7 13tmy6bh8e9n 6te5m2m0xs8k 1 1 1wy59s0q7m1h 5c4nxj6aj16d 1 0 2jrgd9c2d9zww3 @4w,1 \
1otz13e02ii5 1 7enrsaj2il5t 1 19bigd26o4dj 2 19uod4m5c8x2j 22 m61ytevkt0tg o tr84fxqtjiye 2r ekjkegvnofvo o 3ym6f9kcsmuh 8 jaz4z746pln3 w 2zn3ieyf6i5t 6 \
6ly02d2foyy6 w -hjmakvs1r768 5o 18w7qbob186r 6ly02d2foyy5 @2g,8 13ryxbtoq7xb 6tggugvq83zz 1 1 1wxkmwk8cbwj 5c5y2ezcpfta 1 0 ilxykm56fk7r4r \
uapecgd6ko28qq33z7k 1ou41eunxgvy 1 7enqn5ljddck 1 19bbqatic054 3 19uv62844wkcj 32 m62ixuy1lo3k r trfqmhgf97dv 3i ekk4iwy4h35s r 3ym0yayv1mqf 8 \
jb28hik044nd 10 2zmm8qel1e8d 6 6ly06ofhafun z -hjmakvc9zq0o 6d 18w7njdyq7h9 6ly06ofhaful @18,8 13qau9s0xjy5 6tis2om14h7x 1 1 1wwzzxieww9a 5c78780tkeg8 1 \
0 3p3kmjw6usynb7 6252vah1bc0g5cf0sn4 1ou91nhk5k6h 1 7enpi17nu1h8 1 19b50atmm6eb 2 19v1yzkzvnuyx 22 m63324w2jecd o trncsbwao0ke 2q ekkon6w5etel o \
3ylvhegep9ze 8 jb5bzxbm312c x 2zm4z6vnerab 6 6ly0az7x6lps w -hjmaj1hm0qjr 5n 18w7krgx1ei1 6ly0az7x6lpr @18,8 13omozwblcpm 6tl3apt0276q 1 1 1wwfcuv5s66q \
5c8ibyaq4uxx 1 0 175xzqhvfnbyt f5cp686lac14dd1jzls 1oue1xpn3frk 1 7enocwd6dta0 1 19aya7549evw 2 19v8s2oual09t 21 m63n6qgev674 n truz46wc1nke 2p \
ekl8rsghql9c n 3ylq0f7ccuwt 7 jb8fhs1dze5m w 2zlnpvztgd2w 5 6ly0fele4bvm u -hjmakvbw8q41 59 18w7hwlc7dnh 6ly0fele4bvl @18,8 13myhhwcdjin 6tneikgpgjzs 1 1 \
1wvupomcsvqk 5c9sglt3fqmx 1 0 87rkpnnnhjc5hqv dgradj9ux6ozvvldrncw 1ouj23mhuw3d 1 7enn7sejuvq7 1 19ark7p8t6ob 2 19vfl3ivwq70c 22 m647azxabydp n \
ts2ld38o4z8k 2q eklsw1xd7dfx n 3ylkjjnrgv9x 7 jbbizxy4dr2k v 2zl6goww0uwt 6 6ly0jrnrc0h7 u -hjmaj1excuds 5f 18w7f37edz4h 6ly0jrnrc0h5 @18,8 13la7rhsuf13 \
6tppq8l7qsj4 1 1 1wva2ervtlwy 5cb2l6jyhydd 1 0 56hie5uqwvmih @fw,1 1out2fsza7yo 1 7enkxk3pni1y 1 19ae43ouw5g3 2 19vt7gg8nw514 22 m65bjzzrr61i n \
tshu687zmgl3 2q ekmx51zuml3q n 3yl9lp6a0n83 7 jbhpz8zbl4ku w 2zk7yx1e9jkp 6 6ly0sqdwusv4 u -hjmakvq0pdru 5g 18w79avrvhw2 6ly0sqdwusv2 @18,8 13jlvsecg1gv \
6ts0xq6lc4ht 1 1 1wupf1bmoso8 5cccpojcceh7 1 0 1nissw8qzm6jqu7 @b0,1 1ov32jkbdsk3 1 7enindbu4236 1 19a0o4sj0bre 2 19w6twab0aslv 22 m66fsn4sun0s o \
tsx30y0ixcgz 2r eko1dp4vq230 o 3ykynzvpmw24 7 jbnwyi2fi997 w 2zj9hrkscjsd 6 6ly11q6g7xzj u -hjmaj0wcebxn 5j 18w73hvcoqje 6ly11q6g7xzi @18,8 13g912z04xgq \
6twnc5s84rhh 1 1 1wtk3zlbbmft 5cewyg7shiln 1 0 3x8thfodtij0v @7c,1 1ovd2hwq3y23 1 7engd7e8utpu 1 199n86z0gg7w 2 19wkgj4b62af1 23 m67k19f2vakz o \
ttcc1te9kc42 2s ekp5mbf5qpn7 o 3yknqchw0vyu 7 jbu3x9aw1lsl x 2zib1ayx265j 6 6ly1aujjk1z4 u -hjmah731i6f7 5k 18w6xlwotat0 6ly1aujjk1z2 @18,8 13cvxbac0lzo \
6u19pva57ikq 1 1 1wsesjehe3c9 5chh6wuo1zjb 1 0 8x1ytrrfwmcml 1judzdc4y070yry330g 1ovn2drg9vzj 1 7ene31mxhlz4 1 1999s6av7fyl 2 19wy3gxwfgiac 22 \
m68oa6m0rlgu n ttrldb2x18zv 2q ekq9v8m3n0j2 n 3ykcsntrabh2 7 jc0av382l79q v 2zhclll0cllj 6 6ly1k6vvxcz5 u -hjmaj0weg979 5g 18w6rksky24p 6ly1k6vvxcz4 \
@18,8 139ikezdnx9a 6u5w2uovww8n 1 1 1wr9goq7iod3 5ck1f2g78hpq 1 0 3hai32g27yeal9 @b0,1 1ovx247cd1py 1 7enbswpwomcn 1 198wc6pkbsus 2 19xbqlrtpsoal 22 \
m69sj2y4ua3v n tu6uuyr5digy 2p ekre44y7pp63 n 3yk1v12e25pn 8 jc6hsfb36zgl v 2zge6l07h0gg 6 6ly1tnsfb8qn w -hjmakvpmzq7o 5k 18w6lgqgoj96 6ly1tnsfb8ql \
@18,8 1364ybo73mzp 6uaif40zkvu2 1 1 1wq44fjk9kxa 5cmlmx0m7hh9 1 0 22fg3riwou9g72t @jk,1 1ow71m8b711s 1 7en9itbvpbqh 1 198iwc8qdhcz 2 19xpdticos4je 23 \
m6awrmbf2swn n tum4e756gm39 2q eksicobhy7yv n 3yjqxji7c8ma 7 jccoppgetzw3 v 2zffs6rgj96g 6 6ly235qo7qhy u -hjmaj12kjacn 5f 18w6fbzzcvbv 6ly235qo7qhx \
@18,8 132r2yxu7ipl 6uf4qnazixme 1 1 1woyrrtm4qm8 5cp5ugk5573d 1 0 2rwdorofzatq9 o8kbh5w59c1sldo36kg 1owh11t63to5 1 7en78q3t85z8 1 1985gevdrhw5 2 \
19y31cb0l28cu 22 m6c10gr16876 n tv1e84mkt5e5 2p ektmlir41n9e n 3yjg00m620qx 7 jcivm23kvq94 w 2zehejpefgd8 6 6ly2cvpb4rg8 u -hjmakvtm9rxs 5f 18w6923bgyyi \
6ly2cvpb4rg6 @18,8 12zcyacc4y3x 6ujr1gjf1ys2 1 1 1wntepjfjsyk 5crq1p307mqx 1 0 3q8exd1lchc1l5 @c8,1 1owr07he3sb0 1 7en4yor1s6qp 1 197s0on7r4ac 3 \
19ygovyj69l19 32 m6d58s61a239 q tvgo1cco8dl6 3h ekuqtu645h5h q 3yj52okedhze 8 jcp2ikq23si4 10 2zdj1hq3a9wd 6 6ly2mkyg3vzu y -hjmah60npmcg 69 18w62sn3c75w \
6ly2mkyg3vzt @18,8 12vyk7eop33z 6uodbjqtgdf7 1 1 1wmo18o2w551 5cua8mlfkkkl 1 0 4cvoeee2iss6bjd @4w,1 1ox0zc7i6vua 1 7en2on7xusy3 1 197ekthyqurd 2 \
19yucsqbxb2pn 22 m6e9hkomydp3 n tvvy7k2dffx0 2p ekvv2moptsrb n 3yiu59jrrrbi 8 jcv9dxxl1f16 v 2zckp83u2gcj 6 6ly2wjyl22hv v -hjmaj0m8ikn9 5k 18w5wcw9l95a \
6ly2wjyl22hu @18,8 12sjwnmtql6o 6uszkwxq00mh 1 1 1wlind6mgtre 5cwuf93ndkmq 1 0 99mae4ut3td8h @b0,1 1oxaya0zsa8t 1 7en0emvi3ld8 1 197151gpbtw4 3 \
19z80ugs3qnds 33 m6fdq69b9rbu r twb8hnbx334r 3k ekwzb89e56e2 r 3yij7y3bneey 8 jd1g919pojp1 11 2zbmdlyv6ni7 6 6ly36lqx6jyk z -hjmaj0qnb80q 6e 18w5pvcqh7wa \
6ly36lqx6jyj @18,8 12p4zkhmithj 6uxltk4ny8fi 1 1 1wkd9324iml3 5czelklvryy3 1 0 6wkdi3ikcz68x @ks,1 1oxkx3wtx9eb 1 7emy4n1b9q3b 1 196np8jdnfun 3 \
19zlp58jfuwe1 33 m6ghywvdwudj r twqj065m2502 3j eky3jyvgs9fr r 3yi8amxxhljd 8 jd7n3f0wn54y 10 2zao2ppju3z4 7 6ly3gts6da2q y -hjmakvdy9cpg 6j 18w5j9rzmydj \
6ly3gts6da2p @18,8 12lpsvev2lct 6v281hc6jtvp 1 1 1wj7ue9n80a2 5d1yrl4cwvhv 1 0 448d72uzz8ww9c5 @s4,1 1oxuvr2fydzq 1 7emvuocdbzhj 1 196a9ihps21s 2 \
19zzdl7ninb3k 22 m6hm7h8f6xnz n tx5tmu9ft75w 2p ekz7sj8i2cq7 n 3yhxdf5x3i3g 7 jddtxhzod0oh w 2z9psh16oukq 5 6ly3r4sn2uih u -hjmal39rk0kf 59 18w5cma0h8pt \
6ly3r4sn2uig @18,8 12iacht7ieq6 6v6u8okt130s 1 1 1wi2fas8p45f 5d4ixanax67z 1 0 igyjtp3417ma03d @4w,1 1oy4u8gj25yz 1 7emtkqkrj25k 1 195wtu12zqh1 2 \
1a0d27poix3eh 22 m6iqfz8142ls n txl4f4u1piqk 2q el0c1183zho0 n 3yhmg9pd8f2z 7 jdk0r52uzndm v 2z8riwp9az6i 6 6ly41jwm2o2y u -hjmakvgbx4tn 5g 18w55w4sgvoo \
6ly41jwm2o2w @18,8 12eumd27e5yj 6vbgf5v2lqxk 1 1 1wgwzskyzrw5 5d732p6xxj1k 1 0 4qzbrse06tisa3 7r7xwuooq0z4tvqff28 1oyeskmfjc41 1 7emratm3cfxg 1 \
195je6fijlml 2 1a0qr1h7jd9yv 22 m6juogzyf45d n ty0fdvla63sg 2q el1g9j01aj7l n 3yhbj5z5psz0 8 jdq7k9gkw4zx v 2z7ta14plv0v 6 6ly4c3qgbwui w -hjmakvwxuv3p \
5l 18w4z2xvxrvm 6ly4c3qgbwuh @18,8 12bemei90cld 6vg2kx7ih1qj 1 1 1wfrjvmw3hbr 5d9n7sri2dut 1 0 glz17xwm1wjtqi9 @2g,1 1oyyor6r21oj 1 7emmr2kr4ecg 1 \
194sj0n9r2g5 2 1a1i57xnl51dq 22 m6m357g3tck0 n tyv1rid6dw3v 2q el3oq9g6orm8 n 3ygpp60dlx2m 7 je2l595mud5d v 2z5wuahptkvi 6 6ly4xj3a9vs4 t -hjmaizufq5a3 \
5g 18w4l904sjx6 6ly4xj3a9vs3 @18,8 127ycjgkooj3 6vkopymntomc 1 1 1wem3jx1xe4u 5dc7cld7fyjt 1 0 2xmhe6q7z8fmm9 @jk,1 1ozikf5kk07w 1 7emi7e8bkjbw 1 \
1941nv8bdbyw 2 1a29kan4ddf67 23 m6obm69quygs n tzpoyic3v1s2 2r el5x789tqdj0 n 3yg3vagofyxy 7 jeeyntxwd4ks v 2z40hci95twl 5 6ly5jjy1egf2 u -hjmakvg18y22 \
5a 18w4716o8jgh 6ly5jjy1egf1 @18,8 1210ysz1crfc 6vtwxvr7n4t4 1 1 1wcb5o2b4qcz 5dhbl9oyd147 1 0 88ztk1t0c0mzln9 @18,1 1p02fg0grxbz 1 7emdntm2tcnw 1 \
193aswb32i4a 2 1a3103dwj5ka3 23 m6qk2v4i6tzz n u0kcrxeeddv3 2r el85nx4l2927 n 3yfi1ob42u8c 7 jerc4nrq3ea2 v 2z2473c55w73 6 6ly660z4zytl u -hjmakvbyphxv \
5g 18w3six62qjr 6ly660z4zytk @18,8 11u2gjfcxkks 6w352xcz96yz 1 1 1wa064t4o1cu 5dmfsq7zi1wg 1 0 tnlgb2irl7i6h5 @8k,1 1p0m9vaeup64 1 7em94cdl9vt8 1 \
192jy1ubnb5j 3 1a3sgo9whh5kq 33 m6ssjg3ola81 r u1f1a4bzn2fh 3k elae4i3rgpa9 r 3yew89w2k4m2 8 jf3pjintqpaj 10 2z07zk1pbijb 6 6ly6szwyfabu y -hjmakv7hyo6o \
6e 18w3dp3ckc4d 6ly6szwyfabt @18,8 11n2t43bqdl4 6wcd53k7mkrf 1 1 1w7p4xxvjovh 5drjyz03ksdm 1 0 2loci01gww6vt 49dp2vjuqj4tcrak8w 1p163ni7p3jz 1 \
7em4kyv6c36f 1 191t3dv43eim 2 1a4jxz9gkj6vi 23 m6v0zr46jtlj n u29qessuqgkc 2r elcmkt49f8nr n 3yeaf4utrkwu 7 jfg2wmiqxzdn v 2yybup9nihlt 6 6ly7gezi9nbo u \
-hjmaizpt0ub2 5h 18w2ykuidzmh 6ly7gezi9nbn @18,8 11g1zvo1e9po 6wll4eh5hml3 1 1 1w5e238vpz45 5dwo40337gk4 1 0 6wja0xdq5j1u9 @ks,1 1p1pwx6ekwwe 1 \
7em01o1rj0nk 1 19128qa9qrio 2 1a5bg6m67ox1g 23 m6x9gaemrqgg o u34gcyqazvm0 2s elev1cepn5io o 3ydom49ad59u 7 jfsg7bkyf1ao w 2ywfsmh20jkw 6 6ly84fetb7nw u \
-hjmakv7gi1f0 5k 18w2j2t9n2x7 6ly84fetb7nv @18,8 119006969tan 6wut0u81cc6e 1 1 1w32xkig2u4s 5e1s7tiqwr99 1 0 443rklfhji6t9ap @b0,1 1p29pibqe2w5 1 \
7elviharyiae 1 190beb8iydms 3 1a62z21cltwj6 33 m6zhwdlrb6fa r u3z6vcgg6q6m 3k elh3hflu6lhi r 3yd2tep3mibv 9 jg4tghjagmxd 11 2yujt6nsxedn 7 6ly8su5lgzss \
10 -hjmaizmxysts 6o 18w23bj491u8 6ly8su5lgzsr @18,8 111wtbc7k8sb 6x40uex3gd5w 1 1 1w0rrdiufn6s 5e6wafcv3ubb 1 0 6dsyvk0sjxi7 r9muwt4nx020o1vlkw \
1p2thjgnl2ny 1 7elqzdl5fhlr 1 18zkjymn6j3s 2 1a6uirsumepit 23 m71qciyen523 n u4ty4y5m1hyu 2r eljbxkyhik4b n 3ych0v85m2tb 7 jgh6ngmqwmks v 2ysnwharw21z 6 \
6ly9hsfsiewr u -hjmaize4bdxy 5g 18w1n7mq80sb 6ly9hsfsiewq @18,8 10uselrm5nqm 6xd8l4ojv1n2 1 1 1vygji2biy0v 5ec0btn84cul 1 0 ooag3dxloo4a5 @po,1 \
1p3d90lsr4og 1 7elmgcwvdijb 1 18ytpogmiaec 2 1a7m3by20yuf2 23 m73ysqgieu5f n u5oq5t9mv3fy 2r ellkdsgla97n n 3ybv8huefs6s 7 jgtjs8vixirn u 2yqs2i839j2f 5 \
6lya7a8ayjh6 u -hjmakuji0n38 5a 18w16r4soy44 6lya7a8ayjh5 @18,8 10nmrbq03hux 6xmg8zmmdeqg 1 1 1vw59xx3082z 5eh4c0fm6fho 1 0 42p10ycz1tlqvir @3o,1 \
1p3wztan8wut 1 7elhxgauyp6s 1 18y2vmtk8qnk 3 1a8dok8zrb1vu 34 m7678hv8wy5a r u6jiqzq0fywf 3l elnstjvbsd7i r 3yb9gfhl795a 8 jh5wvhwpncaw 10 2yowb5oetgsw 6 \
6lyax69sod5m y -hjmaiz1cg925 6f 18w0q1fjnbid 6lyax69sod5k @18,8 10gfuqp8kdf7 6xvntzvik76c 1 1 1vttyovbfnne 5em8azrteomj 1 0 rik06yc3fgca9 @2g,1 \
1p50fqtidd6z 1 7el8vw6smv77 1 18wl7qvt1p7s 2 1a9wxk7nkcyh8 23 m7ao471zlprm n u8967cyi44ll 2r els9p922h4tu n 3ya1wt1morch 7 jhumvfevlmfm v 2yl50mc3882b 5 \
6lyceko7w9f8 u -hjmaku2c5lhv 5b 18vzrkd7cta0 6lyceko7w9f7 @18,8 1097o3hic73m 6y4vc5jfrvuv 1 1 1vrilqp69uxn 5erc8rplu8mr 1 0 g6v0ii8xqpd1noz @dg,1 \
1p63t7pbcsvl 1 7ekzuq9tahtj 1 18v3kgxqrnpv 3 1abg9ln7ln9qk 35 m7f4z44z9bij r u9ywbakgkuqi 3m elwqk6524qkr r 3y8ue4ufco5c 8 jijcnwr0flmh z 2yhe0qfc58m6 6 \
6lydxu6ceiul y -hjmaixv2fhqg 6f 18vyrvymkqqx 6lydxu6ceiuj @18,8 zundhvlycg5 6yna3xl5ijqp 1 1 1vmvqq47hr3n 5f1k0pl1ya65 1 0 ertyez5x33emd \
12s3pk9ffm4vo5eo53b4 1p774e2sgo7a 1 7ekqtx6ddax0 1 18tlxkuo9ciy 2 1aczox72a2xax 24 m7jltxgxdh92 n ubopcfex9wug 2s em17ezh08wba n 3y7mw89w7u8w 7 \
jj8282aoiikf v 2ydnblhne2yp 6 6lyfj5jiin14 u -hjmakt2hmgm3 5h 18vxqvumzcbb 6lyfj5jiin12 @18,8 zfxp1tv9k4g 6z5okcp9sa9w 1 1 1vi8oues45d4 5fbrnug4ts27 1 0 \
3zkwiegei56yo9p @4w,1 1p8ad43x3lb7 1 7ekhti9rbjjl 1 18s4bat6dxo9 3 1aej7aobfr6ui 35 m7o2nyhffru8 r udel1m5arbav 3m em5o90hib6wg r 3y6ff9yafk9e 8 \
jjwrkrk7tgmv 10 2y9wx1i8edwu 6 6lyh6bjxf81x y -hjmaiwncm1ex 6f 18vwooovxc8u 6lyh6bjxf81v @18,8 z12fwz51trx 6zo2pft74lzc 1 1 1vdlg1szk6nw 5flz66oz8ddc 1 0 \
6gz68cgv7ggok3 @eo,1 1p9djifbhe5n 1 7ek8tgit3zgu 1 18qmpgprqhvl 3 1ag2swnj464fq 35 m7sjhpfu1yzt r uf4jm600eiae 3m ema52rfwxe21 r 3y57z4wzxlho 9 \
jklgpcuv8ju3 z 2y66t4t900nt 6 6lyivh7tdkyz 10 -hjmaivnylaof 6k 18vvl78xmq4t 6lyivh7tdkyx @18,8 ym1eukgm21x 706gj7u8g5w8 1 1 1v8y0aiezm9m 5fw6jqpoebuh 1 0 \
30utaxb86pe3nd 5dwijtb562oecr1cpgjk 1pagnjun6nnl 1 7ejzts8bi7lf 1 18p544e83ycr 2 1ahmhpia9m92g 24 m7x0b0txpcb9 n ugul09b8dd7l 2s emelw2u0krdh n \
3y40jumpqerw 7 jla5m140fuij u 2y2gzt4av8un 6 6lykmkrcg2wk u -hjmaj23q0il7 5h 18vuggnwnadj 6lykmkrcg2wi @18,8 y6ue69qkcg4 70ou1ppl17ce 1 1 1v4adiq52fas \
5g6dsiwa0rfl 1 0 34lbe0t9rko89 @uk,1 1pcmolcagmre 1 7ejhvju5p81y 1 18m5yw5p87xn 2 1akq4xvhd2ei0 24 m85xwfkln32u n ukawb9jwc9dy 2t emnjhhkoii52 n \
3y1lrthw3gwl 7 jmnirig5jnq6 v 2xv28sello3q 6 6lyoalfa29cj t -hjmaky7y32bh 5i 18vs383ls4h2 6lyoalfa29ci @18,8 xrh5qtnzgvz 71778ycck3o4 1 1 1uzmjompq9j0 \
5ggkwjms9trt 1 0 12xzdsl6zl1jbkr @qw,1 1pesg58lmgru 1 7eizyu3jce23 1 18j6vsgwdswh 2 1anu4v9ixqhuw 24 m8evfndfjp69 n unrithyh161j 2t emwh0pdif48h n \
3xz73bkbs8wg 8 jo0v1utynt6c u 2xnonm2dtval 5 6lys66ha4wx6 w -hjmaiup3sd9d 5g 18vpl3jjxbf7 6lys66ha4wx5 @18,8 ww72fr0314z 727wprk16g19 1 1 1uqaam5zfyo9 \
5h0yqcbbqyhm 1 0 8jzz5w8y13pl41 @4w,1 1pgxydd5p32x 1 7eii3lwq8eur 1 18g7un35mb0d 2 1aqyhqcdl0l5u 25 m8nsx6r8aggr n ur8gshhgkngp 2u en5ei8rb5viz n \
3xwsi7myw5hv 8 jpe6gd7azq6w u 2xgc844gnvq1 5 6lyw9fl01khg v -hjmainm612x2 5h 18vmy0lzztdo 6lyw9fl01khf @18,8 w050nuk1p34 738kxus42xt4 1 1 1ugx8o9zqv7n \
5hlc17uhvrnb 1 0 1u69mkgt73ojv 1ij9ptm9bu041c3r75s 1pj37awdio83 1 7ei09v8dkr2d 1 18d8vg4nzey7 3 1au37l6dyl3ew 37 m8wqd15zc7ro r uupqaebaq6qc 3p \
eneby3627mtw r 3xue0ho6c687 9 jqrgz0wdn6cr z 2x90y10igqas 6 6lz0kazjmmwn 10 -hjmakdzoalwa 6l 18vk60ere9tt 6lz0kazjmmwm",
  "@18,8 v38lfgxjxha 7497xf9u680b 1 1 1u7jdfvqqvia 5i5ot9ato7wq 1 0 6392n3rdtnrsx9j @2g,1 1pncx6jnr805 1 7eh0qw6vnohl 1 187b39jvp3ad 3 1b0dq638wmrux 38 \
m9el2ly4nnly r v1p7q1jdo26c 3p enw6nny7j2o6 r 3xplbgswhyl2 9 jthzdx3pqa6k z 2wuhsv1umt4c 6 6lz9sg1uzfdg 10 -hjmaj25fvddg 6l 18ve7iuupqka 6lz9sg1uzfde \
@18,8 u5f0sak6qrz 759too8vx6ne 1 1 1ty4ohn8rtea 5iq12jq68otg 1 0 44rjises218ep @7c,1 1prlm557cen5 1 7eg1dvtrev3u 1 181dj4p3jfa5 2 1b6pp7tb12phw 26 \
m9wfko5fmjlw n v8pzrnjglu7m 2v eoe15q5ihyo4 n 3xkt04jug2iy 7 jw8e9tzzqk3z u 2wg364cxaagc 5 6lzjuc8sigbl u -hjmajn3zf489 5d 18v7pss111y6 6lzjuc8sigbj @18,8 \
s6n0in24pdq 77axj09wm4cr 1 1 1tf8rp14skh7 5juo17m3vtqk 1 0 nxqzxrf3085wcp @7c,1 1pvtaecwprw0 1 7ef26u6sdt6g 1 17vg74q51lji 2 1bd354qeho1q6 27 mae9uwjvhgxn \
n vfs2u5eb4rsj 2w eovvfyjycvzv n 3xg12ibu8m0b 7 jyypmsvmegsy u 2w1szqf21jdn 5 6lzupk9l3vv3 t -hjmak8umc184 5d 18v0p3ufv7vi 6lzupk9l3vv2 @18,8 q2vuxh2utlf \
79bwifpp4pz6 1 1 1sw9eqin7trv 5kz8xvk4zo0b 1 0 1d6culqeiioshff @18,1 1q45lqw2p1la 1 7ed4ambiifrk 1 17jm7qe96j4d 2 1bpyhcj2rx75g 28 mbdxr42nou6e n \
vu07wtp7xq2u 2y epvjc62qk98m n 3x6ich0atkhd 7 k4f1rd9khbsq t 2v9ls0hkin23 5 6m0iugebkdzk t -hjmaj1ws5n3n 5e 18ul3sajy8ms 6m0iugebkdzj @18,8 nstxmhirb1f \
7bcqoiqg3sry 1 1 1sd6hxquayur 5m3rt7bszegx 1 0 j4mpwc7rwr7m5 @4w,1 1qkiaxrm31ki 1 7e9ahd6ntsvq 1 16w0zrdoy6sz 2 1cg7d5xplj6xd 2a mdd6rvfxcj3n o \
wmws7m5y8lpc 32 eruscxg07y5v o 3wnlgn4vtk5d 7 kfajf2beqbm2 t 2tqmf5ins73q 5 6m24gaz9czdg u -hjmaj0qrjwig 5j 18tjvhhytxdf 6m24gaz9czdf @18,8 igcxr8o3cig \
7fe0qsvzzlka 1 1 1raplgajcc7o 5ocnifzmehnw 1 0 fcca9ac5brggr @2g,1 1r0fg6ssc9ti 1 7e5jajebblw4 1 168jh0bd0hc4 2 1d759asbci9o3 2d mfcbwra9zlev o \
xgftf2ds7idx 36 ettxhtacv0h3 o 3w4unaa2xf5x 8 kq4fvii9pkl4 s 2s9gg08qn832 5 6m41zw1o86rv v -hjmaj2zxbgla 5q 18sawetog7bq 6m41zw1o86rt @18,8 @4,4 \
1p4g98i9tfyc 5str922mfrwa 1 0 4ykc9aqjdvxpx @15k,1 1rv0pt2575b7 1 7dy8pjtk89nb 1 14xvorsuh3zq 3 1er7u4yoo16k9 3r mja9p9ult71f r z5h5pivut8au 4c \
exrvabuoom3n r 3v3v4efsimqi 8 lbnep2wvnevs u 2pg8l07hd4ej 5 6m8umiqumfwt y -hjmaj49540qc 6k 18p74g973rhc 6m8umiqumfwr @18,c 1mw8qgxvralg 5xa0cnb5p8c7 1 0 \
4ehp0n12wa31e1 @h4,1 1so0jb0ah2s1 1 7dr8e0azir42 1 13nn48d02emd 3 1geeank3pymvs 40 mn7pn3jjn8w1 r 10xcgur8448l6 4o f1pb85jminy9 r 3u3jj49fd7w7 8 \
lwzs96mxkt5d s 2mtc0pk6rbm5 5 6mesiysmsuzo x -hjmai2jndqe6 6q 18lcclltfxi7 6mesiysmsuzn @18,c 1i8vqi6isql6 6642s75ixvlp 1 0 ffd5olfp00qb95 @18,1 \
1t1xtncyndk1 1 7dnu0u6to8bb 1 130olbe0h2kw 3 1h989ju3nz0g1 45 mp68iwo2r2jf r 11uf64v1v0ftn 4t f3nu3yo5mhln r 3tlmm6mosa6j 8 m7lfsfiozfvs r 2lk2t1515yhg 4 \
6mi5rznjdodp x -hjmajax8i1wx 6l 18j5jtqp2jlf 6mi5rznjdodn @18,c 1d9uhifvbt9q 6ev2nhc95d2i 1 0 2b02p86wv5g5bjv @m0,1 1t8rgpuz2qrb 1 7dm5s1ux9ssp 1 \
12p8rza872up 3 1hoyyk00zw0m2 47 mq5g4qtevgwo r 12b9b53o85262 4v f4n1psthqvyw r 3tcqd0d4b36s 7 mcvmawhqursu q 2kxyz8x92nte 4 6mjxscsh3vto v -hjmaj6v41dro \
6h 18hzwto40w3n 6mjxscsh3vtn @18,c 1amppapbv72n 6j7he0sa859s 1 0 avtx5uyzeqe9pn @2g,1 1tfhtq8yjjr8 1 7dki5nt3p283 1 12dtxhwgjjey 3 1i4xo6kcw7fh5 4a \
mr4mho2y7xam r 12saumm3gfumx 4z f5m82q313ccu r 3t3vkggrpyol 7 mi5d4t3tzzmp q 2kc7bfykevpv 4 6mlrzhej2rld v -hjmah9ilx5cy 6i 18gstjqav0mf 6mlrzhej2rlc \
@18,c 199g3txl2kgl 6ldfbxdbv6tm 1 0 d0bx0xiomkdmq3 @7c,1 1tm4y9orfatv 1 7div5jb7b4zo 1 122g1qp3fk8t 3 1il4klrzmbh9v 4b ms3rlnt3heif r 139jyrd0w7uxy 51 \
f6ld6pt6ctkn r 3sv286r7vuam 8 mneo4kafqwn3 p 2jqrkhwj1rnv 4 6mnobpw1lsyu w -hjmaj1aa8ur7 6o 18fkaywiynpl 6mnobpw1lsys @18,c 17uwgk3a7088 6nj74h5vhfg2 1 0 \
1a34fdhlxg6cn je1us4ppt2fu2pc2jnk 1tpfba5x9n9s 1 7di1vsrqau8r 1 11wrgyntrzov 2 1itb56anty5ch 2y mslbog0upegx n 13i9ev0o0kngy 3v f72x9i0xktj5 n \
3sqo3n5smhx4 7 mq15n6f5ntut l 2jg63180f3ot 3 6mona625pozo s -hjmaj13n4j4b 5g 18exise7g9by 6mona625pozn @18,c 16ey1uuu6ytc 6posv8leoybh 1 0 10wn1c9tu336db \
@b0,1 1tsovr5iurse 1 7dh8rkvz0j1t 1 11r34tq240xn 3 1j1jttrhdep4q 4e mt2vfyu416c1 r 13r0thxl9e6ar 54 f7kh10u6wle9 r 3smac1rwog58 7 msnj54r5448g o \
2j5nhhfe4i2t 3 6mpmracx3ena v -hjmalmz2a9gp 6e 18eae4xouysu 6mpmracx3en9 @18,c 15oe4jh5qi70 6qrji1k1i8z1 1 0 copeajfox8hj7uf @18,1 1tubd9crvx5h 1 \
7dgu9k17kenr 1 11o9256hhucd 3 1j5oypvfkqcbw 4f mtbn71d2u954 r 13vf9ac3msqzh 55 f7t8s3d5po7c r 3sk3l7mzo9xm 8 mtyoe1ent259 o 2j0f9aq8czvx 4 6mq4ooqgsp8z x \
-hjmaizgl7o2e 6p 18dyp8hqm8zj 6mq4ooqgsp8y @18,c 14xfdd3abrqa 6ru8npclho24 1 0 gdq64hvs29u01 @uk,1 1tvxnqb6ehvo 1 7dgfswcvbmix 1 11lf1kbzcwdh 3 \
1j9un0j70crf7 4g mtkevga0oc38 r 13zu73h2laxx8 56 f820gia3jr5g r 3shwxk1t8lvr 8 mv9smd7eox46 o 2iv7qpgvfr4z 3 6mqmqprhh9b8 x -hjmaiyq6k61y 6j 18dmx8izxts8 \
6mqmqprhh9b7 @18,c 14js65l5fcme 6sdkoqldmrz0 1 0 5nl1fery55j98f @8k,1 1txjr57dhrtu 1 7dg1dm73o9ns 1 11il360335e9 3 1je0up9zetey0 4g mtt6gymmvzdc r \
1449mwlbv1nc0 56 f8as20mprefk r 3sfqd51xjfsn 8 mwkvu8l7op2k o 2iq0xk2tgqhc 4 6mr4xankxb4l w -hjmaixbhpm96 6p 18db26sprncc 6mr4xankxb4j @18,c 1460xtyxtte8 \
6swwcn9na07h 1 0 7s2pah8lhvmlzr @18,1 1tz5niu06ot4 1 7dfmzphn8jdh 1 11fr6y6zx85p 3 1ji7lvroanmsp 4i mu1xzk61xxt0 r 148pktbjqq0ng 58 f8jjkm64tcv8 r \
3sdjvyipul6g 8 mxvy1kewtwjk o 2ikutpv2xgwn 3 6mrn8ei3dqci x -hjmaiv6fmfx5 6j 18cz43tyv87k 6mrn8ei3dqch @18,c 13s5k4w772v5 6tg7nh9b3tsb 1 0 jsq1ipegos2y9 \
@16s,1 1u0rcvzpzg7t 1 7df8n6677wwp 1 11cxcwwn0rly 3 1jmewnph8ycrd 4i muapf8o9kuv1 r 14d60xbp82bje 58 f8sb0aocg9x9 r 3sbdi0bbxhgz 8 mz6z89i0dkvm o \
2ifpf25zvwp6 4 6ms5o0er6iu1 w -hjmaisgulyid 6q 18cn305kqz3u 6ms5o0er6iu0 @18,c 13e5wlqqkrm8 6tzilafwsxua 1 0 r3c7x2ejdx3bf @18,1 1u2cv7uv231d 1 \
7deuc0ky3sh6 1 11a3l500ielw 3 1jqmr0jf0mhy2 4j mujgrr1sx8wt r 14hmz7ram6q7e 59 f912ct1vsnz1 r 3s977ci7zv5a 8 n0hzeg47ezhe o 2iakpfju2kil 3 6mso81m05si3 w \
-hjmafztmi77t 6k 18cayxiacwvd 6mso81m05si2 @18,c 1301uk4v8hgs 6uit64on5dcf 1 0 2bawp8vbfzapfy3 @7c,1 1u35jvom7amy 1 7den6x9eknkv 1 118opvcmokaw 2 \
1jsqvwr1n4tx7 31 munufitrm1ey n 14jvnkkgw4xba 3z f95g0ktuhgh6 n 3s8432n3wceh 7 n15h383kjmw6 k 2i80m11kodx8 3 6msxjv1nemk4 s -hjmalcgv8sb4 5h 18c4voq0snwd \
6msxjv1nemk2 @21c,8 @4,4 12lt93e2qqfz 6v23e1uc3jyp 1 0 pf29bc67axnb3h @180,1 1u3y6p5hys17 1 7deg276dura5 1 1179vby4sm9x 2 1juv5hrjep477 31 mus81zp0mu2g o \
14m4g90uf6s3y 41 f99tn1p3i94o o 3s70zqv60481 7 n1syj9mv3yy9 l 2i5gosevnsys 4 6mt6wo3y1204 t -hjmakfox66rt 5s 18byrrwrne69 6mt6wo3y1203 @2g,c 12en7h7tdj9g \
6vbqd6lbxcmb 1 0 2pqa5tthb652jn3 @po,1 1u4qrstejl17 1 7de8xt7o9s4o 1 115v1aw4hshv 3 1jwzk3vkjt0ij 4k muwlnu3z8h2v r 14oddm4at47mv 5a f9e78w423w53 r \
3s5xx733fchz 8 n2gfpzqzleb1 n 2i2wxrbxllmg 3 6mtgalv0jixy w -hjmakqhexldc 6l 18bsn3rc9jkg 6mtgalv0jixw @18,c 127fz1xy0bke 6vld93rgve0j 1 0 118oy9c4k70q72d \
@vs,1 1u5jb63n5fr0 1 7de1trj0fbn2 1 114g7tdj4bln 2 1jz43prxng89m 32 mv0z8yckipbn o 14qmfmfm2ztde 42 f9iku0cne4dv o 3s4uvg7b32wu 7 n33wnh533ali l \
2i0dcww6nree 3 6mtppneu7yp3 t -hjmal487p8xk 5n 18bmhoud3j1o 6mtppneu7yp1 @18,c 1207j4vn9vi7 6vv01tl040bc 1 0 2jk13bqjo34l4kf @fw,1 1u6bst3z2vra 1 \
7dduq241ovk5 1 1131evdvl3w3 3 1k18sbyinoeuw 4k mv5ctcf8kk31 s 14svmagitfv8p 5c f9myeefbfz59 s 3s3rui6ukayo 8 n3rdbpdeos17 p 2hxty8jfqdgz 4 6mtz5sns9bg7 x \
-hjmalld6uu0r 6w 18bgbj7xe3ey 6mtz5sns9bg6 @18,c 11sxv0p45wza 6w4mrca619ke 1 0 p2thfsloedjjmhb @9s,1 1u748oc1o7ui 1 7ddnmpcx6tsh 1 111mmjsice09 3 \
1k3dluk2jcb9z 4k mv9qcrecrzrg r 14v4xi2g7t3zd 5b f9rbxtefneto r 3s2ouf8hda2n 8 n4etqveoc81g n 2hvapowsj8q5 3 6mu8mzmufc0l w -hjmajfxynk9h 6l 18ba4o64pjzc \
6mu8mzmufc0k @18,c 11lmxzeppbxf 6we9do36911z 1 0 23kdo7p9epzbk9 @23s,1 1u7ifxv1bp4v 1 7ddk35ryxhmu 1 110x8mqw967u 3 1k4g2fma4mmo7 4l mvbx42m9ny87 r \
14w9mssg6bwbb 5b f9tip4mcjdaf r 3s25cpo50t4k 8 n4qjv2v1krwl n 2hu15pljnf5s 3 6muddz0ag490 w -hjmah1oknzdd 6l 18b70za0i12e 6muddz0ag48y @18,c 11earac36ho0 \
6wnvwt87l2nr 1 0 dhw68gtxbwh3f9 @3o,1 1u7wmv42zw0q 1 7ddgjog8g48s 1 1107uosxwron 3 1k5ikit90btf0 4l mve3vp7m5u30 r 14xedj0aksx2n 5c f9vpgr7p1958 r \
3s1lv2vicd0l 8 n529wjygrof1 o 2hsrnb1ynhfw 3 6mui5bzihbm5 x -hjmak5hxxcv2 6l 18b3x1astpx3 6mui5bzihbm4 @18,c 11am6kulh2if 6wsp56valchd 1 0 5e40st98kc5m8mf \
@9s,1 1u8at9nvkmpa 1 7ddd0azi253e 1 10zih1h6pi6y 2 1k6l3mqglwy69 32 mvgamng3vs2o n 14yj56av70tp4 40 f9xw7pg6r74w n 3s12drord8gs 6 n5dzw452zeli k \
2hri6e10fm0h 3 6mumwv39pmu4 q -hjmahuepxuv9 5d 18b0sz4cdqvc 6mumwv39pmu3 @18,c 116xa638ulk0 6wxicrxg366q 1 0 gan2aa7kdy0ot9 @n8,1 1u8ozabfxq42 1 \
7dd9h06o23gi 1 10yt3g6sescc 3 1k7no4gq0v29l 4l mvihdnxvg2z5 r 14zny4i6qcc9q 5c fa02ypxybi1d r 3s0iwliqk2gv 7 n5ppt5ee8e0n n 2hq8r0tf0e5v 4 6muropv87vkc v \
-hjmai97t2y7y 6n 18axop4621fy 6muropv87vka @b0,c 11381yimdz4p 6x2bjkfopes6 1 0 lll6cav3phnoz9 @2g,1 1u934vjjudpx 1 7dd5xsfl64gy 1 10y3pzpcfscl 3 \
1k8q9vv3necq7 4m mvko4i3rm67x s 150ss98iezza7 5e fa29pk3uhla5 s 3rzzfmhtmni7 8 n61fnurkkrua o 2hozd6l6ohwb 4 6muwguicoodx x -hjmairhwcogm 6x 18auk8gq3q55 \
6muwguicoodw @2g,c 10zihujl0tjo 6x74pkf116ou 1 0 g4u0773esuxvz5 @7c,1 1u9ha172y0kh 1 7dd2enrm0pjd 1 10xecoat8i3p 3 1k9swwkmch9as 4m mvmuv52rbhhe r \
151xnk3yn6scn 5d fa4gg72u6wjm r 3rzfyutkyzb4 8 n6d5g8w5rcr9 o 2hnq0v739btv 3 6mv198tpv76b x -hjmaj3sv4ozw 6l 18arflai3fov 6mv198tpv769 @18,c 10vslqj8crjp \
6xbxurwhlvu8 1 0 3g4gaq8rp2mcjx @3o,1 1u9ver6y11ur 1 7dcyvm7kztll 1 10wozi5ivlfx 3 1kavl6dro6q0u 4m mvp1lkb1sfa4 r 1532k0wg25c0g 5d fa6n6mb4nucc r \
3rywiamstaxx 8 n6ov6c6d1mv6 n 2hmgq2ix5jjj 3 6mv61woremq2 x -hjmaj4417stp 6l 18aoarog5xwu 6mv61woremq0 @18,c 10s2disvfouy 6xgqz6x2x5s2 1 0 62qoeqjw1d2zv \
9p0xe2cuwj7x1co19ts 1ua9j1qsyiac 1 7dcvcnpnt97n 1 10vzmgwii6yk 3 1kbyapwh27hrp 4m mvr8bswrbfsp r 1547ho90713wv 5d fa8twuwu6uux r 3ryd1xng9lq1 8 \
n70ku3n9iau6 o 2hl7gslqttz7 4 6mvauubdszpl x -hjmaj4q5jsju 6t 18al5rhd5ars 6mvauubdszpk @18,c 10obt3lzivp0 6xlk2thtexs1 1 0 bhtvl7gti22jnx @4w,1 \
1uanmwuwgteu 1 7dcrts9uvlgu 1 10va9kk49gjt 3 1kd11j6euxq14 4m mvtf1uupkwhr r 155cgi79d0jcn 5d fab0mwusgbjz r 3rxtlrvpzlqa 8 n7cafj9vfag8 n 2hjy91czkx8g 3 \
6mvfo1ovv25t w -hjmaj5bko5r2 6m 18ai0kpo89m1 6mvfo1ovv25s @18,c 10kkwd66t20h 6xqd5nnphex7 1 0 egeny6qucbd7nx @18,1 1ub1qcjmdav1 1 7dcoazw5blkj 1 \
10ukwt4f5fe3 3 1ke3tm9ngmiwi 4n mvvlrq4imn88 r 156hgit8prl0e 5e fad7cs4li2ag r 3rxa5tblmi2d 8 n7nzyn0jo1dp n 2hip2sq5doqi 4 6mvkhisqbhgj w -hjmaj5tb3neu \
6t 18aev7dopv4y 6mvkhisqbhgh @18,c 10gtn7n739b9 6xv67pfrh282 1 0 gwou4ypt9rv049 @18,1 1ubftctigtvv 1 7dcksakgrzm6 1 10tvk6l7d22k 3 1kf6mz8pxw3n6 4n \
mvxsheqq2i5k r 157mhq5h11nqo 5e fafe2gqsxx7s r 3rwqq1yuj6mf 7 n7zpfesvnecl n 2hhfy2mtaf1h 3 6mvpb9mkwlhl u -hjmaj6emk61e 6h 18abpnhlcmk8 6mvpb9mkwlhk \
@18,c 10d21j4sgjo7 6xzz8yuzompy 1 0 3yyrsb282ypd0f @qw,1 1ubmunkattgr 1 7dcj0zgfghq4 1 10tiw02o1lxg 3 1kfq20hlsqvq3 4n mvyvtxi84073 r 15870n563n82h 5e \
fagheziazf9b r 3rwh0b84kapf 8 n85k54k99tdh n 2hgte98bbu5n 4 6mvrq6t3moz3 x -hjmagf45w60f 6t 18aa4ub7prz6 6mvrq6t3moz2 @18,c 109a37orwgq1 6y4s9fyed5kr 1 0 \
hh4z5fgu6ba4jz @dg,1 1ubtvxp3h1ae 1 7dch9oar53n6 1 10t67oyazz48 3 1kg9hm62mwvh2 4m mvzz6wpple16 r 158rk4ae5rboh 5e fahkrypsgt3e r 3rw7aht9jbti 8 \
n8betuklmmbt n 2hg6uv0k00m7 3 6mvu5a62501p w -hjmaj78zj1p0 6m 18a8jx1lnmz2 6mvu5a62501o @18,c 107dza46f6f7 6y76rdvzg4lx 1 0 c0zrc0whbvqaeb @8k,1 \
1uc0x2d0jf5v 1 7dcfieb5scjy 1 10stjhz8a80c 3 1kgsxevejuz1r 4n mw12jl6nxf9m r 159c3revniinb 5f faio4n6qsubu r 3rvxksfu19kn 7 n8h9i6yano0r n 2hfkbtlzoqiv 3 \
6mvwke2lg5ac v -hjmaj7isekoy 6i 18a6yzdc66t1 6mvwke2lg5ab @18,c 105hs5axw96e 6y9l94qzpy6n 1 0 6cpfybibfc570f @2g,1 1uc7y4st1g1j 1 7dcdr4oh1mcr 1 \
10sgv9b4n161 3 1khcdnkhqjd0a 4n mw25wh26l0oa r 159wntzvxstvz 5e fajrhj29gfqi r 3rvnv2mltjvm 7 n8n45qxyn4tf n 2hext6l42lm3 3 6mvyzm9xg2o8 v -hjmalzpk8h8z \
6h 18a5dyu1dko8 6mvyzm9xg2o7 @18,c 103lhsqptfyb 6ybzqojjp9la 1 0 t3u4pluqprokfpr @c8,1 1ucez05t0ew0 1 7dcbzwmdb3kq 1 10s477p1p573 3 1khvtytybbeh4 4n \
mw398t5u2mgw s 15ah7xuj42sau 5g fakutv5wy1j4 s 3rve5j31u3j4 8 n8syt4m7zyy3 o 2hebavknx4at 3 6mw1et5gr0x5 x -hjmaj8i7x93l 6q 18a3sz44ct8x 6mw1et5gr0x4 \
@18,c 101p47x0yrhc 6yee819rwm9p 1 0 c4ijsffvc5pis1 @og,1 1uclztalnkro 1 7dca8ox7ijjs 1 10rrj4e9qtyx 3 1kifaq37s40qe 4n mw4clcmzpt9o r 15b1sh5pek3xr 5e \
faly6en2l8bw r 3rv4fz3xlz9z 7 n8ytfpwtmjnk n 2hdosyx74juh 4 6mw3u4bgs0y3 u -hjmaj8whjv35 6o 18a27wjdivl5 6mw3u4bgs0y1 @18,c zzsneb9cszl 6ygsp6xsuftf 1 0 \
1skrg8y35ad229l @2g,1 1uct0il575uo 1 7dc8hhzigejh 1 10rev2bkf9gv 3 1kiyrsvptr109 4n mw5fxug9lxyz r 15bmdb7p6n8wu 5e fan1iwgchd17 r 3ruuqgxjqyj0 8 \
n94o1q5uy1xs n 2hd2bfu5nk2f 4 6mw69hwioxxx x -hjmaj9d3zo6a 6t 18a0msbuzyvq 6mw69hwioxxw @18,c zxw3beo704w 6yj765jr11zk 1 0 8nawee1qodp891 @4w,1 \
1ud0141i2mhd 1 7dc6qbt9ubs2 1 10r271gwtbfl 3 1kji977ruiqws 4n mw6jaalq13ab r 15c6yg0tsvd6y 5f fao4vclswicj r 3rul10jv7qt4 8 n9ain5d19cly n 2hcfuab8pmhv 3 \
6mw8oxwkxp3t w -hjmaj9wxz4xa 6m 189z1mhlmyo7 6mw8oxwkxp3r @18,c zvzfyodtw5c 6yllmx3qyop4 1 0 11c12wxsjrqdvr9 @b0,1 1ud71lnpm7xu 1 7dc4z6ehnqzs 1 \
10qpj1ubyjy0 2 1kk1qx3m8ccuy 34 mw7mmp395t4q n 15crjvlbf80eu 43 fap87r3c186y n 3rubblywh7iv 7 n9gd7zi6t1y3 j 2hbtdic4zlt7 3 6mwb4gbkow0p s -hjmajaiz29p1 \
5j 189xgf0n4d2h 6mwb4gbkow0n @18,c zu2pbldpc4t 6yo03hlx5g10 1 0 28rlsxczsvkwcq9 @3o,1 1ude1zfs30hb 1 7dc381r65wjz 1 10qcv3fwvbrx 2 1kkl8yjecas78 34 \
mw8pz1wl2pfy o 15dc5lxb0o5dl 45 faqbk3wny4i6 o 3ru1m96pigmo 7 n9m7s8lar95l k 2hb6x3wins9o 3 6mwdk15dvsus t -hjmajb4bhbsu 5o 189vv5x1yaqz 6mwdk15dvsur \
@18,c zs5vdmiaqkf 6yqejv2e3c86 1 0 8o1bbli2chgxft @c8,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .ordinaryEdge ((StaircaseData.B12K6.ordinaryEdge.cells.drop 300).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block003
