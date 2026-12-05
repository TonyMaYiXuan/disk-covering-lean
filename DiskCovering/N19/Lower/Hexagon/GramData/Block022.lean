module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block022
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7131, String.intercalate " " [
  "g 18d 18g 7v 8w 5n b4 5v 5k kx m8 2v 5k 3l 1 1 gjdgxs 1 l89f4v 0 1 1 5yc1s 3 @9,3 5igc7 44ud8g 2 4tb9il @c,4 6 e2k3 3b2ozk @6,3 4 432h1 @f,1 1 32spl \
1njchs 1 sx0r 0 1 nli4b @r,2 fap5r 89oqgw 1 uleax @6,1 7 by1d 117lb4 4 1apmsr @9,2 2lf21d @9,1 4 @u,2 1 1 0 @3,6 4 1 gjdgxu @9,5 89oqgx 1 1 5ighna 1 5 \
@c,2 5 @9,2 9 @9,2 4h @9,2 5ighjr @6,2 2d @6,2 d @f,2 d @6,2 4 @u,3 2r88tn 1 2 @10,5 @19,7 @1r,7 1 @1r,7 @3,11 7 1 gjdgxw 5 @c,7 89oqgy 1 3 @c,1 1 1 \
44ud8h 1 7 @6,2 f 0 1 j @f,2 2x 0 1 89oq9r 0 1 1p 0 1 9 @l,2 9 @f,2 b @o,2 2 @9,2 3 @9,2 @10,3 @16,3 3 @1f,5 @23,a @1o,3 @39,14 @3,6 3 @4o,7 @5c,2 7 @9,2 \
p 0 1 6jp8m 6x85f 1 r1tj dugau 1 j @5l,2 7 0 1 4 0 @6x,4 @66,7 @63,9 @60,14 3kdxkx @9w,1 -2g0wt5 @9d,1 nstcb @9i,1 1emwj9 @4,1 tiwll 0 iows1 0 -74325 0 q \
9 nstcb 129aleo i -arfrx7yn iw58ckqo r 20h93494ukmv 4e6hd613rfuo 10 -yhtutzhn ajmra02nfgg 19 abea58ws7iwatgbpcnhttv9kmwvbqn \
3kkhjirjenn0wx2bo6f4d5c4yb1l2cqo j keh6mjf0jtsx1 2m48kq4r65m68 s 5ivuup9wkzq2j76dv lvzupkib6c7ujpfk 11 -b0hjsodglbvok9x 4dlkjii28gudb534 1a \
-d8d50fzmksajunht87kvd2q4ff824gh1ck91 hshg877qyr9x8kpwxsnc15ux4oi8g3a8d6i8 t 3rcbddb4kyix4k8s8lgybsv 18liy8vyyplxi1s5vl05t1cg 12 -385dqx826o09aiaxvyic95f \
8x3sg6e6xx6p7k16befk7gw 1b 1hvnwwa8o52b3eb0wz1jsfdeh1fk70n1w1dealvmhug 3mhwsl49t1anfdvi7j1ru2ppshghlclsx9vifo4dpz1 1k -zreppj3bta6evt8dmo \
2eak7k54i27qgb1odvh 13 -1uvki30r2oubtphw3inneiblq0q2lxb8voh5 6u9dt9rbzrolm7scjqw3l6h1eh0jpnzxs089 1c \
5f7xfuj3hlaaqgcwbfj8bbb1olorqtt24flzmb4uiymkbz94gu58fugw 8w9a86mkc60xvy6x3x9d8ospr98s29zfqmnoe6509wt1dgunhmkxg0z9 1l 4dhunjj8mfqzuh31nweuot26t4k06h2pybk \
2a34lr93zx877elg6kyp725ogto6kjzz9c2r 23 -5ar6v28p1zrw71hc9y77ih5fzny2o7uk9i4g @9,1 1d m34wie5pbvxanr14r1zt2eiydf0apgoe0gzzs6mnwyc9jzsnz4vqnu29xbkvfi0wnpm \
csloylb71zpxxhreywgzrnzk7ap983yna6pvod2yb6n1hwrsg6qdx27g8aof0jzhmij5 1m -2s095zusef1h42mtwp5al17yahi9kdyx0ttau6preyop386 \
e60l52pbbvctwn23r6x0je2vmjupde66lobu79z5h6foh4t 24 -2q7fpze7lx2bdppbjev93plslhwntnynnjp6zkpt5gywzcz 0 1n \
89lxygqkidlm2qybe7xjjof2toot8pfrwjs4k2kfb4zyqo9i281lp1jvvtb8m9sslslcx8gep97gu1a47zyeqrgelnfjblelgptz40 \
oal16dby9bmh5y4yv1rtbma781x74kmkp7ny8uiehpov188t04mfskjq7nh5txxmv6i4olprmfbobg4091mqsgch0wuht5mhxyn5v1 1w \
-gs2lg6h74kohsxcbfrr1rg7cyul9ehdp17n82hsnnyoa9lm2no4ovvep0a05drsaw1ekybcia2j2nup5p8mh601x1pdh2ckjqb4vls 0 25 \
-3vv66vcoy7lb1k3c05wi3aldkqc20vm90mzvilxhm21kw0c48skhg3yp0zkuslbsjl66s5z5r9nj5068s9d4n19ysj4ev6rhx81s 0 1x \
-1382gr7qw7cz8jq79dectreoma56ca6pyditizbs2kmlbmn14n2i18l27ldp8kwjv80t2uonr26jkm05on8iv1wzvhaduk6e16vhct9vryqos30 \
179jdwn5iv3s88co41twfkj7e7cojo4j0hf78kl75n51wodv8vsnr612jys0bfvq76ppso2b0g8q9l9tvwx92dazy0mluhd1a4pgb4jcoalejmv 26 \
195zq6wsp3fxoh62t7uhztmthlimv14n54wexls9jsfnkfd05j9fh4ddynm3svez36o0xehod2eavmm89a1g668ezfsa0tkdv7ylo4udphj53i0 0 27 \
-ezkx6nq0dss1e1m7kj1r7tephl4lq25af14ej3xhftkhhebgn653hvyyy1xxv775zwo3yr7x6wn1k9mlwczanaijra6i3dtztlk31inbq5i4qlczyvum8 \
oo6oha1oxmvwao1hg2tkn837g52gispv4i64563sg9d1quwh5cts5d6m1usk3m08dvimei2u8wk57nrxb6xnj3xski4o5p9bz7vrbjhgte6rlxm7u8khv 171gf3 ilsnk 5al6kdbff5z \
hkpxgo4f1reo @18,1 j7sk8tgm97wtdw5k2rk @y,1 2bnuzv96rygb6r7hvaqiddusbe6qqzhlv1qm8 @u,1 4elr8ibz22p10ufk4nqq0q6rodujyf30winbd1xs8uif8lc0 @q,1 \
brd3ge2wmg549w3jb1lw0n2x9jo6ujfxzk7h4j3j8jysu1347s2z4paokpqr1assrj85j2pst42vvfmi5spybes1q013n7xcuct7aww @j,1 \
54koinr6pszdp1gbp62rr941fr6qbqqg3d6he0j0rm341y9m6wt8e8jozjzabao8z31mv2kxox6pyc2l5zkkqoe3zdwke9864i323njchh6twttg5c @f,1 \
1tqotkrgaxy8rdgrvo2ra294nzmrjdy32hcv6zzqth89ltd3ar4nv7i9rcuw6sv4mrmxha1b9sey0rj39urq5uloct8wfwomdiwqn558f3m4htfm01xv910w74 \
krbao5kg5scnx7pbvdsay882tffji5msuv3bj2bmk4vs7nob4kljdh2xuc0h6yl0jg7gykoxk8nl7mcg66xv2mnrn5e2t0plj5krd4uct0w439ro4tcsen6y8riv \
1av05nsumflkw21hby4xbdprjn55u5g309kk46ie7q4cpcpc33pdkai3c8atf7zfykvnzg8cbmcoonbxach1x903i0yj8rh9dnijvp1sy2h4h7s2z30irvgpemtpfqxhc @e7,2 0 1 -33yddn @dc,1 \
-1gqkcb @33,1 6x57 evu4g add0b @4,1 5v 5k 0 1 -ek73nj @6,1 -cegfv @3h,1 1ljfl ilsnk 5mrdkh @6,1 1inwp 1ivb4 1psp 270g 0 1 ycp uv4 c5i9 dpts 1yj76v @c,1 \
-21tiy3 22f6m8 -ej7pur @4,1 -9ve9nptyzah fcbocvl9ve1 bqsmceh9gqo 0 1lludeohixfpnln4z 1rflwx0h1ep5s9fgg 4stj481gksb4ysxex 8t61kl2d71hsxb5a8 \
7xztm3yht7xmi03h 6cczowg3qo46fccg 2y87xbuy859ads0f9 6efdhmpy3pqumekjw m8aq1r @16,3 kx m8 7v 8w @1o,2 5n b4 @8,2 @c,2 2v 0 3l 2 jtik7z @et,2 @f8,3 3hutp \
@22,1 2 f2nkbl @9,4 6 4djd @fh,2 @f,3 cw89v @c,2 4np45 @1o,1 1 1zwf5 @c,2 fhrn bwo3k 1 c41g5 @fe,2 o831l @fn,2 yo0d @x,1 4 18r307 @9,2 2hfy7j @fn,f \
gjdgxt 1 2 0 @b8,4 8 0 1 2 1i4hwj 1 3l @f,2 gjdgp8 0 1 6 @9,2 o @9,2 c @x,3 2d1x9z 1 5 @9,2 4 @x,5 2 @3,b @bz,18 a 1 gjdgxv @fe,8 @1o,5 3 0 1 5 0 1 9 0 1 \
j 0 1 1c 0 1 9k 0 1 gjdgf4 @i,3 pvw1h 1 13 @13,1 1 l 0 1 d @r,5 6 @10,5 @3c,6 @3f,1n @66,4 @9,3 @36,6 c 0 1 6 @5r,2 30hnit @i,2 189fr2 @66,2 @f,3 3 @c,2 \
1 @9,2 @69,1w @3,3 tvebin @9h,1 -gtzk9 @9p,1 gzu7 5yc1s pxwwf @9q,1 ck7pd 0 hswij @a,1 -20y7b @6,1 q 9 nlrxq wcwhj1 i -18o5v2quv 27wavq3cw r 1rsxwlxhv1vl \
3psc7dt91dog 10 2czhu6i15 1uw63owmiou8 19 4cl689h0t55hmh03w930dxb7y8kzbw79 1cljnwyqbexevcj3zibjcqoz0rk6vha48w j 1qjjxrrpabv4p 7o40r2xgrj40 s \
upc3axdngn574j73t 3yp6hrt7whnv3m680 11 -riqs7nhewujqqt 16t5jqcd65arbvuo 1a -dmfx85bym4t8n0h4lxapllt4g2rw1q6gyx8z insk5pfo1sbr754he6r3vq75xqcow9jb8ikg t \
10elvrmew4hwhcpgkp4m346j cl3p403xovlukw10kcnau7mg 12 -exgqadfmclyhc590i1o4ruf 1kmyn00hply8bm04kjkwuryb 1b 6piyaoj7mt81ycph1pdvilw4aaqtkyhmubnjnev9xppar \
kknodxmmhqucj8atexeqem22mj0bxn4agkgrycxdwcl0m 1k -dm3dkjop7n3gigkq1vk0 xtntk3hddoxw8lr76hgv 13 -o3mdqwvey22k2lqvkn5454wxcm4bv352agbg8 \
1jurulay8l7fasbdcrmesl1h5l9ev08lejmlcp 1c 6q13xr90ow4bx71vgk6aismf2zxynf1cy4frvf4twm5cgx8b44fy1ab0qo0 \
a57iyatz18bmpkz25mjhbobz2ucyw5ng9barpf503u0pk5ojg7letj3hmsp 1l 4qznrzchuss79q48q1um3oprbaqcrryv1nda8 @6,1 23 -18utcqr8e2nb4wb8mzx89gxy02ozqtu99r5vy8 0 1d \
15j4l0jq7p8vdjpgpoahuke0inczlyl2kh1krdbhr6z17ggxrj1f7q2nnb0trxnm00607 9uuumdvr3crj1phs5l4h9nccrghqelybgw181tnut1la8x81hgynckcr5c9jt5f74ez2c 1m \
-2o76bqoqyqzvw6zgma7fri89gr5tmre186rqihaw5qd0vbw dkfzosbd6q2emisg9k0a4ntat3menq98rvd7qsrt4af54fl 24 -3tkzcb4ve779iqpmyp1hap4rq61msn93xcj2bkqve2ztkwa 0 1n \
h352795nyntp4nlzlxpabnage7zouaj8ab2o1kloyrlxafmayc9ar8y3iy4mkrej29236x8lruzbq44tm5jze9yskfqyyzyo9fvhnuubk \
1a1gqc8oruzjmm3zdtdar5zthmd1hqo3kofeyn1o3yh9gte9avb7lt13oi6bd9w3v4p9l2rkuuiiyd97lgr6do5vhlv5umqk7svdljhwc5 1w \
-wxfeh3azxn49iye4cuaxwzi8mgno0ejlt6z61akvqa3r1avf77zvicnjcpsmkkk9m769wtnprdhqgmeyo3hxmxi2tpi3buxbcpm94j3eo 0 25 \
-7fmiutzmtvlwkhq9fa5wv2j9okmzq3ntmb88sodxp9epea7jk7tukkk6njgxsxrc194ai30zqghzbmic0435fmsyl8gs2bn0m2cegow 0 1x \
-1puwuu1ovtwo4204dr5xkawwvhp8fayv5x0wxxpthuy3ngmo089ankgj4il01272fmjwwrrg0ip5q7w21gxy1slj12xogq2gcw8k6qxk4i1ib58wy9t \
1ygpyjdnzwtvjtw6s6eapjhu457jc7kshljhmhvv5w257zzgsvi35mee5idh0665csx8pvaq7brskmb3oohusc706p9zzyrc1ms9l1zzcf1g4q32wt6 26 \
brkurm3ziz7brvuulb3ky0vf3yq1u6jinc1sydf8yl71v2d5fw8tagr4mvjmo9b1icjztuzapq5a7bvsg2jsks1yhj2i0bzwtfawlyao9josdv2xcc \
bqsbr89zzgz9azd4p2ds98z0ov9819gqxl8xqzb6zccvbzwst90ixqecx28u110w4tjgb7sd7ymrfpum42z4q16147nzzsk09splibzw2i8oscihgv 27 \
-5rsulhi7pob8h5xogr23u5lgo7uzbcv80hy1igszd3u11sf1ipp6wiid1pdj3k9y5omphmrzirkcs1omsa4epw4x3mds7o3wzfl2vj0q29d32hsb24rg5ehzc \
9vr8cu4wbk0kpzk7zgv5w5x3suz1g6dfum7jbvj70sd52tb44empqulaspjxtrdsprlz4pm4xr9at5y7w4ppiksey5j8jlgalk9uce8g1s4m10nik2jocztt5 @24,1 @2b,1 25nmpm75u8r \
7fkoermi2rcw @18,1 61hvgssxhk4t7gizj94w0 @11,1 q8fmh5iaacae22klwwamdeoi7p6g1af44nxo8w @u,1 56hhklg0knfz5pshs9pffhbxm1c2yx325gt6qjuhubix31q8 @q,1 \
pb1y8yw3akwcezn864spp2kmm17yjbt9wpsyi0s80pzvsezgcz236l34cec0151pfj2zu7wfeq1wm9p8esj005g0awmsnijoqj6kkphuyo \
z8cz9otzyexrwy3e375crqx22lro3se8srqt8xxky12lzzqefr1kt772r6qi332oegmcxnd3nvwab5juc8xe63i3cmzzzdo0te4sizzo7iq2d1jgel \
47tk05rvkc88puu6q4ft2wy66v1thxh6rqrzms6dztmdnp3nvkeh62yrlnet856pi9cnod5efqcbk0hi3c28bmhwu0uqfagv1if540b8qzy1h5mthwny9s @f,1 \
qrn2l3qabtal2sakgw0sow8axpt2v6qb2dhs15afdune2w184w2dppr3lhpi94oh4qnputsf4d9t8bplbwkkiunjjn6jnj5qjiz9z2flk4oskh894vtrjmf57bx1c \
6jck7vq7jqpdr2zaad66ujmop3o9wiwkxy40l568ijowr8w2lu1ctftn02cs4rxlmf2rm52iu683l8wtuubp0tenmrbil5sai82kccx2y4on4226ob8byf9k108qhzcz \
f0ko36nrgr0l3xgulb5111q0ugn1170hjngou45kevz9do38fruaao3gzo5b4weulw9hyb1auydrrmd4vkcxsyhzb71ain23tcg3cpbcvd7xlmaj79f5vdr8ky2n17yjdk3k 7v 8w 0 1 -hff7ir \
@m,1 -3p00j @sj,1 -1wsm5 ilsnk 76a9l @6,1 kx m8 0 1 -3abo1d @3h,1 -1m1p yakg -tr9h tro8w 5l5gnh @c,1 @fr,2 @fv,2 0 1 @fr,2 @fv,2 @ft,e ai52r40zvlobclgl \
7xg8m4k4oc5816fk @ft,4 @fj,4 @fr,2 97 b4 2p 5k 5v 0 7v 8w 1 2 1h 2 7ju4v @ez,2 @fe,3 80tlb @q,1 2 icgh9v 0 @9,3 6 5xwvp @g8,5 cznl7 @6,2 rg5bh 0 1 6o10r \
0 1 4stj9 @fw,2 udfq9 @c,2 udg1n 0 b 2di1cp 0 1 2di1bh 0 @fq,c 9 1 gjdgxo @9,5 89oqgu 1 2 44ud8f 1 4sy69t @c,2 3wt3jp 5ighn8 @9,4 1 @6,2 @i,3 @r,7 0 12 \
@19,7 @i,2 5 @i,2 j 0 1 1dm4el 1dm4et 1 h @13,j @3,3 p 1 gjdgxp @an,4 fbqfqe 0 1 17n16y @bt,5 @an,8 5ljbix @3k,1 -2aumfj @3j,1 -2liqfp 0 1fh8cf 0 jz923 0 \
ax6vb 0 -50467 @9h,1 m 9 @c,1 1djamwq i -j514tkr 1815gd34 r 77559y5j462l bdm819iqlon4 10 -isf37jm2o9 mr8g2j1h7da8 j 4ewzqe85v8bn 5tel0g3tk80 s \
fg6hl4xans0gypi1 i1cg51v2z72fe2o 11 -jewvmxkp822xy1jd 1sxn7pdwp4b1jeo0 t hfgzx4zeolw7kpbpqefzx o6muyhstq1pr88hllcc6g 12 a5yzqb23w78auvfs0da8v \
t0rfjsk6v99b2ol4b7ltc 1k -nnjaaavfjtyenytc 2ll7pdat118pd1rip 13 h5dwhv5k28lb44tfd06xcdcj6gmuqxwj 1vxrx4jytjgar4faedy49rlxrgyya3go4 1l \
4e8syyppl5dhpbn5mibsscuovpxcdmo ogh91n10jyo14h0v3kx7u3ksly6kwxd 23 -8z0dn6j4t5u31tzisl6hgu9xdyrg3cw 0 1d -tgs1pw97no9olrfpwzkgsq0ccft3czuomif9g8pt2bue0w0 \
ett5r7or2axp4gx14hgscwhqhjw1fmusa2nmkan0h07uyed 1m ahdgjvbvjqnftgovkgtiupe7s5kei7e5e6v6a19n038mgxc 0 24 n4cpf21simmudfc19s02sbyjla9ty00i0d8uqua40972ow0 0 \
1n j018kvb5as1x0awgl4oe4g0l6m98d1913ip9sa9m7wzd8qdf9k 1jc49iaevwr2inoouiwlm2tj5su8frcqh5af0rl4y6f2g42ar2n 1w \
-1bge6abzi2j1v0qqq0nxy8h77h4dzp5pel8y9u6nwzmhvqbr1rmu 1u3h3cufs44c0aahogkxtdd9vxg42to7mhbfxwy8wtnzx8uquc5h 25 \
-1ne0ilhyvep6m6rfjdryeiwowt81ve7zxu3jcvg935z1oy32tu7 b0kuk52mooq01pqy2rhmw87nbkoogy19qvwnnhphgxzzjh4h20wu 1x \
-xufcyuekwp9z93ozxrxqrr5yobknbxw5q93op3dosr2mrk939ep0g13fk1i 11zfwt4jvql1uh6y3ucu99ol526zvkd7mmp5nvbb3ea5nqc5ahiqtujmd1dz 26 \
87290ftyzjn1ttmeixobx37kmzcvqxi4x2cayve21kukonxv46q3z24ch3c 7lhkymidjpt63fsf62kg94x10fsrwvfxbqmqdgnth98by2fghwjrkibo7h7 27 \
-3modfbb3sfcqba3r30cldt7n0srdehp07u7cphij7cpfzs7aoe9zq6go9gfmxbdhago 637gbawbtgdggd9u8cwkb0xslte6njqxn2akizosdjej2e3drt8gskdbzyaq2bxwq07 ornbgd @27,1 \
3xcjl02kur 93oz87m6vqww @15,1 e92a33p04p511sbuo @11,1 3oakezjpmza1m8tjixnsbbq9y46i1iww @x,1 11ihe2d3hsz5iyhhjd2rvgz6wr3palkn9d10vaqoo5pjqark0 \
5iafa2jbccd00uvh1dqtg43tnscc8h0mvfybtquqqgzzrqk8j0gf 3em4ceu6gjj4zpve4u3m8r84tr6oswixmk91wfogn005xrbgeucjk @g,1 \
161inl0ws9elsa5ygge90q5gg5pamwmj383mxwuf0f8glupfvvap14yrq75n9c 16mg674aaq6m76kwvmiby56kk8praku8jhg1zoxtimrtpgqnoeon9jylbzo32gbld21d \
36wfmgnmwczq2jro2pgdbo6zfhchj0yyhbi5i8853scjzqc67jwbkmnzx9jvmjvx2jea80sg 3ixjkmtg9xx5zq3shww4ujcpi5jzlmjguovk0ep13d3039dbulfp48uxuzxmsgncpl3ilmoomuv \
7pkld96yqwhkndhrnss8hze48f88lfpghi8zbr913riilbr2xvenmsz63xy70nv4wbkmhjxpt72sh6o @oy,4 -emj849 @m,1 -1 0 xv113 0 3so4z3 0 @oy,4 -jmarx ntc74 1djue9 @e,1 \
13zjd3 @2z,1 1kyb05 @9b,1 @93,2 2cjd 3fgg 13vph1 @a,1 @93,2 @9d,2 3lcln3 @6,1 -7pqvqd @g,1 -farf7 ilsnk -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 \
5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 891w267u9z1wbk481 @4,1 2xq8qshidcmjnqsxx @7,1 o8vtld @oy,3 @ow,4 97 b4 1 2 @a,4 \
2v 5k 2v 2 1mmped @13x,2 @14o,6 1 @19,1 2 kqs2gz @6,2 2t 0 6 11kz7d @9e,4 4 f8wq3 @c,2 sm2zj 0 1 3nrdr @om,2 67fn 4rgu8 1 w378d @c,2 g1lpd @9,1 7 d @ov,2 \
3mcoz ntc74 1 5npvp @cb,1 2 @19,2 2 @9e,b 6 1 gjdgxq @9,5 89oqgv @72,4 9 @c,2 e @9,2 dv @6,2 89oq7y @6,2 19 @6,2 8 @6,2 @yf,4 @9,2 2 @9,2 3 @13,3 @6,2 \
@1i,7 @1f,6 @3,p j @la,6 @3,3 @k4,6 4 @c,3 @kv,2 f @l,2 1e 0 1 udzaw 19sq85 1 5kbpub @9,2 1p 0 @lj,s @l7,12 9 1 gjdgxn @1i,4 c 0 1 6xjkdv 0 1 1x5zat \
3b2ozj @1x,4 8 @i,2 @23,c @1l,n 611wun @9y,1 -2eylph @77,1 20lmn @df,1 qhx1 9awbs 7esf 5yc1s a8st7 @8,1 -4ow3j @ms,3 6llp 1hg0m9 i -3aw1i4d 6g95sow r \
850gtfo7nv71 f05dz72tla80 10 -vujm3q4hkv a03lbgpvq6tc 19 qkq1hrjhprjtv09v65jlc7nbcd 3733wev32v8dw8xactnvyabkxexte680 j 1vm2d1arn8a9 9evthvpl83k s \
jp9pcy3mf7fohnvb 2fkjitev09hkp5vk 11 -1zzg6wxf19d7m7dl lw4vpcpr2de6agw 1a -1ddqkrpp3v73r8s513rhj98imafwiti1 inoxo2ubsmk27h26i5xsac4b9szgcbtfc3k t \
5puxbes6fxpdy65wbn9he5 6w1xbkahd2j2g386sz6dko 12 9ygzbffz9x1zpc4jrb8257 myuf2jmxvkfk5mraol998w 1b qetshvrfokz6a3i0wvwgem8dv1z2dcjmidest \
1gun6heybkqh5cr8ssswdzfusvwqif4oapukrapjqo 1k -2f29gepp1n5k2uw3k c4bvre9am2yynwstx 13 7glrau8j991t7xzbuogbf2dzs2299ng5d9 \
pqml0ar8prprhgsc0f36qucf4xvpr65kf4 1c x3wiusi6gut334bp92r5e9zu4g7621zvq757n6noawdwlkg 8jjb3ob8vq5oiffl3t6up1qzj5xfm918wkcfc6e0h489rzxob9b1 1l \
5qpg252mhtctulqhy0z30gs8eot86ym4g sygemu3nazohf5dvigz3374z1246h2f9h 23 -a1080kamf1n1cdn142483apdd27r82fpc 0 1d \
-2hc8q7773rinq8eoh58odaftjkyaqasa1xs8tdagvby9xc0qmqw2nmmlue2vdsutodfbk 1bbhzkgdksu87n0uvk734muh0cii75edof5y9cykpnku9jd7ly73cpepi62lslja6ifw9 1m \
166hmb9iwtn3h2fkbcfcnufwak5rm37qhzv01z799fk29gr4e8 1powk7mlvmjtuz0nweqjbsbo08nmys88rhnox6a6677ibnwxw9 24 \
a7bwm638ncu309j8x0lepdbd29s58yimii3zbvg9n33xcsmbk 6urm8uifii7bfw2nlmy5b5ao0ymjv4wz1ymrop4oosu1annrl 1n \
4zo9l9f3jr8dg1p6vig50t2al0g1iiqoxih1s0iyduz1w8wof439nkq9ukfttpot51cajos61azuu2r0jmrns5b3n0en2wbmzalgfls \
epdykvgeddugo33fg9e6m67ss6d3tbr8ievsmbv5wwbce0vz8shyh1g38ib40yn7z9xjrvaun8ni0oq10j414uht9cs1sn3so0o9ogt 1w \
-abexp1ez5wq7ctoirexl1drftnb5g1541g0ltkiod17r1ejv9i4jivg8zi1kf816m82hr9b7iu17fu6qt7e4t89b6vwx67knl4ketc0 0 25 \
-5lja33taph6v6z77wy0druoexyybwdde0m23sjtmtxfw7o6ahc54z6h2o8kx5vs892iqeshdcaqm2eb706mlmfgz128c44k46tq80 0 1x \
-1f489fkf9zwx42es7dcayamem6zecqtd0f4jrdf1a5dhu6o7ygosqe2e5xvo5pc5f8b3hvb0a0gdjak5le4pgjxnzp0ctmsv6jjdi9firxckkf04 \
1l4uit0n6vsrf2mayxx3g51pk7iyej7z49brj810teyre4aaz697b26uv4uj6e12rdez7apx2a66hjwkfbdjne498cexfgh1pvviqrst6hbpgu63 26 \
1p633svme59qyli9ry35x2dfo5ltz70zymsyflybzc71avz0wo7ly9l7sq0nl5ywf1619vpytgydfyjqt5z5lkois36kpnpwa1s3lmihw74mfe9s 0 27 \
-1o9s4w258gbkrxhulef12i1f8niahs9c7qz1n0lc67h4m5n6e8mec7rtwfltl1q49eh14cdrelgxfq5yprkd9vvymjssi28bh713gpbe3a8sntgceff28 \
2r5jrh6u6on3j0wx0qnv5ojab1pumpl0vw68hzs2e8is45exmnhfj4qarf12kiozhbhsazhm9uhataga6pxb9fu6q4mzcl3ayvr6u6e1vwsq1odeqntc5 39ku5r @b5,1 5amecb356t ojvq58b5vk0 \
2f9kr2unq0le4s5rl a2b8ufnlgagf8m9z4 @11,1 3zymtfg7hoienq9wip7kf0qs6ibik49jpc @u,1 3ic1rch1ggffm7eesqsrz84roqls0t7jqyojfx6l6t2uw80acxs @q,1 \
7x13v3793k8vw0mt0b84bze0x04wq19e8wzxzj454j6qlbbkm93gwl9agxe3gi9w03mqizt7tr0u3qhql8klfdxd7tljlrmdjtlxedc0 @j,1 \
33q1g6ea9qkmzko4avyk7afytifha0q9t1pbg5y81cdsog6si00gfioigsfmh3gdyw65oe380xaadcflc5kjp85bdiazcf3743uburtubo10a4spwcg \
1rcjmjzda9qr95l13h18wmobl23ikicfkdjzfhuxj3fzyngjhh04x80svilon3xyo2cd30o98ah1wpoeiaka714aaoyol1h40aadda2z7dycn2kkf17qr7 \
4rq3gt8f0kswa5ickvoaxqoesufo22sa76nem6th5663hzyf9nvwupyocph4ckme5sftsynmype85nd4jdqkgde50nzs5dofaatuksvi1ksfbfmr16pgx8ncao \
x6f0ebqy6aado51grk21qsk8hv4l45nhdg9f72wvqwoyxw8a7bj09slwegklgm2b4nmigdpmxi2ejbchlchqvqpgycheumo1ett18vsth6o0msmfbgs7zjw1muqf \
218n5pdvtl2xxe009qdyaaw6odbmqumiv1mb9j64l89a44wae7fww0jddiixqc3qgebbtuzll37kkgc6wv2akvq9kt58yvoka3zfd39bj2jpz4zrc6rokb5rv9ndsq3nk @dn,6 -1djue9 0 mpd7r 0 \
33w7rz @dn,7 @aq,2 yepgf @3b,1 3lzswt 0 @dn,4 863mr @8,1 @dn,4 3b18d ilsnk @dn,4 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg \
1mj5w3yxdstvt04x 30mq4ef7r839oku8 36g7b5zit4cuiqvd 2ewkwbjdekvey29s 9k3gry4x423jqh5 @7,1 br6jc1 @g,1 @dd,4 97 b4 @1o,2 1 2 @8,2 @12l,4 3e 0 @c8,3 o5yknh \
0 @de,3 3 @5h,4 @dq,2 2ni21x @1i8,4 6 3k09j @12i,2 @dq,3 5o0r7 @dk,2 kuvf3 0 1 7vcgf @dk,2 9y2ef @9,2 rbwv ilsnk 1 dnyb 9awbs 7 hgd1 @dq,2 mq39x @na,2 \
19g4kx @f,2 @1i,2 3 @12u,d @cn,5 2 0 @kv,4 @de,3 gjdgqz 0 1 1m @f,2 c @f,5 @8n,6 @dk,18 @3,3 g @1fq,2 6 @f,a @1ht,5 @12c,9 f @1h2,2 81 @i,2 gjdgar @i,2 \
1l 0 1 r @f,3 @o,5 7 @30,5 @1ht,1t 5 1 gjdgxr @9,5 5ighn9 1 5 @9,2 b @9,3 g3a6r 1 gjdgij @9,2 ak 0 1 g @i,2 h @r,3 1u5hvr 1 2 @9,2 4 @9,3 @6,2 1 0 1 2 \
@9,2 @126,1b 5x7l1h @9q,1 -hltvz 0 1ntwv @8r,1 4p85 1hl0g 8mnrr @8y,1 ah2z3 @6,1 -4mxux 0 q 9 1ntwv 1s9wkm2 i -1f2lhh8lz 27co7o48w r 2hvr4n2mazn7 \
5wlju13qy874 10 b7uohxrsa7 3ovgw9ouce4g 19 11rygfg49o64tsxwg9c4bry3y7lgiv 358qip1gby18hy0xd4g2meinbg09cvls j 39hgh6vf60b3ax cmfiee3bvtdj4 s \
7ntpoby6b793e2cov xti4y02cav47i60w 11 -1sqq4xbvenrzfnnil l4xu391gosg4ourk 1a -7nojw0c29xtk8q855hh300ahi6v5r0lfmxn 1myeusrxlzseyzraoqwpoqqvwp47wnzsy134 t \
e4ntt0uv3panaq2s5jxhxxp t8e018ef4pz397w8rczhutd 12",
  "1bxamzq0h13bzhsl04llct9q 425y06603nlvga3h7ssxha2t 1b 298xdcj3mxti92azb2dbpr1sjtzlaa8wkxf1hbask5z 3gkiph2cq7rz6zltjdbx30rx1nl7vujyqz0tz5d6bcg8 1k \
-i239wnej5yvuyar73xmo 2faezqht328apajtjpc3d 13 44arhnc94rhgxqiiron7yaben17juk0137dk aowaks0opjxy18ogi3s4zhhzzkfy2flkoa1x 1c \
xg9jrqeyd7bi7ft214c0xbhkfovncx3tv4wogl0ccbhryvy7zege8 1n1myi5rxyf65iahl7hhdr5xa5nvh5p5q1jdhcrb7gh2mx009vtkb7l 1l 74qdzv11k1cwvuum3dg53qxq75wlwk0p728 \
pnr3s9n8wj29oktwenh4rkeedd29rfu6f2j 23 -up5jk98gou2vf5a34chcticmjf7uy15evi8 24z9bcsxqpl6t1qhp7yfeap77436tabij97l 1d \
-1swdt2m8z6x8nud2k2xyoihifvp7hw5fqrfh9y65np5ri95510ay2h7c57i0k96c2k 11p04aqfrglvn3qbzwicapz2c6ov4lzlgt83qaerpma4x1vq4tc31f519g8ghl0itn 1m \
1f0mpy0u6364zuv39lwjms5isn5own1s6r4s3v7xvbt9qc 1yrllilhifckascjclz60m0d9kyd1b9z0ner34m610j0mb 24 2o8o8udrys2tma9dtjfp5yypu436duts4aqozv590emhyw 0 1n \
5tsxv1w0tapmeqnkii40k91a5ewoixsh6p00rfabe7reovzzu8s66eofan00a17s2ef6ccwhmqylpqw06br84r23vngrx5m8740 \
eqqbyyjb642ncac5adrwjzln7swliz1lsemnik6vkfqqp594issxxlvypr5cdjv110wp9eme4hgc5h062w7k4pu8jrez7n509bb 1w \
-ax9x5nwh152upj1lgz47scba1svte7c8jqjwk08cy64zppldq5guow6km7er06vpa1nqk7ysy3sptaj2imru79j7p2j0791yneo 0 25 \
-6qk2ktjwf99u336qievqmey5vg7i33q0htx2wy8fweyzun5jucyw69qti8koh2erevu0cqzx6e1g2xbj4kzivvucjwqm2a7sw 0 1x \
-1p4kklxxih6fusa35lvwgz835gwrcl2c7wtrxhf6zbg6y0wfp764c6oe255fu95h9rrblwfa9sam88zfwkshkzjc7x4093v0nmc15ugx8166 \
20b6moe8cgqd53qxjjv8u7idae66m8s3rvnkqnoc5z6wrzq9aeayj4e57cz0e6sr00v7ao5z220b8r4crsbpcskreb03za8klno0u82bkx55 26 \
203gsru1m2vlnp9zbdj9ykuf0roi78wxi4xgljqwocn8hjnwmgh0yc1jdxrphihhwn17acmqw8914ybx4n00i7smyuf8cd27qtoxbu4w64lc 0 27 \
-10wkhou76jinmba5wwkz42j2mshcu87upxcp5f8pk3aphn460e4m7xmz7vq68kuduxr416y9kpl15a6lacsegxflbknga0cgk7p0z3c9jgxymyiwp34 \
1thwr3ndkq2s7jucgunltj5eml1m19my0e9jrxa1gz66ip5su1brs0ol4mejbl3c8nrbhwss37uhex51g0uoijd7byisfvqgc7y2izompojwbxwgwcx w4yab1 @2b,1 a837cdkp3t7 \
1n1zicb1hi9z4 @18,1 75qc91eijc28yza7j4hds @y,1 hjqx3k62uewm58oswi2kf1ko4dhz1984x2ps @u,1 3ysbajjdy4te1jcvpctnuge23otmp3lddyzc7f1xpf5bdhc @q,1 \
92yines18q1lafn74lkgjwe4n53nh8aicfswq88sjb5cb6ndmx82fy14fpo5v2233tmccbxf5okppj4axnfmp0it7zcgbts71ji8 @j,1 \
3408yg9y0omvi23ny06f8rgych11uloh2fu6shtawyhmva9pg69gpgrfqw3snrggtoxk70l9sjogbs8cmnwldddrh9jex1zbtevc8hx7qzbrq4g \
5ghq9ay4q68cmnj1ejytglg7vr4u3swu16snbru4exijk3hei3zbc21rdv7lyra0pz9yhqec9njg8rf4c2k1jm3lzvkdbn7d0nu7kz1w51noztpep2r \
f9drtr8sr18u290bgbv3nlbri4pwcsfaalna1z43ttuytfuq9f1neodixhy3johqpteyl0bur4h9qk54l296uegovmsjo8guya2sxjzl8c821s52mse13wg \
20ly1nik5u3ogfa7977bdp3hwp06bipou0fyin3vh18grvi6lyhx6ja6eklv5cr2eft5tlut44yi2kpzlomqdieuny2v7xve11j7dhyu9nbqloqkipoycc0b8z \
4lvfiobcp4k26zbue2mqpw1e1d9n7hj2a46ejaixsilsje0nhfsl0r2d6sgvbxcfhw4jypss66cd167yj2f9ymlup5f0tivhaok766s0bn6barovo1cfiazoeqe800 97 b4 0 1 -8q25lt @2z,1 \
@120,2 -2917nf @q,1 ddrel @cx,1 @12c,4 @120,2 @de,2 -g9s0n 0 @f8,2 @f6,2 @fa,2 @f8,2 @f6,2 @fa,2 @f8,e 3fx1eb9quzuijll7 @f8,5 @ey,4 @1hv,4 5h @fc,3 @8,2 \
1 2 3l 2 d0295h @11l,4 @sv,4 tqder 0 2 gwqqqn 0 @sv,4 jpvkb 0 @i,3 4 cma3b @i,2 6b1ov @2b,2 1ffkz 0 1 9uw7f @eq,2 s3bhx @c,2 14ga1 ntc74 b 2e9hm9 @6,2 \
2e7ef5 0 2 1 @3,3 @f2,a 5 @1xj,9 @qd,6 7 @1qj,2 x 0 1 2r88rp @1x1,2 1p @9,2 h @l,2 8 0 1 3 @9,2 @1xg,3 @1rd,j @3,3 @1xg,17 @3,3 6 @1i5,c @bn,4 0 @en,4 \
@39,4 0 @1hn,4 u 0 1 3s 0 1 8h412s 0 1 829fks 0 1 21 0 @1v1,4 f 0 1 a @u,5 6 @13,5 @1ib,1n 4 @10v,5 1 1 @1pq,3 @11a,2 h @9,2 gjdgkd @f,2 h tro8w 1 11 \
@6,2 7 @l,3 @nk,3 @nt,3 @r,2 3 @10,6 @1f,6 @c,3 @2l,14 o8s0zb @18,1 -162piz @1j,1 -of175 0 1h3nfz @6,1 jr3it 0 15nf7 @2l,1 -1jem1 @22,1 m 9 @c,1 qn1ilk i \
-v4oeauob 1ts06t81s r e69l1j2te1bz oh5luczu2874 10 -4e0tkuqnmf 4w8bkgzyt8u8 j rebz227j8vxol 2ma9huryasfi8 s ajnc837v1tsvk4bs7 z31a6kkxn55x0e0w 11 \
-2q14fhn723ddkirr kpebwso5ovdiw3k t 61t6qirtkllta3sstah9r3z 8vucldgrqs6slw4e4qxft2t 12 1p9v29shp90v1qzmgl5dp7xn 4xouzvhbevnrw5ufumyks5k4 1k \
-5nx9rc7p5byrmkv5aj28 qj1nwzwkt5yyi0hlf7gt 13 h5f9n3uy5ynlf26i1huiaokc97y01tg5x7q1t 1p2bmcl6m3vvzipaym1hrujpws3ob1dd1uk1a9 1l \
6l62g81ryx6ynb7je3ibxaspgdfrrjqh2eps u43ran9o7u0z9psl0ihn3pzyeuey1nulmgs9 23 -7f5fio23a4nztnz315whnpin3kvgtcabkgi68 kcrvg727damnu8fnjchxa6kmxd83oggcm6off \
1d -qo9oottv8t9tkqq7fkeuc6agz88imkpcorugd7fxgyadj1ss0 d5n7r4zpomp50bf0t0gsubecp9z6zumni7tjk26y8zviko38p 1m \
a8irxce9hl1johk93bqomszq0agpmkx84gom0yt61ea5boaj8 0 24 l8vfz2bb6mz9fj97k8dk9arivholpq38i5su66bnpezcpk4io 0 1n \
3l6c38fnmudepquec8ixu295zaq4mshdjbpgvdgmbgcwwkx56xj1jg 9x6tx3c0igw25eq7xk453nnsrndv4dhp6otrzo06sziqbd05cu75hd 1w \
-77ek0x8s963xqju019dl7gfad0s2b3i5qce7ldb0picnmro03cgiyu 0 25 -91ppkqsom321hstbzw1cwqsvs66gf8x0l0zueme5j3ka8e94uhh4 0 1x \
-fi0cn844v9vnopm3tohhx4podwfcp43iywrz4ndr7c1lzclix1sa870k51sak6 hk0l4qz53ooqp93jwjz2qxiwnijx0ro115qffziot3gxxrxaibfay95xuu0gg5 26 \
iglevetejetve7t3troa4ulxryhe4vbx46a25zttfdz3euhg24hjejln1qd8eo 0 27 -wh0j9nst72dvarks8ixajewrnf9dbwsbwemuucyc1n4z10yd6hc2raedfnb9dduaaup9 \
1j58vr8voot34ky6qnctmko63qhri6u29ml23d5i4crtex3qv7bpehv0p9min3clskeft 3bvotp @42,1 126od65x5g7 c8ksx6hx143k @15,1 2yy4qepkj0qk9is8e6rr4 @14,1 \
aadfgtlv36zvyhdzay3o5xt2zzp6ujittze6m8 @x,1 yyilp67b458u9cbfy6n6801gwb3tilw02eyokh5foxh8bnlkw0 @q,1 \
61l7xe2faix2yi6qp07766xxberpbtib6llvdd3ci5rhn77nzyxllog @j,1 f2r2o0pmgwoj3p8pljwgzjvqxcoxrqx3hyj9v80r0ests76zcf7hpurvs0hgtxnuo @f,1 \
461zfc799chka69odnecs92yiter6yc78ukern2zg91vowqs21ynqtgloxmgjpxm652us07n4 57u0w9ytfewzboikkhpkoktc9beo2inzhr016dr4c165sijuve66t0ukjdi0rfza4rnjn0sb2wp7 \
bmyz272lnowabqm9p869cr4bk8oa5dy8rlolp0rvw2y41wxutw54ir65ddl2inem6jjbh3n4y3ra3tvk @1h5,4 -fke95d @18c,3 -1 0 1wfpa1 @2z,1 @v1,4 -wvdwt @fr,1 6ll1d @4w,1 \
k18rh @a,1 7jwz51 @i,1 @1hb,2 @fd,2 i0irx @8,1 @fl,2 @8,2 344qv1 @c,1 -7ro7oz @8,1 -dr1ss7 @4,1 -izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 36tbvpfg57opp6yb \
3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw jlf3h0f7q95ak35l ediwreg6as3s56v4 1nn3ckhb8l3vpb0a @7,1 npr5v1 @e,1 @f7,4 @fh,4 1 2 @a,4 5n b4 31 2 \
z334n @1k,1 1 @fh,6 a9js7 @um,2 9s0k2j 0 @c,3 6 73gyv @2d0,5 dail9 @i,2 vbl51 0 1 6izd evu4g 1 a6f15 @75,2 6zu7z @7e,2 1ytt 15v1h b 18sb4v @9,2 18s0gp \
@1hk,d @ov,7 @fb,6 8 0 1 n 0 1 2g @oa,2 5ighjh 0 1 1e @o,2 g @x,3 @ov,2 @pj,3 @r,3 @ov,3 @os,18 j @g5,d @gz,6 @hb,3 @9,2 4 @6,2 o 0 1 89oq9p @9,2 21 @i,2 \
d 0 1 h @2g3,5 @29x,3 @1it,4 @2fl,i @i2,14 @1do,5 @z1,2 @1cx,3 h 0 1 8r 0 1 gjdgmh 0 @1dr,4 @zv,j @zs,s 776itl @82,1 -173as9 @7y,1 hyv7 @8i,1 1dcy5b 0 \
9nwsr @6,1 oe13 @9c,1 -1sk0r @c,1 m 9 hyv7 1qklf44 i -2c072ouh 4tt7hzf4 r 872iffmic0vv edewg78he5fk 10 -ebb3wsy2n es73jqzgv0g j 6nh79hwq9qtqj \
wkhyar9el470 s 9v106q3xh8frq3h5 1ajdpv5nih05zhmo 11 -k5m02w2q1c9aqvj 5ysj0avmoc0rmkg t 1edzl5l24qktnkhjc91vjqzl 1x8b16jqz0p28hiroxve31ts 12 \
anazz6pdycs5amb3ow9km89 rox7o7we0a0w70b2ry5mtj4 1k -3xoo8mu5tx26km9fz0 kxi1kc883i1ybftvbn 13 42zrbwoymugk117a16fciq2t7ssua0b6ackd \
divdwet60lpz0vm2mjpqcs0b07ynj0w5zufm 1l 1jy0ga876azzf1pwigvvkp2stfh22jx0579c 6rfoy7el0auzift1b9uv6e05i3zbrig2zx7t 23 \
-2e9pbv1ejtg3ek37ydxxwi3z24kxmhj0ftog 0 1d -phl9fkq7hvmklcp9mdse3h1iejivk8wwgopl5vxlg3vqjgg0 d07zgpm43bz51hvk0ram9u5j4zop5itqs0mh51hyay7yu3cz 1m \
9w7tw3akbw11olsupekv7ep1qwa4s6uw66nxbui2eqm0qx6o 0 24 kcol6qkz9tj6r39sinhkyjlmjwc7jjgxybb77q8ybee2lzb4 0 1n \
3nivx2o6460pxj60rzyeums925act4oh9ny2nxlcds2mw5c1036o0 a9homqivzef9keuhtixwz7utsi4tfe12286j16ppd8zfb0mluukzt 1w \
-7crddduxrpintdws0sti9gric64djejnruvsj27vbynunwvjx0tjq 0 25 -4frdgmdcuil50j11zb51e2jo2x7672lgezex8nizmtb2mkz8nn4 0 1x \
-1cvku1cw8jbp9hszgkv3k2rhw6epa12mr02gcmev6d8x0k6b879lbdo0mp2evi 1jhlacqg5epy7i0ygdddbdffxlzlmv5zi9qxhukvylhazrob69mgm9xiqhnczb 26 \
1m85bzchj2pl9qlfku78qbk0urzt5gze8n9yb7mqte8bkjrhtw6huuxkoaac00 0 27 -2jfcbe1nnxf3b8k9v7kwdgqvgchp30v1vxu8yb38c1sxs66vfz8u4o52h8kw6kjx2x0lc \
49zt2byamqa3opvhe7943eup5fpga59cah0kxbbcz2fbpabajymonis9zc53ex3ufbqdt fn5cs1 @21,1 bq3kzjw6ovr 1lhnlssxxklq8 @15,1 22t6x86ehdo2aegwe80 @11,1 \
14l29m0v83z5a6fvmmvxg538oqrwt1ma67aps @x,1 vpo9l2tch0hq8k9iswsquxpm0cj0tiu9c7akxmjjtyjo5t7gg @q,1 5z3j6bvmvwv5jkqrmjc4lcysd25n5yxq4bi8u6vap2nfbkdt4bw268 \
@j,1 2ph0y82ztrhqoima0jlcw2i4nq5848x0vy6097q0wb1ucukil4uwk36s1hj82ns00 @f,1 bpkrg2opppz8l4u6nor5isv0rfd6zys6jx0y1knteaoddfp007p7wjf56bo37zy3okx0ad9mo \
1mwmgb1cub27fpxd3cieauq1mv8xu0kzb5tx03jr7iqxtku1byumyn2idmulgknj1syy404oaz5 \
3nmeyj6ny9odf61q2hxbore6jtaecgxlz3oo5yfzc9i0gthu6bjlb5ue1qlo8p02c075czcl07qg0kw @dt,6 -6ll1d @2l,1 -5wxq7 @4,1 oqg3h @bl,1 @dt,6 @c5,2 6twrd @a,1 1sog9l \
@g,1 @dt,4 c3zf7 @dt,5 2sbo5l @dt,5 @ta,8 38x0l4nf4589vm33 @ta,3 nbrsvv @dt,5 7v 8w @t4,4 @4,2 @2b9,4 1b 2 3p1tgz @db,5 2ea1t @gh,1 2 ha3y8l @2b3,5 hrahz \
@kg,3 @f,2 18rsr @lg,2 hywyp @9,2 xx9v @l4,2 a33rl @6,2 czsqn 0 1 czshl 0 b 18yivl 0 1 2hx4ix @2b0,d 8 @1t4,3 4 0 1 7ty93o 0 1 8pf7tn 0 @1t4,c 17 @x,6 3 \
0 @136,4 gjdgvk 0 @28l,4 6 @f,5 @7z,b s @9w,6 7 0 1 gjdgwz @9,2 3 @9b,a 1uf6c3 @5g,1 -17axf3 @34,1 -686t @5e,1 1fhkjr @2w,1 9dsyh @6,1 5ks81 0 -8a9p \
ntc74 m 9 -686t g0bxk9 i -8bvkka3v ft7s9c00 r 2kbrq7slcjwh 4wib8sks7400 10 9tlb6s7e31 7crgv6v6ao00 j 5m336er3m1bq1 q6vw1m44tg1s s hxtvrgkh228c1lrl \
2fppeg1iihz70s1s 11 -15unoxa6l3a9z4jip c6kj087kkhvz3w8w t 2eikrjc97j44wpu5hxkp1ec5 3rklwbolu1hxa5299x8678hg 12 nabfwvqryywxshk1i1j1pmx \
1vsay5uax0qyn2j4mym33m8q 1k -ptoqap39ye6ssb3629s 41qfi05yt9k4jwyvtdxp 13 njn9kis9kjqwl8aj1duy370n09pub6pu03ck 22p63a4td15mnhe2frdzikhluw71wcdra8ndt 1l \
jle6fl7sp695bwjcxpdnz7bafm8rilmo1ekg 0 23 -3vgrzpydf1tk0lsdno6ud10jneeir9fvx4hs ao60gvjmfldis75hohfcxs89k109rhe6lt1z 1d \
-5kzr8qzsjgjeyvnp7gl0100j81lqy85ere0m3v9e9uebfnz20 2rfjdc12be8oyfta37wbjarza5t3g5s9mfitnqzchpdpu8ro7 1m 2ap5ak2ep7dzhgbk8hiikbnpzaqdnq7kb5ugn6gom28rr8qvg \
0 24 4hp5w5s5k0mxns4b6tpuopjupjg67zxaezuftdydlqppaps4w 0 1n skhxqk7qzjqn3n9lvttfn06ok7wb04e0s5vb2wri2hg7y6w4804a0 \
24iphaa71rxhpmnqyhh092m0fy180tbjr3p55d6tf7vxg02ryk6b2j 1w -1jps5lg02htthec7w8z3pmtkgvce4ywhab472q8jjzms04en0yxqq6 0 25 \
-10auvzfzlf0rl7vvght0vai3q350lkurugy1vl3j1cae9zoycwof 0 1x -90p5527rzri9foprxwj6y7qn8bogketuivtu5xorin65s0m064ailtj12oad08 \
afofjwx78cw4hsomv0n3mly9ewzl6liniu59td61yx18xtesooyqurb6zo1iit 26 apb3cbc35v4osy5vkbvo37t000z55hqp88g45opi4fbcinw8y2aojdjstgux14 0 27 \
-gn4vqka5m234yxxdbrrlu7jnbs2wd3vjgzqldnws1ilec25q8yynb604lhqqwmw6n515m snyzy28xubx75glhu9m4atn1fg96szkcrsjcvk0tmjokrrp20h69sj6bb6hfcihvcipbr @1s,1 @21,1 \
1h1cdl9okk1 @1m,1 @15,1 bvt3e1zfglicfw5vsv7k @14,1 e4ne73gvtxiycj39j4h922o11ofnjrzjjme4g @x,1 7fa09dfhwmprzih303d7ip1banju2elykfzwoauq8vfaboym0w @q,1 \
19of0jktpb1uu6zxlc5bhn8zmp0dlui69bnchya1c21tp9bnblagt8g @j,1 g5cz7s54qywkl4l6phnv3ue22fgp861f8sf8rqwtfchu7se5ufdll8cv8fg1bgd8g @f,1 \
27a8akukil5ragm1uupvtkbfloprbj7nkfoei5gn180bbxo116fdl634ef75o9rbivh08sv5kw 9mc5ywoa2bnmi1fwyflm960xu8pyj5unkaqrflanqwyle2mbl94fudq1pes1qy2ek3skmhnqyqvn \
ls1l4nl9w9on4av4corgnqwocjypl17us1lfgq9pehvqtcx8z21wntfe41nxqlydlpmhdmixhp3rvr40 @11l,4 -gi9a6h @2p,1 -rzrf3 0 -a17hn @2v,1 32l0n evu4g @8z,4 -fjruw5 \
@6u,2 0 5lkb @12,1 @8n,2 @8l,2 @8h,2 @8n,2 @4,2 @8p,2 @8n,e u0d06p1fh1v7f0b @4,1 @8n,4 @8d,4 @8p,4 2p @243,3 @8,2 5h b4 1y 2 57n0h5 @88,5 6n71r @2jq,2 \
cqw8wv @8n,5 8uipv @6,4 4 p9yz @as,2 t7oof @9,2 6dwcf 0 1 3jiz9 @9h,2 6d0kj @md,2 pg20v @c,1 b kl0vr @6,2 2acyvh @8n,f @223,3 @229,3 @22f,2 3 0 1 25 @c,2 \
44ud7h @22r,2 2 @230,2 7 @l,3 @9,2 @o,4 0 1 @230,b @3,3 x @h4,a @1v4,5 @8e,3 8 0 1 3l @9,2 89oqdo @9,2 j @9n,8 @nd,a @id,j j 1 gjdgxm 1 1 89oqgt @bw,4 \
cm9jx @9,2 g6r7cr 0 1 6 @c,2 @1c,7 @o,3 @13,a 96nltb @5t,1 -28468p @4p,1 -er2wb @53,1 1ehfzz @4,1 95ir7 @8,1 2rw1p @50,1 -3miuj @25c,3 -21rehj 15bamb8 i \
-ch9gm19z pi2zztds r 5bwqvhf8nj1p 9hmkiovcslj4 10 -14i4u9qhyp 1q43qb2ff0n4 j ogq4gc5f76bl 1etxopf0dna8 s 1b3pluhyfx7jf2qnr 2mkocro4d9e009og 11 \
-157uoqkdw30b043uf 595cpjc8qis00jcw t dl7zix4u3bw4wilxhuu41x7 lmsu1m0hmkk6btwz8mh28w0 12 3f3b64wa9ggcjbqmimfxrwz atef0t08taa35wyhmb8j4g0 1k \
-alxowsgeh49ebidxj4 17lpc7ilv3ln5cqiehf 13 82j2cq23tqe7hhabuv0u3wxjwhx0k2sx2sda tp9nnxgcif3a081u5bx8xz86cri8jgxkssqj 1l \
695obi79znmt7ow7jgox31hscxpkn2frl4ao 0 23 -b56desa9im1e1sw71ujpgk1wmbl8ts0k0lc0 0 1d -1h8473n4h1wk3vre4jh22qrf5uh1qb4h3q26a6zx3uier6kg \
q28do306nkejper4emws4ctpv9kbznesnyrus1uawu2food 1m k4m062luu1pp5u93vymw8u2dwy8ii2pfhqqh513ilcl30eo 0 24 163acagmp2ej0epwehycujbg4cq0a0bzwsax9eipjsemhn9c \
0 1n 23dh9k4p7yoe186hyjn1gtaxyn6jb6osrz5wqs5215xmtczcrzls 5u7t56zonyklnkb7v5ypc1c90to16ldlx99fo9d7l1zviemur9a5 1w \
-49vcztu1n6nstv88tc5odvplj4jxamv99nv1j6jcnf0sgnmw997r 0 25 -1bzf3dw6tf978h5z4x86o9sz1gcj8iuxs2ler2k0iailupa5qf2 \
hinffkz1zvpsyoxnlhw4040r2h03js4trrsb0s3mr5zmj7wk9ruf 1x -49dnznzi7s4iviaeaez4vfuxv4fjujgeexuj4qyn5czbygj074vsuqkf5ut69 \
4svlkg9a7yqdefqkdbngqloihkp2q394zqf175amli2dub9k0qnf6f2l6irna 26 2jhprurg8hicbkzx2ettbj8xipjnktb6sy7qkkuxbpu8a4s1yoqbspxndam1c \
2efss84n3zd6p7va6ntqdau98scjd1mkhv7ilknbar16x5ms0dbpl7jal9dtn 27 -3z4e8b89f1mugil2fmk3fappzxd1xsue5gewu0z06r6rh11kedremgu7yoq4yn53ppx0 \
6rkvw868uzd2ul40l3lqwu9mobnyccr88oick71tov8vphuyowx4tllyowu5anycaiuv abtnkt @1x,1 yb7fryfk0f 11yia2rhf6e4g 3mt40mjtlasxg27j7g9 i0nova2rvxtsuadvny8 @14,1 \
5mww7c6tln7qdk4w8b8800etd9jyor3atn280 @x,1 26crhj13oxx8y75523xqqa35den11hv5tzovq86srf6jtdam8 @k,1 bz0nke0uw3h7iskz9su8pn3x0ug38jo7nj7wdhmturlva2p4wcav4 \
@g,1 rq7f1uqjuos8evq434namt45jutlsv8ofdbz3ljmwu8679el8rgm2v8wzwwdudc @f,1 i8pzseiqx429lcqzcy1ravl4p1z0brw6npvpd2f2e6nunq6lt2khc41ew8t89pnnw3hy3ev4 \
hb171ru3b5rqpdnkrm4gkingk9pz761fm96ywd4915bihrk905r3guerd5f2rvkf0k7spvs5nhp \
12jyevji4v82ieh1mz535ku09ogtpbl4kurpq8z1fyu8v5cgv60llwnv70p74b3b16t8hcu5rf4h2txc @a8,4 @2ua,2 cegfv @o,1 3g7y1 @2t,1 7hfp3 tro8w @j7,4 @2ua,2 1gqkcb 0 \
2xjd1 @8j,1 3z45uj @ae,3 @am,2 5biqb @h8,1 @j7,4 1qu8i3 @c,1 -fiq2n7 @k,1 -dpef9v 0 @25c,8 8g2uho11zjys6hn1r @25c,3 c2gj71 @y6,3 @x0,6 5n @1ch,5 2v 5k 3o \
0 @1rp,3 hrp9vp 0 @a8,3 @x3,4 3blcj @aq,2 lczuqn @25f,5 9egz5 @2ug,5 e2b2p @c,2 3ee2x @jg,2 92qh @1rj,2 6acv 4ng5w 1 7iw95 @i,2 6rt5 3pyj4 7 cr4b @2ug,2 \
19xn0v @bw,2 15caj 7fx28 @25f,f @2od,7 @19e,6 6 @9,3 @22c,2 1e @i,2 gjdg5v 0 1 @4k,3 1h 0 1 k 0 1 @22x,f @230,1e @3,c 6 1 gjdgxy @1cq,8 89oqgz @3c,a b \
@l,1 @10l,4 23 0 1 2kb6wx @l,2 ber2uz @c,2 1a @6,2 g 0 1 h @9,2 b 0 1 4 @c,2 @36,9 3 @i,2 @n4,4 @1l,5 @3,7 @i,2 @3f,15 3 @1sm,9 7 @9,2 q 0 1 avmzy8 0 1 \
5nqgvt 0 1 14 0 1 5 @i,2 8 @i,2 @2xm,6 @13o,1b @3,9 wafvn5 @9h,1 -5btqh @ch,1 sfn6j @9r,1 ptetj 0 a4sap 0 27xmd @a0,1 -7eqjh @c,1 q 9 sfn6j yub5ov i \
-16jmrilnf 2e127ttvk r 8xlcosjxt97x g07zr8so4zr4 10 -nvzmcx9ph 100hzgasib8g 19 6f5mzledp5ovw40gvi8vhgoq0tje8wi5 5tbax0x6lnnjmgdtr94uvqlf2oun8xdhq8 j \
2nas3cchrytvmh e9jc4ofpsr98g s 11sx0z0pzev612sykj 5b3avatp227znecxs 11 -bb3xbo25tm6f65s7 5yz7q7oeothzltnk 1a -7j7wkr3ayq33zg1jyts7ejca66koq64dbgkulb \
ypglm8g4bhqfh83wcbf6gjrz3om6odhylynaps t 4j0h8hmga6x0y20e2nif7p05 8sl27f04xpz54h53ipwrrgu8 12 b90glxc5fz32494sdzwjq8x oqe8gcy4vub35u7l5edf304 1b \
olj05aeis6onwesj8dw911rz8dey0o0x52ofwxseo6yt 8zfrvstq63wit3sa3k1y1d806eu69h4qpew1prtvlzo88 1k -11f57vd1rs3swt7gcdmo 3oxo6f22qciz9m6u6lxt 13 \
36x7lp6eboiwr8m5ungfiov14cm0tb5zwwbeww 739o5ncupt5fk7b8wxal4jyfllvl86hl5m7wu1 1c 1yp17yg8pjtztwdclz2fk3vr2pnq17sp5e78hhe7f5b5iq0cna3u9584xa8 \
1ad31ln6r8jhupukmapbm45rktjuuf5k9byq09dhd4jvytxxb3t6sckykfm1 1l 1ci7s1xhcxcghit72qi9mjlt0fgjj08kfw71mo @6,1 23 -2vxleyjtdp7yhk8cqizgeax7rwgpauv0udrw1s 0 \
1d -90b0slubux7v83up89c13isr7ksi6h574jhz7uimqa5j021ctik6huwflks4syjmkwzrmh5 77l12i4528wbore8rxvux62yjvsdd9twecleqqlsyczd51ggqqc7ul6n1pfg1qkj9t7bu34 1m \
11oxsjhvposg6t3fx4ywtvn0aablklyhu9gu8lj0pb7nuob06 2hbr0gmcjq2l28f2b3gfi9fr9n59vbpj13vuyhbuyjux9746p 24 2bxoniwc7sksvf7baex0t0fhr29f5682x8qqv8dt7jv6pygcw \
0 1n 360v2u2ff3rzmmptmnke8tsg4dpv9c598enx3pissdjr9dzzan1qjz0lgaiticdqoh1r76nvzpp6dhqn8ooia44e8tg8dbeynye6jy9etxc \
8s38i4h47akmfdrxu3g8r41clw0nqzytguqr7c7fiikrhvkzmkvmoh764p1qczxhzsxcblvygvcop1wd0j4nrgxqevyhteiylsu2w2q9gwz 1w \
-6986jeuxuuma7mp2xfzpfxuchsvl4g3aiy8uhezrxx2ro64munlx1ir3tklw794t1wo77rgb20vvvjl3gad9h2f2y2yiel5zbvfb5eaascg 0 25 \
-1k5z9sr7gou8nnltves820ctgwoqc60cnt97zz83kah3sbkp2vttdlig4x1b48gy9js30rliwcuz3ndh1c7fgevwqy52dg2f4ykwhds00 0 1x \
-1w7iplrm5hdaxk1j9l3yy32p34yuxioazafaa1lzglj6j4robottm6lxg4hkwc2n1c0v3jbur3uii736yb612hmoc0znrmu8st5qtlkjwpekfduc1ik \
25i6grx45acdgllmiwa4zseocyluh0fk5z5hjogt7sa8jopnlhuyjt82injfouq2e0gioo6gwa20npbccb8epyn3k3ejvrqvj5qtytad9pz0h4g0vi3 26 \
qmp0xjaxeypppbjuht94alib2bnr6mguj9j1wisltwv0ziogodcd1juxsmrz294kqn0y402rx7bccbit9w895kzbqkl5onnu49bpdwoub22ypk93m8 \
pu25lb1drg4hj77iardnxgw4bja5o56pzptuk5lqlfeuk8jv5ybilqou7uh8a8oso5i8825mrco7wfs43qswnjp6p4uml8yidwxzlrgf8no5phcai1 27",
  "-3ivdv8i0h2wl204wxdqq4tov0dx8aw1ry7sok3nyy14npcyir1onx8ooma0s37h3snefvld7j2dtt0qk50be7bkf3ocr2r3dj7nd3qf3yl3l16xftlumgtkd1c \
5yltb6esiadlhgv7j1oayf827b661w744wuuw1pa9tdksn384kq3xhc0xx6xd0k3xk5g7gqmth8gkxun8eke4kswth5637hmgr3km2mm2pfhmglxtn5mvxukk1 6yv14z @2b,1 5rzddexq3wn @21,1 \
@18,1 i7bkj8q6mdn7ccazjfgg @11,1 19tp91sk6cv2ywvcyecan4ku2ymsfzbv4rldc74 @u,1 2a7b1wh0ea6gdid8po0uofmct0ovs09ljg60qdowyav1fvskn4 @q,1 \
4mm2jnw4wvcd1bcj2jid7ipmvtcpdt0oewx792vwyti1kw1iiy9vhynztkz08rxsehqzvacqgfqg0w3sjusuiv46bmcy82tqau9nln560gzk @j,1 \
8c6rgj9htkwpy5i1qper8y7bijhdstewi2w7zygmfer8em1nniif2sodm85v2ziha9u93if48m7cljexwypz14usdior0cm84fythg4c7g62yyv3vs5lfk @f,1 \
gcuh5utr1wwhbq1ozlm1af79barinxah34937hk0ifvps91ukv0er4v9mke4gwlkhlr14ktxmnr54o87gptjrn9bhj48ncfpuaitp32n2s5kslyztrunno8kct07pc \
3cp08fpnv9ncsehxn0uz6mygnhl4p1sqe2o3u1jqv5rbdz40dxxr9jc9xhj4odvhstb5x0nlxy8guxxklc3tgwrf6n017ewkhjd9bapfwh3spotcysxur685hgzrvfcjn \
7jquoni3yqdhamfaxbuhjhhr9uh4zuwzahre9t6e7ohm9g4jg7inbvd8cq9grfu5tj7j8ft2wc6sxcw2w3tor0qd0cvhyhndlj61t11aznsmjso5lxbzjsitudkkz9flfzuo0 @g2,6 @3ac,2 -bkbef \
0 32wzbn 0 @g2,6 @3ac,2 6dm37 @g,1 6vgl31 @1d2,5 naqx tro8w @g2,4 1c1521 @g2,5 @2uj,8 9dmuqqmkdtsbkvdjj 71qfno1w5msn51pts @2uj,2 n6ixu1 @z9,9 @3ac,4 @c,2 \
2v 5k 14 2 4x12iv @fh,5 crgv bwo3k 2 hjizjt @qm,5 8nyah @f,5 cu10n @c,2 11g78v 0 1 8453r 0 1 5f16l @f,2 12ro5 @2a8,2 622n @fw,2 1vic9 @qj,2 90k9p @ge,2 \
191vvv @2b,1 @qp,e @2kb,5 gjdgxf @6,5 @og,5 19 @r,6 @f,3 gjdgvj @f,2 1t @9,5 @i,4 @r,4 w @qd,3 2uf4ww 0 1 auj73t @185,6 @6,1 fcyvkr @22,1 -agz33 @kn,1 \
1fdhcb @2c,1 2ny9l tro8w j9gcp @4,1 14yt3 @2f,1 -2ud6r @2g5,3 @c,1 1ug6row i -b2zztsdb kibv7ojk r 3481nnfbb16b 63shebz71wxs 10 1g8eozlxcd ycbpv4dh69s 19 \
hbnodl2iu1a3ylx1uk2nn1dxny7ox80r duzx8sh6wug9v11tiahozoi01a0kij7ny8 j 1a6o8oyz1x36vp 6l4isnzzxwsts s 1uu08h8zwypxgvttqz 9sy28k2cnk2jq658g 11 \
-jtr2nw1hsd6ww1tf b12bimkn8i2v6xww 1a -2z8uk2g1nth3mgrg5opsdzevqo1zw8tdyouuh9 cbsr3d1t2ktwrgpkg084mbogjbxdaigrgxesxs t 1afr4x9o5lp7svqt4e2s9a6f \
35il9xlmkt4a072kbfytj0cg 12 8831sh92n7yno2jhmrivfm3 jv5iu6hg8p1r18jr7ald85s 1b 75o7xkgti2gfcgbzzaizx8f6em8x8mckb0k76kr77yjcr \
2i79i8yhqzaz4uvim7dxnbb9d3lj2u7dbgjyj7rkyttogg 1k -122fcjgjq0h3p45l50u8 3pgqddafy3omep1b1o1d 13 wn4eeijnvswfdh5s8wykbsly35secj9wvwtk \
1tcab57lbkgdeb3x2ej9zkypqywwj293egsvr 1c 319j7hl7zy02ktt2jszpp7hf35n2vf48dxj5j8bqogc1jv8b2xwpwof40 \
1bgy35d5yez7xw90yq6mkbhur79rryrd7bh673u0xbryn0hculjidofvzj 1l 4kdz6bd7ttj6gsczbtq5cphneavobl5d8v0g ls3fpqj3utggrpb0sufbuzkkzmyucr14tlml 23 \
-t5q15og33ym8c283a0b5c7kmxkd6sb3ao0sg @9,1 1d -8s8sy5u75wi4w8fax8e65gs47wsifh6hzw9rj2b5n7zdp7z5weysowe72atmo5jbc6rj5ar \
7h2nh9rhlg6xwns6xzlhqah7ppqiaztd3m278ptlj29g8zqbfgbwzsh92oebe73rqmj9168 1m v2tfc2o5le4qtm3ecf6xpsapnvijn05tp78xhby7eykta67x \
222n8yki9znvliwuqbvxndl8g7yps2bijgp800l373b4a51y4 24 g4cguauqkypwsfgn49e5mxkxiw60ipj5i7aq29kexra5f79s iint8n4khwywdq7okyzeueb41zog0kvmv6b0059srts2j9hj 1n \
39620nfwd4m0warwzd32y42zkp9wvv67cyz3q4o4j5xag4a5kob5vbtkkjynz9v508cvckrpdv7tmohbcwbjkghlbolm9l4f2aasuxokydc \
8ozu5vzig8jab4k1h1wi9jpvanmq1z8vpgznj1fuvon3khnrply2ssrrl48ktj6s9v29phuqpvd5k1hi7ek81fr8qo3q9ggs9gy6xk5inkn 1w \
-6aapn700wi8e516s2mb0xascz88f5vkzx3rqn8ubqx98agwhsocr0pppf92esdg08e73n9vqwr9ynvltwqqfnaw8wd7pbbphx0kitrg0glc 0 25 \
-1jpastp3gy8264wieuznk9v5xatyyih37qriimhhv9eaalwqhmuyiyelzpgwg5vbxkrebcbz5vz1gvpyh4aii3xvtjaegtv71nw3p4d1c 0 1x \
-d90b2cpvpaeb3hjqjvu8ypqeul598dy480ueac7on1zmizg5psiowcht7mdq26jqltuwvcw5tnbbjzmvdreh4oeqd5nkxb826cm0faehekxhvdobhww \
fb660yuf20xdlzlykppmdg5f5hvjz0n3ulohza6zs482lltof3jgewwd8hrbzhj662zjq8knj5m365ufolqyrsuxornq5abd3efxva44qw2qpq2vio9 26 \
ccafb9mxwspqugtfrfymcn6f95s9lcntr4akcslpr58owp8hp65whs7i1kxxeegn879xs2dxp5nmhw4o2y5wnaw2p6dfmqgl259fopesfsrbm67800 \
c8xqf69xn7xwhlad9ddap5pxpzwfz7poohcedtr70w6gha9cc2tyqbx3dzt2dzmjc2e1dsgitq39qj2qy2zz0n35cm4kx11w2pycp0w3spnskkv3m5 27 \
-g7zgtw8v7f8ogtskjz9mz1oxsqvbc5exxq31shl3og4e1b7a0p3apu61624g99jfyw7mjnsl9ftcyn0g44wp94fxv5iotkhp0ur529xnfseqae0r640qqi0qo \
s1huxmaetolgwke29nckvoyyywhcoi6iodg0fv6pfdcto7k9txgv5q9icv4cyo2pg5wcxlkgcrtnvtjwjz5hww74d54zcvyn9mmjwz3pcdmankt93yanskzmv 45if8b @2j,1 lcabxu8muo7 \
1p1wtzbryj5ds @18,1 gt6stoodlku1q5p4gdfk @y,1 esdfm1r3bwkyhznzoyf27keyefhbv15mis4jk @r,1 gd5vt4vcrz3t0ajtylpubizsoomfxuaosq02y2bh1fmfb4hs0 @q,1 \
4spc8dizno5ea30mzdgbruqu0iw1l158v3kodi18neg31k54sgctqprf3cv9dlj91hkps0kdqrmrvuzpe37wz17f2vb6bcg0vo5gv5sj8hz4 \
rk3wg54cp8va3kwbu32x2lvcvhrzy8csj30wd3y6t0ej2w30r6df58tgmhkedh5pi5dl4116cvpcwox6moqxsfy31dsb2bd964eakb08jlqjaaxz4t9 \
2xosedeu89tpdi38c9c7icpn8t23yoxrwl4jxpssnahp3behkiuthtxd7v6ayvu81newmy26b8k0advd7kq24tgeciy8opdffu8qt7s99p3obdgscb3wxds \
2c4hksuv8h1sepp66sy1qn2wwwpg21ijk14c1blk4a42h0mothselh6sj2ld2w084chp2sspd2bgzngnpnxghqold3fey2nvxsvvnqxb414uvyqfrbuvzdqywl \
6gn2yybu0ky3z7ox2xf9nmuncds1mj1gi9hq0tiryqkjeudehuvvd1lizk5qvpjwnugf8cx7vxh32m1nr9uqfq5t6q1g5j7wdysr447pfamx1usbmduh58a7335khs \
2lobgkgyftfg1zmxpjm2chbg5sv0kwhq5o1f7oteo7iuj62dtbi8ty37oq4s9tak3b8sq6bddo3bbacx5setmlpx4uv85pbt1jwrk5v4h8wy4b07rdrswghntboari7yz \
5x1oeppebl5e4094kqd8njbq690iviun6l59itl7w3u6g5oli6s5c76c5oxy96jmyzftac5nevc4ecfleevk26ubook29efji9k6kefdc92odnsquzubajrnfxuws7wxdfzsw @z0,4 -ghlj7h @2z,1 \
-1jxaad 0 -n290t @2z,1 dnv7n @s,1 @8q,4 -7qycyl @8,1 -d762p 0 -11rfr 0 3fbs8n 0 @z0,4 @8e,2 @z0,4 @8e,e 4tfacm5ldz57a3tpx 3iv7tu0y2tebkiuww @8e,4 @z0,6 \
@32x,4 @3yp,4 1 2 1e 2 4qand 7fx28 @7z,4 86do5 @n4,2 1qzpmj @7h,2 jz2f @6,1 6 2fvo1 @zf,5 513tn @6,2 7anej @88,2 6km3p @8k,2 19yh 16v7k 1 sfty1 @6,2 vzqf \
ilsnk b 2euri7 @6,2 2ersk1 0 2 jyzn @20u,d @330,8 @z3,2 j @9,2 5ighmv @z9,5 @f,4 @yr,7 15 @13,7 @zc,3 2r88tm 1 a @zl,2 44ud7w 0 1 5 @10,2 @336,3 @32r,i 2 \
0 1 3y58a5 0 1 cl88nb @j1,6 @3,4 aelq07 @3k,1 -1629yt 0 -18nc41 0 a944h @e5,1 e8sqz @3a,1 3jjrz @a,1 -9tn25 @4,1 m 9 @c,1 n827il i -bbqjvlj psygcnc r \
88lclbzegdj cswb7ocijgg 10 -1uovfjot2h 3k0z44rh5ekg j 4br5iai6x565 6qmtvq3di4w s 71rkqa9iabnu968l a158az2gy69yq68 11 -symtzpaj6nm5xbf 3kzaoho0wryez28 t \
561ypyiup1m6hz8vmiwil 7ifg3fpme64sdslzur6e8 12 1h98h1c8m8o4pmhbhtln1p 57sq6dwsju9bpkv9wcvfvk 1k -17pj0f16yyeee5csg 51oq3pifm84tod2u5 13 \
lxancx0bqkik9pjj94qgoyx361w3oekd 2t8blsp1hos36f06sy746397yg0yec8a0 1l 15kmbymarvbafuyv9rmrgi4lkny3egw 62nqia54nt1mpdovz66qa9wvl4dl0qf 23 \
-6lnz8ur69lmdndq2c63wa8ntrzfak8w i7z7iufdzf4w452nxik6utqmrd4r279 1d -9o83rrmj21y6bw08zxr6ckv6r8xq8f1b4ljusagox5t3i80 \
4bne88k461q23gj6zlwrn3h430gxl266i8izwqozjffwe0b 1m 3bcl1chiebjeom18vcdbe5ypb3nsunlme3ue4fzfdkuvpc 3so1ygamz5wjeg9tudyx1u9rajqa676azbvlvds33vzwtv 24 \
7ysuh9782fwstm8zncjlvi0jocnxob8i1zx1d9l7dkw53b4 @6,1 1n izt0tbfzx0ax1exmqasmvpuxbncjigw406skmptp97jv9gs85xc \
1fnwspgd6v5qh3zymfyc3x1z627niq279it0vx92xwnazw4ja6jb 1w -12bvm3ptfiguq768u7vvmzgkn744iaw64j0yz5z3ulaqkao4rfam 0 25 \
-603itob7fyq2y42yqez2kdo2rl4wv0esaozo9ibsa1wpyquvju 0 1x -1a1ech6pqymc29n7lkdfsr8iwsrqridtzdixx7kz2bmqcgk0m0w15b0miy6yc \
1hblohuaj75b3hv83s6jjzok34t5utmbths4fxbda9eu134b27gt67jg7pofp 26 1kk17ttoq58s2niuj455p9xh62rf9wtyrfpfn4r2mzsk3e14iuppci2gyasqo 0 27 \
-15w65qj2pcwocpeln0wadkms4giqtqkk4ichza5o9q8ku7g33hqav419sx4fm5xdufo0 21le4ps5r0j5jn03p915b643x1orldzvjj1etc3xjv1c66gaz85lxfn1zdgvisivh0wv @1s,1 @1x,1 \
316o8vjiod 5c1go757q3uo @15,1 orpsy7h7mlpxquh34 @y,1 2uq9nioc4usdpjaokiujxbxri1zgqmf4 @r,1 fwdsh17spqr8cpwwk0wsk4oqvnacgjzpudux4nkzwfnjwu80 @q,1 \
zr2yfd4qabt8awbysprtr12lg0j7o95mkxvyys0flzui6s1lkj5s @j,1 awiqcrlaei6p9ga1i5iu9m7iz65bw66sq84r37hlq4378seaw28hnlv75b507pc @f,1 \
5mk4a3285cao97hn620bprfhdbl1e3agych0gonaqgag9jjujjnr7p7bv1jtwsvus81v6mtc 2k3iacm1qynjkhzp2lr1l0hngt26pafyzu26xx09ua85exjm040j0yei94yyc7vwvvy7s7s8vh \
5ladsnw6d43aflupxq249iwtpgnum220bou9i0thxsyoef5uwm69l6lmvuicynomyu2p506q996j5s @8k,4 @32o,4 gxiij 0 58itbb @ha,5 @32o,4 42bct @kv,1 4h0zdn @xc,3 @29v,2 \
1xtsap @3rs,5 27yxx7 @c,1 -7arubj 0 -6eu1wl @xc,9 8nuamiuqv8q9d8g71 @xc,3 p3yjh9 @ha,3 @h8,4 @32o,4 @a,4 2v 5k q 2 4dyzp @31r,2 @h1,3 kt5npj @h7,5 v5cb5 \
@6,4 4 5zosh @8t,2 vb325 @9,2 3piir @6,2 kavj7 @6,2 utl89 0 1 fetsn @9,1 b 2hhn3t @9,2 2hngq5 @1u6,d b h @fp,2 gjdgx9 0 1d @yr,3 1yisu7 @1hj,2 flj43 \
@2pg,4 x jx5r @a8,2 44ag2p 0 dtoaqj @b,1 -2d9li9 @a,1 5z70r 0 1f5p5v 0 7uqkd @8,1 1sygz @f,1 -9ob7p @6w,3 5z70r 1o9oh5q i -1gj5jdbb 2z57ii68 r \
85y1srkg9gdl dud9p576ukn4 10 -1c65orgog7z roqjeaedp5a8 j 4gzcw7od4b6y5 q1xqlx35ri68 s mmc8vw8s0z0jyqk65 3d6omuwx2804vukn4 11 -ijky9fufsz0gtw41b \
6qdd9ptu4g09rp5a8 t 5hglxnyp2i8t0p8sjq9amgn 6ythk9g4kec0kma0aszup6s 12 jb0z6hd8xmslpprn0rvzxyv 1jqjwi3l0j6o4ky82efytli8 1k -a2j1qwot5lgve4okxs \
1hx99ebh21oyspjk5wt 13 2abvmfk6qehvg2jiex62ikqrz4w6to5sx2n 9bie5fdvpxgzdbepd28rbyhtv5i1vc7a32o 1l 4ds1e8bj0uuy73sdvxpafn2c9kstuj0vsw \
kywdu7m8dcb7kyo32e1phwm473dm7igdox 23 -778zlf1qci7fvyy7ybxd24aamlv37cgt8g 0 1d -7gghnnitg6sbn8memrgh6terudhax41b8o7tybvyzr3czueio \
3i7e5tfsk5tsq5a3fmffe3kjwz4e7vlmj2xmrhg4wgsofy3oj 1m 2zgarq8oidmfrf9f7uqizxbi1zxp3xq9ai86c9ugbbr7ibxcg 0 24 \
66nbbh34boqpbbjignk2xdik20e2vnbjd8bzp4vrreyou7br4 0 1n zrkocejzchjwqckfz66fiqhmraukmv0g6kz2wzjydpnoye9syu6n4 \
2pyhk10adlwpu4sof4ehxjxs9kyax31b86uuh712t7k0hrz0attsbb 1w -1z68gtlvfehog5sjn74129noa6d3n24xnow0yt915uha3itq6mz0sp 0 25 \
-4lzh56qayvqv4jth6t13sdo64umu5pjc0q1ihtq4d7igq1f6j44 dzs8056mik3ovjix0mn4sk96if6papwglju2gfkz12uxea56otywh 1x \
-fr1m6v5jq2feijfmvc43ewvg5lpkldyk2h0246dphqx2ks6aj3m7nzauabma1k i7gr1fruk4tyvwhht9m9agwykox91js24gd49be40kzqh586p3orqsk5f20a39 26 \
j1y24066pwh4i6hw1wkbp0ei8z53659bgj5at6a0g9p0yvspx8fg5r5lt6ep1g 0 27 -sucigxsfq94bs0a2b303otq5wjxjekf6a9sz3fezfh99lfhtpzv0xzcyrm0llb9v4pla8 \
1doipxn2phloenmrezah3tjo34bgc6f5rk0uxb72zaf8kcvurm6c9hmbnuet7jc2ec7wjj u4u8kv @1x,1 enl87tv0zpz 1jdh2sksreakg 25nerxkubl5pmmdrlh 7nrj3jb2fm7o2pqby8 @11,1 \
2xv7mq1w1n14f0b5mhjocti4xr7xbevopvk @x,1 aain7c6ti67a7iyqb046z69utfktl7iy8e0izxrck6wpi2kkqo @q,1 1lz7f3yvz62o0tsbw2480x5jd2kv7x4ssi7svoyj8hwvjdslyi6nshs \
@j,1 15ch77btbe5xn7ix9ay5br5avd0ff6eh23ejzjz291pd8xcz6t3cwy8xqt1kp8rw8w @f,1 3ubx1w1dilb5w4yqyfbbdz8qyqwbce7r9rqe0dbn6048218nbxgbukbg0nxdmzvlihrtk19ts0 \
12grbmwgp2xp0pyraezmcw7afzrkxelilxoh5zduup9ft4o0ad1con6qpjdiu0ajgie67343s9np \
2cxdixxkouued30x625ixvomoo7s2qsgi3388uhdj679byi15vxofrg79be8vtf8buztpa1h9gurjk74 @6w,6 @2vx,2 3sd7x 0 4jqw47 @6w,7 @3h,2 pxy75 @33,1 1ngepn @a3,1 @6w,4 \
17l9kz @6w,5 3ppd4n @6,1 @6w,1 @g,1 @6w,2 @1es,8 3cfa45f8v063kskj @1nf,3 4vi49d @1ol,3 @2vx,4 @1nf,4 @39s,4 2v 5k 2x 0 @12q,3 ohvd5d 0 @2vx,a 3xrx5f \
@o6,4 6 5ukp3 @1o0,5 a292x @5z,2 kv94f @5w,2 78op @21b,2 juyjz @9,2 7mh5 @7z,2 1nkc7 @9i,1 b 2kfd8v @9,2 1a705j @2vu,i @fy,8 3 0 1 17 @c,2 5ighlx @9,2 7 \
@fd,2 7 @f1,2 @1f4,7 @3i4,6 @gg,a @3,l r @1yz,a @1zq,5 @1zw,3 @23k,6 q 0 1 7lusxw 0 1 1bnuvb @u,2 p @l,2 @218,3 @4ge,s @20t,11 @t6,4 @1id,6 4 @6,2 v @6,2 \
89oqdn @6,2 1r 0 1 n @9,2 5 @l,3 0 @20t,16 @3,3 1jl58r tro8w -2ge9dh @7d,1 57qf @7o,1 1k2hyn @4,1 1dqxx @oh,1 79mzf @4,1 -6gai3 0 m 9 15pvc xg6a3v i \
-1frrpddnn 2al9qaf7k r 3i1h3v2o99h5 7olf6y1sj37k 10 1ngbuem8u3 rnqpw7dnibk j 88xbo65c70tdp 157mc3bv6qchc s 1e5859cz7gpvb3ztz 7o189o1iy4g826yo 11 \
-n1h3x537739roa7j 86fpmb8tt75azxts t 93w2fwl1m777lmmmom46k4vn f0q7f72frqm2exp4eclq8u3q 12 kqj8tibf1mnrs8cv57tzmc 25v4t9db75ujct1lnnzo86n 1k \
-q7rrh5hbhg7gwsw270g0 4hgkt3xne7v4hc8umgonz 13 84n8fgnkhp41kmtnlmw83d56rciycb2vr9ir vciuppbbj6u2les80z501j6nsnqjh0kifits 1l \
jej42dfjjpu2htmf6uio8pmv3vtbwe2wfeo 1yj6f3tygy6dnu69i27293g5zjheptaa5gxd 23 -p8s26ytq0amg1uevoaux7muj20oq8bm0lq8 0 1d \
-17odww31cdn899yoll8mckcvtzkrm8re5c29vn3wj1rx7ulmo imv4gbdmxsyg2gkoe6mt2f3pyal8qgbzdirkftnclfl1qzsv 1m jrcxq0qddkes2t32d5h9lz82a5fe17l7z9w88q7s62o4pww0 0 \
24 1126z6rr4hqupxq91tu5ik49oqdedjyjhofi4i89465eybdc0 0 1n 2u9b2jzsnnlvr1y32yagek9a8rys5y7gkm151yt7myraj4wp2vc0 \
70m56ge9o359riiitons5ymo96vvj9wi3gquxkms0mm1usgsm00v 1w -aa3d7wgp5pdlodb0ohdxtbxclkbqn8f6j9sa0gxkbw4oqnay68bf5 \
dn722jvqsu48zi00lpy8rlc35vdzbh976qk85a4ah7yvlvcnms1oa 25 -2xiyd63eyun65y40rhs6kl3uuzh672kztys26jipou4zwsqhnib \
6tlj19xvef24hr00auz4dso1kxoznqmllda42n258lzfsxobte0u5 1x -4jybg0xqc4glutlteavrhma6n8ffxr69m3u1deaa4u43wk4gwudv174ln2gg \
5hpkoz46f6zv4hcqc1hi2nu4m38q8bie6rno6ik42twd53cgw0rpbcgkmmll 26 1tnsb4uzuaojuvzyy7dovwhspfaias8k69vbje37b8p8sgvksiwc7pr7olqw \
1twiwbpe52bydhs8s0hu0vy1jd2wqru4q97w266pcxysdp45mo98fs5ivjj7 27 -1aikus6ogoxjh3v1isp08gg2o5iwvort33ztpgk6nprohjh6vho8isimbt6nn44y12c9 \
2d71pgcmp0vas8l8w2z67ebli1v21id43nkt9bl10kzgp5hm5fnuzzk0aihdo7vo9bun @1s,1 @1z,1 3pixhkv8vw3 fd6udw3l26f4 @15,1 adz111dnp0gmetv5z51xc @11,1 \
cogsfmfphboxcr905vj5elfwsqj6dblxp2ww @x,1 1zs9semnyvrushbs36a4drl4elbh9h3n5z8rtfqmbp4kx80t8g 1d4b096rvom0wcllnrsmh5qepsc74qxbio980j0fg4eaczj9ka061 \
uthjjr83r48fyylu2r57k2nca5lzfpwq141m7ada7v4z37ke2vt34 @j,1 8vvi8xz6hgmysqc7kkt2k9jcx7zpfqfy4nwz2tluejklpvvdku4n0ajygp97a4g @f,1 \
6rebbc3t0jbkh2cyh0sgiv7pkuycehzcvxgcgx6ow5avvf89ysxx6uk06q318rfq4pn1as5c 7z74tk54bt6zi7xaf67kjlnbm1xwu27ftajgwdz46tftm01k401eiyjqkmfettz0gloxu7z1oqp \
hz9zkxepiysf8lj0la24scg2ry3faqn8md4mnp7wq47pyjma2hrwgj1z5cl29mjg6jze39ba1fpm134 @2u6,4 @1s9,2 @t9,2 -1tmjp3 0 289459 @2t0,3 0 @t9,3 @ak,2 -foqwh 0 @dh,2 \
@df,2 @dj,2 @dh,2 @3wc,4 @dh,e 3ircds3hbrhk4c5j @dh,5 @d7,4 @dl,4 5b @4rs,5 2p 5k 3r 1 @ip,3 nulrh @2es,8 11zsdj 0 2 bz3gv @1h7,2 @dh,3 @c,3 @dh,3 cueqv \
@6,2 r6k15 0 1 62zpv 0 1 3lf8t @dw,2 cyarz @2n,2 pwljf @1sf,2 2albo5 0 1 2alzr3 @km,d 1 @34w,2 4 @c,a @36z,b l 0 1 1v 0 1 44u8a9 @36b,2 9sd @l,2 1 79dte \
1 t @4pa,5 5 @c,2 @4pj,3 @36z,1w @3,8 @d5,1 @3ah,b @3,3 @f5,8 @2fa,3 b 0 @2y3,4 q @c,2 29 @6,2 89oq6z @6,2 1x @6,2 t @4w1,5 8 @6,2 b @fe,8 @2yc,a @1o,6 \
@2i,d @3c,r @2ul,a 9 @9,3 @8i,2 2fhh2t @c,2 boeint @9,2 n @6,2 h @6,2 9 0 1 3 @r,5 @2ul,3 @69,4 @2uo,1g hktmk9 @18,1 -27n8il 0 -x5v7 5yc1s 20mw3 ntc74 \
30f7n @u2,1 7zt4h @1r,1 -7dgod @tg,3 -4ltbz 1zjhtn i -c39j6dt m2wm1bk r 9yz6vsdsph5 kjh8jt1qj7k 10 -lzucf 4kbtwegdw9og j 1h5ahs1 18aaocps s -5q5lf2d53f1 \
5pzncig3rbsw 11 -i8ovfojz0st 533or4ebcahog t 4nx6gw9jhsi2dkf3kld 5ctu1a7osadl8vphhr0 12 -iwt6fjyzjty4xprxhkp 4reip52u1582vw6njs00 1k -psujxpo4w39q0w \
5ra5jw7mxj6rjfr 13 fct3d6kregsvsm0ekqgs2p9olpy4p 8e96h0z75264mr4x6hlhzo1wkii0kg 1l 29wqx2su6a0kgwpudmgwnw8003rlw 9g1bs5llj6xw7lj1bssoqmk552t9n 23 \
-375oiw303gsauyzmq1r79couyiw00 0 1d -86yqi654vdb1bkuwp1xs8ua32qlj81fiuqscdr7bkqy9s vwkci4b8vawq35jjic3vj09z71gukh0d4djeuskjb4vgd 1m \
-2ohisx1hzjo99l5yo8l1t298zpkqqi3mw6aczzqu0hfcw 0 24 12tqb8e0oveldsden6qcw73dzrxjxfw5l46y2uc2pxcsg 0 1n -1hvucpavkn0x1twrn7y2w0f6go41272ryly8e96bo4rkg91j4 \
1rvs6zvh38tj44gcdpaoyiox4dspm20btxdcqnioqwec5plibj 1w -fxi0f3guz46tjs5o947im9b7g8o9is48u7nqq9rqiimouxkycd \
14tb0gx3x2mv7mufwr5ty1xx5stcd3a7k4bj510xt6p5rncqpd5 25 -1ghmtxxt5w4es4qa72f03k3dd938vcj7mr2a5rb9fbxbwpua5j \
3pkmy9jzqf63ysy690j33g6acfrb0aqva7ldjq9mafdm5e8z17 1x -5avtdwjh0vp7bf9r4adyzbm56stpemk98pjmkajkhkuev5krlxo8vf6rwzw4 \
5t0fqzjcxluwhuzpgeaiv5vf9oqq4k9jqiefm1lmldbt4dvxk1v91xapjapr 26 6azkigqqlc5jorkxx9zelyjhn7km8ddd84vzrjzqf8l9b5mta3g48y7e7e68 0 27 \
-278voff5rn2ii25yofr8yl1rub17m2owltkmup9nmqmocoit4nh90dzodnd3yzv1cuam 3lvkkoi55adtrw0fiv8gpu0ybzpfowxj7b6bquxh64q53l54kkt34wazuu6qojmtzath @1s,1 @i0,1 \
1dtl0eb 87shtithta8 @15,1 fp4pqdkmk5poc1s @11,1 1l86r52d4uuroa20zk9ubj6oqt4w00 @x,1 ajs4g4phs1kombnyhaqvf0mhiuksfe18tucmzthpcgpwcg @n,1 \
enn62epcrwm7lfftr5bmnumfddjt5sppe3qqzrr951a795vl8n4 @j,1 dhcoa4gkk9po0yw0iz0a8ca5n1mzgr15grjx29fkfx9tvyj388qza38dc2eww @f,1 \
9e6hh0opet9ldmun64okiiuprollygy85dl4bua61mytoaiq7jzo8ury27bsb7g2ode3g8w0 ijfag6ieiqcwpbw33efoc73cwe6w7l8cw9t5dupy32aigiwfybrbmay9z940sretd3gdyzv7xxj \
154477yn441dsycxrxumbtdrbn1ok3lrt1plll7jk4fkowpg4upcqrp7f44j2ma6as3c9poqewebgb9c @t4,4 -5kuhz 5yc1s 1djue7 @2l,1 40nnv @d7,1 1vxfal @4ry,5 -eha4dn @6,1 \
fsik1 @a,1 1vw32d @4,1 3kff5b @2gp,3 @fv,2 9jnp evu4g @4ry,4 5a3a9 tro8w -gcldo3 @g,1 -egaxnz 0 -77imoultqsh cog1e0d4mw1 afhnsau40lc 0 109i6w6xgegngxcqz \
15xr6aw30ot758irk 30sikoksd7dyes28x 5torvigf3g1zq6lts 1k0ltkidltxfrlggl @4,1 2xbhlz2kudbdyp8sg 51biygyna0b9cmrqv br281j @3pd,3 @19a,4 @106,4 5v 0 @a,2 5t \
b4 1r 2 l9i68b @fe,5 cab1x @ta,2 huabgz @9,4 6 @328,4 @f,2 886ph @6t,2 w210t @f,2 48zll @6,2 ckgpf 0 1 fcxrz 0 1 32kw5 @3i,1 7 1moil @1xi,2 llmwr @r,2 \
h7i6b @6,2 @fw,b 7 @ta,9 5 @sm,2 3y88o1 0 1 4bghs7 0 @3m1,5 @l,3 @4b8,g @3,3 @288,8 @2qi,5 f 0 1 d8jvu9 0 1 1nesiv @c,2 j @c,2 7 0 @1ip,8 @3,3 @pj,d p \
@1u,4 @23,2 8 @vd,2 2r88td @vp,2 3 @2c,3 @l,3 @2f,d hayg6d @4h,1 -xmzd 7fx28 hsj2f @43,1 5b2d7 @4e,1 7gxdt @4a,1 j51of @4u,1 -6n4p9 0 q 9 2gync3 220mvzg \
i -as2gnpkr i9xngb28 r euu5c5zd1rc5 y047cmoxnh8g 10 -t855",
  "4i0k154cxa8 19 8mke9o9toiwlg2hfka633dwlw6lf 1u7qxgw3vmdf3omb2a9xxq62271zb4 j apsiwdydcpusd 1zohu14jw970g s 39g04l17tjrbrw7xvl iitmopnac7lk94t8g 11 \
-9zs5im6eiqd 4619lrdc85b5ggds 1a -454b9m5a2n2z7yh0sd1zv5aknuc1tg0dv9 77pbywp2z7vpnqzy2g58gunan5fs3zvv28 t 7zpa5aoqk8xyvzw39jnupj3 2133oritvdae9mgvbz15yyaw \
12 -dnzaui5qah0f9nc47jkm3nx 10jjudrexon74t8fnzikzh5g 1b 1n1glc40a64mqcpeqo89nndn4zmyuyssv34ddn6qr 3yblm6v6p3mametdnda1y5xa8pm668bj6dlaq86g8 1k \
-frczzqagbig2dk2lukg 13a5nxx4axww1bejfc3p 13 -4khhz0pfdr1lqrh38vad4sovlfdjlts45rqp e6wnv5fo0smvv25nrl433oj99n5udh1gqe9l 1c \
5lkm6vc32yo1u2p96ikun1bcjf58h7s6na9b4ms5s2xzgbwect1y8 97msz59g9tz5p3izsxduravzomx5hurczspg3gdr56u9cnyqf7ftv 1l c3w0aed2sz9mzsorx3na99ewsnyezk7hvcw \
4qavydt809jmmcpvx71d186f37py4hohksr7 23 -ar581ecxadsyma3op766br9mev20pemiycxs @9,1 1d gph2wlg0z63jje031hbau33zq9ajxsuaglyuursyr9i49u18kgxye56qprh9n6a6i \
4325060rusnla0g1dxvpc3o0xwsggpy0els4tkfd7dpa0ph4dkc4v3pikk7tk2gygb 1m -1uorjw4j4lzhocd906ma0xxe1a1l71q353aj9u55uru37nbg3 \
8e2pp1adou4nbw1cgfhyc2oarscsxpacfi9ki773vumu6uuzw 24 -igqytkc60qcp3epzfvfflcucnq0e0clehemognzqqnstcota 23iof9blf7j5tz0c43vhl0o2oy378fbl3vke4jsryynpjppqz \
1n chp6cft75qi6713rin8jo0cg1pyfboy5mmg0b1tn2h5hede7s1vc6phjt03wbwijcy2hvhbfoq524fy5tlo1eyzd18d4d4gjr4 \
10y75iptqed12xnbz1mk030iyvt7f3ueoki3107828taq423llm74f6wozlfatwxcf1hjz7iz3pzym2ltftwyjcgoezw37c26px 1w \
-pbihn41le8dupyff6r4nu2xr40faztai4dzgw93d8qdiw9ashc3ny1hmk79jxn1mgtuobqt40zob7ywjvmzham12nixuj7bnr4 0 25 \
-xp4yh0k8v6hupvcl2gm5rc92lw1e99drfsjw8sprmvvmple3xf2reeor8d6c7x44wjcxtes9ei6sfn98ki0u4ez5heoq5ts \
cbedu8lwssccz7rzojio106bmlqh1a4w6u10c2eoqxrkpcp777edh2awbv53lyz450hunqibp8nzjcv9t9yzig5k4zyp2g0q8n 1x \
-28ekcdx2ps75zhgujc8kjwf8ve9hsswwxg7rupw7qfrywd7bjfftwerkyaos6p2tboertprab0boblikjg17hca9ffznw6xm8nclgm27gao \
2h69uovbp4gsa4onw2livdhoxk5ha9eqvjydqrvvno4vgxxyvm0fzkc3yeegba4kkz1q4hsgqnldntzy29xt5tj7zpize82ievmel8fgiet 26 \
2imr50drdxjhmlx409wspxgs5huwdizzpncwp4mu1hivbhut0htizcdwjwg4srmubdyq4owyn782wg2i3e81r45kj18j42ik18cu4b14qq0 0 27 \
-25ha9hzbu4qtxlxqtks3t5evck10b3hn1cvcfl9hyg4gl84a5ncir0901mwck6le1aozb50r77c65rp3ngtkkluhme6d37fj4ipxfqdzwdvypa4zdc \
3jpjli2nmtu2xfpf6otmg1nezaiddbi973p6f16pp62spf68ym1m6tndrfadvti2u2ada5vtcj1paf9m6tv78gczixi9apaz56bevjzjv2qcrfl44n ii5pzv @2l,1 82b0885u6fn dlna51vknshs \
@18,1 84pg8a2m7tuqyq41j7y8 @y,1 4rdpt574apqeqqlthqm4s18jzke64w8xprkzk @r,1 pe10qohkx545c4vtsnv7np0womz4g7mhs2jkb2x1yqhtokoao \
32ulgk5h77338sxzx4vo091kwnfm9bj81pi930lo6qfw6c6assuld9kq2ys9whqs194gnxmkxb5zvu7tgbhqvm1e18zo9m06k5r \
1dz4cl6onhm7ikhpbddugmpmi6k8vcg334rupdjjf8t8kh0rnchzffr1ghvl2foeuoe7p36v2ineyhlyf5x5efay5gvh7crra58g @j,1 \
kslxpe3vf9ym4guy4kzwcuvw04i4rhi81e2gec9lpog00bjoa2nizkwedwyrxyi4jd18n7qjp6lrgu3829pm0hn7ev80kn4nuqoc38w44fb8qo @f,1 \
9er2s12rsymsjrq5tuh6l8rh519nz176wjko4xvnftzc91um4anq5s4zgz5y2euospvqwswjnuydw4w982ywe48wjwhi9sk0zczrkmwgrb3fuk0dxtb7y8 \
bsd86e27fwm8coq07fcddprta79mutgeder8gt1nrwmsfjyscegdp52blibv4bfc5wuqqkytrnjexv2ufwo6tsd0g58y00clath041lnv78f8r57kl4kezax5 \
qy9zimgbxilgt5wezsuagk507re32ku7tjs5ah95yti77kwtgx78bbd6902vcolom6a4nobtosx6im8sc26h5rgi2rb5zbju8mn93yj09hrlezjuop7ovqzqv1hxc @ab,6 -fsik1 @35,1 3pah7 \
@31,1 3o7pf @3zo,5 @ab,2 -1djue7 0 1fi389 0 1c5eod @3h,1 @529,a 1z8s7r @i,1 @ab,1 0 @ab,2 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk \
5amfffguvtmkerf 9m6cnv4zsomv1ts 4ri2msnvb605wkt 3ugxv59749uqtj4 1izrb9ovcd1r0bx 3j2yaab8l7r1lua m9bsn5 @529,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0376Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0376Rows : Rows :=
  SourceModel.build half0376Geometry HalfCapacityData.lines
def half0376 : Input :=
  mkInput 125 1 .bound
    (23310471484524702752829381227486533763472568025808908731719005522711275739533 /
      131105875530477719525826608462518544347445240092507000000000000000000000000000)
    half0376Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0377Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0377Rows : Rows :=
  SourceModel.build half0377Geometry HalfCapacityData.lines
def half0377 : Input :=
  mkInput 125 2 .bound
    (566925299584822534054067527473738673326160892122183488557037489716741948385199 /
      3146541006438383265182695073170958722112668910832563000000000000000000000000000)
    half0377Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0378Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0378Rows : Rows :=
  SourceModel.build half0378Geometry HalfCapacityData.lines
def half0378 : Input :=
  mkInput 126 0 .bound
    (15622411024838384819456557909487418461763831 / 83333332750000001000000000000000000000000000)
    half0378Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0379Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0379Rows : Rows :=
  SourceModel.build half0379Geometry HalfCapacityData.lines
def half0379 : Input :=
  mkInput 126 1 .bound
    (1594900827842078027529517616765429903642142813491874830139331793511326397917173337 /
      8900403699521498817135776614938492762985992424874681150312500000000000000000000000)
    half0379Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0380Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0380Rows : Rows :=
  SourceModel.build half0380Geometry HalfCapacityData.lines
def half0380 : Input :=
  mkInput 126 2 .bound
    (16218620871096645082460479008820837589020953711150935787651150352873455549647141273 /
      89004037618243249718979769649733600586416893135122449202500000000000000000000000000)
    half0380Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0381Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0381Rows : Rows :=
  SourceModel.build half0381Geometry HalfCapacityData.lines
def half0381 : Input :=
  mkInput 127 0 .bound
    (1009251072484662581993598846421037031550057 / 5434782635869565250000000000000000000000000)
    half0381Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0382Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0382Rows : Rows :=
  SourceModel.build half0382Geometry HalfCapacityData.lines
def half0382 : Input :=
  mkInput 127 1 .bound
    (5047111669318966484873608150732847866214577716102389 / 27777777749999999888888889000000000000000000000000000)
    half0382Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0383Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0383Rows : Rows :=
  SourceModel.build half0383Geometry HalfCapacityData.lines
def half0383 : Input :=
  mkInput 127 2 .bound
    (45676389748234707922517522413580500384382227 / 249999998750000001500000000000000000000000000)
    half0383Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0384Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0384Rows : Rows :=
  SourceModel.build half0384Geometry HalfCapacityData.lines
def half0384 : Input :=
  mkInput 128 0 .bound
    (1695295481732536716176049575875271561732994456400273 / 8928571321428571821428571000000000000000000000000000)
    half0384Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0385Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0385Rows : Rows :=
  SourceModel.build half0385Geometry HalfCapacityData.lines
def half0385 : Input :=
  mkInput 128 1 .bound
    (8493328348889796697018918094087713497200399437957707171041921936611734519787154799419 /
      47674863829264624853044994538654933003297202238141048156589000000000000000000000000000)
    half0385Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0386Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0386Rows : Rows :=
  SourceModel.build half0386Geometry HalfCapacityData.lines
def half0386 : Input :=
  mkInput 128 2 .bound
    (352395444774311352083660967399520499440172608822070297330630712381839 / 1966588117224460807893597756005706912153098750000000000000000000000000)
    half0386Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0387Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0387Rows : Rows :=
  SourceModel.build half0387Geometry HalfCapacityData.lines
def half0387 : Input :=
  mkInput 129 0 .bound
    (778303089188804552992624487301903396663487 / 4166666637500000050000000000000000000000000)
    half0387Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0388Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0388Rows : Rows :=
  SourceModel.build half0388Geometry HalfCapacityData.lines
def half0388 : Input :=
  mkInput 129 1 .bound
    (89170596543284807483151163282877447 / 499999999000000000000000000000000000)
    half0388Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0389Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0389Rows : Rows :=
  SourceModel.build half0389Geometry HalfCapacityData.lines
def half0389 : Input :=
  mkInput 129 2 .bound
    (3753341651650273005016364975874455090865898339867399 / 20833333249999999916666667000000000000000000000000000)
    half0389Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0390Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0390Rows : Rows :=
  SourceModel.build half0390Geometry HalfCapacityData.lines
def half0390 : Input :=
  mkInput 130 0 .bound
    (8079387998827552623465160861584380556400909 / 41666666916666667000000000000000000000000000)
    half0390Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0391Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0391Rows : Rows :=
  SourceModel.build half0391Geometry HalfCapacityData.lines
def half0391 : Input :=
  mkInput 130 1 .bound
    (4034222748483408697698468504498091082745857966950072533519317554381027 / 23247099085881806061204076480099736235976187000000000000000000000000000)
    half0391Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0376, half0376Geometry⟩,
  ⟨half0377, half0377Geometry⟩,
  ⟨half0378, half0378Geometry⟩,
  ⟨half0379, half0379Geometry⟩,
  ⟨half0380, half0380Geometry⟩,
  ⟨half0381, half0381Geometry⟩,
  ⟨half0382, half0382Geometry⟩,
  ⟨half0383, half0383Geometry⟩,
  ⟨half0384, half0384Geometry⟩,
  ⟨half0385, half0385Geometry⟩,
  ⟨half0386, half0386Geometry⟩,
  ⟨half0387, half0387Geometry⟩,
  ⟨half0388, half0388Geometry⟩,
  ⟨half0389, half0389Geometry⟩,
  ⟨half0390, half0390Geometry⟩,
  ⟨half0391, half0391Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0376_accepted : GramData.Row.Accepts ⟨half0376, half0376Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0376_check : half0376.check = true := half0376_accepted.1
theorem half0376_source_check : SourceModel.check half0376Geometry HalfCapacityData.lines half0376Rows = true := half0376_accepted.2.1
theorem half0376_box_check : SourceModel.checkBox half0376Geometry half0376 = true := half0376_accepted.2.2.1
theorem half0376_geometry_check : SourceModel.checkGeometry half0376Geometry = true := half0376_accepted.2.2.2.1
theorem half0376_role_check : RoleBinding.checkInput PartitionData.boxes half0376 = true := half0376_accepted.2.2.2.2
theorem half0376_source_rows : half0376Rows = SourceModel.build half0376Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0376_source_check

private theorem half0377_accepted : GramData.Row.Accepts ⟨half0377, half0377Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0377_check : half0377.check = true := half0377_accepted.1
theorem half0377_source_check : SourceModel.check half0377Geometry HalfCapacityData.lines half0377Rows = true := half0377_accepted.2.1
theorem half0377_box_check : SourceModel.checkBox half0377Geometry half0377 = true := half0377_accepted.2.2.1
theorem half0377_geometry_check : SourceModel.checkGeometry half0377Geometry = true := half0377_accepted.2.2.2.1
theorem half0377_role_check : RoleBinding.checkInput PartitionData.boxes half0377 = true := half0377_accepted.2.2.2.2
theorem half0377_source_rows : half0377Rows = SourceModel.build half0377Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0377_source_check

private theorem half0378_accepted : GramData.Row.Accepts ⟨half0378, half0378Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0378_check : half0378.check = true := half0378_accepted.1
theorem half0378_source_check : SourceModel.check half0378Geometry HalfCapacityData.lines half0378Rows = true := half0378_accepted.2.1
theorem half0378_box_check : SourceModel.checkBox half0378Geometry half0378 = true := half0378_accepted.2.2.1
theorem half0378_geometry_check : SourceModel.checkGeometry half0378Geometry = true := half0378_accepted.2.2.2.1
theorem half0378_role_check : RoleBinding.checkInput PartitionData.boxes half0378 = true := half0378_accepted.2.2.2.2
theorem half0378_source_rows : half0378Rows = SourceModel.build half0378Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0378_source_check

private theorem half0379_accepted : GramData.Row.Accepts ⟨half0379, half0379Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0379_check : half0379.check = true := half0379_accepted.1
theorem half0379_source_check : SourceModel.check half0379Geometry HalfCapacityData.lines half0379Rows = true := half0379_accepted.2.1
theorem half0379_box_check : SourceModel.checkBox half0379Geometry half0379 = true := half0379_accepted.2.2.1
theorem half0379_geometry_check : SourceModel.checkGeometry half0379Geometry = true := half0379_accepted.2.2.2.1
theorem half0379_role_check : RoleBinding.checkInput PartitionData.boxes half0379 = true := half0379_accepted.2.2.2.2
theorem half0379_source_rows : half0379Rows = SourceModel.build half0379Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0379_source_check

private theorem half0380_accepted : GramData.Row.Accepts ⟨half0380, half0380Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0380_check : half0380.check = true := half0380_accepted.1
theorem half0380_source_check : SourceModel.check half0380Geometry HalfCapacityData.lines half0380Rows = true := half0380_accepted.2.1
theorem half0380_box_check : SourceModel.checkBox half0380Geometry half0380 = true := half0380_accepted.2.2.1
theorem half0380_geometry_check : SourceModel.checkGeometry half0380Geometry = true := half0380_accepted.2.2.2.1
theorem half0380_role_check : RoleBinding.checkInput PartitionData.boxes half0380 = true := half0380_accepted.2.2.2.2
theorem half0380_source_rows : half0380Rows = SourceModel.build half0380Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0380_source_check

private theorem half0381_accepted : GramData.Row.Accepts ⟨half0381, half0381Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0381_check : half0381.check = true := half0381_accepted.1
theorem half0381_source_check : SourceModel.check half0381Geometry HalfCapacityData.lines half0381Rows = true := half0381_accepted.2.1
theorem half0381_box_check : SourceModel.checkBox half0381Geometry half0381 = true := half0381_accepted.2.2.1
theorem half0381_geometry_check : SourceModel.checkGeometry half0381Geometry = true := half0381_accepted.2.2.2.1
theorem half0381_role_check : RoleBinding.checkInput PartitionData.boxes half0381 = true := half0381_accepted.2.2.2.2
theorem half0381_source_rows : half0381Rows = SourceModel.build half0381Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0381_source_check

private theorem half0382_accepted : GramData.Row.Accepts ⟨half0382, half0382Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0382_check : half0382.check = true := half0382_accepted.1
theorem half0382_source_check : SourceModel.check half0382Geometry HalfCapacityData.lines half0382Rows = true := half0382_accepted.2.1
theorem half0382_box_check : SourceModel.checkBox half0382Geometry half0382 = true := half0382_accepted.2.2.1
theorem half0382_geometry_check : SourceModel.checkGeometry half0382Geometry = true := half0382_accepted.2.2.2.1
theorem half0382_role_check : RoleBinding.checkInput PartitionData.boxes half0382 = true := half0382_accepted.2.2.2.2
theorem half0382_source_rows : half0382Rows = SourceModel.build half0382Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0382_source_check

private theorem half0383_accepted : GramData.Row.Accepts ⟨half0383, half0383Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0383_check : half0383.check = true := half0383_accepted.1
theorem half0383_source_check : SourceModel.check half0383Geometry HalfCapacityData.lines half0383Rows = true := half0383_accepted.2.1
theorem half0383_box_check : SourceModel.checkBox half0383Geometry half0383 = true := half0383_accepted.2.2.1
theorem half0383_geometry_check : SourceModel.checkGeometry half0383Geometry = true := half0383_accepted.2.2.2.1
theorem half0383_role_check : RoleBinding.checkInput PartitionData.boxes half0383 = true := half0383_accepted.2.2.2.2
theorem half0383_source_rows : half0383Rows = SourceModel.build half0383Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0383_source_check

private theorem half0384_accepted : GramData.Row.Accepts ⟨half0384, half0384Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0384_check : half0384.check = true := half0384_accepted.1
theorem half0384_source_check : SourceModel.check half0384Geometry HalfCapacityData.lines half0384Rows = true := half0384_accepted.2.1
theorem half0384_box_check : SourceModel.checkBox half0384Geometry half0384 = true := half0384_accepted.2.2.1
theorem half0384_geometry_check : SourceModel.checkGeometry half0384Geometry = true := half0384_accepted.2.2.2.1
theorem half0384_role_check : RoleBinding.checkInput PartitionData.boxes half0384 = true := half0384_accepted.2.2.2.2
theorem half0384_source_rows : half0384Rows = SourceModel.build half0384Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0384_source_check

private theorem half0385_accepted : GramData.Row.Accepts ⟨half0385, half0385Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0385_check : half0385.check = true := half0385_accepted.1
theorem half0385_source_check : SourceModel.check half0385Geometry HalfCapacityData.lines half0385Rows = true := half0385_accepted.2.1
theorem half0385_box_check : SourceModel.checkBox half0385Geometry half0385 = true := half0385_accepted.2.2.1
theorem half0385_geometry_check : SourceModel.checkGeometry half0385Geometry = true := half0385_accepted.2.2.2.1
theorem half0385_role_check : RoleBinding.checkInput PartitionData.boxes half0385 = true := half0385_accepted.2.2.2.2
theorem half0385_source_rows : half0385Rows = SourceModel.build half0385Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0385_source_check

private theorem half0386_accepted : GramData.Row.Accepts ⟨half0386, half0386Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0386_check : half0386.check = true := half0386_accepted.1
theorem half0386_source_check : SourceModel.check half0386Geometry HalfCapacityData.lines half0386Rows = true := half0386_accepted.2.1
theorem half0386_box_check : SourceModel.checkBox half0386Geometry half0386 = true := half0386_accepted.2.2.1
theorem half0386_geometry_check : SourceModel.checkGeometry half0386Geometry = true := half0386_accepted.2.2.2.1
theorem half0386_role_check : RoleBinding.checkInput PartitionData.boxes half0386 = true := half0386_accepted.2.2.2.2
theorem half0386_source_rows : half0386Rows = SourceModel.build half0386Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0386_source_check

private theorem half0387_accepted : GramData.Row.Accepts ⟨half0387, half0387Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0387_check : half0387.check = true := half0387_accepted.1
theorem half0387_source_check : SourceModel.check half0387Geometry HalfCapacityData.lines half0387Rows = true := half0387_accepted.2.1
theorem half0387_box_check : SourceModel.checkBox half0387Geometry half0387 = true := half0387_accepted.2.2.1
theorem half0387_geometry_check : SourceModel.checkGeometry half0387Geometry = true := half0387_accepted.2.2.2.1
theorem half0387_role_check : RoleBinding.checkInput PartitionData.boxes half0387 = true := half0387_accepted.2.2.2.2
theorem half0387_source_rows : half0387Rows = SourceModel.build half0387Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0387_source_check

private theorem half0388_accepted : GramData.Row.Accepts ⟨half0388, half0388Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0388_check : half0388.check = true := half0388_accepted.1
theorem half0388_source_check : SourceModel.check half0388Geometry HalfCapacityData.lines half0388Rows = true := half0388_accepted.2.1
theorem half0388_box_check : SourceModel.checkBox half0388Geometry half0388 = true := half0388_accepted.2.2.1
theorem half0388_geometry_check : SourceModel.checkGeometry half0388Geometry = true := half0388_accepted.2.2.2.1
theorem half0388_role_check : RoleBinding.checkInput PartitionData.boxes half0388 = true := half0388_accepted.2.2.2.2
theorem half0388_source_rows : half0388Rows = SourceModel.build half0388Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0388_source_check

private theorem half0389_accepted : GramData.Row.Accepts ⟨half0389, half0389Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0389_check : half0389.check = true := half0389_accepted.1
theorem half0389_source_check : SourceModel.check half0389Geometry HalfCapacityData.lines half0389Rows = true := half0389_accepted.2.1
theorem half0389_box_check : SourceModel.checkBox half0389Geometry half0389 = true := half0389_accepted.2.2.1
theorem half0389_geometry_check : SourceModel.checkGeometry half0389Geometry = true := half0389_accepted.2.2.2.1
theorem half0389_role_check : RoleBinding.checkInput PartitionData.boxes half0389 = true := half0389_accepted.2.2.2.2
theorem half0389_source_rows : half0389Rows = SourceModel.build half0389Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0389_source_check

private theorem half0390_accepted : GramData.Row.Accepts ⟨half0390, half0390Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0390_check : half0390.check = true := half0390_accepted.1
theorem half0390_source_check : SourceModel.check half0390Geometry HalfCapacityData.lines half0390Rows = true := half0390_accepted.2.1
theorem half0390_box_check : SourceModel.checkBox half0390Geometry half0390 = true := half0390_accepted.2.2.1
theorem half0390_geometry_check : SourceModel.checkGeometry half0390Geometry = true := half0390_accepted.2.2.2.1
theorem half0390_role_check : RoleBinding.checkInput PartitionData.boxes half0390 = true := half0390_accepted.2.2.2.2
theorem half0390_source_rows : half0390Rows = SourceModel.build half0390Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0390_source_check

private theorem half0391_accepted : GramData.Row.Accepts ⟨half0391, half0391Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0391_check : half0391.check = true := half0391_accepted.1
theorem half0391_source_check : SourceModel.check half0391Geometry HalfCapacityData.lines half0391Rows = true := half0391_accepted.2.1
theorem half0391_box_check : SourceModel.checkBox half0391Geometry half0391 = true := half0391_accepted.2.2.1
theorem half0391_geometry_check : SourceModel.checkGeometry half0391Geometry = true := half0391_accepted.2.2.2.1
theorem half0391_role_check : RoleBinding.checkInput PartitionData.boxes half0391 = true := half0391_accepted.2.2.2.2
theorem half0391_source_rows : half0391Rows = SourceModel.build half0391Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0391_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0376_check, half0377_check, half0378_check, half0379_check, half0380_check, half0381_check, half0382_check, half0383_check, half0384_check,
    half0385_check, half0386_check, half0387_check, half0388_check, half0389_check, half0390_check, half0391_check]

end DiskCovering.N19.Hexagon.GramData.Block022
