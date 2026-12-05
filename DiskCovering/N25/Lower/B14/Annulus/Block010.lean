module

public import DiskCovering.N25.Lower.B14.Annulus.Shapes
public import DiskCovering.N25.Lower.B14.Annulus.Codec
meta import DiskCovering.N25.Lower.B14.Annulus.Shapes
meta import DiskCovering.N25.Lower.B14.Annulus.Codec

@[expose] public section

namespace DiskCovering.N25.B14.Annulus.Block010

open _root_.DiskCovering
open Classification.B14AnnularForm (Row PublicBlock)

abbrev accept : Row → Bool := Classification.B14AnnularForm.check
abbrev blockSize : Nat := 27

private def payload : CompactData.Payload := ⟨5181,
    "4j39pwt 4bwhvj2 47ijml1 3tmlby9 4orotf2 4g5uqx6 4gew7n1 44trgem 4d1q2v5 47414zi 3sojpaq 4n53ns7 4gbz2s5 455r03u @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 \
      @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 @l,1 1p68t8 -1yzl1s -1qnvq @1,1 @3,1 @5,1 3uxdpf 3c5bqu -32qj3m -9l7t4 @1,1 @3,1 @5,1 @7,1 22wifm5 245jzmu \
      t6sd71 23d72unlk1h tdaffdx6ep svx2iy1dui 1uvagx1 17qnqak 1yuigb7 12dxq4364ct 14o5l25xgpc 1q6cswia9va 26nalbe 206nzyj vlvabw 223v3jvfgmq \
      ts6royfy9k wg620qcsxk 20fwh31 22s4e4n 363bayx 1ddc1y6z2n1 25r7nid2hnh 23bn4lkg4j3 2mzu4b0 1p2aqhr 2rnol9m 1i0tjof72mh 1ko9ttx4q7n 2g6014ef0w8 \
      @5,1 @7,1 @6,2 @5,1 @7,1 @g,1 @i,1 @k,1 @h,1 @j,1 @i,1 @t,1 @v,1 @u,2 @t,1 @v,1 @14,1 @16,1 @18,1 @15,1 @17,1 @16,1 @1h,1 @1j,1 @1i,2 @1h,1 \
      @1j,1 1uyvind 1eewwmf 296f8pg 14hr1btst8m 1d327x7li50 1t7b5l80mip 25pw734 1l8ul3c 1dgajk5 1lgccagxw8m 10k2x590min 1dmrkpjq8lv 1m2axv6 247lcew \
      1b40odr 1m3kd7xftkm 1b51j9lelwu zwya8bh3j6 2cgt0lh 1ei6z7p 25dr080 1bubrq1rtbl 17tv1ahj7sg 21av8936v2p 253kel9 20j4g7g xiqm76 20poqe8pllq \
      vm3ii0ojiq xlrtd1d0he 26ftjiw 23960f6 38y2asi 1fxxvcpnq2x 25fwx77im9k 28pwfer7tyc 2myh0c5 1osn5do 2s59dq2 1hq4mowxxxl 1knt70vv80e 2gi0cex1sj8 \
      @5,1 @7,1 @6,2 @5,1 @7,1 @g,1 @i,1 @k,1 @h,1 @j,1 @i,1 @t,1 @v,1 @u,2 @t,1 @v,1 @14,1 @16,1 @18,1 @15,1 @17,1 @16,1 @1h,1 @1j,1 @1i,2 @1h,1 \
      @1j,1 @1t,1 @1v,1 @1u,2 @1t,1 @1v,1 @24,1 @26,1 @28,1 @25,1 @27,1 @26,1 6abzpmb @1,1 0 7hi7hpov1j4 0 0 1uywhg 9mzrxt 1 4nj73un 48611fh 3ro8smi \
      3jj5dbp 5jsa0vq 4erq1qy 3vtnw7l 52wuvhn 4zmsqtu 4aqzdc4 409lt9u 5583spv 46f6krr 3y82fel 47vwh86 4bgx4d6 3jjhftq 41ab1oc 57v5u0p 3zmy845 4a0avfw \
      4zq5b53 52h04xm 3wr3mhe 4fgz9m3 5b1mjf2 3onjzqh 4nq4wv2 -4edolb 1ndoly 8xfudh 452ozq -exx0uz 78nmf8 8h912m -4zdhty -4shqzw 8fgi7j 73wcbu -b3odpx \
      73aod3 16xxbv 1mzm4y6 1lwf1a0 1w9fpiz 17xje041l1l 1eu5cat3kcz 1fskb4uxunv csln3u mhapyj d2zx32 e5xgzrkpzr ehftzeb3dl 88rqo4gw33 1d7u25o 18p28q6 \
      1eqont6 107sowocyub 11c5oz0uwwi 1544sl6xpzj hy17ip 114k9gg uywrgk ifv9xdl5et vtots2roi9 fdrvbm6u8r 1q0rn21 15kxstr 1nezya4 11oaqzx9lvj \
      103c6kcqgfg 1hu1a5vbw27 18t012f 226b8w4 20nuvm9 15asgceal3g 1uz6epq0cem 14ggy6vnbbr 2ev8o86 2n0iun4 1mte13w 29nv73z7f8y 1jait5em2lg 1ejumwdl5mr \
      109vhye 13o0e73 170ofs2 st01bnxdt2 y5t96mhah4 v8mma9vtgd 1j7zooj 23pbbok 1ryybgk 1f2z1p322yb 1n6bqx98z8y 175z3buryfx 1d67hjd wkc78x 15beluc \
      uznfry3d1r q1f2fwxgas 13bhdxxgkpr 12yfkwh 1riypq6 1ik4y0n 11j1snz8dkr 1gk6a5m1387 w8c3s4cbjb 1eegwb6 1j89bzo wsk8ga 1bw2qke3njw v5qyf322yw \
      sfp5rumbws 1fd7ko3 1oi93eb 1nmsvsp 175o6lf9nxy 1e3paxqfgly 16j8m6vyhle q2hccr 124pvrd pxyu3v q9erfdof66 q4v1zoigwc hv8i0zelso 1omdyri 1fpalj6 \
      1nrxrq0 17de58nolks 16rlvce93kc 1e57fpxky2f wf1gol 1icxur0 1dgtn6y uswcp1mve5 1b03p9haswd s13oei1ma0 1qqic6p 12omo4a 1hohjai 119i253aqz6 \
      vvuo991nks 1fpjen8z5z0 wzosoa 1eallsm 16bpve0 vgij9e7yc9 14cxn4hdk6c qh2mjpmtj6 1p50q2e 1zczz72 1f2pyme 1kllnrx0h8d 1ba7a2pwwbf 14idqi0a3v2 \
      182fr1u 16ilzt4 1c1exuf x575r7595h 104qhk3u2ea 11g6eplsd9x 1gsziad 26up1b6 1y1zuox 1d5qu5z6nx4 1t7vqljcizi 17oaxdq3fsd 1u8ysyb 178a267 1ocz8w9 \
      145p8fpjhog 10l7714drdg 1k2kyh5pzyj rz3dlk 11zma6c yf2wnz p7nnara9rw v0qkq3hart muckdgsp9o 2ilr7t2 2vn1z3v 2gg37gl 273upog95t7 2581i6x4qep \
      1vid2lls65v 2dakp07 @1,1 0 2tka5fnoygw 0 0 14i4bm 3r3jlt1 1 593c4c2 5amayem 3xxjmxe 3ljny6p 438nvum 3ruyxrs 3h25xch 5rlqwla 560nub0 4kvoi8p \
      49il03r 564937o 4ng2821 489fnd1 @6,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @m,1 @a,1 @c,1 @e,1 @g,1 @i,1 -2ml4kx -begldl 3rby2m 70bl7e 1xsydq @2,1 \
      @4,1 @6,1 @8,1 6s7in1 5ywen7 -4ib3ys @2,1 @4,1 1hhrmoy 1n01v1k 19qx2i1 1bhzilezjuf 14mdrpca9yn 10tv6roizsk 10w9i4p 1cr21e7 14lrj1h xxgzl6eduf \
      11c8lzeiglm s9cjutj5sr 1i3oe6g 179tucu 17qxkra 13ia4vjzvxc vy342sy22b 13xwakh0vrz 1drnk1u 2gdx5gk 2p78l2x 18idqhrtgp4 2exko4fti68 1cy6geuv1zw \
      2rvajw3 1h7w8cr 2r313l8 1e6zl8xxxci 1dss7x72pxf 2lg9m4q8ppx 172lxhl 1jrwha4 1j8egkf 114q9gcbcfg 1bm4wf9jxf0 10rqwjfn2u9 11m8gsk 181aq0x kccrf1 \
      12oekx00laf kwzv74it8a hv8stqnzet 152yvh5 @1,1 12n05f9 x9st3j2m7b vak44010kx @1,1 @a,1 @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 @n,1 @p,1 @z,1 \
      @11,1 @10,2 @z,1 @11,1 @1a,1 @1c,1 @1e,1 @1b,1 @1d,1 @1c,1 @1n,1 @1p,1 @1o,2 @1n,1 @1p,1 @1y,1 @20,1 @22,1 @1z,1 @21,1 @20,1 @2b,1 @2d,1 @2c,2 \
      @2b,1 @2d,1 14tyb00 1letcy0 1oc5p76 z7d12pgov3 1g0sdrljer1 10zyh4p40sq 1v7pkin 16r0mxv 1fj1eyr 16dgdceb2b1 whgx3hgdra 1f2ovzl5slc 14mvqvo \
      1otucxk 19j5th3 141nmkou2ql 18vdmddjbbh tz4dvqvo8a 1v5aqtt 1ra33mk 1hf18pc 1j1ic7p6tx2 17scmy5ruoa 1agoic7i72m 1gu59dx @1,1 187ecad 18cy49qahvb \
      11424upvok1 @1,1 @a,1 @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 @n,1 @p,1 @z,1 @11,1 @10,2 @z,1 @11,1 @1a,1 @1c,1 @1e,1 @1b,1 @1d,1 @1c,1 3z1lghv \
      @1,1 0 4qbvfi3oby8 0 0 1kdp4r 2nsv1eq 1 44fcymh 5iwxjcq 4b2eykc 3zbetgw 516nigi 4f7saof 3w1ghlt 51prc3l 51cmtkz 433dwk8 41fzmog 4ktoqcf 4761204 \
      3q44y32 4d0e7el 594o6xr 3wj0wfh 4ewa5e9 50wmfif 3zwia7d 49um6wu 4yqgopq 58618fz 3nsi64u 4rhntfg 48w5jlf 3r7az7a 45ilx21 -2eht7r -dmnrlw 87d5ns \
      72lbjj -79pki4 722j6x 8m2d3e -4ffvi7 -72bfb9 8r7vly hel90 -5sebvv 91unjd 9klw4x 1ztindk 2n8n9fk 2te2txr 1ooi28vkp45 2dny4lc8v6o 1sll0agortz \
      1gjkj2l 1sl3nho 13x9372 1fgiy5n0rv0 133l3mcp9ro vt4r2db6l9 1b216gj 18yse0m 1ft6zrj z18q6ugu04 12kobpv34bw 14d822m57c5 141qlqq 1qy74x6 1hx1fcd \
      129exjqnfww 1fifslopa2v wrs3m53g44 1nxf8jh 11qkuqk 1fb0j7d 105jtummpfq uya8wyu650 1d5hen4amw0 xcw0kv 1et7zxg 17351ou vpx2ygjij6 14yyxsy3wsu \
      qwblj56r2p 1ote408 1xhn1k4 1dny5z4 1jx7zgc82ty 19o2x4omr2e 13yvd58o9iu 1ay4ebf 1az1pg1 1f099q9 108kj2xp6zq 13ddadzw4az 13cldbrthve 1dk4818 \
      1x3a3xd 1og5g11 19j3c8rbe3u 1jj9cjx1u8a 13u27shlnba 1dwla6p wpe9ma 163ym36 v5yuorb5ia qapr3i788y 144leq46zn7 12tit08 1qzsdau 1hyt9c2 11du9mf331y \
      1fyyrow5e2s w0zbf19jlp 1crgpsf 1hj14zp vmvq5q 1aexom83558 u41inc3ks6 rfj02mfiua 1ffz2wg 1oj849k 1ngur9g 1798vpcsi94 1e05iz9wlmf 16htrzt0jq5 \
      pcerg2 121e382 px8fsv ppiewzhs7e qamusvkbyr hiqcw1j6hn 1mi3a9q 1ct6ka6 1m4c53a 153uljxlipa 14u6one70dm 1cy3w49p588 xccvqc 1mjsq4d 1hjioa3 \
      vyufuwglwc 1fc0gcua0cu t8ewr5ycna 23io7ip 1am6kjo 1vqk003 185krat4o66 13lsmxney7w 1s5swlhjb2d p4r268 y0dl9j tzd5pz mu8aab204e r8x19v1swx \
      k4ui9be8y8 2e0g0m1 2t8gnbg 2g7x4g8 23a12mw6jpe 257l4stotsn 1tlmci7ws1v 1t9zlwd 1ru5r3t 25sq8y4 1byniywozcu 1l5u1l4x55c 1mg8s4vgvoj r4c0ip \
      158ac8e tzitz6 r2v7eq4ua7 txwfxqa1f0 jp0rmygy8t 16fkzjh t9mon8 10cfdy2 rdg40nqxiu ng2ieng4nl xzr89x0g8v v6ctba 1aloka7 147vuyf tbmuljb5v1 \
      11tt87br6me pb1hd75tsa ngmslj tgtmvr e3vizs ok6q4hjia7 ernqf2fjtf brb5qtvx6y 24xkvm9 @1,1 0 2jlvf4wen40 0 0 15mao8 3qkmbvh 1 4hco1y8 4k4sn1z \
      41ddaxf 3s0w3yn 44hu6bh 4x43rt3 3ztsmrb 5kbxqmm 580wa3e 4oa3c28 4cze45x 5a6b775 4gn6iv8 436js77 4436xnw 492mbbi 3ruvh4m 4fi2qwn 4f3w1sd 43eg6vf \
      4fe23wd 5a3g98p 5brpnjo 4cp8eb4 4pip0sk 5h2wdki 3zx1pp4 4wrfh91 -5hspr7 1f8g4a andegq 4l23uh -6ln39b -1xv15i 6ca0i7 -4kbjd8 -phmy6 76f6p7 6kl0f4 \
      -6zekz5 5ilhjp -1z75xz 27l7h5k 233rsls 2k0zxsl 1lp55ttpqz2 1uprr4ahq10 1yp6aisklk3 18azp2m 1d5fuq6 mc8jdw 18saxrqmvl0 mkyskdbciz kctdvqtfzm \
      16py0lj 14d9zdp w2yd4w zns62teqsl qs32utxpur sc93t9yllf lturpg 11e5dse xra6ea kwnddeax3c wbxk2qldxa ivh9z162p3 19nkz7t xhj6gt xwmlqi w7gchbz1qs \
      nx307w70oq wlyzzn9y3i wuz2re 17fdppl vm4x6r vhumli5cmk uavi1vnvjd mxfu9c64yd 16sxhbb 1nju783 1ivr9e1 12lumxd550p 1di1nne7e15 zkvt83xjno 22lnoj7 \
      28d095g 2lvg58f 1ldjftfhole 2074ucf8vpo 1v0uiusiaad 3sfpghc 2z2bnld 39dm5pq 2oeamxik6fn 2axjpe5h5an 2xolcxm175n 19ev4a5 11d906y xcrvtc \
      ysr6f4rivm pk4fc8mu7k v27o3si2c9 18r1fon 28tt70d 1wqqtl7 18bv5y6qz7b 1w3foq74pzi 11p98tsafkj 26e4iaw 1wvr3cu 186im8x 1v61mxsthom 11us63nxk9n \
      172xrtbvgl8 1cwor9i 1jj7oj4 10qylft 19t8jiklwwi yf7v16ngmn ubd8byavaa 11v302s 173kkmk 10q19wc x0tnmc519s w10uexs0f0 s4y9jzic4c 1ldsxan 1gbxzpn \
      10vkgtm 1csa3p8qb69 vcnn2mf574 ydluwwx2bb 1503ehl 1iylxbg 1qdy6p6 xw40ina8y5 1fkgiw5fx4e 12gytpz8oqi 1uepnhg 16agiys 1bupp1a 16q0km2j7lb \
      us9t95wgwe 1ccbem9r9fx 15k7z15 1pbpwps 16h48be 15r9ddzytn4 16ob78l3xs3 sx6xsonas5 1xfe33g 1ofu1di 1k158b6 1hr7vj6690l 17dts560j55 1du2tl6pwig \
      1e02fzy 1c5u6uj zxzpey 16rj8qay3he uqpecwmti9 vwz9h65tur 1m6j16a 22bxk59 2ed6ga6 1b1ytmrdbwh 1xuko9yo8ev 1io892ka635 24gi3dx 18nbya5 1syjatk \
      17oy3jptj0j 114dqjc4wh7 1rkibp8r8we 124l95n 1bc9ieq 104937u zcqqugf8xs xho0mv6s4j qz0zgakhd3 39ksy0e 2zb9ekj 3p49ban 2bxlavbpd5f 2n0yixupi6e \
      2w46yasy6d7 4ps7lbm @1,1 0 5m63s8211q8 0 0 1n6bgs 21k4f9l 1 43cln79 5qu6b8p 4s2m9gk 4fpaii7 5akom19 4syxd1a 4hao4y4 5cqwuh3 5a8o4az 406715x \
      3nhg5py 4jcrgwl 43dpw74 3qu4umv 4acaek0 5c135rs 4fjd6d7 4sb5120 59hn4ky 4gz5jfh 4smhama 59gf4zy 5ucydim 3k191cn 3wldapq 46b4qut 3ss14ku 4egi7tm \
      -3c48v9 -bbr3dt 5ivhny 5ljj03 -2qek7o 5zq0bf 6acjck -ny907 -9uhipa 2h7sa5 3wkehe 6owjw 966t0c 4f4hhy 26p4w4p 2yfbrtq 36pw4e8 1uisxjq757h \
      2oyxi7qy1no 1zpfa1y0uxd 32xf4ox 2gtf4cv 1uyqb3r 2fz14ybwwt0 1h3uyl44sp2 1ubthjl4yii 1eu9tnt 1hit14j vqfvit 1bm5m96upmf tpymjmsra4 s8ctyrfe4u \
      1sc4ilf 1ozgpx5 2762cdx 19ozltsmtpg 1k87l2kktup 1nbgjtvm7b0 1ud6ckr 1956l83 18yb7cg 19lo5lsqe2f uvzjza83la 19eq9dgmzpw 1917gkc 1vycpf4 1awa5wk \
      19kynrp91bp 1bgusekdcwb vggqbedfg9 24nwa0o 1nnlew3 1mqo2ka 1ju4q5qiys3 16s6sklq30c 1izb97goofv 1kpwhrz 1kwitfo vmhvzn 1gx2xxd67j3 ti7kcfts6x \
      terzktzfna 1mg9yhk 1l56glo 21zrkt2 15ygfk5g4s7 1h425fwo7oy 1ibu1j1cxag 1u0u6ju 1979oiw 16vbix6 1a4f19kghny ty4wsicd4q 17qrbddgr7c 18xip5f \
      1wjrhay 1a2f8eq 19z1r8pz4wa 1b4wggi11b5 uw90rmlq9x 1xqtzo6 1jfcxs6 1cmzzkl 1gythf194qq 10xruizapkc 1ahavr3oz3k 1kvj4cy 1oc6mbj uxsny2 \
      1j5xgwr2a7k u0abtsh4w7 saakkwb27t 19qq8v7 19z29c5 1dsfxur ze41dbrvyz 12iur2yynes 12bvcv4p0eb 1mhgy82 1d807lw w8irmu 1czmipxhro9 r03jnr18wl \
      w316mjq6hi 1lglub3 2lutyra 39hy00q 1bs15wpklgt 2pp646458r3 1ntatdjbac3 2z9rnt5 1kbwdcp 30enl37 1gwki8eucpg 1hgqfsq3qfj 2ttb5azw8qc 1eeu00x \
      20djhtn 229qste 183edsy3u08 1syo7gqpst3 198y942enw6 1uzquj3 1rh8dqi w2lovl 1qb1rciotde ttu92wz4ot vhaexo1tor 17lbf5q 18jyf70 t1eeao 13gy104lfmi \
      qak8ax47m2 pq4bmjazfg tu4pte 14y86wi 12mfsdn qlfki4oirt yfdhvx3wto p30kq57isb 1aqgzag zc4k6w whm6oj ybwre7ppzv nv6d0ebt35 vkbg54nhb8 1117v0u \
      1c6ygrc wbi3lh 105qzd34utx vk1floaw4z o8zem9svmx 17cr7gn 1mtuyex 1jdson3 12jrcxi3wu3 1d8svrvmsne 10agrlnra25 5d0zcyb @1,1 0 6duhlzljc74 0 0 \
      1p476x 1jpb394 1 48isj40 3sxslp3 3tyilah 3jwy5cs 5ol30h0 4ultdub 4kildiz 5g5pnbd 5atc8lj 4w6jn18 4iwlwji 57mw67d 43j99u8 3m0odzr @d,1 @f,1 @3,1 \
      @5,1 @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 @l,1 @n,1 @p,1 3imqgy @1,1 3fhl3j 4amhx -bn5pat 4ue55y 5873te -f9tvv @1,1 @3,1 @5,1 @7,1 @9,1 @b,1 \
      186zfhe 197j7ox jewebm 17q5dlvu3zs j7i5zuy20t irz48vn4wd qrgkq1 wfswon @2,1 o1tswgkj0a @1,1 jubp7gj65e @b,1 @d,1 @c,2 @b,1 @d,1 s134tc 1pxhfy9 \
      1vuvv2x q70wwgybbk 1reygolwsx2 spaf0r47qo 1wq7fjm 1gd8bgk 23dn46v 17miiuby3u1 1buhwrdxgck 1qsmrkrqgwr 1juaoag 31t6rvy 35kowg4 1garr6yk7vu \
      2ydbjmznd5h 1i3b1kfgmk6 451vdkx 2sjsm3y 2k8ixfz 2wet7gkizjc 1sm1fcw2psz 2ns1rhzue30 1j3cldq 1oeeczx q9p98w 1jwg4gll5r1 qnkqno90fj ob9jd6f1k4 \
      2gpppfh 1nthy0e 2r6fzyo 1f0pfyldb08 1l1d4im22zb 2cl7mrnh048 1wx8fn4 1e7cw1w 13wudbk 1ftbj11wmaa u06e1px337 156x8nm9syb 1c9lmcu 265sz04 1gnkr9p \
      1e62y757trp 1iqa838n6m5 xspbzb3v65 2c86ifl 1mmypge 1l0v3fl 1mubzq8rtsc 13u5yit3ldh 1l812upt5bq 1uxbdjx 1yrgugm m2j7q8 1ylgy5wuh8j na459i8bfb \
      m0nvm4fsf3 1hwv0b1 16bhz27 @2,1 106sb6iucjl @1,1 1a3omt5j01r @b,1 @d,1 @c,2 @b,1 @d,1 @m,1 @o,1 @q,1 @n,1 @p,1 @o,1 @z,1 @11,1 @10,2 @z,1 @11,1 \
      @1b,1 @1d,1 @1c,2 @1b,1 @1d,1 @1m,1 @1o,1 @1q,1 @1n,1 @1p,1 @1o,1 @1z,1 @21,1 @20,2 @1z,1 @21,1 @2a,1 @2c,1 @2e,1 @2b,1 @2d,1 @2c,1 @2n,1 @2p,1 \
      @2o,2 @2n,1 @2p,1 @2z,1 @31,1 @30,2 @2z,1 @31,1 @3a,1 @3c,1 @3e,1 @3b,1 @3d,1 @3c,1 6loro0y @1,1 0 7v0yhpxit4w 0 0 1uxt72 vodxbp 1 4bpil5a \
      4tduwib 4c1jx8y 426avbq 4cdwner 3y95bm1 3lkrqzm 5mrze1y 51xphmg 4soe1pw 4i1t2h1 51x7zso 4oq113u 42dxr2p 44ga9b6 4dqbkeo 42k8v8s 4cdx1a1 4t5q42x \
      3mn2zbh 41ke48k 50hcdgw 55nydq1 4iw8dmw 4sh3mp8 58gcoc9 48svkvc 4vidq3z -60a20n -1p526q 7m52st 7gvoi4 -2jpnag 1jbufk hxwbv -7qkwwp 1jdk8t 669mfq \
      5yfqcu -2ip8ml 3sogtk -1vl3kh 2km6xu7 2jd89em 369go7o 1vkiqvkepla 2bd1usld8hb 2ci2ptsxr7k 29uh781 1xa8ipl 145uyq0 1ylhgnp4iic yn4kjzfzig \
      14x8yub7o6c 1gn73sk 1hwncan i7h7v7 1i66u2rvd7e iqhxlv1xj5 iap8kb1xoa 13kixsx 15ew6y9 1f1c21f tk72j5p1q1 124l414stp7 10fhgc2ifq5 1ilcbk6 14vs3dv \
      v39297 15zuzirvqbl nwzvfvivlw vxqcgftpwa 15cmqhq 1hz19nd trrjtk 16hl54hllf1 ul92o9kyv2 nfpkdgtn36 1gtjcyr 160l2bd 18t472s 11uizbh3tu4 w3v164cifc \
      14d32mfypns 1i4ojq4 1ewfzle j3ztrk 1gutt5oovc5 int0tfytu5 juf5lmqvq3 1an0q7a 24e0nfi 2naq92v 12v1mnbap9z 27enpfm3jrf 1chcm93vab1 2gwovmi 1krov4e \
      2mmes9g 1e0qxtn9mu0 1h8hldvueb1 2bdh4ryfs9s 1mt72vd 358si7h 39w3o43 1ipa9xbymzv 31nln71e7xz 1ky3r2ms5jb 3keu012 2lvtexr 1qkdgoa 2sse9p9yogl \
      1d3utwlizdn 1v615d33yek 1m3rokv 1tfazuk jzszti 1r2thto434h lpf31eokvy j9zhbqyqgw 1ltusup 13nq4po 1gvle8b 10bnlavco5t x7oou7pygz 1cfi4q67r9u \
      1udm9jf 1sgjip4 gx1dwz 1wyoovysq43 hkrayy9n1l i3ldsfttp3 1i7jabs 1dvcest 22shyn2 zzrz9nrxs8 1dnrds8pl4h 1hzai7ix6qp 1yqgp0o 1bp3uml 15lxild \
      1e7dmoqf835 tj66o58gpt 17sohhh8710 1cri2ru 1vxs7lp 113zfkt 1falqb13qby 131bc50op3l s0os1goxki 286lbof 1erc25c 1uhjcug 1d3ezo0dton 14piyfum11f \
      1sb1wzxhfwb 1rdz51x 1pzuqhy jd114f 1snndfk2vtz jqz9er6rqs k6y2m05we3 1v7zscj 1tzu1us 2oqrnqg 19xye3zzhqs 1u4b9ju5cxe 1vcjzwzypy0 27af4vc 16e5rif \
      1t1fkpp 16vd54worx0 z5zv24fy51 1trttp3x4sq 1cv0c2v 1jrjg11 wm1jak 1ba66is2it1 vk3u84shyv rnghrdxwwq 3p8ebo6 2rtjag5 4cnn42o 299sbbkykhx \
      2nk5uprqts1 3jjop752olh 751mga4 @1,1 0 8i2qjg30ge8 0 0 1p0pmh huvkaq 1 4edvctl 5kf25yg 4shf8wf 4hl5ga5 53suimi 4squr9i 4hwihvl 54q6fq9 4gujmoy \
      4nlf7ay 42e9oxv 4liwlsa 4e92z4m 3y4ze0w @6,1 @8,1 @a,1 @c,1 @e,1 @g,1 @i,1 @k,1 @m,1 @a,1 @c,1 @e,1 @g,1 @i,1 -5zunjq -819g35 5k9b0l 5vo6x1 \
      -1b15c @2,1 @4,1 @6,1 @8,1 1togti 70miqu 27gljh @2,1 @4,1 2fopebn 30w6t82 3clm4gp 1zoyn95og1c 2qlrbppxf0e 27ef376ibym 374576m 2d7pwyi 1xw9v4y \
      2eg826dd7pq 1ghpcyqhe5a 1yws0ftva4d 1o5vhog 1ptty1s kuuvu2 1q0itq6npgt lhyodqqtcg kx454eitrh 1wx0m3e 1hl7amj 2buters 16mcok7sgp5 1fuy40qk7g4 \
      1uoydnh1lzs 1x41qiu 1c05c8j 14u95bm 1e0q9obto9q tk3klo0ji8 16k058cfx7v 1c884uf 1yflszq 164odjc 1eb7xeku3x8 17y6rxbov2m u3duhduntw 2a8l7m7 \
      1gyhrnr 1t56jsr 1frrn6p11n7 150cpi7n8i1 1romhzvbw1m 1sm2b53 @1,1 jcfcmj 1ux40nnbvvb k1ah15zr2o @1,1 @a,1 @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 \
      @n,1 @p,1 @z,1 @11,1 @10,2 @z,1 @11,1 @1a,1 @1c,1 @1e,1 @1b,1 @1d,1 @1c,1 @1n,1 @1p,1 @1o,2 @1n,1 @1p,1 @1y,1 @20,1 @22,1 @1z,1 @21,1 @20,1 \
      @2b,1 @2d,1 @2c,2 @2b,1 @2d,1 2k8hcyz 258evot 24ej8su 1wzz2gfxbit 1l5ly9ex4e8 1w9a432jesw 1k5nx1g 192mpb5 vxi1s2 199o1pw0236 pqm5pr3183 \
      w2hiufepcm 14g7pur 1pfx6nm 16rxgpu 14wvtzhl9vy 179k2tymrlg shexylbrk2 1q4usaw 1cyrrc6 17tj3mi 1arq2dj30nb wzfr9oippa 15usg2pourc 1jlm9ah @1,1 \
      ilnhah 1kpv595jx81 iz47osxtss @1,1 @a,1 @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 @n,1 @p,1 @z,1 @11,1 @10,2 @z,1 @11,1 @1a,1 @1c,1 @1e,1 @1b,1 \
      @1d,1 @1c,1 6jt6eo9 @1,1 0 7ssh3bdsm80 0 0 1tsfaz kl3632 1 4gko8bx 47r88tr 3wpw3p0 3k23cgw 5i2tn86 4rlvf92 4icg1hc 568bsd4 51m5hox 4om2y5k \
      41qm7yr 47dcwbf 4lcqu5v 3z7f7ab 4b40qlk 4s2bhit 3lgw322 40yxlcq 4z38wyd 4h3uu84 4svaseh 51lzqxv 5c00f56 493pntt 4v7rkqm 426dd8b 3tmg1sz 4aq7kwe \
      4w3a0l -10v5wh 1gkg3e -40u5b -9hyg6e 5ep1gy 5x4hmp 1vnknm -yfz58 43vulw -1zij99 -6xl2mm uuvd3 6xdiq8 1fln2qy 1gjjfvg fjjoxd 1hy4o3dwk2o \
      g8zv168d7c fyifueq41v xnnzfp wyubox 11hz7h9 pdmnpjmdlg s9x4n43iq6 sv7levhem0 1iaczn0 1e1fgga h54poq 1h9cfhza1s0 gtfxgqqhcm i8ua8n7q3u 13xl54c \
      23uhulf 2l56kh3 yiw99npj71 28j2an4rkl5 16ec4xtumg8 2gntudl 1km8pyj 2nqd5ou 1dloj7ztj09 1hk2zitsatl 2bvbm865y2a 1mtglu0 31paa1y 37noen6 \
      1i2nsp6ayrs 2ybto7lw51y 1l0c6c1yul3 3umy25p 2nd0vbc 28rc5pm 2s11yit8230 1m9p0du6av8 2cpmz0uw7r7 1jgrmlp 1oef4wp l5gfh3 1m88oa3bebl m7e1j10zk2 \
      ke2u6pdwk9 25yxsuy 1g5fr1i 2evozm6 18mi7gy70ob 1dq31vpfuwy 22cc6x8zw8q 1t8ybs3 1cmqql4 z60om8 1ep8ie4cpjr rbr0ihjqpv 10nvykyjyv0 1ay1te0 204hapm \
      195fk44 1d3odvvyoum 1b83a1o7jnk uql8tnzea1 2346p3a 1f38jkf 1fs55na 1fcjsre9lzy zeb19yc6sc 1g1ky9w3sua 1tb61nu 1vw8epj gccdh4 1ym3fmu6nan \
      ho4c19h6wp gzwe2butzz 1e083kw 11hjs0p 1fexrlg w5014lp3fk x1ldte5zj8 182upsmiz7k 1vdtgcm 1rccd56 hepgz6 1wmad3t4klo hq72c5y2b7 iuwrechtwq 1i03mk9 \
      1syfde7 2iwzeay 13sxxbypydj 1v0fa9rnly2 1jpmbs94dv7 2a5ox38 15c8047 1wdpvz1 165jlvlv3ec z32h5a1d8q 1xq7zz81061 1cytitm 1htntkk tbkp07 \
      1bid5mk726t sg5xxo409l pvr1n9jwyw 3qwyb7w 2r6wylo 4hwat0v 28ha4gmntaq 2okpm34ypsu 3nctlh2i79d 2kuzsi8 2elonds 35o6ns2 1tc1z8rmejl 27z62jzshua \
      2dr8ocvc7r8 2rda6yw 25wifz7 225qetw 21blq7k2dzm 1ipxw5rs1bp 1xsr023ir9s 1eacgky 17si2sl rf12xk 175yihym6ks nj8rjcx9qu r0wyxxm0v7 11nh3zh 1liis59 \
      166hk8y 11jrfygv7dd 162btijm5yt rjczyh5hol 1iy8fku 19nm6lm xz4wkg 18e7s77b893 rg677xw4yu x1cmkfkf6j 79s2bur @1,1 0 8npotq4ktc0 0 0 1od5pk hebbll \
      1 4f0zh6r 59gljfx 4m5q513 4bymg05 4ti0i4k 4l0lrmr 41u6s56 @7,7 4cug2d9 4tj6n73 4cbxosj 4mietbp 4xekeoy 47f73o0 4tg6evu @7,7 -6gq8w1 -56to5f \
      6k0pg9 6rsvyy fw546 5auwgx -bddy4 @7,7 2kj14l5 2v75iu8 3cc7eyv 1zy5c2jxaiq 2lkn5f6b5tu 2bwcis585bd 2regn4j 25vyu07 1k1xznt 270li4zpidn \
      18k3vh8hg8y 1kv6mxw66c7 1m5xer1 1nizjf1 ityrji 1oealcoxv00 jjziejfrag j3vbpf4d1g 1jfdxy9 1bfqeho 1wx7uwd 10g7mnh0i0t 19bpe6hzwsj 1gyjwo325fi \
      1rhcj45 19evis0 104gacn 1bcctc8apb8 qxufdn4z27 11npxdfedmh 19qivfi 1rzvpmn 10ce9ms 1bpvh0hmxp2 11x3dsgvhni r3liaz1oh8 1wjwzac 1bgmz93 1iebttj \
      19gwolvaldf 102wsorurri 1g446601cbm 1olprh5 1nuftba hzoxbk 1qe1h1hsfsc iiseawoq0k ir8b0fgt7v 1ir85av 1kj997f 26la4wb 12tpqo27lml 1jq4jxpumuw \
      1hz0fs2p9k5 1ybwccp 15odxu7 1hd6usq 167lkcreyzb w12a113p9p 1i1sgfefsh8 1bmx2f8 1kwjlbj w4z8gi 1b8c3h4aq72 vv526ninib qobfbvolqm 2vixjyr 2h2l950 \
      3eyp11p 1xlai0wdqpu 2anoj7zft8r 2o2jwp07m1h @20,20 6u7fn7w @1,1 0 8564bsdbzls 0 0 1qumnm gvjwki 1 4j3aiwy 4bv3vwf 47a1vc5 3t2l2yz 4n4m7fe \
      4gc2wjb 455vweg @7,7 4g5z0qh 4osgvvh 3t8ha06 47cijqq 4d39nou 44to8sy 4gekw7y @7,7 1oq2en -21irfp -3ay1n -8247v -3093om 3cn8yc 3v08d9 @7,7 \
      22w5tcu 244fa9i t7c3t8 23c452zuvbl tdk22ebgzr swh4dl09l5 1uwn5si 17r6c4s 1yyg3v5 12dxt8aa3cs 14plcnov5ce 1q92s1xvuqp 26muyq6 202gorx vnxtpa \
      2206jdyzb8n tstjyzk8yy wikl5ssifb 20lvafa 22zpodl 36jcigo 1dgtmid8oaq 261868jsf09 23jwf9rxgjj 2n6qc91 1oun2qp 2s3say9 1huq16qcq3o 1kmw71cj1ze \
      2glcz4fcyeb 1p0gj9x 2mryjng 2rppj0i 1hwc760e571 2g34kzbf228 1kpf7xqxpdx 38hqm3g 232hajd 268vemr 256slvytsto 1fuh3r5a3sq 28gf0ezu6ol 20ng1ty \
      25469ef xh8ckp 20t8ebc3ngq xjwcw9msw8 vlyt3h3oka 258ok6h 1eikhvb 2cel69a 17sqptbjfse 1buzesphgrz 216iyyttdvs 248q5v7 1m2bsf6 1b4fpkd 1m3y64330op \
      zwz1j6s67x 1b5r383twyc 1l919s1 25pnfk9 1df8er3 1lgp3nrs30r 1dluixstd76 10jmysc7091 296awyp 1eeomfh 1uzsz39 1d2mdy976q3 14i0cx3fg27 1t7xem9m2xc \
      @20,20 6aclhdi @1,1 0 7hixeyvxs00 0 0 1uyyzo 9n17w8 1 4xp687m 4psqpf8 4jm3qqc 3zryfw7 48bzsa1 4spd9yd 4687hlq @7,7 @6,1 @8,1 @3,1 @5,1 @7,1 @9,1 \
      @b,1 @7,7 27jcq8 @1,1 5h8msq -wvix1 -7to2wx @2,1 @4,1 @7,7 1ncok3n 1q2vdsu fouu99 1rzq7so3yr2 gx0mcdqd4x g69cvhceze 174fkwu ypt797 @2,1 \
      th35mqtnal @1,1 10m0gtfl0fd @b,1 @d,1 @c,2 @b,1 @d,1 18owxpj 1j8yhn2 22311fh xsg7r78w73 1k0gguj3bme 19b5r3nh7gx 1ywqgn8 1474vnw 1jkh7w6 \
      14q6mam7ojj vwzo1gh26j 1kat5z87w4z 1b8o32a 1hgb08e sng8l4 1ahr2x9uxl7 s74jgae7cj ox5g70fpi3 2xmk41j 2i5ptdn 3mx4bvp 1xf2dd0z8y8 2e1hqmqnoby \
      2sswkgjbc5c 2jv1xq2 @1,1 37weepy 1v2mw2bqtgg 2cmgs1hbetb @1,1 @a,1 @c,1 @e,1 @b,1 @d,1 @c,1 @n,1 @p,1 @o,2 @n,1 @p,1 @z,1 @11,1 @10,2 @z,1 @11,1 \
      @1a,1 @1c,1 @1e,1 @1b,1 @1d,1 @1c,1 @20,20 76hlby2 @1,1 0 8jsmabxtzb4 0 0 1osdcf fkxfi0 1 59ijprf 46m5vmg 3rslb87 4b6f41b 55ocglr 3t8h9je \
      5ykdbt8 4kb5rj2 47v6z2y 5s0qooh 407h3mc 3wwdfk4 4ago4qd 3mqmksv 4gf25qu 3ruogvi 47e6956 4t02xm4 48ueb36 491fsa3 5rwj288 4783dsy 4kz56fn 63ykhns \
      3ib6fyn 4o5ud6u 3l06dch 4nfmmcd -ddld5s bqfx1k bc0vlg -74z4gt -21ji1q 9ls9c8 -bzpteq 9nt6gt 9jeuev -errwl5 9kxa4u 1tie4m 55j33n -rbru3 1adv232 \
      1fhd33r 1nxvkpb 101crhn2uz0 1aki59tzhjk 15yii880mff x86i6m 19n5kys vz1945 wl1db78pj4 vcrk82ovis mtpskzcbp8 1012q41 orxn6a rqwf09 o0974ao637 \
      ihkt92w65m qvwgyvjezo p6j8x2 11mnw7u tfirl3 ogpm64q4o0 slc8zu113p j4tvavhpdx tsor2f 143aje0 r75hw9 tawmrnl015 qqx6zg0cj1 jvny7c8bbd 1o6a612 \
      1qmq4vu 21d1hya 19r4pb1jjbt 1js42uny1s5 1hlccz2zmvo 3nh9moz 3ksjedt 3bpsxco 2y4lhq0jumy 2omsa0hzzm6 2qnczlep7gz pfx908 jvoehg kom6n2 i8ynf72vsk \
      eu37nzo1b9 iziyoffsob 17dv3k3 1yvfnb3 1o7e7ol 15z0p2k1vt7 1m8u622u4jj znky81hgcy 2dxfwpu 2bsft6u 1lrh3fx 23djkaqdkvu 1eo3krs609w 1fynx2cxfao \
      qhffi9 rb85n2 ot7jhb lwwo721747 kj2v8ig1il jwoig3r2c0 1kth1zi 23r9p1z 24imfdc 1d0xoov11fb 1u0tork29na 1dimy59fqu5 1fxf9as wahhux 13wbhyr \
      w69qr58wya opxaiwlffb 13r3zza1pz3 v8c8mb 1d8hxfw 11gjdn7 v1xpydzjf8 118uw6u2vth nmjfttr2id 26tmkk0 26h3zqv 1ov9osg 1visuuixkjk 1g53zp64k7z \
      1gdfdf4t2w7 p2e0sq n06hak mk8t54 jfxgaisb59 hi0c3y477k j2gmaxj7t5 1qpofxu 2oit705 2tgeph8 1jaqii2keqe 2hgk1ezv2ta 1m4he0reg0r 24y3fye 17hy760 \
      1wvmcd4 163pc1a19dd 11ork4d1q65 1uo22rfte55 idqu7k lnz7f5 ho1l0f gfligmaqpz fsmc6op1nh defctyd6pr 40jkxwz 3jvdnkg 4c40k3k 2upuarvsdii \
      32xrultzosa 3hehrzv432d ycahu0 sjcdwu vwkpuo omfydnxse4 mvjrsmewho rj1prrf06d s5krep 10utmpx zkqfse okgbqtnwrs v1krtm2olt npqbesabr5 4ajbya4 \
      4eonw6z 42a4v9n 3j3fks8rc6l 3cb0d5k7bk9 395smyzqas2 3vb4fnz @1,1 0 4lvqznhzi4g 0 0 1a5ryr 2bwhhaa 1 5s4fd39 42up1bk 3nsl6ls 49vftut 3t73w50 \
      3kuy28y 63ievmh 4rhywyr 4f4469s 5m16q00 4jmf9pz 4511jrr 4mk8slw 42scf0v 637z8g3 3kmrk11 3t1g3ra 49nnu6c 3o99009 42wd05m 5mwptn1 4f38an4 4rrnlpe \
      5r3x1ss 43t13ki 4nuy1ws 43ttf4t 4iruknq -i2hxlm 31mu6u 7nhsfn 1z3ait 7on7gc 353dnn -eukgrh 6voy4i 6w26na -8cidq4 66i5yt 42lp1u 49m9co 5zwenu \
      12c10r9 103m45v p9k9f1 x20pks2550 lsbvqn36po n4uzhbnsx4 29lati9 2vmywx6 3q1xswo 1r2lo5esvlv 2vmkafrzfv5 29kzb0ppdjg 2pe5okp 1fvm1nl 2ntpqd3 \
      1d3deids091 1cax573cujz 2iok45iwrlw 182y8x2 1mfy9ny 1kwgc40 12hfnsa2b35 1doc1cuwwri 11gw1eea7ns 18emvyk 1adnqc5 it41m7 18r5c4t3vd4 iyeu2vtyob \
      i5dthpkt4r zt459d zuhhik ph47yv vh0espggym me25wvyonu md7cflcvp3 irekun 19y03fo 17v0yvy iwoqne8xi8 187djnmikk2 i1txyrj04p 1lzrcxc 17yi0cv \
      1k8741g 12dq527t5n6 117nq786mnf 1d3duh54zik 1gburcr 2s1qdqh 2q951gw 1dqwckhss4a 2lelskhcn8q 1cus43z8bfp 3m2yldc 2tfo529 23z9op2 2u6wix9ters \
      1not53diu2s 24jo1f4l4lk 127a03m 15vzhx8 q971ht zu2kddht8n ommv5m9o9n mglw22d31g 20w276k 1w68obq 2hoh72u 1fabqsn5qnx 1r3lohjvst5 1vgs906ah03 \
      1qwa4aj 15gaa1t 17dct61 1616frbju5w szfcko8s49 17z7s5ym8h2 15m6qo8 1t4106o 19toxmz 16aues9ctqh 1akudc5dep6 trr7mvyte8 2ex9u97 1ue5aq2 1v71hr4 \
      1qbscujoa0b 1c6j1mvbl4s 1r2wutsm8sg 19akwb6 17xuo86 r34doc 14qw1v7hmfm od8c02nalx p495ltsqn5 1wgyq0s 25xnubs 2sth8x6 1fejt46vdqc 23osrt3j83v \
      1uhx5f22muf 24bx35g 16b77qo 1qy1iro 16ctx4y88kp yxforacrby 1r0guu4qxna 12clygl 1cfu4v5 xnstgj 10q8x19nqoe w8kocebiq0 piu3klownq 3ngnd6o 2gia0ix \
      3owx7id 26iukhm6kyp 27e2lwsrx6f 39x5omdf3nz 1drw18i 12l8goo zrysum 10uj5o8v492 qhh8q049y7 y5u1if36cu 15xogmm 20hdr9o 1nkxdxb 15los24ly69 \
      1n3w2572pj3 y73wpdcmg4 30d4fwy 2ar9jnx 27wcmjw 26swfb24lty 1m3onsy2c2s 242wjmsy2ph 52mpwa5 @1,1 0 61gu3ua87ls 0 0 1pp1jk 1gkzmsm 1 629nnx2 \
      47tkzzn 469b96u 4spna3v 48iirh0 3tcub7w 4apfm8q 51txf66 3rz6zoc 5z5lktg 4199j06 3vimtcw 4gd3dj3 3jxrphe @5,1 @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 \
      @l,1 @n,1 @b,1 @d,1 @f,1 @h,1 -hkqkvx 9uiv6d -xwugf -6gi9yn bepbqu @1,1 @3,1 @5,1 @7,1 @9,1 9vqyub 5qoo2k @1,1 @3,1 lcif48 mcchde kxpk5c \
      hkqs12l9ss h8k1zjr4pk ggwrkxauup 1qd2iau 2g9mwt2 2hc40ed 1imntwap5wf 269ab0aovdc 1jah2txm758 1vhqxli 15vn9jb 1l7vb24 14ena4wfc13 y97gd82yde \
      1j7ggpock5o kh2px9 qii1lo lndsif iu2f7itnep jwzk7itk6t fdny7bmarr 3bcgz95 3ihp2gd 3jt6gg0 2o7uxe409l0 2v1imqsvn0o 2p7z7ha3jgo 1oismbf 1nbel9t \
      1ytaktd 18ud3gx1csv 1ggvro5u0nc 1hj9gv6u67c qoaif0 12roq19 sijtgr q7mipfk44p s0qfetcsls ja1vhl2nri 10hfeot ot252i s8bz66 o2rhdb5k5u impaz11adn \
      reenaevh8n @5,1 @7,1 @6,2 @5,1 @7,1 @g,1 @i,1 @k,1 @h,1 @j,1 @i,1 @t,1 @v,1 @u,2 @t,1 @v,1 @14,1 @16,1 @18,1 @15,1 @17,1 @16,1 @1h,1 @1j,1 @1i,2 \
      @1h,1 @1j,1 @1t,1 @1v,1 @1u,2 @1t,1 @1v,1 @24,1 @26,1 @28,1 @25,1 @27,1 @26,1 @2h,1 @2j,1 @2i,2 @2h,1 @2j,1 1r1gz93 2nts2ct 2ri67wq 1jojrdonotp \
      2fw0ie9jh9a 1lth7jtw74s 1ztnrsh 14m8qzj 1rfl7zp 13i45tt0ln5 yvz5dcyeid 1pox7dg1k8d k9wrjg p02sra jubyhc ije71gs56q i55f5befj0 epo02k3zwh 3rgnije \
      33euf45 @2,1 2m07u6wjsq5 @1,1 36ara9yf84p @b,1 @d,1 @c,2 @b,1 @d,1 @n,1 @p,1 @o,2 @n,1 @p,1 @y,1 @10,1 @12,1 @z,1 @11,1 @10,1 3p44zhu @1,1 0 \
      4ei8bgn10qo 0 0 18w31n 2bitp58 1 48gvgxw 4yzezz5 427bm7b 5upqhny 4tpgvc8 4hpq38x 5lbnhop 4sxszfj 4gikulz 5obkng8 3zutu0a 3najk2t 49p09oi 3nbim1g \
      4mdwc60 45ccqgu 4iuni4o 5myus7f 4hq7vbz 4totsjj 5lwoqbo 4gj0spl 4snerjz 6879r4j 3i7np1b 3wol8k9 3nkarkm 467shn7 -6kkb4b -1mvdcm 5x1x1p -95emrf \
      6x16nw 6ziza6 -4txbv5 6w98vk 6tgv6i -gkco6m 2hufkw 47psn1 671i5l 7yfflh 1qbj49g 1ze1dp6 25pc6di 1e47a5dbqzh 1qhk9e93pce 1ijrpu3mjvw 4esu57j \
      38b1da3 3wjdy4h 2xtntpxg2em 2lnjhyoikub 3jvdx634jiu 18gsd71 10rp4vn vjmlft yiw8eb7j2e ohqczbrk5t tmazlsela8 17h8p31 27vxjth 1vad5re 17dxin684n1 \
      1v58pvqhjwa 10jlhy58fsy 2udaoov 28blzw2 1v3orr0 26e4qhoz00b 1fdvzym19pv 1thn6p1i4dg 17eddnu 194klx8 r6cndj 14b78okx1ug p8qiwhk18q o9xyu4hb8x \
      1tdpatl 1s7nwjg 2bf3k0s 1axqcrpignx 1nvxox1u781 1oz54xlr8jc 1rpw82i 15l0978 17aur1d 16go2qqqzya sutybqvxpi 187tntzcu5v 15opwl8 1svpswa 18kop4u \
      16m73pzp4uk 19khe126hrq ta0x2jzone 29vdz4o 1qodkbc 1q6c17x 1n45medvu37 18w6nvqnu0w 1mn502ihe45 1bmkysm 1bhuvc9 rnjbgr 17vlr69tiey ph5x21og3r \
      pjp5nzqati 1qc1n5a 1rygxbj 2bc6sdu 19aho1jw53f 1ojw5k6rjzd 1n0kueohhui 1u0uxo7 15pdjpn 1aerntr 16jje7mh59p twkdutsl6l 1bcc0oxxure 15eixcu \
      1q83734 167sn43 162h0q07w1o 16w7nxgpvdx sjhyr1xmvy 2g4vl5b 1vi66wh 207xixp 1q6k4v3kkpb 1eybu39z96o 1uixluaw5lz 156vyoo 110b5al q7w2cr yrn74b4a5o \
      m4p638757a omqq7768rc 23nz9ga 2xbgd77 3q54oyf 1o829egwbff 2yrl7gpg3tj 24pfoldrwz0 2xyw9pi 1jq0hpn 2yjrba3 1gfajhtgkmx 1gpm3fkakws 2s8qyqg4wp9 \
      19fmyte 1przx8v 1qq9b6r 13c0qn8zx8q 1ib1i7efdnx 13xu1dtt9b0 1uiczjp 1rxnhbj 1dejg7n 1kb2n46efgu 15tpub4jcma 17id7dsdsw3 12wb8e8 vi027m rjuj9k \
      tsh0ocnt0l l3mys3jxsk q215s4ryt4 w9c1ns 1ahl33s zrql7j v6qir3liq0 ykxtmej5ip nzvzeyve7d 12vygit 1gmvqy0 14jafaw 10wullgolp9 12h62pe2hwq \
      sfdji1ohbg 54y30ka @1,1 0 6483omnwv7k 0 0 1rri8k 1gmelap 1 4buwmgv 3qjz3oc 3iplwme 691afpf 4tcfbxe 4haed3c 5mkrk5b 4u0ovua 4hyxrh3 5nwgamv \
      4chywjz 3wfnbum 43cmm50 3evt60i 47nlzy1 3m3sl27 41fb7mo 5p1bz18 4h9vj2e 4tlpsdx 5m9g6gj 4hy88rn 4u17254 5zj6rmo 3tefp5v 4sbx1ld 3f031bc 3nt6d8e \
      -d97uh 7esrvk 2cueh8 -gl9wg5 6rw8qa 6uyi2n -4xv90e 6wbqmh 6sdz6a -bkq5ky 5p79g0 -2gcm6h -lobt9 6kh9rc xq2jrf yi95u5 pbrlqm tmefym9u4s m8v7kluk0e \
      lqp3mzjgse i2luky 1ai6nmx 17ybdy6 ifx64gdp87 18up4htjb8m hfhmjsgt5y 1m3pex9 18okl66 1m2ysbl 12fmlea17jg 12f4zaq4xmn 1dykablptr1 1hvgdsv 2ximppk \
      2xn4ati 1f2vpgrneso 2s5wfsgtowq 1f51xh0k5pl 3rkj0bh 2xzltqi 24aro3m 2znn9o3v57g 1ol7woirzbn 25hzn5egi9f 115qtxf 15988qa pnpsla z2weh6q8bq \
      o81a856uzt ltfx7ciyni 20xgew0 1vd4bc8 2gyj7lz 1f19bcgra5d 1q938m57k05 1ve81r9hsnm 1qeolga 15jwuo9 162a1qv 16ajnhpexo2 si7eshov9a 16t8mctlxah \
      15u86ah 1u5jgxs 1a7nz34 16qu7vpw12g 1b7oqi1wdmw tuzdbx27qv 2c7tdvj 1ruvu5m 1r63m1y 1omn1nd7pu8 19h5gfogz4z 1nz3xprw32k 1bkdat6 1bmy3sq qycvi3 \
      186aae10pld p16bvrtam2 oztk903kav 1r32wxb 1r6bi5p 2bf830h 199jlqcijfq 1nuvdrwmiw4 1nrswzchyn5 1tk2m78 15udhyr 199i3rc 16sii3u6lib tjn3sbchp0 \
      1aafkbno6ot 15mzque 1r5ct4e 16lxugf 16hf19fqdaf 17h2o5apyvf snyx7mt3e2 2ei3j9s 1tloj0k 1xcqgwu 1p0w12gtizf 1cxd08fzunh 1siipuz9p15 17r4scm \
      14zt2sd q70f5q 12i3jpcp3xx n1u7ms9n0m olotd7fyoo 1zrywna 2hno8zy 37rd3t2 1jaea985wrk 2h62b169dsc 1zdve4nhk1z 2erqess 16z3xbt 25fss23 16v2gh2qjp5 \
      1294f5jt2lw 258ink0k1e4 ys6yle 123r7v2 rzex9x vahqwpc09k p6aaseki7h mzakwneom1 4nkc7k9 3ib8iip 5igmopc 2udo4vh91h4 3d99hyi4n5k 4guxo2e4ute \
      1sk8g22 1agvkoj 1wiizym 13skn0vy6kd 1689zsbnz8j 1mo7v537yxi 1azvdbo 1uje2zq 1yjz59j 14gc1lv5lxg 1oqdab93kl5 16w8l2upa49 1i57ntq 1iv096h izng69 \
      1j9njmvzl1j jdu2o9mecm j4pyz5ef24 5kjoych @1,1 0 6msu5sx458g 0 0 1ot8tb 1emf443 1 4hlp1a5 4fqkqkg 3uq2jxq 46jhklb 3zupidj 3pahpbl 5lxux70 \
      4td8xsq 4imdd9e 5781tdd 4qgvxir 46z6ec7 4kiwihk 3xou24b 46m2sdn 3rgue65 457h77x 4jpo9v0 3qiexic 46yohof 553fc9g 4ickzy7 4u8a5vx 5bc1yt6 4bo27yy \
      4s4324l 409ea53 4rcwhzr -7wsvij 3hxraq 8hucz7 3n93h 2k98fo iix6 -9y6eky 5byjsa 5id1fb -396ewl 4a1dq1 1kuo0j 256rms -2a6guc 29mxkav 24f3wdu \
      2n7unp9 1mnssy0udkx 1wf492clcml 213a3ex5ipv 25il5ky 1vt215y 1m3vt42 1pj5eh3y8jx 1a4iuau3dpy 1gqahewh2x1 1ejciqo 15chzm5 rw6xim 15jnm17grdd \
      mxj330e2bb s10qcsc1x3 11orrqk 1gmfahb y50lxg 11y9l50vkci ydm8n9iukc omddo6zzb3 1dn6wn8 15lrwxo 10sti6q 12evyvsw3sf sh450lveax xz75p2fadt 1exlkip \
      1dcrifu gmp46w 1f7b8zhxv7n gpvaijbkds h94dsehbxb 118eo59 1ut96i6 27bd9yv wb5fz33y5e 1wtrtxmeb36 12ctji6fcmc 26472xt 1isg9a6 2ac84tt 1bcrdvm32oj \
      1dwx5w3fvlj 1z5xpt4vt7f 1lh6j8p 31ijor1 344t6ec 1hpej32a9w3 2wrx2ctsape 1izmogfdbi7 406hf2d 2n6gy7h 2gy47hy 2rjm6sde0fl 1pet1zcqfxc 2l0z125mfp9 \
      1lxhhnx 1pqouxk j52kqd 1pd1rfm3xrj k9wcbr8xub j0ubsfapmy 2f30btk 1k1be6f 2rkfd8f 1bvwi6etdch 1ir15qlvycw 2d32x1t6x52 1xt7qbe 1cz474z 154ykn1 \
      1ewwy70okwg u02wnnorp4 16rl7ajc2m2 1cjwwsy 214001n 19gecnc 1el2cxpjvfi 1bcvscndup5 vg7q9zpg77 2mqsnvp 1jukanr 25abqbz 1jaqnc01ff9 193xewq934n \
      24iw5ar6s23 1t64j25 1s6b5ta hi1ty8 1vtrndmg6h4 i7qha62rli ihwfw7fzaj 25qjcy8 1u5rr1w 2xzy8vi 1d0hmqvjvsv 1utz1c8gpzm 26iz3rsfuuz 297740d 1891u1c \
      1sermrp 192jtq6di0u zr205imf12 1tlpeyjzmwb 1d8vn2f 1macdhd xr1qth 1cdtxvjp6s5 x5rq4j1j9s s0ly86zj08 3vt8lth 2bdeh6q 46bisev 22bm2y1uuv4 \
      27wpcs9a3a0 3q04iktc15l 1x176nk 18d4vbw 1lgyxcs 16oornc062a zjbgp63esv 1jany42q1ll 1arisnb 1mmna4d 18b3kwn 17m7583dccg 15bq7bcgr9s wynt1h8j1u \
      4kk8bte 324quyy 4yhi18q 2n8noynfsnf 2varo9nxnyq 4acoo2f3kzd 6r7v0hd @1,1 0 81m0zx2fu68 0 0 1rdidy auzopd 1 57grf2t 470t8bv 3qgepv8 4jr5am4 \
      458oyyg 3rpzity 47oslnu 4vzw1yh 49qnj3c 5chvhfx 4r7tohp 49u8rf8 4puwcud 4cqyy1r 5kqpawn 3p8huib 3zy644s 46ka9lk 3uypk46 4fsx5fl 4go5acz 43rucao \
      4psjrvz 59uo9kr 4djp3x8 4q6fka4 49fnwyf 4qjwaws -bccn04 2zsjh 2o0zqf 79w72 8kuunc 3q5of8 -6jxeyt -1fft4l 3sxf27 -5gg4z0 4mt8qh 3wl5h1 3usdbi \
      47n47f 1ny0yhm 1kxneyj jhrdrm 1nlmoh58yp8 jdq9bixygt kemebup25f 2lsnkzz 2n6kakq 42oxusz 1rc8culips0 2r26l7kw4kb 2pm8o3wac44 2zow3k9 1l63gou \
      324wgbc 1hbeyet4qcw 1iizkwfqw9l 2upqfr8321a 1ihd2pm 262mr8f 29ztcdz 1b7qcgva47k 1z22byp2oua 1dl41m937a7 27dw13g 1uow049 11iamdo 1wog2wpxw2b \
      wg6il6wfy0 12mjg13vuu8 1dhxpi6 1f2zm7g gle86i 1fe1jgrcnh1 h887e8laic gozhqj71wi 112q80j 15cdxwb 1dm44c3 sifkobktul 125k2g7ouk4 y7r4goef97 \
      1glmo3w 11v3y3s xjo4aq 128xh5hm2h4 oe54sxdhse xvwww4nuqp 15fhcwf 1f96igy s8c8oe 15tmngh7jdf shzadx0bo4 n1b8qs3h1i 1kxgy1q 1v3wcnf 232qayl \
      19p028m7xc2 1o9c79r4jxz 1f4b2n7v9l1 253osmf 2f8ircp 2quq6f4 1ov0ol1kl65 26149mumx6m 1wys9dsxp41 4oehcde 2tuipq2 43wgzuz 2pok2r2ggob 2dsh1g12sgx \
      3xup5x9agom 1l4l5rr 1dcyjy0 xo766l 1bwubmiojyx s8nsl5llz4 won92ovivm 17cg039 2a8nzvn 1vbuhx0 18089twrv4x 1wcsjplrgzw 100zciw20jq 32xk5uk 1x7pibt \
      29sivd1 1xt2o49fjm6 1fgxnwtyumx 2ahrt6t6vc4 1qrkfp2 1raa50k i72kuo 1tkv48eln6a j0fsexgw76 iute9fo521 29k27l3 1rtslaz 2x5j3he 1dhclp7imjb \
      1rsqgjyq3ps 29iphirlmvt 25v3h5i 19eoart 1m4pny3 1aezo3da4v1 ynij01khgy 1nf7d11j1bh 1dchbko 1qiuify 10od89n 1dgp2w8hloq 10ri0vhr8oa t0km9pjxzc \
      3ksly6w 1z1cszs 3lopzi5 1u4g3t75ui3 1ukxm8vng1e 3cpr96x6tvp 1rcb6sm 1cwn53k 138aj5n 1cpbdhz5by4 u5whl2n1ph 132eyash6aq 19j68ym 22ujpu9 1jnxmo8 \
      1a3pk1lu69j 1kd1gc0reng yabq1zp03c 33kmvkm 1t1f8mc 2kb77sp 1s9g9telzxi 1h620fywt9p 2j7i0qwuv1i 6os3q4h @1,1 0 7ypj2x1u0sg 0 0 1rqowj azg2ct 1 \
      4dtli3f 4xqgd0c 4bcgxys 5cof4n5 4uc6dzl 4jiq76j 575wo7v 4qsbx4r 45p6kuj 4k4lv4d 4ig5a6h 3vw5l5e 4bn46yj 3u4m8bt @5,1 @7,1 @9,1 @b,1 @d,1 @f,1 \
      @h,1 @j,1 @l,1 @n,1 @b,1 @d,1 @f,1 @h,1 -7vekz0 -1fyn1j 3ymc04 -3h27w0 5s8mhk @1,1 @3,1 @5,1 @7,1 @9,1 2pc7kb 60q15n @1,1 @3,1 26cd6v2 2fe8i52 \
      2qlrqxa 1pomizf19d0 25mxaq7nmwo 1xlfwus0zpc 4i4hwh5 2sc80zd 3ysctqg 2nlicuad2c0 2c710de7lb0 3s1f9c8l7l8 1lycehf 1djvmo0 xh4vld 1cid2q3cjhr \
      s0r2naknkl wrshehcqbn 17q6r2j 29zg1n4 1tz00st 18jfs58d3gc 1v74qsnxx5a zu9s8snsl7 2yxrl3g 1vayjwe 25iyjtw 1w2wfbjuah4 1dctqmso7uk 26f571y919w \
      1rxu43h 1t2rf8f hj17pa 1vmbltgrolb ijcqmmsr8y i7p20nzvx6 2511etv 1iasxir 2lb7x9f 18cbawpbiet 1hpr2ixt5la 2476bsyg7y8 2089kmw 1d5i2j1 16j5qi2 \
      1fkxxy7k5iy udgehpruw7 18mtluqoiae @5,1 @7,1 @6,2 @5,1 @7,1 @g,1 @i,1 @k,1 @h,1 @j,1 @i,1 @t,1 @v,1 @u,2 @t,1 @v,1 @14,1 @16,1 @18,1 @15,1 @17,1 \
      @16,1 @1h,1 @1j,1 @1i,2 @1h,1 @1j,1 @1t,1 @1v,1 @1u,2 @1t,1 @1v,1 @24,1 @26,1 @28,1 @25,1 @27,1 @26,1 @2h,1 @2j,1 @2i,2 @2h,1 @2j,1 2bcbsi3 \
      22e1183 1ysze5j 1slt7findqo 1ivxofko0gk 1phqkd19l8h 1jqgfs3 167wgjh 10fkekh 15p6w95hi39 r9ae0ow6f1 zzf60x3u7e 14g7gqt 1ihdgcw 10mmyxj \
      13w5muttap8 104hbydcmb6 qtj6i0xq8x 1y9qtg0 1ktx03z @2,1 1c6pe9yukpm @1,1 1nkxq8nz6j6 @b,1 @d,1 @c,2 @b,1 @d,1 @n,1 @p,1 @o,2 @n,1 @p,1 @y,1 \
      @10,1 @12,1 @z,1 @11,1 @10,1 6hm6fq7 @1,1 0 7q6emzocuww 0 0 1u18uc b74qo3 1 4289uw9 453rycv 3webc01 4xtw2hy 4p4y3q8 4dljijs 4trbiwo 4pp01f8 \
      4da587i 4owg1md 4c8nhps 3snlqil 4b99mfa 3sw47kl 4a0ntca 3v0wc6g 4dphrnh 4p7u0f2 4dc7k8m 4pocr3p 4tstbvw 4dklfix 4p2dmhl 4xkysj1 3uhfl9v 44lgh4t \
      3owokw8 45b13sc -4nwta 19pqqm -gfjqd -4toyah 2mhvam 2zjbes -rwqxz 2ymekm 2l4pok -4zx7uy -gknfk g73ga 1c6g02 49bil7 1w4yuud 1uzh0ly xbd7b8 \
      1sj5pfh0xdw vjwaetw0uh w3fy1gdbps 1m2mdb8 1up6o2r 2h2ek4l 174yoltc7it 1u5skm608c7 1llqkapae9j 26ohjdg 1qyn8ck 2a0kyu7 1gqy4ve1ija 1izgmxkydgf \
      1wpm15zsacm 1l6uf78 2wezxmy 2wgrs5r 1hg623j4n6o 2pmrk5auea9 1hh2qo8j1sd 3qzuzem 25c48gl 2pixtaw 288nf8n4gfp 1lyv631b8f6 2t6rf4egfvd 279q1ii \
      2bywcqa x6w1lr 28p6iacracc xsfp1dpoda vwcwsb4lst 2o1wy5v 1hm255n 2x8me6d 1c40sf7lo1x 1gpo28lvviq 2mfvsab62f0 2d43nm0 1ptmxzn 1h5cnmh 1qmp6l05xdq \
      133xe1q6745 1huc3dxezge 1ozg22f 2fdgyl3 1kbpmwu 1pzvujkf3gz 1l9d7ecyw2e 13yru39big9 2tbnzv8 1ilog6y 2eqeuo5 1iaopw365nc 1ah7tdmya1j 2e8y8x340fr \
      2c4xeks 2c4lpwn udf13i 2cv1mppg6t0 umufzn5sth umyp6a3dvg 2eqd0vk 1ipag05 2tez37n 1aiy2vxq8s4 1ieihl16u2r 2e99wqwmj23 2ff0w07 1owvuq7 1kjwfyj \
      1pw7koj5of7 141hrtkgybw 1lgp4hjnafu 1puae3h 2cxo14s 1h25uq0 1qlfhlo2txk 1hpg7eyc0ez 133qucw2ube 2xpkwhl 1hiwl7h 2ovhf7d 1gm3f82v2e2 1c7ruiw6o0y \
      2n83n5dyugf 2bv7pcv 26qptc6 xd5ld1 2890w3zrwuo vxd074ag2w y060o6jytc 2qkhg5v 25yighn 3szeqnz 1mddm8m3x8e 294bzh2t99e 2uke9devo7i 2x77lua 1kj412o \
      2yefjko 1gtjlycegwb 1hf8u8olbra 2rf19mz4slo 1qm0v25 27hqgmg 2c3o4f6 1gedwkmlb0k 1ydujmgqy0h 1jfrlhu1o3x 2pv8653 1y87gbd 267s6s0 1ugaupfmcdo \
      1h3xvg0nizq 220f2hy0g81 1vexq4w 1jv65dx 18nv32p 1helzg227bt zdqru9d5il 16p295zw72e 1faf8y2 1wyy9on 1er2t3m 1d9g7mmnmsb 1cqvanntyne 108zphcbuxg \
      1yp4z2a 1fhz563 1myu2as 1bv0eeg32o5 13x4b9vz8d6 1isvllxdqh1 5tuu5s1 @1,1 0 6xvwsao6irk 0 0 1y966k 8aa8ay 1 4kqr9ww 44c32rk 3qm93kd 465rabj \
      4x5x2fw 49za52b 5d02sc7 4u8h88m 4j72aq9 56i347p 4mznpa0 3xy0pma 41l81ra 3jliydb 44wttkm 3tuh1a7 4fr47e8 4f84i7p 43w64g5 4q0dan9 56zkyn6 4jcggmu \
      4u696fa 5ejw4qr 44xupke 4rp1vpq 3h5hgvy 3vu89d2 -18ov6h 8hx651 3ani1x -72r5dw -22vuiv 3rwyb2 -3vskdx 5njdgz 5m96in -4wvhti 3d4ffk -2ftgqz \
      -1f9wa7 1u5q7f 1bp7y6w 1eagugb h3z0hm 1dmtsx5kraz hsxvd6orak gvxgqb9gc9 125a0i6 15g9onq 1da6jej t7vejafq61 11qy3m7r96v yql5168a7l 1frykof \
      11je8j6 xhevgt 11oz1ediikn odjpcmgduv xmdzg3gbd6 151rwsn 1efpt89 s95e8e 156eaqlvsaj scbx3l0s20 n2fd5sqpqu 1kf552w 1wn78ds 24teubi 19oqria3naq \
      1q7bsavx41d 1f4k5urxlgo 2699vqt 2hdy8rl 2v329wg 1pj8deb7urt 2920s2zpm0q 1yyouc94h4c 4qb6pqg 2v1y16t 43cr7rb 2rckoqh5m6v 2dyhenre17e 3y21w6bhb6g \
      1k4gixw 1dd046m wgwjkt 1bto29q82yf ro1kd27npo vgi6in8lzo 176topn 2b25lov 1wdstaj 17w6hskqraf 1xhy385yrco 104yr0vqkzn 2zznvp9 1wkubr2 259h542 \
      1xhe3p4ur0f 1dpng0165ac 26a5avv4v0t 1rg0flj 1sqine1 hlahsb 1v3ky9xo5nv ilrsnfxir7 i8en0v0ilv 24owz9w 1ijgd9t 2kyck3o 18flnmmiiac 1husacomujw \
      23q87amwjdo 206gd6w 1d082iq 17188a7 1faof7clb4y ul0e79tgu8 191muhl0cf7 1d74zee 1zja6w9 162muak 1fhbpaahi9i 180x2dkhspk ua0pwo10z2 2m14dnh \
      1im4y25 26w9urx 1hqypqfbjhj 193ivwa8jkv 25n8omx0hih 1s74l7k 1qacc9i hy4q0g 1txl9ld3hgm ifle70s8qy izy7kdd6db 27s91ke 21ji2x2 37496p4 1g1x6ieqfun \
      233t0e8p42h 29hc1hormyb 2f1hyly 15c7873 23xusnm 15xtko9t4cg 10l9dcqrk9y 251kmul90v1 1c8g8tw 1exmwb7 ucvoyr 1965rkjz3kq sfgrpr7lwk qx7ye6p1lu \
      4ky4e66 2xs7iip 5f2p0uj 2h7j37gt49z 2xi3p6mtf19 4kid3k3ce21 2d46tp7 1jt5ce8 2jz7k3x 1ckmotwxkgr 1ghlh36t6gu 281uwvzwey4 1gxzufe 2ab1yvw 2hvyx98 \
      1a3f9xx4wt4 269cf6m8ea2 1ec9mlpg0nh 2fq20xo 20qw6ur 1359jcd 244v4gh2rlq xz3fpicbbr 14ywd1hafcg 6xq2ptl @1,1 0 89cx19ri6io 0 0 1qlb19 an61rz 1 \
      4i6348q 4jwfo4b 41rljs8 4fvuxx9 4edvuaa 3y47hnz 4g0u7wv 4o90maa 478t1uv 4oz02l0 4ki0lji 44i1shl 4j8w53i 40t81ct 4fcbqqi 3y2xdvl 4efa8w4 4fuiol7 \
      41ssfkw 4jzkg96 4i6887n 42k6hkg 4ku0mql 4oeow5q 47jsv1d 4kq5mt6 437wwph 4mzaddw -5hz2xf u1idj 3qsikx tug3b 3ryf41 w4bdt -544te8 -1sh0s 2pkigp \
      -10xa4y 32y0ht 1wz189 1pijf4 -hzqax 2h2e3n6 2cww55a 2nna765 1ust816m3ty 1zqhceduwzz 238s2063wvc 2x1laju 21vu4bx 2jxa7xk 1w8ne1awj82 1nptm9xnhig \
      2cwhgs7x5z8 23kemzb 1n8rldq 1c826fd 1m8yx3sh8h1 1167g36dh8o 1bex7d1pznf 1ix5hsh 25x8f98 1iuthj1 1iar5byz2gh 1i8g3bx1o8q 1283n388dyk 2c3hqp1 \
      1h92jnm 1x9sdzk 1fm7ilnc7th 16ims4npzaw 1v57vvs34qd 22vf0m3 22vor49 utonw8 21xtogul42m ufuscuiljg ufqtvagg6q 1x9y3im 1h5q6kx 2c00qec 16hfgfsi2as \
      1fii09g1v6l 1v4rgyvr0tk 25w40k3 1izssnz 1imw4jr 1iefyzaj6ji 125ppndvcdf 1i1obb6baji 1n8csu5 23t5el7 1cc4mob 1mbcq6eekir 1bl73a3u25l 116kcdbimm4 \
      2je7snh 223l458 2wbhk3n 1nrx7cztxo8 1w885w5bknw 2c5ivdf1vc5 2cy2e0c 2icbdte 2od72xb 1v9z2dngrd8 24bl56okv32 1zrhe9pvh8c 3iwzeue 24vtcjh 368f6z3 \
      212gcpj5df3 1trlp39uqvz 30kbwyvdst8 26t58pk 1qa4bno 1ebi5y5 1p2hbcrj22c 12zpxa6wwtf 1dc8vp1tgce 1k00izz 2dn57ow 1r50k8o 1jrwdo0lz0s 1qvv65u9cwx \
      154avy5x2um 2ritobg 1ler1hs 2a4jivu 1kx2gbl6czh 1ayvzm1chjg 29f8v9feepb 28edi5h 28hi0ph v53clt 2893vn02w7g v31wgh3606 v1ug2vez4o 2a5aqtw 1kdhvv1 \
      2qkmbe1 1ailaioms5g 1jtfj58wwcd 29c25u5m9mu 2d4nbrr 1kqbmko 1p5vid2 1knf1bnypi0 14p9sqiif7w 1p2qqykdl3z 1pj6sem 26kfvy4 1dyyk52 1oknnfqrjux \
      1d6x05adbjb 12iyaucbw6f 33sz5to 1qe33qc 37yxrr7 1l9204lf181 1ndug7njsuk 2yf0djbskxs 29s0du7 1l8uck3 1pma4zu 1jkd0r7pq1d 15v92fblcqo 1nt6h1kk782 \
      1nwbxdk 27sefun 1l93j87 1lsj7ddmrhu 1j8nbo63zfc 15gw3lz07g7 3ck9n88 276y7ps 3m3xkmq 1wxikizd9gd 22e04lkcq5l 358z3bsgjvv 5j1qij5 @1,1 0 \
      6l0l7denbls 0 0 1yzh0i 7rllmm 1 4ffpc2w 4ecnalw 3zgjvrv 4dbgccv 4b8k4lk 3z6ogu6 475pkp1 4av7fu5 4053rp7 4jyz1r1 4i2iif3 4445jvk 4ibrp66 45mbx2l \
      @5,1 @7,1 @9,1 @b,1 @d,1 @f,1 @h,1 @j,1 @l,1 @n,1 @b,1 @d,1 @f,1 @h,1 -250a4m -6nf2s 9thqd -rg9fq 2jeopw @1,1 @3,1 @5,1 @7,1 @9,1 1q3y8e 1jvqk8 \
      @1,1 @3,1 2evf857 2blu7qm 18wu3fm 28b04jc5mmp 15ilyx4yxdn 174zz5pjp78 2jhxa9p 1vul9bp 3adzgef 1h8dc2ar4ho 1wvksm5j0kk 2kvswss9gfh 2naku1f \
      1qb3lnp 2mfrs0i 1k3qbihxkxx 1jlldbnoaj0 2d17y52svjh 1u1x82h 2ef1pw7 2f506kt 1kqfbbeh31f 22uer5j635t 1l7gso3g5ew 2vg9b12 1ulqh30 26607jc \
      1u3u9qzdodx 1dy6gvkbpt3 25l05yk2tst 26ck4kd 28brrq1 19yvo9m 218m004oi8b 16yyc478dfc 15wuwxucas0 279439j 1hlyqa6 2dzudns 1a8dk4yid0w 1e5z2uvlvcf \
      225td8irprv 28p2c40 1rahhn7 1kcjfqu 1oppa0cw2x1 16e848pgjfx 1i1xn2dovtu @5,1 @7,1 @6,2 @5,1 @7,1 @g,1 @i,1 @k,1 @h,1 @j,1 @i,1 @t,1 @v,1 @u,2 \
      @t,1 @v,1 @14,1 @16,1 @18,1 @15,1 @17,1 @16,1 @1h,1 @1j,1 @1i,2 @1h,1 @1j,1 @1t,1 @1v,1 @1u,2 @1t,1 @1v,1 @24,1 @26,1 @28,1 @25,1 @27,1 @26,1 \
      @2h,1 @2j,1 @2i,2 @2h,1 @2j,1 2j7bp1j 1j6rd3a 2sjrjlu 1cjhnrblcmw 1hijz1pog4f 2gftv01qkkn 2g5qvxs 1spt4xj 1r2yku4 1qx073bbylm 190pq68vxbn \
      1pbskeh56ot 1v05a1a 2esykdj 1nuk649 1stvir9h1i5 1lwnb96o5gr 18p4rzr5ph2 2wlicam 1ljdn7f @2,1 1hqfknu31q2 @1,1 2pok33kcbb6 @b,1 @d,1 @c,2 @b,1 \
      @d,1 @n,1 @p,1 @o,2 @n,1 @p,1 @y,1 @10,1 @12,1 @z,1 @11,1 @10,1 55d35n9 @1,1 0 64pyutvdeo0 0 0 202u7p 73lxlh 1 4ihxyjk 4hw1ytn 45qc98c 4eksy98 \
      4e22wpg 3z9hbiz 4d5zb0r 4b550lp 3z2e5r6 46t3nff 49wf4ma 3xdy07i 4hkpbxu 43xcb94 4h4l6qp 45rm0sf 4hq4cj3 4jux13v 3zx0d5z 4aplgrk 46zsjed 3z2ajzj \
      4b3k1rb 4cxwx9j 3xnoedu 4c7abe0 3zqw91q 4hnb4il -e1fuk 28isq6 1zwmxm -1x7ua2 -7mm9u 79ueg -t8kfx 2hnw60 2gr8ti -yiw9h 3gc9e -o8ryh -7lm0b 1iype1 \
      2cqhzwi 2dkbafy 17erx4c 28smb8x7dwv 15e38ubfpiv 14zo1lcxf0c 2ejv28f 1i53o9z 2og1gbw 1b2665rz418 1gfu0rsyucs 2btx2n0r3e3 2fks5la 1tmuau9 1nfnesc \
      1sdhmqicpyb 17orwqghe8s 1makylwonsh 1ty6tfp 2f1mgi8 1mrfzn2 1sk6u83rsb5 1liw6ev1b6k 17l0fusy1r5 2pi1xju 1hnh0x0 2hzvxu2 1fns4rhlbw3 1bomveb5o63 \
      2enmpbtmmni 2elko04 2b1fikv 18rsrsi 27vg2ie6asp 15am94xjqpo 172cc0gw6me 2i6zhd5 1vvyo2q 39inkng 1gwrt704dgu 1wxtj7hx1dg 2jla5d5cro2 2muuh7p \
      1qaik36 2mcy9du 1jy6y8nl0wq 1jnmywojp90 2cr38mpdnl4 1twvjrt 2e9jqg0 2fcm3k1 1kj6in62hmt 22x3785nsyh 1l8s5s3v5es 2veibmy 1uoc3ao 25xtzlm \
      1u7974h1l2u 1dwdg88ld5r 25dv7vxsoqb 264ww8y 28602k6 1a16lk1 2106k2z91d4 170cnp24x8e 15x50soacb3 270onur 1hnwi4c 2dprdyh 1a8mlr2hp72 1e5p57cevnu \
      21uunyakif1 28iaj6e 1r7r8xd 1kctr87 1oks4pxt3s0 16eka4itsnw 1i05mo53yaf 1r97q61 28fnd60 1k9w746 1olfnx01iwd 1hwoo93mjx3 16e7f2ccrf5 2duto2u \
      1hiq30v 27huy8m 1dzwoqmadjy 1aakmo560w1 229hqnfp1v0 288cwbw 25o3zkx 1a61vx2 20q0vi0mdy2 15uhrusqu1r 17870pen6x2 26ogedz 1uwja0x 2x41vt4 \
      1e06m6yspx8 1usz5txj5fp 26k9qewe0yh 2es99tk 1scdftf 2h2nr8n 1jd2z49ctp1 1ktnep66d4r 24n43umr2cu 1qe6pdh 2kknthj 2lf93mv 1jdn5hhj36f 2ax45xz8jdy \
      1jvxycgh363 3l76gsp 1uhkkia 36lj986 1txj67ckcn1 1mhaih7xk10 35mzv2vmbuo 2bcf6pl 1wnga32 1lxvf1a 1swn43wxbyr 194f15cfosd 1is3erq212i 1pippcp \
      2h6sn77 1wn2rad 1nkkn6r9dyk 1ugtet4l4fk 19uhurcz0sw 2t8cp6x 1l8zm46 2ejtxdb 1kbrwgprria 1c5p3ujy9gt 2d5m8dic232 567rsz7 @1,1 0 65qi7pqjyww 0 0 \
      1zo5a1 71nc0g 1 4ckwexq 4mopvrd 45tnsus 4ndbebn 4jokxvq 47sov8t 4hrey9z 4bgfhk1 3w8g3dz 4jzf76f 4dq47nm 3zjb2zn 4en4ued 3w81m35 4dpttjb 40nsc4y \
      4jkd4xq 4lafa93 47uqhc4 4jd8vj5 4r5l612 3wnjft1 49101dz 4bmsm0u 41lgree 4ffnh6a 3yyd5bj 4imwlbp -53hxn0 -88lzt 2m35jk -9dp77 3kuw1f 39a75w \
      -3d9w1m -a3mff 805fs -25x50d 3iclg7 2n8kgi 2g7wng 9ijws 2d2ul9t 2i1a1tb 2rss02d 1ucvcerxmm1 25u6s001kyk 21jxhsbdqh0 3iil3qt 24lh4z3 332g1w0 \
      21gepg6u7eq 1shiexz9tmi 2yihrrk0w9l 24it50j 1px214a 1cluuly 1obqk393uut 12bhm8nlkxl 1bcuz9uv2ni 1iylvpk 2budlrp 1qitpe4 1iicll5vrtv 1q0bwfqvsfg \
      14nc5vsvsxi 2n0tdey 1kxmee1 24w17d9 1kas4enoq3v 19k0mqu0wjx 2416pmd0qtx 26l9aeo 27a207v ulx1g4 26q4t63s8bi untefi73dt ue850g84a6 24uc538 1g5wzwb \
      2hebxtu 17phwmyuh8c 1eulc0alh4l 22wmhsh8oju 295mo29 1muf5in 1fj5n4d 1ndo0mlvh6w 11pd0hhd8sv 1g00egfpizw 1n9iik8 27w1kyr 1du9kbd 1nnrre9c4fw \
      1e6975sxibp 117x5rpzwk0 2jmuwgo 1fm3jo9 2awjtss 1dszle7sq90 1925nci0h9v 27zyvo5jqwg 27spvnq 23vfnf6 wnv1ky 24k5hiqn16z vc5dhxahqo wyi40u10qi \
      2bp5n1w 22xny02 3cej87x 1hj210eslb2 250514v8oca 2e0ca328nws 2phd8pa 1ogizw7 2r05jxk 1imitnxzcpp 1jh81b4b8cl 2hg9ggg5ef7 1q2b4st 2i407kw 2kj21us \
      1iffif2n7rr 2958zzvvygc 1jw0efx7xhr 2zink7a 1zuo4l9 20zkxe6 20wju3a913y 1dho1pojasv 22227d3cw5s 20ke9bm 23c837q wu71ht 2019dh2rvuv wljaqrexdq \
      vecb09om47 20shqsw 1goidum 2bq5g4t 17njlp4xml9 1e7mk8px2om 1xdoeoq158l 2475vgm 1jc48dp 1gwr6hz 1ifye4vr3f5 11sx8nhu2v5 1g2046xlguk 1m4x6ec \
      221nsr9 1bycbcy 1kwtdev9tjn 1axym8kicro 10uuxmqzfn3 2hr587a 1n7ciwj 2l1q1pq 1gahk1ybqad 1i7kln4yu96 2a6lq3p5i4r 241vsn1 1j9iqqo 1jz116w \
      1hfyo7mj8un 13bzz6t3823 1i4mpc8kd9s 1m1rwdz 235vffr 1ger9yb 1jz86w8aofj 1ejga9dz72l 1316kth2vk0 2osi97x 24h6cx2 325ggwe 1q76y2wb0v1 1ys9avj81a6 \
      2hl5mcbwqqr 5se21l6 @1,1 0 6w52849o5xc 0 0 1wg1av 7c96hx 1"⟩

private theorem checked : Codec.checkBlock shapes blockSize payload = true := by
  native_decide

/-- Publish the original geometry in its row order without unfolding the matrix checks. -/
opaque publication : {b : PublicBlock // b.shapes = shapes} :=
  Codec.publishBlock shapes blockSize payload checked

attribute [irreducible] payload

end DiskCovering.N25.B14.Annulus.Block010
