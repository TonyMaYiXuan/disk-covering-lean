module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block033
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6501, String.intercalate " " [
  "g kx m8 fv 0 b p 5v 5k 97 b4 2j 5k 2z 0 1 gjdgxs 2 2h9e6d 89oqgw 1 2t @6,1 4 21adb tro8w 2 bfgyh 1njchs 1 7r7f bwo3k 7 1 5yc1s 4 n29p @9,2 lfna3 @i,1 \
1 4aovr 0 1 16oal @9,2 6p6uf 44ud8g 1 c257 7fx28 b 259ncz @f,2 7q69d @c,2 @19,2 1 7r7d bwo3k 2 @x,2 1 1 0 @3,6 8 1 gjdgxr @c,7 2 @3,5 4 0 1 7 0 1 e 0 1 \
1b 0 1 6p1peh 0 1 13db1k 1u5hvr 1 1g @x,2 2 @6,2 a @6,3 5ighn9 1 4 @19,3 @6,2 @19,4 @f,3 @1u,7 @3,r 8 1 gjdgxv b @l,f 2 0 1 3 @2u,5 6 0 1 b 0 1 l 0 1 1e \
0 1 cd 0 1 gjdgdr 0 1 2f 0 1 t 0 1 f 0 1 9 @3o,5 5 @13,5 3 @3,5 @4c,6 @36,q 5 1 gjdgxo 1 1 89oqgu 1 5 @6,2 3 2r88tm 1 5ighiv 5ighn8 1 x 1dm4et 1 7 @6,2 2 \
44ud8f @i,4 1 @9,2 @r,3 @13,4 @c,3 @1o,j 4to5l3 @7n,1 -3qgp9 tro8w -pdx3t @8x,1 101wy1 @6,1 1ncbh 3b2ozk 1muc1 @6,1 -3ie81 @8b,1 k 9 @c,1 6yxsy2 i \
-31zppvvl 4awf78sg r h87vr496q1 1fvj65r65og j tkluklrb c459mv4gw s -16tf36yyxzjx wgikyfatxtz4 t 1tvdjfj53dbgtxm0syzr 2iwrt08cmmz2d1ltk8f4 12 \
-65w8edwou6ev18g 1p2st8s4wiog2agp 1k -g12qsmbrw8sonpc 0 13 dxpbw5avrsxvqbygel678fkg5zi9ekg fo1yh9he8i3rs6um8bxikti8ncg363up 1l \
282t91e1480wy0rzkixk6gdnwzpciyo0 0 23 -5ul3v88flqc3cpmno18677ls7d0kxiio 0 1d -2sdk2bdz07ks9wp2txp1yzz9zqgs4ffnitdnm 7enloa79bg8ybntuv4d46tobncc44kw53ekxl \
1m -10u1twemekzvi8bvkg46sjk7vm8b3udkpwcg 6u565ssur6ovolzv9cc3v80ar32vi2o4paov 24 59qcjgw0tjnuav2m0mtqfc57uckqxar95urk \
2gvv83ef3tezfvxyadgde9w3vs41diypp4uz7 1n -1rwsaxgen8v2xlx5l7pt1n4blpi2kibuedod1jklc 1gyuuf1b0wh5jymuufoxsye6xoav5c343ic7bldlyn 1w \
-17whf2feajp2h19nwoe5azpxi5bw6oa7j8f8av1p49 2xxpou2m1syb3x9povdvlwsdvclqao6870oen6r7xa 25 -mwz4dm0ej2g9fj75en1xdyswmz2gp3ryxnfpb39di @6,1 1x \
-2ziaec6pqmbtmpx4pzfg1zk0ee7gwkicdprav15rs5a7186hfr 380ur63zfpt6pthvswdlwigk1e021uh3gsotr1nwp916bm8ssq 26 \
txeu2k806baui0ojccj5ilfvtcejypfn3cwfahvm7uwv5jfl6o re79exxv7le33gq0bn7o6cwqbt0hfp1bgrv0vw57ymrzqr2ss5 27 \
-157bn2sed3sz5whvkmrzu1fy0exkhbb2a5ijrtkpmy4eqm0lki8hkwvi0 1zcpl2fbordq1r8ok88tj702v3clcjz84osk9d1er65p9i9cuutxb3875 3hgwh1 @1t,1 jmk1xfv 37a2losdombk \
@18,1 cd910srkfmv1adj4 @14,1 2d9r2fsbxvdeky4c2z8wfyp16ny277n5s @x,1 774feyvsqfiy8guafzjh5e4gh6bnvuspu1y8sg @k,1 \
umhysyrf2ius4haf7x8xd31y92ywvrdi4j1usmrclc @g,1 2hff8cx1qqs8p5uperqyhj9sb66gnf1gjycz6symgagyfo711ssg @f,1 \
4war808ukygpuqbvdw14jgwih77nmalg7p8uo3n0afbn6l7v5udud1damusxs ngkvghzwks8tdo01ytb6bc5kq8g1oi4ebe0qjl14uanednky1h1bb20qdhhvenrb \
1f75x7nilzon25uho8qst3k6o596ou7cz0mabhet4630f4ux3invynwfcwq3wm6lpemtc kx m8 0 1 -6kjz8p @m,1 3ak1m5 @2l,1 1up3dh 0 6t2xgr 0 5v 5k 0 1 -5hjxb3 @c,1 19ca5z \
@2r,1 19ct8f 0 6qfcyd @6,1 c5i9 dpts 6zkp 0 rxfbh @35,1 ycp uv4 2cjd 3fgg a0gdmr @s,1 -1qe37x 22f6m8 -abw767 @4,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 \
gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1wyfobhiqdmexvjr 15cwk90pfx80gikg 494szcu1gd207yxy 5nyd7j8tbbfl51y5 5vq4sh @o,1 \
@d7,4 @dh,4 31 5k 5v 0 @a,2 e p 1c 2 6oe6d 9awbs 1 @c5,2 3 3 @14,1 3 hrfn3l 0 @9,3 6 6mr9p @cn,2 @dh,3 ccgsz @6,2 9ihi9 @d8,2 1do9z @1r,1 1 eqjuj @e8,2 \
u14n bwo3k 1 8cbhd @1k,1 7 3mh0v 0 4 16mh7t @c,2 2d8o79 @ek,2 @de,b 6 1 gjdgxp @9,4 5 0 1 9695xo 0 1 7d4azi @9n,5 @95,b 12 @7q,7 @85,3 @8k,2 gjdgwb @c,2 \
@8n,3 @8k,4 @8h,3 @8e,a u @6,3 29bpi5 @o,2 394s51 @f,6 @o,4 k5ydfl @2q,1 -15ilib 0 4yu13l 0 sz1ld @2z,1 ejqov @8,1 j67p @3i,1 -6v5db @6,1 q 9 @c,1 \
192enqe i -8884w6p fnc38nv r qrtzm2uj1fl 1akz7k13zv7k 10 -dap33046hv kpbncwhrxvcw 19 8i6i20meesjsgfu0eqmu67yy9xe74e79 en3lxek2s8qr6tp3hu2nc740lexfhbc8w j \
3o4lsvt9p7ory 1mvwdcofgz5sv s cm3f0mjzj0uvgub6f 3w8j6qlzxufvvd24g 11 -2pc4sqjvw4fxydajr 12ydbve3zegeupml8g 1a -b66qhlf55g75un3mxtg5dfzwaxivuxieb2d54l \
rjrq72nukgri2o1yi6vbo6oh1m4ndqlogmwvog t -of3xql7prgbr6j7fycbfpr 1rzi27jzzeu9y278ib14bif4 12 -3kanv3e9cdywwf44oip3pof vzr13rzzpf4z13m95ik5r7k 1b \
k18xo8rn9ygagps9yvwz8riaps7exdpv79tx4bl8p5jl 19924w6lqwhit3vi89lopw4wqpvha5xzrjlp1omhcxbj4 1k -1785bvwb7vcx3mhzzj0 2oq3jn20pti2abhd721 13 \
3y5ak2xfejyw7lvxj81z4ml4m5q8d8nlhqt 2e91v3x5u4guydjpi3c5b8t67r72qg1a0nso 1c 2up9vufnpwpy216jv0lfsgkacfbrpmabbgd7tvhv9zswibmcdr85tzr6 \
5t4vpbocpvimcocv7q7so65khnwatmfnckoif2wl8k8t2cv97o5ow0r7 1l -3j1xep1obu3rxmc704wpllg50btrlthc0 ihd98jyogdwcibxr0pqup13wionq8kufkj 23 \
-2mb6z47wmcrpomo9l5c2wk7a5bcrhezpkow 3ldksnvqr6pafkbk9507yv7rbmsm3o1x0zp 1d -a94rr4l0h0qhhp7qoz6gwfjl8hqf5cc8q55ttduvcptc01om248w0dlm9yccep41q4mrf2o \
yjzraurkh2d8jnz7r1g9i4r51qp3cz497n38e29lmagl7iah3n8bpfgjyu4ivcyh2hetpdz 1m -cqsf6x2kt8dn9wojjm9e05chiw5qku9zjyt9228dmxf94ao00 \
31xs9a2b7480jiu55xu1wwo6shl54yi5zpz5syj5ev32gatgsn 24 7nwj7eprlpjn56iyi8asclygcm0rskxqdw8cubnahxs8bs16o 0 1n \
gah8dim265ft00sgupmcgk3cq7qfpnfe30cic6e6061zwa3w52ur4lsfml1pwxu25rjx93nrgwlbxorjerq3rj212i2mqjew53schmtaolc0 \
17i0yxxsgayvtw1hghbqnmgxh629dm0wsvo23204dpx52fp2k4ojeae35jw4stuj9sv5c4s8lr106u06mvbzq9hypca3xv2m8xpu9dmp1g801 1w \
-ueii1uc63zgtgua78xwzcvg4lwlg019f6s4phdiz3cmeo8s5drc2tz9rmh8oqq8sxh1epaqjpcrhrxcad1n49dh114eq2meg72itr0id8hkw 0 25 \
-lcxugkbz4440vjuuti940clwnw4vwa72tqb4r2brr1wiqj4urq5t2kcnagnoh8a50kz8y4gms2cvlfz8mlmwwnmzskuyl145pl33r3qio 0 1x \
-5ffkabfajlw1t8honvsfsolvhiixz3yrf9p8b9bsc4u3hfrxmamwesgo98dmav5ftb2buvzqgtqolmbjrzcrrajlhyi6zymlb56580two9hntcw6pxz14 \
6swpaxyt2l27keapqy4pguma3n1w8gkw2r2e8t3mh5ek85iof0a4t92y7kd2gkr71hmum2yrjvmb7y5ghrz68a4evkxw8bf6jm6lm58oa5ccj2x1lqubz 26 \
5ittby810vikd6ad17potg9gqr4hyw6ztvkzolmx6bcu8vur9vvzxa893kwewdmsspsx7fo9bkhb0086ppzb68otz1sb8m1lcofxxajq2var3hdg6io00 0 27 \
-3606tfmaxxyuhrscbheu9yy5eh2z8ir90jue2w2cpptssn6fh2t9pkv7dy7dr8637ndoahk2qd6fypxg0bl42myvmcp953knh9kiv19pqma0b40n6s9j2zuo47pc \
62holkquisuh5ivioii8iwprbmjkltstcdekd1imgjqk3nobqacqhaorryur51ehdjjruu01n18d85d3151jhd52z59nggm0u4kdv6lcc6mnaqs07eu10tmmsl9h mj7bv7 @2d,1 2csnko0ma1o7 \
15enapszjvqps @18,1 isapf3zz5lyxv6x6nls as4qdzn89k3vaoyorf0nwln9ywdub05r2z3 2cecsczd75rktkfpslcq5nvt1h0i01u2hi4g @u,1 \
1dxssf48fv9ctknu5pb7bwxch49etxa5ltp5x7j764idnulnpxc @q,1 \
h24cp3ua1kz9dytbd2yn39dr5pogsu90zk073xbm5zr7kkz8nhrw9tqr0c8b7uqise3425ha34smrpfgi7fa438aw07hoznoqzc0p8u1h3x8g @j,1 \
6diggs92woexey26qz5w5tez5dxwvgy411si9gwhd0m5oaysin2cc9udwfyl4wlns63wb6dmtey7qgf3gw0oqz7m2my4xrbg6tewzb6uknfjzwukcbjc5l534 @f,1 \
h88e3k4s40ybxryc1u5thlw093dh41hpo0lwyv2tlg71hjynnld7c1okjiislckp8kiz2ib2a3xa1mz308ktp9iu709mdgmwcxst0gqouuh3sfx219k60fxgtfwj7u9s \
1l5gtpoora7xmkpsbd80yqa9g96563x6h5rp3ti67a0wpcljtdsb9f5zc5m9k540jrcpubwoln7eayp5n1md5z3sat8hnf670xlmolgoyajuhby88ngyvcmty2fce4omnvx \
3ubzblk7y2x19fj4u1z0cpjmzt35as2wfefllahsl8cl2z15qsnxqb2rf3e0894e228nze7hnxkl47cq2k8ebhuywji1s6kyvjmvgpcgoqos0yxmbujwvjvq18jckbmgollspog @92,6 -19ca5z \
@6k,1 -5bgtr 0 1bk65v @6,1 @92,6 -3ak1m5 @10,1 3qkkj ntc74 9aw4rp @4,1 @92,4 0 1 @92,4 502wcp @92,5 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 \
27d2q610qmh4w117v 2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 39r3dg0465axs7mwf @4,1 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg pmt7w1 @e,1 @92,4 fv \
m8 kx @92,3 @8,2 @c,2 e p 29 2 atxanr @7w,2 @8n,3 1 @20,1 2 2ffbgt @92,5 1y04x @92,5 2kesx @l,2 t8aap 0 1 5rnfr 0 1 pqyxx @f,2 rs5cj 0 1 dw2ev @f,1 7 \
6r10p 0 4 2pdif ilsnk 1 17382v @9,1 @92,c 3 @6w,4 @gg,2 17 @6,2 5ighmj @8b,5 @c,3 @gp,7 @gm,g z @a8,6 @ks,6 4 0 1 a 0 1 13 0 1 b7j5yb 0 1 5buav7 0 @np,4 \
f @aq,5 5 0 @k7,10 @3,6 i @kd,9 j 0 1 1enue5 @9,2 4kold1 @3c,2 9 @1r,5 @kd,z 4440u1 @es,1 -2z3vv 117lb4 262v83 @5l,1 xmrr7 0 cavp tro8w 1szyd @6,1 -1c29z \
@6w,1 q 9 @c,1 mz44jh i -aayxe3fr e6kbowps r f6157eprz5n 11zw9o4wte68 10 boxk84mbwr l3xxdeq8bvgg 19 7lzw01enom6sw203i45wrn0hwcervffj3 \
gl5jxi5twlcjvefdubqnf9tbuheh2u3g1s j zlksto5t5tqbp cak43gooar2cg s c47d2omd8j1bgzxv5 4kohb1mpxcrrd7lds 11 -12ggiyptv76h4x5r 1eo5bpfaqvmdyiy9s 1a \
-50pud1w8vd1wsydkxw7ipm4tnt4hv8augvnn4i5 edm4w6gkqtsfun3ap6tokh7y9lw1rgo8swh3tog t 6tilgwzs7racl4mdp67cgj 1ftfe8i4bek7okss6tgdyztm 12 \
-6lhw2uqyigdje1o1adpjgft 5r9pky0h9m8uqb74r9tjvzag 1b 4tzya5x7i9tf28jbcspj25tzqgfod8nb6a1i6ib62hn18n i3hbczd5ymjlkvr9ogtwr8jq92jyyva4643evezv9ciej4 1k \
-65t84bhyi7024jsfc54w fh0hrqxhsm0g9hp46n9d 13 -3942601zc9yy34otr7zn8b97vckztqao2hmr 1maeda98ip9t88xybk5k8pp76k9jfl4l2rf9g 1c \
356pgobfc326q31rt876oggtxvqbeschv7oavh2as85d0eccrf6l4wxe6g 4kw19e3jxtaqsilnchjngklqcr4ycrn2x94nsuzcoktx7sx9yvtxushcw1 1l \
3525yncmkcb4536m0uwwz31x0019kn8r0n4 ekllbkb4obgb28hkw1e26fasn2duwa59outd 23 -dip666zf8j8qh3sfmp20hs398myz93obftvk 0 1d \
-jmz6m67u5a3botzh848708mt97mnvzrbrrrlsc4abjtsjh9k18x4weuhsgoj10xbn2aed 3f2sjqjmbc38k9cf0ein0gqdfft93bbdy0apzb23jtztt91stvprdhs4nxm4cskzqq6jun 1m \
-8e5stsbo77i4k2urnhnuzkb2vhvc0okshowwxokxr158mkg 26bbt59vk46kkr3ih3oshgc41rj9339thzr12f790jycj25v 24 -8e4dftem6wlb15klx8y0h1fpv3bzs3lf28wwjwc5woncrbi 0 \
1n bj63og17p0z64f2luoz4p0sg48y7rylopyh2mrm8xdo7idoz1v2fewynsxma9wcmjmfpmst8aidquo8ky65axng0t124dwt32bayw660w \
pqpcbw1j3teoesr1eg57n8p1qck03ydu7jdw45uh4l7b2pv8rwfe7j2p6jdiijnt3ueu2bzmw2ilnfo42joi0mftfq3yzcknsqwof3td1 1w \
-jklts78tsvn111gq07zdhjofr3gfbomniqw8mpevus8j9s7t2fcfhvmr1xq8in0sdgiuh8dvqi5kw4umusd0925wq4fduqrs1avze69kw 0 25 \
-1dbeugy4dg73r9mboy8kquueal6m2vlk44jsklzkkq9sulxudem6fk9n5xqxox9qyozf1qt2vvqi85xucutr252idz3agipgbga4c1s \
25840zo4lbg818e947cfmxq3571o0bv5imm5ochjfdrlx85lqbpa6ml83jm4jjmzfbj8i6zywo7jsyb0c7n1i1vbgb6bwy1pze8q19bg33 1x \
-k8kwdr8qko85xqxw1tcy7ocl7x3z64zvg3v36ho10lbs1weeoyqmbw7xryv3ctzbxkbdj1pnbwe1k7swn3180hhsqz4r2ejbyj1jrw2929lc9eio9 \
q1r652yiv5hk9sc79n0shmlohabskw7k5ppad2nv4ckk2av6gnpgg8kzx600e1h2gx91xy4deoyjrhbhmnrljh5mkr2jaswl9liizrj913f9jmmww 26 \
9esksjft0sfhhfpq0o3qdsiliwc9medcmcxj046f7gtyhtwaa11zebhying6ewmfsorxuptjl0xt8631lw3obdh5v5uq6lajntki5kmroiw58uv9 \
bpzmkabxotgwisyagxrctj65m6g3v03egyys2a7505nnffotwp2gei9g5xasz49hb7rh2ocrmt8chrldbzw7w5x4rc6jhglv64a4y3e29hqo3fl4 27 \
-gqsx2wwcwqgk1xdgliirrx9qd6gtlb5t32hqoxtsud4bi0f1reld6kmgyt3gojxb2tm35he2yiltwdk0zl06681jbbuum9ujx02gt0u7zpz5x37ep8fs8f68 \
y44smpw9vztjq0nujpwifylrs9i9xz60cpc4fc4abikost2xfphsudv51463la4658iumnjuzstcw3gd5du9d4a7m4nfqw34280mfz54kc4u6r22pvc9o0m5 @24,1 @8h,1 jwy0vj3z1kt \
ajyyopd45xq8 @18,1 1qqzgt8p1mbxe2jx7t69s @11,1 6r0jnt46pv6uboxd4ferwf6tbkfj8s6rcm60w @u,1 232y8bjnmyw4zbxjsmy6yknhamn4fzrfq3ojlev83b1vyabr4 @k,1 \
11pnukk17okh2sby394eje7nvbxa0hnztwxm464xcf2rb0i1lg5c09gvrdvjwevww22j3wuj5g4blscb01womg4qrrbb8kuin69vvkphy4g \
1gqybjahplom2cmab47x3ow9p9t0hdifb4dcia9w4ipgffglql4t1ta6iqnume16nwgxmu1lgcnjk7y65zziziqn3f0tfokqe9j9m9f9a6pu0fg5 \
13vmuzss0r1i1xp08ynnf5f0nafesivr8rxenixkoxgclz4g7rxej55e5jp74dwlmuy3ep5qakytmksv5dedn205ddo2nyvl49p1qegol0507ryk19i6 @f,1 \
2qyb6b8bf34jd6chlvsjt8szy2ct56dicsvlmqvqqjjn7ik3gzn6cr9cxoaqjucqmt6fssibhcyd4cge40wfjpi0m84u6lh5yzzgxaf6ir9didsasir7x7bwf1l34 \
1hnte0bs5gqhsbps0ehkpsw9zian75yexq9jar15980jxqq7dx9pu1uhhum3o7u9c29vx0nqh6txdhimer0w1wy0mau8qm6flrw2t40v40wduypkb61yf04lem58geoj \
3lle1m9xudoefd38k9bnd41pdmweskv2r677ahxgzksfqny0d6w274lcvxfgf1qcqc4jahiar1ittqn3in5ybf5urzludvaa979jhzkjtlkmwy36v57gfu60183jb5kkrsao fv @bt,3 -gr6gjz \
@m,1 -1lt1bn @2x,1 -ydjaz @3b,1 do1sf @jd,3 0 1 -3m9dx9 @a,1 -2667vh @3b,1 -b5aet @4,1 8q2mv3 @i,1 6zkp dpts c5i9 0 0 1 @br,2 @bv,2 @bt,e \
2wwwtne1mr2cx7cfv 1uraad7sbfgklg4xs @bt,4 @bj,4 kx m8 3 5 @yc,4 fv m8 1b 2s 1y 2 6g50n3 @be,5 2g2vb @57,1 2 1yevld @bh,2 wd65b @c,1 @y9,4 56odt @i,2 \
4ghz1 @2d,1 1 4og4b @6,2 ckcad 0 1 14ycuh 0 1 kh4ix @o,1 b jt3c3 @l7,2 2h5lj ilsnk 2 wd62j @zi,2 @bq,b a @ak,f b 0 1 1m 0 1 gjdgtx 0 1 w @aw,5 @ae,9 \
@88,h x 1 gjdgxq @c,8 89oqgv 1 3 @c,2 5 0 1 5 @9,2 v @9,2 crlj0f 0 1 3rrxtt 0 1 i @c,2 6 @1o,8 @u,3 @10,3 @16,4 @1f,9 @3,a a 2 @3l,2 ac1cic 0 1 67c4f1 \
@30,5 @2x,b 66ggwn @4n,1 -12q47x @4y,1 -1al1t5 @4,1 hw061 @4,1 2qyir 0 6asp @53,1 -13b3f ntc74 k 9 @c,1 grdohy i -7y1ylg03 acgg0erk r 14q2ziwkeeah \
3ulefvbkob28 j 3emchvmrp 1lilidm8yo s -hpd9fy1d5r7z lehk1ibc2uzuo t chqnsoatm0tgu581hptb f1i3k4tdt4tws79lbedk 12 -2plfzxt5k3upts00 14f85s48himvlccs5 1k \
-azpxxjf5ko7m40lc 0 13 113r0rx1djkgewble8kzkogkuhjfcsu8 1f5ueule62952s273k5s961bm4xd4dpip 1l 4xooq4iaqwykg20q5vimsl2236tx4c8w 0 23 \
-i708czn0eufd8maag3qony4aucbhzb40 0 1d -7daunbnsh51c0v15iivbzj5xggh0ned52vz35 fjjmkj1g7rd1qivvx99korn5iiz7irov7kb9r 1m \
-2nki3iglemc2uin83z5u8ujcvj1u1grvlqx34 0 24 7td9ex25jo2g2l4fb5z8zp5eoygv7h7cy5fk 1q66ia45sv1g6y3jjp12ar2km23wu32rgu993 1n \
-2ty2ud4aq9ih76o7ymtqr7vnzec4gsdrslhj02rk 2kk7khbo9pjp4nsan409z8a6qt3ke60ja5dl1cs9t 1w -5fapeys9es45yk45n9vt2ivj9kvcj4sqdma7njps0r \
chy8sk7qz76r5nmjqchci99isbgc4v8lqc519l5fnz 25 -5m4y9mbccyic72pwvq7v482atufywb5hjnzn2ecjii 0 1x -1zrqo00blwuwfe9c8xeg8r0rly2n7xbubg3cxri41utoitb4jyd \
29n3c75bvyx7lrwlpz76jznxco8x40onv3tihtho2v1hrher5kp 26 7l19ldbc1mrv9ohs8boqbob5txrii93dzbvne9l9i93k0z2zv28 \
6sxa0lfznwrmtbpt5xljnyzs20qrc21zlbgjhgh08l4hag89gq3 27 -95pd6un4yzz0yr7hk6kgvs04diy0fx8btmbzyb03k7yuxrf51m4s1ma1mv2 \
gcn7v71ejl6lfjtenp346yiw9kq1ya7ham16n9e13nzj7vkm72erbrs534n 8dou8z @1z,1 imvg6ff 32vir3ggjg1s @18,1 85l3qvgm5sq65y96o @14,1 \
4eq077gfx1a2gxao47huc7uz6682rvxts @x,1 ni4qu0onrf57sm6g39hotjmiibhqfpeni9e3gg hzxgzd9pvytvwmi2hs1xulzb7noyr63qz1n39hhwn \
aa5jtd7odhja1vl7q7nf16eei4glpj9toqdx0ng5c0 @g,1 jj8kkaaeyhjdrrq44uvs3u05wykaei1xh1mdecm0l2itl0clghkw @f,1 \
15vlxrl14t0g4yt5633wrzcfcq4sj3ysg6u0mgo885ptlcmhz8uqzin9nnxcf2f4 758cb4bpn14m1055ox2wcyqkkdpto153sz0f0m7yitzfuaj7ek1pb0hac9mts0qkt5 \
ewo42o67fs4zamllgr4l938fhmhj13lg783m3nybymned6k4ojoxhn0sxjfna1zseyd62o @m7,4 -5spl0j @2j,1 gqfnh @2h,1 2hhwot @q,1 7lm3xr @v9,5 -98502r @8,1 1kbdt 5yc1s \
ljbs7 1njchs eojnx9 @m7,3 9 p 58wcsl @6,1 @ac,2 @am,2 bswzwf @6,1 -b0can evu4g -8omj0l @v9,9 5lsaph1dbqq7f6d3 39png3imke8yjbb4 @v9,2 rgij3 evu4g @a4,4 \
@ae,4 1h 2s @a,4 e p 1d 2 2glr1f @9t,2 @v9,3 @17n,2 3 4dlvt 4ng5w 1 15w0z tro8w 6 cfqe1 @at,5 2vkrd @9z,2 3llqh @188,2 19y5p @v9,2 5gjh7 @u,2 1j3xvz @i,2 \
rjk2v @m7,2 5xbzh 0 4 2bptr7 @9,2 2bvi6n 0 2 ky0f evu4g @ak,c 7 @iv,9 3rn11a @m4,2 hls99 @md,9 @ma,a 10 1 gjdgxn @be,7 8 0 1 2c 0 1 gjdguc 0 1 d @bq,5 \
@b5,e s q9g74 @8z,2 ft40qi @l,7 h7tzrd @2w,1 -7o6ln @3d,1 2a19gf @4,1 1gjuhd 0 5htj1 @3a,1 -amit @6,1 -dmmf7 @vc,3 @c,1 1333n14 i -316kwhuf 4tps6cxs r \
2j5klm7jnvh 51sxnmnhejk 10 -1abo7kvjusd hyevo0jhvpj4 19 2fo6ney9b71vcdj4hnsdmohgswlyju3er 5lr9axt7ldt7qs4x5m491kpovnncsvj4e8 j dydtvcmgutnrd \
5e2rhe94dzsrk s nq15dw0bn8md6ibh 5n41gdr40mq56hm4 11 -5y5y7s5wsiqmi6uot k26d68wea8syf2mm8 1a -2vrwzmyt6hjf047j4vl8j06hiwv21rfr4dp5uvx \
69ek0a9oz06rsmi14ev2d1atty0anoz7d46dbwg t frrdzifun690tkmrkd7gjs byyn8oy326z2cmwpboe6sih 12 8u1ayy2k1qlp3ss71gmo859 5bjebv35cz3l1m6j96ub0o7k 1b \
mngfk3fyc26kptd7rwcakwmusn04n8zwanaugjiep3pk3 1ns6dqck2oymvb9lhjifdxqc549c3pgdss1onv3733ncc4 1k -nyl6kpcpx60wti9eiv4 1fh24wlj0th3urnr0k55 13 \
3aw2u7hmky5nmfmdmzoljbzajdcqbslrbj jx33ttwfuo61e3amecomronp1nek18wnpc 1c 1795bqr08yvulvdc1sstn6dv6li8k6t22jkfrkwbbtx3ljddqf6gsjt \
5lfmdetj8joyz4pc22jy75mt3v1tsgvd7578y9omynxk3s0qi0vsn6o 1l mxajfv273pm7nouc3re2vg5axrrchn8 23moqckpuxrmxeovw64a9y8opwpatxzi9 23 \
-13stzctpwef614bmzycoi6x0ze80xxa85 0 1d -dhqiibiav53jy5i0lyx74canwj5k22ggnlzni082bku78d26w1meums89vh6kc24j3hpc \
i4125vgqfgza8rkukt1dyhzy3m8ljbsw6e101t42skdy7iqrrpp4c47z60q0ht5f8e38j 1m fwq9lfh4grmcqlz4tr0nr3wjxspgt26e3efeoiyvchn668 \
8pcv0nzepo0s3pfpfp67jn1ru7orsqf5atxl3rxumuy5qrl 24 46m89noyteli5jaungatodhshamzloirxq08411mwkzs1z4 0 1n \
1uxyxz1wrcqgarwh0095t9ea8w9m4r1dgva7prnsvd7sjh0ulw2kt4sf115qsvjlyna7jzll7mte5ot82p2zli0hjct8qacvirb5lmyvwg \
4yyyuascy2pni408ibf0w2votupreu36rbhgvnaawwhcexo6rwbtrb4oylh8grb153ykxm93gmerxh0qpvtot4hgnsl5k2hly0dbdfhin9 1w \
-167flnynbh0jvs99m2y656liyvjav47nl35oz2w0wmfzo814yh4zppcrq5nhhn4732lyzxo17w8h9edgubcr361ixd0ugg53p30jo7yn0g \
1nnnm3lgbcwju1c2u3t0aoyk9y8l4y1293ttmjrfmyts4z829arxx3pkbj5qtl3odpbiz7f15jgxb5o8wmlw9phtjxj1uotvbc4fsh5u7r 25 \
-38byvjlitl582ywkc09ze67flqtc0b751pjhe49efbx27siux8oz4syczauwpptluclj3ilo9e6wumft5yotds7opfv4q183wkoepds @6,1 1x \
-12qqitbzgdcy9l3eqnx59yk8otin9f4b75af8kmdbogsfntelpc8zoudjcrxvm7wshrl31mjbli40eifi6lj137w3t917g3p9orxkrb9mjzbj9gwyo \
1cmox2fr7xxj9j5a82vc143wnwg7rsof8jnuivkhcxexzvl1cxr6lgtp8mrngsfogxpg3245ry6zr9ep3i676rcmfo2m7o8dlrd31hv4nm2nyrhgyb 26 \
61f6qde1q7z4wq75nsgjlt89wh1tqmdpgul5fxuw9bgekgi1dmx7y8kbwjxnzftw4t8bq5ws43u31og4v6ml6cunny5bvukktp6ggwdv56rpq96v4 \
6y3k5hogk9xlxlbqv9mag0k3ex6943hlsiu2p2xc4rukjxv1ujb87jo6djdmyx3huj2aq0lea0zyr23l2lgge6y28ky13gmijc5ks9l8ikya3xcph 27 \
-2980k3achjfgdwcsvoc3d1i2nib0i9sl9wx7ot2ssild65vl1m3jxae6eba9h0qeiz3jd9as4v7n8hgu4n0836v73ydidq8p1aidvxqj7n29umdipf1x4hs \
4b9aens4r6k84wttkgz0d9pgsoez5rijkme9ehrwdurk1k9czrl8e7g3n4tfn948xnycjalgn8xdm0m6kv1dfcv82d1if7fc3szdripi91akrv28rqxcpnv 4vvydn @62,1 17o0s7pgacjz \
zwtrc12zrf28 @18,1 b097yvugtpx0uzikzegw @11,1 7zrxju6n00xennvele0yznqafmjbyvxq8",
  "2wgac7zswk09d8h8h8e2ijola2k99kt1rlz719ba7mbdwx7 1otgohw1uzzor0unpra9fhwfppwpl9bm1b2h51ouh0j4l5og @n,1 \
pkjvl0onx2cm9s2ztztdm89ymdm1a02nprwiu94e5byyzpav5omgmgdpd8lhmr9m9pg0s706smggzx82git3nm8hivm3rxfcv2vk2xb6rk @j,1 \
11rqnctzjiy6br8ibgsprworczfcpa4n8zkl9pqfiauhih00b3udoxlus5nk6oq1y0o4lwldiv7sbvtta85csam5v19yrvroubl7ostt297siqghs5fk00 \
cxrv7zce9jooeqhgpex13t4ee18xhajmpv6s7hbp5kao4os2zarp6mcaxegaxrcqszv1lvsdxqs4u1ujql44a2lo734j9ma0bey5ak4ir3vqbl6qb8s24zl \
11d1e67damzvrm2k2g6vkfcfvakrxfaxmz03u5jhm08uexmny7tcyeowb2zoz2mcpx7g4jlfpiibn25a1bp7ycd361gxe20qasvbvm9c51o1zs1upcuikpftc3nk \
1fssxinax6v5av0uvonp0dzp9awa4wcxjwc2ux8bqd6vvwg9djvynu84y88l4dyvv18pgb0tf8x3spydz34177qv7gi13rys3tlq205ww8xupjgegyqf5fhu6g9villz \
3di9mjg4lcad2hvvbywsxwtcfy5rdca06x77lasocdn72ooquesw1i91kh2n16bb26oyxf5dgrzqrmnia53i8moe0vv8bm32yp8e94kowt5n0lh5kj49isthbluts25kdclc @95,6 -1kbdt 5yc1s \
21ynb @4,1 4hxfgj @u6,3 @95,4 -gqfnh @10,1 3lzafr @4,1 bkuzg1 0 @95,4 37fs9 @a,1 @95,4 ovu83 @7f,1 @95,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 \
1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 66ty8cwmsn0dxyffl 44r39rdgd958o5zwg 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg r8a7xb \
@16,3 fv @93,3 kx m8 1h 2s @8,2 @vc,4 1x 0 @1hv,3 13thj69 0 1 2t 0 3 1 @21,1 3 3jtpkb 0 1 8nv ilsnk 6 @vo,2 @98,4 1 @8z,2 b81o3 @95,2 m8av tro8w 1 o7flz \
@8w,2 rvn17 0 1 6ywwt @l,1 7 98jb5 @14b,2 j3owb @l,2 j3idt 0 1 @1i1,3 1xa7 @wo,2 @vl,c 1127kl @8e,2 fib9cv @hg,5 @7w,b 17 @iv,c 5 @c,2 6 @6,2 w 0 1 \
89oqef 0 1 1f @c,2 7 @c,2 7 @6,2 2 @jj,5 @ip,q n @at,3 @m4,6 e 0 1 bdrrep 0 1 55lph8 @c,3 3b2ozj 1 7 @l,2 @aw,6 @m4,k kqx75 evu4g -21va4v @4d,1 2bqa99 0 \
it1nz @4e,1 3 @5p,2 @8,1 -36wvl @at,3 rwrf3 h4y8a2 i -wahuuquj vqi1zydc r 1k4ey71v7ufh 5wkfg3y71wqo 10 9k007 6n4zdmfyxnc 19 \
4vxrw88qragjm7l2eaygsutnuatezuh gxti8nbp3c7j3hissbowl1lywyz1p0ow j 1b52fyrxepswat blbp27bofm9pc s 1o5w6he7ddpff1nm1 jet0z9aszfuj0duo 11 -1643se18cfu1 \
cxvcni77bmkco98g 1a -9tciadmd3tdlytumvf11uaartfvrle6uwjjmqz o8fu2v82qzkzzhfz9l6101t6mw999oq5p7egtc t 53lcpv2rd6cgsab6y3dwh zcqlv1relc0uzx7qgrg5uwyo 12 \
643rksu8fmty3lej21n hodaxivpao0fhylv8dq2xghc 1b 8bfokfpy26uuwdztalwj08b6q7m00hsey1wr3i6qgftsn 1dnlmxczg36jelxl3r6h7zfr4rne2ipce0sru09psdbj6f 1k \
-2z30qsfy7gtxmsk0bl6o 7x10so1v9mslb5c7z0vh 13 dke6wyv5lgsfv4dxq25wz79h3ewelvam 62na33ncnprwap8w0f657bcqy2kzsm5lm2wjh 1c \
mf0spzb0bd88vxq5b0vx1hi4mdrqne1ayaav3218d13kcjgk4yejtf2m8 zqgav8t1zp7tsrbupthjjb661qszegnlrdiyruupbyhf4qr50n2gpklgb 1l fkyaxckym4b27yum7ajg3ed0vbfo0i680 \
17q97tj2j55kuxuksvu11go5e0ilk4fiq0kwp 23 -157yglttpk4rq0nmce8hikyg4mjhq09sl8u80 0 1d -2jhbo5u1no7oxg1cd1prbuksb1m967h8afdep42gy01owybqyrkdlrxla1chbqz4n2 \
13tllxwyhj3tnpnn8ql6elgqb479zcgw1ghc6w2kq1oxu2iox5rtf4iskp7crkogo7v 1m 85t2cspbxiixl9yif507oadfuw88tarpfrp2jfunh06o \
v0dy2mqndjr065io4rsxjj3h50752tha4djkj2rv2qvcd 24 k4361w87nwew9fs684qml3b5p79t6qox5bwdrtless5s 0 1n \
1z0fvp05lqjh0d5nkofzrujajmp1mipnnfoaxcvhsm3hzmcfqcxj038ynz5xw0uhyt63emf7f3fl1j53nemnz5tu0ti0oq57lbx4em80 \
3v6shtqokwdx5s7kmwoadch9j0prsjl2xhyd0m958al9zv9fnsjpkwmzouzm1tqxw6132783lxi0tap7q53dk7myoj00d6z0wocjjjxv 1w \
-36ajd8bbupmuh8vgnub931f9t8qxql2868ddeyvnv8deducj0obt2yi62j7smlvb9xxmip6w4ul6rxg6nkzkcks6gwdgpxbleyqh0e0w 0 25 \
-3fa4bd61mabskqgw9ckeb5o11pblgyrcb7xiwg7rxczmjho05vsjr9j6x85t0hfmo2vgrrieso2ao1tvc90vibyofayrqjx83z0g0 0 1x \
-ssysb5hua9pkjav5ckm4arbn9ekdh49qf6rfz8o8a3uxfs081gxjvai72mcwtcp471dd9mlowko7dh69hxra45ldbnerwp255ok6josab6w24bm \
12wuhcswniyz4i5barp8631tma1cz661vd2mbcl6evg0xy9cm8zkesdsiq0z1b81yejevnjpeonyhkmlshd8kpfz0dj9pl8ojzui4560mxaozcvj 26 \
vqp7shpb16pmh6otraxrbn0n9yps17c8awsa2fvtrvdvts5b0pcpymf87kj3yfz4fepo8r5lc77rkvjpnldsmzl6yyuwdfur28l1jfhy64grb6o 0 27 \
-19frl6606deln7ch152dthke0fyhiicq3e1hhux3io8zkjkppcqwr9r323wt7mkmwugljkwflcaxrbae4qhxj4y2t9cuuqouvz4aaistvevi5vpblins0lc \
2qa156pl56hli0sehkyf5j5o3gne2rtekudb0t8aeespklro9jkzd53uagj2dbobplbtqeyffy65k9qgx9rnyr2m6pdd78zfrmqubha1aqqolmymhz0jxwv 5532hf @72,1 is2dyj2cxxx \
fquh6yj6t3b4 @18,1 jq26rhw2cywbq0vfsdts @11,1 jw9sslj5kk0lunwyhuot7fc5rrfvjedhtzwg0 @u,1 4cgs516n4aggufrv6nvw474hg7bh4nevb2164aah0uj180p8n4 @q,1 \
2633pijf4ucee36knun4hvtqa36u7x4rk8adgd7xvknmz5g0u21byallzmly4f9kpqtqzyybhcg6w6wgirv5ti9p6m79v6hyimp6vzyf4 @j,1 \
kk8r1q0mw4x88g3fkvqlvnqmud409fe1e1vsgsvliof0v1ayk75e5qiz1iffr5u4r5pfcq54vff1jbl4udsor5g7l0qdlg3f5rhs7axckm1vieunsow @f,1 \
87mz5r5eeogmsvebwsdoiw50hecff9tgdj1lay2y95uj4nniag1638r3d7nuhxwqnc9lv3jcg1bl2krnrrpj3affjnktf3ts285ok1vrqr3mm3910is9mbykr28 \
4bz6nwukh1aprj12290n2nb7z72w81uqwdse27zkfzlggtx9zltw7ocjvtzoa38qc54i8res8lcqgsie6pm2klvim7hzqib50toz7ozjyjniv8e7yhiiqoa61g34q5 \
adc5ipoomjt9zt2ilr2nq3lf795s4aoov5ab2dj1fzroq3js5lk85s2uoqreju3xoy1c004xdkk7jic9mtue8i4r45uh0wlx2l20ow8nk8jdli9a8xkslr3g79mghs5o1s 3 5 0 1 -cc8hh bwo3k \
@uc,2 -1ldalz 0 3coywv @33,1 @uo,4 @uc,2 -2x0a0l @8,1 -j2pfl @4,1 cdt5j ilsnk 9 p @av,2 @at,2 @ar,2 @av,2 @at,e 3lvjo4z9gs9k87e7j @4,1 @at,4 @aj,4 97 b4 \
@uc,4 kx m8 @8,2 1b 2s 25 @at,4 ajhvhz @at,4 4 1y0r7 @uf,2 3ljx1 ntc74 1 4zpax @jd,2 @aq,3 37lih @9z,2 73djr @az,2 4j8i9 @6,2 2ot9r @6,2 35tsd @az,2 \
pambp @9,1 b aajsz @6,2 155y4n @17b,3 @i,2 4zp9j @6,1 @1so,e @ui,5 @1pr,6 7 0 1 12 0 1 gjdgus 0 1 v 0 @jg,4 @1p3,6 @8b,h @1fv,8 @3,6 @l4,3 @1fv,5 b 0 1 f \
@9,2 ga12rh @9,2 9ce1p 0 1 1d 0 1 5 @1p3,14 9 @3l,3 @mj,6 4hm3o0 0 1 c1rd8t 0 @xr,4 @mj,h @3,3 7rj31l @55,1 -14oedb @54,1 -11kcbd @4,1 6yud5 @92,1 cskh \
@7o,1 7v7l @5u,1 -cov7 evu4g k 9 @c,1 k3qyyq i -2av9im5p 2hcnvebk r 53jwf72zlf tx9556ipfk j ptesz2fv dt94o3nfk s -1rrp2d69p7r 4mj1vjool6jk t \
1tbdmxydtwh1mexr2ff 36effgwhpuvcx7snm74 12 -2q690n1cwe594w 24uy91y1x71mkbp 1k -lrvahdb05741s0 0 13 1ck0l7l776fh2irazbygj6hhbmkg0 \
3h0r2fg3vhewxnessf5mz6nzokoekp 1l ix4v2dck2lfiqayknhnnq0eblg5c0 0 23 -1a0cvvbt0yzqg7v8eowd7vjio06o74 0 1d -b5g41yngn6jdhdxb71dnoryyxgk5qkqt9t \
q1pkvbh6au980tqw8mi7idmhlzhy27tw8j 1m -tjkn980evefauiytxgp7vmcikvsn4m4g0 57jiknw8gkg8syqz8xauaviwblhzm1kdnb 24 amkwp74q4wrv38gu7ia3mv0hprx5n0n40 0 1n \
-271zfw5shlb6uil7firwh0x2ggssjsh1lyc2yo 2v9n7xbak8jtqzo4kteg37x3kljax51qjqlmemj 1w -1ap5rhc5onx8xofxxso4oizs46frfrn3f41ceri 0 25 \
-3zf4swv6doxid8gd8jv32kutzlsuntf7xpn7gtk 8lsxnrxvopnh8z0dqg7c9nrapslwrf57n7sv7vl 1x -69yp68z9p81kdf6ohyz04yqowr62vo83zqhnqk2ih23nrg51r \
7ay72rmq01fm7y3642rgk1qmpmf8zokuwnb153qw0vdkzfjhe 26 3tgf38vkxzxbdt2dsv9agnxt1ixixsncxfmtx8o6q9diamjuo 3nh3jdtd00pt3z1l21dqa0vbct7mhuafgbnikjvg0foshprqp \
27 -x46jcynoyfwe3hk2lovyb0yuo3vhnijsblrxndhd1jrc4n4rqq8z8w0 1sk3nrky4myvijxddoz7r0aucfbgs0nvy7n7zkc1onft170f2cr92411 a1vhhd @1z,1 33vr5f7z igyz6b4vp5og \
@18,1 covbwvahdtcwqv4 @14,1 jbbwtp8zpp3q1onbpwltcd1yns37cw @u,1 bhiuaifgee4z2fdylv9mzv7lp8j818pwvsw @k,1 5ze0booiz6z85lwr2w13oug6eyrcf1a7jsvyq60w @g,1 \
awagmlyzfvse0c402llfpwhb6viv0i4myl2e8qqf18b8866328 @f,1 4mhb64tmfnbuggfo4q4ncp52gu6qwk359lf4xu5o04fh8ab2frd6z0dqlpts \
1vf2u4dyexytg36wrtiupl089drkqqy7lgia0znxgior5qjtuki3gofw9iebsqd 4358aoj95obfdotq0rhp8md3ljum4k3mm60lgo2x4qzbqvnivo1t3le6j1cq349rmdc @14z,4 -dfy1fx @m,1 \
@ux,2 14akd tro8w 73jdsb @6,1 @m4,4 @ls,2 @1q6,2 ps84x @8g,1 h99p11 @6,1 @155,2 9 p 16f6ix @a,1 @b3,2 @8,2 dpzna1 @c,1 -7485j 9awbs -ycsvx @i,1 @ux,8 \
41q75oz2txgnp24r 24ih1gopguv0ujy8 @ux,2 fsugn9 @3z,1 @ap,4 @az,4 1h 2s @a,4 e p 1j 2 7qm3fj @1h4,4 6 48wdsj @6,5 20clh @uu,5 13v57 @l1,2 a8f41 @aq,2 \
9etdh @c,2 b66cx @l,2 ywwxd @6,2 ywt31 0 7 9bcv1 0 4 2augk3 0 1 kpovd @l,1 @1q3,g 3 0 1 c 0 1 gjdgwh 0 1 h 0 @11w,f @3,3 13 1 gjdgxl @bq,7 4 @u,3 5ighn7 \
1 7xq0u5 @f,2 2v7tcm @6,2 j @6,2 2 @6,2 @o,4 @u,5 @3,b o @29,6 1v5km7 0 1 eo7wb4 @26,g 7kxz7p @3t,1 -8fq31 @5k,1 2bri5 tro8w 1cvatz @3w,1 5zibd 0 16335 0 \
-5553 5yc1s q 9 4nj0a 3hqvsp i -1ou7oz2d 25mdelnk r 60molzwqopx i1vqou1if4w 10 -46ldhwnqp 40f1xioc3d34 19 23qr4xwszhc25tvxc1p4nvu9v3uytjxif \
50avczpnu6wo3wuj4u8dei30ozz4muwe0w j 978458lopqa1 34jlc63pcadc s 5m83sq6fh2mx1gkd 1gcjidb5l4c63fuo 11 -53qt51qjgbhv2mz 1xsq0hqvg5s84l4w 1a \
-k77la3hrj4seugd6uwyo01mbqnm37lkb4copp 11cgeedj7hp1f0rvbbodf0tqthjq1zzxfyct1c t -9b1m4rkfws7ywq90u4ljh 15fgf6owyzhr7wojt2azs6q 12 -55xibrqtcd9ke5n115vql9 \
4lptoqrnvxz0vmq7897z4qw 1b 1smau6m1frg3kybdv483qz7jgz05g8xm4o442siyizahh 5qw5v9bj37k5p0rk9xpmm0fivuaxfvemd6ypvqwgul754 1k -13hxjb05tc6q2yhb9xc \
2h2hsjqfhmim0kwgfkp 13 1pm1zo37hopcq285wdsqt7jac4bsijlp37 152qidsjpo1cx2on467rltbepe6yd0tj11u 1c oo1zgcp8apdh9er24vo9lk58wqplek20xo5ooex3i7tscn87e3ygojm \
1pje4t1kxdvtrd3dupiovofm0xzggjgylwdpn1wlvqtqcogjgvtcv33n 1l -2p8dvidhoz45fchqtlevwshwubt5wghds kjd96w9uu0ogjcbk33vswnpcp3h6ieriix 23 \
-eg6olut2igfufcrzyhsgy31wrd5bmscj5s 0 1d -358y881zxayrhgzr9p3i5i3iezal44upyl0asklc75ngo9enec719j5lbq30cojl6kupl \
73v7bh6q7ryj9eir2q2j0shnsgtprjwev4kegjd89l8omc3z9mc489d2zj2j87c9583wn 1m -30fqhheam65wxgm9df6vicd3tfarujk37q5o52ojfu3z4 \
ybdsqdvbcr5wff9cu1rg0j42euban4yw4hqk4mhmovsi5 24 5tur4d080rfkhvbt71q8d4jawcldj3gcdt8pzqeub5ckm8 14zlhbikek8g1qf86bw3s4mtuvq7hpmxodd6q1iv23pz1nz 1n \
eyjuid2qhkepdxdmxttq37r3704yeq49s4wsu7dzyazgbckizumqv5cme66vg5z1rtdz0pi5pvhrznbgrqk6etxicep26tjqy1rdy0hs0 \
ziky5zotzops3q72lwmh7pmo68b56qz9t51qfv6u7j1328f2xr1w7o0nc289iesb0bbxjruvc0xj9dlp0pwsht89qm59okwjkcrc5lzmj 1w \
-r42le1wccjdsjugaq4y1j7vdf6lgthextcz9m7ub1lq54kgby7c7i0swheum91l7184tg2ip38cw88sm52txhso6fbrsjy4vk5s7xk16o 0 25 \
-tjwrnf4j3mxbqxgom1sij91hcck206olt6e6hl8t3bsabg7d0e13fm2eywkeo6mvdxqzfc8iure4zm0z5goz10sxmh2d90wshm8zk0 0 1x \
-8gvy94fmtdr8exnismizgfo5jvza6emj0dcin0v3ehwaxgiq6bjvm1vwyooxjd2jszha8xn1xbgltbx5w41l580jc47n2rrs8ydwj5cbgws3xt58b \
ar62bjr8leakc1619gbsu3qzevsugrie89a3vd8c2nnshn8of5fxj7c5qc8ubrg1mlhz6y3b5i612ws5e5olh0itcjxno7c54lf126c71wwddtjpr 26 \
10aeuoy5dgofgu016n4jal6x3p5sez3t2y6uy8ekse89zviheiukv163dchcpu9v40nsy22ixvoyokecfmb6uk835wr095hkxwpnun39y03ghak7k \
170o9a70ydl69c4o51tb7cezxnj7dv21kx14fhgxcamn5ykypolrq4tcmxczdb1s6idzwrsd8m0o4bn4lkmqdw239e7qmotckido48pcs7nlhja6v 27 \
-4xjwy4o1ncj8bmdko47kx8if6zj7ysynosra0ni5nvvnaux4j24d08nlcd0qfnip0b6s5m83pvpowgm36yll589o0nfn2l0e0laa3jm2a3tott719ewdve0 \
a4oruut800fo2u5aaskfs3egxrb41ahj8hf5fst017d9h8z1gblyjq04apgrsbq9p0la18tk6nij873k1f4spsxrgf5ckwjljvkwq6gq7h3x8n3fnpoolqb p5dk5 ntc74 19kw7zlasx \
1fznqgsx5j4 @18,1 fyguefe7vj0gish4k5c @11,1 4uv7ozl9s4ajhq4plapduc1uapok6ftul8g @r,1 1b14eblj7ogviclyh8z6fftsdfso4dgupj4ljwx7sj4ieneo @q,1 \
k2h8eaeupuwiiwze9lzeidm4xtvhb5rlh56m3m9k5mbqmro52umyp7zip6tid11mpe73wmn95nya29p9e4cs3ggevl4n84kf5b354x3ojk @j,1 \
7hu2di2lm2swgip7sv1on5y3shg4rlrok1gw9zi9bgef7hw16te91d3tekgpgwbwhd8rd086xpa6j1qvjg954ubdu73chkr2gghqlfq71yjvzmz6ohi4g @f,1 \
su6nvd0xtxavt208ls0n7gjrn9rpwjsltoaidpzo4cpk52l0q995xmjdhca0ehzidi8phy0vh429i5cihi95khgmomt1jscut5270nqyl4joun67vozb6j3b5s0 \
f7xpdkkuk2pio8ephss1wy5qtyc44wowfj00aamuev2h93syee6e2xdsahbqj7v5cyetcc1xtxot9j13nn4l0rhjn406tq4d1pb6noru8cdre9dcuge4etgzuoa9lfd \
10ceek4fwzy3p6z8n5dmg8kfuiwsj6kvdi0m0b9tw7nki6iedge763avnzxc6p87ub7ub5y1nngaevs7xwp40a33vhyqp8rokdy9zjjny5e3jwapwaax5dccio2jo0boh1j4 @9n,6 @1qr,2 -fsth \
2z60w 3ndy5f @9n,7 @vf,2 o0yif 0 dt49e5 @9n,5 0 1 @9n,4 20obpp @g,1 @9n,4 @km,8 2j5l6dj040584gy5 1hjtz6z30g934dog @km,2 5ma2pr @8l,1 @9d,4 3 5 @4,2 1h 2s \
@201,4 e p 20 2 cqyz5j @9b,4 @14k,4 e82yb @uu,2 1s8v 9awbs 6 z33 evu4g @9q,4 11d1x @9h,2 5zk61 @14k,2 j0op @i,2 4gstv @9z,2 5tqed 0 1 7a5xr @vc,2 8rej \
evu4g 4 432xz @f,2 kff3f @v6,2 sjx3 0 @km,c 4 @hp,3 7 0 @1yw,2 0 1 n 0 @ig,4 @1qr,k 12 @k4,d @10,2 3 @10,2 d @9,2 2p60qt @9,2 2vcoxt @6,2 j @1r,3 @6,2 7 \
@1sr,5 @k1,t k @16k,6 3 0 @16b,4 evl2ke 0 1 1nsebh 0 1 r 0 @3f,4 @1s6,9 @1c,e 37ahp 4ng5w -1pox2d @5v,1 21ed0n 0 1j5cxd 0 166gf @5m,1 cisl 0 -4r9o5 0 q 9 \
@c,1 rb9vko i -5m7srkod 8fh9qtmo r 3ou0jq2n1dp 7j0xp8d6vwg 10 3e7isp81 6rx8qb4o74 19 1dxwde8hy4imo0o3gbvwz8japa8jvwyr 2clbboewkeb4b0v7n0et0pd2mai0cdx4w j \
od71qtw8h7dqz 83d7ay58o8z8w s de1alzfqhyf04tff 4c4i0ob47jbvh0u8 11 -35txoitl54hjye3 2pkt9f6y4pkx650w 1a -3hsaf9kaf55f3j87bg72df5liogio5t437ja9r \
6rnalphhip3uiwybulb5vqrrudiof2edxhrfq8 t -12nbnkfgqwfd42owlmhe4f 1idvzvn8fhou77q8r5n14fbk 12 -3jv1tc5lyfdqxpmlzn6mn3 r6xzxtm7quf3lv4dktik7ns 1b \
1vbvo22qcby602eesrr0dd54lqjen7wj946cugjfxcxgr 8hjnq4h37c3v2vezd4qm4pd2dzlugjkjxe58am7lav3a2 1k -45kp00qymdpa8l4l5czk a5e06zfce8055trozu0h 13 \
8p3rzlycy1br3phvuy177z7akl64i3awq2 c61ujudct418trsxsbndmrm8qgh4pwvl3e3 1c i6oojwui7i79mhyrecost60paekuhvugufk8bln04q2ja4gg4pailzuo \
10gjp9ovn6mkiah7zv3m3y54n1odto186fsjd14mzya4ibvodgrwpspjd 1l -axqr4mgerufdjbg5gozxzqhxamxk6b7cw @6,1 23 -5xdeif1qn4aoomf2gsuczyrw9ka9rb9fy8 \
79dmsy17fz83obtee45zs3qzub0vggfnx9 1d -opqnif2pwsy7dhg9kaedajam92ekcw02oqk0173alc3wzrijbqk0aso45vz5pf4ize6 \
1jyri5obz8lnkrve0pbrcuqilwidz0lvricnthcnamn3u5uxm9u2ujjacvygoo5d6io7 1m -1kr4i7ihro8wmub5yrxvg63xatx3gqpb0r7yhbcdzqbrs \
18ts8hyzy38ata16zsj8t8puf9cz6p9enhghz5juomv60b 24 gr527hxxf58n6hh7tnz8g7c9l9x3rg2iu21szny7f160w 3qhcphwzu9owfu3kzdlqfq5j9s2xk3s7ygdhxgnk1wli0x 1n \
fny40iphilw1gvrcrcqdvyuiwgw76rdzqsl82qnw3pe0t6owt7aptbxpjotwsfyc69kr9zo62ywou8svdhgndf2digxer49ug56fu2o \
x41pcx59thu59z2vegq0i20jhwy7tr2fznxa7donb9xm2k2jsu5y3k88r3eiunxizugi5q9avt43g7nhw14ific88gk3esi6x0gu0w1 1w \
-qobc1e97ioc51e0neruz5tc37jt9b2c6vgcxudpig8vdrvzpcpjot5gjcxfwzcbvr7wr1eopyuvvfrf3vn2ee8gwcfmd4gvl0sdi58g 0 25 \
-on4ru55xmzkknhjzm1rn1ukym85onwuz60hnm688ciabcetv43cpcp08a3tjn5s2od91dthzr7scsthbj5nn73ex6surwkr07pc0 0 1x \
-4umt558meieas42j5lr8e418owz6h6kq86b4zf4kyptekli34qdhh1hk26784cbvx98hxdw8bwukmhelabsiw1dwz8daku0hjs048voivsccpc \
6ap4l52cs1s95t3ivwbhc0a1dz8w1cekvdmn7iphi6imb6zhkqpddata131pwm5u4t4g5s5v6nmvswkerkpzs6gxp2jzyr2hkq1vxd94xrrt9d 26 \
1jez8lh55kubppc4drmhr09ip6zyixghiam1efidufef034lg23kikvg1fo4vgj0a55ps74mk2o755vwhhqygni8uyig71k5gidn0u6jn9ejvcw \
1x9oegjpwkjmsrw2rqviao32f9rpsesgdl5x3apscjzotf4udc5r32ay2bxiwyrs7gwcxrlsj17zpty8ifbxxlz6ans3zm9rdbykr71sibhhxuz 27 \
-18xt4qzwz3p6pls6q4nm734vcd8u104ocmnlxf43svftxjqyaenbowecl46b21d4a6bfes85su5va3gn7edirpudzwywppxsoctw4iyvd57os9jikpwcg \
2r79ffsgw3rem2j5ylnc4evtsgdlk4i7re3mjsr6lwjpngyo8iaaas7bxqj9dp0677o5s7735yoyin3hniktcjdbxvc5esjvyun68l305y498rex3y6wd 3ewqg3 @7b,1 q810migzavz \
p3f4c3vyyc5c @18,1 15b8tbbkcooaf42u7turk 10i5jnj42fc3qhbetcyy4wauq7dfe5qmra69 cr3wuicwbfc6ih2m3dndoo3zeihpd1md4su8 @u,1 \
3cdh3lsi5mc0sabmco6rr47d73ftu5tvflbyeg784fps5j4 @q,1 \
jr4gsmz1onrsrug40timxhpyd28aehdhra7um4uxhq80t7sk2t5ocutyj2vw60tz6jcj9gp587potny1w4ff10r6gl9juu5fbcugpla8 @g,1 \
1ebbn33g6qotugm2w16fmui2glxfisz6ydv1xo2t7nqlr6p4g213exb0gjcirfdplknptcmwtb3msjoi3n5wv1kgix3d88lrqr8hm70odjdufc17bpc @f,1 \
7z22ip0cb17niogbahhycfci0yu179h5ek7eyjg5uc4jyuvdkcrq0ksrtt3wqqo600nn8kvrocglbsbbsfabz0xolwsxt4n0cj7dmllvry4gxfv1gxu0zn6kg \
jkcnlueac7pkxssw55v4jmxq519wbpcyiowqlojjvbigls0k2wa0ir99u9v0eahp9eyhrqm63kxml6ujscpzyegwslgkm84ad90wd85s257j7wbzul8zwwtk58ep \
1b3sqnw79vidtc7fqvxd60thyculba0x7978o1tqpdys8l9sgo7iiljqf4jm7kp67ekpi9e5w06psui8695j6bjosbs9r8poz2mwemzdg5vyjfver38jrdpf0rjwwbq80 @vo,4 -3tm87p @m,1 \
-1fknqt 0 -k55pd @8m,1 1m6i1p @35,1 @be,4 -cq2p5l @3h,1 -2kbfjp 0 -r7cp @c,1 jcp5v ntc74 9 p @aw,2 0 @1q0,3 @b4,2 @b2,e 1i47a4udgizgesqll \
tr0njvho911qflkw @b2,4 @2at,5 @21t,3 2p @21t,5 1 2 2h 0 @vo,3 8jnm01 @21w,5 1offv @1p,1 2 3tpvhl @kv,5 2nyll @f,5 6dhff @bq,2 1bme0v 0 1 77th7 0 1 438n5 \
@l1,2 m6vxp @c,2 b3fyz @1q6,2 2cf8nx @6,2 iztb 3pyj4 @ks,c @az,4 @9,4 @1fd,5 gjdgt1 @c,2 t @ti,3 @c,3 @2j3,2 @9k,q z @15t,d @16b,2 @x9,9 19 @o,2 2l04al \
@f,2 5oom3q 0 1 1j @9,2 8 @9,2 9 @6,2 3 @u,6 @17e,9 @3,3 @17h,j @3,9 c @2c,9 @1f,3 7 0 @f2,4 5i5a7m @c,2 5j2wfr @c,2 t 0 @y9,4 @26,6 @20,t 85kqtx @6b,1 \
-8aain @77,1 -1ivob9 @6c,1 1h3r9l 0 8yu6f 0 19vhf @6r,1 -2w1ah @c,1 m 9 -63ip9 458lum i -cq512dj i0v5s80 r f4glrqjiud 110so6uf9mo 10 2td44r6e4d \
2uu7n70ieqyo j 64eyhladn3g1 djxtjvaaseo s 2163dkhm4xpla31 5g3b51mgufbiw0 11 -1nmjxvb6of0b1ri7 a34smoc9v0dcb9c t 51q4mbneqcv8yr50z82kkx \
bfnn69whz2a2izje3pa8gw 12 1z2s9n7exq12ewomffxeo cv43kk527y2buczbd5y0j 1k -1nrjefeu1zbhdjbfk0 7okivh9jayejtauqlb 13 lm1vtw7jm2v7e644o5ayrcbqzuqqq9lktu \
2zqyar33rujsovs4iu9cix5kms6s14a5jrd 1l uocjdy3fxlzukpkcrgwpsvhoujoz9s4qo0 0 23 -14tctgyudhb9t8gmot37vub68poonpjq4g0 0 1d \
-2n3rqm6pehizwhl22s2bwstnu27gdlrzv4kapm1yaoh8m2o wls1aq2l6tohw8sm0033920ert92wvklwzz59nl00blk97 1m 1a4r45xqibqm0c2ries7xwdizw2ejt4yeob5n2pcszemalo 0 24 \
2bpeqk5yejkwliw1kte5tfxgzwacaj1no9xmcz199c148ao 0 1n gc54z00vj8v070h6ykp9cm1josym0hj77lxssg72c7m93mf7k2 \
1187tn5lrq1lhwywgqgvgi9lxblsl461n3q55e92h28l6sl3k4t 1w -7epijy14shp7uuttqksre1dgpws8sxip5mc79s3ds80pnwv4hhy \
9b1yesefxiedh8q46m7v4kehbwg5a1ierxjack9m9k5ap59w179 25 -61fwrr3dsd8feoklcbmeia3vrzx0iamiz9o8ngjd6ma0rkin5",
  "22gfnab7jg36ztxsxgxqx0j7un7l68c3a7gaasi4y4h6dl6749m 1x -7quhic79p05scr974vm07zs0c38xzu0cslf66qgbzgcsw9rmmx3eexyq558 \
9l74w4ak4umio7ug04dr9t835y83x7uya0ltx70h1oknafrf2uuvd4vzlnt 26 9cllifcp3ikwqxevwd1et1ujne6x2tvw73z0jejvdc5txfofv8ibqj1v3y0 0 27 \
-te2nh5h5al4rvzi7okdoeotrsh3qpagxw9f0o7h0il2tpje76migiv5cjtoy98mxdr 1lj6vv3abav8x3hxo58svhasl5p03ifi4rste5mk59qrnvx2l43zswp4tzjyhcyqhmz qv2hr ntc74 \
3nqrs1luzr 3t4a6xcojny8 @15,1 kr6r7edp6h24aq0ow0 @14,1 o4rr1yk0qt78kysdw6oriwhl1o6mrmmgow0 @x,1 6uqn060pnj9dnbfty3pfc98ck66ej8miy12u04jqe76mmb5s @n,1 \
7hm2sf8zzaf1j9w8x5x4ri5fgijifpgj6jzuu0vej2w7j0deh5a8 @j,1 2ma443mz14jqbkzdkq4t8ursrw26cst49sh3daycnt9f44kwdyjo69o7zrxgcg @f,1 \
4jwyzqnl7fy098vw2gqri6c0u15544ppvo70vyldim886yxaw6wh0awszoc2barrzqashs0 c55ecnmnv9l6apddw60uugsdoia3crvxeclq5sik7ztn96ak10ds8j2uxocmumvoctt7kz1yl \
rbhv5curlmu4x50w3lgl37h5loz33ew0teyxav4jmvkmotrxyqrtev1oeudj2zyk6fxln2ndxknr4 @17h,4 -8q25lt @2j,1 -1 0 -2tl33d @2v,1 4wbhy5 @225,5 -7qycyl @c,1 3p00j \
117lb4 -68wzf @4,1 bf3oxb @225,5 11sw39 @8,1 @225,4 1lm8dx @3f,1 -efror9 @e,1 -5j3qfv @a,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah \
63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 a42qy3lvr2if0ctvl @4,1 2xq8qshidcmjnqsxx @7,1 qtsu6x @225,5 @c5,4 1 2 @a,4 2v 0 1m 2 8p6li1 @bn,5 \
n50x @d9,1 2 9as2e3 @ng,4 6 bwjev @wx,5 3i59h @l,2 1atie7 @9,2 3fsn 7fx28 1 hka01 @6,2 wlfx @18e,2 mmw9j @22t,2 15gt1 0 4 2cs5pt 0 1 l6xc9 @wx,d 5 @uo,3 \
4 0 1 ig 0 1 gjdget 0 @202,4 @js,b 18 @ky,6 @3,3 @wu,6 g 0 1 6z9fug 0 1 9k411d 0 1 o 0 @l4,a @8k,e p @16b,6 6 0 1 11 0 1 gjdgvs 0 @1su,l 928d9b @48,1 \
-geb25 @hk,1 -2jcfb @3x,1 1cnpfr 0 4la9r @8,1 upv 2z60w -13gwv @a,1 q 9 @c,1 14yhsgu i -2rbibgtf 47p383og r 10rizj3xo27 29a93bmivb4 10 cr9t30i9mt \
4pccxx7xb85c 19 oqs82ut9v1mje472st39ihok7pny5 i1gfyutu6rjjjqe1pqfwak34kiq5wqo j gi40fuxqvpza9 1yajxucf2yo4w s 3pvjvzb5h7teau23 itzcjn0g4wuchj4 11 \
-ceyvk1muvbafer55 6jeruthnlpejc34w 1a -z39sncrk84pijlhjyyphsq8u2vknx5187lh 2sbc27d1x2wt5aardcrqqsolo26gsd1m5lds t 975s46gco22kmouq2yf6pur \
u39qkrej9lnmn3vojene8ps 12 wouti500sgt7xdj5w2ckz39 46gcovt0oc0a57jeep18z7kw 1b 7ibh5971qz0ibzyr78tqrj3g8bm16a39guulb4xsnr \
4094n59vpw9cef23yr2w1jf9slbpt9zcjyqlkulq354 1k -s7rvavrkiqnobxnxq0w 2t2yg7hvy7jhdeb3dtwt 13 hvg3y4kk4m5819bx4m3swwljclijkie5sib \
1fr1j3xjv1dto3lrkh2hoe6d8ottxr4uwq3l 1c ukd05e4mndo8kprzhhe6oqh0r96t2a2gvw6xq6y1spzzgdbnwt5wg d8c3upgl2ahujrxksuvinax97c8bh5kmpslakj5knli4bw0yjvidd7 1l \
42k66webgvkdf0ri2ehu8i9v9bf9q6rpj40 h90idb6mcglw1796totw4q4ew9xz91mawp7 23 -7zx1sf8cgj4i8iqcuczu23uvjzaiw1228zk 0 1d \
-4m88c0u6zwtdx6iux20tk75k2zrez0yhpdol0u36h946sbtigd9qe3a7fs05ygks8yr 2x7ai4ifx2qnnrebf3gye6lbu2cy6xkxtfcbmfeybwk9yfsxhqk9pfdwfldc0i5fg6m 1m \
9d9gx878a2e34qfxjyevq4rmayvq5b6szah90zlwk9fix30 dprdz05f8lj3uwvkir4yxv1q7zebpxun37s7ek1hlt9x8jv 24 heahjs20hpuuulpradzw2945bae0ldi2p3jx58qbjnhawyo 0 1n \
11hbcjeet6nx1twsyiyc0xp9gxz5yd930g2gbclt45x2um9c747j8bpfm8cthirlod3eg6pprvsx5wtd3507lsy8ov5zic5ds6bk0 \
2e6v3bp3oaxjyajcwydb59ibfcexgtujlco5t7b9rnyi0cg7gw5ycyszakh05f79t875ykje13l60qcjaqp0lhftoak8375ya127j 1w \
-1vap1omszs3ufvueumyyjsvx06jsbsxf65bihary4kfy0cccvxnqtazrcnu11e973abpg01jpeerod1n6gb9uqlg5zgcxsq3dxr0g 0 25 \
-2bhh51jv0ch9xh87q64s2yjl9c0bjze9bsi7faubb217fckhlg49cetxt42mwd1jnuuam7a8c3x7yykdu0vfgzqcq868fzbf28 \
7u2tr8tse31tarxwg7r70v4b7o9l5zi57p3su4apf9ojo1h1jacxwm9r54tguu45xh0ji8b3df0jpayhc8tibej27i7a3x9ntju5 1x \
-5v0tn0volawmksb6qi4s51acptp5nycat50ug0ilwircaq2un7y3xvkn81awugwovyfnogrn1b7gjzwr5gpw1im44d563g0vpsfy1nyroqk5s \
7890phvt9tpm71on0fnj09nqab73vhje5acmcqp5d398p37nsas165mnboq6h32nkewkbtiynyria23gh60qmhfgjh6y14eq7zrkma6bdda9b 26 \
6xs9r7j1zxfseab5pth8s39pb17nhoafqxfw7mtguf4gmgomt8sw82icc5953yb3a6qp70y1ooghp2xoimejksrinep9sx2ywclcp5mnsn120 0 27 \
-b5o87prls4ujhmy2a3tq5p1qmrwzbuln3v2sjj4eq6zzv63foys0tz09dht5bknwx2ilw11axcl0ujjzjy04mug6ui84xflpvz6fv9ovnbkaroorv1w \
lj8f6xzxvei5rg8heer07x1k5h6nvrblbxtwl89p5lzvn5kyf0d7lptle8xj98dwdbj4cffrka4idbx5vhv3sftugphstqmo9028ikw55wy1zexwltj 43g6g3 @29,1 6bqzt0ebfcz \
11mqvjdreht6o @18,1 9ysw5vxe1jyxp1mviebk @17,1 e41ailsaykx9sa30uoyen7sauvf8xptzx5a8 @u,1 tmklpa0d307gy1bbf38hp2syd7rneabjjkddvlhj40oofo5c @q,1 \
1rdaiuycfr49w9c380f72ekgxbdw78f3tn17rdh86hmho7ddot4de41sqxkr1zuw78t3umccm3lbz4qfboy0rdp7wp22648tvqz30g @j,1 \
i6u3q483fwu27wp28j8oszbl2zl7x8m3u55pc4qdn40hzm8p9jrjg9exasg347m8eyku5showmxn39t35dumepahdlyu4lt36n5i37z7bafqyzgg @f,1 \
1psf3gmuz8li9q4j2zk6msghami6hzu14lb67k89rar4uhpr6c12hqexqismwng9tk6gx6turlqi0uemxw7epsxccfkcho899vwhe762247xkw7ae9q7qw7k \
1zxfuopj0nf8ir73v5mpsxn59sjtx1iaeprljvcj5o8ggd3k1pi5xp24cnrars3xmu39fyzy3zqmliu7tfv13t6i3giv2g1bh4wfhq2217s1zsxhamso3yt7rsj \
4jlv3tiwzdytb3xrtl11zjpocslkmt27rb1qsn67lnjw98p21da2mdvcp0x99pa0qxznqwso9h97i7po1c7y2oldqyfu53clwvhinvvfgxqmfhvua5po2ht8nh4u58g @9w,6 -3p00j @9k,1 -3sx7d \
ilsnk 21dqwz @m1,5 @9w,2 1 0 -85kcr @77,1 1boyln @8c,1 @9w,4 16auox @x9,3 @9w,2 2ql011 @i,1 @9w,4 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 4f5u5gqv1ipisbd 2prniczakwhcbbk 9k3gry4x423jqh5 @7,1 1awdz5 tro8w @2c1,6 fv 0 1 2 @1hx,4 2v 5k 2y 2 \
946yqj @x3,7 1 1b81 @w3,2 9dyu0l @m1,5 jy1xj @9z,5 brsv1 @6,2 stkod 0 1 3kv3f @i,2 jzj05 @9,2 z7bnn 0 1 hlnpr @1id,2 4oo7 @3o,1 4 2cpg8t @c,2 2cq7sl 0 \
@9z,e @1rr,b 2 0 @k1,4 t 0 1 6e @c,2 89oq8b 0 1 q 0 1 h @f,2 @2kx,4 @kj,1a @3,6 j @3aa,2 @bq,a @2mr,4 0 @23,4 i 0 1 1w 0 1 ahnr8q 0 1 61ppht 0 1 22 0 1 p \
@az,5 8 0 @be,4 @39v,15 @3,i @5i,5 @1x3,3 0 1 2e4c3a 0 1 5vkect @2x,5 @1wx,d @4u,p io3drh @7k,1 -g6rvb @7p,1 63jb 0 12gyv evu4g 6po4t @7y,1 17df 4ng5w \
-dvnrz @c,1 q 9 uhoj 161lo0k i -b8f0yysv pyblhocg r exb1ct0ghrj lq98eiqh934 10 -3ca3zmg9y9 yrlz1mrysxs 19 afblmc3s0mtpbu3fxlnk7zflym03n \
etcg2axw98bsxxruusct704ooekfs3k j 67s7945ipp2sp 13bd54ct2ecf4 s 3i1a0l2bg5ujdmew9 iac57n2o2i469w3k 11 -2ei37oe4c03qvhcih 10koafa5c508cjs74 1a \
-31h5mu9fwcnzwy1js555kvaoz20zzjmapmd mfxxykaijy2sgjw3bsbravw52dl2rbf3cow t 5bqqdeuq4b6s0gmtbmcswrez 7dsa2p3pedga9jwmid1t1s9s 12 x4kdux9eg0clj46hs4i1ab \
2nokwnfqf95v1zys9hnouvs 1b 2zblt4zn35bkm0fa991at98n6rppwcz44senyahr7x 2txks8hk5e4cid8evn2r5tbayj9t1ybbusiyu3bfhgw 1k -1cko3g14pc95996iieww \
4ykex171rpwv3bsh9jkv 13 1vrxvhjys63e7pteulavtbddzx7agayb0z6mk 7zaed7wh22z0txrxvyiuo3f03on7aybx6nfu9 1c \
1mwnm0oz2re5nvfgej3g3wiitjg3ct9az23tbzq9ywg3sfiyzwacrgg 64cxdjfdsoq7839sp44jod7o9bmp5bodw29cyh7c7twl8fy9i1vfvlu9 1l 67vj2vqf57rwxat0y0mt7r9vbqp6t4bnlekg \
151hhbexakzuz4tpeun9ivcffydlm4wk63cjr 23 -2ure0024hhwyztc9h9yrb4cdzqstmemy369ds @9,1 1d \
-624qm42kbqq057uv7e50r4a1fck0kb91cdt76fb4p33x3b36h7v1innb8uv7i2jowsz5 3cjd4vzjf94temc0pojrhrmd77arjdo0pha4ki1f8lcpzwww9nm6ipy91nz3wehrjxfw 1m \
p84zmncb0aog7cvrezaajqop96pq76igaxqfgx1g6esiy49y 13ac9esnjfan4n4bfc0hvc7ikeu56nywmqu1rhsqf6bok600z 24 1lkswi135l2wvegxhaoof5449zutjgd9kls0853x5vjwvkvkw 0 \
1n lnwqs15yoto1cl6wjsx0l2c2bu4tx2f8lyjts8gz8m2376swq785g2ohedpq8yalkzr26zq0ugvgscb3pag3jnlb2hmt6uiynh4hs \
1oicf1du90t9f1xqugmx1ojn2f88f01o3s8jthgl25vpykpfiemy737uu0ym4w07sux29p5i1o3ffurv2qt03rsyy004pzuipkrab1 1w \
-17vg7ogtxrm4n0li7hewyr8wn3ye5l6v5d0ma7gxziwqxe1prmbintb3it4jqjwkslwe6ya5y1kdxuydgqojt9eo36ge5yjiq08qgw 0 25 \
-dnj5nciswll5eh2m79uvm05l270e8pavl56j98xf4ilh3vwlp08cj42w7vws07y7oa70fbmq408yn0j7dyeelvnbbz6hafvo9a8 0 1x \
-t0us6d28zwjls1x8dclpnyrvkvzlywfui0cajl1qs8aeq3llrdc9nm6fel9aeqvwn594hg2osqh0kkziu9fw5f90ngvogj6mngtgdcdbp9yb5 \
xam7huyvzfpmp91pk0u7s3rizh5pka980ns46m6558egyu85354hx09p4chyhnw70ncpoc1d7zgo97sz89u5xdecrid3339aux5aldfhd1p4r 26 \
z6oa83nvqbnbn80hzdz08k21fhhteijrl1awyzoz2ygtesvg9h8enir06vht2dx1w04h92996udjh58rxx73dghs41yuj7b77fn57ikt66kq4 0 27 \
-qj86el618n8qv351urghktg4f06b860fxfes8ctvqbxewf660woz2plipom00hlx31lagcrplxbx2rys43o6fdxla63tz1gm018efsbjtx6g720suopg \
19qy163bx884blnrzyr5ve3ri43atqpmlg4ucy92climv8jkjucm5upnejym5lq73i5d6m3l7l31a4o2he0f8aa5b5hrjtzw7mlwt8b3x8gx8gw8z94wb aief05 @2d,1 8uggga2xu87 \
12moextb2o5j4 @18,1 rvergt4sauzatj1oyvi8 @y,1 ymhn7puhaovwquc9sqqceenzwbeq0pm05y1a8 @u,1 2a8ggwu6vqlqgcte96kb1rb8dd15d55fv0wtysxsgv5bik83k0 @q,1 \
10ax1rvrlwbc0vuc3dlwxyzk9pymdv6zwtd05gfcgtfinw3p6ox8vr89i5pgppzlm0kduk6riyua5bv24jme73v8xhotbxmnx25awhs @j,1 \
36xie458ajeyc8aqnyfj6muopi901pgpdjq4pz6c2osko88x31x2f45s1dkpmv37tyfbyt4glbb2tmqkslkcwf6ficbxh6athctmhk1kp47b4rdvk @f,1 \
3ih9iyu32lruxzu1c3fzm229vte4hkd5nc2wy6ttx10bb76zo67owlk4z2miox9s9e4u5dy8uvc7sos2yag19hp1zcl2po6hhtwp11cv47fo4ahobhilqbsw0 \
27o7h1rbak4nbttctzq0pqzgqiqdk5mbhtze0cxkurfs2w52vkq9syd0zazp6sc7snk0qesz9h4m5cb65bxcyvvfortkfdbtg30cakifjormpzs9i32z01fdonzj \
4tscxnrnlohgzlyzabq8xuczi30sxt0gjnyh7ejrwbat2a9ylji2tmvg2458yu72fqn4cc7s774dsjn3ysxzdjsu8b812kl5udikij4fim3wt0horbf2gf1fw81ngge8 @1an,4 -doo735 @2v,1 \
-4mwuf @qn,1 3m5vb @39,1 und3h @2fj,5 -br28un @b3,2 0 43n35 ntc74 aljot3 @31q,5 @dw,2 @31q,4 @dw,e pqs6jyiotl3u83d hdps2b2oikol7nk @dw,4 @31q,8 1b @1az,3 \
@c,2 2p 0 2g 0 @265,2 2 gnjp5 @30n,2 @3o9,3 q6eit 0 2 k48ij @1uu,2 @cw,2 7 1 0 4 55q7 @1b5,2 174i59 @28,2 659xv 0 1 e02ih 0 1 9nr6x @dz,2 jbich @1vl,2 \
2angjn 0 1 2anhxh @6e,4 3 @dt,d @2fg,8 2 @zx,2 2r88t7 @zo,2 h @c,2 @19z,3 @31w,q 11 @3pi,l 5 @3or,2 g 0 1 oo9jg 0 1 ehco64 @u,2 1g 0 @30e,4 a @u,3 @3pi,8 \
@3pf,6 @ch,w b @bb,7 @bq,5 @gz,3 @h8,3 41 0 1 gjdgqv 0 @2s3,16 5tmzph @6e,1 -28opdh @6d,1 -ckecz @97,1 ppeot @6,1 8a247 @6,1 5ipl ilsnk -1brbl @3mo,3 \
-1qtzsv rvuvx6 i -fuehnyv jd4g616 r 4k9lobeth8b eet802lul9c j 17xobly7 lqidfuij s -35m4ocrdyzs5 4hrkwtro94868 t 1932edhzuo7o8znrqry9 2e39i8tdfqwp98xbkxkw \
12 -hcvklyzrhsdy7t egk2bvkzlol5nrw 1k -2iet2z0nk3fvqur 0 13 -1b0e35itgnj1jrql7cl97k0y54x474 4kx9tatxs1wsyy70b4q1ne63gmpbsmz 1l \
1fou22yklrs0re0zoqb0npfvoxvo800 0 23 -4p387d7rsa8zap6ydxahl49rdw5ccn4 dqrtfwhtc5qewul0xe64y6iadw3zdwx 1d -q9efh99asn60lo7wbziwwax8dxy7gwh4ts8 \
2ddst6e342lgdt8e1pjlbfxh7klnp7gz9v1p 1m -5rnzgsty8qr4th010gacgz2j7vqa53rvqf0 0 24 -w5p9p5ibyd0zyzecro4chyly45f9xffu68 0 1n \
-x2euegns8beaegfi56gwt5wa0izgaqq7xvpaso0 23uxsrcavu38l5ke5zciov6cn62fst2k6qfa1pipz 1w -x7j5xb0rc8s0s8cq9pp748kd6899vs2xf1v19wat 0 25 \
-xdm3hyo1fdm8yrvzxp76xhm8r75zzgbk7leo6cfq 0 1x -1j108c7zthb43pgqpp0lqhr8yvzxceiraxx5zfjhrylra3pwau3 1vas5hj6w3e1iq31ar8r417srs5xzi9b1vwbvk31t6hyohivi5k \
26 87efpxw8fa4sb65fjkhw0oxu4pl1428zfo0glstn7368xoiqi0 8euioowd0f96u9dnuele05h3h0qqxs5vqhjhg0dq5b8u26uxrp 27 \
-2lnvbhq982hb33uxfx88as820mi9d7rzvig74m2xdl4kkdjjrpkbhjwj00 54gcepwac4fshdqw2eh03mrbu27kl5an2boe56aaqcda4nmg6jbr8g7d9d dxxfyl @1v,1 4ci2orpb pmby84mudslc \
3m50kyw8wf5aexz 8o1rc7n9s95jk3k @y,1 35jz7zhj8veev1l560p2xokmifyew9vk @x,1 23rjmtcqmevlli97seq8v7sx1g0e44l509vy8 @q,1 \
13831bw18j8n5ua42llh799pxoqyl0l03zqr52wt8g @g,1 i0dxx2zxtwc1oczubsekfii2lu5pkvpfadtk3b48om21tpapdmo @f,1 \
e7b5tsji0klhda3hnowp6fhgndbpfclive3aesijg6wtcx51dxi5lvxjoem800 pvzhk6qj7xt2wxd4hwphv58xj41xrd4zm6e62heg5gcv96wh44uec3h8zyov0c6tz \
1me3c6xmce4vyzdxseqj6rkya0kq3hnt8ge6nmawq2orf0oqcwhmnt3tj4bsaqu171knpc @ps,4 -8onz89 @2j,1 1gqkc9 @o,1 -92b0j @by,1 5n0yy5 @yi,3 0 1 -7n8gfd @c,1 epn27 \
@a2,1 5sh4j @4,1 cbdfxn @zo,5 95kex @k,1 @ps,4 xomhd @g,1 -cxps3 evu4g -awwbkh @g,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts y812wcayxn3e6hqj k266f39gkln1q1vk 2wtc3xf2nakudswof @7,1 6wz9zr @3p,1 @zo,8 2v @1bt,5 1h 2s 20 2 \
2fnim3 @bk,4 4 14dz 4rgu8 2 4r8okz @pp,5 7qw11 @pp,5 1btdx @1mm,2 6jmct @o,2 29ksx @1bn,2 a9i1b @l,2 4yoqb @c,2 1ju4f @sm,1 7 2cmtd @3dg,2 2osih @cz,2 \
8lwux @2h,1 @1bt,e @xi,5 d 0 1 gjdgwd 0 @my,4 @31h,k 13 @31b,f @18z,6 4qa59i @c,2 72t6br @c,2 z 0 @18z,a @lm,t @1ms,7 @2i,4 @2ia,2 m @c,2 gjdgup 0 @28h,4 \
2 @c,2 @l,3 3 @2ja,5 @1f,h hlt0p evu4g -256cv3 @5m,1 qkefl @50,1 1jrpaj @4,1 8xcgr 0 4pxrp 0 -5mi71 0 q 9 qkefl ly9l6w i -2be4gicr 3dyd9q9s r \
12u8fiddxi37 2ire1mtb4i68 10 9mwvt5txkr 51is39mm90cg 19 7i54rn42wct9gvg0r2cbenpokeub 1d3ekf830o7l3kw0gj88dycl1nwtfk j 4c04v5z18cj5n r5qd9pyusgzc s \
xa11r0lk7km9dcdd 6qjqzxlq5wilnla8 11 -11y3swq2aqgha3px 2p0p768ov5t1gmww 1a -1s4l689abhlyyv48bzul5n1vsq732n0vox 3n776ip84o17rkp9ndfmvkk56l4sjvrj7k t \
1b9b1mxmhy7l69a3lq4vrbf 18j1bh6adulprxfzheg0x7i8 12 5lrnwmmxpql246gs0ekznr 20v5fiaag49cq2d2fdthvfk 1b jkd06ywir2fwv283wbm13lkidrxkfdiynqytsgr \
2tcnk3v9naafhe5q2h0d3tb8gkxju5jucdv29rts 1k -63gcpfvcwbptfk350qo eyhwd5s579l1o3sdvjp 13 vhyuf6lb80ppd469u3fsl9of2h9ddgn6hzw \
39hhj0se9tlqdwqzztkqj6dmlu4utqkg9an5 1c 2xnuhu56zl4j5ojxz119xgd0jtwkq40ehkd8s1143w373qdqzwmqw 6cs61da7oka3rrm3z4hkd06vdoatkdmq2qn8bi9b9h2nksohnxwgh 1l \
4vfaux2948a9la0gbyzjp5cfhdr89apumtc @6,1 23 -2o3jok4bftxkqtu25rdpdga5wl0lo3m1bd34 0 1d \
-sqgxn4xrulccuhsutxewxuoc5fp16oj5wvrbe1d3tthl1wrw9bndt6o5dbx6myepn5 19p990ro62o9qsdieo8ec6vp3wkb7kl6xkn4p1t9ur6jc612gyxghrut7glbl1gfn97 1m \
q4k3ob4ywpru82tzfgjqr0jn7l13kzzbeosgheknwzk5b11c 4oz5i7j2s3ymez3d9bisq719b2i7rwl44xdp0p66c0gojwflb 24 1n0c8qmf3ppbew1hbrfsbfirk48m4jt0y1z8o6l74i0ez6m0w 0 \
1n 5h7u81lpebr77r9te0doa6ovgizs7n0eprhwh99avzzy8hb2oi6fu9ge75j4gyvaoqsmrioawt89ls73mwlvj29yyromzm8xz40 \
cep6gmdv38qtqqh27v96tw1km1s2e1aylb4gwseusvnaia628hvh94ya6yjklm1s7g6ulaxrq1nmqw6m2jyx6f34rr5aas990bz 1w \
-9mzup6m62zc4rhte88byz5pmg00c4zwut76vogcd5kx0a7lywqkyymchab4b1gyfl14eyusvapa8267cwzz7zug42hkffi5djb4 0 25 \
-w1jusbvrbc5y1d81idrdmanj224mpyni27ix4lywg54it28aejwonsbzl4m6cu44bcxlfnynsx5pei8t5ukygmke3hmcvo5c 0 1x \
-25tmfq00p9e3c5dabppnc9vx7n9q0rd47cds4zfav65ay1nvbst9n24tkgeh12l7jocpkzti4t7by12xy6akcc2v9a8y80yawm3pz4746w3 \
2o4rksbgn8aa2qtqn3x5m0t3rt7tj8df8s87zfvw1vhxlnroyxw2rcw6kqz2wyj7pwton2394rdl80qmu7d8jp1rupee9o3yemfqduyz6ms 26 \
m1297dd6lp0hm91u67nfuzj3r4inpdg7lce2bzqhv7jf6z9tre91p41e7oz150w39lyo4qhxwrk442ksuq5cmdfshq8xmt8zjaudw7drk0 \
o16w72v5t2kiopfnrzaei79xyaydt3ct721zuyz0gvheexx8qh0ou81n6qrq8msxh7f5rita6ueb06npjub4x9fyoclkf0zlnlxlgqqsnp 27 \
-wm20t3yxi7gjd0phvi5ps9aprgj8kndve5h40izlnqpxga0zyr1wwm4kull3tl46vugnjsjy4bxutumcvlv9kqyueevb9u31nc0wsoiyp1atlsk5c \
1rphnx9u83yxph9bb0l1ku2mv1gv9r6kqbgwvzy9qfy2a2gc6cm2ajjiu7thbj31kerok71l6y0oott9qxyv6u789ybs30ljfr205qe4rudfrt7ot7 2qs75d @7w,1 4vzpffh2nuf a31k6j98i0ow \
@18,1 1xbctgnceyd1w4hhm0ao @11,1 1g7hs5wdm9xdm8130xbcw1yxny54yzixcd98g @u,1 3bklk6fugier5d0gxyx2f2lz3zvdie1ul1ngt7qeustfdor8jk @q,1 \
7rk0i462opaxjxlbkm9pdho6dnpjvw4bjaycaz8ecjkg73zbievsszo5mbzaub2ahnf9mvol7af3178jc9mhzcc4p1zm4m5mnaps @g,1 \
5w42u92j18gq27ave003okdlj0mmchfbc8mqbsj3s7ijkunkzccn2c9j3f8shz0hty58gst5ajh7o80fdmeawk1eapo39c2twz86vdx29axty8 @f,1 \
52lbi10gohfzihhx9ml5h8n42ge7ii5gadgimfch726k701yle702bf4523bojdeglg1jjhjtiuh4ulkja6fuchxu886o1evnlk1teox30hljhdkt4pnnk \
5scgti4zr01rohxp0zrrrp52hzn8eu99uu5rtk7ww7ykbpywe3pr0vkw98zlqd0muwyrnsyf12x9f2lni0dd5vddmpr0enfqbwhatgk0iksgx5oecrrf3hzwp \
dg0v7i60w8wj8kybowai74q39n6e650czmnhgkett0sv8ixovv40xrt5j4j79e74vvurpo15uhzm7hh260r52rnyb4xcirmecjz5t8k4vin1py60gfu0pqfh1l3i8 @b2,6 -epn27 @o,1 -ftq3 \
1uz9k 39t4j9 @b2,7 -1gqkc9 @8,1 -9m1v3 @8v,1 9y5lir @b2,5 awz8v @10u,5 58uayl @6,1 @b2,4 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk \
5amfffguvtmkerf 9m6cnv4zsomv1ts p1ho1vcaje88n fkt0cqonfib48 1izrb9ovcd1r0bx 3j2yaab8l7r1lua puok8t @3cv,7 fv @b2,3 @3xq,4 1h 2s 3c 2 ndwof @a2,1 @an,3 \
@2t9,3 1 @2nl,2 2 9j0s6l @4bg,4 6 fohn7 0 @b5,4 cmi29 @bb,2 gfwuv @f,2 8neld @6,2 4qc97 @b2,2 jfug1 @9,2 7rxvl @3xt,2 4ypl @1y0,2 2dln6x @f,2 16su1h \
@2ij,3 @3d4,d 4 @f,2 @9,5 @1u,4 1 @2uu,3 3 @ck,2 l @c,2 bbyvc3 @c,2 2lpaq7 @6,2 7 @cz,2 j @l,3 @200,2 7 @r,5 @2vu,3 @10,4 @dz,3 @1o,6 @1l,6 @3,11 9 1 \
gjdgxy 5 @f,a 89oqgz 1 3 @f,1 @3eg,5 @9,2 l @9,2 23 0 1 gjdf23 0 1 1nj 0 1 15 @f,2 e 0 1 f @i,2 @4ba,9 2 @16,5 @2xl,4 @9,2 @1r,a @i,2 @3c,15 @3,3 @3v3,5 \
@22x,3 @6,2 2r88rl @ta,2 a5 @6,2 b @td,5 @2mv,d @3,3 @2my,m @3,9 k1px0n @6k,1 -22o5nd 0 1y15ht 0 1d94sj 0 7cu1t @71,1 2ax0r 0 -1gu19 @7k,1 q 9 @c,1 \
18un4f4 i -stfyn5f 1qak44zk r 6oavtum77wmn aavm61ss3j7k 10 -b154mh55wr 55ft30we1rls 19 eqdlkitrgck8g7grsv9nqvmklt9 2i9zgddi94rpuq4brub702r6z6pz4 j \
3xackcgk90srn wkmjhphx4c9a s un6hd9is878vgctj5 5dxihafjoc66494hs 11 -1unbw3y3xj09do651 2oyr8n7ru63324k8w 1a -lm60x6bsvgcxixddfg8mv9klybl3sgyt9 \
1b7elun9zbtfzla167yvdxwjgrap01ugrk t t6e5is5r6zunnakm6mlv2v 5z868tf1ubrhym6p9lnel1c 12 1ri1cct9xqjzcwkuf9j8liv 9ypmep132jltxoz64030b28 1b \
66s0pgobhqnx7rcvki3humfpq5wxrj62dnh40e9 ltuc3g0fsovbos8rowo4mx52ofpl9v9um6ibql4 1k -15boi7amabbio2clk94 2idhlsb93ry6v1qkpkl 13 \
2ddezc102ewtvfngflea7kgy7l4pcwkdher 7itfgljk9jv765hwljk8gyulz55ft9ntibj 1c 2uu4de2vk8y361x4m92d8q2rg3lqw51dvu516vxb7dnejoi1sj00 \
end9liaaqplghgrqp9j7b46ksenkt2ikymcnwqnp2u91xhyb5ua7 1l",
  "2d0yeiw1j6n0fm3cg5rojvzqc6wz3n3ixa8 1gnq086sxuv2e72hc6sxnary9u022ovmqk8p 23 -sdhh8duyp2iph4gv2jqo9xp59eibt1hpfk0 0 1d \
-2j8evkmaouzdew3n4rovoiy9damiyiyubkdgxw0p1q0j3w40c6odg9pzspvnslyki0 33y6b4bo0zn03zq5pw26kxcgkktt4b7kz4y8rn3jbtbi1ke2d830opmdlehesurqrb 1m \
86dz2hn4h3zhkr02dtsekp5a7yrwzqvvftr430v7kpz5uvgg 1lhllpihq7qzkkutfiv608jkrcjzlpheskcwsr6i0mv2mjspz 24 v9ikzi71xik9k6hlpvv9aejrnp2cu8yk5f38xiqx45b80lc0 0 \
1n 3gr8iphid0uebaskw0ogcicmte97xhoz09w5w2twb3ir9qmnjbcoictcmaijc57z1lexpyr1kjx5aazuoo3giu1ei17buosg00 \
9h8zy2w5v9sv731ug4xsrn9fc665pjs5rhsxu8a4imfcsaa6bn62wiq4sb3wi5sslgz3og3x4sgnloqdgagjan2bu0zzjujxrj 1w \
-6swk5yxilymlvpi3plwzyqtfa69c8im386ggn5hhy1auqfzvyj83i2m7p5p6m2ormonxjn20ee1u2waoz56w5z5ebjx1y2lgcg 0 25 \
-ise8x9tbheis5x5mfwglw7ckoijvx79ch1dwrb56ax0xenouyx16n55c5awj2ux8jfmkw6470xwfxar1cal2rqq3mo7gzr4 0 1x \
-ip5brcetpaars2qmdgbvp2wogkby4ijkm4393y5028no5ellw1x9qbol3kyww27u1iz2wtbui9uek0zneu3g6j1mt4fs3mi0n8yyvwm7sw \
lr60ndeclooifynhty67662ptx8h4skvdx8q8rrf13zjr7f06edr5mcn08bepm4fxcis8c7ilqlsqvpbydy08748zj9gafl7nr6hr7byi1 26 \
lfxi8y0k1cb4wrtcoyzxmcsz60hy6mvww9f1grgpdyahe4ufca04dfairtnh2upjw6g7602owtrwvyp8nj52v9z3tumvz78e6006qq17uo 0 27 \
-xlcgbg3ax7lbusg11v85x057myw09iotl28ifl4havkr38r9bx7kaw0nkqwt5ed3zh2e57jbjjcx1docrdi3gnvy50f4uku3ihwz8uhpvw537qhvk \
1nlem75yjdiyzxf5x69awwa5on8i3poldgm9dubcbeku11wcghhcu0omhv4fsabzs4tqy06m8w2vl881h1n4xhbx9coeg5r8pg0f5xqyd20g4fzuy3 a3alp 7fx28 ngagwwravxb 157igo774e4u8 \
@18,1 ks6umpcv8sagxqrc54w @11,1 8rfijebhwqflhiu83b7lcmit9z641bm3cr9c @u,1 umia7afw9e1fsehe8d6zzzae8jqujxjdv7p8hl5y1ekjw5jwg @q,1 \
4r74qfdafk1zprirz58p1g69lxgo00y22me7ngnamtivz8m9o2a7is93fh2qljv4gw6neizgc4i1toah4l0oqq462bdfnvnlr7k @j,1 \
702at30k4w1edgz5m2rd0cs778x7h9zr2noraubr3srjchi6lwynr5vejbnhyfoesc9wc9r4gaybx66etto2yhfw87t4jvjbuu56jk1kxgioe8 @f,1 \
4la4xkogi2uljhhtvkkgx7ihqrzw035b5lj0nlshgu71u0nhv3pf2dsmb57kvsyv8ywmxnmraf9femgnhl4v0pcz14seovakdpwjgcngbpmdraxhiyuqkg \
ddi62nbv3o0jggbkkpznqjcmyegki1rzjmk9thm93n9d8h7am1ewudlc3pr0hibixl0nr4tp14a0sjrs82drhpa34cgv6mvplfdc53qrholb8kyk2zu0p7cv \
u6nhrwueg2w3u7dxgk8uau25sn5okb9g649ylw0p1gt31lo9g65gjajcdyqwwtxd2tzzycj4nt2k83vopj5ftm69oezhqrpju48z1m54u5eq238vwp3eyt3ewk5c @120,4 -dmhhdz @37,1 -2kbfjr \
0 styz @aa,1 gd79l @ar,1 @120,4 -2wcsi9 @8,1 -2hza9 @dk,1 c9h8n @a,1 52d8oh @4cs,5 @f2,2 @120,4 @f2,e 1eehdrputpywu2l ym8gsbas2gopds @f2,4 @120,6 @2xf,4 \
@227,4 1 2 @38e,5 g5fldr 0 @2xl,4 8bxl 9awbs 2 1bsirh @ce,2 39lb @4q9,5 3ixe1 @c8,2 16vo1f 0 1 1ab0p @cw,2 6y96r @cq,2 nevcn @c,2 nev79 0 b 2bp1i7 0 1 \
2bos1x @6h,5 39l9 @4q9,d @1pv,4 @9,3 5 0 1 1k 0 1 gjdgve 0 @2u0,l 17 @8q,a @2x3,5 @2ch,3 @4m0,3 45 @6,2 44ud6m @45e,5 d @o,3 @f,2 @13i,q @3,3 h @9,7 @b8,3 \
@x,2 b2h0qb @x,2 5gwg67 0 @1i,4 5 @i,5 @1f,e 2g5uyh @4z,1 -gejut 0 -1n54xx @4x,1 p9f0z @52,1 43zcj @4,1 1hzqz 0 -x4zj @at,1 k 9 @c,1 t50ol4 i -fd633bbj \
hzjj6d4w r dv447kqukj 17deajni9ds j 4zie945it 2rtuwsmwgw s -2tqe4ovtzw25 4n5voe4ogcj8g t 19m5frvwts7q323pvy3aj 268j7i6tu7a8azol2c3yo 12 -1rbrwttjkkfjbg1s \
2x4k0f0oimooepool 1k -6474qfk42vfda328 z1io50867k84wk87 13 4z2s79pwbgh6ocsaotojk2ifiv0wim0w ezfuyyb5inhfbx0tq84cc8jd140o3p5oh 1l \
3unzxs4aj3w3hrmay7uoyy6iiglmudedc 0 23 -50x1f5yy40lqtqpzsqwb29z60rznn6txc 0 1d -1gtxu4vlxumqxa6y7za1o220p0lotkeu1qu9ah \
3rqw3mhg1psd9gklskt8fd1iiz7f70vy4o83bv 1m -e7ews8qt0chz5mztbfqsrd4k9d6hmb8b0l9mo 0 24 4i95vyst9sao8zkhv8jotoez4lc2gbi6oto8w 0 1n \
-1fin5urf5fx0bq0ufzgfxlljzyg666b3mshzq6adc 39dpnkotnpzms4bjgm184q9iatuga56gn8lqxdazbt 1w -1gfas6z4wjejjk5vipjingjhbgwwsyg1aty39dfqg4i \
364bxx44u29n5c77x5f6wlj8sj0ltv1a6ld56fxoch7 25 -1h4sk93dwm0h9jbl3t8z368e3dk7o4146vub4axpz8b 0 1x -9vy3ofdmgb46x30xk4w48fvvks6677s55k7otl0y0bch0hzpm4pd \
clcmo1zrk424yn7qyllttaz9rgi4ndmzw6je33mxwfr1sqqrmlqy 26 66a9jz0phziwxepnqn3qbxjxrzrrc92mgdnjsys4v57hd7s4a2o0 \
6aobc0zvs212hblvhaswwnhmvq92bothy39p1jtgy7viwdddtavh 27 -3ejjp02gyczxylyv251n3zjd55393n3659ed2nqo0w37rvpdeqsonh8tqhk \
7ahx6ntv69puy730jzoeund4v7za0u7exycf7d5hdqomlsvs17n7exw2nmd 3n4l2n @7h,1 4hq1u36v qrtpmcqdsi68 @18,1 72s768j5qkvcvjhts @14,1 \
2jq9obr530ri07wz9slk95omzze8ybiolc @x,1 6vtczf2jzlv8iia5h63c9ahb7z100jol7u9sem8 mtnzl0trm1xfgu8s8a8kx3uk3sx5z098io88hl4van \
ch01trhhd2hn6y1zss5h8ukemzhzus88gen53xod1q8 @g,1 cdwhp9obswdbv4u3ezaln3wvve82y8e1p7gz2ku43huevyu8fvx8g \
5gvfvzvedpae7nb9ezrb4ziunezgimnk7grbeiv41b0gycnu0wqek7f1zprr fi40vexw9nxo28jstlgpu51zrh0qmnz1bm30jqtrvq8zrg580tshsn7ejytbki68 \
29un64erw0lk2mw1cjdp1rpd1h79k7iyjsaff0cvzkmuhpv1rs2vfpf260pf6njtz 4zhna8bf3718fj8th4jvuky7ckxwpmpwoia7zfkcigl4gl4s5oquiyyx5v8dr9ly6jd6o @pd,4 -fke95d \
@2h,1 -1 0 -1vq229 0 6nuxft @203,5 -dfy1fv @c,1 2x0a0n 0 o4ldf @2z,1 1pl11p @1q7,3 @a5,2 3nn9wn @pd,3 @aj,2 8ylkif @6,1 -1lyrvn @e,1 -2ecqtv @1k,1 @10f,8 \
9rvhpo51ile8v3wsp @4,1 @10f,2 ectbjb @1rd,3 kx m8"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0552Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0552Rows : Rows :=
  SourceModel.build half0552Geometry HalfCapacityData.lines
def half0552 : Input :=
  mkInput 184 0 .bound
    (428879523828120851159617276131115133955803995227947 / 2083333329166666643750000025000000000000000000000000)
    half0552Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0553Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0553Rows : Rows :=
  SourceModel.build half0553Geometry HalfCapacityData.lines
def half0553 : Input :=
  mkInput 184 1 .bound
    (34840356290306310798275283838725312418397567114790428927508345081600242769863 /
      226887002721438683267800523622219441951991737743360500000000000000000000000000)
    half0553Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0554Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0554Rows : Rows :=
  SourceModel.build half0554Geometry HalfCapacityData.lines
def half0554 : Input :=
  mkInput 184 2 .bound
    (42851065388738486270921556107115353212115977943312429833140005488639381031081 /
      272264403265726419921360628346663330342390085292032600000000000000000000000000)
    half0554Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0555Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0555Rows : Rows :=
  SourceModel.build half0555Geometry HalfCapacityData.lines
def half0555 : Input :=
  mkInput 185 0 .bound
    (23718850570918672332017412973293157347795549 / 124999999375000000750000000000000000000000000)
    half0555Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0556Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0556Rows : Rows :=
  SourceModel.build half0556Geometry HalfCapacityData.lines
def half0556 : Input :=
  mkInput 185 1 .bound
    (52509539833789330489445669689433959596808356883074857736204508209341641552277932702841 /
      360481058911140920467619073134781567880686930340812987337195000000000000000000000000000)
    half0556Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0557Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0557Rows : Rows :=
  SourceModel.build half0557Geometry HalfCapacityData.lines
def half0557 : Input :=
  mkInput 185 2 .bound
    (2508532341144148678088568100712379109199577669332924199334850883169602677409 /
      16897549720947479217861940633017431704800162208303164062500000000000000000000)
    half0557Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0558Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0558Rows : Rows :=
  SourceModel.build half0558Geometry HalfCapacityData.lines
def half0558 : Input :=
  mkInput 186 0 .bound
    (670957006048939306570848410380102022450717 / 3333333310000000040000000000000000000000000)
    half0558Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0559Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0559Rows : Rows :=
  SourceModel.build half0559Geometry HalfCapacityData.lines
def half0559 : Input :=
  mkInput 186 1 .bound
    (236203052939033913647340689706084384366862746883389450111271298055773665582957 /
      1441924238528412150275755101359345130467867967727927000000000000000000000000000)
    half0559Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0560Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0560Rows : Rows :=
  SourceModel.build half0560Geometry HalfCapacityData.lines
def half0560 : Input :=
  mkInput 186 2 .bound
    (890832929405823899281588777370620123341381776414862887665926530966224913651 /
      5407215899888761506680570617063435369400610063314025000000000000000000000000)
    half0560Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0561Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0561Rows : Rows :=
  SourceModel.build half0561Geometry HalfCapacityData.lines
def half0561 : Input :=
  mkInput 187 0 .bound
    (2336826913431508289489585942166644318087363 / 12499999925000000100000000000000000000000000)
    half0561Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0562Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0562Rows : Rows :=
  SourceModel.build half0562Geometry HalfCapacityData.lines
def half0562 : Input :=
  mkInput 187 1 .bound
    (12834880382634009840393981065625063876553287243124794590493259454972176083 /
      71203229453765531344742231560522597595371173803750000000000000000000000000)
    half0562Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0563Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0563Rows : Rows :=
  SourceModel.build half0563Geometry HalfCapacityData.lines
def half0563 : Input :=
  mkInput 187 2 .bound
    (6300640841499517532508449829225412792556716144014368468824360869442985563 / 35601615047297300029998367621863261068650765239250000000000000000000000000)
    half0563Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0564Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0564Rows : Rows :=
  SourceModel.build half0564Geometry HalfCapacityData.lines
def half0564 : Input :=
  mkInput 188 0 .bound
    (252786169186871361127286643980677125915974929862971 / 1302083324218750018229166656250000000000000000000000)
    half0564Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0565Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0565Rows : Rows :=
  SourceModel.build half0565Geometry HalfCapacityData.lines
def half0565 : Input :=
  mkInput 188 1 .bound
    (9699335742560542303082227850260684765747347869008486531104575110186292833373073 /
      55793037582944183266631407335391746093341650726214317000000000000000000000000000)
    half0565Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0566Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0566Rows : Rows :=
  SourceModel.build half0566Geometry HalfCapacityData.lines
def half0566 : Input :=
  mkInput 188 2 .bound
    (3871726160789842983034692452846325515938337783217391329775139566529 / 22702245382674413203332139734129313761788514648437500000000000000000)
    half0566Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0567Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0567Rows : Rows :=
  SourceModel.build half0567Geometry HalfCapacityData.lines
def half0567 : Input :=
  mkInput 189 0 .bound
    (979882403644063074837394008640826278939317 / 5208333296875000062500000000000000000000000)
    half0567Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0552, half0552Geometry⟩,
  ⟨half0553, half0553Geometry⟩,
  ⟨half0554, half0554Geometry⟩,
  ⟨half0555, half0555Geometry⟩,
  ⟨half0556, half0556Geometry⟩,
  ⟨half0557, half0557Geometry⟩,
  ⟨half0558, half0558Geometry⟩,
  ⟨half0559, half0559Geometry⟩,
  ⟨half0560, half0560Geometry⟩,
  ⟨half0561, half0561Geometry⟩,
  ⟨half0562, half0562Geometry⟩,
  ⟨half0563, half0563Geometry⟩,
  ⟨half0564, half0564Geometry⟩,
  ⟨half0565, half0565Geometry⟩,
  ⟨half0566, half0566Geometry⟩,
  ⟨half0567, half0567Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0552_accepted : GramData.Row.Accepts ⟨half0552, half0552Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0552_check : half0552.check = true := half0552_accepted.1
theorem half0552_source_check : SourceModel.check half0552Geometry HalfCapacityData.lines half0552Rows = true := half0552_accepted.2.1
theorem half0552_box_check : SourceModel.checkBox half0552Geometry half0552 = true := half0552_accepted.2.2.1
theorem half0552_geometry_check : SourceModel.checkGeometry half0552Geometry = true := half0552_accepted.2.2.2.1
theorem half0552_role_check : RoleBinding.checkInput PartitionData.boxes half0552 = true := half0552_accepted.2.2.2.2
theorem half0552_source_rows : half0552Rows = SourceModel.build half0552Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0552_source_check

private theorem half0553_accepted : GramData.Row.Accepts ⟨half0553, half0553Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0553_check : half0553.check = true := half0553_accepted.1
theorem half0553_source_check : SourceModel.check half0553Geometry HalfCapacityData.lines half0553Rows = true := half0553_accepted.2.1
theorem half0553_box_check : SourceModel.checkBox half0553Geometry half0553 = true := half0553_accepted.2.2.1
theorem half0553_geometry_check : SourceModel.checkGeometry half0553Geometry = true := half0553_accepted.2.2.2.1
theorem half0553_role_check : RoleBinding.checkInput PartitionData.boxes half0553 = true := half0553_accepted.2.2.2.2
theorem half0553_source_rows : half0553Rows = SourceModel.build half0553Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0553_source_check

private theorem half0554_accepted : GramData.Row.Accepts ⟨half0554, half0554Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0554_check : half0554.check = true := half0554_accepted.1
theorem half0554_source_check : SourceModel.check half0554Geometry HalfCapacityData.lines half0554Rows = true := half0554_accepted.2.1
theorem half0554_box_check : SourceModel.checkBox half0554Geometry half0554 = true := half0554_accepted.2.2.1
theorem half0554_geometry_check : SourceModel.checkGeometry half0554Geometry = true := half0554_accepted.2.2.2.1
theorem half0554_role_check : RoleBinding.checkInput PartitionData.boxes half0554 = true := half0554_accepted.2.2.2.2
theorem half0554_source_rows : half0554Rows = SourceModel.build half0554Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0554_source_check

private theorem half0555_accepted : GramData.Row.Accepts ⟨half0555, half0555Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0555_check : half0555.check = true := half0555_accepted.1
theorem half0555_source_check : SourceModel.check half0555Geometry HalfCapacityData.lines half0555Rows = true := half0555_accepted.2.1
theorem half0555_box_check : SourceModel.checkBox half0555Geometry half0555 = true := half0555_accepted.2.2.1
theorem half0555_geometry_check : SourceModel.checkGeometry half0555Geometry = true := half0555_accepted.2.2.2.1
theorem half0555_role_check : RoleBinding.checkInput PartitionData.boxes half0555 = true := half0555_accepted.2.2.2.2
theorem half0555_source_rows : half0555Rows = SourceModel.build half0555Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0555_source_check

private theorem half0556_accepted : GramData.Row.Accepts ⟨half0556, half0556Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0556_check : half0556.check = true := half0556_accepted.1
theorem half0556_source_check : SourceModel.check half0556Geometry HalfCapacityData.lines half0556Rows = true := half0556_accepted.2.1
theorem half0556_box_check : SourceModel.checkBox half0556Geometry half0556 = true := half0556_accepted.2.2.1
theorem half0556_geometry_check : SourceModel.checkGeometry half0556Geometry = true := half0556_accepted.2.2.2.1
theorem half0556_role_check : RoleBinding.checkInput PartitionData.boxes half0556 = true := half0556_accepted.2.2.2.2
theorem half0556_source_rows : half0556Rows = SourceModel.build half0556Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0556_source_check

private theorem half0557_accepted : GramData.Row.Accepts ⟨half0557, half0557Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0557_check : half0557.check = true := half0557_accepted.1
theorem half0557_source_check : SourceModel.check half0557Geometry HalfCapacityData.lines half0557Rows = true := half0557_accepted.2.1
theorem half0557_box_check : SourceModel.checkBox half0557Geometry half0557 = true := half0557_accepted.2.2.1
theorem half0557_geometry_check : SourceModel.checkGeometry half0557Geometry = true := half0557_accepted.2.2.2.1
theorem half0557_role_check : RoleBinding.checkInput PartitionData.boxes half0557 = true := half0557_accepted.2.2.2.2
theorem half0557_source_rows : half0557Rows = SourceModel.build half0557Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0557_source_check

private theorem half0558_accepted : GramData.Row.Accepts ⟨half0558, half0558Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0558_check : half0558.check = true := half0558_accepted.1
theorem half0558_source_check : SourceModel.check half0558Geometry HalfCapacityData.lines half0558Rows = true := half0558_accepted.2.1
theorem half0558_box_check : SourceModel.checkBox half0558Geometry half0558 = true := half0558_accepted.2.2.1
theorem half0558_geometry_check : SourceModel.checkGeometry half0558Geometry = true := half0558_accepted.2.2.2.1
theorem half0558_role_check : RoleBinding.checkInput PartitionData.boxes half0558 = true := half0558_accepted.2.2.2.2
theorem half0558_source_rows : half0558Rows = SourceModel.build half0558Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0558_source_check

private theorem half0559_accepted : GramData.Row.Accepts ⟨half0559, half0559Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0559_check : half0559.check = true := half0559_accepted.1
theorem half0559_source_check : SourceModel.check half0559Geometry HalfCapacityData.lines half0559Rows = true := half0559_accepted.2.1
theorem half0559_box_check : SourceModel.checkBox half0559Geometry half0559 = true := half0559_accepted.2.2.1
theorem half0559_geometry_check : SourceModel.checkGeometry half0559Geometry = true := half0559_accepted.2.2.2.1
theorem half0559_role_check : RoleBinding.checkInput PartitionData.boxes half0559 = true := half0559_accepted.2.2.2.2
theorem half0559_source_rows : half0559Rows = SourceModel.build half0559Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0559_source_check

private theorem half0560_accepted : GramData.Row.Accepts ⟨half0560, half0560Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0560_check : half0560.check = true := half0560_accepted.1
theorem half0560_source_check : SourceModel.check half0560Geometry HalfCapacityData.lines half0560Rows = true := half0560_accepted.2.1
theorem half0560_box_check : SourceModel.checkBox half0560Geometry half0560 = true := half0560_accepted.2.2.1
theorem half0560_geometry_check : SourceModel.checkGeometry half0560Geometry = true := half0560_accepted.2.2.2.1
theorem half0560_role_check : RoleBinding.checkInput PartitionData.boxes half0560 = true := half0560_accepted.2.2.2.2
theorem half0560_source_rows : half0560Rows = SourceModel.build half0560Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0560_source_check

private theorem half0561_accepted : GramData.Row.Accepts ⟨half0561, half0561Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0561_check : half0561.check = true := half0561_accepted.1
theorem half0561_source_check : SourceModel.check half0561Geometry HalfCapacityData.lines half0561Rows = true := half0561_accepted.2.1
theorem half0561_box_check : SourceModel.checkBox half0561Geometry half0561 = true := half0561_accepted.2.2.1
theorem half0561_geometry_check : SourceModel.checkGeometry half0561Geometry = true := half0561_accepted.2.2.2.1
theorem half0561_role_check : RoleBinding.checkInput PartitionData.boxes half0561 = true := half0561_accepted.2.2.2.2
theorem half0561_source_rows : half0561Rows = SourceModel.build half0561Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0561_source_check

private theorem half0562_accepted : GramData.Row.Accepts ⟨half0562, half0562Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0562_check : half0562.check = true := half0562_accepted.1
theorem half0562_source_check : SourceModel.check half0562Geometry HalfCapacityData.lines half0562Rows = true := half0562_accepted.2.1
theorem half0562_box_check : SourceModel.checkBox half0562Geometry half0562 = true := half0562_accepted.2.2.1
theorem half0562_geometry_check : SourceModel.checkGeometry half0562Geometry = true := half0562_accepted.2.2.2.1
theorem half0562_role_check : RoleBinding.checkInput PartitionData.boxes half0562 = true := half0562_accepted.2.2.2.2
theorem half0562_source_rows : half0562Rows = SourceModel.build half0562Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0562_source_check

private theorem half0563_accepted : GramData.Row.Accepts ⟨half0563, half0563Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0563_check : half0563.check = true := half0563_accepted.1
theorem half0563_source_check : SourceModel.check half0563Geometry HalfCapacityData.lines half0563Rows = true := half0563_accepted.2.1
theorem half0563_box_check : SourceModel.checkBox half0563Geometry half0563 = true := half0563_accepted.2.2.1
theorem half0563_geometry_check : SourceModel.checkGeometry half0563Geometry = true := half0563_accepted.2.2.2.1
theorem half0563_role_check : RoleBinding.checkInput PartitionData.boxes half0563 = true := half0563_accepted.2.2.2.2
theorem half0563_source_rows : half0563Rows = SourceModel.build half0563Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0563_source_check

private theorem half0564_accepted : GramData.Row.Accepts ⟨half0564, half0564Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0564_check : half0564.check = true := half0564_accepted.1
theorem half0564_source_check : SourceModel.check half0564Geometry HalfCapacityData.lines half0564Rows = true := half0564_accepted.2.1
theorem half0564_box_check : SourceModel.checkBox half0564Geometry half0564 = true := half0564_accepted.2.2.1
theorem half0564_geometry_check : SourceModel.checkGeometry half0564Geometry = true := half0564_accepted.2.2.2.1
theorem half0564_role_check : RoleBinding.checkInput PartitionData.boxes half0564 = true := half0564_accepted.2.2.2.2
theorem half0564_source_rows : half0564Rows = SourceModel.build half0564Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0564_source_check

private theorem half0565_accepted : GramData.Row.Accepts ⟨half0565, half0565Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0565_check : half0565.check = true := half0565_accepted.1
theorem half0565_source_check : SourceModel.check half0565Geometry HalfCapacityData.lines half0565Rows = true := half0565_accepted.2.1
theorem half0565_box_check : SourceModel.checkBox half0565Geometry half0565 = true := half0565_accepted.2.2.1
theorem half0565_geometry_check : SourceModel.checkGeometry half0565Geometry = true := half0565_accepted.2.2.2.1
theorem half0565_role_check : RoleBinding.checkInput PartitionData.boxes half0565 = true := half0565_accepted.2.2.2.2
theorem half0565_source_rows : half0565Rows = SourceModel.build half0565Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0565_source_check

private theorem half0566_accepted : GramData.Row.Accepts ⟨half0566, half0566Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0566_check : half0566.check = true := half0566_accepted.1
theorem half0566_source_check : SourceModel.check half0566Geometry HalfCapacityData.lines half0566Rows = true := half0566_accepted.2.1
theorem half0566_box_check : SourceModel.checkBox half0566Geometry half0566 = true := half0566_accepted.2.2.1
theorem half0566_geometry_check : SourceModel.checkGeometry half0566Geometry = true := half0566_accepted.2.2.2.1
theorem half0566_role_check : RoleBinding.checkInput PartitionData.boxes half0566 = true := half0566_accepted.2.2.2.2
theorem half0566_source_rows : half0566Rows = SourceModel.build half0566Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0566_source_check

private theorem half0567_accepted : GramData.Row.Accepts ⟨half0567, half0567Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0567_check : half0567.check = true := half0567_accepted.1
theorem half0567_source_check : SourceModel.check half0567Geometry HalfCapacityData.lines half0567Rows = true := half0567_accepted.2.1
theorem half0567_box_check : SourceModel.checkBox half0567Geometry half0567 = true := half0567_accepted.2.2.1
theorem half0567_geometry_check : SourceModel.checkGeometry half0567Geometry = true := half0567_accepted.2.2.2.1
theorem half0567_role_check : RoleBinding.checkInput PartitionData.boxes half0567 = true := half0567_accepted.2.2.2.2
theorem half0567_source_rows : half0567Rows = SourceModel.build half0567Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0567_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0552_check, half0553_check, half0554_check, half0555_check, half0556_check, half0557_check, half0558_check, half0559_check, half0560_check,
    half0561_check, half0562_check, half0563_check, half0564_check, half0565_check, half0566_check, half0567_check]

end DiskCovering.N19.Hexagon.GramData.Block033
