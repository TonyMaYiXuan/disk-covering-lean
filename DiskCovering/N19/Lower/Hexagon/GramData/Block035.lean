module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block035
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6393, String.intercalate " " [
  "g 97 b4 3 5 1h 2s 5v 5k fv m8 e p 1m 2 3hb4xp 89oqgw 1 1 5yc1s 3 1 gjdgxs 3 cw8yf evu4g 1 e0byx @c,1 6 t83j 22f6m8 @f,3 4 gioz tro8w 1 10h8gz @i,1 1 \
z53t 1njchs 1 ckutf @u,2 1i7ygl @9,2 r3yn7 @6,1 7 cflq5 @6,1 4 28vtzx 0 1 28vr9t 0 2 e0bxj @c,1 2 @x,2 1 1 0 @3,6 6 1 gjdgxm @9,4 3 0 1 f 0 1 2d1x9n \
2d1x9y 1 11 @f,2 4 89oqgt 1 2 @u,7 1 @u,6 @3,5 y 1 gjdgxo @9,5 5ighn8 1 7 @9,2 n 0 1 1932b 44ud8f 1 43la5p 0 1 b @l,3 @9,2 1 89oqgu @r,5 @x,6 @3,a o @o,3 \
44ud8a @u,2 7 @u,a 5d3lnn @3h,1 -bz0h3 3b2ozk 3qzln tro8w bhfkf 44ud8g 8lqyn @3y,1 -7v6p @4,1 -em2rj @c,1 q 9 11hw0e cz31b7 i -20t1y8rx 405tqkds r \
7gi6frcwqun aq8hxcrpbi8 10 -1zjjcd4ftr 1hn6hmruilj4 19 5hgk5bzr0fejoo5l3yfg9oplunnh8ycb9 7fw3fljrfcm0903ygzdi3xi80zlpvhiebk j gs4dqptt1jcf 77md1ijntcz4 s \
aj8vp31r6pv5v4tv 2olv42151u8plrwg 11 -2kssktn8t90oz865 df1bka5p977k0vi8 1a -7wxuz4evf2vm3qf1ppeh3aedr4p5ndsywts13r deg25hd4ddi60r6vpat19hqk4dbpdr7rq43668 \
t -ff9novxsshsnaiad7jcqr 1th5onoyz295bb8y26ilv7s 12 -3aofzxdj30o5evwyxjudfd 93dsfaguvb9qkk8qawl1c2w 1b gzqv8oj94cq1od4v2gncdk472bz7xoyvgmuil2gqpqsfr \
19ewwaq0imkf9v60mnbmhucb00e9dj42d3x1oildtnxb8g 1k -1lzvycgjh2i7cui07b4 3hopij1v9jfr059xlcn 13 257k4up7s82tdt02tdohnsljr2nmbiwzvb \
lxg5tvaquiesgnykjjoj5673umnnsosgt6 1c 1j8gk26ks2ge3fhpl0ic75ogm6ovajktk9cagoa0wdkxegk1qxyi2f9 6kjmgqnlcda4grzfdypyi7qnthmcv36h1pr0crzwjhr9pacwwdysxeb 1l \
-1hulcqk79ibqiy91v200vbv4pksri4lc qbc6zucw7tajr75hg97u67fq7ydzr85cz 23 -17krt0524yr7u4munn9uxqgfhy90o1shds 26y0kzj2onfvn9lggcrniimb6nv5z9og2x 1d \
-jlryj34wvrc4auprq971ntn3k92sbfyetrmpx2eszr5npst90h0bim2jppoygsynq73 t1m8bkg7xvuk9ljb0fqydeiliknb8icoxrsg351zrzi5g5julw3vcu6c6bw41j63jfg 1m \
-6rnm11n990o0tdpt1whonduflkbx7jt207addaa3dyb3 bmrbopkrczl3fz08axblsn6nkpfl38p5fjnwm65461wba 24 28agmf3cs8njzkxqxgxvzmxzk7tr4zvyc796sokr6j1bk \
5tdnucsdohsjpzi45gnswblbscpsjmckprtyb32k30y5n 1n 2biksn9ex5se4jo0721rsvjkn1df90dk1ef9iwbiylarr5806g9e3lgl3o6rl20t1uuaqeodcv0pkyy90rj19m0icfdctwm7ijyen4lc \
5z93k94dk7hahgvmy297bxaa8b1k1x397a6tb108f7enlvavpxrmwntn4khy7svef3teeaxyfmgbqzpv8vtxkrag8pup45swn49fm71j 1w \
-4bya56su3jax1thdn0wungbzik228xsxucgs1xzyohykv5nz1u64qh8k9h6dhplooartjo9vsi0zkasrzacsfkkol1yrqwescgwnesqo 0 25 \
-3b4bmj39zz3dcrwfpxalg0n8ofvb9ngrakpjearmzyl6d4rgwi89vxf69lx1w3hihq8v1iwm782d5ecwyvmanvgn7y2kueyisirk0 0 1x \
-2auw0aihxfe18hr71n4ptb00ngt8ikzszjetys33ns14qddd87no7800xesi9hhwykutm4aealv55h66659unb7zqwr144g8z78e3muz6l6xmk69s \
2yo95xfu79thip7db1rowlguxzzgv9nas4qhwldfnk4heflfzkj36ik8432os6y8v7oxe4rsr4pa1bubhltk1hzkhpzgtj1tfl5ika0nbb0c958g7 26 \
2fae7v7mfie88g6tjzkzphmztpe961ntf6ptzptwdo98m70gd01mrqosmiigjgn9dgbxqsj5vxva5tu86eta1nmxca7t2gyyoh8gvbdu5jdhj0yzk 0 27 \
-3tyjxp3oy69c018are4f449ae8aay7jfvdcadryx9eskodcgfh9cd8yp8sjpis4uajoiyzz9ff9zi9ikgaw7fqxnrh4rqmalgwix0916165c72gr0hylcwlc \
7smn0j527rk1aybmedoluna9f18h3t3gf95v9txkuo8w8rpsvtzjxzoicecsdan8re6yx35ufl8exi5yh1k2v5didcljlb24p1fja74fw05koz3oe15l8h8d @24,1 @2d,1 38tv2hcg47n \
2zacz9jp1728 ofsylpd2us2910xj5gh 5420n43g1crsfwzqlqm8 @y,1 8mwv2fganon5vdh2duilxjdbqq4at4a874 @r,1 4ipadb9yb7uw0rlbnwq3j4tnqk7xzq90wfwqs97mi33jeo @q,1 \
2uikpde91irv5rmdykt4q5qz5qrdc67es9mkry0rm8njtzrs7ia9inojcrnwgvoa8pp5ghg2bfqh06a8fc05vzg5lmmxyh9y9ecb8nf28 @j,1 \
2sy75nkht5h0hxe03xa44uqpv8842f6kadlnfvl8j8d868vvlandgv8f1xydrazf4x6hjlzsi9qu874kwkyieadgxtzts7ngsl31ud2xlhk04u5qhzy0w @f,1 \
miggc3ucnevgin5l1xb3i9g0gamqtvb6m9rjlb8qk40jx9bfkz0xfrst2vog2hc3m899lyqgsd5k8mmtq86ij1kjqfr78lbzcjcdhbzo05dten47phh7pmlzf6yo \
ilq5do03hfom2r04e0z9pgwy7ejn4ftn7ajiopd5moxwf00wvtv5531d48w2vjhn9rfopwpgru80klxxmve6eouxrzzpai4mhzn8f2wta2ilxohkel3z1lhbg5yfhr \
18f2c5kwe8956mo2yc10emho5u8ta93nar7eyg1prfc6nu2v0qoopvnwioixbygr7qkkzzp5efta6t6rcgcmg4g8u6ba328ktwexbr756302aupygw5hqxu5e3tnqgbjpfk 97 b4 0 1 -5spl0j \
@2v,1 -1kbdt 5yc1s -46o1r @7d,1 3zpg19 @s,1 5v 5k 0 1 -98502r @6,1 -gqfnh @3b,1 3lzafr @4,1 dtq78v 0 2cjd 3fgg 9 p 0 1 ycp uv4 6zkp dpts 41d04z @u,1 \
-b0can evu4g -ycsvx @8j,1 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 \
1d2e8480fpfe7lad3 tr0njvho911qflkw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg s3evrl @16,3 fv m8 3 5 3 0 b p 97 b4 97 0 1 2 1w 2 8mr195 @8z,2 @9h,3 8ilyh @8q,2 \
18l2cx 0 1 bamzp @c,1 7 @c,3 y4nz @i,2 hz9b 7fx28 1 2gef1 @9q,2 53v75 0 1 4z1wt @5v,1 1 ov9t3 @f,1 b 2a7nrj 0 1 gfxg9 @9,1 2 bamwx @9,1 @9q,e @6t,3 @72,2 \
5 @6,2 v 0 1 5ighmn @8q,3 @7e,3 @8e,6 @8b,a 19 1 gjdgxp @8k,a 2 @az,5 5 0 1 a 0 1 r 0 1 bg2qp0 0 1 53aq5q 0 1 l 0 1 b 0 1 6 0 1 4 @u,5 2 @3,5 @a2,e @3,6 \
a @33,9 7 @30,2 gjdgw7 @6,3 @33,j 43935t @4h,1 -14c1u1 @51,1 -8gt9 3pyj4 10dgjn @6,1 z4gv 0 3z0f 0 -3mldj @7h,1 k 9 -e40r 4s3k7 i -3swusvyb 3xn86cqo r \
2d4izht9fx7 8s8t046hkhs j 4h57pkj 1nzfmpls s -4j906rov6td 677g218d1s74 t 246025xkjcr875b2q0el 4v5i0mcw02klrbnmk1k4 12 -6oucmk9mm1wdhxc q5emelms0f344egt \
1k -7lynnqhmgb6xqadc 0 13 1qdcbp3x3kmak2q8dvi2mi1mqlprsd1c gnon5ia7hi1zqi2rnt5plxvbgdhwdvi4h 1l 1zvfc2gj8u0cik9ezpzc0mcj3ne6cqo \
chi48jj8yoth6rnzzuve1wv1xznxjgh 23 -61bplf5gp4dr2wf918s4pslqtk53mfcow @6,1 1d -fsizxjmp8npcitsaqwjqlkc99oc049dyurd7j \
xr4ojwkvxf3axx8rhi6tpbae15m7inwmevq75 1m -142oibsg2bc4sosljpkrnfytok33xpjpjlwqo 6r0xpkwz6om9dzg5hwfrjgnoemq1i4s4hdjn1 24 \
dn7wt3mnnkju5r5p40ao8llfe4syt1jz4x6o 0 1n -1rbjjue6t0h0yc3xfn6zvkwjhrv6ybcp0n9752w3k 6l59mq2qoa1oh7bf15qbgcf3jqbymz6phg9kvu4b1f 1w \
-9ksbpm0d0rx7g37kkvy75o7t5z3ft6wa6j7z064nxe jrfsw6880u51fly93h6yd19an6zvwxk4gcsqnicx49 25 -37xwlmk6fe9qmw69ma6qm1c7f38362llreg5p1m8jb @6,1 1x \
-513hi65lbmzgacoexatg2mzc5suyb2kjydlqw4whsybybqm2p5p4 6a8jfy46bt3vjt2xd8qqzy49ocb23l34ophzpzpufrgpdf4nkanf 26 \
23ipq3msbdut7ow5l7eu48fljo3ehznlqkaphvgh140vxfpqspvk 23euhbde3xpailoz4ewwzzdf843op711k8hzwnwm595kgh1jurjt 27 \
-7ug66ymird384v4arbuohgzc25yn15q7gm9tdwl4cdekas2d5p5jetr0bc6 hq6zz178zdbgu2wpkrp19s30zuwjo7khspefdv44m35caikqf83mvwiiw0v ecaol 117lb4 dhvf0d 2727911me4g \
@18,1 35efgng04j8zb905c @y,1 2j9r04yer4661p4ezqmzoh9q8psi5suznk @u,1 1j3jc57ampwq7g70o9dvsxc03qrfdbtec9v1r0g @n,1 \
fi81281yz2i6f7xbiu025wfbkztsjr3x9sz7zmio54w @g,1 5k6wmh70bqpsk1q8zv9n6hr9itjxd4tub056bkuhzz9bz4ycibg1s @f,1 \
1bqueank97c7sg2c4i5lwmhqll786p29rc0eezesfs5nxmfv83f5a73as2e33u2o 1q8irsnrapwml457s1uw2wxf4155id1t0k192naurgbkl2llqg1b6dih0opzcggbynd \
3qop9tegnlsns90oejultbz0v0l65a8ual4par3bmmvjn7e097ss6oyhgz5l8fmwseih0qo 3 5 0 1 -doo735 @2j,1 -1 0 -1vq229 0 1vcrb 4rgu8 @ak,4 @a8,2 19ca5z @2r,1 2ua6xn \
@33,1 amzx1l 0 9 p 9 0 1ax6wp @a,1 @ae,2 2cjd 0 3cd0b7 @83,1 -bbopaz @k,1 -2rn3mf @i,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf \
l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 2l3oaf0vpxkjtfzwp 16i9gt9q5d58gz30g 494szcu1gd207yxy 5nyd7j8tbbfl51y5 6msheb @i,1 @9y,4 @a8,4 1 2 \
@a,4 e p 23 2 bungvp @a8,4 6 2kngg9 @9q,2 cmh1 tro8w 6 74mb @kg,4 4 hend @6,2 1gmh5p @l,2 22inl @1w,1 1 jdgf ilsnk 1 uyfov @9,2 6yqx 3pyj4 7 4pd0r @k1,2 \
29a2i1 0 1 29a5wl 0 2 73n gqte @ab,c 4 @78,6 1 2r88tm 1 4w3uyt @78,2 1v1w0b @c,3 1dm4et @ip,o 12 1 gjdgxq @c,8 89oqgv 1 3 @c,2 2 @6,2 9 @6,2 t 0 1 h9 0 1 \
89oq6c @c,2 19 @c,2 7 @6,2 7 @6,2 5 @ae,5 @10,3 @16,4 @1f,9 @3,g e 1 gjdgxn @9,4 3 @3,3 3b2ozj 1 gjdgvx @c,2 5 @6,2 6 @6,2 @bz,6 @19,h 1id9s9 @6s,1 \
-23pci1 @5a,1 pgbh @ic,1 7vrjr @6,1 yqgb @6,1 1k4r 0 -ycd3 @92,1 q 9 3j9ld 9t4ffa i -57z68qpj 61z6eri8 r eqp0gz84wo9 14k02x3c8v0g 10 2rkvj11tj \
ka01gjo4fi8 19 3egrhy3ba7qqa8mxn3ncn4fdndkbw9 8n2nf9y4ki2qarg99ihtf2ev24ba8sg j rjzt1thgehaz 6pn5f056mkps s 1op1g3aposi8981tr chl5kt2ek7gq46bk 11 \
-m3yi2h8ebqljo3z 0 1a -8eaexziijxivlwo5675ua5r8x6o1xe44kz9 9kuhslvdhe76en71lkltuhihucm1cxqx7nk t 7kzqdg7o05p3asdsohi9 7685whvzjf29rik13wy8xs 12 \
2vd4oocbr7jc4del3z9een 1h76js0o8l0puf2mk81e0aio 1b 1lcit14ti40zkvec70ykkb1wqg6v762y7ybh0pagzr 8i1idijgktbxuemf6va6905wppm2eztxw2rls2oziw 1k \
-7kjytipq2e2crhqkm4g hvcqu65u7km20t8dhrl 13 uy2ng94rq3zsqdwof6fbox7zflhucy239 1a43wcbq4sm8fp8kr0lsyem9cy996clphp5 1c \
bjhbbl6tlj4so7bhg907ctc8zo2be8hidkrosdf0a4hz4d1s7ty00 zdcomnxbabezfgqgi84ed6ejp0u0aiqfs1l5uf5w5k7op95uezl15 1l 11pyhfndo8w0grxz4rhcy32dznky1d4ao @6,1 23 \
-vc6uegbcuijujp9lrercfvjp7ysndreeio 0 1d -2u2zw1lp4awpctru2k41r2fwp9bmfijlqe10ebw9b4ri7nvmj0091igi7zbgutnn0l \
3zyqtwolt6g7bn5eul4ywrc85mqm7e0grw0irwgbazu3fulne4brhgmzufvclz58dy 1m xa8xrzm15nvyivvyxdarlivgonjk5y8y29h9beun2jtwfg \
rmrl4en1bnwzvwt2pkgq9ism787p0ktpxfauj4af7uw9j4b 24 a783vlz2yddoio7zkstdkm9bdgskjnn6eg3ch4sdc9c6o00 0 1n \
24fxtw4o2wkw0osf48i5y67dwrjczjogm2v11v4ks7aqlg5jy4dm8j2j5y62t8djltays7rd9a8wrxjf758xjrzuakwx873z8o7i8 \
4f062cw6uztsumzf2p00ugr2d99wy0i19su3o49s3dxwwf6jro9eufgl65fft0bb3nmh6uw76znxtim4x9sjy0z9uheio2l8sdtht 1w \
-3oxuuotpl0nnfp2swxkrqidbz5qsfkivoqg9dtlto2qobmz7x7u4bbe5o82x0rzghyqqi4l4w7w84po9f5de6j6twvwjikn7gjoqo 0 25 \
-6y396tgju3iacogw8ebp7hw0dveg1idq6z3jzhhzniy0bti7bcbx6nkqnbcvqq9vn7vcz6071mdpsxuwfn2k7gz6r97szicni8 0 1x \
-1kvmpuz28du4jjnhiykwkclas9vn21bg7iwwl0s6vpdthvkfg0z85hed66yidagk55xzekss73a9qjfrsrgqnji9ngx8lwyc0s0axvf0nrj00 \
21bvctfup4zcv6euycvc6bgx5iii0v9j3fqca7mgaii0lz76e3v7kld6pwl8aruphdva2vw79fwwx3ckwmjfr2bckccnqpg1dhr9ra5o1q247 26 \
1s4xpeu3q391d1qnmffuqlmgxy530kko84gbfhbox1p51r4ytmt9av4sxqiz7gc2e3aivnx852xvosnopjdo0ypkqejs9yn7nwfmzmrnaophc 0 27 \
-2eik0psr5659nd40t10vxvu75oa6orcqexwluwv907c7wfz5ipzws2cccbppyo2hd3o21bdaaiktopr9cxigg74jeb0su5f0w7w6s5ms12g6cmpk1beo \
5fzuhmar1ric968ts71cy5wmy5ijn6kmxa0ij9x2ewbno2ohwx9lji6r3x23qqajoge1qzozyye3wq708uq55sk2hzc4cmf0t9vh4zswlzoxb5joveez 4wk7pn @8b,1 1idb49xke2v \
4i80bodczg1s @18,1 2dnlajy2rh5wvym4ak1s 3ucbp0z6edupb3pq91tev7us2urrj1t4h3f xn1gsilas31py9qjgiu3aqrhmsmq4mu0em8 @u,1 \
5fsrcpnx9dffn4zbiwsyb631979frtn8gn8zkqt9xd6z65p1c @q,1 \
3jo21yed1xoj0eddr70i504lysqtb8jh5h589vvh0xubzxr14c4eilbdqpidb96nfmu3qztmbufbynznge1usfmvxv734gutgpt3i8 @j,1 \
xk1jqrfgic22lks77aq7d8gdp91muu5g4q90f3ja9dy997o163ffyf0e8kf8g6fr1j78s2h0huqfos6rhtskz98ttaebrsvkaqx1l4y8a5lc7rpc @f,1 \
fh4i2vusfrjm4pqct53jglm9umyrtt4npi25u1xmgmepy8k1f56j1nhy5wtfv48op06m4jmvosc0a64a6zsomhi99oro38z5065peh1sb78j1h73yiqj46bk \
8vzui5cp971i6fk7vlccmiwu3nxw8x1t5hvjvvhzr2nx3xn0b9yl5kvvi9g26h112ws1v9nl4prq4z0alngpvs1x0bnelx2tyimqsapfj2d89f79glkhnzu2jtd \
kojiawnb25mua67q5y1l56m0vtxa6v7qy3qxoo5sserqxuivsn17rm6xmmf94kq4wxkpbu9ovrh0dptdjw5qmlt1fx0vgx7n3vwmmw5ylgzq7u18xp5mr0pm7melgjk @bb,6 -19ca5z @8t,1 \
-o03sx @kp,1 1zld8n @s,1 @bb,6 1 0 2iasp ilsnk irb9r9 @6,1 @bb,4 0 1 @bb,4 b039oz @c,1 @bb,1 0 @bb,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 mo49xpre66q4clt av2m1fx6blxd9a8 9k3gry4x423jqh5 @7,1 u0zmed @i,1 @bb,bf 18d 18g kx m8 h 14 5v 5k 5v 0 b \
p 2r 2 crd3r @16b,5 gdo55 @wu,2 1thcbh @bk,4 7 1 0 4 7prh3 @9,2 1ywh5 @16k,2 1o7mh @bh,2 2irx1 @be,2 3bn0l @wu,2 45jtf @6,1 b 1315pj @c,2 14gv 8kn4 4 \
@b5,b a @9z,f 5 0 1 5 @9,2 17 @9,2 gl @6,2 gjdfw3 @6,2 1b 0 1 h 0 1 4 @c,2 5 @c,2 @9z,a @a2,s a 1 gjdgxr f @i,c @x3,7 5ighn9 @6,4 a @r,1 1 8 @9,2 d 0 1 \
d4zpu5 @9,2 3edqvm 0 1 3d @i,3 @f,3 @l,3 0 @3c,4 4 @13,6 @f,2 @yi,q 8 @10l,9 @x,3 5 0 1 c 0 1 1p 0 1 gjdgr4 0 1 2z 0 1 j 0 @20,7 @10c,t @3,3 kefbd @7b,1 \
-94ca1 @8a,1 -e9lxb @4,1 11gd2z @7w,1 gra8f 0 c3rl9 0 -1l0ix @zf,3 @c,1 27u0c9 i -pvhklr 13f9i1s r 1iqi5g5udjpz 42p7g3bpdz40 j 1k3uhltr e6fmd2u8 s \
-e8hyn7iun3yb 5v1h9dliw7abk t 72oi7e22glzzw69h8pn cmd9oed3kagb0fogd6o 12 -2g02nfhsz50a9s a6bhin9m9itod5 1k -8ma0hivysmuu4g uiygjxsuskh13f 13 \
-hgvs4z5bk4f3jo4fvmv48obch3jjeo a3b8tex99f9oe6j9l3e5or090r37g21 1l 1z4bq66cacacvte0u5hb8aohzjo31ts 0 23 -43v3u15b42ik1qbyah35g84hl1883k0 0 1d \
-25v6soizppep4y98vh528qo8cexa3jwff1n3 937bs5z5wm1dj97doe7ai8ail8ml47opwtrj 1m -16e4pa46t6as8ioyxwv7o0wp83ij5rui0tc0 0 24 \
-1l9zk2h2ak173cl8vyhthjzupj8enb34e80 1aqreb50udfmi6ghdrqr7qwcxw385qt8uejd 1n -9332w975fex1rcgj4hwqr38a1qr5nu6w6id7x400 \
6mk86w4pz9fn11x1qdhp5gs9g0x4qornrh3iz8ogz 1w -2jo88k8a5lfs3wnlit26hq4y1vnbox9g1xhvtd8q4 0 25 -2nu438kvdli4qpyjtujd5dmoe59ftcay4jktj220r 0 1x \
-bcp8haooa1dzoogygeep7mxz83ejf4sjgbn922o3z0fn3wwf7tg b29mn3vdq6tq70bcg0aevyxj5k7u7z980wsi8o1sjaiu9pmmkr1 26 \
c0pp3o2mdjz9wrnk18fqxv3nyt8o90fbam32rmmnwyjd6a0hzpc 0 27 -a65y82lwnexzukmwgbh7s1uo72dk9u2eysa550zh7ctnhj5lg38vpmuho \
gp181zxvst8py2mdg2nehaye2k4ncnku1a05argjna6kxc0hsrg4mh84d fysv9 @9q,1 36uij55 ic5fieyo8w0 @15,1 78jlr4scnr7upkw @14,1 2yjn6ehpvp7ruhd5ulws58k2bcjjfzeo \
@x,1 4mwisq82yjfz0atpz9opdexg4at8kywmprshs @q,1 46bcjc1ecy5iyhbibztjrlc17m7m2xqd4w7yafwtts @j,1 1echbr3d4hqwljwswe6fu63anl360cnbr4c2ooxjn0acnlwn8rqps \
@f,1 11ctlbrrz8bgp7sab7mn7lyfkqsr7e1l23ligfqqmb6vku1j9ia489wxdxr01s 1ipzgfu8ka4dah2g0gkz5bemreikl6kkmxagg83z69g45mnqe2gr7zfxwtpe01g2x \
3iudhcirbhgkf9ai9sjcoidi4rkpoajyn2708muass5p6ayvmwq3oj4cvachvx4p8a9ds @b7,2 0 1 -g80e8h @2j,1 2v5bhl @9z,1 54fyz @4,2 0 @19n,4 -1dxjet @y,1 3ykvxx @c,1 \
1ldnoh 0 4ybe7v 0 1inwp 1ivb4 c5i9 dpts 0 @19n,3 ycp 0 1et869 @37,1 -8k2d9p @i,1 -dudorv @u,1 -10i6kj4o9kx 2dqj8tkhzlt 25ks2v876kg 0 7l4u2dzj9m2sep2j \
9uheqzv689icy54w mrei75ylsu8d837l 1d8f1qzbv5bjsqpog 1ol97ix7l2uotdgh1 13dxmzzgox21fskjk p3tpqgc79dak1jw7 ucjc9jy52gb5msa4 39wkc1 @3z,1 @cj,4 @ct,4 e p \
@a,4 n 14 2d 1 @1jd,2 1 8p3rm9 @c5,2 @bt,4 @1jm,2 163y0r 0 2 36xa89 @o7,4 7 @5b,4 @f,2 n060p 0 1 lfrtz @f,2 dbql7 @x,2 jqz3p @6,2 11h9x7 @6,2 11h94v 0 7 \
js8en @9,1 4 o19ln @19,2 rosn 4rgu8 @d5,c 4 @bn,3 3 0 @cb,4 m 0 1 gjdgu1 @c,2 13 0 1 6 @de,3 @7t,5 @dk,3 @mp,w p @eq,6 @dz,3 h 0 1 4wevnf 0 1 5thalx @c,2 \
e @9q,5 @i,3 @p7,3 @1u,z @3,3 m @ry,6 3 @rv,2 8l2kfv @9,2 2nfmtf @6,2 3 @s7,2 @1md,3 @s1,4 @c,2 @1m4,n @3,6 2fvlpf @om,1 -14urvb @61,1 31i7mr 0 h0irp \
@5w,1 4mwnr @8u,1 36nrz 0 -2p6v7 @a,1 o 9 @c,1 2bgdfeg i -4eq5r14h 55gdu83k r 2o2cxe6z55cr j63f1zl9vny8 19 74f6ldd8dsybdvkxbwfo4dhjli8ce9 \
b8oqgi2h5c1y88fw0xz1gzjwswiae4g j n5f71ncoup1mb f926qny5k5168 s n2eegfmzzsxnhx4ir bcmchlw4h9o2eblds 1a -eb1y24x0v63ft05ecu7y119s8beyfg8ljvr \
wdqn01mmgvym273hmup227bhcox1gueucxs t 1pby2srr0kttl1jih0s413r du3p3487qevaz4umvazy6jk 12 -3my3s3lenaa2d7lkeio 9ancgdsa5ofzeokrbuh 1b \
9zqj11256e8rb214bvfb9788k24oka84e7e2t34w73 ka8v96smx8ga6um4n36z3meiz2ksbi3wrwhpw5vgls 1k -a3apph8aarvqsuxi3r4 rvy1d5cuh1by81q9zjf 13 \
-ctk53fdoru013ptyq3pcts6jo4tbnvauccg oyhviclifg1gy2oeqnyu7mo2gtbo6tyfcfv 1c 24kx80tsgyiy3mj8ggis7wmx7f6wt48i326c822xqmt55qfspv7r00 \
2xdo2kfzsi9nggkqqp4lpnu879osatfjzs738hubdqbook3xw6vbt7 1l 2l7px15bglli2ohatv5kvusvszejbft0qo0 @6,1 23 -jpet5czct9xta7eg31wn4ajpyjtwlidxon4 0 1d \
2ukc1uemtr4ghi0wg2cgq1pm2owt0jsphrorgxouf6ewflcgz0yw9fyq9ku6kaj ajbafuzr5kvofquvcpqaloqlftdtuph1zpf1gj2u6o7u52tp8f3641x4agugi0w 1m \
-17vpm68fo7dxvdjvotsa59dmfsmii8th1seikx6o 61a86nj6c8kxc7es5lq0cf31qnosnh49um44azc5 24 -1se4isg1v5z9qqfnn1f098rtrtyk4urxrd4zqh34 0 1n \
1bf3vqe4sugymlvnqv85q4l67j80esp0ccl7im41q2g5ztsl2g97jh08g2dnfqxhplmyuwug9yay8snobzvhg8wcu80 \
3wjz0d7qmhqhttsilvs0zse6wr6qxil6756044h93xhpdjgjmf71liy3r323c77igdpgsjpo5z0qqd4jwsn2hndgwyj 1w \
-s1225jkqtv3o2u3a4b98x52oqi7v79gn5x8lb3biw1tvp6bhnhcs0rbcgiqjnekeh42o0dottx2qiunw7jens00fdse8 \
18cuwr64xhji0jvgzem1fall8i4vnys6jf5p7auw0hni5au2yxqn15k9gmpqrxlwco3qbsbynjuvfpj4q7le3aik16g9v 25 \
-ctkrtm2cbvy5shfjqoerwthujds2zoffun1wvljwjwgh8ak2xzek2f2lafyijcwnrgrojy7e13f4aabgrodmyypkw 0 1x \
-1lligfu1as94w5qxd8erw53f2x02ntuuarj4yje66rfwskhpx0on5lkdx2d6vosi0sbis6607wtl0i2vxa8kckf0ctvqzegbe96 \
1yfr7berni9bj5plk14fdc0gyq4wgg6s2o2e1gp16fss16r3buv8mo8ovleq8o3ca9byjc25lug6kmow9ousercan8pmeoyomp5 26 \
2a4shxw8m885h2cc8ikazu6q721tt1wbl65ar8tx49j65ylvc4m0wsbr9g35h3inufuf1v0l6ein8wpbyu868c7o7e37pz9j40 \
3290bgaldbd0tzjpwx28elxluvimmm7hc03qo7ckmllkedp6ry878vok5mjx8vg6pg673nklapqw78wpgqdr90j8u48st9c0zj 27 \
-z5pfnhwiuu6mz02wdiolfcul9waqfa7v69cu4b2v2wqq2uy3aytucnmrzte3r76hdpb4lvk57968800sgjcf38dequq7t4emt0r7ukxw1ds \
1qo6lr0q8tsmxh132zs6t2lxljplaivbfn5b6devsi27dcrpb8rq7avz5xs267ytjawkiud5vtdm6itoafu3g8jjrwc9g46lccfu1moy3xv7 afjofb @29,1 1deyg2vii0gb fc2qfzo7wj5s @18,1 \
3w4p7yptxiyx49pcvfgg @11,1 84032lvhkjnawhtqob9dxhkwjzh6qfjj0mbk @u,1 1flfpdgdr5sfbnkzni8ch6nfe95fvaq3rfj1fkmgw @n,1 \
bqhtbquaqomfdm6zfvl88mlk8yfqdjprh5rste09qe0r98yyfj7wyyxl47ji7qwy40nh49ejojtn27zro8akqtjd9zx8g @j,1 \
2gzlw9wseln0bcqf7xxfje3x47d4hmedbqkph7084x8lzs2uis3ubrfegximnboursg24dedhgdo1m3hq9xo3j6d9e1gu9iw7fvj56o @f,1 \
4ovxadb1ehfo45bg8zo7x5x85b29hfjp6iex73yt2ra647vvh2tv5s46qx2vj7lvfrocainfcih5lsxpkzee1ysfa11sn9pr8yo8evnb6saasrgg \
1afy4emwa4i2emi344erolvhnhk3n9a9m4biql2mojflr2bbmoa9k37iya3bqily67wtz1lifxqo0hqse4omlbah65pjwx67wuxnmj16rl149afu9jd \
3b1cte6nf6v7nh54085jvayeugqfk0h4qndjg3phn09yv705kkbtzom909lbqiboxehw26ahocddj07i4imnvlxz25k9g5n2a71suxuzrrtmhtujc121wqo @bz,6",
  "-3ykvxx @8w,1 -198eu7 @4,2 @bz,7 -2v5bhl @c,1 cvowr @mi,1 dv2mj @b5,1 @bz,a 2ozs5x @q,1 @bz,4 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb \
8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg 14224yuew5o20haf xzdowe22byizqbk 8yteys382copkef ws0qnhxv8lgsll8 n7ojgn @1lm,3 5v 0 kx m8 @1o,2 @bz,8 1l \
2 1uk3f9 @os,5 e8o 8dep 2 9s03hb @os,8 9wx 8dep 1 5r26r @l,2 3d0v9 @bb,2 3t3u7 @oy,2 zfc9l @l,2 zfcpf 0 7 13a6al 0 4 2c0r4h 0 1 160bnh @bw,2 @bq,d @k1,2 \
2 0 @1jp,4 8y3gen 0 1 7la0i7 0 @1k1,4 4 @bn,5 @7k,e @1v9,5 @95,5 5soa7 0 1 g1zg25 @c,2 5 @1jm,9 @8z,d w @6,4 @l,2 @9w,3 89oqfn @6,2 5 @123,2 @a5,4 @a2,6 \
@10,a f6vp9 bwo3k -8wtsz @3y,1 5qal6t 0 y7lth @3q,1 4wqm9 @4d,1 rfvdr @8,1 -12bff @6,1 o 9 @c,1 1av5kdy i -2a0lfvi9 3m6jgmqg r 8efmi10w81kx lj2gasbdhr0g \
19 e9fl19tfyhczbnzilnfw455pwgx4lr cmimcy97kc5ungpa7mloylbr2x20qgw j jxew8ez82leyd cjz4wd1h4eyz0 s 1cybjeods2zmqtxjzt owzdpu99xpp3ure2o 1a \
-20id2j6byv9ioiy5ieg4r7135vjtdt2ayesz 4vc4n0lxf8tk9tmmbmt9ny7sbhj4s7yfje9s t eem2sd0qnzzws9amiowwry3 40qeglheod48a55jqw7h60e8 12 -121puqi7p7h9oltm1k00 \
3djqj6pue36qlkadm6ld 1b 5f5hjupr79tvmgyhb46d7dyuasdrd8y4v2o00dyzgr9 bsdh94qyeyvmwmoyf9wgzst31p4j2h7oka16344nn28 1k -18kpfx16hptzdc01e000 @6,1 13 \
-saminxq2hlukx0hhhzfiaeiq8t5mxjnlxc 1jenuac0oxa32z34t1b2qz4fq3limz5jyv7 1c 135k7ggghy9xzb4p8f2qbdjaz9xb9q7y8lg656tezey92x8yc3ix19 \
1fzjjxcgqm81ft39l08edts1rcw23lj0nntik5zxaf0q1loj2n6ys8 1l sbl5v98xnog9stnll7x7y1kag41xj7800 7wy9gwko4r5kzvaz06q3uqcj5nn8fb2up1 23 \
-195o662mtpexqa95xbizl4fzdfh8daycqo0 @9,1 1d 6p2jswhlyvcl3chs8irw11vrhse083g28lix67d9j2vl19rkspz8elv0fdw3px \
pmfvyx5lv4futjvkeeet76juq4tzmttetbiqksvwttibvk084loqfjaih9kw3k 1m -ikgpqz3k2xnrei76o5ucn4f10c0vqxpzb23gk90 2nen5hotsjipll0od0vt4o3smlinsit6jjde3yyd 24 \
-timpbblv2h2za8pl98r7slo2bs60cgmeh39to00 0 1n 400mdw337ac0tq4ewrv1sdlddk8144a20uyqt5j7vw56cwsrxh8cx0dix9xz7kqcofz88omad0jxyds92hd2bvrxk000 \
bbw85t89nuerjy50e4bkwsnf55j8kysw2y0dhzm978c0pimpnk8p2l5h5gwxirni3haot5mmpprkptk1xnhnaeedc1ln 1w \
-7awc4yslv5rtlkmg9r8l1tfjzrvfa1cl4mirej9gw8nswvbz471izkigcrvo0llk2wwt06vomj4n5hay59ebzf4hmk1s 0 25 \
-3egtsz9a3phyovr4bqtv22vwqr6ws8wce7ebtqgnmvgur6e1tvgs8wa2y42ze68npkpil969pxxaflbtejtujp4w0 0 1x \
-6q8c740slf6ratrg1elgm032o3aw0w032b8mwzv5zxk07e8e5o9c9hgpcr2jasa89w1b3cuwmr9csjm0x72plz1jnvfvou151rmc \
88vetk8y22itykn64ai2obw7n1haml14o5k2xt3a4c4lqojyul8whjxv04c3ghqezbqoa6mul3uwz1uyp0570kkj02vei8nh5vhp 26 \
671b0ry6acyjhittr2ntvfn1hdqrh4hmojmcf6ismvcr7k131kgk6pbm2e0cknxfw55nuqq9hq8m9v89sjbbgpbtmtk0ng1m0000 0 27 \
-6dk7qgvqzwrp2q377jhy5u5238jhpavo0zg8acgqt6lea36rrpqhj25bx0tcxkpwfb7z88axygr2f3vjvqc8syfmqt2qf6mu1sa2n0311c0 \
bguib6v85dp233qpu7791eskal1c828b7a6gg9mpw7y0hxvq0e2e9zmw891g8hf1nbn29plbwx5g5wrd7j37o0hguznndna0ixsmzyz41t5 nfks6z @25,1 4iplx90j4gwr 1724wlkmqzi0w @18,1 \
g0rho7hqq0euik21se80 4m7ziv022ru98x9ef3x88xdb6asjwxgnwll 1nnorxvehldiu9jfoo67htoep5cmjs4clm9s @u,1 pgc2eov3okerrnhgaieadjn4z79ekn4j81h2vtog @q,1 \
365t5p3r25c470uofgcu4qe96a4f2dspqypn0zcaxphfhq5lpjhpghkqmwfhykw0p2ozmvg35t1h3xxwdpm2i5oxdcjr4 \
oqm8goqu67khvpxicvi80zomx4fvvr3e0go8tf9ud0dt81nwjrqpgntl0d0adh78xz80ujwjrbkqx5kw30fl1ppl08m7ipyfhmh3 \
v32yb6j8oq4w01s9oxxq6nykavyrm1275n306yojz4k1qltd7lenelf3nrb5lfej2xmkhyrzigls3n4qhaqty5pl4wdeb6blww29sc8w @f,1 \
vbqyzb9cr2zyb13xr51yzl3e7262umc1snemib7btdouasa7fln2p5s14qm02v0fu49o89nn4183ygm8whxjkvuc7o723t02kj9f62ob8sfd5hc \
yjng2nlzavxzgmu933hzh0moknulve8eza8bw2oaxxknlsbtxsieqqzmg71b8xxk3pjgfb86i98h1puatkuww5um6eawn42jzq56ljkn38h0q5h33b \
2f4mdeogytdq2dcfzawmiut179pn2wylq4fey87nt254c14j89p8kaz0scgj1x7hci3aioq4u7pr0uypgw05f242nvl1i2meq1plbuciar7x0i27imwaj9c kx m8 @9n,6 -1q5xcr @9n,7 -7cqrzb \
@a,1 -31dp2f 0 1dbdmh @c,1 1gc3pp @6,1 @9l,2 @9p,2 @9n,k 14k72g3yefkewug3 @9n,b kx 0 h 14 @9r,2 @c,2 b p 3s 0 7 @1u3,2 499ggr @kp,2 d @4v,1 4 xd7bd @9,2 \
bobdd @lv,4 @9q,4 6kra9 @9e,2 bhr8v @l,2 zzb 4rgu8 1 4v0qv @6,2 wef yakg 1 34i0x @c3,1 b 873e5 @9z,2 39yn9 ntc74 1 1 @x,1 3 @9q,b 1 1 gjdgxu 6 @c,a \
89oqgx 1 1 5ighna 1 2 @6,3 2r88tn 1 b @o,1 1 4 @6,2 d 0 1 gjdbfd @9,2 2mq @i,2 2h @6,2 g @6,2 h @6,2 b 0 1 7 0 @km,4 @13,4 @19,2 @1i,7 @26,a @bb,f @3,p \
@xx,2 b @i,g @d2,6 @yo,2 4 @yo,3 @6,2 8 @6,2 d 0 @27z,4 1b 0 1 4 g3a6r 1 7mnnpm @f,2 2ywll7 @l,2 4n @6,2 j @6,2 a 0 1 2 1u5hvr @106,4 1 @6,2 7 @19,5 5 \
@6,2 @10c,6 @2l,8 @26,7 @29,4 gjdgxy 5 @2u,a 89oqgz 1 3 @f,1 @59,4 9 0 1 a @c,2 w 0 1 1ep5 @f,2 89o10i @9,2 @sa,3 e 0 1 f @c,2 @o,3 3 @f,2 5 @9,2 2 @16,5 \
@15c,4 @9,2 @1o,7 @f,2 @63,13 @3,8 6znb25 @aq,1 -g4vgb @ad,1 -14p8bz @4,1 i4pth @an,1 1a657 @ag,1 4go95 @4,1 -5rm7h @8,1 k 9 @c,1 ij8hz2 i -a6ye63fp \
bfvgvf0g r 9rcbpe9zkdv 24mps9od3i0w j 2yndf7fat 1s5pvys4ww s -6sohdwqyjzcb bxqel1rzcclts t yv7ihynyn4w9dlswagg 1zefa5doa245w2envxcp 12 -1esjyfryq3fn1bls \
8j0crvxfexszk5a1 1k -2j1ayzt7v8fjqd4w 0 13 -qyp923236h212ef7lkas7zsbe493dhc ext6v7a8pxudzg61ls4zxk3kh7gmcneh 1l 35mzpe5ly8vnve77dbxvgfsejk0fzwu8 0 23 \
-60kityvkklbrys1blxvy2v2vnsni6lfk 0 1d -2q8yz19czo9azcs23eprbkd5rw6egd69iymc9 ati8159s14kxm5x9qm6jmkd8zd8sm42g7wepp 1m \
-6wy2b38j7qm9nrmwk0vnduznf7olj9c007wg 1jn6ag6jfl84svpbodgd381w51w435q2bewyj 24 -g0tgzly27dopn337t5xyisubv6nwbdzv9uyo @6,1 1n \
-3z98ym0e1gs3a4mdmao8i0eqcdsirewjppjon340 3ba68enfqcprmhrl8ab8ebs8u0d91d867jr9afzv5 1w -1glnno54a22xpot3opiifcitlt1a1490itod74286j \
3ojaxca1ha4mozqnl7ghbx3dtceq1ip2wdyablrulk 25 -1iskwpi1ksrex6aq4x18a5ou7xhttt5dltv8n0qyht 0 1x -6xj4uudxgzmmh6wrpkrzwh4ydvbleop2q1t7j0pfj14fx2jhlh \
6zcahn10r3qt07nn5r1gh0q68ywpmeihcew0yjzez2ud68u3nl 26 7e8xqrlnbsukbrow326duyybs5wrq0l8k4pm13bgq3i9ruo3r4 0 27 \
-a5xbmln9awqg5b5ot7euy33y43e7qpt0k6g4lx63vc2m90ljaybkdiei3 ha2so9a2rfqkimlobwgw5vgjm4z0x0vkegql9vz1navfj3dva0368ddfz 99m8zj @1r,1 2vxqtgqv h11qa5ews074 \
@18,1 1thxmhtgedcfgvd34 @14,1 4nffk46tl07oftm4n15tpxjgflege2k1s @r,1 6v2ep2rrs0dnypney9nrmekqzdwjlfrbokv0u8 @q,1 \
28irvbfn7erqr0drvzhuipnajwt3bvnzhoi1vlzm3k @j,1 u7i4y420y0dbrw6vcnz32k964k6xhldzcvojezw7e5dmrej648w @f,1 \
13ahzcx33ivufc11k09tl2t0eqmloolim5jqjg3znlvrcszolky8c8dgnm1vk0 2bwdkassbw1ld1epnpfvigaeohoa31qczqfziajvqubztexlhd6bk9x21yqtcugrd \
5gxdqyeruy4vubraekkihow5wlazp9xb6j44evaeqvqwgt65atoio891hv655npf0e6tc @fw,6 @11i,2 -bt2jl @4,2 @108,3 0 @11i,5 6w157 @t0,1 5kyn95 @fw,3 c5i9 0 cghul @k,1 \
@g0,2 @fy,2 6yosaf @6,1 -g6wz37 0 -6izo2v @g,1 @11i,8 1rs0vp9bb9an3diu9 @11i,3 6tfd8n @e3,1 @fm,4 @fw,4 e p @a,4 n 14 1c 2 r71nhh @2b5,5 fq9f7 @1eb,2 \
729atf @pj,8 ihb0v @9,2 qp4d 9awbs 1 2pb77 @1e5,2 ipszf @ft,2 zn1v3 @c,2 74mdh @9,1 7 1277j ilsnk 4 2if6x5 @9,2 1973b7 @pj,d 5 @pj,3 3 0 1 by1wnl 0 1 \
4lbk9q 0 @en,5 @6w,a 12 @ng,6 @l,3 4bior5 @nv,2 aqg7z @o4,9 @o1,a y @12x,6 gjdgvt 0 1 1j @13,5 @10o,4 @10l,7 2xmacz @5j,1 -ybdfx @2y,1 pdnf5 @36,1 1zorf1 \
@4,1 xvyan 0 mh1z9 0 -378nz 0 o 9 3iw93p 1rp851q i -1t44bfb0b 26n55scjk r 5wj91gyxz6ix t9hrmcko4268 19 77sihc1n5v2073u45vu6v7uaytukf \
9niaghhjfd0phyuy12jkznp3ou5rsg j 2583jprlh4a6ln 19xm2ulay28e68 s 4vdamdgetfk0vapv17 2dgmcm1s0es5mix7gg 1a -2blz1y80cd3fjzeg9rr9yjvmw5kyayplg6n \
5mz08f19m8087ecriv98dx7ds6938wqiyns t 5yqbpovmacwjbvj3gkyh5dc1 21pq6ksyicgurifv5cfgnqypk 12 -24v98ci2ytng25xg5on4 7x9hjrrpqsb1beufxs4b 1b \
3h02x5zh4t4a7r30d7nvevosj1y7yyu0kk923s9czs 7s47hf1qvyu2ldi6mk74f3z4e5lztwlpcsest0bswb 1k -2znt0mg1l976j3npyk8w @6,1 13 \
-27bj3xlgjr9ot5grkitqx6uttpyfhjjz5a03k 57vd8sxg1zqp0k8ewe32tz0b6jtejzfdajfc5 1c gjl1kj468j6gnow9sb8pwfl9v601bcrpdcfhv2hkdmr6il96o61f474 \
m18kf7ngfrvtf8vn6b8hka9da6m78yrt3owogqcjh9jq8qjx1on81at 1l 5kpcabf0jm5zpg7lfcwyr4ln1pnzpkm0bngu8 1vubs6g2spwn17b1dp340tn41d5m97sjst0jdt 23 \
-1kdwqe5c0b7zz7yl5xv5m3uejv6anwh4ut9w5c 0 1d 1mpjt7uwyva5cg2xvzsxfo44151uwhfb3xn2xcptmr4wf6cw7j3lhqj00d4evynh \
861j4bg9gorz2dsmtd4tetlegojnn4dj08wh2liqj338aqn842a9l4ehaa6hktfn 1m -1ma5cq1c5dd0tz54qzps3jfi3h4553sb3kws5tqf40 \
8bg0s1gq1vn5hz8pfqxzmets334ninw6ajzy7cu9zn 24 -2dl1eimvzuafanjajtu2i5ufy6nwbi8vooqeo58kqo 0 1n \
19604yzxtyq56qeft571k35mo4pfn1fxatard2r1dvehn1zixfcisozxq47p1z8wy8n9o2fe9dfxnk571ljaftvz7awpog \
3h3m30iuwwo46i5zo16njckyf07adr2mlq5vru4pu30j65wiynvqdbewgc8sujpi4dvdj2mc2ytagnhuyqwet67vt6fg4l 1w \
-rgfi1ktf2296te206uql8lkrcpoxkn9slywd5x7achcwa8e327vueqxa380uvblzaimqlryddnpshjn2qh41v6ckj6pz4 \
15p7d06aayw1e61zw0e7ug6zh02fgl0vj8pyla1km106e1yubjyksfsytg2xm6ki1gmgicvg0zlrhjtybkysxq2mlq55dj 25 \
-12sdcr75d04n0jwuyyj7t1dldzqyknifgoaba25lpw8cqxu1k5r3dlmoule02owyycpx3eics6xf84gzgvrmwv2cav4 @6,1 1x \
-1a6pg5xazxc3jikzwdfvb6i99h365msil4hw6yirkdpin918j2xpexhtmv7pwt6luaf83fnru69ss4naxceqjbb6yv82pzx1u5jm6f \
1lasrwmg9xh0l4fp71em74bmgloohz4pgnelh7w5ampe1x8aprll6hyhzptkiph73mnrclr2xlgy9md5uycjewqqb31hvuwtpci09y 26 \
levry4zljhugu9d7ca1f3wn61vvocio32gtjyrabv487v1zltobcd29rhexubgzhlca887uz5fpi4fyyhxap68rwkemxypsomhyps \
snedyb84yqiak7ulipb3k5t8auc8zkcqbpaqly2nbcp0ym5cvssl8z8zuws9cqljtbvoavjgsqh4t6kxh69pgdd5jiqxxgeuo904z 27 \
-v697pqo537skxs6tur5hrnbj2849jtbmb9hopvh4rtsobif894iqfphpw1fag8urafnyihtgqqvfmh79zr1pacdg9gbww499ealoljr49hc \
1l47n0q6dqv0nqbp9s26y1julwidlv7pn3wrmnsyj6sdwocomdi0gck54fzutnqxp3e7wbazocz6tyl4zggu7ptyb8eu6v18niflcqvo3um7 vum2iv @29,1 7fvvf6h3xmj 2ca27jq4t4hs @18,1 \
11ii7ev3njdldsekr6328 @11,1 o09untirjjixi59fuzd2jdhq1jtsecol5ej7r4 @u,1 2eb1qmi2onyqqai0b9gkkgvh35udjovkwmufbsuda0w @k,1 \
10e2ddpj4zvn6j6o97lcj0g0ynk8nhnw0cvxtf71vag99szc7je7zjgt3v6mna89bzlww0z9yi1rf1tl2zjr09ihnbjipds @g,1 \
ybl8vfrvwu5pn5pgs4ocdcllwh8nxr0hi28huh72gx8qeax4g494cw5yikjx8nfpwmbl4re7v6ap3w2vf2g8jzvibtwbr8fj4c01dqxhc @f,1 \
4cpzh8z28yk6taamkoofl4gb2x91fk6a4jzogq14xydnoqd8yzgn2cm9it103b8ejenaun2spl1ympas2c9tpejyaeyi1dg4yr6n34j3qvv9eayo \
1ppzcavnauv8wb192pjgif4gg7h97qjzveoa4ho82hvmhdntwiugktt2yijckokl2awwx92s692ymdurtzlm0berd5a8d098g6pkojwuf6sh4p0joh \
4c7yvxis4vx04a89h8hy65tmnl9u9owtojcve1zrox6omb0fint0zin2flyhocpzbvvbyc1tlp2w0evn4a4bmyzhsl0fykek42aej5j23prk6eokeoh0jk @os,8 -11aber 0 @4,1 @6,1 @8w,6 \
@yf,2 9hsen @3d,1 131rrp @82,1 @8w,4 0 1 @8w,4 1qp2e1 @g,1 @8w,1 @q,1 @8w,2 @os,8 li66k5mfeusj9cb gzoug7115z9hv5s @os,2 o4lt2x @16,3 @8w,8 @8,2 @c,2 n 14 \
1n 2 cuzco3 @8w,5 5klrx @8w,2 6dw901 0 @8w,7 hafn7 @i,2 1ck69 @1yc,2 crgpd @6,2 znewd 0 1 8sqzt @pa,2 hlilj @2tu,2 y8937 @1yi,2 2ccgvx 0 1 2cbz95 0 @yf,e \
@1v3,5 1 @1uu,2 44 @9,2 gjdgsq 0 @yf,q @1jj,5 3 0 @l1,4 559z54 0 1 be3hrd 0 @19h,7 @1w9,k u @zo,6 @2ui,3 5ighmt @18q,5 @2jj,3 @zl,h kznjib @3w,1 -2f3ql \
@41,1 6wzt1v @4,1 d8clf @6i,1 ttuk1 @4,1 ilrlf 0 -hgq9 @tu,1 o 9 @c,1 1ao00sg i -fuie90d3 st1chk3k r 2laj7l0x3xjf 5cy18vofsg74 19 \
6drwcae232hk3n4zrvpp6bgnmjeaor 6aamav459i11l120te0h4fxig7t5b0g j 1i6lf6x6qnuw13 wk9qkskq4gmn4 s 12h0gvgwiuuy4wg1gv i6bglsp4f6uzperuo 1a \
-2rigwo2q00cxygx91qfjmstm0lsh7tfzs7or 73syran122gcpor441da5wccumjkjzgdshkw t 1r5p8a5spqj0m596vbjuj9lx nfa1i7nby3y9nbldgogk8lbs 12 -3bx0i1ymkmy2uqz7ka9s \
cl8r3qxcxekhqndpcvmn 1b 1a3gv2sy70azhexl5mx86jch9ulemfwyi037ceyptt9 2qwiyk8k64h1ic9vkw12bgliucl1sg2v3rtmjwxiwl4 1k -4tj0fv6mw4l2x7gz4zk0 @6,1 13 \
-4j44krd6csnhte8jwmsabs734gtmfb4beqdc0 czvm9hr62vbgoq9a9dq8jyonv94prnaapl1t5 1c 257u180i53t87poigfsp9hkj8gk2aecn7w2qc1d8e7my4j329gf8r00 \
2vz1jckjbklkmjxhh091s2bmhoer263w8uc8kdg5v0mz1390zul4fab 1l w7mvxs4ick201wrje1kwsxeb2yqrrdo07400 @6,1 23 -atcqtczql3k52348rk9tgxu0du6hgxt15h2io 0 1d \
ovg9c8hao1l6uzd3bkqthu2lwomknon32trt7z65agugexz4b6tjcks4mt5kt5wz 43tr16ohf68zdl4d8nojdo7o2qikfp3ciencvd1f8176n6vdeqaikfbtnj0e1q2ag 1m \
-3ps03135wt3xehoi769ayhx7lybsstk6wnzd91ibk0 itfvnkl1qct9en8gnxgyml97d7209jpb0u8a3fvaib 24 -4x1xnmepz0ejsynwiwgeuzzxtrkuurh1lzoik7u2o0 0 1n \
2e2603q1frpn55l2b75tshir9iu4qa9et3iwytxza6gcul80dt4tv391cul8y1iv3wow6cctqfx9py40q4oh7o4dqlvpj40 \
6oe7wh3tuvg70u6nsb7935fpu8zk0rcdqil9x82bm1eynvz7znd0ylsiatro7g7k8h6znnq14rnqyf24h2ri8kl4y4z14s1 1w \
-4dqzxwxcdr1q9910rcawuetkhfk6hb5gk1485jw7mldoqkqv75xusz1eu4zi5kuyw2mg44ignk27lezh2ihkw1kru07m328 0 25 \
-24ikm3qb7wd8g84uxwinczjxlsl4pgwu9zfvgoian0gx9d6ajsmcvgf0q28uze37aaumb8n0g9vfcfmfzi59koijfh8g 0 1x \
-x7g50ea7a55857kqo1s1j3ukmaoknxl6fo6d8x8v5rgrfuj4aqrwmrkg2p7agb4nl9rd1ym4oa9dgdf0db3rlk4sa4ht4mpas6f3gb \
15a71s8b32f0b96p1g38k5rbervizo7ut0nje17r4uy5770tpi8wwy2016ywl44jvyss27cfv8vwv50uc1r15xbbghp7zgjg4128zdh 26 \
uyeljd9rd0bqrbdlzgety1i7g9f06dsnquph16et81qzao5ljz947y026g70tmqbmsxkp5tgb1ort2le719l3jpwmn5vgir3plb0g0 0 27 \
-r1rrwbemh5eolnae7j1l5gu66j5z78gcek26p32kg8a4cmdngctp0185au6ztivbzx41lb50tt9cbp8wia52jbzmtxqnvaljbqifs9nnk \
1dwtwjcknmgz1nlg661qo6p05nsds7csxgn1j6zxsxvro4r17hjkagep1kmhdecf1v5tqeobsf3xag7wu4loj94xm92tjnrz5693uew85v 1n291 15v1h 4e98g4ksq5uf 16vk9z1fiblkw @18,1 \
1uhhdqvld3i19o85crqps @11,1 4ks99njr40hrg1si329w5srhvbvyi12ipknklc @u,1 5yxunizno7d2r7s7596sejl09rge6v0q6h5gpe5sc8w @q,1 \
216haykcxflh1pwmootxgd7za7zvox46mt4zdqg5d5tapic9fanhq3uxi1cyq1g4p3ahsi6qfpr65vo9wzwsk4x4t1z5a03k @j,1 \
1eqepa490ffp1hgiagvij1ojv6h2hm3r6ujhwglihgsy5mxfd9bw6gfofz0ug48k6la5n0d6545x6wh8lef2owowxz3x7lg28aoxwkojp4w \
qcbs67mwguyhvgbj96x2rj72zjz9vvr9ns5t4oyu9vrlqi9my9bpinr7tvv62kjxzg2oxqu7zz2kik6bwffy5tlqqshldjrjqat11v0b3d \
21345jowxymdq6xhvndvot5pkmhvjr8zffp2sgxytizxo9yxe6mc4e6gzjtholf3y9cd4qjcp0gn406i0apm9rr30mata6whde794bdj78qknrk \
1ebi4qapxx9ahd9yo5gd51hhclozgpmxwleyue0p5d9674whyqkbnffipt6rn3lee8qcoy031iyzhfjpjvm2lae38hogqky670mmyl8v3wdm1i7ht \
3iehq1btuor92c2n3sx2d3sutxsrt4cuy5y90h271gov1zkx1r4qjgzt8hp2vvzimz71m6b8gk4owv2e2fdmd19x0ri7upobki8ppzszp237q61xxmbcw @9t,4 -3u4qqp @73,1 -1vg34h 0 \
-rq1yj @33,1 @4,2 @188,a 4cpxe5 @3b,1 @9t,6 @9r,2 @9v,2 @9t,e l3kuj4cg5prewc3 @9t,5 @9j,4 @9t,4 15 @33q,3 5v @yr,3 2o 0 @1jj,2 2 169mgd @282,5 fuugf \
@9w,2 1c5cjd @is,8 1kfwd @9k,2 in5b7 @c,2 1f83b @o,2 7krz @34b,2 eyf8l @9,2 eyf9f 0 b 4yijn @l8,1 1 27c5f1 @9z,2 @9t,b c @1s9,c @2sr,6 d 0 1 4h 0 1 \
gjdgq8 0 1 u 0 @1sc,4 9 @l,5 @2sr,w @3,3 @1wx,3 h @i,c @x6,9 @vr,3 8 0 @1kv,4 v 0 1 8j6yly 0 1 806i5g 0 1 2j @o,3 m1tyl 1 b @wl,5 @y0,3 @wi,6 @1wx,n 9 \
@bb,a @1bh,5 @mg,3 p 0 1 1ml359 @c8,2 3dxgzh @f,2 f @ch,2 @1c2,3 @ch,4 @1l4,v 17al6r @6t,1 -22sj9n 0 -1b7sjh 0 6hwh9 @9l,1 6nw4t @7g,1 4r8j1 0 -6ahr7 \
@v9,3 @c,1 6t9nty i -1g30x3hl 23p7csps r 12dcn4tvhykf 34oagrxyy3gg j i0wxezbd 427irtnm8 s -e5etnoizl1kz 61metw8eux5vk t 1hlzetkoepdfraee6zq3 \
3121qb0jvrd2igmvn29s 12 -8cpfzxkg313641s 10mumf4n9whtiq4t 1k -bon68azvq5w2p34 0 13 -19sn99ww8qcf1insok6j1q2un23hxdkw lpudlckr4d2v6l7izw73x60thbwv5gln 1l \
3xpmqssbrrppfg2jebf1z4wmoqhcuadc 0 23 -94jw8xqcslskxoaxtyyfjjimrgjk7q4g 0 1d -y1sjm7ieq2rkwihnx3n8n68oj594zznoit9b 3wmdinn4egjirwchkza506uxwqmejch3jikv5 \
1m -21m53cp88aeil41srmdabvmz81p6aw3w4xs e9d8hem5biibyeusah1tqco4jbwlu5zr0yz 24 -1cnhvpgx5jnrp3stde9mnti1w9o3dyaookxs s4h3qbtohpi5kvapsnmlmyzky4hb2htiawz1 \
1n -1r88wwticqjwhgwqot2dbys6vf3mss3y1to6r8zcw 16ncjhyp1gcc2zbldal6j1gy1swvnw63p7o7auts2b 1w -gfy6gp3bfom77kzit8w1ah0q9lldeh5z2ap73och8 0 25 \
-hietzazuknwwy3y9htq8k7fom2dph9a883x22383l 0 1x -v9w7c6cpg68sndgispt7fpgk8juckmbcwb9clfzune4diwi2n7l tvzeq3kk0k0pfrld23p3r59owem076564p27of4o529ypvsn0sd \
26 wd15im0grfy49g2l4uo4lzp2ct3d6d6ehrfj2tndcugm0m2sp34 0 27 -1qoszna3cl4qhoqww3frcdkr2r12ci2m8rp7vncgd7681qtrt4poxfiidi0 \
2wqqg6u0zugmx7kc2t63t4b5hotnznvnd6g2c38zpvgjjkw2q968ipdkan7 oiys7 @1x,1 13h5ffkf 69ckxjvxw6ww @18,1 ad5hoci6ezts2zgg @14,1 \
73q992wasm82gqks9gjp8wm0uirm9e4n4 @r,1 hyihboxemgoi2e2u9r1ptgjh8fs8qq4nq7wcg @q,1 wat7u26w40l16zefu028hk77v9sssexq5gje1olzwg @j,1 \
4i0fffsd4ofh5ibn0hucydjv3hu2cz8fllb8y0g7kgj0iz6biva4g @f,1 6b2th7c1auechyezj4q144x21by7jf15he9eovg0l8pz5cj3fpwmjt0sm91wg00 \
e4wyjjzzf4hbvgpx4w3tnz0d0m1fdmb15hwcxapffhkkod2f2kjba67d07dn66m6p x5oetl9dp8nfzovogm1vcpgjav7kskfovyiz3noqx1x4snvl13drha66jrgc6emf7v18g @ck,4 -3vwxgb \
@a3,1 72ex3x @2f,1 6mu1 @2l,1 1rlq9z @ck,5 -d55op7 @a,1 9cka5x 0 26ka0p @c,1 68oipv 0 @ck,4 2gtbn @8,1 @1b5,4 8u2ec5 @i,1 -877x59 @8,1 -33c8m3 @y,1 \
-764zwnaz4x jh85z99en5 i3zfjw3hj4 0 6pn1mtywzguymkyn 8y50cpgcbhtbttkw k4x4whwqyekvvqvx 18qp1rj9plh2n53wg 7m2b56l8m4s181dz 4h2i6cq65qwnwwsg \
5x18nc47cwj4qkpp @7,1 eb9pg1 @g,1 @1b5,8 n @29k,5 1n 2s 2n 2 aycx5 bwo3k @ch,4 ueon1 @cq,2 558zz @9,4 @1wl,7 3wptf @v6,2 o3sa9 @ch,2 ep4md @ce,2 22h8t \
@3gj,2 110a05 @6,2 1109s9 0 7 1byp9v 0 4 2bp6rh 0 1 gqwpx @o,1 @cn,c 3 @ak,2 @92,4 @9e,3 @3k,3 5ighkm @9,2 z @26k,8 @9n,c @c8,n @3,c n @1mv,9 w 0 1 \
d9fy02 0 1 39xitx 0 1 17 0 @eq,4 @1ce,6 @2k7,4 @bn,5 @eh,t @3,f @et,4 3 @1x,5 52s3xn 0 1 bglcxx 0 @ce,4 @gk,6 @26,c @1x,w itovbb @6z,1 -nh1v @p3,1 41pqg9 \
@4,1 zympx @7e,1 yx55z @4,1 bczkx @4,1 -2f8op @1xl,3 @c,1 16as45k i -dhy762t isshugw r 43mpa4kvchl dzohmj5g3r4 19 2cekesololpeiee9e5nywrwpvs7w5dzbrr \
1ey04uwftn34ruxl6ej7etfi30cu98w0cn4 j 2k73ngqy9s4zx 22q7uwp0pgl4g s 2mh3o5b3jyrizt8y7 1jm3w5ep6pp1l9czk 1a",
  "-5301yi03lpz10hvrntq28pyz9c00m7i6i988q2n bwtu23epblyzki30weavkw4qp28y4c6a56js0sg t e46iade5lsvp66ot96l5d 4xp1n390w2zxfgsohumwwo 12 -w7syuxjl85tteti0ow \
3bdtyc9vtxdsl0y8y3r 1b 1gcyfuhuyn5xhoz6aiw8ao8jn89ru1u9h9amn5lhobcgch 2zu5rwwc2rknu8pc9l3cjiopqs6d4xlz1onrx4jw5enag0 1k -4xwr5ixj8ml7zs6yv4 \
d9jbtd3jbpj6c3szsf 13 -sy5dnljenf6pnq02te3k8gemylsot6v4 1vtybiyxuaxzc76vy5dadognjujjon7vl 1c w8nfsog0qsjsv0vti1w0mwn3lmuj3m5m9hr73n8c1n0kkl0qu4zv0ew \
155xxno507qkxoz45zgbe88ht5g92czdfpkx5gf42zx71sbkv58rfzin 1l 9j09zussi4bfdyo2p8ho7u08z3hoidc 38a7em8gvdm95hgy7427ib2u362ngj8d 23 \
-j2onr0wkgfak87nmxmmg2hk8a7bvery8 mlzfubna3nbs2eandsfgk5jum6ik7qmj 1d gmyxdr8og49hbdcc4iyj1olw1kblnx5tajtmhm43u4r3lusy3c6wt0ar64f3ed2bf \
23mqrckmovz3thdagw9rtu5ewvcd9wleclxg3rqzsqmd7f3r1gnxjkx2c5moqt3i3k 1m -5cwltrn1q6q5d7nykycpdvq2kgdk0lbqnup340 rwra6f1mkyeue5avynf3umkvecdjfnugmnvsn7 24 \
-7xd86m5qj0djcwjvpr4oslktievmg632j7ksg0 0 1n prjcrpdosdz9fxq6ul9uz06ud3urmn04xv7hwso7789w7o5s25nkahet6fs3ckdri997uxccfah5l7ahesm3nmj8osj1fresqo0 \
20j73ykjmfxevumgb0tcur1exyk86dmmv4plx9med2b9fxjz03uz0vy6gbac8bc32a9lwg8u9egwghjtf2s6l2bwls1an1yg413d 1w \
-1aj4bbylz4w51iw10nq8lfd5irgl4l9qdq24z4hlwamltg07bhshoa4akntiduqtim1vat7pgn9im18vkgdisw7xduzk1lpo62v4 0 25 \
-fjh299ayyj040x6xol3tmzd84e6odz1uogzvxnl741umovm9uil8gvixakdfwbamq8ghbxuy5n005amhekbm3yp6s6l995a8 0 1x \
-7qowinguetzl48mee3520b7txc1rjdsi8dtulh7ntnc4tezm2yvkeoz05bvsukhuxbb0dwnsm9gru230dr0zc11ywjn0fov7z161jy2jg6r \
9z4zal7w6mi9685rguj65grv5hie5zmytjis2egkd29e1dz1d0fichu4owf2kn3xn1coxk47bzgcha2wryazkoi0z291okrruhxbjy182d5 26 \
6s54c3k1l0f8ocv0e2qtzvc9gqyoag1vh54qk3gf2u02piokssqckfiarpu4kdrsl8z51nym8ve8z1ybvwfw3x3qewrzjaw0buhvq5mo000 0 27 \
-ekm9jm6zgsbfem6976fzwe37perg3s6uu36fmx4y8ymg7rzzzszhh644lgxvebfjwysw07cra4g9ubasxfazvf7o5lay58c7ttaawbovqjwu46bn5s \
r9v7z696maimiz2cc7kn92g2q7u3jr2juw6pgq5jx2bbhngvloi36e060gkx6rldviuz2ibl45c3cvs2p5430l71k16ksowd43u9hf1thc5zuaj1wd 5aciip @b9,1 4o4zojkalabj 12v40yl74qfb4 \
@1e,1 f99wo76yj748lj49tz4 @y,1 800dgs8qffo3hesiy7y8gjc1tcu01vlkw @u,1 7sgczpsjwqntbrwo3islh2206r6m4e0p0lz3pc0 @q,1 \
ilj6p812fa82lv9i2lz09hgqatnh0sbt0e079bkrhotw9s5g0bijnncvlg2x3uhxyl65jp14rckhrkdrkzspoiajq33xeri3bshs @j,1 \
fb2nk4y1fdfokvpw7xus5oj95h79gznj9rt6iql000e52djmhyzkdic2m1m4pcd9m23gn9pzqwwpx14ajtl0pko7spvt945xnfuxdwd2wcc4g00 @f,1 \
23skbxla9kus5ziy5mtjdnjqp6fs950hhnlbodg0suby2724udwd5e75fos1xciesjml2s2t88a2znuje72u44ize1zo4k5w9goikgvjau65mfvk1od1ce8 \
28gptngsbundx0z4poewqvr3mln74cfbbs4ejnsf34xouheejroahr1eazu7p6n58f3h2710f9ctd471w5j0endbxpbtlyk8cb3aqpceipg5w5kyhrbgqyx6q3 \
5r7rm8exo7ojwhrw3a62dyf34peroqgthcgw2w51vozv1xrjwh9kpvlbxjs8hx2zsvjsg338yu2lqbd3gto7480qs89aon5ilstzzwnt71ty6u3c8uhsi8hyn32lts @ct,6 -9cka5x @2r,1 -13mzk3 \
@2v,1 -xnmm7 @9u,1 @ct,6 -72ex3x 0 25hb97 0 49vfst @ct,5 0 @1ny,5 11i4md @u,1 @ct,4 -klim782qu89 q2g0wdu1qbt fz6gti8n18g 0 boqe2nb5ma6lcxwv1 \
bz46077cazzp876rk z2767xxguujs2tql3 1nvku100pizyi4zxts 7kds26o7h6q19k26z 5zk303lo5hzum3lds 2m1mazbr5xlgkvitj @7,1 4yugc5 @16,3 @ct,cv @128,2 97 b4 @2z6,4 \
kx m8 b p 1e 2 4w3bqd @1bz,5 125xul @ct,2 dadvl @ch,2 81fz @3w0,5 436n @1ks,2 jlw5t @l,2 1qrzd @ct,2 21ypb @i,2 4ksd7 @12f,2 ib553 @3w0,2 25ui85 0 1 fkoud \
@3w0,2 81d7 @3w0,d f @126,6 4 0 @1wi,4 gjdgwg 0 @1b2,4 @1t9,4 @3,7 16 @7n,9 @1bt,6 108ab7 0 1 fj56li 0 @1cz,i n @yc,4 @yo,2 1114h3 @z6,2 1q74ch @f,3 \
@3uo,a 1yeib 7fx28 -23mxt7 @31,1 -mw253 @3l,1 27h2b 117lb4 1cdyv 1njchs 4e2f1 @6,1 -3syp1 0 k 9 -7mopp 263kyv i -tr88dd3 12kforr4 r 7drvo184r9 wagl8no0xs \
j 85z3kwjj 301q1ulj4 s -umqq56ll0hr 147ef8h14nq4g t mskyi8te5dc2431c4br 12fal9tsrq7bmegvhyb4 12 -9yl6tze47sodqm8 1fmq0ag9gi1aywln 1k -ej4621g4bw35c74 0 13 \
-422ofjkkhaol4bfq90kwvmh08lyark 91hldzqw0lbuumo4vf2jn4m3m1y0huj 1l 1meiw6qg068u9k0tj1jijq6x7qbdog0 0 23 -3m4zq0dpof9luo6lyzomkck4qyef5kw 0 1d \
-gffxvj3f4uydl8m6ege7o5fwm4esuz356q8 1orxc0mqr9vmhahas9cnlo176y8cwprw1qzv 1m -880op9k1focyio3w40w0verwkdfz4nef7y8 0 24 -qaif8z36uqvfxvsvgi5cydutck86f82scg \
0 1n -1nrkp2m903njzf52tn5gf1zbyccm7gj5cwduksn4 18d0b3183m7xojtun06ebhssbzesqdl3mc86qsq4b 1w -hcc2g2k88tlv8da9uj52pd9y5bpitzet4av425fd 0 25 \
-i7ndvrblafm7bxwptbr9eofafvpoq0cyjx4fqh4m 0 1x -26wrmjvvc3bnw6tyl7x562bgysej785pr6mqneimnspq0scjm8e 26n87lqo1xga6b462qc9enrgcyjjjxh6r8pf609qo1st9yifxs7 26 \
2dnpompridazp39lz59amk7bmbt6ngffuhijs9h3axchvosgm4g 0 27 -vp3xfh2bzg0pere7tztd2hsm8unyexg8grg0snap9dvqeyi9u4kawkn0q \
1gg5yn8fs56rtozecrucxd1ov9s1dgigxtq0qkvwixby2ynow3mt0yxdrp 6iaqwl @21,1 62souqv zvmflmap1j4 @18,1 c97olm0q7ytzhlvk @14,1 2b1eill54r3ue12n2aicujf1z5445f5s \
@x,1 11dqw91wyjzlsrwzaulc6goljsyn1laz81ksg @q,1 rx4am3gqohcl684lhpkg3tem7wa4jvu58yoau8nb4 @j,1 9d1blmxabd1tiy54xz00pjd5kl5w417ks6b547mt0ufkb8stdx4w @f,1 \
3bi2h2mq4y1n22f9k2hghxzst6d3ck34d3gt1mydts67vxu5fx4chrfmdy3v28 4t2jdvbhhsv8cybm3qnh3t7kq8hjug00jxffktkny34leferog175mhnfo8tqs3kj \
b2heaoz67gcbyb5mfu18h183eemtiicm5qdip8tj5ckho2s2l3kbismjpx4gjckb325mo @1kd,4 -78iruj @2f,1 2iokbx 0 1is48h @q,1 12ud2p @8q,5 -63hj7h @c,1 72ex3z @a,1 \
50kp1 ilsnk 2y9dv7 @6i,1 @1ao,2 @37s,2 29yayp @a,1 @8q,2 @8y,2 446cjb @i,1 -3tfawr @e,1 -632pur @1tl,9 1rabhq7xapiphydcf @1tl,3 5n31k1 @16,3 @2j2,4 97 b4 \
@1kp,4 @a,2 n 14 1u 2 cd9k3v @1at,5 53b0d @1at,2 bozuwf @1at,8 4kuil @8e,2 56ff3 @2j4,2 ctxbn @f,2 i44iz @r,2 jtpmb 0 1 9wuwf @f,1 7 urbuv @1aq,2 2ixnar 0 \
1 5ohct @5l,1 @1tl,e @6t,5 @15q,3 4shrpd 0 1 6ydxhj @c,2 @1ig,3 @o,4 @15z,p u @3h4,9 c 0 1 6gmp5n 0 1 a2qrqd 0 1 4 @1md,2 7 @l,2 @98,6 @id,n q @44h,7 0 \
@1l7,4 h @c,2 @o4,4 @2js,g @3,3 vuow3h @4h,1 -1uobx @4d,1 zdpcj @65,1 3e6hd tro8w e2ij1 @4y,1 7iok5 0 -6p01h @j4,3 zdpcj dr1tcw i -69q3fygr 8hl4cef4 r \
jho7ntjyaq9 1z2ibr1ekc1s 19 1g8fo0dfqr2a9aqjg2atddfag955tf 2bcqet568odr38pplyco3rjd80l77r4 j 9d2t3vs6iqk81 56htmcv3tv2lc s 2yj3gzzmd42noo0kv \
17df53ttm1s2hyfhc 1a -igtfiy4ly3mlpxaz6w5ury0p66eg3nmdlu1 1evaxpp4qlnirj2rg3zb9p76vsyz2ukl30lc t 4jrssme52fs4wrvncir0ugnh 1xo7j1v1sh5y1ebft3efo6ark 12 \
-pb3h6sizedee1pk52o 2mse2jjicm8apvlb4jh 1b 6deu5y52um83iu9zjt578w48iaignf5a978f5kwvq cxe4k3zknhltin4n66ai7bpy8bq68wzee8b59ob9d 1k -119cu2b4d0i2h6vx8w0 \
@6,1 13 -lgl9wu9mc5a5beqmsvh4xyrlmhy7tuzpkow 2lgwwe7m4xhxbb6dduwrebhybgv7o8zenjl3 1c 7cru3fb1hm2fo1cmdwnxj9ldvq1osy3f73qvebecjzsdsb6xvzxhyww \
anoto8w9bwve5851od12aemeigmt63sn0qi3qlpho7eqfldj49l6qpx 1l a9etpj65mbevvefss2zn5sotshkdlxbisjk 623grl5rni5tqe2v8c4fxetw2rctwkym6xp7 23 \
-enfa9ttem0w0emozo7ffckuoxm1b1mfkwkjk i6aearhayihh768lp0dbs8ho8a2hpqvukt3l 1d gnsnz4t5wai2ie31ma3nw90jl9vepa0jn36402c8cszc1b7wntvgamve13dt \
51zyxmsj718q5sncai8hgztpsx7rp71gx59nb56xgu4grbykpoq626qdc0d78 1m -6rykw27l5ius646blf8a0q7q8bezqsejyuz4asqo x2kl8v149ag8leyub9zw2qojcge9ia1tg6ugm375 24 \
-6wnid6eu6gv3k5rmjnco6ts4xch6kejjey49y9z4 0 1n 9u180ez4jumk6aggzxfboa4kf5izqync82c0lo8q6w9ubxv39ffl5qjcvjyii0tzea4zbg1p7flqzdz1h1up6tewuztvk \
rrmz9ydevsg26qb7c5vhb5iz0q7y35xzrfa15wb1nnc06aadbjpe7lpi12s6pfhy1tse2qzequx9c3u7wpy359odior83 1w \
-1is6e4oanv1wprqb4ydzykjznzc39mhz7grj8dv3zadxfaqfrcb915v7ip6auzsk67g1or16ovarycsxuol9q9l6rdaebk \
2bawxtv48ndc6k6xm0hmfxgkx26nu9htza9u3hox4yy00iuv3yn46mt4i38ck4ahu5hd688y88krs0binq5u9ft14k29o9 25 \
-spinykzml3sw3ql51oumuh10z9erzzx8y35f4eilf0o81cpom6a26h0urc4wtazcijvpsvxlxa9ddpo7lwc8se4xds 0 1x \
-1f1qbn0cpvwcdisrwgl4clxfddhl3pjwdttpf9v3lfuawntom54bazyfnzholqxiikg3ptfjdkrif0bsnp0bzkgry3qjvnesqd9f8 \
1rda5ajzygsa1v8e3oajw4cbxekjk31oubsryq6q7d16gjv22j61sgkbohogms3p4i3p3ur7h2cfw3j30jwmki1yk5diz357j6149 26 \
1cvyvuge9ie90mpu138j6bhdzt4p26kp5mvwnq9efrh8qk9a1i2703gxyqmpew7hiqp63askul6kublb415vbbnz7df7lqbnku77k 0 27 \
-xc9oeoti8lbva5z2b1rqvat5w71sn1tnn9uryp1lqbxxdbg8rhhawdpeya8u9nnufz720ag2s5tdqe4hjeu5ul5qr4siszif1ukq3kta0w \
1pfg69siypr2zxs81ryl85e5cc2akgglvnoxuiyjdjlg4awsxgsl1d7st5i6ti9gqq6hzppzq3goddo1pzsl8jg0fa81aaf7dvr3un3dv9t fgxjj 7fx28 15ylyqalk7w3 cmughlul7qps @18,1 \
evgspphih3qzakm8npc @y,1 587jbo6wtbtwags1yd37nugtmw6gder6lf474 @u,1 aqgdpmlob0toxd9yoxu94k47k5e4g7cdskahpxh1c @n,1 \
p09uzsevc1qq2pkgc2bd0rukf67vs52g5acbryqaeh4xx5gzpfqnulx418g5eyupf1thxuft0sr75soic6zcm59cda4r28 \
l4fdrinzhlfcmesp83impg3z4uuip0ka3xlbkq8qgce5imcoue0lhirw5w5jld8di18da92hos5ap6d06mviu0nipsibp1qie0df \
nfv4syh8adljuzsdq2udcfab2kvj7ga1pnm3nb6nc7t34f0frssm8jibqu2d0qpfzw2wphgwfwhmkucxfrsmfgtnqdsc7ee9439qpybk \
wf5jb620blakytw8xr97augtid7ksorjpi5v40885cbi9rb9nv33pz47dwllkmzu3tfhukpurtsv27owpw37i9g82e8ofi0wbrb166sbi6b \
2i9rqqd3297pdmm4rwk65j3bb9grtx01j6zmhr4qxlceotggw78yjj5yo2vp17b6fz4fr6bb5dgucu17kubund227cf0wec1tmkaccn5kfw6wfc0 \
imsg3iuw293lvae52mp7dicvphusx2zgjau9kvvalukwvphq3mmshe31uho8yu74nfao31snvrygm4xhea2hq4pbu2r16ajo8hatalmrpvs6u7ncz \
1ao5li993ktnjzaao146w9y8xubuv6qnur0y3r2w3sjcpxmjl04xq95n9cbs89veaiycnv3a7d51ezy68p1to28yeevk8vtjaaegqej0saf89n92iawd1c @ae,6 -72ex3z @2r,1 -1gsmp tro8w \
-2yixt @34b,3 @ae,4 -2iokbx 0 24edej @e,1 5r5ikv @35h,3 @ae,2 0 @j4,3 @ae,2 3cxzkd @e,1 @ae,4 @1la,8 25a6ck0r97lntnt 1p631mawiliy6ps @1la,2 yjr07 ntc74 \
@a4,4 97 b4 @2ti,4 @8,2 @23z,4 18 2 7fiph1 @ae,5 16ai3 @ae,2 2l8bob @im,2 @ae,6 cgjsv @a8,2 1g4vc5 0 1 bzr3 @1l4,2 y00wf @9,2 g8nc3 @u,2 6huyf @23z,2 \
t28nr @ae,2 l89nn @az,2 gzdwh @vu,d 5 @6z,3 icdts @22z,2 af8v05 @22z,a 16 @jm,6 6 0 1 ei8nng 0 1 214t9g 0 @s9,4 @1uc,e y @6,3 5 0 1 gjdgx0 0 @jd,f 7sk4h \
5yc1s 4d7j @ig,1 3m8d1 7fx28 1zelm1 @2t,1 kb9th 0 cu2pd 0 -3gp0z 0 o 9 i35t5 3014dq i -1mf028uv 2yp3vrwg r 283oug5z435x 4et8ogrrlqf4 19 \
5rfkgxbui0qx86t4a5hih9siwycu9r 6gtslnh8ezdcpd6is2qtqtkc1rrhlvk j 8ik742ax92df 4l446xcg5mps s 1x6o68yw7vooad7mr y4t624t7moawt5a8 1a \
-3j68x356q4hoyoekiexoz8fst556knjhysr a0atxk6uhwx6uc417jw3txah8is25ie5ce8 t cujs482cyhi3qcvd361xu7 8fibxgjldoe4nscepw1b17k 12 -2k0kyi1u1sclsy2eccg \
gzqg65mmjyafn3cg1wx 1b 4s8s5nhfx1glbeku3k3wkouko5pxfbvjrjdqyitqt9 ccym0i6qj7raj90p9mg2kfu5n43dhgv10w4tmxzvxs 1k -6k60c4zkpsx3w40b5ds @6,1 13 \
-6fwq82cmatwdvdnkzgx4sdy52dlxnrf11c lsp4ig7kbwfolfperk9gs3eucrpfyaix7n 1c 9v9kdbyxdk9xx7bpx45je4pddor0f3eehlvlz598w4lhkrfrf2k90 \
cs5x19kozked16dscjsrbngez5fjd3zxhrdhdku3hua2ty4k1ytvj 1l 16qnqkkm8wlhjbkniecf83d1kfkc5zyo74 @6,1 23 -10mvggaaznud4t379iqfipg0k88jn5k9vk \
15asnphg87e36t8wzk0hxot7a58x1sz3n5 1d ifdsi0rdxmn5muuumndrstbjpbcdvatpmadsisxzawt4pvp8teio4xid5inv3x \
4amyllcnl3gxeyq36k0r5ick0k0p7zpxgb1q34hw8tdo5qy827jls6i7fiz3osw 1m -d25jht2ui4mfkxfbuc9liwgtmc9ntg72496bv0w 1yv5r8grqkiubn9q2n0ssnsagis52qsabhqyqppd 24 \
-janfhm9mgqx9m6ts16d9neltqvu9s4rjcskwe80 0 1n 8y6isdfiifvt6pj0cynjrhrxcajm6d095h7sp4tcnfe2v2bj3u06sqo86k8xm0iig0hyf4cbdy1ffe5ye1b5grmvzmkg \
mu2c46eu23sjwntywis18ebizjyl1uk71uw3oqv4a8tfycuorzgb18v5x34ttyq61rnfsalxi9fkfbirku0f3irj15r3 1w \
-58ux9uc89q5u7uumhtic5e2smydl56qx8xii2f62rujhmci7rpzy7qt4dunyonf8cg9aay4rfm8ztd281e2ts26v3wu8 \
7m0s1e4y0p9imvxzmu9cesrubunj0m6qcmap88ydfextbga89btfoeydz11lxzkq0l7t9fjb6356t3u96y051696cdx1 25 \
-7q4m884ilqhqzcp9e89zsut9diytu6qt5mzp2dqthr63vgut8kucdu4lk6x8vn6yk1wzlakkkon2txn1o6u5031ts @6,1 1x \
-3x6n1v7ofq0fiiuelfu9iqcgrbopf4bwj2wi2j4qdg0gy2at1jvmzb3863cx2epvmej44q32e4gfb47uowzwujvlapyve8cctao \
4z5nt37e1pn80s21ax8zvfpuprd9v183psthdshfq4qwx5k8trvbm8d5d1pkuify7toh0ijzwoz4c5c47h1g82ol1gi00kzisnz 26 \
3qocidx2vc6vc59ix11fnnzsgbb141vwi0j4tigoj6y0wmoq1vbpcx98mf9t6f0esnf35in9dn8ec81hohpotuc80purqs9uxvk 0 27 \
-3iftxzn7s7qt8ephombr8iail3rdb5os8xoptsufg0m83j42w84a7f59lzbjjq0mmpfzkmj669yflsuvu6room8rmw19dxqv5tqvv3me4g \
6oqa1t50ao8xnomoj3a6ndz7jjxgcjx22d33fpesjkfgpmbkqjzz8awmqi26h2m4gn2dftftjz2jvhnm3upxyqwagys10gxxnunf7zdlqv 1i0k6v @ax,1 ikpo6g90mt 4ynw9iv8jy8 @18,1 \
22wz6fn91vqq0st6dwjk @11,1 8w9lpt3xr3tpw70lygvj3qifh66l7qvjw1s @u,1 u1genkzta4tw6xekqxqryjvbd4rvpfixltxkl62o @k,1 \
7nl4p4k87cs18mrbk3cq1vpaajmpl8fmrhzrg5b8iqk6j8kkt8ehvkytev8u35w5r82xenhisow8me2xdmvr22qjldc74 @j,1 \
5s6so839dtpevtqvyv2f7qsyye0u13qxqgbhth5wtrbwo19mskt3vjptc2e70w7o7b03zti8v7obre7azeszsed6oixb30cwk4aeuio @f,1 \
iwkr1xtml20rn5e4fi8n045rtog9vfnp003auwcadjo87uii8y8tcb2vnokke45ymk0eczq59p9b7tdj319zea7lzepgjnht359gkfdik69m9s \
up2u6fyrpax9av3zpwip11u5n6c38gj2q7mn4xlu99lsy4fdhixk8r2q7umt07cb3vt9m596rmbnp0id4tc05wxfxb4cp6hdyly6bfbel2nkn9mzt \
247fhlyp0jxgl5gb9qqptopix1pa3dkbdwifx2165hf8jdzwtwh2ar8txf2nwmxhh4xk1rkbw5xb34t3xettoyvzx6447wwwbxngkvg3p1gfp2pquhwq2o @3qi,4 @23n,4 -1nsddn 0 -k2se9 \
@137,3 0 @2sf,5 -6gsvd @g,1 2lm07b @6,1 @8i,2 @2sf,4 @8i,2 @8m,2 @8k,e n215bvmkdlzq2wz @1tu,3 @8k,2 @8a,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0584Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0584Rows : Rows :=
  SourceModel.build half0584Geometry HalfCapacityData.lines
def half0584 : Input :=
  mkInput 194 2 .bound
    (10203302981158773701772984582970070673550764810329389188858131914500038925307 /
      67590198681019319746946618446983238072666163449710375000000000000000000000000)
    half0584Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0585Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0585Rows : Rows :=
  SourceModel.build half0585Geometry HalfCapacityData.lines
def half0585 : Input :=
  mkInput 195 0 .bound
    (23953300174627021209303332914447344272327047 / 124999999125000001500000000000000000000000000)
    half0585Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0586Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0586Rows : Rows :=
  SourceModel.build half0586Geometry HalfCapacityData.lines
def half0586 : Input :=
  mkInput 195 1 .bound
    (3022437166497023218451661163759544762368125923303074690673793923048897865962546033 /
      17800807310038960728060601964730170641733872104127550797500000000000000000000000000)
    half0586Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0587Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0587Rows : Rows :=
  SourceModel.build half0587Geometry HalfCapacityData.lines
def half0587 : Input :=
  mkInput 195 2 .bound
    (3022437166497023218451661163759544762368125923303074690673793923048897865962546033 /
      17800807310038960728060601964730170641733872104127550797500000000000000000000000000)
    half0587Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0588Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0588Rows : Rows :=
  SourceModel.build half0588Geometry HalfCapacityData.lines
def half0588 : Input :=
  mkInput 196 0 .bound
    (55908019124667363044784655918501496354356581684574181 / 249999998500000002749999998500000000000000000000000000)
    half0588Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0589Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0589Rows : Rows :=
  SourceModel.build half0589Geometry HalfCapacityData.lines
def half0589 : Input :=
  mkInput 196 1 .bound
    (323905475741362542276974862916617062411458164576728944161623999911020027 / 2268228333953746517877673582393738138905203833750000000000000000000000000)
    half0589Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0590Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0590Rows : Rows :=
  SourceModel.build half0590Geometry HalfCapacityData.lines
def half0590 : Input :=
  mkInput 196 2 .bound
    (3930907339485043980931913211484286728444767026503260866847944161533803749 / 27218739980226218152649644650427898001543669007500000000000000000000000000)
    half0590Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0591Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0591Rows : Rows :=
  SourceModel.build half0591Geometry HalfCapacityData.lines
def half0591 : Input :=
  mkInput 197 0 .bound
    (257957883913914861404831271881868300277269394973003 / 1157407415509259263888888875000000000000000000000000)
    half0591Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0592Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0592Rows : Rows :=
  SourceModel.build half0592Geometry HalfCapacityData.lines
def half0592 : Input :=
  mkInput 197 1 .bound
    (2016986759466782368970097044482795153089790116014155407588056593524748667604515099 /
      13609369962894369096098604172564304350343936502206330992500000000000000000000000000)
    half0592Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0593Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0593Rows : Rows :=
  SourceModel.build half0593Geometry HalfCapacityData.lines
def half0593 : Input :=
  mkInput 197 2 .bound
    (24972643353571239605047262579004644873605991434041318718597864095644973232637023 /
      170117124025828239071990961794872967183776118748635343515625000000000000000000000)
    half0593Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0594Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0594Rows : Rows :=
  SourceModel.build half0594Geometry HalfCapacityData.lines
def half0594 : Input :=
  mkInput 198 0 .bound
    (6387846904038773373214196413518479358876062906097311 / 27777777555555556083333333000000000000000000000000000)
    half0594Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0595Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0595Rows : Rows :=
  SourceModel.build half0595Geometry HalfCapacityData.lines
def half0595 : Input :=
  mkInput 198 1 .bound
    (1566705258585283328056726781539612113471807136854093066756897604014238771245973 /
      11354625186165601449739051020400469501256749081083503750000000000000000000000000)
    half0595Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0596Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0596Rows : Rows :=
  SourceModel.build half0596Geometry HalfCapacityData.lines
def half0596 : Input :=
  mkInput 198 2 .bound
    (1566705258585283328056726781539612113471807136854093066756897604014238771245973 /
      11354625186165601449739051020400469501256749081083503750000000000000000000000000)
    half0596Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0597Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0597Rows : Rows :=
  SourceModel.build half0597Geometry HalfCapacityData.lines
def half0597 : Input :=
  mkInput 199 0 .bound
    (1833615948059681292890089291821640410817763 / 8333333275000000100000000000000000000000000)
    half0597Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0598Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0598Rows : Rows :=
  SourceModel.build half0598Geometry HalfCapacityData.lines
def half0598 : Input :=
  mkInput 199 1 .bound
    (158995973364260989665326979612185093605936553274935509662529545917446781 / 1088749597031549521155390718953359146836244600500000000000000000000000000)
    half0598Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0599Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0599Rows : Rows :=
  SourceModel.build half0599Geometry HalfCapacityData.lines
def half0599 : Input :=
  mkInput 199 2 .bound
    (4077428406341074291119027269432361803791888966805422278115414860290719243 / 27218739980226218152649644650427898001543669007500000000000000000000000000)
    half0599Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0584, half0584Geometry⟩,
  ⟨half0585, half0585Geometry⟩,
  ⟨half0586, half0586Geometry⟩,
  ⟨half0587, half0587Geometry⟩,
  ⟨half0588, half0588Geometry⟩,
  ⟨half0589, half0589Geometry⟩,
  ⟨half0590, half0590Geometry⟩,
  ⟨half0591, half0591Geometry⟩,
  ⟨half0592, half0592Geometry⟩,
  ⟨half0593, half0593Geometry⟩,
  ⟨half0594, half0594Geometry⟩,
  ⟨half0595, half0595Geometry⟩,
  ⟨half0596, half0596Geometry⟩,
  ⟨half0597, half0597Geometry⟩,
  ⟨half0598, half0598Geometry⟩,
  ⟨half0599, half0599Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0584_accepted : GramData.Row.Accepts ⟨half0584, half0584Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0584_check : half0584.check = true := half0584_accepted.1
theorem half0584_source_check : SourceModel.check half0584Geometry HalfCapacityData.lines half0584Rows = true := half0584_accepted.2.1
theorem half0584_box_check : SourceModel.checkBox half0584Geometry half0584 = true := half0584_accepted.2.2.1
theorem half0584_geometry_check : SourceModel.checkGeometry half0584Geometry = true := half0584_accepted.2.2.2.1
theorem half0584_role_check : RoleBinding.checkInput PartitionData.boxes half0584 = true := half0584_accepted.2.2.2.2
theorem half0584_source_rows : half0584Rows = SourceModel.build half0584Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0584_source_check

private theorem half0585_accepted : GramData.Row.Accepts ⟨half0585, half0585Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0585_check : half0585.check = true := half0585_accepted.1
theorem half0585_source_check : SourceModel.check half0585Geometry HalfCapacityData.lines half0585Rows = true := half0585_accepted.2.1
theorem half0585_box_check : SourceModel.checkBox half0585Geometry half0585 = true := half0585_accepted.2.2.1
theorem half0585_geometry_check : SourceModel.checkGeometry half0585Geometry = true := half0585_accepted.2.2.2.1
theorem half0585_role_check : RoleBinding.checkInput PartitionData.boxes half0585 = true := half0585_accepted.2.2.2.2
theorem half0585_source_rows : half0585Rows = SourceModel.build half0585Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0585_source_check

private theorem half0586_accepted : GramData.Row.Accepts ⟨half0586, half0586Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0586_check : half0586.check = true := half0586_accepted.1
theorem half0586_source_check : SourceModel.check half0586Geometry HalfCapacityData.lines half0586Rows = true := half0586_accepted.2.1
theorem half0586_box_check : SourceModel.checkBox half0586Geometry half0586 = true := half0586_accepted.2.2.1
theorem half0586_geometry_check : SourceModel.checkGeometry half0586Geometry = true := half0586_accepted.2.2.2.1
theorem half0586_role_check : RoleBinding.checkInput PartitionData.boxes half0586 = true := half0586_accepted.2.2.2.2
theorem half0586_source_rows : half0586Rows = SourceModel.build half0586Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0586_source_check

private theorem half0587_accepted : GramData.Row.Accepts ⟨half0587, half0587Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0587_check : half0587.check = true := half0587_accepted.1
theorem half0587_source_check : SourceModel.check half0587Geometry HalfCapacityData.lines half0587Rows = true := half0587_accepted.2.1
theorem half0587_box_check : SourceModel.checkBox half0587Geometry half0587 = true := half0587_accepted.2.2.1
theorem half0587_geometry_check : SourceModel.checkGeometry half0587Geometry = true := half0587_accepted.2.2.2.1
theorem half0587_role_check : RoleBinding.checkInput PartitionData.boxes half0587 = true := half0587_accepted.2.2.2.2
theorem half0587_source_rows : half0587Rows = SourceModel.build half0587Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0587_source_check

private theorem half0588_accepted : GramData.Row.Accepts ⟨half0588, half0588Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0588_check : half0588.check = true := half0588_accepted.1
theorem half0588_source_check : SourceModel.check half0588Geometry HalfCapacityData.lines half0588Rows = true := half0588_accepted.2.1
theorem half0588_box_check : SourceModel.checkBox half0588Geometry half0588 = true := half0588_accepted.2.2.1
theorem half0588_geometry_check : SourceModel.checkGeometry half0588Geometry = true := half0588_accepted.2.2.2.1
theorem half0588_role_check : RoleBinding.checkInput PartitionData.boxes half0588 = true := half0588_accepted.2.2.2.2
theorem half0588_source_rows : half0588Rows = SourceModel.build half0588Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0588_source_check

private theorem half0589_accepted : GramData.Row.Accepts ⟨half0589, half0589Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0589_check : half0589.check = true := half0589_accepted.1
theorem half0589_source_check : SourceModel.check half0589Geometry HalfCapacityData.lines half0589Rows = true := half0589_accepted.2.1
theorem half0589_box_check : SourceModel.checkBox half0589Geometry half0589 = true := half0589_accepted.2.2.1
theorem half0589_geometry_check : SourceModel.checkGeometry half0589Geometry = true := half0589_accepted.2.2.2.1
theorem half0589_role_check : RoleBinding.checkInput PartitionData.boxes half0589 = true := half0589_accepted.2.2.2.2
theorem half0589_source_rows : half0589Rows = SourceModel.build half0589Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0589_source_check

private theorem half0590_accepted : GramData.Row.Accepts ⟨half0590, half0590Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0590_check : half0590.check = true := half0590_accepted.1
theorem half0590_source_check : SourceModel.check half0590Geometry HalfCapacityData.lines half0590Rows = true := half0590_accepted.2.1
theorem half0590_box_check : SourceModel.checkBox half0590Geometry half0590 = true := half0590_accepted.2.2.1
theorem half0590_geometry_check : SourceModel.checkGeometry half0590Geometry = true := half0590_accepted.2.2.2.1
theorem half0590_role_check : RoleBinding.checkInput PartitionData.boxes half0590 = true := half0590_accepted.2.2.2.2
theorem half0590_source_rows : half0590Rows = SourceModel.build half0590Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0590_source_check

private theorem half0591_accepted : GramData.Row.Accepts ⟨half0591, half0591Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0591_check : half0591.check = true := half0591_accepted.1
theorem half0591_source_check : SourceModel.check half0591Geometry HalfCapacityData.lines half0591Rows = true := half0591_accepted.2.1
theorem half0591_box_check : SourceModel.checkBox half0591Geometry half0591 = true := half0591_accepted.2.2.1
theorem half0591_geometry_check : SourceModel.checkGeometry half0591Geometry = true := half0591_accepted.2.2.2.1
theorem half0591_role_check : RoleBinding.checkInput PartitionData.boxes half0591 = true := half0591_accepted.2.2.2.2
theorem half0591_source_rows : half0591Rows = SourceModel.build half0591Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0591_source_check

private theorem half0592_accepted : GramData.Row.Accepts ⟨half0592, half0592Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0592_check : half0592.check = true := half0592_accepted.1
theorem half0592_source_check : SourceModel.check half0592Geometry HalfCapacityData.lines half0592Rows = true := half0592_accepted.2.1
theorem half0592_box_check : SourceModel.checkBox half0592Geometry half0592 = true := half0592_accepted.2.2.1
theorem half0592_geometry_check : SourceModel.checkGeometry half0592Geometry = true := half0592_accepted.2.2.2.1
theorem half0592_role_check : RoleBinding.checkInput PartitionData.boxes half0592 = true := half0592_accepted.2.2.2.2
theorem half0592_source_rows : half0592Rows = SourceModel.build half0592Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0592_source_check

private theorem half0593_accepted : GramData.Row.Accepts ⟨half0593, half0593Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0593_check : half0593.check = true := half0593_accepted.1
theorem half0593_source_check : SourceModel.check half0593Geometry HalfCapacityData.lines half0593Rows = true := half0593_accepted.2.1
theorem half0593_box_check : SourceModel.checkBox half0593Geometry half0593 = true := half0593_accepted.2.2.1
theorem half0593_geometry_check : SourceModel.checkGeometry half0593Geometry = true := half0593_accepted.2.2.2.1
theorem half0593_role_check : RoleBinding.checkInput PartitionData.boxes half0593 = true := half0593_accepted.2.2.2.2
theorem half0593_source_rows : half0593Rows = SourceModel.build half0593Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0593_source_check

private theorem half0594_accepted : GramData.Row.Accepts ⟨half0594, half0594Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0594_check : half0594.check = true := half0594_accepted.1
theorem half0594_source_check : SourceModel.check half0594Geometry HalfCapacityData.lines half0594Rows = true := half0594_accepted.2.1
theorem half0594_box_check : SourceModel.checkBox half0594Geometry half0594 = true := half0594_accepted.2.2.1
theorem half0594_geometry_check : SourceModel.checkGeometry half0594Geometry = true := half0594_accepted.2.2.2.1
theorem half0594_role_check : RoleBinding.checkInput PartitionData.boxes half0594 = true := half0594_accepted.2.2.2.2
theorem half0594_source_rows : half0594Rows = SourceModel.build half0594Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0594_source_check

private theorem half0595_accepted : GramData.Row.Accepts ⟨half0595, half0595Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0595_check : half0595.check = true := half0595_accepted.1
theorem half0595_source_check : SourceModel.check half0595Geometry HalfCapacityData.lines half0595Rows = true := half0595_accepted.2.1
theorem half0595_box_check : SourceModel.checkBox half0595Geometry half0595 = true := half0595_accepted.2.2.1
theorem half0595_geometry_check : SourceModel.checkGeometry half0595Geometry = true := half0595_accepted.2.2.2.1
theorem half0595_role_check : RoleBinding.checkInput PartitionData.boxes half0595 = true := half0595_accepted.2.2.2.2
theorem half0595_source_rows : half0595Rows = SourceModel.build half0595Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0595_source_check

private theorem half0596_accepted : GramData.Row.Accepts ⟨half0596, half0596Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0596_check : half0596.check = true := half0596_accepted.1
theorem half0596_source_check : SourceModel.check half0596Geometry HalfCapacityData.lines half0596Rows = true := half0596_accepted.2.1
theorem half0596_box_check : SourceModel.checkBox half0596Geometry half0596 = true := half0596_accepted.2.2.1
theorem half0596_geometry_check : SourceModel.checkGeometry half0596Geometry = true := half0596_accepted.2.2.2.1
theorem half0596_role_check : RoleBinding.checkInput PartitionData.boxes half0596 = true := half0596_accepted.2.2.2.2
theorem half0596_source_rows : half0596Rows = SourceModel.build half0596Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0596_source_check

private theorem half0597_accepted : GramData.Row.Accepts ⟨half0597, half0597Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0597_check : half0597.check = true := half0597_accepted.1
theorem half0597_source_check : SourceModel.check half0597Geometry HalfCapacityData.lines half0597Rows = true := half0597_accepted.2.1
theorem half0597_box_check : SourceModel.checkBox half0597Geometry half0597 = true := half0597_accepted.2.2.1
theorem half0597_geometry_check : SourceModel.checkGeometry half0597Geometry = true := half0597_accepted.2.2.2.1
theorem half0597_role_check : RoleBinding.checkInput PartitionData.boxes half0597 = true := half0597_accepted.2.2.2.2
theorem half0597_source_rows : half0597Rows = SourceModel.build half0597Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0597_source_check

private theorem half0598_accepted : GramData.Row.Accepts ⟨half0598, half0598Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0598_check : half0598.check = true := half0598_accepted.1
theorem half0598_source_check : SourceModel.check half0598Geometry HalfCapacityData.lines half0598Rows = true := half0598_accepted.2.1
theorem half0598_box_check : SourceModel.checkBox half0598Geometry half0598 = true := half0598_accepted.2.2.1
theorem half0598_geometry_check : SourceModel.checkGeometry half0598Geometry = true := half0598_accepted.2.2.2.1
theorem half0598_role_check : RoleBinding.checkInput PartitionData.boxes half0598 = true := half0598_accepted.2.2.2.2
theorem half0598_source_rows : half0598Rows = SourceModel.build half0598Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0598_source_check

private theorem half0599_accepted : GramData.Row.Accepts ⟨half0599, half0599Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0599_check : half0599.check = true := half0599_accepted.1
theorem half0599_source_check : SourceModel.check half0599Geometry HalfCapacityData.lines half0599Rows = true := half0599_accepted.2.1
theorem half0599_box_check : SourceModel.checkBox half0599Geometry half0599 = true := half0599_accepted.2.2.1
theorem half0599_geometry_check : SourceModel.checkGeometry half0599Geometry = true := half0599_accepted.2.2.2.1
theorem half0599_role_check : RoleBinding.checkInput PartitionData.boxes half0599 = true := half0599_accepted.2.2.2.2
theorem half0599_source_rows : half0599Rows = SourceModel.build half0599Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0599_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0584_check, half0585_check, half0586_check, half0587_check, half0588_check, half0589_check, half0590_check, half0591_check, half0592_check,
    half0593_check, half0594_check, half0595_check, half0596_check, half0597_check, half0598_check, half0599_check]

end DiskCovering.N19.Hexagon.GramData.Block035
