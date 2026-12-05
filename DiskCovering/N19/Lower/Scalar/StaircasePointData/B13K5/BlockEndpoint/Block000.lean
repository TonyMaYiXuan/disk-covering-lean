module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (32 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B13K5.BlockEndpoint.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨1150, "w d01kfo5p0oo 1 7l79pyav9ved 1 22qhqh8qi4q2 1 rsyvyr0kw6u0 f jvkv02jxbd5k j 3ghetceacu04 f 9xsfi19ynoks a 5t31oe6x0kpy 7 4287oyb7uiav t \
e7l3y6qhtv7z 2v 6gdygxs8yr4i z -6bxc0y40i2uz 2i 1cczuj16fhmj 6gdygxs8yr4g 1 0 1 0 0 klt1s87ayvduij 14e9v4ltkrk2znms5ay2o ghs82elsdr0 1 7l0ha98p88ea 1 \
221kc28pcezo 1 s2bvmhnerj8p f jxe9ar9flctf i 4ft31306u67l h 9yp4ndmpsoep a 5sjzip09ihdh 7 559isw2rexi6 m b7sihkkt92uo 1d 631qozte1sr4 w -6bxc0fph4nlw 1x \
1jwacbn44lbb 631qozte1sr2 @x,3 1 5k4o4hy1j0ul -51z1662k5iks 1 0 20h92erzacg6l o8kbh5w59c1sldo36kg jmwllzxg71z 1 7kszpr8sw4ov 1 219tk3w28on1 2 \
scyfd0mbgna7 s jzfahpzd3mhe m 5cspl7qmpz5d m 9zpn8uzojt8p b 5rytc6ct3onr 7 648xx0y22frf k 9fnk3d764o9f w 5t4gsvzljhgt v -6bxc01xq2qo9 1u 1oz616uh9z0i \
5t4gsvzljhgs @10,4 4l79dq28jctb -2fs8qgxlrumu 1 0 a6y0sqxt37d6c57 5lzdbn13vtseya5wqiqdc l4guekljpj2 1 7kozmumyeqga 1 20uvplr3okla 2 sirs7rfmbh5c t \
k0iq8kfg1in8 m 5swkogdky4ks n a09d4a7q0rbm b 5rnfjtfbu4nj 7 6krj5vgitg6s i 8rykvufr10ac p 5p5nveiwn114 v -6bxc19i8jl8o 1p 1qws71067mb2 5p5nveiwn113 @10,4 \
3twfvhgfm6tr -3lk31e7jhbw 1 0 oqizwzz6gezk5 i6f8lvf3y01cg192dxc luo4sybna0n 1 7kmxaoiqqan0 1 20n53f1u98kc 1 slt6boihf9k1 g k136rulqsxbt j 60wvnfjfxrhc k \
a0jldxavegnw a 5rhjg8wyomy3 7 6stzg2888l2w f 8hjqw64xs1u5 j 5nduhail2ygc s -6bxc1dczougu 1h 1rrbw93te7ml 5nduhail2yga @10,4 3hegf2hf90vu zkgy16ud1ht 1 0 \
28h6fozoami34rd 1ehubwr9yyg3qkjh6molc mkj6ikspnc5 1 7kktfrp88gcp 1 20f7zjx83gmc 2 soxsdus5ryej u k1o58aqsci1j m 68wmt6sjvc6y p a0u2m5de690r c \
5rbijcx61mia 8 70se9dtx7lyw h 87xk3mnrxchr l 5lqngq9m4fr4 w -6bxc0g3o4p12 1q 1sjdeibgx8ow 5lqngq9m4fr2 @10,4 3ba3o89g425k 1ij4jeka1p8d 1 0 1nxxp9almk7oz \
1olesowqd5c4hhg67yf4 na30e97ycuj 1 7kio2f15tk3n 1 2074d58creb4 1 ss5on884khg1 g k29lq48we0ti i 6gw6q9qianrp k a14sv24g70er 9 5r5cst969vtn 6 78n3822ao5fy \
c 7z0l6fcrj6qb e 5k7sa3f96iwt o -6bxc0u4u2ukp 1a 1t94ctd2ybho 5k7sa3f96iws @10,4 3571w5wuxhks 2144rwkb5r2b 1 0 8yia7buyufspdn cmgkz6thqm0xn4vano5c \
nmqzw4wqtqt 1 7khktfpesai1 1 20303rd2tqfl 2 stsvt3che1bo u k2kirr9xgn4e n 6kvzivb8iqke p a1a9dvmyqbk7 c 5r284chyiuul 8 7cj4pnby4pno g 7usn61ox8s1p i \
5jhw27uy1j03 v -6bxc0n04kk9o 1n 1tl70evod9zp 5jhw27uy1j02 @10,4 2z3zixjm9q3n 2jcc3axw1xu2 1 0 hl0xc6k2tacr1b @30,1 nzchx5by6ct 1 7kgh6z3lcnmj 1 \
1zyu7gasft63 1 svgxdw6m2lzq g k2vkd8ohu7dc j 6ovungm37en9 l a1fs6mc8x3oo a 5qz28dg2wi7j 6 7geceqb42syg d 7qpymz7dtrit f 5isz81sdpt50 p -6bxc097p6uq1 1d \
1twrhplc9v62 5isz81sdpt4y @10,4 2w20puhntjlh 2sbvqivkp7yx 1 0 ky9nc4u151x4lv p8x5ydmzh81va9qlbcao obvluyz4v2n 1 7kfd72lf5o6i 1 1zumo3ni2w74 1 \
sx5tosel7yi1 g k36qj59gsw46 i 6svte5tnmmhy l a1ld9kmqeg23 9 5qvv4uah2rvn 6 7k8rde19dowq c 7ms93y207wbx d 5i50o8rdlqtu n -6bxc0g7u28hw 1a 1u7uiqe9o3kb \
5i50o8rdlqtr @10,4 2szirnkkhaoa 318igp51x6yg 1 0 1bxsqqfx85ndu7 2szontijxww7h52yd9d6o oocepxkgq97 1 7ke8ts3eokus 1 1zqdhmvo91bp 1 syvl0e2sgzex g \
k3i19x1xgi0n j 6wvwxi7lt3xy m a1r0myiyq90b a 5qsmtqnav83m 6 7o2elcx0meg7 c 7iz8wdqg359z d 5hhzcww67sam p -6bxc093m4373 1b 1uigs2zvdrdc 5hhzcww67sal @10,4 \
2pwan4dv3ztc 3a2bfarz9s6u 1 0 1kppf4jr890zb 1w635a0tnsi51o4ozy8 oujz1vr6pua 1 7kdoi452ve9v 1 1zo8a5izhq41 1 szqsf6p6noqs g k3nqdfc57kzw i 6yw0wqrm1dfe l \
a1tv6po2lshy 9 5qr07swym72y 6 7pyy3ajglafr b 7h4fgqqpj5ju c 5h6sulbmqfkc n -6bxc1mle8if0 19 1unltnffoek4 5h6sulbmqfka @10,4 2ms4rq3i9sov 3itdnatj97kr 1 0 \
131lojiquxdx9ub gty3yx3bnhd8uuhq7k74 p0qzhjd1j11 1 7kd434yr4zd3 1 1zm2nx9qd7oa 1 t0m7odwhalmh f k3tgm5yoe18r j 70w6gf2phasb l a1wqb2zc70md a 5qpdb0i88o4t \
7 7rvb01cxajzv c 7fap1tjwtjk5 c 5gvu9qzxe1z5 q -6bxc0plkrguf 1b 1usmwynbw2ci 5gvu9qzxe1z2 @10,4 2l7mmpxmovkk 3n5wn7cwm82l 1 0 2vgir1jpzcy4p61 @a0,1 \
p6xgl6btig2 1 7kcjku11k478 1 1zjwmusyr47o 1 t1huukx68ule f k3z80ewi0bv5 i 72wds77tnnv6 l a1zm07g905xk a 5qnq3b3z3t68 7 7trhfbxmog0l c 7di0n2z252f2 c \
5gl3i6xsntwr p -6bxc02rs2738 1b 1uxk4nxgarfm 5gl3i6xsntwp @10,4 2jmswam3v5n7 3rhs1e8qda67 1 0 4bzodhzn36265xv @40,1 pd3eq1uuxxx 1 7kbyz7e4uv8f 1 \
1zhq6x3afb5v 2 t2dpzgl3mnl5 v k450ka4bsqn1 m 74wn1jh8nhpq r a22ia525wdbi c 5qm2ko51jd3m 8 7vnhgw3mqz52 e 7bqd98b2bmqc e 5gakfpbuxmqt u -6bxc088gshd7 1l \
1v2djdoyozq9 5gakfpbuxmqq @10,4 2i1med71rde5 3vt06br14hkm 1 0 1aex5mpevulv7d5 @70,1 pj8u47kjjn1 1 7kbea9khmxmk 1 1zfjc4sz8tqt 1 t39t4155fs97 f \
k4au9r179fv6 i 76wyc8fh2wt9 m a25f4vilmpxl 9 5qker4b41evr 6 7xjb8e4mxwtf b 79zpy69njhrd b 5g08y2gjzl4z n -6bxc06yjzawr 18 1v737p4gqw9u 5g08y2gjzl4x @10,4 \
2gg1we92lzsh 403le7g0vww9 1 0 5y6oybd23czfhl1 @30,1 ppdr5jrdt6j 1 7kati0huizd3 1 1zdc2gf2ivtn 1 t464a7j4l9qg f k4gp4yx5a0j1 j 78xbu0obamse m a28ckhgkn09i \
a 5qiqmmnso2nr 6 7zeytb2psmh9 c 78a1t4a6w0eg c 5fq4x93cgwd9 o -6bxc0w1afwan 1b 1vbp83b9fb53 5fq4x93cgwd7 @10,4 2eu232oa78p7 44dk10dqabjm 1 0 \
1fvgxwjpba5bhb 1m65kce55f7bi8407myo pvi5z1hqzkg 1 7ka8mgx4386u 1 1zb4dxhj1mij 1 t52niny79r3i f k4ml5uvdn8pt j 7axrlqwa83ax l a2bakxfotmcw a 5qh278kw6xem \
7 81agb4o8wogb c 76lbybdy4wyx c 5fg895rjbavc p -6bxc0n5yh63n 1b 1vg7n1a9xtou 5fg895rjbav9 @10,4 2d7ljywro7xw 48mwehbbxqfy 1 0 26wgo65visiixs1 @20,1 \
q1m2y6kt3gk 1 7k9nnmravg04 1 1z8waie0vtdg 2 t5zevdo7zoaf v k4sickfgbqt7 m 7cy9t3ktaxal r a2e96a7q5vel c 5qfdgx1k56ds 7 835rt4dkk3yd e 74xjj8mpu6hb e \
5f6itwwi94zw t -6bxc0ggd1g7g 1k 1vkmivfswpii 5f6itwwi94zu @10,4 2bkmt4bx4a32 4cvmu4wc5er6 1 0 n5s657x4rnbp 2iw471d3jq06q869bxmo q7pibzphamp 1 \
7k92libmluc7 1 1z6ns70336o7 1 t6wedqhy6z24 g k4ygp55xawbv i 7eyukbnmc2vf m a2h8ckkyng5x a 5qdofo5uevdr 7 850xeia9djtx c 73anqd4b89nr b 5ex0jn5rhb49 p \
-6bxc02t6xp0e 1b 1voxxx33d8tn 5ex0jn5rhb46 @10,4 29x48kdhiiwq 4h3rn9vjacjg 1 0 c71vjbxklrcufh 82urtpypr40lj4k126tc qdsgh4pnxkr 1 7k8hg3joy80x 1 \
1z4euxqv1mkl 2 t7tm3q7ic02e u k54g7qj4g4de m 7gzi0wu3p2sb r a2k83v9k826p b 5qbz3gy596ml 7 86vx6d2n0u4l c 71onr82h40aq b 5enpam3o4bnf q -6bxc0fh2ebtw 1g \
1vt5yeda705p 5enpam3o4bne @10,4 28903t07a499 4lbb4z9qz6tr 1 0 4c38kfwgllj3z 19g23iojrv03d434nytc qjuxj7ztbcx 1 7k7w7f0l8yyf 1 1z25irj1ra8u 1 t8r22ccryxlh \
f k5agwbd7v7wm j 7j08a23pxy0f m a2n8g5olxlyb a 5qa9gcas9q6n 7 88qr7rmb9ynm b 703iu8fctq8f a 5eekz1v44ugk p -6bxc0fg2qqyh 19 1vxamj6k1ibt 5eekz1v44ugj \
@10,4 26k8j5xwgfs9 4pi9m4kefyjg 1 0 1ngrl0460hda0f @a0,1 qpwxsa2wccd 1 7k7avgvau62o 1 1yzvrnjeyx7y 2 t9oqbaduwiwm v k5giqz3k4num m 7l11gg27t1fx s \
a2q9dhjs2bxb b 5q8ji9t6wc1d 7 8alfln8t7jtf c 6yj88shi47vn b 5e5nhbsvnxxg q -6bxc0dx0v1se 1h 1w1c0g71jtp2 5e5nhbsvnxxe @10,4 24urh1xysbtp 4tonddvw5u9m 1 0 \
8zd4pe1vz7n2mj xnw7xu6nayqhpozgf4e8 qvyhih2dacl 1 7k6pg979xvrt 1 1yxllksi2bp4 1 tammwcvdj9g4 g k5mlrtmg1f73 i 7n1xoumdhmox m a2tavwt80plj a 5q6t98y4mxjd \
7 8cfyeu0vlut4 b 6wzr96i7hg9y a 5dwwpvxxzrrm p -6bxc0qfm9i1c 19 1w5a681xb63g 5dwwpvxxzrrk @10,4 234ip3abt14o 4xugp85t2ttz 1 0 i6k9nc6i3dm2b \
uapecgd6ko28qq33z7k r1zkxieo93x 1 7k63xsbscaq1 1 1yvb0j4i11hz 2 tbkrv0ozaix0 v k5spywng9ui7 m 7p2x39cdui5o s a2wczgbq4x93 c 5q52p9svqbbm 7 8eabq487si45 d \
6vh36i9a2b5h c 5docl7dm2ljk s -6bxc198s8v1u 1i 1w955w4wpo3o 5docl7dm2ljj @10,4 21dfr2aj7v4l 51zpvxaxku39 1 0 1m6hn804xp2l8rj @20,1 r8084g23fz6 1 \
7k5ic303feh5 1 1yt00k2s3zsf 1 tcj581va73gh g k5yvc5d8irem j 7r3zq4c3cmk0 n a2zfo2om9dpb a 5q3budr3ppfo 7 8g4jm9i4i2i7 a 6tz7cmxf6sfo 9 5dfyzqwcy8bc o \
-6bxc0grh1kfn 19 1wcx1h7idumi 5dfyzqwcy8ba @10,4 1zlfxogsa5o8 564f7kd4fja4 1 0 2me6i13jfigmbh @c0,1 re0fhiroq9j 1 7k4wn4ukn42r 1 1yqolktccwcp 1 \
tdhr222mplfk g k651vsmfgof3 i 7t55ronomeln n a32ixwb7qc7j a 5q1koivb88t5 7 8hym5t0fq4js b 6si34cd936rc a 5d7ru8b8fyq5 o -6bxc07dz6m1c 1a 1wgluv974p9s \
5d7ru8b8fyq4 @10,4 1xsg92d8rvva 5a8ky1ozvyjs 1 0 18bgks8z1u71a7 @60,1 rpzjibcnzb1 1 7k3ozjaa10x4 1 1ym0iksrtsfu 1 tffob4xwybpt g k6hiii8nx4eh i \
7x7sifnhcl8n n a38r994byk78 a 5py1fwtx54am 7 8lmbh893mgzp b 6pm2yyedxytq 9 5crwhqpgqybd o -6bxc0lkt8uyg 19 1wnqil8l9itt 5crwhqpgqybc @10,4 1vydcxqlzqmg \
5ec7d33h4m1b 1 0 7aw90riofszb7 mq11rc9vxi1ok1kbzeo s1wyc50rzpu 1 7k2gz2qujmwl 1 1yharjtdfuh4 2 thejxok1ige1 v k6u3va1xneoe m 81au411e11w4 t a3f1xn0ytpc7 \
b 5pugzhzyba8v 7 8p9g82zk5ftc b 6msxy6u7hlih a 5ccpto08529g p -6bxbzfbaolwl 1f 1wujjpooe3l1 5ccpto08529e @10,4 1s6igwvswg9q 5mhvathmw4gd 1 0 \
b657uram3sdoau7 @30,1 spmvaiqiilt 1 7jzzvq2muat9 1 1y7q8pt9q31y 1 tlf7xsnnz126 g k7jou24e7ga7 j 89i9n4c3bvac n a3ruf1273q53 a 5pn8ey1yzm63 7 8wi20ofsbalj \
a 6hermisrq0b2 8 5bkbs6m96n35 o -6bxc0xwciztv 17 1x788wx5o23z 5bkbs6m96n34 @10,4 1o8uuroxuebq 5ulh30m5rmm6 1 0 231minj5szfbrvh 1vbsfvodalxgzfdywu8sg \
td6h5a4gm1p 1 7jxhdlptgoc9 1 1xxz0itwvlmw 2 tpju1hwe57n3 w k89sw0y02sya n 8hrn06c0846h u a44wg0h01eh5 c 5pfuyudsibuv 7 93ojccq5eqwv b 6candac5yvaz 8 \
5augfvqkw2cw r -6bxc0g7ilo58 1e 1xiquebs51o9 5augfvqkw2cu @10,4 1fqbtropahtj 6amq2nn0flwz 1 0 2su2x7etgm7r 6252vah1bc0g5cf0sn4 unrutytcebo 1 7jsc70fc4ydd \
1 1xdwcyxjcmb6 2 ty59dxy50zzu w k9rmrp57r172 m 8ygxkcs3qpal u a4vtduklvilj b 5p0pfbi4an9p 7 9hvhvfk4nlig a 62tfy1us2xql 8 59lqjfai3q95 o -6bxc08iapucu 1d \
1y2k18jlp0ea 59lqjfai3q93 @10,4 15w3bg9o85bs 6qgdezn2ylcm 1 0 k3rh6627rdi8dp @n0,1"⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b13k5 .blockEndpoint ((StaircaseData.B13K5.blockEndpoint.cells.drop 0)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B13K5.BlockEndpoint.Block000
