module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block011
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨8064, String.intercalate " " [
  "g 5v 5k 7v 8w 2v 5k 1df 18g kx m8 5t b4 33 1 3 gjdgxs 1 hrwv1f 89oqgw 1 1 5yc1s 1 1 @9,1 3 fcy3f @9,1 2 j4ldkh @f,2 @c,2 6 1 @i,4 4 ls71b @c,2 62ldl \
3b2ozk 1 vk3x 1njchs 1 s2qu1 @9,2 xzrp7 0 1 gzt6h @l,1 7 1w3c9 @f,1 4 1fp6yb @r,2 2wq9 gqte 4 @1c,4 0 @3,6 5 1 gjdgxv @9,4 2 0 1 3 0 1 6 0 1 c 0 1 15 0 1 \
pvvzz pvw1h 1 td @o,2 1f 0 1 j 0 1 a 0 1 7 0 1 5 0 1 4 @10,5 2 @3,8 @1u,8 @3,x d 1 gjdgxt @2r,g 6 2d1x9z 1 8d7cm 1i4hwj 1 dzc7xu @o,2 1i @x,3 vc2sb 1 a \
@x,3 @i,2 5 @6,2 @2r,1k b 1 gjdgxp @1c,4 6 0 1 u 0 1 gjdgub 0 1 16 0 1 d @f,5 @29,c @1x,w de56lx 44ud8g -5ph9b 117lb4 2nokpf @8c,1 1iv2zp 0 o5rip @84,1 \
j5tp 9awbs -3724r @4,1 q 9 @c,1 34vy8ok i -1bjv5tba9 1xom0wxog r fxebkuf52jcn 1fuybkzaiq5fk 10 -1bjtht cyqkw8tmojcw 19 9h3ns0om1uz4zwb3m6dpd6hmiv7r \
2szk20oc4918fpl9vlougb1ir2pfcw j 6gkyuivwk7hv1v 16j1g7tkyzyu3k s 6016htxskv5q499r7f vnfdt7vo49ale00sg 11 -42k80zin12jr 7wuugayx12bnci074 1a \
-yef83ho3ve8w4q0vhcvlthqhshj4ehtcn9 1pmtwbyx1eira2mtbchaysecmcdl90qj474 t uvkkssz8s5g5nohf6xge4el 4jl99uygkcztwahiqhedrh4w 12 -q821yamk48m391hn0fmdcax1 \
19fwkqlklnlyaywv7ctztmrcw 1b 5iqlcufjdyzbsp6ty2jyxk86ujp2adcccxfuivn9 cfz9cu725mqjaxexh9hjsu65gwdzo6an6izwytst 1k -1dtbeg9pwyuijbkbt22o \
3tdufysp1m3wuth1vuyp 13 -4gq32kryd5sskvjqhajx7068xxpovghvwludx a4lp1pb83izgb2dosqx28qr6jraz8888cxb82 1c \
5sczjgjenuq2u5ktfucf81jjj8g5ru65abef6vbu40hv4ylxwsela0 9uzyx6bnydjakyjkyu7085hgngo3750nkyx359emcg11a08qjk2xkp 1l igl1pc8lxrdgk303cakmn3mllbeelgarn5s0 \
52auiunm1rhq5j6uedgj4ddl9vnhm4446gnm1 23 -3m3av3fe27ozr9o1obst4ciwlt9m4mj2uv4sg 0 1d 131a8kfx1b9sdcmr7d9d0mq2w6w4d7lkg6r1c5rfu1lsgpsxrwrqct6vuv4vwln3fo2 \
4yaf9wb2mbhwfk8bxaqlv3apg9piyay3n69sal1gjdn1eh60ymsdb9t1930x3894zx9 1m -70bup6eu88helyyw3nw3ncolru54bznvu89crwh2o2g878y9w \
uioc7duea1nmcvkuuusypisvnilemsmpn623j2iwfy9ovqi33 24 -8bk6zzqilfswonvotauy419ee51nzn3fayurmncx53u1byhvk 0 1n \
101b00e7p4uu1utcdl4tvlsnxtu7880drhhm9jb2buzhte44apyyqk9p16kvm8ft58mtpozrl906qukz56npcxh1dbmsx51aolc \
37foymqc2ldjqq3q3tn9il19qederu4snntch0bymo9ktl31xwwvqkiw7tbs1vgv0aij63nu5y2b674pf4bo015t7wpxmhkzudh 1w \
-2uuxds9nx3002o7duhg5cj95t8hx2h3a1dkl63iinct9sll1x4ptpoasnmqcca6febq40w9rx2k0tk8rabp8bcdjfncmfy59o8w0 \
4d4cz4xufj3fvdj2j7cnyamq8xk93w0j07exz5ga4v11c9p5n5sr75xpumx16jty7eb83azg23d57fpelkvvo1kwrrjarlxkscc5 25 \
-cg29a86g6xrxe3pvwr0agp2kwimmnjgklsbschkyksmd2dh2qkw2zmvv40sb3zjhf4rsy0dfg4w42sfgj1uv3kppi49i1ineo 0 1x \
-np0s6efkcu7eq90uf5gxiwe7kctybzkpib5mxpi2zjcrjajhvybhs089kpfbf5t592or8dyz2xlsnd2lp8fjmdvy6w6kru3wt674p4zvx80 \
p9xbnh5vn85x94ixtpex6i2ok789reqpg5qeqc3trwifnlvrc2qd9jk5kxgfaqh9t5zwzphrsbfv3ic4bs7e0xjswxc6u5j0i3a2f18dnyt 26 \
qiwmqn108ivcp40faladaj7lgy0h3o1ktbs79t6osqanm8kk7q1ee9umh252gwtj4tlegsfgrpfvgpkej7cg3c49gdybh9j1d1y0z5dwcqo 0 27 \
-v6euyh5zkfrytqe8pwq28cpsvdq5ohqif6227ddnx1mgfcawcm3jtqc8tskin2iox0rs09hjzw5rs13ha5yizlg896tneo7qtjzfu1aa56ic2qdxc \
1cq2h2lhug1181df5wcr3n9mknyzfi9ret0eil055nv1u128yxvdd5hdd3sa6lza2dyar5yxj26pm9eio8ym5x5q1dijdkvxawj96uay4vwpihitb5 s7zk65 @29,1 1wwa9pmq1z87 \
2vpwn5yl1gav4 @18,1 r4vicy9f8u3az9g8dwxs @11,1 1ha13opdooseqhwkjn37n2k6nipjj2c72za7ls 2jk10m5j6u4yv2mqkkkew4kemyjs7wdw4xi6al7kpbut2n7i99 \
n6xaj4p2vl74ttae86tswnc8urg9h97qihlrz947g9v5r91dkw @n,1 \
1ol6toq3745gn3hcofuaq59pog8nmarm2grweombygul2bdixy2ygoyyu8376qwtopx0eavbp3x12otch135c6s3kjy4xp022pkw0 @j,1 \
5ew82xzj9gpzowoeipavbvrv4mjbpwu39czcjcvxhj50lc5ihgxwvew3tvfioy828gh63pkbxm1g2xdbzb0m2ol55f7t7kfkeztd4a7nwdp41z4 @f,1 \
3hozv0khv64lsmpqnlbrnkn16kg7l77xb3zs1b8ajix60qwdbuc51ju6v2x58abugc7hmah2kpb32fmkj5srkuwnel2clcs0gwzqp3jyuocp6afyomi4n4 \
vguycmh3m2rio0rleouzzy123tent8iidsuhgc1fycq1ajxjh4tf2n9ynhpnwt2tqpccdvwxsk4y70evue4lh9zun50znp9xzvfug1mn0xzrccgyj5jn900sz \
1zza553cw9d0cd4ash7di710a1wcbcfzvsp3os3pcjrtujsvkgd4ju7k79i1z42129rgtn1ofd9ydp3hqx55qg3wf3o5x3zei5u4t0ijxa669yf2x98bcqpnb1bojk 5v 5k 0 1 -5kuhz 5yc1s \
-fsik1 @b8,1 or123 @37,1 -13hae3 0 @cv,2 0 1 -eha4dn @8,1 -1djue7 0 e2isb @e,1 xsrrx @3p,1 ycp uv4 1psp 270g 0 1 1vu09 1ivb4 c5i9 dpts 19f7mz @i,1 \
-4b2xa7 @e,1 -f9y9at @4,1 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts 4e901md4mfc2g9p \
3ugxv59749uqtj4 1izrb9ovcd1r0bx 3j2yaab8l7r1lua 1bhlnx @4h,1 @e1,4 7v 8w 5v 5k 1b 2s @8,2 @c,2 5b b4 2d 2 b4vad tro8w @dq,3 2 @e8,2 2 4cxv9 @1p,1 2 \
2rh55z @1c,1 @c,3 7 1 0 4 5wy3t @dk,2 x38tt @dz,2 5x0kv 0 1 gcwln 0 1 jnk9l 0 1 9trrf @f,1 b 29wman @f,2 29wgux 0 @e2,c 6 1 gjdgxo @9,5 89oqgu 1 5 @9,2 5 \
5ighn8 1 4ukxg1 @6,2 2x74uy 44ud8f 1 7 @9,2 7 @o,3 @9,2 1 @9,2 @r,3 @10,7 @3,a x 1 gjdgxq @f,b 89oqgv @9k,4 7 @i,2 f 0 1 1l 0 1 89oqc7 @f,2 2i 0 1 e \
@ah,5 @l,3 2 @f,2 3 @19,3 @6,2 @16,4 @1i,c @3,d f @cb,3 @c,6 @f2,6 k 0 1 a17iv4 0 1 6i5y07 0 1 q 0 1 9 0 @hk,4 @ch,t 3s4lsp @6q,1 -yoqv7 @64,1 -2gl14x 0 \
gk43 4rgu8 e0mlt @6,1 4cubr @73,1 -3r6dp @6b,1 k 9 -tj0dn 5st0ht i -p3i2not 25c2uleo r 2pnup3002v7p 3zvwhuexlw5c j 31h1r4v5 21gxed5vk s -d4j05lhi7l1v \
3sp06uupu4lj4 t 5e1o97fcivyxf5uzaef5 8idn6xwvy2hgbq5me4rs 12 -l6v1y7ow0j30yyo 4ko6j4i1zirxob85 1k -p0f78k2w8ljz2tc 0 13 -smp90zv6455gi7gkveeii216g03rwg \
d93bq1q6t2vu3x8fcp5dtv3wr6bg59v 1l 19irkt6i3oep858h9jv8afp02nai0v7k 41s0kyj02vvq775kovon84i70axhxm0h 23 -1eufbgg84p7939o75ydzk8t5113y5szk 0 1d \
-4cs7584uxwi883156librp9s2gpi2mp8mp1y l9zs9il6afy5p646nqr5wgwxlpv1fzsd7i9t 1m -13ribkk5mtldprabdq97t6zs3md2cgjpamm8 0 24 \
-im7k7yzwl2s95lvouxkze6o6svvwzqmjocg 0 1n -d2fc5jdohx2lmirfkvorwfo2qyjzvdv5ywez394w omkridvpm3o2h4lot6ypx31xwdu87d0f35um4s0xt 1w \
-9o2i5vtezhdz7faf452nkbixnqmd455fe1ry7u66j 0 25 -9kf8wh929y8kyy72s80xsi58o4dtbn36q3n6rfoek 0 1x -5blgr2s3diqhzr6jdvfa6xy6k0rzw7mh2nle8ttued9zu7dwgtkr \
5uzmuf12n5gdtkzycrgvmorqxmq43nel77i79om4chytm9vxr547 26 61qbd0bub39rubfnl639gvszz5xdqnt6j9objc2dvam1t5kgjmdc 0 27 \
-2iitd2tj0wsnoomtq7p50shdpxwoqelw1doke60fp4e4w0q8ht8piehlosy 49cnl3jahtl2fsxyrpx9ktwvwu4un6n6ni3cylcn8sox60kelfgsqfnad0d hef1hf @1r,1 22dzm71 bznphj8stog \
@18,1 ci0u98oom5cyh0qo @11,1 zx6hbmm9kydzizingg9p4xyp33bi6lfk @x,1 6368hfvadqkjrd4idkonc9wkzqgkn70gyyx34 @q,1 9rw52h3snkq172zfcsvbj6ume5hkfm9hc8pf64f37k \
@j,1 eajfofcf3gqp4qc2lkqstdg95tj1rs4yqazg5xsjcwb8wv8f0uuio @f,1 b4r0mug6azhaw9i7xp6fn5665mok3j3416kv17f7m2uwcq7gvf5je63529empkw \
7435n0dtxaz5k4bb9wrbz1t0myzo0hgp921rz9aqf9orwmczfib0ymc7966qfqo6r7 g6joalpcp0l6ku66svfz9nlh6r4buwgy5sxdnb63jlsu0tiquficno6z17t484wk5tjzsw 7v 8w 0 1 \
-3n2pun @2f,1 1891uf @2j,1 -w7la9 0 @4,1 @s,1 kx m8 0 1 -254h17 22f6m8 mbsr 2z60w -pzkj @ar,1 3538rr @g,1 @bl,2 @bp,2 0 1 @bl,2 @bp,2 52t83 @e,1 -uudfv \
tro8w -1w7fyp @m,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 3u3vuqvwoykr36fa1 \
2sauw3gbav078m9ds 2wtc3xf2nakudswof @7,1 5ntu27 @41,1 @bd,4 @bn,4 5t b4 @a,4 1h 2s 24 2 nnmm9r @pj,4 4 zv1 xhms 2 8mh1g5 @q4,7 5 @58,4 @i,2 gc7pn @o,2 \
8muz7 @pv,2 9qusn @6,2 qy21t 0 1 d400f @r,2 58trr @c,1 7 aycjv @c,1 4 2y1sr ilsnk 1 2lsz0f @6,2 @pv,d gjdgxm @78,4 5 89oqgt 1 4rzsvs 0 1 3hoxke 0 1 f \
@f,3 @c,2 3 @6,2 1 @6,2 @r,3 @bk,g @9b,5 @od,6 7 @92,5 gjdglg 0 1 9p 0 1 n @9b,11 @3,3 m 1 gjdgxn @b2,7 7 0 1 1a 0 1 3b2oyx 3b2ozj 1 s @i,2 8 0 @ng,a \
@1i,k 10b5i97 @4z,1 -3i46p tro8w q6z7 2bq2y 1pci6r @6,1 7m8tn @5g,1 es1tt @5l,1 -2dk6v @6,1 q 9 2l4t4w 12xf3t7 i -2bgcske9 46g44akg r 8gt9fxme4ylr \
hvsx1tirqu4g 10 1iqga5 0 19 jps9o0opezw3qcx6g366vdb5ucrrb3 36wscvqapf1jiih87vncxn65vw1nsmww j dqmkpy9z55a3 2xfp1oj16iqa s irz03ogr3quh0qzbp \
4cxnby2gl6u4y5og0 11 -1yglkcqh7zdh hfqlbs9ucrcjsmps0 1a -6vv839mnoclu714ovgjsl5gvmsbpjczf5op fr7x0m5jistc0f8p0b9gbwzhp00rojtma50 t \
w2f37m7qg6ql214p0c9azi3 7o2r4o8v091gp3rrxmculjhg 12 -2j3vm8ktcckljyn888q0ffwv 0 1b gxxhoslhkgweus6cuyekpfco0y7p5p23hevtxt64c7f \
1d9xx4wu3rbxw7rczqq9wdt83wbckupq3jox6ufme5dw 1k -ff28z1ds8q7xujgizt34 157uiyj6z2q8pbthho5fh 13 -1inpy9wjhfcyjta38i2igtjeraakv4q60rs01d \
2a5vadtm5tthhcxjl06h0szymgj33pgvl905dw 1c hnfkmiu4ibai6y6kjyxkubxpsimte3fz832zmhkseyrw8bjkapijtpnk \
qeanx5bn30qa1z1xwkznatpulh56q7nyp5g21f4deydioen9jw4omrw5 1l 2q5if8bnm5yyadey00xij6iq89o22l70oydc0 kjgtlgejggddc8dw91m978znm4rrxd7wb91ch 23 \
-fjtedbb8ht90eug96sm5wwr7tybodi799szk0 0 1d rji3rup60pzkbgxg958sc2lp6o9l5c4a2ug0zt6gjq26r3fjbybxtjeq4cwtqdvchug0k \
332fh703nubimnmm9n1r8spolow8hxxxe82s6mn359opi01jolh74knmoeivgoqzgyyn49 1m -3g54kn6d9jhvqybczayjzybsu7q9n2h7894t61djv5fh91k7hs \
ha9qzlx7uwcrtz49hi8bxuxby6xbe1dk83njbdup8n2iue7hu9 24 -60h3dwlxg33998hpjyhdufynitlzchil8s2yrtkngc4fo13l34 0 1n \
5cg6cxk0u1gvufz6lc000knizhjlxq1qftztbobt0axylmbmrcqusutxy7o68m9xxh7cziyrymw5a4p34gk0cpeoykxc85ruylq5k7i8 \
es55n16colbyj8zq51qmjszitiqh610r8107a3y0asrxrcwa0q0iyhtr2o8swsk0bvg8na334j63hehi1bejc7yfld8nwq2f8bsh3kmj 1w \
-a59fb51ia7cv8wx2clnn2pekwquj74ojcvo5jbgq9k1opjgwibz9ulieoht3mne10isfdna57hqu2uk6hcka837sjbc3be8gwm4fdvk0 0 25 \
-ppgidki0wbqdlozshpwig778qwng6wh7sm169drgwghig6wujhaacogosbojsj85yftej2myxaxysv3th597j0w2n4ox2plmyzev4 0 1x \
-lvetsgwbt0mio62lcfclvyhskhsobv5bgaoplp1w1vvpuq38llf4wo48s87roh7nusqifaq12rqtvbttsadnndpafw0ae57h7bpq22msp9c79pb \
ou6fqj1mfn3abcfvhcd3s7nmbypzs4huanb35fvpx86ma6c5thp4oz7peupd3qf6vyrb66c5obflbtddxwnr0c3mkzmcjyplki04p1d8pd826f9 26 \
nstovwhvr0wj3ph5c0yn4vt3r2h7bm74wnjgclqh15uwyqvtfmb3t02tbu2e6w9twos02zv7evlfavaoi7mi1wntfthnbr0eap0s94cktacdrs8 0 27 \
-15oa4b1bjl6abss2r62c7w5mc1k7ekylbbrcdrs04xmbesoxr50yejvpilzl49y6u7mituodrwtjk063c8pakek3g0ew39rnhd1inqmg9bgjo88uw5mw6x4 \
1y18r822c35iyx6fxwdbz52yr0ctgy8l5guh41svqmta9a1fqs4t37kcoitagycng387q8fvidgiw5p7da521208gkbk2zxv2ujfrlo3mnlo0nqle631qw1 7sa7yn @2d,1 iz83whtqdg9 @21,1 \
@18,1 5wm6l3c8nnf166xdek3cw @11,1 8zory3kdbl4kr2ia1c8fmrqunmxegxkawuuww0 @u,1 585e9g9bdy69021hds31tba6gj38jy25yhzd8rvnwbpippefm68 @q,1 \
686he7h2wv6dk043nns27orw3wga1j5952exure1mpi04528gr1nmke02pke6puunk9t0s9ej8k748gvux8xoii15erhuf5p6n8j9tds0 @j,1 \
80s7yg3p9717h00iyli3s1d5p8sekcf23ext0wzlj1f2souu6oesj4mpc85rpfzekpxntuz12kzrp4l0qoct1e65yi8yl54ibd732jvtclrixi6hvy8 @f,1 \
58pjuksj0x9bxfld0jhjsmquyswcdp89pecyd4uy5go10sbjivy6q50r01qym9m23ttzmg6aisy0t6zguj486i0dd9sfm1e89vkbfh5h1irbdlqupd0jdan81s0 \
1kg1sisfjuezs4zhmes43ew2642tu4y1bjhavi6ikvbqngxk8sba4c92cbab8d3ucbfjdvi4nadukbj0l2em1gcl5ol8vqkk58otzn63au2she5odfx6oqgutwmye9 \
3p0t0kbghdpbikl9nor3ya4o36vw7if2niia3t8am63yr3ipncksdq29ehlgztpfpd485qc9rain8ahrw47qr4wenf69jig0d23dce8qx6kymkzpiqifizuyo8ks92q268 @be,6 -mbsr 2z60w \
-14l2i3 @31,1 -mbsr 5yc1s @be,6 -1891uf @a,1 -72ow1 @ai,1 3bwnu3 @3d,1 @be,a 67qnj @i,1 @be,4 -gnah56n30x oiv82j94b5 i0b4xiudj4 0 2lz9e81t5y7r9yl7 \
2te93rii4f2z7728 7txs6o5fhun9tvrl e2z9itkim3evzzb4 6zjt3kftb41af8nv 5msi7j108u5yee4g 489g3j9lafw1el53 afx1kw78nsv13ucs 24qqht @zv,1 @b4,4 @11c,4 5t b4 \
@nb,4 1h 2s 34 @11c,4 10lda7r @az,4 @b8,3 3 y47vn 0 2 hqaqyb @c,4 @11c,7 4jic5 @be,2 681bb 0 1 9ano3 @x,2 609ml @9,2 6xk8t 0 1 ynt5x @9,1 7 6jxtj @o,1 4 \
kr037 @c,2 2vqdab @bh,f gjdgxu 1 1 89oqgx 1 1 5ighna 1 5 @9,2 2 2r88tn 1 k @c,2 2ia4n 6x85f 1 3ikf8l @f,2 1h @f,2 j 0 1 5 @f,2 7 @9,2 5 0 1 2 @10,5 @16,4 \
@1l,6 @1i,3 @aq,p @3,f d 1 gjdgxw @9,5 89oqgy 1 1 44ud8h 1 7 @c,2 4 @6,2 1l @6,2 3mowm 3mowp 1 21 @9,2 17 @9,2 9 @o,2 5 0 @o,4 @6,3 @x,3 3 @19,3 @16,3 \
@1r,9 @1o,6 @3,y a @ft,3 3 0 @13x,4 2df7ll 0 1 e5y9a1 0 1 o 0 @fk,a @11f,15 1c4kbz evu4g -8cawf @9x,1 3nprcx @80,1 3jxwv @lx,1 ofq9f @8a,1 h07pt 0 -30oln \
0 q 9 @c,1 34pn7hq i -2pw5yaw2l 3v5frgznk r 2xlgv3pse6ap act7dh0qfq4g 10 -1bfkyl cy0i7u9x1nnk 19 802bl1ngxqhy0qrlxmeg1ul9lcye73x \
1o2m9kxzcnli5jnnqinb9ve9wu134mgow j g1ynnzqiazqlct 3wira24c49577k s j7ugmu7yv72xqbt 3p4o2r2tqmzrpq8 11 -7097kkqngjr teurv9iymrh3afg8 1a \
-rwy3u6jowxj78f8gaspykx6ow84n895d8cv25 1onwrss3polwvmdz8lgdtuzcdk73y9fae181kw t 1kglydj18mfr59wi7j5jw12bj 8jjv2f2lgxmts7sqp2vl8v4kw 12 \
-2fn0yfl4fknoo2thlydxclo9x 49rxj7jaqgtew3wdcjfsmfkag 1b 2ak33ahwucndxq01zfj6cg3ch1j2vvnv4skueew848red 4yelzqwfv43pwpkmslfxpzyrrio1a9f8zr5dx6l26kecs 1k \
-45y4dd6g2hqw6n31uhq0w bh96klrk6egh22rd8yvvv 13 -6qn7nsd8izs92hibuyoijnjox52kxwea4ccpey f70uw36zs2cny45kj3s4ns63lxlagw781d1btl 1c \
495j3m1fqx0d2twdme7lncypd66erwggqmdsbw6moxyee1nvc4qn7sbh8g 71ut5s5tsw40159xm258g703ckmux8hrdtvzou8z60qbzzodns7mnx6ipl 1l \
1jcth01n5q4njv048fzghjv325mcoayhbvfaww @6,1 23 -ayea2789fz5wqcjhv0znaovevs3zud8xatvbb4 0 1d \
ibnnt6v86s7fe6jldgos1d9a6r1dx3n1ggz8zl0tb2kxu5ytugirpclfe3glfznyfbmheh 29brn5k3amz41n7flj4y7829mqib9780k20wirili3ygyur2qopverbpscuha8z6akfrdgv 1m \
-7ztlfp2ztpmu9e6rnj7qy7wfw9gm0d2x5sw9bqt6wmzryj38hg z1sas55pl78jpm32bqrper6e6yf8t0p0bjskgvd7ggoc61nvnn 24 \
-9huoncaaztr5cu7hjh6gr7rfwnufxtl7ujrw4k5eeo13c2cb8g 0 1n \
8l6yxzwbndr3v2etd3ewdci1c1k8hlkp099e2tch19k18r22eluwk32mfpcr2jgudak0mf1wt37be0y4iralncphjj0rccui099b4kw74 \
rr5rgf9s9x0ylz6k92nz3yudi5hdzexeigvdzi7z3ca2xxh9640wun5jqryieo6vhvrvizlysni35nh1wchm9brt1pyt2rd40875czbun 1w \
-hxynl939zszxtjs1735jm9sc6jxkb0u88vk2zkpduzaa9g9sq46fvxbrm7r2fjq7h3zegg7x5snf5xzgfux97hv6grk9w4b0eokmq4tfk 0 25 \
-3q8ndlu6b3fupdog1da26uzmel4zsdrm901e0e9vj1ijl8itjl9cpf1ejoc4suxgpr7oo3szi23sg64nyg5oas9uci90s3pnhf8kykg \
2b9had9tctr2vtxjor7zxbwj4igg5y8s7jem5yinxa0u8tsfric2qjxgn8bvj80kmhnbmkytwdyi9gyf5p1gurzbf55wf8a3c0olg2xzjx 1x \
-q0w44ltaa7t11894m03b10a66uys01zxlaol45qdcgu0b4jy2s3lh1y8rahypito0j7bp6k0e1lxbli8x4shtu3ex0dmv3o26khquiazucrvqof \
s3sf0746928ydd3deh9fy24zrpp5l8c0l2wydwp0kqoutjmt5i8x3jtc61klcr180grdrxf4n6fkilwqgxwexr4b1518y3jqubv3qnkmcawnnus 26 \
lb5ywg4d0eh4a65n4bss3z6bflnwqh01och559lv4zzdbi7fb0hnobgdb6b48he71w3g6p0gy08ndllvza46ptr05kldsc36zhdrva68ov55p4y \
l2ub95c4osops0tj1uy2yjlqts9v6x90ft6psfirfk0n45q3v4ootnv04j6g0k9x0ckjby2chdtodyfjupfb7bc89urxpknt4qwbszogr86hqw3 27 \
-6jz44wope17rs0twngqmczalarr96x67ej5hzdln3abxdm78vu6f7da4icau689vhqweteznlxo5svqubnu17sokop0o2xfc0nrz6183jxdwe4wkqel3y4 \
acaavxsh52hbf965d8qweat3xgsyjtqx4rr1fhcn9dz65ruk0mgojzj1xy5ih21lkpid73ygnf46nwn883bawm3u76ak9dfe161orxfi3mfb5hmke6i0sd b9riqz @ak,1 35tldjptz4iz \
2vk41qq7cd98g @18,1 27p35z0peycg6cw3w6bzsw @11,1 4g9gstpfgxgvm4t5aog0ovk3b6b8v49r9y56osg @u,1 8p5yd9o0aot53r8b054pn3empw1bvijw37himov8wfft7j5yl1c @k,1 \
tmze3qe5vs8l94lguwu5sv6h1hr4gh1d6rnn5ti0hfv3z7tccc17120hio0427n53nik2qfq008vwbxuhg31fkgzwhys9vh8e4r5942br4 @g,1 \
7ct2l6a349u8wt7tnxkj5f7gz7kx9plt1u626s79sbwchebxwmk58c2munl0iz6t5k7onfy2u2mx6twdqj8m197d7fa3l2qy9zzf070exwfstg0upog @f,1 \
qovyeb9hslvntlrf4nxthv098bzro0c8lrc8u3ykpa4ln8nk1z0owc9e2uwtbsfkil5673h0b4ix9xwqe8250ccysfgtl68b2znb5ds7ep5ps3k8rzqf77yrr4 \
3e4m10pbuoaniy0kfce5qqop9hawwric6uucbdgkw8v2nhin435wekhwrhqe4jnhpyb17yha9z8wn4t693c6bxfaereor3cjzriel4p7pion8y4g3voe2ob3nhqrv \
7uufvkvmr7tuyl6vhbwdhsljkgcvhn22x8cu8td0qzdv9m5zjdx4ny3eon445d7m12lpsef5iubpxchkxzk521az4mnngqsanxeevwfydnv743t1yq2jvw4j5honwdrls @11f,4 -feszll @33,1 \
-2x0a0n 0 mh8dh 0 -d4j93 @e4,1 @11f,4 -76lqkn @3b,1 -113env 0 20dxjp @g,1 3j78d3 0 @11f,a @ee,e cqtioei1xtrjglxn b9l0f220hobwss8w @ee,4 @e4,4 97 @ea,3 1b \
2s 7v 8w 57 4g 2p 5k 3v 0 @119,3 1qywkx @116,4 2 4bswt @1fn,2 7 @c,2 bnjk3 @oy,2 @de,3 @ez,3 1 0 4 @5z,4 @ek,2 bnc87 @c,2 je1bv @et,2 64k3j @6,2 gdxfv 0 \
1 gfij evu4g 1 94md3 @11r,2 2aes13 @c,2 2aen3j @11r,d 4 @1d2,6 @q1,4 @f,3 19sq85 1 1c @f,2 gjdgjw 0 1 h @1ct,2 15 @9,2 h @98,5 6 @9b,h @1d2,1b @3,3 9 \
@ft,2 6 @i,d @gn,5 @gt,3 @hq,3 3 @9,2 8 @9,2 b @hn,3 @6,2 1mtzcq 0 1 6muqxz 0 1 3j @l,2 m @c,2 n @6,2 7 @x,3 0 @i2,4 1 @iq,2 @iw,4 @i5,6 @1r,6 @26,c \
@ie,r gjdgxv @7f,5 @3,5 @v1,6 5 0 @5x,4 l @c,3 @1m5,2 7iju4e @1m5,2 90tml4 0 1 2d 0 @1hb,4 g 0 @1mb,g @6o,1n @3,6 1krob3 @c4,1 -duxhp @e4,1 -54n5qd @a9,1 \
c8vo3 @4,1 345fp @8,1 cs7qd @ai,1 -9ka3 @4,1 m 9 -8108z 1kj386 i -3p2xov3n b5amgn1c r c78h16muyeh inyq4g4xkio 10 a9udch 8anflz66x4ao j 3jl1tzgn 2r6o57qj4 \
s -g8vm2jl9a05 4m31vbp3anrk 11 -1p5m5uzt8g7 10woeylkqda4g t 2sbx9et1hxbiugs0koj 4y7nfiraem86rnapqlf 12 -qabt1vd7h2hch0d78kx 5v7qfq8cbzodcrm166ps 1k \
-ghkts2jz5hy6nls 2yfeme3r8pta88r3 13 -g79fg3hn0nyy3d3jlcmm0sejktwasxl 3hq3ytfb281qces3gjs88v1r0tp2gxkw 1l 1jrcw6cgx523h3lcc0oeur38idb67q \
4f4cw946or26wkyfmmsexpsnihc1ft 23 -1heu1ljcvdpy3i1xwx4m7w9i371of0 0 1d -77k4fo10464whsw233f68wy2egi1s1q5saxils8arif4 \
13a0f26mmcuuanc3yg77uxtja50jtzziyakrqdxnovzjr 1m -18upy071i6cjri95g7ujee17ikieg2ybrtw2nps120hs 0 24 -6o7krnmdlwfoqhys18s2wjlzjs473xv9mmu1bcl1gqo \
4d41o8qihffd6lcftssvfra54k27bzy3t6b2xjqmrjy7 1n -gbrvyurpbzlxxhe4dogk3o1xipoamku9a65c0ym27wqp3sw 1exoaigmosbf296qts2fjpd43azu5kapwfh5qja76rn4kndw7 1w \
-hvnabsc325z6jwr1qeppmd6w9ztftk0th8z4pwmbzy0ph7l99 199xlces6165e05zugy5tijnmxrusy1j0tr93l52e0kk2cscm8 25 \
-8s35bt43ozjf0noklnmm436rpelvmcil958pepiuq8otsxb2r mmyso7e30l2p02zx8h2wr9ttgvxeh0rievmjskj70aa16e6b4 1x",
  "-gb3dfpsxo35h8eztn0cqv2pz8z1am2ng4yq6a6qltrhsz7wok3vf88qnc1 i7tqxgosbiavsa6c5kshndntdcjtswt5khm4a9g9vzkc4q8vk3277wcukn 26 \
4m4n7bbux493ee9iljabhp02pk5c0u1ys2k0u6s5ggtkcp5rv6iws00ltk8 4jyfqd672vkpy2jl1e74eueycc4yg87ae4ej2kd2gzw316k7w0rjsz37n5r 27 \
-dnfacmzn3krr5l3wxfusvrhvnyilfpjatyto787ysg281ckr91eukai7ot6f4uzg76 nc49rhwiflnqup4vkmv06phsn3t2mxk96roiz4sbhpxki3guukyqnzgggwkjdtttdt i23j3x @25,1 \
8xcz121 1fxtbnc17bpc @15,1 7150ozfhlsmf6a68 @11,1 168kslswaux6qtra1jwdyvdtmfe3oqo @x,1 a8iovp49oa0diuv8w9oeshu0cvi4jeul3vrz197wk5y4g @q,1 \
kasb9f4qaifzmaftrz3y5olb32tbu22dhq2nc2ql06mjxld80 @g,1 aqzeg4jyw6tiu4beqyly52slwdw437wq9x7jjveusinbblf86cvff5c7cmww @f,1 \
1piikrc6o1gk66x55y6wk7eh3e0tmoceazam1ye97bmcsxldlmki0mzkiif9jivgvcwl2io 9mxwyrimi6rcl5wt6k4wmqyyhno7dlyg5plko45xftmjfeg70opfvuddnuil1mekizp01r577t \
m5uq2povhtbys66a6jyd357l3l40rvepmiys1ug99h85qik2apq2tijy2nv5uo0t9yq47hq9trz5s0 97 b4 0 1 -j8r6zr @m,1 1k2gd evu4g -p0dhl @eg,1 1k2gd tro8w @v1,4 -4ikazr \
@8,1 gaqvb @fr,1 -m4vwf @31,1 6dofdr @i,1 2cjd 3fgg @g7,2 0 1 @gf,2 qzd jr4 hogz5 @3j,1 -1p9k5r @3f,1 -3qis6d @m,1 @163,8 1yy40ml8oxhzm4bj5 \
1e5fg1q5nfi3mb4ow @163,2 mwsccb @u,1 @g1,4 @gb,4 2v @ut,3 @a,2 1h 2s 3m 1 @gb,2 1 5wuinl @gb,5 @gk,3 1 @9,1 2 cdpbpd @16i,4 1 5wvcv @169,8 7hnin @g5,2 \
1alc7b @i,2 8cfx @g2,2 ccjh9 @9,2 162fz @1iw,2 5uc73 @x,1 7 1n4eb @1w4,2 2ixbrl @i,2 mp3vn @9,1 @gb,c 3 @1x,3 @w4,4 @vg,2 l @9,2 dmjj3 @3r,1 1 did4m1 \
@6,2 x 0 1 3 @2f,2 @ik,2 @l,4 @ih,3 3 0 @x,5 @1c,6 @iw,4 @3,x g @sp,2 @ch,a @td,3 @tj,3 @ch,6 5 @tv,2 1p @c,2 44u72s @6,2 63m 0 @17o,4 v @v4,5 5 @x,2 \
@up,c @33,4 @us,1g @3,9 4 @21y,f e 0 1 1b 0 1 7z5jum 0 1 8k7wxb 0 1 1o 0 1 m 0 @vs,4 8 0 @fn,m @30,1b @3,3 f4h1bl @7w,1 -1330zp 0 2sj6yz @7r,1 f5uwz \
@8h,1 113t6t @4,1 artl 5yc1s -1re05 @1al,3 1wabj 18iufi i -chu5xclv k8bds7s0 r ctvcwxn9a98j u41ux9yvvgg0 10 2hqv05 f20xgmzfxq80 19 \
4hpf7ckoif0fkpwulwzijo7lu0w5 tbhxl9q81zlqblfahbvbok69l1fk0 j 1auqam6oknt4d 8011r9ikmtv4 s 58klr3kvlangdz3d 12z25qrfawbkxbsw 11 -174z3ko2z 5hazokqc7x4moq \
1a -6jd7pbho8dktwt7trg9vqcfdyrpaan5tn blf55oaith22jipgaarx03gs8ig1kx1q8 t 10mwtn6t0ym1cyv2rp8yh2zd 9fsjxt8m9076g8adrujsk9k0 12 -1ld8erv6vc58w491mjnshov7 \
5e613w4xaaedyzld0hggbkw0 1b 2rbxpwtyqjg02rjpwy7mdxkuttvknz4ofnp65xoxb 96ucpp3ocaacupi5hu8wlt4az9x6u9h737c0013g0 1k -2coywtcq1ofuah6b3lvk \
6caeavfklqw5gd7n4enr 13 -9r9uel9ueaelt49b2ikuhx12b8fedelrt0v cqwe0dxvpnmgude4t85icuuhdusxykab36g 1c 21u7ebk1cra6n7jdchmfrkwv4rzztz52c1t2q5bjq6jiz9esgmy2 \
33pb8jb33ylr324bia15vfk722gi8kt5ycpsxlzomr2jtyse37hn 1l 8ibjv6lbdhaq4jj0xuq6gcpzbr8nqk7h5k 1ld1r1qqgpgb3so9lnioslut68cm8tjadwb 23 \
-16kfrwlyeddpshgd9etgmh3kq3yoy8mnr40 0 1d 40fp61dbypdbx0llz3z3q1ay0nagklwi47jl08rune7nzl1yc5g16r7ruu3wk52izy8 \
fg8908wfju73wmr5scu6hjjaziw3zka4sji6zd82a7yd93hzzrda0ptzdgfa6d8hkfh 1m -1jca3dt35fty6bficwn420dwvi1bquupgof6csuvbxb97q7cao \
7xmz34z4vjlbeckh4n5hjldtbeqj09x2gwfmmdnpup9pj1h5a5 24 -fbwmxq0u14wn0wys9nu5tec35vfziopwe3zo93s4wiuhke9kw \
14szvazvjxnm76xs5t0s7xwtwhj7uw9v7k28dhdo9j1dxks5wb 1n \
1egiimzlmzm8wc4flsbhew7cjzqwd6kk5o198s8qveo4pkrnjfhdb5um152nog3rk66sfsqqcz7i08a8ny02akxnk81jnry4ef40 \
3qeo0rxh6v93vvthesbjoqjgtdlzeegmktjv2jzcvg59jeo55nbj45tnrlfitz84fbcundhu1kadee6az78175mp4gnft99iobr1 1w \
-2m3ab13u97j3ggliubb06uivw23i7h0w0i4h8z27m2kui7d4dhuhph24rc0mxii9386byin1f17w340e1xhm8n1vap164mbnif40 0 25 \
-t2he0xifcdzkxsrljswxaa5k77567fdhxi8dsbl83u3uukt60cnf7ln3qktdyo8o493lzpn5d1iraa9zue0xifvuu7p39mmf4 \
b7802bsfklrbnngg8cyn27meg4ty77dvqgnl7ny2mcfsm80fgxylchgzasakhxod9y2jy4hi4ov476iwxlo3lgw3ddybfrsk0z93 1x \
-1i3s2rjamrv931jryrl4qm2um76ztzrnc67jmznw6eln989eygzx8879z9zig7o9wskj66uq0rdtio8yxynm6xgyr0tlbv8dj1pecu9cuolc \
1pwnxfg4va121me0ymgd8j2aggsec30mx4swnfdyxbi8zuaegdqfdm6sc0436k0gibkpopouhugrx9oo8k2hn3f40juun36vjmnd8l274nst 26 \
1ndi7n5lx4pp63om504y4s4xntiav21sij2hw85y7c7w844wms198tevkwtoxlgz48sqiyqau28ffmjf4uwzlc2wswanfadpnm7qpb4o1o1s 0 27 \
-2tzb4bixdb1ssvslzu72j77f22gz1pc05rvt1gg5sbco506dlb1x9uszwnxrqdgwjposf55162zbyvpgc4cynpcl94q2b0zf66xs90hqdiuq9gu5d6o \
4tt4e5mtc56btgfk3242n79wx2mqmx9a73cy03x87buanwbkp3xpwxk78zsywnszk8yw51vmbg7a7j6wu44h7suirzdirfndoni9hqyytaxlot5qv5h 1b70kr ntc74 px7puqif0j 14wo9en1vr40 \
@18,1 u28itt60gkwhskm4ighs @11,1 s0flibifwki7t7vw7iy4vn7art4f3s01kw0 @u,1 2k98mw0qfovrvj6z78uddr33l7anlkl0wl1coyr9tj7adyzmbr4 @k,1 \
590w4c9wfjtgh8yjrgfuyod7lgtmjjx1fy5dn2jr143rvkz1opx7r4c5r49rw7gnx6nz3bj3zbvfoebm4wycu8xlxuhs9wdl0ghds @j,1 \
e6kynp30m35rl1i2o22yho529d9xkarmkpqmms4pnc8lcsppch9d8mef1kpop2z4hedwkug8jltxe6633bsnk7zdlf0i9tgm9wkt8dvqzjmwqgw @f,1 \
d2cckyhuzsqg0a69u5xs5ci3ruswy1htq01fegffknhulf4a06ci8rue7jbgayb8fqdekb14sg63bzk7ivz9tuokpujcv6h6pq681fmcqca45u3dq38j8xs \
1are2bxvxocq8xzasi0en0jqvzpadwafdhqororvscjc5rgzuyyu7to1m1rsqql0o9wm28e6ytbsy75v44d2hp7zzfiwkrignlmprg4o4lnm3gqhofs96g0q50d \
321k1fmw3wvsqh8uj797otwy6wjg82q5eqm14nhgl4zwt1gl6divn9c97310zr0ts2p7r54stdkdsdnyoebzpkuvs4aupetudrahxsor6i9socnxrhjd4130dusca2o @fw,6 -gaqvb @bt,1 -epc9d \
0 @4,1 @37,1 @fw,6 -1k2gd evu4g -uxhyp @3n,1 3pc2tb @fw,b ebl23 @i,1 @fw,4 @1xm,8 mh7krsun8gumfd hb48e5ne18ccow @1xm,2 lo20f1 @fw,5 @fu,2 97 b4 2v 5k \
@8,2 @c,2 1h 2s 2i @d5,4 5hv8tl @dq,2 @eh,4 @1p,1 3 69on9 0 2 2dcuhx @c,4 6 @db,4 @ft,2 1a2i1 @fh,2 v9yf @wm,2 4ebp3 @dw,2 62vz9 @e8,2 jhhbz @6,2 12yxln \
@1al,2 5f7sl @1al,2 32gk7p @r,2 32dixd @1xv,f gjdgxr @9z,7 1 5ighn9 @6,4 d @f,2 2 m1tyl 1 5ighl1 @c,2 b 1u5hvr 1 m @c,2 a @r,3 @c,2 4 @10,3 @u,3 @r,3 \
@9q,y j @1n2,9 4 @bk,5 s 0 1 g0se27 0 1 il2s1 0 1 11 0 @28x,4 @rp,6 @bw,15 h @21a,3 5 0 1 67sru 1dm4et 1 4tlajl @21p,2 b @21y,s @3,3 6n5wap @8h,1 -cad5b \
@74,1 a4o4p 0 1jh7zp @6b,1 1j4x6z 0 2caep 117lb4 -25owv @8r,1 q 9 14iois 1xi3j6n i -fh441729 lg9395rk r glkz77okwof 1zu9aev7lkrk 10 -28rkd7 vxg4mlvdl88w \
19 qqnfnj463llm9qk8bdezjhw8ryc3 8mvpx5damx129w29gb0vknztbz4nb4 j 8hitysm0qym4v 1p81iosqhix6k s 4fsmleth5pt5u7afl ms565hv0kgny63q8 11 -176d6wkmzb5d \
5295d7yw4jpblctts 1a -eujlvqa73rnzp3je3ksh5swmkz7u9j86a3 on9nkqlakeev1dxz6lyq0hm1oha170g4n4 t 14yqigr9i5uj1n6jaqyhlc1 5630oodmldvbo958nsj25n6 12 \
-bhj94nitx01g4kdyayekdl1 gjguzrm0atzfr7nywxozp9c 1b avuv7muiffodpxx3u0m42xuizwy3umt09o7e1whyh md9748zzyc7v7aitzla1o276ryx9oey8k99f2scdc 1k \
-jgg80wadgjlqlhd23nk 1jkbe0fg617hr3ck0ybx 13 -m9sg38mjsiv36mubjf6on6ilu2rocustpv 1oj6egdu9jp3h2ulagruxbk0vbmmdybhxpk 1c \
3a8ndswzz975ilhuxwtwttrgd24pl4awlka44wctb2nzwg078l5 5w6ekoomzr2ychigtj8jswqu1e7z9ogdbxayxfc92ef3oktefwy 1l 4uec3ne9t83jm8yyp3uwac21drhjo79j4 \
1ih9d0cgfsiziyyqd0p2msef6l9k5cvy55 23 -11ogckhv60a3e4w3aeihtn5nhepaiyieio 0 1d 1xl8bdmilchw1rcr5c2yxcym4hxzbqdwurcs2urjwshsrukf4nc0gkiszio7943kt \
8w0nc4gam40wd2wafjexq1rguk0geyj124uw58pu058mo7ghsk506k9j5kecinvh1 1m -13pivwkpuwrnt4zf59a8o5nq0i9c48g93jvqoajdacaks1s0 \
4kc5io6jktmmck5a8dsmg5fsgxv3cl873prtjk6t576km9yd 24 -14s0ld11z95lq17ktqs03n2nryhoaqv6uenledfxu3n5gmtc 0 1n \
6bb6sa9nbb68ltjkj9tllmj6klqelnun72wq8ga11uwoo9umtg74owvgtelw2phz21l0hr7cngv9apv41lp08t3dqk0zv38irk \
lts69w3emv0a7k9mivybvm7a8zkrexzgd9nmq7dz32cr849qppnszwg1fcac8pq5uyf0wajqnfg63q1gddn4x9jzoz3z05dtrd 1w \
-dvs7j1cxscjv8bbchwjb7srvzn1lppd7jvaep6zznfb1g2ghzkxpy43mwcno85gzk7mgcxcb9s19lkdyvva2vjijtt34liuio0 0 25 \
-1h5sz8pfetal65udzo11jm18qi8tqdfif5lhcdqaxhkiuvoocgy8craazs28icybgv8cd2vdpp0cm6rbrwyzav3plj0aj9c0 0 1x \
-i62yf0cgu98g3ix5kevkwq5w6wezphndcpe3f7ctokdz4jsvbtlizliovoqt44ux5j9u63bnuo7qibnlzjqe2nu4orjrfsc86g1ybfxg4i \
j1a7f1ae7wbga768gcup42xgavkeeev135lj3dozsqldp72uf6awh1zybrxddmtuvmae20vq2v7htbpza4l0nwf6sd2m5vvmkcg7qjuo4n 26 \
kchxe6mlmhhdbmao4q5b2violecuayzldmtflidpyqstqz0iwnrf4tij9umeisl44xr89llekw4lfj1iz42phf3kzodzq9i4ilvnfbgo00 0 27 \
-11rp0b45pkj7yarh84i4za51mefkm89ex59dj7of9w6add7amavfb827f7vet2wrdn4qd749v0u2srszvxe7sryqpmhu6w8pq78gr2hhn28d6hg000 \
1l93zlv5qi45ge8b3oohxwpwic6r3y8ll8bqjymy7s2e7brqoss6xbjww6xce4dz49xd44n0ym9q5d9mno1ty40bhl2nu1fa4on6254zfwuytz35kd @24,1 @2f,1 m1gdxenxo3b @1y,1 \
4moy61aci3mh9a1o2uzr yq10t8z9mn8l8qy7ebcw @11,1 d39c2msm0btwxxjkigk4rznf2tuk6o4ni8 @u,1 12i699ztd6reknuarpaqvcedsnsldj2pviu63ucrdbgeq2pkw @q,1 \
7jvq85he5858b357d6tyx0ntdiqb4q183znd09xdtmc2r1ixi7ozg13k5ozme8e0y33t86um36hz4an7us4xir59ac5vfa06w3k @j,1 \
4lu0ab0s1tsxpfpg9xc6cv70digq8wdwvp5h9bsagod2lbvqo0bhp2a1v2ti9dxqroyni3qtaoj1hgr4hozyn2egwtwcx0ndeazqz7w2lisg00 @f,1 \
40mgnqg2vosrj69d2fiix0nj0dknn1o8esnnj4r1vokirfw7gvbqehfsjoqdm3nagoydsrs1d0zubc1h3ptjjr8f6s82677pf52prgicie4nbmocla32m8 \
1c2bzygo3ami3gb9yn5oa34173ch691b24ghbgr3uisqxx3nog73j0httysa7d5jt3g17td5x9gl6k4b1bfseotu333d42wz9tsxb3fzvu8ap7msoo3q6s6f5 \
30qu6k7q1nhpykft1z8cwif70sf5n8xfzo16bm7m7z2wn61ls5iatry4o2linay2pxsbdntjsvd5nmtohe6pz783ezpgc6vx4ktfmug1e5rr43x0wa5wk90mhs16o @18f,4 -ek73nl @m,1 -2qnus7 \
0 1jkytf 0 -cbzcj @31,1 57 4g 0 1 -dfy1fv @c,1 -1ad4g5 0 2xy5wz 0 8u5ov @3f,1 @ci,2 @cm,2 0 1 @ci,2 @cm,2 @ck,e 4al9mrkbbcacsfp @2a6,3 @ck,2 @ca,4 97 b4 \
5v 5k 5b b4 @8,2 @1u,2 2p 5k 2m 0 @s7,3 6kfdon @1mn,5 tush5 @9,2 1nn2p9 @bw,2 @ch,9 5fj0p @l,2 9n8wh @qp,2 6l4yt @c,2 h4jhv 0 1 44avd @o,2 aar6d @18i,2 \
2c0jup @c,2 l0m27 @s7,d 5 @a5,9 6 0 @p7,4 gjdgt0 0 1 2r 0 @28f,7 @1vg,t @3,3 v @2af,f @29l,3 3 @6,2 6 0 1 1j @9,2 cka55r 0 1 1zjnsu @c,2 15 0 1 b 0 @bz,a \
@x,4 @16,5 @1c,4 @2al,p @3,6 c @21y,7 @227,2 2 @1u,5 m 0 1 2d1x95 2d1x9y 1 1b @f,2 9 @49,5 5 @23j,5 @u,3 @10,4 @234,g @3,9 8gwkyv @6q,1 -81jgh @8v,1 \
-352or ilsnk 167qd bwo3k 5ipmv @6s,1 39tq5 @73,1 -3w1z7 @6z,1 m 9 -gr2c0 6f9wlh i -dvo664zp nskoq6yo r 9tobqbs62xf l8z1tt8gbgg 10 1jqhmt 8uqlrf6isruo j \
228pvvxz 1drrwjsmg s -yra5pbp3me7 tmryizmvs0sg 11 -tav1hmgbf3r 88brl9wcts7wg t fugxiqv6makvuced7e4l p6q3w8uhcqo6gyqlbs54 12 -1vb75bp7o7xyqj2y0kob 0 1k \
-17wiuy9i0kxupavpc 9eflnokd2eig54tqn 13 -zc04zjkyb1gur2shhgsaj7cc7pdxl15b sz21tbc3tgx04bg30l6ov09wqsd8gcw6i 1l 8uq0dwy93655glt80wrmuir1jwev9j4 \
qmq376l8kchgt3bke0s7j5m4o0c5xkl 23 -bnrjbwjopd97pgji82vssprgvpvfd728 yro26dlq6kasxzc3mb0tu0bw3cfvqtvf 1d -8prtgiocmwy3gu87uotcyqc936boc0ptouxvcwxm0y0w0 \
126h1gvgjj5viac7zjowc55q65ofylb133gtpdd9rb7jup 1m -1mzcag5ghuc9hkc1ylx5g93dhuxfeal62es0q0oeaz19c 0 24 -nylnfishk1gbcqtqjwez3adx4rvyvy6xj2q8q01qcyio 0 1n \
-hsp6q338z53sifv8d8r049pqccliw27vx81kr5q0ux0hoieyo 18rt0p72g59oqss5ubbxdocus36igpjoqc5ihmcupacibq0azgz 1w \
-1nfy6da8g13na5ye90gdebo7ir8vq5rjua6grpbz0h7ehzpph5 42j02agl3r28zcdme4cup4fw0aerp8c2e71oie9c47okp9ugbd 25 \
-hx3pyrfl63mhxsrkeyn08g0qj5oxmo3jetbqup5hk6f5k3hlpm @6,1 1x -jwsciva2ws0egs8wyituty77h1486nnzyyo5s7t82lvv3haogg68mcx64w6d \
n02wq9j8hfjeqiqw85ddwpkrbo3bfq0o74aewh4ymn0x9d6l9agnxofng2tc 26 3e5km1hjkvq8dmb5klt06fe7c27axoo82exycaszoapwirddhr495550hk39 \
3crf9tw1zjikwd8f76s7a0q9zg9hf1jlj1dio8hz1suvum67llrxhnta63es 27 -ig36ooarg2fouf028bdfibooqgbrv6wm4b7tvtngdo0s274map954nk1jqvnq78zvio \
wbs6ofr844o1ed03jepi1nadwj0dgpw1mdsl2eqc4jd5rvn1l92krajmhkwgbh5dc61 3urjk3 @1z,1 8yiparh 1h4fmkj34sn4 @15,1 ith1gscxqk8ilqcqo \
2wb06j4t6jowety0aux2hi0zoa1bn8hm9 nmh7pmt7x3edbckrf4jxuwal99op33aps @x,1 d9plvx8dgl8rrleabwc9uguzk5tq0hssg9xmpn0bd375s0 @k,1 \
hjf9y4mcve3c5zsbaj39055x6xz85ck0iwla94frdt19gcqqosg 2ikkgdf1hnmxo9xbee35gijphl742a5p5a1506dhacn5vymnp7by48uymkk3 \
5bc8dlfb1uea171ptsgikv48z18hg5em9cnk8g0cd4nrndicrubcufh5288pk @f,1 2fdonlx3bwunxtmdmxq9kswsq7hzdq02sns5tjceq0q9lrfihow2hky8b0udgpz9pj38wglc \
1hzjsy1bn8ivqdl8j9ykd07mrkuqc3ep1mfck7ge4xe2wu1e28vkeso67p1xottfp9xuyu0olol \
3esxsc4lu31dcs68wg6o5xw1gl8bgrcxhpxywb4w0bhnwglwn3zxuan0asyo9a61vo1do0uzo4tsgzk @p4,4 -wya1b tro8w 5wstn @2v,1 -14g9dj @2z,1 20l9lj @ny,3 0 1 -8mxd0n \
@8,1 1amxkn 0 -7n44n @33,1 7bvp3z @p4,3 @1ld,2 gb5iv @1zv,3 @cs,2 1jidix @i,1 -1ma8av @u,1 -eal0hf @a,1 -77imoultqsh cog1e0d4mw1 afhnsau40lc 0 \
109i6w6xgegngxcqz 15xr6aw30ot758irk 30sikoksd7dyes28x 5torvigf3g1zq6lts 47666a2f77p3w6tg7 2wudxr87jq0zv3aww 2xbhlz2kudbdyp8sg 51biygyna0b9cmrqv nogyvx \
@16,3 @p2,4 5v 5k 2v 0 @a,4 5t b4 3p 0 @ck,3 nwnxz1 0 @c5,3 @150,4 hb671 0 2 ebfut3 @c,4 6 @159,2 @cn,4 cjlqf @c5,2 mw43l @cq,2 94nfn @6,2 ne7lb 0 1 \
4vmr7 @cn,2 oe691 @p4,2 3i2m9 @p4,2 2jgm5z @f,2 3nwax ntc74 @14x,e @1zp,5 @8e,6 f @1gq,2 2r88sm @1h2,2 t @6,2 @1hk,3 b 0 @ms,7 @1hb,g @1zj,19 gjdgxx \
@1hn,d 1 5ighnb 1 1 3b2ozl 1 3 @6,2 4 @6,2 o @6,2 1gudgw 0 1 41m43e 0 1 2q @10,1 1 b @c,2 h @6,3 0 @qg,4 2 @10,5 4 @f,2 @19,4 @f,3 @9,2 @126,1k @156,d 7 \
0 @1ke,4 1q 0 1 gjdgg9 0 1 bl 0 @15f,4 k 0 @6c,a @1kt,1z 7xlbq9 @ah,1 -3ztjf tro8w 2ujjy9 @9u,1 bp1gp @a5,1 6afbb @8,1 ij7gb @6,1 -m0fp @6,1 q 9 @c,1 \
1wjnu5y i -1eiy9pqsn 2cmhvgo74 r 72pt3s8h71qz fqtb641bk0e8 10 3r73v 732e0y7slls 19 jnzvvj9vqqx6gw4z5jnh0ts55x1r 49auf8s4g2hbqcvv3kjwlxpzzxrshs j \
7tdtq5pssmj9gn 18ysak3bb1z6io s 194605pfvn4nftyioh 8d6k95ea83qvn8d1c 11 -u76tcq72ii7 cjrudq3fc5mbgujk 1a -eod88y28m7css22n6576sebuyh4uhjl3r9 \
r5hwujqtdfxw20rqbyb9qnbugz9uwzj1fk t 16tuiusse5on0tun713z3aqt gtfvzlzfb871jzdtgnsk93ry 12 -3lxbhhbl18bqqg2pz7ug8b6l 0 1b \
jjhmdpzv2gmbzn53oj7ngg4ecp8ht14z6wvejnxk9 1thz68tsy6b5vj1smh4jbaimayph826kh7zu7wx3p8 1k -e4bx0bb8ud46z3fynsw0 105n5yr5m705ymqfmlbin 13 \
-4fsvwhpydwrcd6pxvlyk446wru1v8u5lpj0oq 8vu020kzovt2s69ezrb1nxau30frwo3hissz5 1c c36cvce2yzguomm8efjz3jflbflsrck5wglmw1s3jd0jjttinxhk80 \
hatgd00oyag57xu45xmwr6f5lzlfpb6hpwtr4l1husf3xfbe7tkysh 1l uw4iem8ovqlw8zvhuqbm4up7km17v5b136dc @6,1 23 -79u1jznuxp4pucqck0pbj6aq7jia1jluavi80 0 1d \
9zdj3rqw8d06w9po5n99vljk71mbjd8kigbdowtf67fu1626e1xowng9riey375sqf 1rkwyw0hfefo63y6kovk317r9nkq6ew9uriwpe5dcycaitwfaoqjcbi9lrgowciw4km 1m \
-mpr858lgkpce5kqov5har4sfafoxqploozzakogci6iu4sac 39ji60kr51fit7vbr4ik138981esjovtyf4ttrkp01u4f2947 24 -11yo2flevk1f82l8fz7i33hvshdpm0vxik7xlkc3t6061rzg0 \
0 1n 2d8bmbyb6j971zkyn0d4a1iy7gmqaq65cwcsckas7oc6cc9v5q89gf7k1ny7x4z1jayk671gxc4vgkity9qme5n29rbetidb7k \
62g93m7j0v6fu7gc1sbsgh08ya7nysarxeqgg6yf2m7qput9zzt93gomcwjangrgt45h91aclaug4ixdia35jj8i4ba5m70w61 1w \
-7n3153ycq3ol5w7ca01vmeaugp0h5vvalt62b3wqpdc8lnuorl2bmb7e5vr61nc7amofigw4h6kk5pf2bngb9gakkct6o1bme4g \
amafxbv6aik9pv1l34kmstrfnzvexviuvgsasc68dkvjr8x8hzo6x2734kxrn2c2ey9l6t9419za7x4emznip6nvpjqrtuakajr 25 \
-3iojjkbegjir75vrfuyp8xpzx1e13kygsh059zgs1nxuaif31dtoaseqcjegq9oyq0efnpe4grg8zieka4vurayxrnv0uu4g \
16h5rpbgp6292vg6cciaj7b1qnzhnri3fhv575coxibi70zoxzyoro8scibr2k9c9nt2cr90g53x4vohmjym2sqniu6z3bd6967 1x \
-5cnamgrwq2mf96uo46qjii1wxehghuguvy4fejktqrnrr34segqn9l5a3trqblpueyn9qjzogvkc7x1rin1p9fna6tjtfhhp6lozizdi6u \
68mu4d008atreomkblea1vhe0o2eplao675czqx29qwr0s2khys85qxlg8m8m1k45c1wiht4aaoyzvhuimetsrk19qspywkbqn34puaegz 26 \
cot6fet0aq3l7blfc3ppvurxobebui4cdetr8km9vb6vfrcxr14l8kim1wtybtgorwerxu5ictn1l2asj9glqihj83wsieewizhqwp4o0 \
d7p2dgxw93v9c1bs7m0labm01eyqx0mljh98genfeaeamtsqgvb2geok0i8z6g08s8kyyxh6yieriskuqqa81mcs3ozerbs7x4f3myhsj 27 \
-5p65p8jn6vrgonpn08pmtzwlmwazea6ujgbupug7z4fmwqsbojzyzjzg95nsiau16cngeo2r90ydmk2i1y3h2e6yz6q1hj8av51u3281rlci2121k0 \
a19eiodbku7y4d6xh1qbrsgyilgnvsjydr18muv461d21toqjj46211gzi4h3zoupnkdwshz1ml93tmr64s4wx2z095hcip19xbk473dvy42tibs8v y9tx2z @2b,1 10f7spmuecrf \
1qz98og5a81kw @18,1 53mb71yg4dbnv3a5cf9xc @11,1 4dqu79booavdhqm807xy9bkkurv3hgsvgoypz4 @u,1 19rwt0kayu522mlb62713uqv9u983ijj8u11uh8qphirz7faww @n,1 \
5egmsia1bamh2b42t8gyxcjc4kegso9m4uyxcw2smtix4d29116juzghhbz6ugxg75y89ofucj66kboubky2rdj97if6xhsceby8 @j,1 \
1a3owm4ypt8ehmcjdwt7n2gbj4xb8g1ldycr4oiqkqlcj4klo22tg8122yjk2clssdh1h07r22douk5wrhig0kh5n9tz2lr4s306glllyb32tc @f,1 \
rnjzvpwi4w9mzd2ja1vrb4pvu8g412qvkmc4kp9lq81ahlmcv3v0o2f5f8tyt1yi3ew2i8bix21gyia56toukf00k5ws8rh2tinwamzdg12atvbe9dn5s0 \
gcqjpcqssqxjpd6x6ssi2cliu2exe0wj61k036gbqvfmxhil125y3epq92l2o0j2pb6wn2xb0b3s9i3jkfdizlvedk00hc4j8qe35h369npujabat4co6ym6d \
124ch8g81g1mihhxtcvf4lr9zzh0sn8at5n3wezpfe6aiyzbl8uqtw88r3z7limholnq2p06e1ad47m5oha9oi32gm08e4gpv01yq1aym09hc7yqpf5t5ipkbbzym8 @g5,6 -1amxkn @d2,1 -k1zup \
@2z,1 -3lo3b @g5,7 -5wstn @fn,1 -9zl07 @c,1 57orf5 @g5,5 0 @159,3 @g5,2 4ta1x @t1,1 @g5,4 @sp,8 11bsh4g6o45vsrd rozkmnftnkjri8 @sp,2 mhi53t @g5,5 5v 5k \
@159,4 @2rg,4 5t b4 2u 1 @s7,3 nk5ko9 0 1 @et,2 @1jh,4 4w66z @32y,2 57k0vn @fz,4 6 @1j5,4 @g5,2 3mxov @ft,2 e8nvf @g5,2 88o51 @c,2 pl823 0 1 xuj7t 0 1 \
xujer 0 7 22ddn @sp,2 1hyyf 9awbs 1 9lfuj @2f,1 @sv,e @1jt,8 @ny,4 @1f,2 b @f,2 7 @6,2 3aaxmv @6,2 3b9msn @23,2 b @i,3 @3q,1 1 9 @c,2 3 @vg,3 @f,2 @23v,4 \
@1lb,17 h @17r,c 5 @17c,5 t 0 1 5t 0 1 gjdgn2 0 1 1n 0 @ck,4 @1xd,9 @x,3 @16,4 @17x,11 @3,6 c @159,4 @384,3 0 1 36tzp @15o,2 1ctewr @163,2 3 2r88tm \
@381,e 0 1 @166,k @3,3 jy9mhh @5e,1 -16e6n3 0 2jpyk7 @59,1 pf5gz @6,1 g1qy5 0 4ulnx @5u,1 -23q23 0 q 9 @c,1 2d4ysb8 i -1r0y0u0n7 2x3wq2ark r 42g6ccvtd3pv \
9s08g58egyrk 10 -30879f 4w0482m78hds 19 apkn2nwtel26p6v496mvp99mdp8t",
  "2n7cj29m1u6h12azxz8cdm2armdngg j 2v08xvqpq8fv93 j2de0c66xx6bk s 11jhcwx07iyyl2obav 5bjxqdvyhvy2rqiyo 11 -9xaeg02z3 2c67zju6re1d9e 1a \
-thl7f4ooy5f33pxbnd2cof58otm0p3rmiz 1ft309gi3xl5dkjs7e2exy9zl12aao4zzpc t 1356yq7yncps89ht7jv9zdkv 8qh5c6fx8nxvp8h5i3tldohs 12 -7t4pfi85uhul4mzl47grniah \
hgyaocvuhbvregyb07n6rczk 1b 17yp6bkah1ewrimumwl15t0stvrdtorvvgy8o5f4p 2noo886z71ldckj9xxhfmegr7pah5gcelp6kybr2y 1k -15we3fh3ec6nw7d6ofeo \
2xn1b4et8d8z8xzdofkt 13 -wpiy54fvmn792etekky0hx44jpviuxqqpiex 3f020vi1arra7c7mlc8bngowyvkxl2zs8bo5a 1c \
dczio7ukyzvkd0vhgnn3dbth3mwdew2brzm70fw50zu21403t7o70g nabyl1b1lxlmnmfb6j3wfmksq7i3xjt3w3wlocxprpgxk6gy1orejt 1l 3rhsk5hl8hgatb2w8eexp7qae9140tsivi80 \
1pi10fr0ndvn3o3tao45tqcghfsgsjhw45u2n 23 -8q2jo1mhm9dmmjg4eow1w9z0hres0dpn6m0w0 byi73294jp5hpoqp2ot4s4f7e2j9jsh8t4uih 1d \
33xw5srr5us92i3pvfwwmlmx17hc1uyfgbb7k4861vvwxgh3w0qpvvkedfsmwsgavi ti4b41x7dtg51zhnmp3xn0397f1pgj6u2v5dpcd0iycx0qx8sn7klatteiihzyupnv 1m \
-p3ft0can1lwrktgoa62za3bem22xl2xsuhizzn09not8aaoo 3132gjhb8yr4fnn3cropaxno59c5hugltz08wi4n9zsl1qwin 24 -nxc0fxjxjm671jzdz2a8dffb3fbq5j77bhktaccvn8pao1a0 \
0 1n d1kf8rzp27mxw1la7wcpo9t9roged6dpfbgq90jlxmoasg3zrb89qochm0sd32346vufysk3dbw8g0mhz8mtw60lhkm0jrp6qdc \
14id1vjo3fvy97c51ryrq7lbvgfr1z0ho8ink2nz7pr0igy2tndncgjbbre3p2rk84y7rhz5qzaknlulssprvide1xp2yv2iv1j7 1w \
-r5cq3vh0jhulcghvicixj8lxcdi74mtbmegxoz5lluuga9qeno6t9m4d1qqnvpho0ghrysarwcid7swoqddrdz7exzmp7nb0kqo 0 25 \
-3tjfpomn6bcvfure2m1ua4qbiyev7jyp5kab4j5l25dwi37i5n00jjtm73a9wmxa0ebgyv9c3kvvw6s0mhlytr2uqkwqr8xs \
1b1kyp0rzcn63pxu914dmb510j3714nsni0rcuyta4csgsyxh0fulfpww8l0t4dfcxmbc6xv2asjcbfssspab1lcu4ajpe0lwkd 1x \
-y8t6podb0sjwd4la6vfhhs8deyv4qd5kv77swptmsk34ztsn6siurbvdyguh4udso2m2gcfxau4d3yvyk7hmn4u6usjkxr6yql6urziccg \
11grkzkxxaxr201e8egf9a9vlpxty5d11ylu5qv259uvy7z0w4nny146hu8g8ojbky6dpqv2mh6k9kg6zowlnqgklc5dl1obqwsric2x5dl 26 \
dd84b3t8kvjc03rm0ran77kmxew8joh0xi8448kg7csg43lwbct0ylt8y0zi0cwt7id9supl73op4mbdyxw4xiwmdm7ft2pe4bo2o59cfsw \
cu2s6uuaeqw9ooh7jmak6iptrvx9d64p06tbyvb2h1ky22bz09fvbprk40w8b2maudip5jb8d7wxy07q87634qcdz5ubjko0vwira500ubj 27 \
-t3e0p5c2x3nlmdsvqi84nwngpt61ps9l2nseo5wqj3zw5x5fwpj1sp9liy50edbynlit9sru6tk0iyq5a5vzmbsa0jgdpo8zultsgvla3cv5udc \
1ara0cx41arqez3fa11rfveh86wfe6hg8j4o53y72sv9u420p57kz55yhk1cd928lx0o29jxbzewf4bjuzlxtqk2mzlgygmor9cpx2wopmn4ukgb 498xtd @9n,1 1abvtd27ujsf 2681vl5v7rq4g \
@18,1 obvho084bj8rqux7js3k @y,1 3ewix59eaxpl1j6cgnxjk022vps5is3qldi96o @u,1 z7ia78i209ok65z2kgayvjczww09cym0uk203b9xs9mh3tgjk @q,1 \
hjnee3zp49azis31tubsp4dpkj9z4l1h5da4a6nvsi5wk6lq5uj3goges9chpvjcjq3nytdfqnemvhq85a6bqyxxhixn2z3jpwjk \
12i8ckkiv88ot21fmmuvojk5hbnrs3ie30kfzwlx7f4qu66zx0sblz5aoc2oox7uwj4k3glxp3nqtu0n6oli9e715xhiymq02npk9uf02iyl \
8jrydpmzngj16xki5nzt2vhejr3w6svadrjlyglllvh1hopg1d74vce87l2hof9rd3vf0mukcb47nqn09mfxnfhkyndflkv9iurvapvcw2izocg @f,1 \
3f39fgqtp7tdblxd6mtwdex52bnm7lm9vs688uu4fhvdnt13sq650xlkczkf28bnsmmafky15opjnyc02v7l8wj90325vxr6m8xcqt0q4bihxmsk72tc \
4liwmeyovvwgmca81oynd15y7ikk4dnwvy89v2pgw2d1juii3snis8i85tznyn0m7uu79086p3psgxjfbuzwpqidk04sol0yyj5hnl593q773acai48ze75kn \
af940z1uzjxstkmorn7yids7f60q154q15z5tp479di87whaw21cyx1jsikbuy0tihxixy3lbtl81wog2uj32x8414jezdk2tqep3ebrxi1k629s8phjiwk1eiqdc @2f0,4 @169,2 -99unz 22f6m8 \
12d7ir @4,1 175ad @9i,1 @16l,4 -f8q5t ilsnk @169,1 @a,1 h2bgx @a,1 5e662d @4,1 @di,2 @169,4 @di,2 @dm,2 @dk,e 4mfzyx05p4ya8h1 @169,3 @dk,2 @da,4 @tp,4 \
@2f0,4 @3gf,4 1p 2 b3ghc7 @cz,5 xqxz5 @tm,2 bdkfd @b5,2 @3gc,6 lpg7 @9,2 za403 @l,2 5v7np 0 1 7lsun @b8,2 iwuu9 @9,2 3s65j @2d,1 b 5rhx 16v7k 1 140nhl \
@tj,2 @d8,b 7 @78,6 5 0 1 z 0 1 44ud7z @7w,2 d @82,6 @1e2,a 16 @347,i 1zfqi4 0 1 ejxqdm 0 @3st,5 0 @nv,4 @b5,k n @9,6 @vs,6 q 0 1 gjdgvk @6,5 7 @1x,5 \
@19,e 2cxi07 @45,1 -3u7ht tro8w -291rsl @4c,1 2qtxt tro8w ja3j3 @4,1 71m8f @49,1 -zq4x @a7,1 k 9 @c,1 s1etqm i -ng82z6sl ym6qxqps r b63lwykmp0r \
szd3xbtj9og j a5zt8c6mv 5du5za1mf4 s -52jtxkjpmv4d 4iafmtop3thls t kdcu7jak14094s6pq89b ydq77kzo0fh4x026eh0l 12 -lcznfgecfjxgv6rk 6ue06bj326obyz6nn 1k \
-1335k6868gl583egw 0 13 -gpkpiu80ytw17hrdtfkkgmupzlbyadc bhgsi8ui6n1xt336muteallzgik5xvon 1l ph4y84otszo5x1ayge2icpsa6zdnmwao \
28e9jjpxjahdknlmafzps279w7lx5l5sh 23 -rvxeyu2undu9403s4uargn3behglj8qo 0 1d -ftuhsolx6xb5dsx5e6nzr8nletbqp1vmqh68 1vntuynxhplxywbj98t6ckrlpzxp59mr9bi9d \
1m -pfcpv3l624zdttfmfnrbnll7uqnifmp7itc0 d5mt0qnifz9lsa8qspo8g1d81zjw0vfat8jtj 24 -amdcuxz6q4o6of4t050n3yogt8jp27ypz8qo 0 1n \
-1d26glki7lsn4v0hl0f6flzx778u4hrk02m5faio0 2qsi97hew3fbjrzau586tmi8l5n4himp0q769haxmt 1w -sl7v484miwcynf4sgou86ie12my2x391lzj7gv5mm \
1ykd1fmq2cqde4k2lj5ul5sgf4137db2fy54h22o0v 25 -5jg1bcmwz5hj0jaszrpfxpuyz5fptj0xcaqd31w74r dpyja1f2gh4lqvwi6q4y44j6xs7mfl5h3mzvbeio61 1x \
-1hmk3duqpe9s7i4fp7xf00fbzygx0g76ifvy39hny9k5gtqma90ec 1p1vmlezltlt9vliumy7n9pfostkcdyetbod2lcroqb7iou9ttk07 26 \
1ppcdxxw6nrzarjb3xcwtzcpba5oqp3cujn3au9gcqk8id9xu7sw0 0 27 -2a8wffo02b5hsy27heplhtxq8m0w9fb6fk2qo9xjd9ea09snd217df74ke2x \
415dvb5rikjxvoafh2l2k82itz40sgoprhm0hrhstd86bpv42cz847fl5aoy 2sxvrv @23,1 4d0bbnm7 prfnhmi94lq8 kj60iyl96k0zwxjyx 1iyuc7cyk9ji239rsw @11,1 \
k5lbjn6pcfs0d311i9rb6d8s7mchf7mdc @x,1 r4uqyr2drqmdzq6lg59j3hr4cihpck7jtt2bk e42lvxcevch2tpm4b1648cw30t0n2ntae10w7m4sz \
67stzpyxu9hmelzen4n862u5xq36anmfvs7cu13wu8 @j,1 41y0pqdkhyd7vp06bifoxe90cvafx8416kksti1em7mzeeuddt6j9c \
61q2syqn9utwtifn7lvluc3s8yo16p12n8f0qn8p81u9hkso3jgu6b5dpy1f g3t2a7kg6nhnc8m579e271q29g6ljy08mtcii57fj9ywm011m8uczfrkzpoihlkw \
6op8x44l5gfxfn2epdsnfqc6r6j42e8ij1e5brwunzaalfknz7lej3vom78q6bf4lpn fbe0hs5aiwjdgk8wjom72saja0jdzpbtlbz3scvldhi2fngkbxtir1hh0eyf2r7x5a2ulfk @n7,4 @3ef,4 \
-257vkr @2l,1 606pj @7f,1 @n7,4 @3ef,4 -4fd8n @g,1 7u2xyv @n7,5 mm6oh @13c,5 3hntuz @6,1 -40we8f @39,1 -e6k92v @4,1 @28c,8 86bq6lu0d7rnkrnc3 @4,1 @28c,2 \
o4wd7b @13c,9 5t @1fw,5 1h 2s @13c,5 bnri9d @1fw,4 @13c,4 mczn ilsnk 2 9dkk1 bwo3k @c,3 6 @ky,4 @a8,2 ckjux @9k,2 19cfih 0 1 4ptrj @c,2 odxzj @9,2 4vf0j \
@ly,2 c6jaf @44d,2 9dx3t @32v,2 2i9q4n 0 1 mkk6t @289,f @jd,6 @jp,2 7 0 1 48 0 1 gjdghk @f,2 d @ky,3 0 1 8 @9,2 @wx,6 @1sa,c @wu,1b @13c,j @6,3 b @123,2 \
n 0 1 n @c,2 4mejhn 0 1 2o5u7n @c,2 k @12u,2 7 0 1 6 @f,2 @1ts,4 @f,2 @13c,r @3i,1b @3f,4 @39,9 d @20,2 1a 0 1 2j05s 0 1 5hm5je @2x,3 13owbv 1 m @f,2 4 \
@9,2 @33,6 @16c,1w @3,6 5xma7t @9z,1 -ze9d1 @9y,1 hbvdr @cq,1 tzcr9 @4,1 omobh @a1,1 14naj @d2,1 -p6y9 @1w1,3 5rygl 2oj3fn i -on51u9lv 13q2w7oqo r \
97ezqv4ygmb laafeaid2io 10 49t8jh 4xdqwb3l0wzk 19 253p6vz44zs2xwcahdlxvb6do2bxa9l bfl2vfwm4neg06m9xwxfwa9059evnz0g j 28j8ij512xkd1 gxjaxxaskrr4 s \
34wapn9d978dyir7 r7u34kl2n3cqxhc 11 -d0rrb4ghvb5 6ataq23jm0fy8f0g 1a -6k0xdry8w8fa66ml6456j7ivt1uwahnx30lp ema8hfjhgtvpdw6x0eua1kvi1f57h00x2ozk t \
f14yisqy85teinzkj0x72z 61ne497l73wg741gfcq0tuw 12 -vxgpjejmhbb1ia0miwlzcjx 4758sye9pxpj8xt0enu2kqg8 1b 31pdaqgrg3gpvfgzu6istq3ott3rr3kkrsg9dsuov3zr \
9qpil6ej4njiey8zrnppbnq8221cre6e5l37cb94mkjs 1k -4dz5tadhl7oh1c98rbpc ba6q0337gbh2khg45r1t 13 -2c616ulxybqghkdg3ywsesi8oxlhezxhdgxc \
4oxiwhpiq8oyirmktlt0xg3evp5jq44usv61 1c b6g7tav7hw9d6yury9nrrcseyak0ayarv9zfy2ioarvrdtry8vqfmqo fog3owy1peuncdh1qxb3u6ifik6fxio0a5tyy5d9hx1n82jp1wefpg5 \
1l n70c6xzkmta61hyaw82xhso5pfwsp3lwqo 6r9e9cjgw0zxvcf8dtylhx98gugmn7e6wxd 23 -5l6cbj0ccop2gpnergx424392toe2dezgg0 0 1d \
qktc3uz6s2ww62hv5zje33dsawfapf5203w0eowdmufnwv8w0evt7e74z5n5vr2hq9 4jrx3l6ub50k9ktj6fhnv0zx92zg3hmqrw32tu345klrtcfragurnhdp2xzmscazl8v 1m \
-548jopwlfwgvrwtrpkwqhuxiyzaxdii7kr2qubasm3x9i qqw9nforqohpykxuzdf0kfwvkkgcimq0sfb0y95wywav1 24 -4k3ppf332gogsxti8ba13hl8xla1seq2bcrzbcntg61z40 \
e4713da2n2xcp91vco2xasecnusmltzqf02ti2u4ef1qdj 1n 6dkuqj5x7rwzmg8gzx9fxwjr1ml9is9uiumua5yjz10iyk5nkcmrko1b4wrxhdsktgq78iuhlznp5yjbpbriasqh5wa6gq8dqzh8g \
ghh8ipb84814dqyaipa39227xsiod451xitdb1ykwz0vuqz2c12t50pvojp1enlb1awfvz0l496clmkj0vtz42ir1iwoq5b61ijb1 1w \
-z7dxpwhk1o1ick9p3gzpxhsbiro935y1rqwcobnzy4gfbs0ky3e3naw0ekmkiavlsci3lu09tqrz0jszsslgp296ltwxhem93ggsg \
1dgfpk3xoco3d58uvk3u9r66ntdk13cf5skg3x5vqqx2nk8x7038ff25n1n347yrx3wpbnx1rcrj1svpl2nhxc7k94kq26fxi4jlx3 25 \
-2f7o35crbil2sa7loc1gsghm91nkhd727wq1zeyn6c66yuprlchftogktquk4xnlk83mkl75ak8jsnc716vuaho9314h2r7jwu8 0 1x \
-zq4qln0njdp42w8n5ku3f8tf3hyuzs06xgl1mb7ybd6wrpkijjkyqws2gzig57uj09rb0h40mrmajxf1vsknpm9iwgg5rvv9u4rzjj54zgei0 \
15ywf02sjmegyeoniua9xsnse1m4f88erw8qavr1lkur06ac9u9ibbsbqd4hrulqgi16u4orjwjn5pj3amj326gfij9pi4ojrukxpswydtji1n 26 \
2269hx9ux7b765uebtzz6oomei43mh0uwszpw6og7rzhho1kfr3c55eitwfz9l30vighv2ztrey8cdisshw2uswtr4oowj5gzxg457txrzk00 \
27irbderk4ju8cnz3hld5aq4j15x0flmb656990313ih284fobva2ijkc24q3i72rh45dictgvcl54sleg5ufhx0z4atdiceq8oies9dznrh5 27 \
-gepkdui33tq3sscd3493doapmvqb7miq0fuouvzpunl9tvgdkbp4k7orevsrbyc018xboauye6v1xatng7g1tq01zw29mzweq0zz12i20tx4nyilaf7k \
sy2tnf5xpjxh7cso86yp4yntqgrprj9k4jtq0iyy722aeiuv3g46496i6q27tz9yrypwnacixcrl2kus5wedm7tcbpxzpz4txc8ahy7phtfxuov72wuz 81laax @29,1 kkl444zz2x m67v1dy4m4g \
@18,1 1lm77wupo1c1a05ztfhmo @11,1 3ehlp3eyfbhgccqc0s0y2kq38ezmd7ly6adc @r,1 5kjgqpy3p7on8ffx7vslr3yuio698w0cjx6e14faodjskxs @n,1 \
nvh1ifm7o1h845pe5xfc9wkitvo60sz3gqh4ybh178vj0du8o47h9rqsfhzj8n2avks4rdpul71d3xk2kih1a6d6uijouvf149qn0g @j,1 \
dwzw7fsuroe8454mtav28bjmt2dcaq1q6e3f9pfin98wle3hw72zluvg55wapfltv2axhx6cp9lms1nthwemo47jd5ogddzny4cx358xwr473wg00 @f,1 \
27ps0re8dd1jj7goyn57twiy61l67mj6sur3w8cwrja6gcwbeh55f0qk9jrt5v3vm9y20rgkdsw0ttwdjcqnejzmoxw2up8z14cyhv4pssd60d0lwu3iah11c \
v3n7fovvns4cafp1vp9k06kcvyjj4gl7sqdcd15pun26fj1wczpyrqro41zz5k8wp07u5v1an6bwg3gpk9qrn8km31o6ael29jx3t2pqyqpkohhu52664tvqhtr \
21b2oiznelru2twygu4r4ecukakeks4aau352pq7299jjrjegk5emea0s4bqbvq4gohdiczqr7omeu414j3zgh0sqv69koff8f1fyrrfcvm07nggg6u0j3oaukudtb0g @g5,6 @3j6,2 -1g82h9 \
@35,1 -2jpl9 @28l,5 @3j6,4 -9vf47 @g,1 17ya2d @c,1 @13c,a 3wcgj tro8w @g5,4 @34s,8 7iwwx8p0fw9plj6l @3j6,3 mitw41 @13c,9 5t @47n,3 @28l,4 25 1 @100,3 \
2k2pmf @4jo,2 @fn,3 l4ib evu4g 2 5fuw2n @139,5 @3j3,6 4wlmp @c,2 3rea5 @28x,2 91te1 @u,2 6yyij @9,2 108soz @6,2 108smf 0 7 5sqfn @pv,2 1cvpjn 0 1 1cvrtb \
@28i,f @3rh,5 @8k,4 @3rb,2 g @c,2 c2 0 1 gjdgjb 0 1 r @i,3 @f,2 @o,3 3 @i,2 @9e,t p @9,6 @qv,6 6 0 @2zy,4 2nlav1 0 1 2ryflm @3te,5 @1u,12 m @3y5,4 @1uj,2 \
84366j @6,2 lnvmg 16iymz 1 b @6,2 2 @1uv,6 @3,3 @1uy,d lcxdc7 @58,1 -hij9 3pyj4 edjnh @6f,1 asx9b @80,1 xy1sv @5m,1 9yuh7 @a,1 -9mmx ilsnk q 9 1zvq9d \
19fm5ro i -6ubd5lz1 b7usz9xc r izm7zlz6n4h 1aympdax13eo 10 -a2h37 1qm69tqk1gjk 19 17xdqdoh97z2xs10k5mzffoasfme8tv 82kvtiw61u3eg78boerlqtzt0lwz2uww j \
c878ynlj8m25 2w5aq9e97kjk s 6rb06z5nbbr41e0hn 17qduj6hlk0qrx29s 11 -1lpik7rubsvx 2fgrp2cz741hju4jk 1a -11g1fy6p260yfs7g7nguvb9dq9wf7yg92b20l \
296hbrop7a4pb805aji87s61yflpaddkkapds t uleuh8ju4n7m54cncp1e0v 73h3aj0oguix133iqk724q0 12 -34sb2tre54bw73jn3uxbw9h 0 1b \
3y4d7w9gjrtwtg2tk4nrfngqr5e5ggt7kbpvrzecn6v 88e66mx1yspgakfp2ifsl221kfmgcfef3kulz4pyt50 1k -1hqbh67mglbel8ybu9s 3tb856xc8ll9dgafax9 13 \
-2b1f4kt3o8nnrl9ls6v26ngt8obb5v4emdvz 8u6mu9mr335rztk9tjwrgx69b4rhrgszwmnd 1c 7wo7tevg2ewn1nicgxaz4kcgd23edyo4w7i7gkhirhn3wlmog7ofw68 \
df8wilpxxp7v38ep2gdqz8msxxbewz3nd1i0u6hh59rfk3qa7a4bu9n 1l 1pp8ruutz5fj52id6p2hgd438wwr4uzhxq8 sxbw7f5qgnfmw545yjcbcu0ugsoiuzd2ysb 23 \
-6if6sv66np68e96wac41szcbaahpmsk64g00 @9,1 1d anlskw18hc1y7engw0oayvhjm0dvitxi200gi126hcc9ct7xsbsh00ud7an00v9yyt9t \
2oi7kw08pbbqpem80y9jg5jk26nncg4czdeogpbqk1ou1l2rx0ud0elphrathcod48qju 1m -bbug8hhjbwipyj9fh3qqh055ab6wwev1l5hevsm94d2cv80 \
1dwqtpjvpyb42631novn1ypmb9ne4iec9j164k618yw166qn 24 -aqd1znmagjc656v6ubgj10wnt2gd85f20dzulincfgtrywc 0 1n \
2wmvz9eebkurro8qcmqgnag7r6pclfqivrkxxedjjdbhhy3yykoq84htz98y7zo9s62bws955iw6q8hkx70u3khh92d51vajup1edc0 \
8yexwhxv8ojw226l3he8rwve4zrctvxtjlqtr41x1bfqke5v84zdxxo9n0s175xv7wknp3dws2a1k38oc1jl0vg66ekfno0nflr0ay7 1w \
-5xh537emtkxbthhndbbl25jn3ffcon9gl32yq0tyy4ckil0hf2rvp5bv6da5mc7qf6z7liep01hm008ecmpzgqptqrve3ah139r4npc 0 25 \
-fja3bxrifvtchz34p40653extlptnghpnrqqtm51qe3riwtams964k1r2af7lc4m6azsnq6tmsjfc4329tn20x39eix8vwbd6sqo 0 1x \
-52mm3z9fo2ryqqb7945sxpt03xeupq3j2xbl65z4mzjz4j2md9c0cxx9vgd4mw3mzl7u9emm070yk4xba3ifx6y0im1gls1l0nihqeo39lgef7h \
5m7vik12gpk0p5u25qg7l7r914kxgoi2k3kuqh7sakfcvmfj6v3o9lnkjme4ozynk6jstqug7lcdp4e756vdbni91sel344ncno1w2oh9j2pw65 26 \
5myqiktik0pnbrim5a7begddahmtklh3znm1awdqvyggyua81qruxoqsp5178okr9kac3extw1xht1298dnm1y4js230bcnq9ys4f1t19l9ek40 0 27 \
-9un47b5a3fwqb5xfhn54dapgwp959ixjik4ixsl5xn01lv9u42snsmmtnrairtv3bl2cp0rpicy1so6tog9zkx9q9b5grw8qiden6ftgphh5orrevtzf2o \
g2hasz9e2a0fnjfl65hgdmknqul3q3ufa0wv9lx3vqj1q2d5tdozl89mrnoc6y0lfyanyjmcgcwq0i24bsvpqdh4kc345dxqdnmxkcfvn5h8oohwvxiavz bcwjfx @82,1 l5kqpj7hulz \
kve39wuohiio @18,1 tj7mzrmtadwtewqiakg @y,1 2ej5d5ia6518lxq879a64wb09h7ufwbpbwu80 45q8h4nn5uxc6i94z2mx5w4uxsy6dj70sl3idoi3qwo3ik7x \
19jex7rtqlqmcarf1mj64tkr3ovza7vefjxfqdtlvo3nw6h34 @q,1 \
3im1yzkbjw4xwbkmjphkv9aqh6o2sjfnm9q9xgqkqoe0v0zmsrepm22c7hoeddftepi23xjqoskrwkumso97m5gd97o7vu5to96xrv9c @j,1 \
1w1k3nh7fz3zvy5pmdxziwacxtvz5nqc6ktx1c2st282kni0b7tofaz5m2ws6vkaaoai7h4ecbiznczqn671ou3k2s29r9gaa08yr6wuricpzlm1vy8 @f,1 \
16od2w4k37lyk7cwfeq7wtdy7twmzz71524v28mvqks0b9738knt39b1dgywc4qf4howjktn055tagd3d0r7ng7v25o33l2ob8di7p9bpbshz4m64v3pi6ys2kg \
6noq31swqula14i872ewgnqhpkmeh1vbdjp2d23lkp0c7689tbu9dflty7sqa8xagp18izcn4pi6m2bk5z7i48bqr1ohyn4izn07evewx10kixg767xx0h8mb58sr \
f9dlwclqeuzl94t6g72aamsb0zat0u7olfa66age8k95xh40v81gioeznhzrmfesja1ai5obezjey2s7lngiffosnem7wozs1uzhi8rblmukvl0h1j7uazv7ebq4f25j4 @119,4 -eha4dp @27i,3 \
p8h7 bwo3k 1b0o5 @33,1 @119,4 @27i,2 -8odqf @98,1 16vylb @a,1 1aefb5 @4ho,3 @119,8 @bh,e 9n7707lq4w3q7mt 840q7yllybranls @bh,4 @b7,4 kx m8 5v 5k 2j 0 5v \
0 57 4g 1b 2s 51 0 1 @aq,2 4p9w9 @ak,2 4q7ut3 0 1 d @9,2 15eg5 @bb,2 tmnpp @1ch,5 4576l @2y1,5 45z843 @l,5 17 @9,2 7 @bz,3 @ch,2 n @9,2 @1d5,3 h 0 1 7 \
ntc74 @f,4 2pnhr @l,2 @1dh,3 qvbl @12i,2 rn88d @6,2 yij7 @sg,2 2v9u5 0 1 24keb @19,2 8i9kt @1dw,6 @1dt,5 9 @7t,6 @i,b @3,3 40zq3 @2me,2 28kgah @20,5 \
@ah,4 @20,2 33 @c,2 2t 0 @3,7 y gjdh2l @pv,4 e 0 @10x,4 17 0 1 1w 0 1 2z 0 1 1l 5ighov 1 81 @o,2 4x @6,2 w2 @6,2 xo @6,2 1ct7 @6,2 5ifwta @6,2 47p @6,2 \
1g4 0 1 rb 0 1 5r @c,2 c5 @c,2 94 0 1 77 0 1 5v 0 1 1n @f,2 47 @f,2 18 @6,2 38 @6,2 2w 0 1 v @9,2 2d @9,2 q @6,2 o 0 @27l,4 1q @c,2 1m 0 1 i @f,2 h 0 \
@1tg,4 1a @f,2 @2u,3 15 0 1 d @i,2 12 @c,2 c @6,2 z @6,2 y 0 1 7 1njci9 1 1 89oqj9 1 1 2r88uf 1 b gjdh2i 1 1 13owc6 1 7 5ighou 1 e @f,2 11 @c,2 8 @i,2 7 \
1u5hwa 1 15 @c,2 31 @c,2 21 @6,2 1v @o,2 j @u,2 bp @c,2 3p 3b2p0i 1 5d @r,2 1uh @9,2 x1 @6,2 5nt @i,2 gjae4v @9,2 40j @u,2 1bm 0 1 1cv @9,2 3d @1c,2 p \
jug63 1 7p @f,2 17 @2c,2 n @r,2 j 0 1 6p @l,2 n @l,2 51 @6,2 g @i,2 b 19sq8i 1 1s @r,2 @43,3 1h 0 1 1d 0 1 1 6m5e1 1 e @1u,2 1 7msdf 1 21 @u,2 @3o,3 \
@36,3 2 @u,2 2 @3r,3 @6,3 x2qy5 1 b @2u,2 2b @o,3 @9,2 5h @6,2 4j @i,2 2q @o,2 yn @9,2 yj @3o,2 axt 0 1 1nj7oz @19,2 1mz @9,2 3 u58m 1 un @i,2 j7 @2r,3 \
@u,2 4 @23,2 7v @2x,3 @o,2 w @13,2 2a @f,2 1z 0 1 p @1r,2 11 @10,2 a @i,2 7 @39,2 @20,3 12 @l,2 @2r,3 b @u,2 1p @c,2 j @1o,3 @2f,2 h @6,2 @69,3 n @4r,3 \
@i,2 @7o,3 4 @u,2 j @6u,4 78ryav @bk,1 -e3c9x @d7,1 -1loajn @ci,1 1juczt @6,1 kfh9l @4,1 4cdqd @d9,1 -38rln @347,3 -88m2t 1creed i -5wnk5fwb bpe4fnwg r \
2998ryctsu9h 4csxqqef3zls 10 xjp4z 28n3zcjrbb4 19 -6k7kx4weetzg41ftnni82go480ogau13ytdp28g4t37 bcrq9grygvdxndg9egsotaa6o0ucmbx2wiacl05s1tp3b4ikg j \
-1z9d9nja8ll3 llbazdv6ssg s -9usjeuv0ahqy7j7 37p4u3iae5gbev4 11 -1evjoetxg2a5 40mf1mduzote9kw 1a ds6v5zc4fc9irhmgjvh7rw4or8p0ua6v7eik2g6d30kxhvlef \
42m7t5arpzdtjtbjv2itffh2xw1t76p3sd4q2vlx4dqye94cmkw74 t 9gs90tzmx1a2c5cw407v8kj flm6kp4o6pyhu2qd4c2kn40 12 -26t3qpe7m0e8r6bdh0ed4x 7st3ackc3cz8x1d6k61abk \
1b b6gyn9xda0sw0gjf696kpgeq4so5g37j6e0kcbutsoixu4xcakolwz 7mihdkf3c1n2g4wjvuri4jdawbdpt3mkqbl8xeuv2pto8pj5ya0vb6kmblc 1k -28lokvy9why8u9drr4 \
bshga9v32awbo8jcp9 13 -4w7m7pf7b1g2oqsmo49kttisjmdr0kkszfa0 rp54zjig6foz3n46a0uvdjv2dtabdv49w0n5 1c \
3yarzad9avf2tftvoswxrkv5o2ushisrkjcx9cpftgq5a27ls35yl023z2jr7ibnp9y2o 2t37u6whp0tw24xpkg9hj4egvrp8hc9qjxshv2lxvuiw5di43jtyizbk96syr0l71o8yr64h3v 1l \
88udkknhovy0js9jvvd1pndyjilw6j4qk83k @6,1 23 -9yhflflcbky4r96bpvly3zrzurlh5wy7sw00 0 1d \
-1xne7zmd65nr61ph5fik77ck45mx57ltzq23kapttycoqsvi0wdjouw388riiv5xzkrt52ycuqtxqlg8ckgf95 \
c1hnzxrajgjuzx3mslqc5s258d7vudppag3thze7dymmmq3kjx3zo5tg4vo9tg9o7n73o6bafl8mppchem5f5q 1m -2aqovwrgwadf6dbymkc74feo9n63b4ngl8ihhsh5k15oib5a \
zms5ilzbmikx1as4e6wy6eq68ewn84qw6au0ywdgk3ippti3 24 -klfe5uon2zh2io06zpzz15thc8usx558yzcl6yizlgrbyo0 bvldu7brvi6z0fldgqaze4wq2syvqpkyq3m0bmship68klu1 1n",
  "-sxmi6khewwjn4upp9gbkgacnjj2dmxvpea8xwfpommvmy1fkn13o0ob0namwh05qj5h2nbid18fwjww9irtnku71yhfgoq85o5k51pzfywiilmt3d3kbyu2qripbwl0nnb1nm7w1s \
13skcxy6a85ifxqp6ufggx7ooit6x59m8zjthozx6rhqpmkrr1ckk0jet967pqkclipwnnzbio6kto1z06egb8fkyzwf3gok7i9qpnf4d842qk1qkf3j7nhzyoe0ssb0bl23uch0jbt 1w \
-eyrxza857qem2ymjm713nh2kwiubbgv2dvdy1kcd8jbmuormga1ycgqa8w3a5eugzn9vj6qfb8stub8ybvj2kb9rn2qo6c9wvrxf8ravzge0im6zguu6gvdbsw22vgkdzp8mmwvncw 0 25 \
-eyvyq45c73ygzeejz6p98giqx3wluu43gjvyhic793flf3zks0p6z051qnf7kgaaj08zb0c270x395hut32kx7fcrydmz15h6iyhmc4kpwkyo99btpqky4onlof90t5o1qwev48934 0 1x \
-1pyb270t0guulltyb1xdb6x5lnao6qfredh5n9s4c3s4tytegftlj5ft89ykshqvp1ttp2vmdmdcu8w8qg6rz9xkd5vn8hflvkrqwr3bxmun1tpr4t7ilzqrasm5wko2crlpvo6zd84829iqgvyvm \
1r9ohehpbet2cpomdxl3jntz45l0pet328z05wc7d1yelxhlyqa8bo66vdq3e2keiamalgzplvfovs62aerlrxsfl3m6bhpsbhi0z0i5vb8oz2zxidd7wiayzxfk3dxrfyl3y22kgiulrg6kg229b 26 \
1v5idplcstles1lncik3arbcicyameki3uivh9xl360ezjui0mnwswu33ogmbvs6d57ybniq3a4xzfhgqjgeao6atqcgju2q93veknegkr8idncelsdk3ngatlybvtgzl83zr7fc6hbxvh9ecv97k 0 27 \
-3pvc981mo0xoshcuu7gftvcoc9onhl7ho9fgpmn82de91ickwds7q3osdn2w68zflsrcwq0lt0dpsxqryfy9yeyozda3owbbxjoxpdidcdkg1jzp2z6pd1vv0xydzb1ojf6p0jy6a5dyiwgpsxpqy3rgl\
c \
6gae8sv00i34rxsgiv8to3zgm3cyyuicajf3mp8c8uzq7wos3kz5gzpok7t3j3pklv7anka0c8cy4zhv5iekiz672qd7ozh1atrdf73xjvbj65dtfx1uu5ouald8pem7ypijvhfejxxp69xthshg2o8vxp \
9hbssj @29,1 hhmh6cb81 mef3thhl534 @18,1 1c7var643hjznfhe29s @11,1 84njoq3uq6vmnxwolr68jmdpn76qjz4nbabk0 @u,1 \
7xfd8g0s2hdcq8ljuxqhz0cxiu26jia3axc99173uxorh8j5s @q,1 \
h97o2awpjt0fb0ktec50ocig3ghmt5zcq7jzc8zu5nraxz3x5awygau8oe8edctjh7usx9ukd90y8hftnq65rz4f5biq7mf642j5scp7kynphon9sb8uh52k2gtmbl71y4rivqjuubk @j,1 \
5ljz49l1js33qmq34an7ekgb2vjkroeflr3a463oas7eqsv1cdwjd6d8h7mhndxncaa0n7g9lpu3xgsc99cpb82bgqh69zko7mx035dzvkk37mwn805hc29qik5qxn9pndlcc0j6amhh9kf7tmfq4g \
@f,1 \
elpp6pkr3xupm51mpsnd1tue7eubpqtxno91t6o4cgu9jvq2b3qz82imo54mgdj76orpoc16zc0viz5awah732r11480wqxz7xx6swuyp9w6axxohfq4ysy7we43f2wrv5c91r4ghq70kahpywu5p55v6ij\
bpc \
71k6aw1e41ieekmofy4072czobl246lb5rrpd3qdsm97x74jgp22ctmfwkj3fxptakjdczph3291wchr9gprbwf6l3sm5umd3si4gu5feq0u7wg3j7sczkekzrmisi7t633kugtewex3itwtyt97ctla09m\
hz7fz1 \
gc9uvg1ludnix2bba58l0hebrhy46tkqb6b2kr8t4i7pz3nsxbz9zqe5b11r76y60g4b5ihmpj0mfvdbz5zbxf6drbjyord2a4otki5u9mkx1iude88eymf00f95s28sp2kgxjw5946iovpauhlsunummsi\
kblozkzmdc @4eg,4 -rc9l5 ntc74 1muk8r @31,1 -1pk79l @q,1 @4,1 0 @kh,4 -gr6gjx @8,1 5e4tvt 0 1pwr3 @gy,1 5ipv07 @6,1 @406,2 @vm,4 @4,2 @2rp,2 tosdd @s,1 \
-k140v1 @e,1 -7vvd8h @4,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 6uwjis9nkjmguo321 \
549m2c942qd9avbi8 pw5sillrohzracxp @7,1 5fujs9 @gc,1 5v @33z,3 @k5,4 1h 2s @a,4 31 5k 3f @jh,4 17boclb 0 1 @402,8 2 33llv @40k,2 2irp9f @vs,4 1 eyd8d @6,1 \
@1xv,5 @4fg,4 @o,4 p8no1 0 1 806qv @je,2 57ilz @iq,2 6isrz @6,2 6zug9 @x,2 rze6h @2ff,2 iw0er 0 4 24km5 @1d0,2 1h71uv @1m2,d @1c3,4 @9,4 @1c3,3 @9,2 q 0 1 \
2gjhp7 0 1 e2tz4s @ft,5 5 @i,2 @1c6,1t g @2go,7 @3zz,5 b 0 1 j @9,2 478tzp @9,2 662beg @6,2 j @2hr,2 a @6,2 b @c,2 @1za,6 @4hp,g @3,3 @2i9,17 @3,3 b \
@1hl,6 5 0 @o2,4 m @4u,2 7clzg 7clzj 1 2a @i,2 m 0 @2el,d @39y,15 @3,f cbwkl3 @8t,1 -26o8xp @8s,1 3v0iub 0 1go60v 0 316zch 0 2obhiv 0 -2r6b @5h4,3 @c,1 \
2wjxu6k i -1hdwz6pgj 1sjf3ypog r 1924g5mvuh45 6053303ze1og 10 1s4wn9 1c14oo0vv4dfk 19 cu2fnvzyfgsgtryb6e37w15d6ouflck59 \
1nyrpwdfaut5r735db2649888mgrqplee4g j 2s6ym422xidxz7 u25nh0f0qhjmo s 5kzqwofm5si60jksz 1oeh16sf0jq1ists0 11 46pxeazrpbzh 1v42xbjkolwxow1340 1a \
-4fdhbys5hxexehohauk82x1plaqlj7bc057dpzz 9b5mw7nox5n16ia7bv613z87v818e1rdqy72w3k t 1qxx0zafox3b5k57t8laqjvd 5fqhd68h1quvmkzf4l2738vc 12 \
-2brshofus9b2t6hqkg7fn6mxp 30qpnbgpgyx5kjnoejp7xsxeo 1b 7ua7cg7dvwytrvzj501wukxbm48oghuppjnw320in0np0f mmkg10y0cjtryeh9jbrx2vgpde56mmlblygpryilp8ewvk 1k \
-6vkfqos5ne7l9ss47jsw ocp0x1h4qn0w967lag9b 13 -q7oxo45ra97s3gdorp0v7q7xzlvbfxj4r2f5h mloxgjq6xqeckxk3miwdrel128mobimpp3sks 1c \
kuttdqypmti6zspn45a1vm00mn1c2mmn8blcztcrmxhd0so06n9y1pj860 1eski7w74kfehnvpr9lswvyy965f6eaoc6aywboixohh93h6p4da4qw0xvv 1l \
1dm1v4jyqq1homocjw3pxa4jmc7g9o7co07wg 5nf8d4xjqfll58e0wmq3fun99k5o2vnof9y57 23 -30gbjkvjcn8z8bh697wyjzon29jlcf8zynsw0 0 1d \
21pq1jme95mu2to51my7tgmwpmc0z1o9fnagn1mosv5m8mj5waq5z8i7c7i67kmdgrxcb9ah 43shpzm9bcp4x0nsk3bk59ziw2xb86k1j7s5aggyz5z2309kmlznuea85j6rycvxldxsmon4 1m \
-340ma1axtd0820rm810ei0mdwx3qk873wg3loe7xvnm0azzph esp7wms17z5jzxvmlap0bnomfmdtnfx4iotqabjxkkkba5414 24 -1lg1eocdfdri8tgwgo6f2jmnsih245m23ausmiqcxhzo6r1df \
3p6az5p0azsdzzgwnbo92wx5lwlgeuza4o7fkkvze552tja0a 1n \
wkel80ygfddbbelrr1txvhar547jmb5f8nntoar2pbeismstdv9g8dfeucrw8uy9sefhhoe31z5c1g3ugwabtizmhon7okxms5nnqfbudgw \
2tyapmxupc93xf4ch7hg59oq66crgbq9zkvt5mka47cc51b9dg7awxae39aiyvsbk5eq09shao8ay5i0ikq2derb63mv6xvqsdzayeeg0qv5 1w \
-1sacrvqgd6nccc27mgo4n1pbyzcosnr5kgk0pe54eqsax924n0rbsa6zdh6bb2xn1unzrc7tbmivicqs2oqcjpg91o64e0a1jyn347izdq0w 0 25 \
-2vlhgayvz33fbxow3hcirul2pgp82jkamp59vst0d82acf0nnmaf9wnvupmjg0stf3smpecgrpli6tnx7jxcknew3c303gup1rd8xln0g 0 1x \
-3wgzy2ctczh5alfioq20xx74f2z1mhc6qsse0b52qqlbi2xtfozvsmalfxzge692076e3nkmfbsju7ut8q4clxi6f5z1q5jouzbrv0dmjyb24ckqplc00 \
46s35jdh2awp5va8jij5dyoa28ml14eikc6zmhx9p41rafyksoshnal92igsuik661ww3afrvo7vfj6f19obqi41bce03vsyrmms4k8e90ia533rgzn01 26 \
3zx8iwyz56f5569fsc5zprr1q3iawmycd528yr6ci14tnwrhky081zcdtr6kfv7jqxyv47i4arr442o45ucuajmvz8204a0setmh194yh8uiivqb8u5r0 0 27 \
-3ldvn6g1t2d14pohbcdkeh5up7toau0bolo9w3pr48o8worzsmdu51iuswpqttpt3fj6fvb2zsfz89m3tepxwiv73g9agqtlln2r8a5rcet3muxuwq3cv10jj83 \
5nv65szptbminxegb2psezq1jz6t3nydufhtpfqgn3gn9fnikge0v1ey8zks8nf85e0utcjx3ukp79aa55wdy4kgagrdjn9vqnlxhrdf3pca4z4omt6q1nslgyt q4zgjn @29,1 5udd8chs3vr \
3ubw7ojtul8g @18,1 2uahm7ct3zk3bufk5kikg @11,1 1rqx2zeh62doyglp3vqg37c1uyllru907ts4qo 1ul5hkui5hw6zzqgbnu4jggksyaq7fhn2c3psafzp2kjern05 \
ek24qnfbj5nowyykb8o19agsn11wsgr6pqkde4m1aqd3bp1q8 @q,1 \
wlosxbf7y70egl2yzwcfagzkbfvq3pe2oqtaqr3cnwvb4trqj63jiz4ejtaxzg32g7dflygjfdxxgx4mx3zwqptomu2bx6ybbvxevvlisum8 @j,1 \
24i3dmaqbn9y6utlyuf64betzni5el84ozxl4yl1hy7vhj1k2o3bpn90whnh60yrrbeesokhwjr99eg853uzv1idi3n6rspdqvr646gouvfpb44ljbiqiv400 @f,1 \
ebi11vzjd427es364g6tfv50k1mngdk09lm2i8jwnkcjw66icrsnx9l1bukd4k0szq7c6xsp3qee6yjnk56pv3fcvs628zrfg1n7w7bebpur3pli1tsu2padh1z1h6o \
4fva2nnu5ar5oot5dq06mfhy97tj8teo0t2tr2pe2bv030pi8rwy4aldyo21qqovmfvfhg0j1k3d77daeavd4k5glhyqxkvxh8zmj2zfbfnlk8i3xhglgy4jdf8yol5j2h \
ar7w8g1u175t6pon25teco2abnj8962w0jh1vob69bt3u186gomb5m8hc1orrgrzj8z6b97o08okx42715nnwb2dge78dogo864v44sma0fpjjc6s4wwo9s2yh2ha9hu8v5k00 @fb,6 -5e4tvt @37,1 \
-24ltz3 0 -2p2exx @fb,7 -1muk8r @10,1 68gnx 0 12isn evu4g @fb,a dtd8f @fb,5 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 \
5sq2xubv5f51rm45l abvq6efmx4v3oezr4 9fi4x67p7dy3cl7qv 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg k3mwal @g,1 @f1,4 @4,2 @4tx,4 @8,4 31 0 2i \
@fb,4 d9u3wh @ew,5 @fb,2 3 bcsuh 0 2 c9mif7 0 @c,4 ckjhn @ek,1 @f8,9 3 v1r5x 0 1 wakbx 0 1 19ib3 @yg,2 73xdf @f5,2 9l6f 4ng5w 1 y3axx @f5,2 vp83 @2ue,2 \
368vil @u,2 36ckzv @1b6,d 5 @20j,7 @5h4,5 n 0 1 cqpk1 @9,2 7qko3b @214,2 b @6,2 1 @29o,2 1 @29o,2 @29l,z @3,6 l @22a,9 5 0 @3j0,4 2s 0 1 gjdgs6 0 1 12 0 \
@22a,a @4qu,12 l @1f6,3 2 0 @134,4 1hiovu 0 1 30dcsw @1f9,5 6 @1o,y e2pacd @6b,1 -2e69bb @61,1 qspxh @4,1 1ebx0x @4,1 1p811n @8n,1 2vuu81 @4,1 -20p8j 0 q \
9 3pzlnd 433imgs i -i7x2uuqz mp7jgt7k r axmiiiz3i88r 1vkq6ambmnaps 10 -zeyor xsd35b5tbncw 19 kmhbqjobmvp5692e4qllk2nl8ydwznq9 \
3dhjyzq6n7cjz6x5wz8rohmf9fil1vgvsw j jwrdfqs7kzz07 6og2f498r8pco s aatqvosslol8qioqi1 2revz1c9o124xfwoao 11 rcv0e7m20s3 gkhbu81m06ctkng1s 1a \
-5xtsosj3la4rt2uf4vgafcz75kdogpfxwp2793 bwxw5qu75sj0a0ynlw6d19y3siouxfqtyvgwzk t 2h6sli9crc9egp3qlr6twv4h 69ol7c3yhcklfm8dwaud36rk 12 \
-2wd1be72xccqiimhkclo6s3kf 2ykm0gpva6xq4dhyk94c6i70g 1b 2d3wtjpslm139jqwmxjn8qggrnbaan44l8xda2f6u1tm9 5zjn0b0z61iykuog3xxkpy4rwygvvs9pdg4w1gcpx5ogg 1k \
-15luj5l9kchduxzv8q40 4h3mp9ornfkpzu296ovd 13 -1davx0dh9b1q4688rd7tjpn5880m761pxf1x3 1im4r90xhtqv51g7mcxem2vgt6ffa68db1tqp 1c \
k4jjbtsz8r814osjhu24lce2edrnmd6ej4znnvin00z115j0917na74y0 18mopzairgoi94kiizy2scfvtp4hxok6oumwwxa5okviefj05skh61u6mb 1l \
bcdoof9x5i50esd2reebq3inlgro2ise6olc @6,1 23 -2x1qhww6rhqyjcsk485ypcpvzilf797xd9ts 4yqm43cv2pcnd80oxwhowzl5xb7xnh4hd98z 1d \
2slyffdfv8b9nlp0oywxxt4m133n6o71o9uxw57wmh14qqvyyi5jnlyi84qmjigirfwvp95p 5rr8k4w7e4wkepr2mxtf6wbxqwokd7hxtuq0xvilcz0sq7iq1l8f7duget854pyxr1jz63k7 1m \
-5bfom5tmbxohsjm0b5ri8swjdfzd1cwcum7j0bfy1ls4pkxdko n41kofg5ld3cyse14y2ydl13eanwidr6ybrm6k7w4iplwedhlj 24 \
-8mfj8lrh19q7tvlyromcux75asgc6src85gbz8mytem0p9gp34 0 1n \
5htq6aqsyx3mtvjeezpa77rwuu1k0miluebrg0xap41hqj8j8ezipy05473w1qnrf5rt3jap4ixg1tauf5xu2jznofzwtx4l635gfg0h416o \
jbd46aiclbducgwcnijaa4705bbe6pgv6phmdjpsw5leozuc0g2wnr2cuph6w5y2go7oqq1l5a63o7gqdc5f5p9u0co6z6tvnif3w68rngfj 1w \
-boa5mg2dv7ya75h7e2y0tqqxlia9tzo2d2r088yfnvrbl91tlfc8r2so0xlvzgpftttkjp6gsums6glzh65j35a2exvrgoz41odk7hrqfuv4 0 25 \
-1h6ub3eocl611ckh2y7ra5akfp6qk8fks99fobhu8xdjpxxttk3vk7j7is928o1z68244l1bt4mqiltuhdcgx8ow3e7onr43ya9hr0wi68 \
1ly3civj1ry5j1ep1yjluucl0fxy6k4elk4gv4n5eogs82zj01c8pz972k4fkohu7e0n2864rfuib0me740g9h3ti120kxkhmyj9boiqaydal 1x \
-4pymvdu1zqlw5s13slqutbhfmifqlqtnfaairrnshazljvuz672i0exkkjmv08vlr37lq54zl4t1nz6pmac4x5ekomymkzovwu70avybwrhzntkijjuo \
4wv9grw3azt8bwenghvf9ky1xq0r4olibu9ont2or09jvh76jjaoe5wux2rownm71oxud2qbewndjhrcp283yf2ztoypsv2dmjstc44y6uwwo18k863j 26 \
4thbow9qdd67mtobr84kwrfc597ioto22jg7kvxljb89uyr5jjiuy4972dnen4bxstf3tlk3n33zkbxkwi7re9k51pqf9pja7pin66cvx2lguhqgy0ao 0 27 \
-a1b9byk0sxyit1k3q2nlrqe5u5gufveqipl79zsgivogxpzrz44ov1kf6l3274ndhjtiic53bo4injp3jorkj0vxquvaplhwfrxo2pj09zjxbqjbsndpnwipvy8 \
f8x95ww50l447m9ot8piarejlhwqqn8h3n9le7zn8eerjhey3njzx3dcktlxhg9bjg6rt5wml93yc9xeo6d47h80sg97rjaknwnxafyw1dll5jswi4e2z06xf7n 10rvnm7 @2d,1 60egkt14a48f \
3r5gcl8n9alfk @18,1 lb2vlgkfxeu9l5escyyo @11,1 ep7hjb5sk2ei7qqv4qp16363w8vnl346csy68 1xc4q1acgs3a2wd63eu8v4r3a6vzpj59kuzaujonodk4tp74gsl \
d4gwz1e8b1ojgr0ucjiowuqepgd63oicw6a2e4y1sg7enmpmtj4 @k,1 \
gamrjnkitur0ienrzeuix9ldqtr9jlbopraze3mq6a0ixbn9pig8hq90fkjvapz5orj1jvt2q8lbl5ob7c3srucff47uhrip488uise9a5pts @j,1 \
2pu1931ucyf8ilhmgjprjb69vtaqolapwagwgdvlhaow8euq4vh1w2f50za8g45dguunap5dkyjyvlirmmje9dujyqjaq21yqm85131tauizi01sd0pnuhog @f,1 \
11brh8bzw2fuvq1lb66vz3uclrek59bdx2twwcu5w2amd9fd72e2wdiuhcb00v3ecrfsa1b7iahw1u8sxs4zkgjllmcpd3yxhm465nng05gzmg03i6eeitqqzs3pw9og \
40f1bjd933v308qqqfrkq3m9ptq8e5jmxyc3by4xqru62pvx5hbdeevkqcefxxaemdbgqwf4rz10o125qf216l0c6t298lb7sx4420z39ei1g0y7v6ev09bmq8fliq2pk0h \
9nje8ors38g60nvajc8dhjg2npqj24e8j5l2l90a6ggebasl8njrpzt0jrfrkz52wo633h491dsptz7u2bjpl6j9uxhzczzjou9mttzjcufibajm7b65nbejh3nbyeb4mtylzpc @c8,4 -cc8hh bwo3k \
-2fmbep @o,1 -80ni3 @31,1 @4,1 @1ai,3 0 1 -ey57in @8,1 -2x0a0l 0 frprx @3j,1 2gmrz tro8w @ce,2 @cm,2 0 @3ji,3 @8,2 @ck,e 8tynx0tvnwux5xvtf @ck,5 @ca,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0194Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0194Rows : Rows :=
  SourceModel.build half0194Geometry HalfCapacityData.lines
def half0194 : Input :=
  mkInput 64 2 .bound
    (3773316033445049103690952136182558190749479488540284011812679594516368377507743 /
      22317215278667040233812030110313778527997291435145718040000000000000000000000000)
    half0194Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0195Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0195Rows : Rows :=
  SourceModel.build half0195Geometry HalfCapacityData.lines
def half0195 : Input :=
  mkInput 65 0 .bound
    (225135738064576422249549295828900317337089707693 / 1130607804585745326067293750000000000000000000000)
    half0195Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0196Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0196Rows : Rows :=
  SourceModel.build half0196Geometry HalfCapacityData.lines
def half0196 : Input :=
  mkInput 65 1 .bound
    (10112954620253965943492002410205823898627217910949827720338151802454617984665876211 /
      59648230918243306194529396411246174955059693847833682383750000000000000000000000000)
    half0196Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0197Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0197Rows : Rows :=
  SourceModel.build half0197Geometry HalfCapacityData.lines
def half0197 : Input :=
  mkInput 65 2 .bound
    (106088436381841334188711371606422862711281525230964616001464311805698522958835210913 /
      646189179266185117838424294917777907879523883546505637997500000000000000000000000000)
    half0197Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0198Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0198Rows : Rows :=
  SourceModel.build half0198Geometry HalfCapacityData.lines
def half0198 : Input :=
  mkInput 66 0 .bound
    (24644596202859960459912374420065282297410574754960623 / 125000000750000001375000000750000000000000000000000000)
    half0198Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0199Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0199Rows : Rows :=
  SourceModel.build half0199Geometry HalfCapacityData.lines
def half0199 : Input :=
  mkInput 66 1 .bound
    (3014125090701610011691155334338018622354032932685027482506430627573523 / 17435324541070572062947267003451483765473210375000000000000000000000000)
    half0199Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0200Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0200Rows : Rows :=
  SourceModel.build half0200Geometry HalfCapacityData.lines
def half0200 : Input :=
  mkInput 66 2 .bound
    (12691740984485870070749789065710011357929502998084069974390267379831839891850091 /
      77490330131292026220644550751051929832735431320119065000000000000000000000000000)
    half0200Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0201Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0201Rows : Rows :=
  SourceModel.build half0201Geometry HalfCapacityData.lines
def half0201 : Input :=
  mkInput 67 0 .bound
    (2219362608204094986050057896863749208876767652271 / 11428571302857143268571428160000000000000000000000)
    half0201Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0202Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0202Rows : Rows :=
  SourceModel.build half0202Geometry HalfCapacityData.lines
def half0202 : Input :=
  mkInput 67 1 .bound
    (406269999210296725317161145072985509440643979156740088978226823174841689324581 /
      2324709945783539420171777899951298189408976144741070125000000000000000000000000)
    half0202Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0203Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0203Rows : Rows :=
  SourceModel.build half0203Geometry HalfCapacityData.lines
def half0203 : Input :=
  mkInput 67 2 .bound
    (9853345961902686417173757954785707125114072453226439886553301506926601 / 58117747772822262983950202015139553419970233750000000000000000000000000)
    half0203Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0204Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0204Rows : Rows :=
  SourceModel.build half0204Geometry HalfCapacityData.lines
def half0204 : Input :=
  mkInput 68 0 .bound
    (1239459314684519017286007618430856642047759 / 6249999956250000075000000000000000000000000)
    half0204Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0205Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0205Rows : Rows :=
  SourceModel.build half0205Geometry HalfCapacityData.lines
def half0205 : Input :=
  mkInput 68 1 .bound
    (88105168756080829016777725809472004832670660118222193066103514342410492031 /
      516951343929899438717590231505495545663813439666250000000000000000000000000)
    half0205Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0206Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0206Rows : Rows :=
  SourceModel.build half0206Geometry HalfCapacityData.lines
def half0206 : Input :=
  mkInput 68 2 .bound
    (3650516898111759606006724735756925109077860363034864300693646934312445419 / 22155057264669828380548975237252647837922972657250000000000000000000000000)
    half0206Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0210Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0210Rows : Rows :=
  SourceModel.build half0210Geometry HalfCapacityData.lines
def half0210 : Input :=
  mkInput 70 0 .bound
    (4424004047379981953380243532542243062457925282562027604993277150524389583261 /
      21275306230037388938873784685298989995074133716295000000000000000000000000000)
    half0210Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0211Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0211Rows : Rows :=
  SourceModel.build half0211Geometry HalfCapacityData.lines
def half0211 : Input :=
  mkInput 70 1 .bound
    (288213097343235433255363057334052063926825926315046442969559121345684253822119 /
      1802405317986973624419623034692629148208836372889532500000000000000000000000000)
    half0211Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0212Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0212Rows : Rows :=
  SourceModel.build half0212Geometry HalfCapacityData.lines
def half0212 : Input :=
  mkInput 70 2 .bound
    (33454742745117964287253178618069672442190546620346475433408777265504111099028134190687 /
      216288635346684552280571443880868940728412158204487792402317000000000000000000000000000)
    half0212Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0194, half0194Geometry⟩,
  ⟨half0195, half0195Geometry⟩,
  ⟨half0196, half0196Geometry⟩,
  ⟨half0197, half0197Geometry⟩,
  ⟨half0198, half0198Geometry⟩,
  ⟨half0199, half0199Geometry⟩,
  ⟨half0200, half0200Geometry⟩,
  ⟨half0201, half0201Geometry⟩,
  ⟨half0202, half0202Geometry⟩,
  ⟨half0203, half0203Geometry⟩,
  ⟨half0204, half0204Geometry⟩,
  ⟨half0205, half0205Geometry⟩,
  ⟨half0206, half0206Geometry⟩,
  ⟨half0210, half0210Geometry⟩,
  ⟨half0211, half0211Geometry⟩,
  ⟨half0212, half0212Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0194_accepted : GramData.Row.Accepts ⟨half0194, half0194Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0194_check : half0194.check = true := half0194_accepted.1
theorem half0194_source_check : SourceModel.check half0194Geometry HalfCapacityData.lines half0194Rows = true := half0194_accepted.2.1
theorem half0194_box_check : SourceModel.checkBox half0194Geometry half0194 = true := half0194_accepted.2.2.1
theorem half0194_geometry_check : SourceModel.checkGeometry half0194Geometry = true := half0194_accepted.2.2.2.1
theorem half0194_role_check : RoleBinding.checkInput PartitionData.boxes half0194 = true := half0194_accepted.2.2.2.2
theorem half0194_source_rows : half0194Rows = SourceModel.build half0194Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0194_source_check

private theorem half0195_accepted : GramData.Row.Accepts ⟨half0195, half0195Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0195_check : half0195.check = true := half0195_accepted.1
theorem half0195_source_check : SourceModel.check half0195Geometry HalfCapacityData.lines half0195Rows = true := half0195_accepted.2.1
theorem half0195_box_check : SourceModel.checkBox half0195Geometry half0195 = true := half0195_accepted.2.2.1
theorem half0195_geometry_check : SourceModel.checkGeometry half0195Geometry = true := half0195_accepted.2.2.2.1
theorem half0195_role_check : RoleBinding.checkInput PartitionData.boxes half0195 = true := half0195_accepted.2.2.2.2
theorem half0195_source_rows : half0195Rows = SourceModel.build half0195Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0195_source_check

private theorem half0196_accepted : GramData.Row.Accepts ⟨half0196, half0196Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0196_check : half0196.check = true := half0196_accepted.1
theorem half0196_source_check : SourceModel.check half0196Geometry HalfCapacityData.lines half0196Rows = true := half0196_accepted.2.1
theorem half0196_box_check : SourceModel.checkBox half0196Geometry half0196 = true := half0196_accepted.2.2.1
theorem half0196_geometry_check : SourceModel.checkGeometry half0196Geometry = true := half0196_accepted.2.2.2.1
theorem half0196_role_check : RoleBinding.checkInput PartitionData.boxes half0196 = true := half0196_accepted.2.2.2.2
theorem half0196_source_rows : half0196Rows = SourceModel.build half0196Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0196_source_check

private theorem half0197_accepted : GramData.Row.Accepts ⟨half0197, half0197Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0197_check : half0197.check = true := half0197_accepted.1
theorem half0197_source_check : SourceModel.check half0197Geometry HalfCapacityData.lines half0197Rows = true := half0197_accepted.2.1
theorem half0197_box_check : SourceModel.checkBox half0197Geometry half0197 = true := half0197_accepted.2.2.1
theorem half0197_geometry_check : SourceModel.checkGeometry half0197Geometry = true := half0197_accepted.2.2.2.1
theorem half0197_role_check : RoleBinding.checkInput PartitionData.boxes half0197 = true := half0197_accepted.2.2.2.2
theorem half0197_source_rows : half0197Rows = SourceModel.build half0197Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0197_source_check

private theorem half0198_accepted : GramData.Row.Accepts ⟨half0198, half0198Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0198_check : half0198.check = true := half0198_accepted.1
theorem half0198_source_check : SourceModel.check half0198Geometry HalfCapacityData.lines half0198Rows = true := half0198_accepted.2.1
theorem half0198_box_check : SourceModel.checkBox half0198Geometry half0198 = true := half0198_accepted.2.2.1
theorem half0198_geometry_check : SourceModel.checkGeometry half0198Geometry = true := half0198_accepted.2.2.2.1
theorem half0198_role_check : RoleBinding.checkInput PartitionData.boxes half0198 = true := half0198_accepted.2.2.2.2
theorem half0198_source_rows : half0198Rows = SourceModel.build half0198Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0198_source_check

private theorem half0199_accepted : GramData.Row.Accepts ⟨half0199, half0199Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0199_check : half0199.check = true := half0199_accepted.1
theorem half0199_source_check : SourceModel.check half0199Geometry HalfCapacityData.lines half0199Rows = true := half0199_accepted.2.1
theorem half0199_box_check : SourceModel.checkBox half0199Geometry half0199 = true := half0199_accepted.2.2.1
theorem half0199_geometry_check : SourceModel.checkGeometry half0199Geometry = true := half0199_accepted.2.2.2.1
theorem half0199_role_check : RoleBinding.checkInput PartitionData.boxes half0199 = true := half0199_accepted.2.2.2.2
theorem half0199_source_rows : half0199Rows = SourceModel.build half0199Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0199_source_check

private theorem half0200_accepted : GramData.Row.Accepts ⟨half0200, half0200Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0200_check : half0200.check = true := half0200_accepted.1
theorem half0200_source_check : SourceModel.check half0200Geometry HalfCapacityData.lines half0200Rows = true := half0200_accepted.2.1
theorem half0200_box_check : SourceModel.checkBox half0200Geometry half0200 = true := half0200_accepted.2.2.1
theorem half0200_geometry_check : SourceModel.checkGeometry half0200Geometry = true := half0200_accepted.2.2.2.1
theorem half0200_role_check : RoleBinding.checkInput PartitionData.boxes half0200 = true := half0200_accepted.2.2.2.2
theorem half0200_source_rows : half0200Rows = SourceModel.build half0200Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0200_source_check

private theorem half0201_accepted : GramData.Row.Accepts ⟨half0201, half0201Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0201_check : half0201.check = true := half0201_accepted.1
theorem half0201_source_check : SourceModel.check half0201Geometry HalfCapacityData.lines half0201Rows = true := half0201_accepted.2.1
theorem half0201_box_check : SourceModel.checkBox half0201Geometry half0201 = true := half0201_accepted.2.2.1
theorem half0201_geometry_check : SourceModel.checkGeometry half0201Geometry = true := half0201_accepted.2.2.2.1
theorem half0201_role_check : RoleBinding.checkInput PartitionData.boxes half0201 = true := half0201_accepted.2.2.2.2
theorem half0201_source_rows : half0201Rows = SourceModel.build half0201Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0201_source_check

private theorem half0202_accepted : GramData.Row.Accepts ⟨half0202, half0202Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0202_check : half0202.check = true := half0202_accepted.1
theorem half0202_source_check : SourceModel.check half0202Geometry HalfCapacityData.lines half0202Rows = true := half0202_accepted.2.1
theorem half0202_box_check : SourceModel.checkBox half0202Geometry half0202 = true := half0202_accepted.2.2.1
theorem half0202_geometry_check : SourceModel.checkGeometry half0202Geometry = true := half0202_accepted.2.2.2.1
theorem half0202_role_check : RoleBinding.checkInput PartitionData.boxes half0202 = true := half0202_accepted.2.2.2.2
theorem half0202_source_rows : half0202Rows = SourceModel.build half0202Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0202_source_check

private theorem half0203_accepted : GramData.Row.Accepts ⟨half0203, half0203Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0203_check : half0203.check = true := half0203_accepted.1
theorem half0203_source_check : SourceModel.check half0203Geometry HalfCapacityData.lines half0203Rows = true := half0203_accepted.2.1
theorem half0203_box_check : SourceModel.checkBox half0203Geometry half0203 = true := half0203_accepted.2.2.1
theorem half0203_geometry_check : SourceModel.checkGeometry half0203Geometry = true := half0203_accepted.2.2.2.1
theorem half0203_role_check : RoleBinding.checkInput PartitionData.boxes half0203 = true := half0203_accepted.2.2.2.2
theorem half0203_source_rows : half0203Rows = SourceModel.build half0203Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0203_source_check

private theorem half0204_accepted : GramData.Row.Accepts ⟨half0204, half0204Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0204_check : half0204.check = true := half0204_accepted.1
theorem half0204_source_check : SourceModel.check half0204Geometry HalfCapacityData.lines half0204Rows = true := half0204_accepted.2.1
theorem half0204_box_check : SourceModel.checkBox half0204Geometry half0204 = true := half0204_accepted.2.2.1
theorem half0204_geometry_check : SourceModel.checkGeometry half0204Geometry = true := half0204_accepted.2.2.2.1
theorem half0204_role_check : RoleBinding.checkInput PartitionData.boxes half0204 = true := half0204_accepted.2.2.2.2
theorem half0204_source_rows : half0204Rows = SourceModel.build half0204Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0204_source_check

private theorem half0205_accepted : GramData.Row.Accepts ⟨half0205, half0205Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0205_check : half0205.check = true := half0205_accepted.1
theorem half0205_source_check : SourceModel.check half0205Geometry HalfCapacityData.lines half0205Rows = true := half0205_accepted.2.1
theorem half0205_box_check : SourceModel.checkBox half0205Geometry half0205 = true := half0205_accepted.2.2.1
theorem half0205_geometry_check : SourceModel.checkGeometry half0205Geometry = true := half0205_accepted.2.2.2.1
theorem half0205_role_check : RoleBinding.checkInput PartitionData.boxes half0205 = true := half0205_accepted.2.2.2.2
theorem half0205_source_rows : half0205Rows = SourceModel.build half0205Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0205_source_check

private theorem half0206_accepted : GramData.Row.Accepts ⟨half0206, half0206Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0206_check : half0206.check = true := half0206_accepted.1
theorem half0206_source_check : SourceModel.check half0206Geometry HalfCapacityData.lines half0206Rows = true := half0206_accepted.2.1
theorem half0206_box_check : SourceModel.checkBox half0206Geometry half0206 = true := half0206_accepted.2.2.1
theorem half0206_geometry_check : SourceModel.checkGeometry half0206Geometry = true := half0206_accepted.2.2.2.1
theorem half0206_role_check : RoleBinding.checkInput PartitionData.boxes half0206 = true := half0206_accepted.2.2.2.2
theorem half0206_source_rows : half0206Rows = SourceModel.build half0206Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0206_source_check

private theorem half0210_accepted : GramData.Row.Accepts ⟨half0210, half0210Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0210_check : half0210.check = true := half0210_accepted.1
theorem half0210_source_check : SourceModel.check half0210Geometry HalfCapacityData.lines half0210Rows = true := half0210_accepted.2.1
theorem half0210_box_check : SourceModel.checkBox half0210Geometry half0210 = true := half0210_accepted.2.2.1
theorem half0210_geometry_check : SourceModel.checkGeometry half0210Geometry = true := half0210_accepted.2.2.2.1
theorem half0210_role_check : RoleBinding.checkInput PartitionData.boxes half0210 = true := half0210_accepted.2.2.2.2
theorem half0210_source_rows : half0210Rows = SourceModel.build half0210Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0210_source_check

private theorem half0211_accepted : GramData.Row.Accepts ⟨half0211, half0211Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0211_check : half0211.check = true := half0211_accepted.1
theorem half0211_source_check : SourceModel.check half0211Geometry HalfCapacityData.lines half0211Rows = true := half0211_accepted.2.1
theorem half0211_box_check : SourceModel.checkBox half0211Geometry half0211 = true := half0211_accepted.2.2.1
theorem half0211_geometry_check : SourceModel.checkGeometry half0211Geometry = true := half0211_accepted.2.2.2.1
theorem half0211_role_check : RoleBinding.checkInput PartitionData.boxes half0211 = true := half0211_accepted.2.2.2.2
theorem half0211_source_rows : half0211Rows = SourceModel.build half0211Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0211_source_check

private theorem half0212_accepted : GramData.Row.Accepts ⟨half0212, half0212Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0212_check : half0212.check = true := half0212_accepted.1
theorem half0212_source_check : SourceModel.check half0212Geometry HalfCapacityData.lines half0212Rows = true := half0212_accepted.2.1
theorem half0212_box_check : SourceModel.checkBox half0212Geometry half0212 = true := half0212_accepted.2.2.1
theorem half0212_geometry_check : SourceModel.checkGeometry half0212Geometry = true := half0212_accepted.2.2.2.1
theorem half0212_role_check : RoleBinding.checkInput PartitionData.boxes half0212 = true := half0212_accepted.2.2.2.2
theorem half0212_source_rows : half0212Rows = SourceModel.build half0212Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0212_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0194_check, half0195_check, half0196_check, half0197_check, half0198_check, half0199_check, half0200_check, half0201_check, half0202_check,
    half0203_check, half0204_check, half0205_check, half0206_check, half0210_check, half0211_check, half0212_check]

end DiskCovering.N19.Hexagon.GramData.Block011
