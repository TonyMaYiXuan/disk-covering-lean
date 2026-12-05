module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block018
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6375, String.intercalate " " [
  "g 3 5 e9 b4 15 2s 97 b4 47 2s b p 2s 2 1s6697 89oqgw 1 1 5yc1s 2 1b1afz gjdgxs 4 rcmp ilsnk @9,3 7 1 0 4 3de09 @i,2 14oo5j @f,1 1 384sj 0 1 868tx 0 1 \
8p19x 0 1 8p17v 0 b 2f48wl 0 1 17k7ot @l,1 4 @u,2 1 1 0 @3,6 5 1 gjdgxo 1 1 89oqgu 1 1 44ud8f 1 1 1dm4et 1 201 @9,2 89oofz 0 1 j @i,2 7 @r,3 @i,3 @o,3 \
@9,3 @x,3 @19,7 @3,9 o 1 gjdgxr f @i,c 2 @3,5 1 5ighn9 1 4 @o,1 1 2 @6,2 b @6,2 7 @6,2 7 1u5hvr 1 2xyo8z @9,2 4j4xhe @9,2 34 @6,2 v 0 1 e @x,3 @i,2 @u,3 \
@10,3 @16,3 @1i,4 @19,3 @1l,6 @3,f gjdgxt d @2l,i 4 0 1 6 0 1 a @c,3 1i4hwj 1 9 19sq85 1 gjdgew @10,1 1 11 @9,2 @l,3 i @9,2 @l,3 1 2d1x9z 1 5 @9,2 @f,3 3 \
@1c,8 @2f,j @3,a l8vsx @78,1 -248mvl @7s,1 -f0ttd 3b2ozk 1h36wf @4,1 t4bn evu4g 7d2eh 44ud8g -mwp5 @c,1 k 9 -23452t 77810u i -s9tx7u1 1404lomo r \
iinvpwdz63 18nniah357k j 90wt8uwn 1cby03b08 s -2ikhh9q729wf mhb70kkqv8j4 t 1tw5k9r1817arexb8zn 6l0som87cpttsi3wvf7 12 -xin2wrzlfut0gsg 3xjrbkj4wtf243en \
1k -1gbiodm00x6axj4 4vprpja3m48rg97 13 -lhff2w2ayjn9cr0cpgcbjfo0rzb37k wfmo52014zg5xcxpetg7uag0o7mz69 1l bvmrin3euuhm3twxtu2hpath0uu4n4 0 23 \
-agvcevnt9y6dknv3pgh13hjcvarlds 0 1d -31d5i2acx3p3egahsux6bd7xv293d7lfak9 lbpfczpsojd23m1yn9zfkxj9cbw6wpb4iyh 1m -1e0odwy2u0n4owdd0k9d4m2lne7zb8ylts \
uphw76si9ex7ceh84pwax0rqevizv93275 24 -4a6wg5veragopcmfx2nfg8ey51zghq9urk 0 1n -jiqwqhtpqgsxab4ap6wda5cddvmd68jgb29fuo \
11zrc2k52evhqp5dp3yfjp02u2vv9h6wh1abhubh 1w -1m3lzowr1vrg01qux5j51616mlccohhcdxnuyz3j 47z1ca8k9nhyyslisftq6s0bcbjh1wrlw559zd9w 25 \
-4yclp1ojq7k9sm2w8fn70url37cjdwiofkrv3k3v cnx40uposyhwwdskdbh6kc0y0ymf5qatoffty3to 1x -1mc9sep7l1c9v9mxvar0orkcwelskko9xmg6tjgmfemwanoiec \
1mzgy91l4z0fkny3t4kyjran6bm6ixt2gb8uyk2v2kas7gb52j 26 1kf61asg780fx40j4irah475e8ie3f72l10l8cpga86rniw740 0 27 \
-bzkcv8s71ecaw5kvwvx6nyj7p8ryd1wi9xcau5u192wbdc0a52ehk5nb9 l9d2jpogpdimy9x26tr83el887qwt9nvqxqul2wp7lo9oug403cqeb6mh 3lm0if @1x,1 17hy7a6b 6m65djv4rsao \
@18,1 h4rbh4de9b3rrm68 @14,1 hd9sdbl6k89adcxh396rnxplchqdpfk @u,1 aq7j5frrjj4vuylif73usq21adfwnkwv280 35za07of78mh83g53bvan308i8nlsfkpf3uyhiyf \
2g644kh280t0ipiy0rs6yre8w56qcey8hcvveu83k @j,1 80nldtx7lyp1vnw32zpa066w0hs1bpl5hn0jwxrikkt5wogaxhc @f,1 \
1dskjlw6yvxwromtm1z0jtal43i83q9i7efv6m9kzpgjn5kim209a1uzxa4g00 akq1ubbk2d6z0f98rig8sv1m5x5f6c59eei5awnz8olumk8j56ycomqk85x7l6n5 \
pi4xzz3777dxmf7kbz9uwjxojifkjg50gsl350ed3leq1be4p5h7qhi3w7xjht2rsnpc 3 5 0 1 -blxw73 @2d,1 7t35x5 @o,1 -6nbupr 0 z4w8n @2l,1 97 b4 0 1 -hwp8ub @a,1 \
ddpsd9 0 yidfl 0 7ku9qb @i,1 9 p 5n29 3fgg 0 1 2cjd 3fgg hld 7ps avgzy3 @i,1 -4sx8lh @q,1 -5derup @g,1 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 yanqxw8ilmahq7 \
1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs ab2c4fhmayqc7x3 55h5xlf8bkeozy8 v7gc7v6kn0i3kh @7,1 ez2p5p @e,1 @cm,4 @cw,4 e p @a,4 1n 0 19 2 cqq3x3 \
@cb,2 @bt,2 4 4ll4j @6,1 2 1ijnl7 @d5,4 1 2s6fl 22f6m8 6 @f,3 7s6dz @c,2 1680q7 0 1 dhxi7 @r,2 46vb7 @f,1 1 1dgcz 117lb4 1 lz9p9 @9,1 7 g61dz @cw,2 2o3k9 \
@dt,2 2df7fp @dz,2 @d2,b 3 1 gjdgxq 1 es6zwb 0 1 1r6h1b @c,3 89oqgv 1 @c,2 19 @ck,4 5ighn8 1 7 @cz,2 44ud84 0 1 7 @dt,6 @d2,7 13 1 gjdgxn @8b,5 3b2ozj 1 \
4am81v @9,2 c8r8v8 @9w,5 @8q,e 4om5ut @2n,1 -1gciv ntc74 1ahnm5 @4,1 1l0dcl @2n,1 6frkn @34,1 1a9nrd @4,1 1ire7 0 o 9 @c,1 bqnhpm i -5m3w45ql 78wa1l4w r \
1qbbx3gx71kb 5e5wf2ozu134 19 3nft8suvei9ta1k794vg8j638qltax 1kxiltsocbmav8lyh2thz6stqa7ccn4 j czkzrxs8wcps9 8ujy3y7ymc95s s 8kupc2v2pgbuoi75x \
6l2ne59x6nb0e0pa8 1a -15bpiror8m7xio9lv8r99flo0r8siz8ur2it 1xigd4iuhlqvgl4qqpk7379ye8s85k6m4we8 t 24x8q7agkqqj3sdap42y0m3 p17uu6hd4mhq7u97m573r2s 12 \
-3wns9bxqgxe1mq9mvq4g ior7j41r7saxhe04iudp 1b zdfd8a80jf007kiqo6ec4e2dv4sp2wx5tf4w5o3bdr 42sy0lx28rnkqusgcp68r5odq1xwsadbgy0tbnp2ktk 1k \
-6emm8kt45ggkhuc0r8jk @6,1 13 -2akih2app0yuvxmolz8a88hatdpbh676vm328 1ub3d1u1esfdb3bjyg78afoj8knrua3n1wvbd 1c \
4ou61yclxupqvdzn7tgr99angcqf1yo0dwno1cs0asijseg741gl7io 7ryvsandjxyjmgl0mplffjaffjvs82sgtte6wo2lritul1go48mc0op 1l e7onyi5zxffbvjx1dvtgn4242fzqaslmwydc \
@6,1 23 -14ccruy6t7y3gznvvr586in7ua6sn4pt4y70g 0 1d 13ypnf5vuc9au264x0tojmdphxq5e8cgg44m99vloetdy3ybbinh380xsd96ry4n \
2j7fyummnzamcbx13ok7kcdup6qfmlzoip3hrtf2nyvizsd50nswrfx8b13cn5jv 1m -fzl3er4obcswb7gs7g4bzcuw4bo55ykx24swnxxq8 2kvrran17hv1tcswexi9moeklq6dac7upzgxkosmzv \
24 -1ax9dayafbwr7l0w1jg128z30tu424b902atogtukg 0 1n 609r9hwimo855lwhuuhhpo013q5255l3ddyfh9jyychk13bqkqdoddzjx0uketvm6n950k26ogvkvp2xoblei1v4zuc6ww \
ex6lwi3zn29kuj5mlx131xmizwh1m0j4e1t2nnjsst5djfmhm20xr1wckmn6k1n18cd0tvwbcfevcorzbx0k54yftipox1 1w \
-a64ibii7y79rgqw0zr73mwwbotrscr1jly5rhwc9xfx628fjfocpqsqlhcbiz8qdn6ywqvoap2bzlv2jajwwhwg0qskp34 0 25 \
-4obat1yru68kps1xxvcxw9o4gwfpzrmteqqflda7r58atwivq4qhn50c4yc2jn4bmj9uj0rjwrbbts4ittjr8mff8jk 0 1x \
-1t20in0mb0kcae7f5eaozpyrghdvu161xzr00pvw7prth7wpbrjsdxjd2deewu96whsiff94ume61sn7zipwjh2kcyy747csyo76ru \
293jzg54p13zoq9wbdhdesixnk3uha4e74n9coud8v4y719fb32tyv5wwmfocx8fsoy3zo8orvjunp2i938x4yf0v13r0k5zd44v01 26 \
1nvgxa6to999v8oalwp3b8n9smj1zfc5z994xargc1wklaybu99jnb33dju6t2uo8rhfn5tg9oiaguvbzknf3hde8yvzkhz3zw696o 0 27 \
-d16nj80mhamahd8dhew8hmzhmdvjz5fwxo5v1ml7nz329tvbhuk72k23u7mbqngmxbph4kk44v7qz9qqrdpq35c06nhxj51kfzoglz7v5wqo \
n0uy7bej3jgm7b15at8wfmw6cezt4xqizm1a8iupoctuqy5g3znna55ww8id6ir6mqvlmc9jgfxsw0frkit3wd3wcqhthi9mt60wll2u2k25 5vbqut @2b,1 ec22p4bghgz @1v,1 @18,1 \
1960oxtf29qnv5xluy874 @11,1 wm1n1gcaftkcq34f9tibe1l2qn5jmipl72xa8 @u,1 ugm5s29nk4risj090e8xxbv0t1swqp4a8de9di0jr4 @q,1 \
50lqv8k6yypdybod71d4sb81nuy0j2vu4py6i7ildy1jpm8wf9gl4lust25dr260r4gfgs5a8qxki5cz8k031vbvcikelfk @j,1 \
35d9ohm9ypdan7040gp5mg7iagvkh2jacxl1piwoc9wvoaazckv8kn4d6ean4vqav5s7ldqz8g606l6dpimx5ye6l23n2754cvlwl9k0e8 @f,1 \
1pm52vh2h1w5aq9e42fw469pr3yjme6x0m729tidzuci7wj4o4f5kfsdbzujt0ixf0er2j41ghipdrvv0k02pclloo24nr7lcz3twp4s2orw33qio \
eawco52oj5hs8o1o8cualybckzhmoxs03as5eledqyv74jknj3qlp7lg1fxsdzyn6bobh4meqe7zr3nzovdzyjgtxw6p4wckeoylb40iovkazk3waz \
zdlwwlwvmu1jz4gnjc0vv4y6tnkcn4fs17bxd0yojdbcfkjdz3hu2aoil5jw012zlbaku1wlh3uuxttp9kdaku3m0rteudyx7wev6ll8ntiaf5ss3l44xs @8n,6 -ddpsd9 @2t,1 -yzh3p 1njchs \
-6ouw6n @4,1 @8n,6 -7t35x5 0 -240ivl 0 4ka2bf 0 @8n,a 2w9ym7 @u,1 @8n,4 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw \
ol0jzmgefg3lg6x 16h844hkkwy5qnwg 5ixb8si32329dot 3ec638lt171wdfk 8yteys382copkef ws0qnhxv8lgsll8 qbqxfl @16,3 47 2s e9 b4 3 5 e p @8,2 @c,2 1n 2s 1o 1 3 \
@7w,2 1ksz753 0 @8h,4 1 @9,1 3 l8hf 4rgu8 2 3c2lsf @1f,1 @c,3 @lp,4 3cwydt @o,2 15grc3 0 1 4vimd @f,2 21qbl evu4g 1 1vld5p @92,2 3r6v8h @8q,2 1x473z \
@8q,2 3tgxab @l,2 1wp8p5 @ls,d 4 1 gjdgxm 1 1 89oqgt 1 1 2d1x9y 1 k @6,2 89oqf4 0 1 j 0 1 b @i,2 3 @c,2 3 @o,6 @13,6 @c,3 @gm,j p 6 @x,2 gjdgwr @r,2 4 \
@19,9 @13,g y 21p9xw @9z,2 6av37z @9z,2 3 @1l,g l2czm5 @i3,1 -1n108p @3s,1 1heq9z 0 1956u1 @3t,1 5u9of evu4g 3ktla5 @8,1 -q47g3 0 o 9 @c,1 62ajqq0 i \
-gbiddj7t mghqgayo r bqaydf7nfbn 46f917xwclxc 19 2px1hb9snrzg955x5bti1syxvjhjc1 39m5ybb418pn049ym25yg5apw1rh2ww j 6plzn2oohrtwal 84oe32c1hn438w s \
r29w9uy1nwhfrv3yl aw2gpxcwx6wjt103k 1a -3js9ghsam7nyk3o1dwckrxxjfue72mrg5ot5r 3jqcqmzam4ugcvkjkryiuv1dphg0jopm7ln28 t 4ueud35e9ykv4x3o64lad5hz \
exl0xlsbig1gexrlphqapvgi 12 -5fev03zly37nxn2yxayv4 4gis67y92yre9f660qan9 1b fw3y3y78xbkh8qc3ukduq4ynt1zxpzkbergw4pnohf7 \
nco4ga66xlmgmzf8zvdh1xulzoshpqlpi3lhxhgx4s0 1k -yok9h6rbonw30rumxszk @6,1 13 -9csqcc1mczvdya6nnpt077rcnbdz6w7ht5vk 16yk1raah95a88rzbwwb8lykzl6k7qzk42afd \
1c 2zyuc162bp9m199ru1nkjw3bex7h1z8j2qyk25op5j2bxih3sqmropo 51dxoh4vqwmtx1ntdv9250wjslrsx3gvcng42b8yt1cpycorc7tft4p 1l \
2dga190h86oeizkcl94cfwyuw1axlz0mq328 @6,1 23 -sgm2wvvwl607htodgmxa66r44mrscv9b4e80 0 1d wn4ndm9um1b1gn2knskrd0ctczy93wn9fmw2t7bviekea9tnmd269j1i13ox941 \
2fub9cef4977u18vos3sd3eap7l1p8bsq4aa5erjz98cw7wxmmxa539ptlgwtckk 1m -sdch02mir7ahbe28udxkiqryvkb65o2euvkqcgpa8 33tintjigisrx9sfjjpqi8gk2z3864wjsi93yi55hp \
24 -kyk1u9okigpfj8bri9172nso4x5gfgdhfsjadhpfk 0 1n du0jlq2h2k4dk5mk25v7f25aifn8xattsl3iftizf95a0gjl9w6zgdimhi5f4mu7lvnd7if3c3xjnin2r11yzgloa0q29s \
1m42s7baasnken9uzvyjxlmazwcdxodrrb7ut6qx4a5fu73p1rhyw8xd2fnzp3rlqcn5jfbczburlw3b2tjrvinc0q8u26z 1w \
-tx1mctatw9tvnudu6xwfc6oeedssss8bbqbc5knoid8uk6gwvoza6q0a3lht3zuo79tbibvjxi0wxi9ak41q5djzajc8ao 0 25 \
-6klep3uifopkhnlhwspl6vb5xpz0q8pegdogdgfy9pnpoph49zrmvc6pkn942cdzkd2046sjodqezbj871ulubc0x6o 0 1x \
-64pmozid68r1vobn5secsm0mwi4qjm5qmba10pkykkxgiry9odwmq2cwmowekrf0jn4cfe6appeajpeh4afs23yr4kx2l7pq92evyw \
7eq2qnmwdr96nsqn3zti7xt0b6qhp8je51caciu148y3d1vwvtlopm18i203q2fo6jjwvqfom76k4wr1b5nrn1meffp6lvgz109o51 26 \
4sixc3abni82dcv2ej2colzm6mri05tmp7ngjc3ugwbvz97t2hgqnzsuo3kz2x9py8iw5b8nil02o743a7y6gfyzp4dtooc2j6e58g 0 27 \
-6nzosq4uvxozv0sfcwpbl06devccp677lrpswhnzyon8jv3h2lpwzlvrilg5g6xxqztk9g7b9zmji4f6f4ep7v98i1xpsc3x0l7jys6nhdjb4 \
bcjf3p7fkk2o5a8dyf8g1dwlgzagvuxsalttftc77hdecekisnc0tgnxl11usw6337yf427y0bedi5invlgnir4f1gdif2gg1mlplyr8vfe61 rabgu9 @6k,1 qc9wobvtb2vz 5kkc1ml74t8g0 \
ddkcinur8wa6s9ii26vxr 15hxoj0d6xz2xc9x7diark @11,1 2x1rpxpirnk4k2sdt9ah93z956bvaa5stl340 @u,1 9v8m0zazmgcyi1rw8a3oq2mvvzj0x75rjhx10nfhfk @q,1 \
61fcycx0fxy97v1hj80lbmc10iluxk1ullswcyx10rnh2qb3ewhnmst9ssemeezhz7v7vjtujtoio1jpm9kzg6v2oy5z7y8 @j,1 \
c9imeunu153s7fzlxkbnivsdx7ol8q1gnsrhlx0qlhwwbylafb9msfn7e0m4uf87fggqkkh6tj43dajli4m3t4u3qp2i7kof96zrh5dmgw @f,1 \
s581awmdjfh3p6ibcusxuurp5x2v3jx0kzekk8opiqcanqdko3fchdccql74xvs0t1qixuhodeqih97dhuec2ct9a1nivn2mvjgdrocf51wejjhfk \
w3nebzk49413bxtabe14j0afd5yozgoz2um58xs1njjogdfaitp8oi4z494cwtf9nl3swcqlp97rqgl2g3erpjbmy49kgfm1o4xcco9xqutnts5n3mfb \
2e7w2t16b83j15weetttceesqst6w5gxv5ktavwar6bmnv9ho2d6wtd51oa43az1247chm2dnfsueji6c4ovwxxc8ya9b3r8qe68kovhuxlfzdxl4m7v8f5kw e9 @9k,3 -cq2p5n @2r,1 -7bzj29 \
0 ifoat @35,1 -3nzrj5 @6,1 47 2s 0 1 -1obmif @8,1 -3ni417 @8,1 8ap7g7 0 6tma7h 0 @9u,2 9 p 0 1 @9u,2 @9y,2 @9w,e 7tfce90fjhqf5xf 6soc6h7m2e3sqv4 @9w,4 \
@9m,4 @ij,4 j 1e @a6,4 15 0 2r 0 @9n,2 2 44q4c3 0 1 2t 0 2 48cvx @eu,1 4 2i1cf @im,4 @9t,4 228v 7fx28 1 ywenb @9b,2 9o1x @ig,2 2qgap @i,2 35e23 0 1 1kp11 \
@20,1 b 18q7xt @9,2 18q5ip 0 @aw,4 @9t,b 6 @hm,7 @vo,5 5 @6,2 z 0 1 1dm4ef @vu,2 4 @u,6 2r88tm 1 @iv,3 @vr,q l 2 @ro,1 i @ah,i @rx,6 3 0 1 5 0 1 8 @i,3 \
@t9,2 n @sr,2 1q 0 1 bd8cmr 0 1 56541f 0 1 3g 0 1 15 @l,3 vc2sb 1 1 @tr,2 @ti,c @tl,9 @4f,2 @y3,d @3,4 @53,2 @g5,3 1 @fe,2 3 @9,2 b @9,2 d @6,2 @1u,3 56b \
@9,2 89onrz @9,2 1n @6,2 3 @69,2 d @u,3 @6,2 @u,3 @10,4 @i,3 @1f,5 @1o,7 @r,3 @23,a 9eu3d @n,1 -2dh3sj @g,1 -adkdh @10,1 14owbp @4,1 7kpb 5yc1s izl5f \
@4,1 -4nyb @k8,1 k 9 @c,1 1i5216 i -1tiyarch 1uu8qbuo r 3fshg6q7z19 gkx7xdhnjls j hplxrmdn 2oiqxnx4w s -2ujn4ctrcso9 1ztyw33cqsp34 t 1i89mvft0ii8dlihytfx \
6vticuy0v7cpd37o6u34 12 -1xndrz56tobuyvwg 98zro61iexi4ff75 1k -37ira0kh6asnod8g 0 13 -70pmnfpg9cbz8erabyb9md9lqhc3quio ashdk4k47wg1nq182fb3qznwnrx2bj3t \
1l 3q6c0or3t91knjfegwdvbxtz6e9kqzuo 0 23 -3pfyhy73f28mhtky6tcber9iv078f2tc 0 1d -1dggb8rtjpk6nt816duk98m2wspbngn6nspps \
98ytmip2ath6nut7d58h1gxbm4k8igb7a9rmz 1m -p5uosjuai554rlqvvnajyxf53l9m4yk6wgzk 0 24 -1hbg62nmaui1nm5xbjuc3kjy917zjxs11r0g0 0 1n \
-1lnsy0wz6gchwmotmp7iky4y95247a7sa9er4xmgw 1uhaj9pfn9wk27l6rkj7lw9pw7ehw31jcnwel170nh 1w -palj1dbd8f3hh59g5kf5qkch5embst0s5myhny4ob 0 25 \
-qj6ryb1ppmjccbsfic54dtwmk4tyr5xz93x8bt7lg 0 1x -1xn21qy2fo9rutabi0bfw413dk6i15zdli8lyza2186glb1zw82o \
1vdbpbdr7z4810205tjg2uan4yezegxzmivtrpi8p4oeu4o7sxyb 26 pihwkriehpzcbcmgh6vsxd65qg672u6g8tn7fi2kywhgde4dmo \
qngw632glsyto5jg5cu3hx37w7icuftistzwpwxi8yz56zouft 27 -cxzp3ee464t0yuh4gfenu2ok1qy9kk3203bet67x1kdg4gjhkvqpdk7zm \
neoejhnk3q15qxk7ufbp7g6jf1sywbepe1dd23dbpifhtek6krvuj9xfx r2j0l @1z,1 1339tu1 67ugh0k4buo @18,1 1iqpnnmor9oz09la8 @14,1 82k3lz5ppwfcdyrx0wnvwj5dk04hhqxa8 \
@x,1 4ygsk5rq10vyy5pj6duuhaay2y26nw6zrjn8jk @q,1 24hc2fw3mj7tjkdqy0cn4emcd26mr682e4c651hw1z4 @j,1 e1345mgcfh05buelaljvyv7i9dmkga98g1wp3kp2y6ywi77gih5hc \
4oja3wbwtjlty6pn632c8ou3vt5skv2xvlvh0f2nxwhhyoifpr6db1zhl a4h9xgzj7x9mfvsunxk7zz6tvrt1l4enkkrof5tk49nj2a7fcplbvc9gzqwzk \
772r3kwz62k39v8iatkxsnq4oy1og1st13x4c74roxme8rcdoy863kq478femmg5 hs86e1cw0lcr4mtfbv0psg9kk84nm4oadhhzke2v6j7yr3hrgbapb70g0ars3p1636yo @mp,4 -l32a9t @2f,1 \
bd519j 0 -146mbx @cl,1 5okimr @mp,5 -1xkrwf @43,1 h3f1w3 @8,1 1tbps9 @35,1 hqh7in @4,1 @mp,a x5q6r @td,1 -4d14id @1i,1 -4mzgk7 @i,1 -2ecyfcfd3l \
a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 6sq0oubyy5hwy68 en84al3oa29jsx3 xzm3g7nuqrhkqv4 203ydo8ghkzwzf4t 0 4qb06mazm3kcuow @7,1 w5eehz @mp,5 @ct,4 1n \
@188,5 v 1e 1c 2 7i0tyb @ch,4 4 6eg2j @16,1 2 l5ofl 0 @9,3 1 2xbcd @f,1 @vc,4 ej3sj @5k,2 h7sur @2g,1 1 gst7t @6,2 14q1il 0 1 dgio1 @x,2 dgii7 0 7 21yrz \
ntc74 4 2pjmv @vc,2 17crbx @mm,d 3 1hsq4w gjdgxp 1 f1kqsq @6n,a 17 @ul,3 4 0 1 b 0 1 gjdgww @f,3 @ks,2 2 @f,2 @7h,b 12 @19n,7 @dh,2 6zl8yb @9,2 2dy1zn \
@e5,2 3 @dn,3 @19h,6 @dn,d 9k8qa5 @38,1 -4w4yn @2s,1 j9ilf @3x,1 x8jo9 @4,1 xl1td @8,1 5o7fb @3l,1 21l2z @4,1 o 9 12j16u byy6lp i -3ayv734h 3p0btd1s r \
lh8tj9moo2x 2qzk448qnke8 19 2zd2agzkrd8iepz6ga2mwsteyt3tfjhdv rn82k9kyhni138kyg8nirymse4v021mgw j 3h2afeiwiv0u3 3rqo9f7e2xmps s 1h3zipc2hejrhlj47 \
1eidhl6mt2mkvjuv4 1a -e5348668t7oy11x85w9b7wp8c411gb9cfulc2x s7nxielwpg60l7sdmo0gqz70333r10k03l3jsw t c4vsnmpw16nc5mpiqn8fti 6u3e3uo266vs6p9poamy2gt 12 \
-jjisp3uomo370p6l8u8 42ystep4w06rrmn5gjdd 1b 1ayvt7zozzibi7m3g8dhayd2x674t8tzggtr9uqwhkd0j 4d3e6iuz5rovgm3b1fyxopcodv56zc769t0attexesp28 1k \
-1e3908ismxe7ehl34ao0 @6,1 13 -5r2tk87v74qzjx6btr9g7zolrkr6qbhlroxs 6fmlddpu89lnm0vcg2mf7t6hc2sa7s2p2lcp 1c \
3qvt7bmrawrh6bcoqrpwg61c2nvn2evywfc8s90lxqiqgg77asdznh2hv0 4hpyuqryw4930tmafhgnfxkypcm84czn25g3vhqysif7rrxvhtz24kx2wp 1l \
wwzgytyyyx38z4kw3s2dfbk4ox2sl296o00 @6,1 23 -5cvb5vrfwbp6qotqy0hqqe14r4l3jpx80q2o 0 1d ns70289nbr05tthq1tr16yzrtfie851wz5jbtjua446m9ktyt6x4tiedhziaw5py25 \
1sde892ckbytad9xpul4473mlnsftcg4f1un358n9ciaitdrifusnj9png1loz332ow 1m -9ugicr712bdxg4sor71ncg1xdywccru6l8tflhc0 \
1pxxto7spmp3hoousilbey6elwjkokch1jhw8tjjb 24 -sm5co0lrrsdw3czg2o4pbouqa7qku50oeoypx05c 0 1n \
ecod2mi3mmwkrh0cd4r43w8d6kese9zj8gzgptl2lob0zgcv6200ngxbr361r1df01lqr02hizeu28dlad9ywzuku00u3pvm2o0 \
ysf0rru2v10naiml3botyhtnvg61frq6t827kfztzr3puldeticf68ofbfa7golv7rvmalh5qdzb6rf0zvmeqpvw7ngvgy41d1t 1w \
-szs02y3g742v9zoy73sfjq8v6e2clcji97f6y7bivn5drn2nobhnzsblvhhcbyq8fvroi3ee312y0q1l95iv53c0y9wva6udxc \
176q3futw3rbz4d6xmqxb4c7131g6r0widxld49xb5wejobmut6mv8zlmqlge8aonur5qfmxpqju6fub7fzj4n8jqbzc99v6951 25 \
-6n5iws6tt1664gsszdgxye92dedyacdhfl9svc8yi0q675c4277rm7o6eka4y9l96jjnalr9sfmzvnysyfgue2ely7u44bnk @6,1 1x \
-30t1ukfjymlivqe3bg2iyslq5vz2kxcioi345r9hniviv4f2l1hn8kzrp6yljg08323fd3r76p9s5qwos1z944rjnlesmhlm9ildo63hl91 \
41ihytc910y5lu4a0t3rnd0049if79eojsapnf9kyj0ku36j73yohzacaf4friy84kc0hws1si1715pa0vtx7lubax7ri76cxwdivgvw99g 26 \
3fz8w34ayl6g3ufu4nk7gf04knb7h05837jl748aj3zbst0lcsa5g4bcaev32c3rrf19g6vn2gh4477qxsjaj7pkd8f436fhqgu0bs4io0 \
5737o6v6gqxmmxkxgguk4bkkq1xyz1t5ukyceorqy3vln98eea8l7osq340k9od5b0fg2gfhqcwe6mrcvzs6p7iej6pesjign0hdzbfam7 27 \
-cu5pbrhidf0ul2sc05crj9r81xshh4xvu1ji4qaeffw6g9d1x8onmodreigelk6w7lwmxrsg519zrja0bsv69pd3hxjtw5ubxi88d55opbp3dgidc \
neyqxxld1ir208fwfsxtkyodm7f0088hhbk5ungk4z23fuzximwtfbzjbgzq9e9blpb8955xhv77t04c38ipsemmytba1j2i3y58dn430bury072p @1y,1 @23,1 31y7etyfd6d oqw1126nw3k \
@18,1 9mfpeidsku2h28alof7k @11,1 3k8kb745wrn1euw6poiwbkgjgghswd6gofhts @u,1 la50o8zfe03dhh8bzsthu3ai5wy5kk3azdnr11vcw @k,1 \
9hgrky9gg43tmemn4735bh19y31jrw3h6kl34cc5uy8g4dfl083ibwv0veq2fojjyypuomtyv2st1h7ghltv5of15tqv73kp3jsw \
10dmhpc2998jegj2i79xwu9012dlstco4y2oeute8mr57ismsrzo4htl2ls3xvqk15304h70g4iarafbi7yhawgktqaxvjsl8h3dpv7z2bd \
1u2tigcqd9q98khnpsltl0sawz3ha1o0kfy9wnluz405uysthq9kd4yzubtsec3hk3eh8dv48ospx8mu5e3fcxafoahtfk21k9qo7qd7grzu7i8 \
b22eq0v35pury3zibgnyywdifhi303w096girh2ticjzmhmytsthw8ns4f0vefqeh8yawbfstfqeop21pj0u6ewoufubqq06jv4gyfwxf5lj723c9t \
upjnrc808cdlbflx660wmcxk33dbj7vvmy17qp2lmbn7avawcejze5rhgr7hh4iou0li94s20g54nrgi432f4yc5wvnwhtky1hp5qdczcpefssg9shtvy8 \
i02j22l7lt07eowvmw8m49ik3ciqznl8o22lwzk54d7drukhx6xkkc0yyzaw2ku9gi3l05olfscdyz5gv6jdy0qhsbad5mnrekx9kinci5tqp5mi7ufqb6oj \
18h43arfunh9r5drvgt6c532t28impnde8mpvsirs31r1ua4ruvtm4xtlizjsojl125icri1tp8ff3s7hj5hx0rbrksx42zoc7ehurfwd0isouo56ewtb47b944qo @8w,6 -h3f1w3 0 -51rrn3 \
@2z,1 -49urh1 0 @8w,6 -bd519j @e,1 -7zr0j @3d,1 1r3kyx @148,b 3mp9wp @c,1 @8w,4 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b \
3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 b7bmnsqafdwthd79b 6wqp6de87oe6p660w ldsbl5m67wowt1s4 @7,1 rhvly3 @vl,9 1n 2s 47 @1i,3 v 1e 3a 1 l \
@85,2 10yalpv @v9,4 @ep,3 2 @e7,3 1wzolt @6,2 wzphw3 @14q,4 @lv,4 a01c7j @9,2 aw263 @dz,1 1 rjivn @8w,2 5ozw1",
  "@vo,2 17ksrn @fm,2 4ub5mf @9,1 7 dtv27l @f4,8 1f6kd7 @1f,2 ag2tj ntc74 1 1g6m5h @6b,1 @9b,c 2 h 5ighna 1 2r88t5 2r88tn 1 b gjdgxu 1 1 @6,2 2 89oqgx 1 \
1 @f,2 1 @6,3 @7w,9 @o,3 @iy,f @3,1j b cebloj gjdgxv 1 451v7s @bt,5 5 0 @1fa,g @1fd,t @2x,1d gjdgwz @f5,2 @oa,a @3,1j 7o590pl @8k,1 16d2r tro8w 4pvif3 \
@4,1 64lbvt 0 ghpekl 0 7n53op 0 -ii4t7 @8z,1 o 9 @c,1 fqstyfk i -vuk2zx17 17qg37n7k r 3fz0yu3sehs1 1g2rq1i82ll34 19 v66q4e5mb3kf2fuh7p5twvo4a8lqk5wnhr \
p8zwcvcar7ik3cucrv4e5l2auekwt1pjlds j bm9v2q4upii2bp j5f4jpxifkobvg s 6lcumyn9ur6fm4b672t 360mo4dlxstoadmufwg 1a \
-9p0jbgzxqbj9v4donaqkru4a81rvr2lvxyv31gmq9 b21631uit86r1r8me3okh8mzp21rnbxzex0jshla8 t lnmwlouw3n9rtm4qjgd4hffr7 2awbbfrj60fw58n2py4ub7eark 12 \
-1mhin75qgalwp4tl8us7k 1e4i10oaqxcew2ewjcwpt 1b n2qhxcm6a4zfu4iorcxdxb6cdbuhh5i9hdx3tg060woi9sl sxtfaxbl1l8zbrbi3b16oxto8jq644vzachyxr1aerrmvls 1k \
-aq80wenu6buhsca6d9sw @6,1 13 -jlgqk9st6ks62ntu19nzaz8bc6v69pj0ylcqv4 2g2d85j905d3uhmal3q54ywuys8jd4fd9brks7n 1c \
18bf3xoa366wlnaf91qeht7hcv259is6z1cxk3oxdhgw97wsqngkk15jiqez0 1phjasbsz4zlcgg4delg4ct9shsv85mahmngqc84s7hio53ht913vzrrnytbn 1l \
4n7dys0nxrux56xfeg31no7w7pseths6t8xwqo @6,1 23 -1qyb8l8bg7gxntq36x2ar81kjn22cmtll2o9x4w 0 1d \
7ubmwvqjubw8d0x68kb3troe0jlxe2nt29sgcg6ss233uur6d2izp7peoaxgdpq87diyott jzhj8pq1r2e5w9gsbeess76om30kqwa8pj9txdak0q9b54ah3b8b1btd5vrky9gvur5j0cg 1m \
-87d7vgddo485ojiss4e9dbke7hh097v7wlxmifvzolc0 ym79wzrp42rxk1mge8o8g77n97t1deddxi6kcivmdjzn 24 -5twuh864yi4h4v6plbltkcwwa7p5yxlssu93myafozcw 0 1n \
pb69eomgu8uhcjcoqh2nu490k2ysjvgoei1982jsxxzt8an37enqod6g67ieplekhmodiaaxmih2zmgla1zp508v63gtd0m6h92svy80 \
2wnp897fx2u7t13si6f136i4h9ol9fhi8mwhvjc04zz44h2831yourcl2duowxnbfq3x72pvw18cmztpatrz4q98qod2xx5mmi3x1g9cn 1w \
-1ep57xg0yv7ml2ojww6edjdqe3t1009065p2864g30tozqwe9xbyowlng61x34m543762wfq72egktayhjj9o6dh5jl1aagzjss90eq68 0 25 \
-3hk3xmal8xs83iqw071s99wc49p9mo424jrdaqyav6lm42wrwqu9zvfyzlm375ssq2u882hj7b8xhylu9wonuxweawdai18jdog00 0 1x \
-rtufs1y2o5rlnl7flaus0e3qzg07jih2me9qdqmyjf2bjak65v4g49128p9tbg23w55gp2u618swf2u3io8u3qppifptwt9dmdc8z2h6ple615z \
zqpy6md6jm9bam0kkvyd21o044mfpcuqgsm1eq4vtuobd5cj830cwp8krdgnp17da9z7dmmfixrtkiiibnbcxeg6kjl1h117v852t5ummowtgdb 26 \
kotysx6il8ddrjacdtgpsi2zztq91pe23ihjgg5dszeepenxackscz3o2u8f1onshq4p4eag1g67z2r2e1pmco6lv482gjb9m75zaq2wx4abo5c 0 27 \
-1mm8ed9gbq8hkanb32jx95hf0d98tgxn34ugxvwyri9hefmx22rqedg2k19dnwevagjygiralpla4ukxz8bovvftuiwwvtxi5m25lmx6n38c7c5taq8sveo \
2vwmtbm87hf741rzoxf10uyg93o0ksm5wrrvtahvi4o3hciqqhonffj9gmvvdyaj9nnjtd0njk75f3rc66mkbqs2kqwwqly2d03hd3ilnt79bdmzz9ofap7 zfaveh @b5,1 6w6vvkus8hiu7 \
egrp8f28pzuv4 46di320w8s18o78pm2q5f 4vyazg382ttclclh77egw @11,1 2p6zgbf4qxqt6u7yq5h6apu61iij4ndvfzc4p34 @u,1 \
14gg2w7yqzonuu643se1ulfyyqkapnmatr19ak33xq60w @q,1 \
3oipcz8s0mtugr745c4737sunu74zsgqk60s6esz7m2c9jt9nh0ewmbaoamopbk7jec3fotr5jymmuhvy1clxzkunxylbelck333wmhvk @j,1 \
1u9fo8vg49kh4qfycu3fto2qt9ljcmdutzbzw47jb30j9teev3zh9iedl1h0qcsjg7hu7439c6zm3ud6ab497qdrwe44zegd9bk80ripbxkr5w3ai8e8 @f,1 \
7jjwggwq04s45npw386c8dlbit3epucyyyi5e7ym82rjqqi3seube1d0103jux5ogaq6j8ikn2duxhvv2n8x0ia1sufj69762cuo2yrkl0u0dd1c7capsnexhq8 \
87zaf2nfviztlsr583ppul56jd4ghfgiszz3reskvt454jh8g3bev4moo723fv03ajeqz24bw3vr5az6yxw7g7zpclop0arribrdda56xc7ils442x1kj1f5br64sh \
lxfkxhh19hl59c2yv398ym6j04mx08gmq13doebga8ix74cgvsmojsuztp7grdqv509hzhap79ifvfagg5xwr5qf68s8q9gapi3y7i8qjvydwvg5yd128koljxupjh6pz4 @10f,4 -bjz5zj @2x,1 \
-9d99fv 0 2coblt 0 -2cbbcz @2v,1 @10f,4 -wjton @y,1 -1buozn @bq,1 27tqqx 0 p6ekh @ci,1 @10f,a @eq,e fkkez8wtjy1g9jd73 dthecqsgfcsdecc1s @eq,4 @10f,4 fv \
m8 57 4g @1vu,4 e9 0 b p 3q 0 34cll @ng,2 3cxqrx @dk,2 1qxiv @d8,1 2 2s6qt @10o,2 ajr5 bwo3k 2 1f59n @dk,2 @en,6 4lx29 @l,2 itepz @ek,2 mxtx @ns,2 7iozp \
@9,2 a31zh 0 1 3mp7 5yc1s b 2b06qh @9,2 15i8rh @i,2 1qxib @i,1 @10i,c 4 1 @bh,2 @9,3 @yc,6 7 0 1 f 0 1 1h 0 1 gjdf6b 0 1 1l1 0 1 1v @x,3 pvw1h 1 d @x,2 8 \
0 @1ij,4 @y3,f @9z,1n 4 @y0,2 b @o,j @yf,5 @zx,6 1 @53,2 7 @9,2 9 0 1 7 @l,2 b 0 1 13 @c,2 2b 0 1 6r 0 1 89oprx @f,2 qv @c,2 53 0 1 21 0 1 j @c,2 @10f,3 \
1 @1p4,2 3 @1c,2 9 @10l,9 @1l,2 @23,4 @10r,9 0 7 @2u,p @2r,5 1 @mq,2 h @6,2 7 @c,2 3 @vj,2 j @8r,2 89oq1v @u,2 63 @1l,3 @9,2 9 @1u,2 @ob,3 @3i,3 @x,3 \
@2i,a @49,3 @1o,5 @7c,6 @13c,a @3,6 @oe,7 sij3n @8,1 -22ernb 0 -rjv0f @r,1 abwj 4ng5w 9f5yj @8,1 vtyj @1l,1 -2s4az @4,1 k 9 @c,1 33ipu4 i -2zcp23ml \
3tofwa9s r qitbgzm2nh 21rudbgd24g j -bx6wtd1wju8z 6vc4z3hawdkw s -5cumu58s33lz7oj 3oj5xasp3t06q68 t 6qxqbvr88bcq34r280c74b scgl3inzepya016hbs1m6o 12 \
-27wtqd4c8gf0ld9cb28 qg7n5jw7f4ouceidh0l 1k -8v7nrw96n78gkdbfmrk 0 13 -8y3bkzuekaicfgiz406ntspalriqm7wu8 1l6phvwusiffs41lfux030sce9yfpjmhup 1l \
glcdtdk2qc6wd2dyqkraio8ch60frxl34 0 23 -ntt5p7w0z3i5emvu586o93lmxqdrun7k0 0 1d -7bk9l0r7hpixms1izftubhmtlkhuovufx7c329 \
v2f83mhxi06ro05vfz9a19xrg98fzvxd1zbd54 1m -i2xr9fy3oxj5o9ben3t0mgo2zotrux1qwbgg 5lbdp4rpgx5jdoic51b133y5nt0sss2el8ilt 24 \
-kpxar0k3m3nahpf62skf654qgi0dcktiai2o 0 1n -cuz24s04ceb2qcewthd5xte7wxoymg550xo5agow00 ftyf67bbs9zofkim8fp6mnba2ovftjsobww4v8jz0an 1w \
-6hlqlu2lmlffnp6tpkmqgtrl1xy8cvfsi461ruo2rfs 0 25 -6pn8chtfy3cziu180irzst68wnvzmo575eup5is1z80 0 1x \
-84vrsucjzovjkzj8yycdxwvmtimccd2cesgost69tb0evxsok1opz 8m8np5x7sbiuoo4h01lroka3pn7eodta30wz2xsp9l1m6hybz8bpu 26 \
1d4c28ms70ssqnlf1qqouaffuq17sl1gwzmlj9s9usbxuyx4sjc3k 1fpfy6zjapx5440qu09mm3dom9v8g2avoi5huhms7li9p2zpzvdyb 27 \
-rwnpostbliqepks3hnsqdecesz73y8xh6n5dbnqyypwlq9l8poa5zu8a3gg 1m9iip0vrulqe39zy5b1bvese61l2g56hpk1phoef4bup9g9ughps9fk7wjh rvogj @35,1 142gxmdoav \
a8v7ul9tam8 @18,1 3wa07du9f8e48faokge8 @14,1 umn9o9u5qr4m00hh7x4wkauqofrk9ius5c @u,1 4q8ib8smw8qbtkffzayauh6g97614e73inf1a8 @q,1 \
e9so4lzlcs3flcx0fevzkzl3lapdjsro4cgmdz6olon4 cxczjqvtohaa106pi2eniuf5kgt40kpx4jdgmep1wdkf9qxhyuhkr \
1o54o93yt4bh2cbfigge490068imwujbl66ag2srstmkdz0spz4s6ps 4usjk32nbjt769tzufx3zm8d6i4r7cfjh4o54h179czk3sctjdh5csaonpmf \
awuddn0e28f3g1vjm41ox6aptsrk6sfgb1g76sbpgwoxmc87efv28gwsk98bherk 5bbeljexhqicl6vhb4j9fhazav1kbdb2980t3oe9prh8r95r93zlm9pmqil1t7l9c8d \
canxix1j8fql26ewr9qlkrc2u6p9x3t7s3aopw17paqzhqz0qum99dfdvf3q825v20solq8 fv m8 0 1 -2gqrex @2f,1 pm5yl @45,1 -zmhsb @q,1 pm5yl @40,1 @ug,4 -85rd2b @2x,1 \
29tt1x @8,1 9m8u9 0 6qns73 @6,1 6zkp dpts qzd jr4 sexr @m,1 @fo,2 5n29 0 9a3uer @37,1 -1mqxk1 @8,1 -bncbwd @4,1 @1yo,8 2djc3754qutg4mz @4,1 @1yo,2 sxdknr \
@ug,3 e9 0 @fq,4 @1yo,4 e9 0 1n 2s 2l 2 56eq25 @ud,4 4 4ikw3 @fw,2 1xsxbp @1yo,5 @58,2 @13c,4 60nep @c,2 8gdvz @6k,2 6y899 @6,2 gvebv 0 1 rjbuz @5q,2 \
rjc2t 0 7 xjf5 ilsnk 4 2df8q7 @9,2 2dfcwf 0 @1yo,e @11o,2 2t @11i,2 89oqez @11o,2 b @6,2 5 @i,3 @1fq,6 @1fn,j @3,6 v 1 @pj,2 @9,3 @28n,6 9 @ct,3 0 1 \
gjdgoz 0 @ck,4 t 0 1 c 0 @hh,4 5 @9b,5 @qj,18 i @2dw,2 @2c,a 8 0 1 a @2ck,2 f0u4yt @i,2 1ijbuz 0 1 17 0 1 g @i,5 @vg,6 @2d8,3 @2d5,p @3,j maxkh ntc74 \
-xplcv @6m,1 1cqn59 @73,1 itzbv @7q,1 30s1b @7a,1 47hx 3pyj4 -ifax @173,3 5eykl 1zg27s i -jpe1651 m1ugmf4 r yxvva6cv8qb 43p5douvwu80 19 \
l4b006sb4fcnzcixmluj7hv6d6ud g8n544duwzhcpr95lyxndxdw1b7hc j 1dr0flzj48hv5 texh1h9on2i8 s yf2uvxqnqbo4osn9 lw2ocdkyai84bw1s 1a \
-38xbrnp7k942jje0zw4qf7l0h77jz2xf57 77yf96pjj40uocsg94l5ydthzyd44xh9ek t 339cp5xke2m300ekoy6dw6h 1y1kx6quog51iu6dmm6kyxhc 12 -dps3fs4zulbx16au0w \
2xvrc01ivwmd1jqioll 1b vx4i70oagzi308df6mzhx7z24p4e95ipojw8chl8 2vyzl02c0ifv4n1yjst82de0qelck1bhmks4pzs9l 1k -12dp8bstnvkvdkojczk @6,1 13 \
-l0oms22ge3in9ap6al2bhq7osbigkoht1xc 11aq7ee0e6x0l1jz3ev4lr690n4lxrsw116z 1c 3miljufl4314g8vu685zynfxqnt7d2ixy7q755picyv8jn7ifvi0w0 \
4dhbjevl5jbj23zm8ynq2rndicm5f69tj37cplbcgtu5u537ndeexn 1l 3k1pnismya51001vqshhvncz2z2vsjanxmo @6,1 23 -xfeeq468cvirom5r51nvvc0emblidxet4w0 0 1d \
f9hu55my7wvcqtq1g5ipspxm8dmlpilttp25gxqmbq131p2i6dw5qipx2z8fzz 1ruphj1gkt4ovos3mi98yr7lfqfrxkx0ockmtq9g81t5f31fjohzfiok76qdhov 1m \
-2784khyw0uhm17mo9fngplo3cxc2qw61i110h9ts d06sceshffz5grv5nv3wx8heaeg2m5yoe6yc4b0z 24 -4wv8z7giaa525hsexk5xnfgqyfb85eet2j60lq80 0 1n \
1wr9n91f6pmdrc4d17dxv4d4dz2d6stosdjide38kv2mpg8dd2t6ohpjk9iezl4dc4020b1u5vfb7x0t7n49a1p0ufwg \
4mwh14ivpwqh30tsd7g24jzwryqfssfoclzpiv24u5a7ks7pagv2oxpw2yxu8dc4t1hena76ity91srud01h5qwazb0r 1w \
-383d3cxx9v0psx6gbmtixfqkg0a56vnum0iradsw9n01qwwcwdus50rjqe2kf1kyu0cl5figw7on8i8td4knlj13bhfk 0 25 \
-1fqi3bw3mve2rovgsv7tlk8i8kjy1905ua7yn8v9any0yfcwsefz9o1t5kohnfrxen2zwjnjjx2o4j3hpl0e3oum8 0 1x \
-10z3zxo8n9x5u4uf3jhripxtl8wbjb9ywenkdd97ghsx77srruur1nv6n57h8vb14jdyzxobs6em63jbqvlq55mpwgr8yryxzs8 \
1be7d4vnxxzl0t8z2dulbnf9o161g92y8i2jcgp0aswlvq6x5egvg0r713ht6l56sbir01zsljs952fel97xlhm89ckookn0m01 26 \
1jomowkz3jv2o9mgx1ul8qqoivp1kg0i5rvixpizom2widydjp1p7jmw65dypb4lsi9m3f5xz7o3cq8666yj8dmycmcycojsow \
251yi3r3e2rnq67mek7027w0upl78jes96dvoocscx25dq3csailuxa2lra56aooyw79aji0ib9gy921w04jbh9fiomhd8pcdh 27 \
-2ulo90clomsxyep239cj0pcf89t1tu9u3zq2bmre2en91hexgw4jz25rm2cuzre34axbmigh6o4fxbk4cw2okzx6h4w10wkqpku3irmnls \
5cypsps8fkeo9vvvlwvhw1t6ktvmjbgw424gr5j6or9qmw9issrizmlx3z1ca8g3y0js35au87j3pkpmykq1wnm53sgx83off1ql7jei5n 28dkhr @27,1 2naxkniif1b wtl71iv3aps @18,1 \
9dtn2sc9kb0tb9pp7nk @11,1 jpjpzrj6d8pooekkf1z4a13i68w1td53gn40 @u,1 551vnuw852aq3bgkwmibiefnyy0a8nlo1vbzihnuo @q,1 \
1kwbcghll5thv6uphpx4z817d4tajum0cri9effbp2m4bxvags04cwevuvt1f7ljyiwfftaptkfg14iixibvcnjgh064g \
1ucopl8bx4dtfjckaje11wskqg198cpqbwhya8z0f4gumtgw0d20tmno8qhqgf79i1q902sifrp5lhsrmk3wmvv4d37cyehtnln \
2cjay45c9fd1llw8q9o2luw5jbqvfgbjdn3qly4sms6d7fx56ddswd19waulx9gpn3si8rb4n3shyph8tn0o3fsvwav55fkibq8k5c0 @f,1 \
f04ew5usoi12fskedz0k7b5pypryixec0h1a4pjh6qz8sv8wqurq5onl2yrhgm2swd4hja6oz7hjovzchqhvrjr42dztwf68ql5yh3a0oekx6o \
rw5ngkcyjqux4go8g96sj4vbe8ekqz1o118a7pnlr2r8g9x2inch18kjog1n7x3j0om8nxxbl9xve25nd2tecgfxgovjbmxai19b57xgj5jj7nut \
1xt8e5hgzwonsq1jbregdyu1qjv7xicxjlmfal7kj1vc64k55zo9th9bk2e93a10z62hox7crw19sinb4jtpi8yvrnpdjti7gsgmzmmun6cun29ooy2o0 @cn,6 -29tt1x @cb,1 -1ni47t @2z,1 \
-5okimt @1fz,5 @cn,2 -pm5yl @c5,1 -1bf9ir @a,1 j30zt @i,1 @cn,4 0 @173,3 @cn,2 4w151f @cn,5 @1ss,8 chr4fmbhlnvpw6p @4,1 @1ss,2 pj3y7t @cn,5 57 4g fv m8 e \
p e9 b4 97 @cn,3 18 2 vld16l @2bb,5 @1md,2 2 1piwkx @lm,3 @s7,5 l5drx @ce,2 1rrjj tro8w 1 e0xfr @o,2 2fl55 @6,2 flj2t @dh,2 1qe3ft @22i,2 1geik3 0 4 \
1fta6x @l,2 kp8up @16l,d 6 @b8,3 2 0 @ra,4 5dw4t9 0 1 b5hc3o 0 @2ja,4 @an,6 @7h,b w @9t,6 z 0 1 gjdgwc @16,5 @u,b 10 36v76d @dt,2 a5n2kv @2cb,7 p3k759 \
@2k,1 -a9zgj @2v,1 1x6xml @4,1 ykxi9 0 hgwnb @6,1 8xqfr 0 -1i2av @3q,1 o 9 n2b7j howzk4 i -fxnjn57b lube4dts r cxcp09sm3hl 215cvtmg5pts 19 \
33imjz7iare7q7xk1k57v01u1pn0yf 4rl1f13rheu0viktzgv3u4abcx48lq8 j 1flwjy4kk22lff 10c5itkmyvt6ps s 949lewzcqp2nbqkqv 3doz96kg8rsnfrips 1a \
-42dl78r2q2m275ifzf4s7t3u4jogjhljr0jf 7xgezenun816zu4ai670llp3sus0ox4s2ku8 t 71pp65h2bbofw8qup7qy0lu 17rsyydnpsiyzmdkiig2f3q5 12 -2f2u4zhqifbuhp44sgyrk \
3mpbsscun75senblnyjg5 1b ipcigig8dnnx6qosmj1nc8052hpcf6v8cta4mzd8x8r sirhe4ekg787kkdopxbsvnh2643c5a9bwirbq8r5z54 1k -1857l24lr0dsajdx9smww @6,1 13 \
-168eo2sgx4ibq1m9fa1yjni62cnuzxlo34glc 4zlil9z4ta354hv6ca7k35pgmju2gsrjg5rmz 1c da1gpr49usuiuoyveotkwgyrfnffevpo4ciech98mcbdg27pdvs96eo \
l2aysqq4rlwu7zyin8l4itwaeuiluwb6n287c96lhime9wih97lvapn 1l 9tzo410pp9ewbe7dclktfbk07qmp1uw4xiio @6,1 23 -3k9x44ji4038sj20yiv66p299tvc7w3mslkow 0 1d \
55v4y2vc43i31qn8mrfh9l0wd8chk16us60afycew124e70fwoo5425t47a47uaf q0r13rnzt7qxk49z5e0mun6iqcy478ab1mynvz2ya036jx7poi8ongj363p1k3s4 1m \
-b3s97vhxuk1kjt9qphppqbeif815v1q39nkfl569s 1bp4qk5h7l03flt391ud107y601ttixbakymvqm5et 24 -8q8pesrrtyv0r63vqz7shverehsusvp3mzdmgaxhc 0 1n \
7hrvs1qnqdjd7wwc0xptxh0w1jl3c8nq4487349qyvr9obh4xeif11mi9lul6w0aqerwqcosbqhhqv8gdgnjptv0ep7zeo \
pzxx92228tjzbmn8og4u87m30zfjknp54o2ovcv8ml327djpyq5rdfi6oweo5zin6hyvfznhvrpbakq8jemyq7knjgvpmv 1w \
-f5rjgjod6rcirqz8oim6ws2p05cv9n4brhtjugimfgdml8io9q66arby4ty7yy2kawvw2b8qeuxamrv5knkavw7kmd6n7k 0 25 \
-6ax2bh9uye7sikx4028a963cgm5v4i3e000b7ugm6dsw4wubfxm2pkpm12p3839rn7e26w125mbqq4c7v1q7990jk00 0 1x \
-3lddyu6bzlfv7vu96j9smuw5dbm53yww8hqr2vtmo5h7ljqpswlgcuqohegjp7v3ka7mgfw9fduuy3w60s49if7vr1daodx0cwzsml \
4budqrp3n51dyiqrchfnr07jwy07ffpg2d6hn6pfmvxmfie7kvv3p9723fezwnymrnz5p4n5f05y4ckhlucl2203acf44nnafvm254 26 \
2y1xv8sslgnqoj86qvaexkf5cmwq3ys1xy69sfe3wftwy3qaik0zvg7cq21nto2zrwk6xv07ygx5ubocbhrobbwuuy3bvs5ponwg0 \
3w9cdaizofc1rgva7mw3di6sq1szhhqi24nua2fovec9dyjzme9zqbvjvvvhwzyrowdn4m6foay5ibb8n9bbr1svrb6eila5sounj 27 \
-768x8fmcqfdpxbvuknpvmf0u74qwecuvvp9n6t520uh26wesu6so3c7qqrryhn40maieb49i078v0ybd6smkrjksu88xv4nh5olbawwext6o0 \
cc77dywpf0rifkvm1y5jipd8s3ddpxcky7x5inozi8dw1fv4wx5up9o7ls0scob1cmksw74xtfl1jxw1mvhelq53czovfs2in19j8qx9p9k8p d9oqo3 @27,1 tflr4iilrxd 84lfjahsmvb4 @18,1 \
klx7t5880hxl6osrrw9og @11,1 sifbawydbwc0rn4my94cjidqtirpp1wxrlybk @u,1 890s5jmg9hxtznovwsy41o85pdex3rggukubwzo0e8 @q,1 \
55hpadfhnbf1e83j2renlt2iiz15l1af9j4ae5kzdac4p3i0n4msfyjt09bkfr4nnnb9y61l1643j30x8q36fskdfw2cpvk @g,1 \
4xrrkkqdo3ecar7o8xitwuz9di4pkd5palx184m9nvn4rynpbin16qla6q83euyvjgmza6mybmej8pmf9etedjcozx3bgad2gyw7vaksg @f,1 \
ww11t7sis1n6h7soz3jtog2e94fbaxu11d4d3hji2qpb8pqefh1suf26v7x7cf9i0h3d3lf6eea1il54w88upequ15g8plf6zaled9l6fb092w6ps \
cbyt3yzdo06qygba82po2bq9llektdmks2icllr0raiim4eumcn0xl3tfy10v8izaemzs387dlthi57o042g1vzq3cs2583vbazat3bm3e1i0p710wuj \
v8xw5qeg7a6yzy3j6qe7mug4xb173ukqe89ooiyg5jthdbc8cart0wuz7nf6bulvujjet10ah2a9e2k04uhqcu508i0lgmfwskteicjyvc4we4g8p9k6ornk 57 4g 0 @21c,5 smm9b @31,1 \
@21c,2 @119,4 -mfagd @sa,1 -267t69 @a,1 paqi5 @35,1 2vhk1h @4,1 @8i,2 @8m,2 0 1 @113,2 2cjd @8k,f jl28o3g8py1o9d5 gzoug7115z9hv5s @8k,4 @8a,4 fv m8 5v 5k \
@10x,4 57 4g b p 2n 0 @s6,2 2 7dtvn9 @7k,2 l @7k,2 bd9l5 @8n,2 oe3wx @1fh,8 3rt5f @9,2 9dg5j @8e,2 tz6v 0 1 7ik2l @9,2 14cvf @s3,2 2sw6f @21c,2 2ftvfz \
@9,2 17wupr @s6,4 @21c,e @1np,5 @2is,6 h @c,2 gjdgsf 0 1 3j 0 1 3 @c,2 6 @1os,5 @h4,n n @2l1,2 h @i,d @2lj,3 0 1 3 @2ly,2 5 0 @la,4 d 0 1 g @i,2 2w 0 1 \
gjdgjz @i,2 3v 0 1 f @c,2 @l,3 9 @c,2 3 @9,2 @13r,4 @9,3 @1f,8 @3,4 @f,2 @20,8 c @ns,6 @3,6 @14x,6 6 0 @nm,4 12 0 1 8m0wdw 0 1 7xckff 0 1 19 0 @15c,4 \
@lp,9 @o1,z 3t5w8z @6q,1 -2f7133 @6v,1 -u7ewv 0 y673t 0 32ha5 @8,1 eefx @79,1 -dder 0 k 9 @c,1 k4bbvu i -azusqb7 9pws02o r 7dwcf38kro7 32wy3fos8934 j \
1g7bxi8l1 yfa7fbi28 s -buatt26q82v3 1f8ld6oelm6ozk t nyxz2zr1b2tekli0npob 2q7m76i9ymdi7cj7yv2o0 12 -1t7o3ykb2tdiqwow wzp1kp35m92xc2w9 1k \
-b2ddnktugqc8qubk 0 13 -1xotdgf51c529kg8wauunsss0mzq6llvk r47xqgz6v7397exuyq4l7tjz1tp82v5wp 1l 72v8v0llhbplyd2x9ohxycqkt2mptqi9s 0 23 \
-bjo2i81gzcfqq5pfudc4e4k4a8knf2800 0 1d -y3lexfnshts1djjmip4bsbbvmq0gi1loampp5 3d2twydxwkmsuay7admi09t4423o1h20392pll 1m \
-12405tw9hs925c7x765m1fzvu1sqkg9jgx4gzk a38hqv5tppweiwulv4vi0tfcc6b04f609r84sr 24 -9mpd65tplrclqhgpfllkoqcip3i61g2c3fvgg @6,1 1n \
-9l23rflh7v9z92vnis978fq09jz64epwckglhuvi8 bx4y37zgrmvu6oks1kx9mv783hzbrv2l31dpjn8ej9 1w -2t3uyia3snvg8ifgfsp8lgzdaw8x7bcuee06fm5z71 \
6meqxsfpbcporpnjkvmhcpc0hxzmjh9fporm6wwo2p 25 -1qxenz32oylvgdnpacabdhlfk5e64leleswl62b034 3z1nd2ntl7mm286xciz37meep5zrxacv10gkijqsuf 1x \
-sqm5hduzrku88yv74yy5gailg1lhg55zpuee6pdt97w0k5611kli vdx6d46c1w7jjuni0rglwo9gsg0igbizh4x45pb3q5a8wglzihv7 26 \
48j52vtxu4bwb1pun4wvvfjecvsux9q6nlzr3sar5n85f49r1reo 4hf0wqb6v4lnd4dn592deybmyx57s1na7l9vg8ratg6lucnpn7p1 27 \
-6wu9j5o9dbtwrud9pa16e1bbgzcixpp6nli3qjemeizvdjcv3nu7zlgv8kdc dpw9wcxb8t1nxnmnnw8cd6x4j0a7azrkb5ep8c1h1r18sxuzah57k8n1f6y7 a25nxx @21,1 33ja10ob \
ihhokm4pdiio @18,1 4vprld67p6wc7k8ow @14,1 cslge84juyxnuxc91nf9d3ty44qk6t79c0 @u,1 cggwgr6pm8vywf37almsfux9abvf3s4x79f7ocg @k,1 \
3pht10tjh73badkuxbxpnyyno8w1fnenitvy0egbegw @j,1 3ruks76coomcsvl6jiu2yxl2drvsu44gp6a2wcn7bcdwq1m0zccao0 @f,1 \
x4b2ld07vb74pldfghpsb3catz9vs7a17rt6glqm1gd684abjxjifyoxnlk5svls aun5tkresfmy7txy5j3eamum2h43d89zg761iuxv29x05lmeoi7me9jnou5ljsz1psx \
q23jqlj20cko9yotvwishnqcemghoah22rs2uw2dc6ove05hxnozhny8igywk3zp7wwk0hs @l1,4 -hyz8rx @m,1 37m2n9 @2j,1 -2g4p0b @4,1 5u5r5v @1s4,5 -d9azh evu4g acunpr \
@a,1 2oeujj 0 eyomt1 0 @cf,2 ycp uv4 1ac0er @m,1 @l1,2 @cp,2 5nsdol @6,1 -3pudjd @ah,1 -2mmrk3 0 @xo,8 9r0wy56glnag7er @2wc,3 7jztkb @2xi,3 @kz,4 5v 5k \
@xo,4 @a,2 @l1,4 bhuliv @210,5 fvi9 @1de,2 1ay1dr @2nj,8 400ef @i,2 x5bvh 0 1 db6yp @c2,2 1jtzh @l1,2 roifr @6,2 du9f7 @1rv,2 5rw11 @r,1 4 atvxn @lv,2 \
2enl29 @2w9,d 4 @8t,3 d4jutj 0 1 3etm41 @7e,5 @i,5 17 @xi,7 @xu,2 5 @1zx,2 5ighmv @6,2 2 @6,2 @y6,4 @y3,7 10 @6,4 @i,2 c @2eq,2 5ighlr @x,3 @2x6,d 13ybol \
@ho,1 -10zvyl @2j,1 sw46v @2r,1 2bmyn ilsnk d1bnv @6,1 4hisf @30,1 -2bhi5 @tl,3 sw46v a2y578 i -axqcz6zr cg31j4zk r 16n9soz20ekr 4mqi51yqf7y8 19 \
199ldcnsvq6oak371bd2h96bxa4fa3 1cw01gvv4y0l57i9brqwejauaavgr28 j",
  "f7bxx5ah7nw4h 7sezitawex5fk s 7k2gmakpg55cggzr 4699jgh95q1pgagw 1a -bu3vp5imphrjlj6kmou045fame4wghf4wi5 ulff6mmzgirzs156cxiqrixglzhmaektou8 t \
2bp3j1pg76ttu1j3u6elz9l 2wb2cflhtyx13p4gvb5iqonk 12 -vcb5vsx3o8iux4yat4w bogymroqsg8p29vuzl23 1b d879gkx4pbv3aqxc5g1o95qxfk7jnihd7qhsonfqyp \
19vjgi8gdixmpel43c81y0qb57b98ihx9t76v0yfewc 1k -4fdt711lp91z66syh2bk @6,1 13 -74txaa1k18inysczk57jniwajpejctn1nzeo pudsinrrrgq3pgut0l87t3099diewdtfdkqz \
1c 2h16fh8gu1gt92omrjum46q2izal328937c94e5wlx1atgj9kdnaayo 314aup99nu82jfnxgmiau2iyvgo5hucubtqieqas0bf9waqatub055n 1l \
17pi9ccmwu2elr9cqz1hosa409ilcclgpm2o @6,1 23 -1apcpypfm1s6gg8rfxi9tvffy5i8ocih8gsg 1cytx6xo74o3zg1mdal9vuh2dr8jqc3fytih 1d \
o1r5s27b6xe35ipi0uf2tebdpml1nnhvs6irwoumcyoxqzsx37cs511pa2hn9x5 69dfcdv56hlrl1bu8r81v789mtoyzgorrstttmjyexbatcdwuowk6g8nklnnatd8 1m \
-9riiqz4t02nithabje62bkqby3j9gdvee3hnvn474 1ldmgraxjh59x5e9y5ysa3l4r7qt2fqubimc635gkb 24 -hu30ntok2er5vg1zmswzkx1c0eq0snuzmwhtmdq80 0 1n \
1q1kcc7iwoudtwbo5h5r7aun964bfina9c5atszxxgmcj3jh8fpsl8strwfoyzl4beyou04fs63m1xo8ebzwqr854zr2f4 \
40kxw3ld43tijhe5p8w7uhef5jaa6g0n3nwj6jqlwlqn99kbd75ahx29cucb5m2hw15fgmh5ilxd7hzm4b5vwqr30xxxfz 1w \
-2wmk8rqx58cbf8d9tzw6pe7wgmyucf99jnp8mswatj9t23w2kylvsmvrqdt60bnh2yv04dtsc8cmlyzj8jbdwxkg4a9ou8 0 25 \
-1fk028h56yz5xpeo823lnvcqaqmt54xfdaqxyj7lmcylv3mt11du0bi0kdhxsmvypzcojuqg7d5sj01bc3lq5lamxa8 0 1x \
-a6b8ut82a7evfl9eeflvx652ol6yjjcrmjd03s7uk8caz7vvmw7cvgfem4vep55gqbhobfw8z8xxqbbhk4c73s98v1e5aghp49qpd \
da97ley50r17fw47h699lmd28w2c21o48n1jh33f3nj9f2345z51fkx6pa3uwuy0gxnip8xk4pu9d7bwiyro7jxnspffyc0sjn0vi 26 \
4vg48idmdemlhb40qod7qa5uvyh1tu6ix60k2kp0nsd80d4743fnj9bpf6u7imi7smofpzf3luvoak6bds12hmm1lp29yvl1d5e68 \
6n4lsph2idilpy23ql4mst6j4g1610u24birqjjpjtrmpj1k2zkipsglcn1xgfh08gtrcmgs2cx4olny9hdu3rytwcppz60e9tifr 27 \
-30oax8m08imqvmwr5t1pi4gvl40n276oy41i1aeyejg082iuzafryhr4c45koa72zfkc1hskl6toofkminp1x1bmj1qp01cc0delhb06w6ps \
5wp37ocnidhxib13atx1ego1u1uk29nfzjz5tszfrm0f08fyagri2bvr44hfpf5z8rvqc60k50n1f5kypuqasevmrib626sfhnsdvmbxn3x7 2iqjat @4z,1 6b4xta1zm5z 2bd92izd7lz4 @18,1 \
13rcl5jv8glgz9t47p8u8 @11,1 dl6mro18p3qplzaj7w8g0ao7cmqxx17o2nfgg @u,1 zm8i98dq87sw5pp3s9ixvo85fnd684f86km6wim96o @q,1 \
1js8hzkrtts1b8quh0vjd16qgksbii0mrl1zmspm0m3ig9mahumol9swuhg4myjhy1fqde3azhl9x9h34dubkcxh65zh2ww @g,1 \
7mm6ccv9t8hdjnktbvvnxwvlvzo6zor7w3n46a4qep7he5cot1qr1sxerlgdgrgy8nj73fcriu2cy3zbyzdgijmzajzbfminucvixk64g @f,1 \
gtlds3t2qb4nzxltusteztsmtxqys8dbyylg37dydg8nwkvyz7olgb7s2dzccxf03dqdf6sjt0racfg9ziknpe58eu86ajarvkbz5y8b265pq800 \
90m4joyagoibnn99p94ciszo87u3iuo9yf07947f7xdzy8ezf2c4pyao9pt73wq159cd5xop0zcxf28m3n2pxn7aslelcet485nbsxbhbxq3rpni3bt \
mfzhja9dbufl56ixn49twdnodrzas5wqwrv6uzjz6lfgpki3o8o7c0uxzfq2ntan69l6uzb0vgygalg6gn9q81s7ciy1xsistuqvhnnh00wk0yxvkfrp05c @8k,6 -acunpr 0 -354pah @2v,1 \
-2jvnc9 @tl,5 @8k,2 -37m2n9 @a,1 -57qdn @12,1 9grox ntc74 @8k,4 0 @tl,3 @8k,2 2k36c5 @8k,5 @l1,8 qactk3fe16p6081 @l1,3 pqiirt @16,3 57 4g 5v 5k @tl,4 \
@8,2 @2w9,4 1t 2 ed8qdn @kp,4 3 1ie73 @jy,2 c55vx5 @9,2 2t 0 7 @8w,3 m1d2f @9,2 129npv 0 1 bqvl @20c,2 jfdo1 @8t,2 1cvl53 @c,2 oft5n @8k,2 11b1uz @8e,2 \
8jw31 @l7,2 16rn1z @21l,4 2 @3hy,d @to,5 4 0 @iy,4 e2s0fp 0 1 2glgg5 0 1 n @gm,5 @gj,9 @ga,k s @29t,6 @8n,3 @9n,3 1dm4ek @8z,2 p @8t,3 @6,2 @92,4 @2np,p \
r 2 @2x,2 5qcq3o 0 1 at0qtj 0 @ld,4 @2i,h ca6nr 9awbs -rbmyt @47,1 3pduuf 0 wlxxh @4e,1 2y8tj @4j,1 5s7jp @4,1 -lxkr tro8w o 9 @c,1 1cf9i4k i -jq0ejjzl \
tw376t8g r 7k2o5juocflf m8ued8pu95vk 19 ecpsvq4arkuufpeisxozkmwzumfhyx d1msf99b4u652zbnukwdqt625f4tzb4 j 3j86955h2m7wmv 2g70sif92xphwg s \
wju6tjoujs95leuwr d4kxnvye6if94a4n4 1a -hysvlwb6xuf6re2kaf8i04rzxwyo9xts19wv 12hntofovxk4j6h598fp0ar9uiblcnlkda9z4 t 16rcq73y4w67okaya1abxhl \
kvd6ehh0fddeji4c9ayfi3k 12 -18mp9dnejv9tczauqhurk 3zq85fdx68na7n5wd867r 1b z7b571x3vxyxnvf37piloghyrq7kpa0mzp297ik1oxd \
1qq5zkzvyscu61yioyoh602wjv5ik5fz1kmjus6ykzg0 1k -1lvdnykymhcb1w7bwmfi8 @6,1 13 -391irbzie011m5h2ylan5bbl905qtx6zruv4 r2k6o2hzo7etao1mpjtv6brjs21wdnkxikkp \
1c 1wkai27jb9ourzu60c4yux19cez7dvyihprr0zyyx1rk479adxw1idc 36atvi76xn3aaa2qeu8eawvjnjzza7rmmrl30ndk88mqdxvk4nsol21 1l ps22xtel0rpvssm8lg8ykpc0lba5fkcxn9c \
@6,1 23 -k2tekucr20da29zghvjcvmgl3t2dmrx5g6ww 0 1d 5itcrk5x1tb7wsr6la2hojia9q9glabwr740xozcpyzi0pqbhutsvvc89u395ych \
hqzncn3u5f9evax84lybedw5cl20e2kvf0aea12xw2vrabbw09ysp80bcn3satzg8 1m -csobwqysndbujxk67ky8nfoo0flwh3k1r3iup7m29s \
1m3mtlm7dxx9d3nfnq9l79iohie0w5w0poko5p3waqt 24 -82p7c7xpdvbtf10h6ek1ib1eusfvxyemarifkzqbk0 0 1n \
1hul73cgjrggir4wwpxj222y37nvk7yhjusffzdjig3n05niuf71iwb94tqh38tvb2to4z1fn97hce3dnwrdnauotf6kf3ls \
4gb5z1uqehk4lxg293hi1hotdt74xzodqb1ml0o2ylw0pnyr1ghue2oko9th6d422vu4vjquey1ctj8lvd4vighdzn88i8m1 1w \
-2v7uga0undq8gwxli1z50paa1dfjhy5umk0pdy4ipqks9132dg4mq3kf11fw30kikaszxo539ldzf3az7pyp9mw7svx3bzls 0 25 \
-14l6lq3ecac22hms5entowesdvwbwuu8p09vps016bn7g2b3kifepl11tleual727np69jyi8yn0h5bunomcg6e40fw1s 0 1x \
-jd6r70dos3gkyz16v2rmg5dfrv2g47esgh1z3n8p4kpg0o4oheyxx9qjjo60rm66zic8ytmi34tg3x25rq3t7zsx2owr89mag81y9qg \
owm61bikc91plj5jpbhcrfd0lmeh9ynw0cfmyxgrfl8d8o28zdm1kstamb8bta0v68geznpjbe48b7coo2i9w6xom32kfu52oel59xl 26 \
5vl6ueke13u049fsbdqi5hcqiiav8wr9ynrm7ptx4op296xiy50oe3szc42qglvzc3mghkj4p5orb1wm6y1tcs69gdayi5hybg68we8 \
8ave0fu6s30kj6dukfts954c77gtrbjyo457nn5l572sew0qzsjcixlrjfqrxrcae2tgzvwifsperqg880u3aqb87d0uta1ow4v1rb7 27 \
-2zmbpx6mricg2rijagq95mz3t5gkb35yfmb2c1ayk9hd3tix6ydbbn7mvx33jyfm9wfka6d18pu95mq6mcvsmjvbj511cp76nfymz9nxww5j40 \
5nvs7rlhtck095ogu4o3qwknxrqh0u20yvzw5o94o0bwven5g2tq65ckdcdkjuoxpy6timz5jr5st5qx4463wx68fo72efhty2aub27sxal9sd c3tdj5 @25,1 3yvja6t115nb 18hosqhfoibr4 \
@18,1 p0czz5n6msqvyh79ak0zk @11,1 5frkb7nmfdto8mepw8gl6ccgnfty7m8ll7i0w bapfr7bfplgtjpk1m3v4eumrekq69584zs0p3vra37n \
3jgzvuyd0takwei188m9mih1aj4bux20fj015viflvk0 @q,1 17xmnkx65cqjt8s10ro9jbdvg1bzh2wwvd36fj9yt8x6tklsowz8fvy2iq6f2z9w2yi6z66v41vqn59d0vbwwi4qhs7fvsqgw @j,1 \
xtym2ii72ps4s4lt1tx1az48ik56z7r1lq6v780a8a0ssmam38v6db48k8e5ui5r10kqdxcp4eqcqetmkx2bpk36j44r93g3bkelmzjqfwg @f,1 \
fro75jqt9eav5yxo6iq3b05aer5vp86slqzb0jrngdm88r7bvj4np9uld9p11ehw9w0oer8jgpokueqkyw67dbwyhcaa99r5y55utcsqh40s69fzeo \
gvdvbp5aih9epfljf4l6ybb3tokii9430jng5sdlzjwd0vd8bm9d18fdarhxrgbm0i385z04xexicoxp0mbwb4udb3oo0v2d321ru43fb5jjn528b21un \
17108hs8dfdr5hc2klgj6i336j3phhhy5x8p27iy8mvddetiqykn138x1igixz7jacpcknyp2q12uxgk1nay04d9ic8p8vezqc0wtkzlxjfpod1icoz74o9o1s 5v 5k 0 @vc,5 3fbv9 0 -12ltf \
ilsnk @vo,4 @vc,4 fay5p @39,1 7qg931 @i,1 @a9,2 @vc,4 @a9,2 @ad,2 @ab,e 16ynm7lbmmbr1iv x2bdiv6vgi0yrk @ab,4 @a1,4 3 5 @vc,4 fv m8 e9 b4 b p 1o 0 @2aq,3 \
3f0t1b @hv,2 @vc,3 1vv03 @1p,1 2 iiic3 @vc,8 5xoh @1pr,2 uc53l @a8,2 1q52n 0 1 3fqpx 0 1 9qj4t @l,2 9qj5n 0 b 2p0nyp 0 1 2p0gsl 0 1 @vc,e @ab,4 7ikjyd 0 \
1 90swz6 @7b,5 @i,5 1m @1dd,6 @3,3 @3r0,6 @6,3 j @i,2 7sv7ub 0 1 2wu30h @c,2 7 0 1 7 @c,2 @w0,k n @tf,9 @t9,6 l 0 1 gjdguz 0 1 18 0 @1hj,4 @1c,k anucy7 \
@42,1 -61ggn @4g,1 -qi5jp @4,1 zmseh 0 ypbn @67,1 lp5z 0 -qgb3 0 k 9 @c,1 qpq1ts i -2rrkjonh 227gd2ps r 13v6dztuh6f rm2l6zg9mv4 j fyrsy7sf benvbxxa4 s \
-6x4208s8mw9 48t7j3doegs4g t 2iks40gxmmjxcyg4yxkd hfbnabpzj7p3be0x6w3k 12 -4vxymz6iiia2ww 6bla3ncrpm4ndj3 1k -pmudywdyobgty8 23v3d7s98jdjsid 13 \
-2agr8fdzuwvxwngys5391w3c4nlicp34 zxhuzajm2gtk55jr3u7unkmfw3edtk2b 1l atm4xb10szqg18rlmoh3k18f2b2xyz9c 0 23 -fnr8cg1m72dk7nb730xvdi32juj573sw 0 1d \
-1z37boaukviv39ylc21dsyjejwp06bmnbp52c 6ijy3b446ons9ig90q89eofig9ftth9otyfcv 1m -40flrqwy4sd1ttgjmg6g29tjhlzztg7hz6dc \
1awsf280u4xk1whnejn92xopagad5w94yshgz 24 -4csw6lvn1kwxrcz0tedxfwxo0ynti3j2v6dc 0 1n -1gx3cxgi76bdqwwjkztoq680gjfcs8pvqpgijrrpc \
2t2512df9mpmh7i4x7qe9pzi7gj6kkpigbs2by0e75 1w -18sghhkna1tj402oq6elvzgcxc427jt0rporssusmu 0 25 -19vw79fkbwxwvrmk6e9hksqoez1h1plxoy1b2xlzbz 0 1x \
-2agirzb896kinjrfr2ab9mbzt60qlp9mckp1ah1km19kzutjmj9v 2oc4rdsjpwkfbkco5bjiy6q69t7i4dtudwrxv3enk4gs4hd56kl5 26 \
2cnec6kvil7wvyl8bz2ch0r97q91x6uhkrypm392ay15a3kus0lc 0 27 -epdtv956rpyshv0tihd20vr1ebbjsnrh6n8ghihbzwjk1tigq1t7ixxdyi \
w7ah1xed96xuz8ifshzp99id2xjk1h0bnfxvaep1sxumh8yuvz0uyalc5n lmzv qsi8 43u6yjev ojmau7igkbnk @18,1 kymgqqgvm3rbq4g @14,1 kfie09m6i131kch1oea2e0bwveoasb7r4 \
@u,1 2h4t4nv2zozj8bous77ue1105lt61c5aegk1hc @q,1 2zr3g0xra5la12sxvuu18ta8s75b80c64t55v6orif4 @j,1 anwfu4xxqzcg63unc7ygdza7j2s2nvggy44lrr86u66wuwl70yyv4 \
@f,1 29boyyufhl98pbafsaiyea7rsbw04cqhqftcnb2sjc0lrhzxdbk7tz0nmprse80 cpi7rn3hcq9xfcxwd8hx7l64w2l2ytbxqhfz43owiklturwb5xof3mbtzpbatqsx1 \
ukyvca1pf7s2rmy48xpco7ukhm0czep1iqw3yn8rlzi67he22bed8jx409ry4ohpw3hds @2kj,4 @1dg,2 @sf,2 -25102t 0 5l8e95 @2r,1 @k7,4 @jv,2 @1q3,2 1f4afr @e,1 8t60an 0 \
9 p @9m,2 suquh @35,1 @9o,2 @14y,2 3gl1pf @6,1 -3ioisl 0 -13rwyf @y,1 @sf,8 5d7gh8yxaazaqd9 2kqkyspm5s7chz4 @sf,2 vo2nyd @16,3 @2kh,4 @sf,4 @a,4 1n 2s 19 \
2 1cev41b @1dg,5 6qav evu4g 2 gu1ul @1dg,8 45311 @i,2 1lc3v3 @9h,2 81w9l 0 1 xt1tf @9,2 2wqh1 @jm,2 79u6b @1z,1 7 5tsz 4ng5w 4 2tgrov @c,2 1eqafx @2tc,e \
degg90 @7h,2 34x0om @6q,7 1a @95,6 7 0 1 gjdgt5 0 1 3s 0 @1ds,i z @jj,6 @3pc,3 121c1r @ja,2 yqd2z @37h,5 @1rc,e oh5kax @2n,1 -7c8mx @3j,1 132ml5 @2o,1 \
31j31 ilsnk 1a7gf @5g,1 5bu3 ilsnk -euej @4,1 o 9 @c,1 rambzs i -139dyau45 xp40l24g r 56fehj7tof 109v2xydg74 19 1edshb7rsuajykhfjbujvqq5gy0if \
22g97szlqdpufvort3f629ktch7s9s j 2g6flot9zppmst 12jwa20nstqugw s 5j5ifju2l1lp38eb 3878fa5i8jlm9m28 1a -y57z08pzwm6r8siq5pxejvfpzlim7ho22n \
2d6fdpokc6sz57rzdyb80jd83m6i9cpjb6k t 1rd4l66cd3vdr8076mzvzmp 7qmktos7qwccfaand384d2cc 12 -1ewq2xspcfketmwrjtog 1xbxfurlrsmzvx9ghqh51 1b \
12hdf9eqtcg71tdfxby73dh72w5c9rmzkfjr2oeur3k 5o8oz9g1othdgi8c2z80fkwydykn39bkrrya8d4y933 1k -p9nopvwm9a13nf50ks8w @6,1 13 \
-prmo22ilvqqdl0ttvgseeyp5qua90a1wy1hc 4i52mf2vtqc54u6ttkzrg4fefkyw2f4i7sq7d 1c 9lpj7kqiw6z8wxjojuxfyyeogcytw3l2vcmcwzs9p3nyrbp9p0sy68 \
b80wfn5kuszi0gen7db6iglhitjd8h5jf7qs2hn078cl0g0i1mdaj1 1l 3z3as90v3ss1b1ke17pzj3xyyozr9uwtnpxc @6,1 23 -4qy10lv44w0dt8joie23g1nn98qrwwlxgz3eo 0 1d \
yl9irlt49n960np7hfnnpmfglnmdj50ryews42i3ymqgqr2nmqpqljyg1v9xpj cr4ktr4z9u9xzjsrcu1eccwi4cj189157t2mrj8xsowz8i60qdzylo3nn3sjsdg 1m \
-2i565kocshys897a2iu36wbwsuax3w2ep8pa4xds0 g8gbsl2jo1mswhc9zu9f45bufmgzrxwr1p74xdzot 24 -5kp1oiu6qt62ivvnnmgobcsbdpu5ebz2jjkn55qtc 0 1n \
mpnlxxxs5fvj6jcdq8gdrahsihpvu2obtwovkfri5hu4ju63yfegtwz31isotb09hwvgawaot3unif0kqhnx4ss011xc \
1bodngyoxzalvqsbyfxkz98bcxo6xvys1ri4ducanl8lkd2mug74mg15yvek7et5xitzf8g68rbbbwec2acqup2rny23z 1w \
-10aq568750d9p8ti32uytjcq07gp1q295svk8jhdf8k4v52do138e0yyl6jd92z25yene19eo68yadtmt3tneucbeg0ao 0 25 \
-g14igbtkt633ounwlo3fbg41gjzudadeq7usn87ru999x5h6r7aflv7oq6vgnxo421ss8415f383ir84wmjv22kqo 0 1x \
-2di0z5tq70i8rw8rj7swdtpylaskdkox7yxqvzsoq1jm55wg3zvoo1610qtq5lygbn56fdvlpe7ko31iegjpqd2mo9osv4bubhzm \
3801j4etp97b0yzxa33mxpbmulj8zkhybwwjb4w62fdtb4qpxzrdi05lrj9v1e7crcsnr9xp31ng71zadnxwqlwedqtaw8caotk1 26 \
2cmmwt1h0wvvx4pwdks2pceuummifxy9acpuck8ksm6oixv8uh4fulsb6rfva34mfeycjms6i96cvusodvjzzjrorpea23aov94w 0 27 \
-f9bxexsm82q1qrxxvfvk1iltcw741b4x15t5exu0zdpwbeqs3nm61dv466rre1pnquez4jazkpnf4wcg7arn000zhnjhdcvep8usg1myo \
uvgif5fwjjhu2cp0jh1jotabjvg42tahnwzw88ljis71w335hdo2gkjqtzptkam7exzfxr0jsqcxg4gvgmbs1159rsik8jbtzusidcz6b 3etshz @2d,1 18yuc2p6ytz i212l28amf4 \
5rzsbkatbdwznrsdh7ff3 axkoqfxcnujfge63dtjb4 @11,1 2iqsddf8qv8z5e2gfodvizqy4tnqpcdpf0kh6o @u,1 imdmm7tcu3vyhmeijsnv1vttjsslcuumwawjaw2z5s @q,1 \
hr8qzdzozl992kqhw02k8hledf6xr00ld1auiobtvs9m5f01erzr5wdq9mqj4wjll5puunpke9dufeeor3pnufag92eps \
9o04ld8h3rlx2wzru9awt3ywjslqyphuzqplxeoi7a5fxe85tza4i0gtaltl46m2a2dz9tt394ycl5xv4ztq7tp758fwop0w2go3 \
a288t1d7u4jbwtwkvacq44fgoof862jpv883gf1d96sphw583xipo1dv4uz7ylt1wnusjifs0odh89trsurel8yjoxok69r1wh8h17nk @f,1 \
2hdg4qy4qasy02yrs5l3mvjx4owgiexdd7kk35hy3krwcxrhd4dkx3b352g05j9gyvkzphb3hdn1u6idqgitqpajcjhvgehae7my7dk3cixqf4 \
2npqhc4i3ekhqan429xgo3qy9bsgkzt9wzehcnz3tarcuxe810rk1wz7m64tkh75sc5w8b2uwb3hfkn09i0am9ynz8lwfa4hg9fipq0kthe922iqv \
6ikcaycc4gzv234tt3rgu1ojy7jjx2bo4jnbjt8nnwcr2bt8qzxctabs6l34ombz2yllualloohimq7lnqgwv20ubogmcv4cel7jcnyqjmpkvpb8lm51c @8n,6 @1m3,2 -4lnb4f @31,1 -3ay70x \
@8n,7 @si,2 -11i0lv 0 8q5fb9 @322,3 @si,4 @8n,4 6yejnz @c,1 @8n,1 @6q,1 @8n,2 @i7,8 u04mabwobyqkldj @si,3 5gaprn @1a,1 @8d,4 5v 5k @3or,4 @8,2 @c,2 1n 2s \
2e 2 225pa7 @10t,4 3 gimud @h4,2 7ufueh @8b,2 60xbt @1li,2 @8z,3 puoxf @82,2 11zofv 0 1 dv2vh 0 1 15v56d 0 1 7fjcn @8n,2 22bahf @l,2 9muhn @j1,2 16s73x \
@u,2 2dknmb @sf,2 60x91 0 @si,c @115,4 @1aa,3 @1aj,3 4 @6,2 e 0 1 dwewij @9,2 1bha5q @9,2 15 @6,2 7 @6,2 4 0 1 5 @9,2 2 @u,5 @1ba,k @3,o i @1oi,9 n 0 1 \
bd7bk3 0 1 5665aj 0 1 y 0 @1zk,d @2g4,18 i @3r3,3 2d1x9v @3t3,2 @3ri,q @3,3 eiiof5 @5z,1 -6d2k3 @77,1 2zxab5 @4,1 fza8l @4,1 qv2br @4,1 3qrd @kl,1 -62g8t \
@c2,3 @c,1 xs659y i -ap7mbyd irnexiw r 1ufmcszsw80h 3vob5wruttz4 19 3uc3b6fl9l368ehbct1315qn4ixxsf 1tiyxxphhf2dmp9rnx6pwl87ypgqk1s j 1tehq8mwaac9h \
1loz717xgzgcc s aedcrm9o0ui4af1af 3z4etvo1psdp2d3sw 1a -3ee4fly3mzvfc02z20drx7rkg1hizaem1hpb 5lfkoj8wmktt4jpc68a3ojrfocgarkhsap6o t \
aw616zl4t1ouvx1rm5u67l y4qiu8l10om7elxga2n7k1s 12 -4s7amf6mgppsz2ero0 gidjfk6vlomm6oee7h 1b 1wuewveu82cy82k3a160v7194g9f2bfn0rtafa8ij \
317z3eds7gj4l0jadedmfrrdjmmhcxratzpnqqykg 1k -6rjei2ksnehgegwuhc @6,1 13 -67iu9sstp2f88gdbqonub8tjxyajp8cc1s k7qxt1z4en0kk5kcsigx2ut9kzrpblju0wp 1c \
zztxnq91wejo4076di6v6q6jodkbfw6prdi5a2ey5sv6s0loi6yrg 2dcq86dbk267rajr9cu76azuekwuco587brvf59sdauc42pzlwche1 1l 1gt8gs3i6a4j5ezlgmrsvu6rx8tso2xxxc @6,1 \
23 -cntl0uf35myir8b9ouwpw4tapa1wgo4h0cg 0 1d -gb5nqeitsyhbshq42whgfh0kh7j3cyvlj3jh98zpiet654bnzc7dd1ahb1ulscd \
2jbwl0hw5w2u4p7lc4j3g4zwhpoh3s1tjk7ctywg5058j3jrfyehdhmmfjvuu1vk 1m -3381a1szxomblmhz657k8a0tbdmjldjlzsxxi0dc d2uubyj4d3aibmvmrvsmpj8pug4ydh0v77t4o5en 24 \
-90wbfafmbz93p9ugaviea7laprv53h3boobu6m8 0 1n qv84sjnoyezv4luycz4lunmfd0dp4acnlfc0eo8rmatbtis960o0y4ze6yds10ywo1ycfs4v6fp8zcldkojrpxjfaxvk \
294wkh2etw8hmevkxg12s0ciefkzjaj1v0kqecypk6x5lj9pn1wzk3rnjy2nripn1i9m8pic3so3dcdg2j5w4256vy769 1w \
-1fi46mx8o7x648l7jf7wqzsy29vk0b5jiillskdqamstrapzq6bfu3hpwjr109v1ii32xq2b1mr6tmlqtkk419leyopa8 0 25 \
-dxknx0d8rtpcuuv0cu35l1pb3oi057rgwbpjq8hpwvnix60owbp1lw9u4pv9d5ik3kkcurkt8b0tjkw5htfkbc1z4 0 1x \
-3p3nqnwddq0b4vp9slh9wzonkmazc7h68l9rfp5htdr9qq7laj7q2jfto2pim7z79og7nj9py2akwm39hfj0ea7pazqt1hrju9lv \
54l03sz4970rqo8vtal8o32pgljvpv4avmsnt0s3jn2yqcctccneutbla3q037woetvl2styytpbzktc616qzpl67l3kzcw6jfra 26 \
bdezawg7c7efzryzvu545k8de89hggqmv5o824qdudc8q7pn6l64pblfvyg0yrngnv0ragn9mac5gafnswx9p0y40n68o65abgg \
igi0dp40x3odgtos4nq2epgy25l66pmorh9kwh7jyphvfmvqfnxvvqcxerst4e2fvscwoheaokj75oj7sx2p65ptk3yhxotgcdj 27 \
-6kh0tal9mduyrfz767vmvg663r46qy9gcr3k4t16833eixezgonan1zf9pxf3f8zdk4znbi1y8uv9jqtvvve7ffpwkdk9d7nhqpq3zda51c \
dl6hvpilkjai2z33c6cwcngl5hxthcsc3n7jerhprbqix0093pbxq2p5a5hcw5jjf8pagq520b2qdb9q3s8zeazl8dpohhdbqab4nrli6id 3dm7q7 @23,1 2vuk5glh1rtf v1ehba6umnsw @18,1 \
2y0lngsh9rot8f1hedc @11,1 2015npf6jotdc7qfl1a6w4g4myw4to3tjshs @u,1 4n5t9y3y15s6t1mwucum9kdxshyeu24x95pzode68 @q,1 \
kcfup1lti4b3a2ubq9el5i4ozgw2ruuvg6yrmc2qd8pv21omnv69aa62vnz82ocjeur506qh7edj1rijxa1wqd80krmrk @g,1 \
utkzuqm8r6stp70on577i9d5xoq77w1xo6sc10cvdvueiuzkemjvuci7pha1wez69u6nnwu7oletsr732cdth65mrr3bzuxxw67t8g0 @f,1 \
12ydm7i3cxinyjnr79g6ztfd4zeya1o3znci3wqwrag0qbp2irtsv5ituqt0opqmerietnvblu66e6j0521fizo8bjije46j1hwvfuns7rpqxp8g \
13c87xqfsitchkqpftnkvs9kbknfe0c96twx96da7gj09zm4e38dk1pphllq3bnw1mb3brrfvlf8pr16xet586vc3mia6h96y7ng9yal538j9pt211b \
2v8kaoycs2tsqn021t3x3f14wji0jxzdhslok14rysatqi64abhe6wyddhri5ocrj0x11ciki537sznm7b09su94y0oi0dszqcajskfeoe4qaiffh0az30g @u9,4 -az3um7 @2t,1 -1tks3 4rgu8 \
ua4bv @4,1 -lqtn evu4g @1pl,4 @3qx,4 62agt3 0 ad0m01 0 @c0,2 @2qi,4 @c0,2 @c4,2 @c2,e 1ahurfor8wwvfedp xzdowe22byizqbk @c2,4 @bs,4 @1d4,4 @3qx,4 e9 0 15 \
2s 22 0 @2jc,2 2 7r4rwl @1pl,5 g0c81 @b5,2 bgvjj 0 @ce,3 @ks,4 1419t @i,2 714pj @2h6,2 21id7 @cb,2 27acf @9,2 dayt @1da,2 45of 9awbs b bwddp @lj,2 2n7789 \
@2j3,4 @u9,c 8 @s9,6 3 @9e,5 gjdgw2 0 1 s @a2,5 @kj,e r 1 0 p @82,c @3q0,9 a 0 @4lf,4 cmnhc7 0 1 3wpzhq 0 1 1a 0 @dt,4 7 0 @1mo,i j @dh,a @e5,5 5 0 1 5 \
@9,2 k 0 1 89oqei 0 1 1z @ez,5 7 @ew,c @eq,g 3qv5b3 @5b,1 -2mymfh @51,1 -9bndb @4,1 13kit tro8w vhgz @6d,1 fkmb @56,1 -ugf 4rgu8 k 9 @c,1 a4x9nq i \
-7dkajn9x 699fan5s r 9r99diruqrh 9bacsphtbmkg j iza858lh h9xszfg0w s 2nto67z57mjp ppps2hfhehse8 t 5iq1nqclvega9zw7rl3h 13kepsv8b1k58yznzxa4g 12 \
-9brmeki6m9msl4w 6n8ush5ozg6mu1np 1k -2lqb95q96yrvibcw 0 13 -11l0gbxvaqejldav5qf9x98j1n3faxxxc dnk60noa6q3rgb1h1qxvyk7xgbfc634ip 1l \
322finjia839waibvexfzvrsnsk14z8xs 0 23 -6fsdg2lz8exv92mmrnrny39o17ij86ww0 0 1d",
  "-udbk9u5avsll3p89rcv56xfiknsrwa2v5w0ma 2w27lygszb6zm5ujc520v84xoz09c9usr3oxup 1m -dldmqunw7rr1lghnk7jbkumdpcdn87hz5upz4 0 24 \
-as7al1lontmjd0f2d9d1kr7yx16gs6fn73eo0 0 1n -u8gvw6yviepfg07g5m3f4s4illtreapw41509bmkg u5rqiakx7ibnjafr49kkhue750hylwwr69r5c2qor5 1w \
-cqdiesdvt02l31jq799wf3bq2e3baeim3o3jh84k8u 0 25 -djgwz5jhcvdsphfow0m9i5qj46gu66p6xm4ogeh4up 0 1x -tzp67w7c7rax06ayfxpaicgezkc1vvbz84r6y4u3agqayme5ssqn \
vj7hgjd1tevnxeac4mcebzz82iuo5x4eu0by7mgxjjwbtb2x5zh3 26 st3lm4l54qonr3icvh0brfzlfm0fzai5zpxk52caxvck6bplnaww 0 27 \
-1dvs1lbsl3ogp4dzxwxja6xhxpcxa1pfa727ep87z57sstbyxk9aw2j4lhhm 2xa8b5r81rao5s5yswe5op3yio8v3e7ev5hn4zuq6xh0uropfrvc4g0zr271 10hq5z @jg,1 rzjhfmv \
4nn6ecqwnta8 @18,1 183ayw7kdjkh6k4xs @14,1 ab4hcfb2q8lfl4pjfqrt413f7j7jpvetj4 @x,1 69ti9180dxu2ts9boiifdavwdaplppz7m1jwrgg @q,1 \
1bszhj9xnf7uw1zlr8t35hdxrkufr4uxt8lhwd323ksg @j,1 6d56amcarxv4oye2zafakdh4kmbw7u7taxqfyh9kdxjc5w0rgu4um8 @f,1 \
6nkrzo3ewdl2lal8q7kgtyncl4sdpa9xh3ygj138y1bd8awj9h2t4gzhlq18g5xc 14l0bm19mcxrmpj7los257wfsf5mu57m9dxf4dbrv2f3hjkxomsoypo1qvz5qbltmf7 \
2rzjsartnnthzaq89qatv5gb661zs3mydujs1r14db3hie78ova91pule2rpzqvd65ehxts @mg,4 -8ycmf7 @2l,1 9cka5v @2p,1 -31vjwr 0 4oa52x @1nu,5 -cpvnyl @a,1 wo2ix @dv,1 \
13bvhl @2v,1 wkik9 tro8w @1fa,4 1pvtid @c,1 @28v,4 3xb1bt @3b,1 -ethnff @8,1 -29pay3 @4,1 @3ou,8 9y2gsbjux0dz4tob 4py2h92b9ptfvqbk @3ou,2 gbqm57 @4k6,3 e9 \
0"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0312Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0312Rows : Rows :=
  SourceModel.build half0312Geometry HalfCapacityData.lines
def half0312 : Input :=
  mkInput 104 0 .bound
    (285431019182175148559249861289845542594498481543971 / 1302083328124999998697916671875000000000000000000000)
    half0312Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0313Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0313Rows : Rows :=
  SourceModel.build half0313Geometry HalfCapacityData.lines
def half0313 : Input :=
  mkInput 104 1 .bound
    (81475977801097233529438801019365586397270829586914015592502183749968667629701769 /
      544374797427025163546145838321288854464763153413755399500000000000000000000000000)
    half0313Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0314Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0314Rows : Rows :=
  SourceModel.build half0314Geometry HalfCapacityData.lines
def half0314 : Input :=
  mkInput 104 2 .bound
    (25415681501660549852179077571169915761013303348416536971860689233677247 / 272187398713512579595573716387548573829216725187500000000000000000000000)
    half0314Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0315Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0315Rows : Rows :=
  SourceModel.build half0315Geometry HalfCapacityData.lines
def half0315 : Input :=
  mkInput 105 0 .bound
    (28921400432213169950315713802176777889326927 / 124999999624999999500000000000000000000000000)
    half0315Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0316Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0316Rows : Rows :=
  SourceModel.build half0316Geometry HalfCapacityData.lines
def half0316 : Input :=
  mkInput 105 1 .bound
    (6597982441791527267133179353148146050280239981986483617289895945502773792823710920789 /
      50398868395193578372910566872996753012835798844078365802759750000000000000000000000000)
    half0316Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0317Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0317Rows : Rows :=
  SourceModel.build half0317Geometry HalfCapacityData.lines
def half0317 : Input :=
  mkInput 105 2 .bound
    (40406094197246914463146358729604756028542616532542248972062774011186669040417372754203 /
      1259971727519443538757349026145046900540515710619650337270698125000000000000000000000000)
    half0317Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0318Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0318Rows : Rows :=
  SourceModel.build half0318Geometry HalfCapacityData.lines
def half0318 : Input :=
  mkInput 106 0 .bound
    (4467121817656177458128247152823211 / 20000000060000000000000000000000000)
    half0318Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0319Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0319Rows : Rows :=
  SourceModel.build half0319Geometry HalfCapacityData.lines
def half0319 : Input :=
  mkInput 106 1 .bound
    (18006824581507808715761217965285939395145758353042950061203003448499430513463859 /
      122606936725258910686592011251253393473494463990794283750000000000000000000000000)
    half0319Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0320Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0320Rows : Rows :=
  SourceModel.build half0320Geometry HalfCapacityData.lines
def half0320 : Input :=
  mkInput 106 2 .bound
    (17621216041482422074535055119935123470613460864628569850939926743471871 / 141764270730344886211716899220978635424706609414062500000000000000000000)
    half0320Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0321Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0321Rows : Rows :=
  SourceModel.build half0321Geometry HalfCapacityData.lines
def half0321 : Input :=
  mkInput 107 0 .bound
    (11059896823682959491049642250840920938888061715761901 / 49999999500000001549999998500000000000000000000000000)
    half0321Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0322Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0322Rows : Rows :=
  SourceModel.build half0322Geometry HalfCapacityData.lines
def half0322 : Input :=
  mkInput 107 1 .bound
    (127828745331641349110383803529210181916064218877683571376763262046225309 / 850585625232654944204127593397651802089451437656250000000000000000000000)
    half0322Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0323Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0323Rows : Rows :=
  SourceModel.build half0323Geometry HalfCapacityData.lines
def half0323 : Input :=
  mkInput 107 2 .bound
    (103297776592582242342635843729838559632875988193420010172641413881939707 / 735641621087195085206747152714267513555234297500000000000000000000000000)
    half0323Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0324Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0324Rows : Rows :=
  SourceModel.build half0324Geometry HalfCapacityData.lines
def half0324 : Input :=
  mkInput 108 0 .bound
    (20879042541204370666704851401062552896776571 / 99999999600000000300000000000000000000000000)
    half0324Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0325Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0325Rows : Rows :=
  SourceModel.build half0325Geometry HalfCapacityData.lines
def half0325 : Input :=
  mkInput 108 1 .bound
    (953804806432957139051946542682418054374583809980630680232474337459985849 / 6804684995056554538162411162606974500385917251875000000000000000000000000)
    half0325Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0326Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0326Rows : Rows :=
  SourceModel.build half0326Geometry HalfCapacityData.lines
def half0326 : Input :=
  mkInput 108 2 .bound
    (2426437995671824904174396295508059980225845888459695510142151012311193712525707 /
      19168126669965674734415360340439862932122987503340840125000000000000000000000000)
    half0326Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0327Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0327Rows : Rows :=
  SourceModel.build half0327Geometry HalfCapacityData.lines
def half0327 : Input :=
  mkInput 109 0 .bound
    (57955131763701335591405067499299864312958269 / 249999998750000001500000000000000000000000000)
    half0327Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0312, half0312Geometry⟩,
  ⟨half0313, half0313Geometry⟩,
  ⟨half0314, half0314Geometry⟩,
  ⟨half0315, half0315Geometry⟩,
  ⟨half0316, half0316Geometry⟩,
  ⟨half0317, half0317Geometry⟩,
  ⟨half0318, half0318Geometry⟩,
  ⟨half0319, half0319Geometry⟩,
  ⟨half0320, half0320Geometry⟩,
  ⟨half0321, half0321Geometry⟩,
  ⟨half0322, half0322Geometry⟩,
  ⟨half0323, half0323Geometry⟩,
  ⟨half0324, half0324Geometry⟩,
  ⟨half0325, half0325Geometry⟩,
  ⟨half0326, half0326Geometry⟩,
  ⟨half0327, half0327Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0312_accepted : GramData.Row.Accepts ⟨half0312, half0312Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0312_check : half0312.check = true := half0312_accepted.1
theorem half0312_source_check : SourceModel.check half0312Geometry HalfCapacityData.lines half0312Rows = true := half0312_accepted.2.1
theorem half0312_box_check : SourceModel.checkBox half0312Geometry half0312 = true := half0312_accepted.2.2.1
theorem half0312_geometry_check : SourceModel.checkGeometry half0312Geometry = true := half0312_accepted.2.2.2.1
theorem half0312_role_check : RoleBinding.checkInput PartitionData.boxes half0312 = true := half0312_accepted.2.2.2.2
theorem half0312_source_rows : half0312Rows = SourceModel.build half0312Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0312_source_check

private theorem half0313_accepted : GramData.Row.Accepts ⟨half0313, half0313Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0313_check : half0313.check = true := half0313_accepted.1
theorem half0313_source_check : SourceModel.check half0313Geometry HalfCapacityData.lines half0313Rows = true := half0313_accepted.2.1
theorem half0313_box_check : SourceModel.checkBox half0313Geometry half0313 = true := half0313_accepted.2.2.1
theorem half0313_geometry_check : SourceModel.checkGeometry half0313Geometry = true := half0313_accepted.2.2.2.1
theorem half0313_role_check : RoleBinding.checkInput PartitionData.boxes half0313 = true := half0313_accepted.2.2.2.2
theorem half0313_source_rows : half0313Rows = SourceModel.build half0313Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0313_source_check

private theorem half0314_accepted : GramData.Row.Accepts ⟨half0314, half0314Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0314_check : half0314.check = true := half0314_accepted.1
theorem half0314_source_check : SourceModel.check half0314Geometry HalfCapacityData.lines half0314Rows = true := half0314_accepted.2.1
theorem half0314_box_check : SourceModel.checkBox half0314Geometry half0314 = true := half0314_accepted.2.2.1
theorem half0314_geometry_check : SourceModel.checkGeometry half0314Geometry = true := half0314_accepted.2.2.2.1
theorem half0314_role_check : RoleBinding.checkInput PartitionData.boxes half0314 = true := half0314_accepted.2.2.2.2
theorem half0314_source_rows : half0314Rows = SourceModel.build half0314Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0314_source_check

private theorem half0315_accepted : GramData.Row.Accepts ⟨half0315, half0315Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0315_check : half0315.check = true := half0315_accepted.1
theorem half0315_source_check : SourceModel.check half0315Geometry HalfCapacityData.lines half0315Rows = true := half0315_accepted.2.1
theorem half0315_box_check : SourceModel.checkBox half0315Geometry half0315 = true := half0315_accepted.2.2.1
theorem half0315_geometry_check : SourceModel.checkGeometry half0315Geometry = true := half0315_accepted.2.2.2.1
theorem half0315_role_check : RoleBinding.checkInput PartitionData.boxes half0315 = true := half0315_accepted.2.2.2.2
theorem half0315_source_rows : half0315Rows = SourceModel.build half0315Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0315_source_check

private theorem half0316_accepted : GramData.Row.Accepts ⟨half0316, half0316Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0316_check : half0316.check = true := half0316_accepted.1
theorem half0316_source_check : SourceModel.check half0316Geometry HalfCapacityData.lines half0316Rows = true := half0316_accepted.2.1
theorem half0316_box_check : SourceModel.checkBox half0316Geometry half0316 = true := half0316_accepted.2.2.1
theorem half0316_geometry_check : SourceModel.checkGeometry half0316Geometry = true := half0316_accepted.2.2.2.1
theorem half0316_role_check : RoleBinding.checkInput PartitionData.boxes half0316 = true := half0316_accepted.2.2.2.2
theorem half0316_source_rows : half0316Rows = SourceModel.build half0316Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0316_source_check

private theorem half0317_accepted : GramData.Row.Accepts ⟨half0317, half0317Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0317_check : half0317.check = true := half0317_accepted.1
theorem half0317_source_check : SourceModel.check half0317Geometry HalfCapacityData.lines half0317Rows = true := half0317_accepted.2.1
theorem half0317_box_check : SourceModel.checkBox half0317Geometry half0317 = true := half0317_accepted.2.2.1
theorem half0317_geometry_check : SourceModel.checkGeometry half0317Geometry = true := half0317_accepted.2.2.2.1
theorem half0317_role_check : RoleBinding.checkInput PartitionData.boxes half0317 = true := half0317_accepted.2.2.2.2
theorem half0317_source_rows : half0317Rows = SourceModel.build half0317Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0317_source_check

private theorem half0318_accepted : GramData.Row.Accepts ⟨half0318, half0318Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0318_check : half0318.check = true := half0318_accepted.1
theorem half0318_source_check : SourceModel.check half0318Geometry HalfCapacityData.lines half0318Rows = true := half0318_accepted.2.1
theorem half0318_box_check : SourceModel.checkBox half0318Geometry half0318 = true := half0318_accepted.2.2.1
theorem half0318_geometry_check : SourceModel.checkGeometry half0318Geometry = true := half0318_accepted.2.2.2.1
theorem half0318_role_check : RoleBinding.checkInput PartitionData.boxes half0318 = true := half0318_accepted.2.2.2.2
theorem half0318_source_rows : half0318Rows = SourceModel.build half0318Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0318_source_check

private theorem half0319_accepted : GramData.Row.Accepts ⟨half0319, half0319Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0319_check : half0319.check = true := half0319_accepted.1
theorem half0319_source_check : SourceModel.check half0319Geometry HalfCapacityData.lines half0319Rows = true := half0319_accepted.2.1
theorem half0319_box_check : SourceModel.checkBox half0319Geometry half0319 = true := half0319_accepted.2.2.1
theorem half0319_geometry_check : SourceModel.checkGeometry half0319Geometry = true := half0319_accepted.2.2.2.1
theorem half0319_role_check : RoleBinding.checkInput PartitionData.boxes half0319 = true := half0319_accepted.2.2.2.2
theorem half0319_source_rows : half0319Rows = SourceModel.build half0319Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0319_source_check

private theorem half0320_accepted : GramData.Row.Accepts ⟨half0320, half0320Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0320_check : half0320.check = true := half0320_accepted.1
theorem half0320_source_check : SourceModel.check half0320Geometry HalfCapacityData.lines half0320Rows = true := half0320_accepted.2.1
theorem half0320_box_check : SourceModel.checkBox half0320Geometry half0320 = true := half0320_accepted.2.2.1
theorem half0320_geometry_check : SourceModel.checkGeometry half0320Geometry = true := half0320_accepted.2.2.2.1
theorem half0320_role_check : RoleBinding.checkInput PartitionData.boxes half0320 = true := half0320_accepted.2.2.2.2
theorem half0320_source_rows : half0320Rows = SourceModel.build half0320Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0320_source_check

private theorem half0321_accepted : GramData.Row.Accepts ⟨half0321, half0321Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0321_check : half0321.check = true := half0321_accepted.1
theorem half0321_source_check : SourceModel.check half0321Geometry HalfCapacityData.lines half0321Rows = true := half0321_accepted.2.1
theorem half0321_box_check : SourceModel.checkBox half0321Geometry half0321 = true := half0321_accepted.2.2.1
theorem half0321_geometry_check : SourceModel.checkGeometry half0321Geometry = true := half0321_accepted.2.2.2.1
theorem half0321_role_check : RoleBinding.checkInput PartitionData.boxes half0321 = true := half0321_accepted.2.2.2.2
theorem half0321_source_rows : half0321Rows = SourceModel.build half0321Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0321_source_check

private theorem half0322_accepted : GramData.Row.Accepts ⟨half0322, half0322Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0322_check : half0322.check = true := half0322_accepted.1
theorem half0322_source_check : SourceModel.check half0322Geometry HalfCapacityData.lines half0322Rows = true := half0322_accepted.2.1
theorem half0322_box_check : SourceModel.checkBox half0322Geometry half0322 = true := half0322_accepted.2.2.1
theorem half0322_geometry_check : SourceModel.checkGeometry half0322Geometry = true := half0322_accepted.2.2.2.1
theorem half0322_role_check : RoleBinding.checkInput PartitionData.boxes half0322 = true := half0322_accepted.2.2.2.2
theorem half0322_source_rows : half0322Rows = SourceModel.build half0322Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0322_source_check

private theorem half0323_accepted : GramData.Row.Accepts ⟨half0323, half0323Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0323_check : half0323.check = true := half0323_accepted.1
theorem half0323_source_check : SourceModel.check half0323Geometry HalfCapacityData.lines half0323Rows = true := half0323_accepted.2.1
theorem half0323_box_check : SourceModel.checkBox half0323Geometry half0323 = true := half0323_accepted.2.2.1
theorem half0323_geometry_check : SourceModel.checkGeometry half0323Geometry = true := half0323_accepted.2.2.2.1
theorem half0323_role_check : RoleBinding.checkInput PartitionData.boxes half0323 = true := half0323_accepted.2.2.2.2
theorem half0323_source_rows : half0323Rows = SourceModel.build half0323Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0323_source_check

private theorem half0324_accepted : GramData.Row.Accepts ⟨half0324, half0324Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0324_check : half0324.check = true := half0324_accepted.1
theorem half0324_source_check : SourceModel.check half0324Geometry HalfCapacityData.lines half0324Rows = true := half0324_accepted.2.1
theorem half0324_box_check : SourceModel.checkBox half0324Geometry half0324 = true := half0324_accepted.2.2.1
theorem half0324_geometry_check : SourceModel.checkGeometry half0324Geometry = true := half0324_accepted.2.2.2.1
theorem half0324_role_check : RoleBinding.checkInput PartitionData.boxes half0324 = true := half0324_accepted.2.2.2.2
theorem half0324_source_rows : half0324Rows = SourceModel.build half0324Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0324_source_check

private theorem half0325_accepted : GramData.Row.Accepts ⟨half0325, half0325Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0325_check : half0325.check = true := half0325_accepted.1
theorem half0325_source_check : SourceModel.check half0325Geometry HalfCapacityData.lines half0325Rows = true := half0325_accepted.2.1
theorem half0325_box_check : SourceModel.checkBox half0325Geometry half0325 = true := half0325_accepted.2.2.1
theorem half0325_geometry_check : SourceModel.checkGeometry half0325Geometry = true := half0325_accepted.2.2.2.1
theorem half0325_role_check : RoleBinding.checkInput PartitionData.boxes half0325 = true := half0325_accepted.2.2.2.2
theorem half0325_source_rows : half0325Rows = SourceModel.build half0325Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0325_source_check

private theorem half0326_accepted : GramData.Row.Accepts ⟨half0326, half0326Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0326_check : half0326.check = true := half0326_accepted.1
theorem half0326_source_check : SourceModel.check half0326Geometry HalfCapacityData.lines half0326Rows = true := half0326_accepted.2.1
theorem half0326_box_check : SourceModel.checkBox half0326Geometry half0326 = true := half0326_accepted.2.2.1
theorem half0326_geometry_check : SourceModel.checkGeometry half0326Geometry = true := half0326_accepted.2.2.2.1
theorem half0326_role_check : RoleBinding.checkInput PartitionData.boxes half0326 = true := half0326_accepted.2.2.2.2
theorem half0326_source_rows : half0326Rows = SourceModel.build half0326Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0326_source_check

private theorem half0327_accepted : GramData.Row.Accepts ⟨half0327, half0327Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0327_check : half0327.check = true := half0327_accepted.1
theorem half0327_source_check : SourceModel.check half0327Geometry HalfCapacityData.lines half0327Rows = true := half0327_accepted.2.1
theorem half0327_box_check : SourceModel.checkBox half0327Geometry half0327 = true := half0327_accepted.2.2.1
theorem half0327_geometry_check : SourceModel.checkGeometry half0327Geometry = true := half0327_accepted.2.2.2.1
theorem half0327_role_check : RoleBinding.checkInput PartitionData.boxes half0327 = true := half0327_accepted.2.2.2.2
theorem half0327_source_rows : half0327Rows = SourceModel.build half0327Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0327_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0312_check, half0313_check, half0314_check, half0315_check, half0316_check, half0317_check, half0318_check, half0319_check, half0320_check,
    half0321_check, half0322_check, half0323_check, half0324_check, half0325_check, half0326_check, half0327_check]

end DiskCovering.N19.Hexagon.GramData.Block018
