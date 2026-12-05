module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block006
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨5886, String.intercalate " " [
  "g e9 b4 3 5 15 2s 47 0 97 b4 b p 2m 1 1 gjdgxs 1 12jtvv 44ud8g 1 1 5yc1s 4 4p81n 1njchs 2 gjqtr 3b2ozk @9,3 7 1 0 4 8shp evu4g 1 50d4l 89oqgw 1 2e0sx \
@r,2 a48yd 0 1 cvopl @9,2 37wsd 22f6m8 b li6kj @10,2 2e2497 @f,1 4 @u,2 1 1 0 @3,8 gjdgxt g @c,a 0 1 2 0 1 3 0 1 4 0 1 6 0 1 c @9,3 19sq85 1 4x @x,1 1 \
gjdgm3 0 1 2h @c,3 2d1x9z 1 1 @f,2 1 @6,2 5 @i,2 @x,3 3 @19,5 @3,3 @1r,c @3,d gjdgxr f @i,f @19,4 5ighn9 1 4 @o,1 1 8 @c,3 1u5hvr 1 1y @9,2 1sd29b 0 1 \
er0eh5 0 1 v @l,2 m @c,2 a @l,3 @u,5 @10,3 2 @6,2 @2l,t 5 1 gjdgxn @u,4 9 0 1 1fw9xg 0 1 f3h6z6 @4r,6 @40,m 5m3ln evu4g -2cam05 @6p,1 -1at9l3 0 g85kj \
@72,1 pz8b9 @6,1 jgb7n 0 -3p4eb @72,1 k 9 -flr71 5r1tjs i -x85a9nn 1bxf68tc r 1m7a8h254pf 9if98v2qnls j 4d6lzamx 2gqbvjmus s -nkqny6ezkbv 1gttkq05gre9s t \
2hi6emosxr9glcolzq9 2s4rtsyhxxgwhnn9i0w 12 -7eso24vrcpt31i0 bogl3gpgt3bpcah 1k -2uwmpjudbdk6vg0 0 13 6or3g3upccecjpkva6xih4rnkyvshs \
4zco5xaqcf5h276wtbgckmx020ekrd5 1l 29qy7ad4vsp9tp1xtt9ibwrjsdq800 pmdqk6oc25xallk46s1snuffprsohb 23 -1zynxyqev8fl3jm62k03itmb3o8ar5s @6,1 1d \
-c5zlsg6mef7mano5wyfqseccbvzfdxaoyuq 1c1mw3d028st5m0lijhmy19d2laukwikzwq1 1m -8c29t5hzc37tpn3a6vmj4pjemlgadalnk00 0 24 \
1vsl5y1tql065f3ayuqezjxt5wnmgqqzqps 0 1n -29f3daca377nk5hl95mt7h4rezx1bsc5gm4o3k00 11vm491qobjkc2hqot5odqz53shkq6qd4qfvxjmen 1w \
-di4hohbsa78eblsrhrpy0xcdqeolo37wp1dxrmcd 0 25 -e4m5m8x42rqjwv9vwthkj48ej0eezdnvax5kalg6 0 1x -hd3vkzz6bunkk4ow4zdz07e0tf5e1foxumj07z87q54s8vfl85 \
eu1gazoc4dqqi0ekoyojl8risjz8k6m4jjr4s6wjtx9jhhce8c 26 1k3mzq5jhu2dz57pth093uzno8a48v4wlngk8o6qblik59ji80 \
18i4cwz10d587i17q2w1mrqakdnxpojudmn9eckpnhrsmgg16p 27 -eelvlurd22pudy98oaga1bk98ahj7d4hmva793h4nuwrg1vzmotmj37i0 \
k4bxca7ihgsz1c6bfzhpgvj4t20n9ng3e2o08ljfilelw2p9w181mqtvb 25n6kx @1r,1 vxyik11 5a8h4x9it43k @18,1 4pue8fr2wl9jt0qo @y,1 tcm0rhp7iu6fwexq83shas1hg6g2l8g \
@x,1 kljdu530bxc8n4ifby3pjsoa6hvo41qh7vy8 @q,1 m2l0ji6mfxtiaw4gf11yzxn31cdfcw2n5egnpur5s b4j388r93ab1viaxiq0eoxkn3ezff4ylentcl56evfy5m40ao9 \
1zy0xbz1epp5zeru3gurg1aplz7mnc5gz3a5zmvo9bwb4b9x9x8g @f,1 11kgnqitmbo4uf93e4h2prfjz4u4it9cv174stb343s0v7n27qmufcex4pz400 \
o73chveky15cos7f2e2qptmda74ip9pu2aobydln0nebgpi5xqda35jdsa31h2f 1j14k36u4ysrsrgylrc2n7cc7tl4w9wfn3rg3amayalsdtvf70d8j4wm52rzkgyr15ds e9 b4 0 1 -cq2p5n \
@2h,1 3ni417 0 24dfjl @2n,1 d5esx @ac,1 47 2s 0 1 -1obmif @6,1 7bzj29 @e,1 p9ef 15v1h cbd3r7 @4,1 5n29 3fgg 9 p 0 1 hld 7ps 2cjd 3fgg avgzy3 @c,1 -4sx8lh \
@1i,1 -5derup @u,1 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 yanqxw8ilmahq7 1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs 43fqeak31jmz133 2kqkyspm5s7chz4 \
v7gc7v6kn0i3kh @7,1 ez2p5p @e,1 47 2s 97 b4 @ce,4 e p @a,4 1n 2s 1o 1 3 @bn,2 1ksz753 0 @c5,3 @cn,3 3 l8hf 4rgu8 2 3c2lsf @cq,4 @ch,4 3cwydt @o,2 15grc3 \
0 1 4vimd @f,2 21qbl @cq,2 1vld5p @ch,2 3r6v8h @f,1 7 1x473z @6,1 4 3tgxab @l,2 1wp8p5 @6,2 @ck,b 4 1 gjdgxm 1 1 89oqgt 1 1 2d1x9y 1 k @6,2 89oqf4 0 1 j \
0 1 b @i,2 3 @c,2 3 @o,6 @13,6 @c,3 @95,j p 6 @x,2 gjdgwr @r,2 4 @19,9 @13,g y 21p9xw 3b2ozj 1 6av37z @a5,2 3 @1l,g l2czm5 @6j,1 -1n108p @3s,1 1heq9z 0 \
1956u1 @3t,1 5u9of evu4g 3ktla5 @8,1 -q47g3 0 o 9 @c,1 62ajqq0 i -gbiddj7t mghqgayo r bqaydf7nfbn 46f917xwclxc 19 2px1hb9snrzg955x5bti1syxvjhjc1 \
39m5ybb418pn049ym25yg5apw1rh2ww j 6plzn2oohrtwal 84oe32c1hn438w s r29w9uy1nwhfrv3yl aw2gpxcwx6wjt103k 1a -3js9ghsam7nyk3o1dwckrxxjfue72mrg5ot5r \
3jqcqmzam4ugcvkjkryiuv1dphg0jopm7ln28 t 4ueud35e9ykv4x3o64lad5hz exl0xlsbig1gexrlphqapvgi 12 -5fev03zly37nxn2yxayv4 4gis67y92yre9f660qan9 1b \
fw3y3y78xbkh8qc3ukduq4ynt1zxpzkbergw4pnohf7 nco4ga66xlmgmzf8zvdh1xulzoshpqlpi3lhxhgx4s0 1k -yok9h6rbonw30rumxszk @6,1 13 \
-9csqcc1mczvdya6nnpt077rcnbdz6w7ht5vk 16yk1raah95a88rzbwwb8lykzl6k7qzk42afd 1c 2zyuc162bp9m199ru1nkjw3bex7h1z8j2qyk25op5j2bxih3sqmropo \
51dxoh4vqwmtx1ntdv9250wjslrsx3gvcng42b8yt1cpycorc7tft4p 1l 2dga190h86oeizkcl94cfwyuw1axlz0mq328 @6,1 23 -sgm2wvvwl607htodgmxa66r44mrscv9b4e80 0 1d \
wn4ndm9um1b1gn2knskrd0ctczy93wn9fmw2t7bviekea9tnmd269j1i13ox941 2fub9cef4977u18vos3sd3eap7l1p8bsq4aa5erjz98cw7wxmmxa539ptlgwtckk 1m \
-sdch02mir7ahbe28udxkiqryvkb65o2euvkqcgpa8 33tintjigisrx9sfjjpqi8gk2z3864wjsi93yi55hp 24 -kyk1u9okigpfj8bri9172nso4x5gfgdhfsjadhpfk 0 1n \
du0jlq2h2k4dk5mk25v7f25aifn8xattsl3iftizf95a0gjl9w6zgdimhi5f4mu7lvnd7if3c3xjnin2r11yzgloa0q29s \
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
2e7w2t16b83j15weetttceesqst6w5gxv5ktavwar6bmnv9ho2d6wtd51oa43az1247chm2dnfsueji6c4ovwxxc8ya9b3r8qe68kovhuxlfzdxl4m7v8f5kw @9w,6 -7bzj29 0 ifoat @35,1 \
-3nzrj5 @6,1 @9w,6 -3ni417 @8,1 8ap7g7 0 6tma7h 0 @9w,a 2w9ym7 @3p,1 @9w,4 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw \
ol0jzmgefg3lg6x 16h844hkkwy5qnwg 7tfce90fjhqf5xf 6soc6h7m2e3sqv4 8yteys382copkef ws0qnhxv8lgsll8 qbqxfl @16,3 97 @9u,3 e9 b4 e p @8,2 @c,2 1n 0 19 2 \
cqq3x3 @8n,2 @m7,3 4ll4j @6,1 2 1ijnl7 @95,2 @8t,3 2s6fl @lp,1 6 @f,3 7s6dz @c,2 1680q7 0 1 dhxi7 @r,2 46vb7 @f,1 1 1dgcz 117lb4 1 lz9p9 @9t,2 g61dz \
@9n,2 2o3k9 ilsnk 1 2df7fp @md,d 3 1 gjdgxq 1 es6zwb 0 1 1r6h1b @c,3 89oqgv 1 @c,2 19 1 gjdgxo 1 1 5ighn8 1 7 44ud8f 1 44ud84 0 1 7 @c,3 89oqgu 1 @i,4 \
@16,4 13 @ig,6 1 @8k,2 4am81v @9,2 c8r8v8 0 @na,4 @ia,e 4om5ut @2n,1 -1gciv ntc74 1ahnm5 @4,1 1l0dcl @2n,1 6frkn @34,1 1a9nrd @4,1 1ire7 0 o 9 @c,1 \
bqnhpm i -5m3w45ql 78wa1l4w r 1qbbx3gx71kb 5e5wf2ozu134 19 3nft8suvei9ta1k794vg8j638qltax 1kxiltsocbmav8lyh2thz6stqa7ccn4 j czkzrxs8wcps9 8ujy3y7ymc95s s \
8kupc2v2pgbuoi75x 6l2ne59x6nb0e0pa8 1a -15bpiror8m7xio9lv8r99flo0r8siz8ur2it 1xigd4iuhlqvgl4qqpk7379ye8s85k6m4we8 t 24x8q7agkqqj3sdap42y0m3 \
p17uu6hd4mhq7u97m573r2s 12 -3wns9bxqgxe1mq9mvq4g ior7j41r7saxhe04iudp 1b zdfd8a80jf007kiqo6ec4e2dv4sp2wx5tf4w5o3bdr \
42sy0lx28rnkqusgcp68r5odq1xwsadbgy0tbnp2ktk 1k -6emm8kt45ggkhuc0r8jk @6,1 13 -2akih2app0yuvxmolz8a88hatdpbh676vm328 1ub3d1u1esfdb3bjyg78afoj8knrua3n1wvbd \
1c 4ou61yclxupqvdzn7tgr99angcqf1yo0dwno1cs0asijseg741gl7io 7ryvsandjxyjmgl0mplffjaffjvs82sgtte6wo2lritul1go48mc0op 1l \
e7onyi5zxffbvjx1dvtgn4242fzqaslmwydc @6,1 23 -14ccruy6t7y3gznvvr586in7ua6sn4pt4y70g 0 1d 13ypnf5vuc9au264x0tojmdphxq5e8cgg44m99vloetdy3ybbinh380xsd96ry4n \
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
zdlwwlwvmu1jz4gnjc0vv4y6tnkcn4fs17bxd0yojdbcfkjdz3hu2aoil5jw012zlbaku1wlh3uuxttp9kdaku3m0rteudyx7wev6ll8ntiaf5ss3l44xs 3 5 0 1 -blxw73 @m,1 -ddpsd9 @2t,1 \
-yzh3p @sw,1 -6ouw6n @4,1 97 @8z,3 -hwp8ub @6,1 -7t35x5 0 -240ivl 0 4ka2bf 0 9 p @8p,2 0 1 @8l,2 @8p,2 @8n,e 5ixb8si32329dot 3ec638lt171wdfk @8n,4 @8d,4 \
@ij,4 j 1e @8x,4 15 2s w 2 1um88t @8n,5 kz5y7 @14,1 2 se6j5 0 1 1pkx ilsnk 7 @c,3 1agst @v3,2 26avx @ia,2 1scm9 @o,2 3ka2t @8t,2 24o3x @2m,1 1 amhpp @6,1 \
b d52ib @f,2 1cekq3 @9k,2 domn @6,1 2 @8k,b s 1 gjdgxp 1 5 0 1 gjdgxf 0 @fv,6 17 @8z,3 2 @8t,2 89oqgq @7k,6 @c,1 l @xc,3 @8v,1 @1i,2 @l4,2 4bux3 tro8w \
-978lh @27,1 -4kgal @7g,1 17yy5 tro8w 7qvaj @1y,1 28oup @8,1 -3tu7 4ng5w k 9 @c,1 ysd3q i -1lezpt7t 2dw98qv4 r 2yp133mmhhn cs9g575oxds j 5b5n44mz \
1oigc72m8 s -1a1my6aer43j 1918s6v4bxwxs t xatb5bj5easv4x8fh1d 1883dsj9j62muae2931s 12 -w5exa4548x6xtz4 1nfa9muzsq86vuxz 1k -i1yxd0fkx04u39c 0 13 \
bi7dzs9x6f4ij2urc85ew53rsn8av40 1l9ebkszxwcisl9tgqdkb53uounc8f51d 1l 4kbejxmrr993odpymfm7kryxhbk1q5mo 0 23 -oag53cp9ic8ugffbtrdsqz1y7ge2iakg 0 1d \
-a9jngz77m0kh8eyvy8u0vb03diwhb70uonh1d 13ealefih9b2mnc9ehgthccrvf84cghg4ivsi8 1m -gz5s0dtbxr8d9xdsn883t8ehzso95qorot1c \
2gn5u5gwktxwwyil5lauc0sqpp99s139a6hj5 24 p2j85vq74rigqhpa0pse4zjvbgvqbr6l8g0 0 1n -1cozzikl2jih1giiufmq4em9xlqpxtpl8dpdcngwlc \
lfhh0j6zn7rmhxuy29njnwyyqvzgo9hftcgg9opz67 1w -7srpf4ps3ytloqowr7229pv4m9elqfpm9mp1rdee8w 0 25 -8cpgkifbzwx5qtagb38gb079qt13dh8p6lqlxslzq8 0 1x \
-7cbcfnvz4r66fwweujabipjoc2qg3e8codw5qb7wgt8f4d4zqro1 66574z8fw2jf79zrozmidufnaowlsog1hlmwuji5g015ocqd2qhg 26 \
dsfhvwhca4eelqmm3oq6syc3y8997cmh3wujjxlblcxnalhflkw b3uyg5tleiyykasdukxbhpzd4ufhmtloa2y1iz3veeghf1bgc4h 27 \
-8zh3arumvymicid2kcnvkbdnsvwf64l3xapgknr0arctubpypsua9s4xqm8 d0qmhs6wh1tj3e73qlc0amnh76ekaadvoc8cd5hznhpv27530n5lp119emr he6jv @1z,1 2g86op edsmnujwjk \
@18,1 ybikm739ggvcyjnk @14,1 bitb9tfdzfgry922gqolrti49xbwfv30g @u,1 1n6qfu80udz4yzt1fbwxa8c5xjz8zrvd54jk4g @q,1 \
i3jzsuoyaoq1s5i609hvp1kelwp60h65y5pmpfaufi8 xbkvchgs7kwvowd5jqryh5y3ejagwgt0u8u4kxbm77dg93yd0df 852hol7p5lg0y4929rwwd7hnejy9s1u2d9pj7xff3ynquf3xe69vk \
@f,1 nfvhc7attsqbxjtxe09agqexppw0yvbxg45pj9vpxnvylrxebtx3hiato5t01ds 170740aw4p67ablbt2ftmdjm89g09y6wsi7tsspt07dyaqc11skpmwhpicly0o4nkyz \
2qx9hl1g7fez8ociatdaep6cr73tcp68hb2w7yjrpdjt17kvr3r7ftmawmdkttbqfx0d8g0 @fv,4 -bjz5zj @2r,1 1buozn @2w,1 4ceyt evu4g @4,1 @ol,3 0 1 -wjton @y,1 9d99fv \
@e,1 2u3tij @e,1 76216z @c,1 @fv,a x5q6r @dw,1 -4d14id @g,1 -4mzgk7 @g,1 -2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 6sq0oubyy5hwy68 \
en84al3oa29jsx3 xzm3g7nuqrhkqv4 7jgdj74zvjf83or 48y9fiyhccfp3cw 4qb06mazm3kcuow @7,1 w5eehz @fv,5 @78,4 1n @125,5 v 1e 3a 1 l @4t,2 10yalpv @pf,4 1 3 \
@7b,2 @55,3 1wzolt @6,2 wzphw3 @7q,4 @pu,4 a01c7j @9,2 aw263 @78,2 rjivn @7e,2 5ozw1 @pu,2 17ksrn @g4,2 4ub5mf @9,1 7 dtv27l @r,3 @78,5 1f6kd7 @1f,2 \
ag2tj ntc74 1 1g6m5h @5z,1 @ga,c 2 h 5ighna 1 2r88t5 2r88tn 1 b gjdgxu 1 1 @6,2 2 89oqgx 1 1 @f,2 1 @6,3 @f4,9 @o,3 @o9,g @3,1i b cebloj gjdgxv 1 451v7s \
0 1 b 0 @at,4 @14e,c @14k,v @2x,1e gjdgwz @dk,2 @16z,y @3,v 7o590pl @8k,1 16d2r tro8w 4pvif3 @4,1 64lbvt 0 ghpekl 0 7n53op 0 -ii4t7 @8z,1 o 9 @c,1 \
fqstyfk i -vuk2zx17 17qg37n7k r 3fz0yu3sehs1 1g2rq1i82ll34 19 v66q4e5mb3kf2fuh7p5twvo4a8lqk5wnhr p8zwcvcar7ik3cucrv4e5l2auekwt1pjlds j bm9v2q4upii2bp \
j5f4jpxifkobvg s 6lcumyn9ur6fm4b672t 360mo4dlxstoadmufwg 1a -9p0jbgzxqbj9v4donaqkru4a81rvr2lvxyv31gmq9 b21631uit86r1r8me3okh8mzp21rnbxzex0jshla8 t \
lnmwlouw3n9rtm4qjgd4hffr7 2awbbfrj60fw58n2py4ub7eark 12 -1mhin75qgalwp4tl8us7k 1e4i10oaqxcew2ewjcwpt 1b n2qhxcm6a4zfu4iorcxdxb6cdbuhh5i9hdx3tg060woi9sl \
sxtfaxbl1l8zbrbi3b16oxto8jq644vzachyxr1aerrmvls 1k -aq80wenu6buhsca6d9sw @6,1 13 -jlgqk9st6ks62ntu19nzaz8bc6v69pj0ylcqv4 \
2g2d85j905d3uhmal3q54ywuys8jd4fd9brks7n 1c 18bf3xoa366wlnaf91qeht7hcv259is6z1cxk3oxdhgw97wsqngkk15jiqez0 \
1phjasbsz4zlcgg4delg4ct9shsv85mahmngqc84s7hio53ht913vzrrnytbn 1l 4n7dys0nxrux56xfeg31no7w7pseths6t8xwqo @6,1 23 -1qyb8l8bg7gxntq36x2ar81kjn22cmtll2o9x4w \
0 1d 7ubmwvqjubw8d0x68kb3troe0jlxe2nt29sgcg6ss233uur6d2izp7peoaxgdpq87diyott jzhj8pq1r2e5w9gsbeess76om30kqwa8pj9txdak0q9b54ah3b8b1btd5vrky9gvur5j0cg 1m \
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
lxfkxhh19hl59c2yv398ym6j04mx08gmq13doebga8ix74cgvsmojsuztp7grdqv509hzhap79ifvfagg5xwr5qf68s8q9gapi3y7i8qjvydwvg5yd128koljxupjh6pz4 @eq,6 -9d99fv 0 2coblt \
0 -2cbbcz @eq,7 -1buozn @bq,1 27tqqx 0 p6ekh @ci,1 @eq,a 3mp9wp @o,1 @eq,4 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b 3gdcl6p43u73cl30g \
a7k1bnn1map245fox h9uqxxhkj6zgqxf28 fkkez8wtjy1g9jd73 dthecqsgfcsdecc1s ldsbl5m67wowt1s4 @7,1 rhvly3 @ul,9 1n @8,3 @c,2 v 1e 1c 2 7i0tyb @uc,4 4 6eg2j \
@ky,2 l5ofl 0 @9,3 1 2xbcd @f,1 @ul,4 ej3sj @e2,2 h7sur @m4,2 gst7t @6,2 14q1il 0 1 dgio1 @x,2 dgii7 0 7 21yrz ntc74 4 2pjmv @ul,2 17crbx @14e,d 3 1hsq4w \
@8h,2 f1kqsq @6z,a 17 @tu,3 4 0 @bt,4 gjdgww @f,3 @u0,2 2 @f,2 @7t,b 12 @ux,4 @v3,3 2r88tm 1 6zl8yb @9,2 2dy1zn @vl,2 3 @vr,2 @mw,2 @i,5 @vl,7 @3,6 \
9k8qa5 @38,1 -4w4yn @2s,1 j9ilf @3x,1 x8jo9 @4,1 xl1td @8,1 5o7fb @3l,1 21l2z @4,1 o 9 12j16u byy6lp i -3ayv734h 3p0btd1s r lh8tj9moo2x 2qzk448qnke8 19 \
2zd2agzkrd8iepz6ga2mwsteyt3tfjhdv rn82k9kyhni138kyg8nirymse4v021mgw j 3h2afeiwiv0u3 3rqo9f7e2xmps",
  "s 1h3zipc2hejrhlj47 1eidhl6mt2mkvjuv4 1a -e5348668t7oy11x85w9b7wp8c411gb9cfulc2x s7nxielwpg60l7sdmo0gqz70333r10k03l3jsw t c4vsnmpw16nc5mpiqn8fti \
6u3e3uo266vs6p9poamy2gt 12 -jjisp3uomo370p6l8u8 42ystep4w06rrmn5gjdd 1b 1ayvt7zozzibi7m3g8dhayd2x674t8tzggtr9uqwhkd0j \
4d3e6iuz5rovgm3b1fyxopcodv56zc769t0attexesp28 1k -1e3908ismxe7ehl34ao0 @6,1 13 -5r2tk87v74qzjx6btr9g7zolrkr6qbhlroxs 6fmlddpu89lnm0vcg2mf7t6hc2sa7s2p2lcp \
1c 3qvt7bmrawrh6bcoqrpwg61c2nvn2evywfc8s90lxqiqgg77asdznh2hv0 4hpyuqryw4930tmafhgnfxkypcm84czn25g3vhqysif7rrxvhtz24kx2wp 1l \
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
18h43arfunh9r5drvgt6c532t28impnde8mpvsirs31r1ua4ruvtm4xtlizjsojl125icri1tp8ff3s7hj5hx0rbrksx42zoc7ehurfwd0isouo56ewtb47b944qo @uu,4 -l32a9t @m,1 -h3f1w3 \
0 -51rrn3 @2z,1 -49urh1 @m4,3 0 1 -1xkrwf @8w,1 -bd519j @e,1 -7zr0j @3d,1 1r3kyx @e,1 @uu,a @8w,e b7bmnsqafdwthd79b 6wqp6de87oe6p660w @8w,4 @8m,4 57 4g \
@uo,4 e9 b4 kx m8 b p 2o 1 @na,3 12omp3 @nm,5 @9,2 3 13qbrx 0 2 1nx7vx @92,4 @nj,4 8mj2d @o,2 dsdzt 0 1 2rapr 0 1 9ts5h 0 1 2imzh @nj,2 k53y5 @f,1 b \
15gjzp @95,2 2awfoz @13h,d e @1nc,2 @6z,a @1n6,6 5 @i,3 @1n3,2 @1mr,3 y @c,2 gjdgpp @6,2 2d 0 1 m 0 @1n3,j @hs,q 5 1 0 @1s6,d @2i,c 8 0 1 h 0 1 1j 0 1 \
5ighh4 @f,2 48 @9,3 @i,2 k @2l,k @2o,n 7 @bt,7 @c2,2 5 @9,2 5 @ce,2 fetl7h @6,2 k9xu7 @c,3 @ck,2 @188,4 @cq,6 @u,3 @ct,d @3,3 4tkhpv @6q,1 -14ciwl @6v,1 \
-1bkawz @4,1 z632z 0 alcg7 @6,1 7u925 0 -e40x ntc74 k 9 @c,1 e8z7ei i -1mj7ochz 275vl4k0 r ksnfd976et 3546mrhw7pc j twrc8ouz cck5f72qg s -t01pzdmcws1x \
10reag8h4k93i8 t azl8tlck2gykyou9hmpx flfwlx47r5p7f289a6ps 12 -14dgdsxq8b4nr98g 2matnyarurmyhwjj 1k -q9yp5o08iqui3ls 0 13 \
-1nyd5iw4a0snczlo07dkqw7iv59tbhts 4fw9r6lbck2m158kyt8tiqud9o78z7n1d 1l lheg0899okjyb4gk8hokmkyd2maykb9c 0 23 -1u7jiar872mykdr6qn1hwyljzhynm8i68 0 1d \
-12b8kirb25osvqvvos7gw21vdjo7iz3hm0p97p 4hqh9k6m3k5nqx5ocmzu8nz86mrgebyrk58ff5 1m -3ojbd5ovb3y7ekwjdmmlxupyhgbyxacxhxo8w \
n3s6ib8asldof0t6y54biuqvsys21pjd5w27b 24 -1dv5d4comvezvd3upx3362dckcquinz7168zk @6,1 1n -1jknwtnyzn3jq34t8kn9xknvy9szygvb8a9ongbhq8 \
u1ok2l3n9kcybo9a75owc9r1qfiv282xs78zmt2lel 1w -185f4h8915jm3qr1eibdkkbzk2m4pfupxpg8j02x9ud 3c6q8acel29ftap14smrld306xq3g8wbr4szyj8admc 25 \
-1asm9y4oga780jv71ph4u0o17t2w76u8x6tqfq7py3j 0 1x -1o219xm4xah0e9grsnuq14n3y7cjwhm7lc213usch876r4yqm293 \
1hyr703psrh60yril0s1qbvg4x8un6u4rb64dpwrgad39a0emqbe 26 vmyrfopaa7y2gp3ockidh2qmawtf7uvr385w2gq0tc9ifj3dnpc \
qzdli1uwdql0hdraie0v5xq2gmfblf2dnl26uydq56jmn07bd5p 27 -u5wmvh4g0k27kcslozz9bwrhymea6m1stk27vbq4tu42so8a2kvn8egn3x \
19jy5k39m9363v35ncxtwu1pqw92ertwcqggg29y7li4y16i26cs355v8uj 74hlp9 @1z,1 280qw96z d3bfmukk83k0 @18,1 vill247dhpj07qww @14,1 \
10kj8pvt4bg6d102hoj4accbq9azrwjif4 @r,1 21ge7461spazzc7sh5g6pbadvcc3my5g1gzcxz4 @q,1 ikpai6y2g6978kjhcmv04hwl0zjpmi9x2dav18xt0u8 @g,1 \
486qqek99dhgwyqww8u22ulsadzornknqh8opdfd8hfbg9ekglkw0 @f,1 2j415ot7l7r74n0x87ymp3igbmsvm64v4nqoe8p9u4kgpmj0ci7znz9k06464g0 \
456rttc12hevg2rctkur1doktypo1tu6ial7haap4q8932jwvcuyvxp4y9igns3mv5 9m3k7tvan0czytbbwqcltva802q6krxv3ae5oob42pr5072ritep4wvjd12s2elw2646io 57 4g 0 1 \
-78iruj @2h,1 2iokbx 0 2feesd @q,1 @4,2 @ls,4 -bjz5zh @8,1 8c9wm3 0 34w7 8kn4 4p54zx @i,1 qzd jr4 @cg,2 0 1 @co,2 c5i9 dpts 660a95 @i,1 -ik8jy7 0 -di684d \
0 @1px,8 7kf5tabf50f710b 55h5xlf8bkeozy8 @1px,2 dbgv1p @u,1 @ca,4 @ck,4 e p @a,4 1n 2s t 2 1c9v03f @17e,5 1eicj7 @16h,2 8fgny5 0 @cq,4 lzoh @9,1 @lg,4 \
1ejkpj @l,2 11wnzj 0 1 fcgqf 0 1 3h709 @1fy,2 vdjl9 @cb,2 69wsd @nu,1 7 22dxo9 @ce,2 sq00f @dn,2 bgtkz @9,1 @ck,c 7 @ck,3 1rrqfb 0 1 erlqie @c,4 14 @i,3 \
@lu,1 @9,4 15 6fsees 0 1 a3l2iz 0 200giad @1b,1 -bz7qn @1a,1 iy26v @jp,1 1wpt23 @6,1 l1o3n @4,1 1uyg5v @4,1 -1anib @4,1 o 9 iy26v u2xsxm i -211l5s643 \
2kuejyukg r 8ry141a4ztb 2rhys6tdjf28 19 cezdq8f9g59i3i9e5rvtmkwtd0di29 k9ct7ukejq551vzdho2pqsl8mm5gmbk j 21vwfmgcm3kmj9 1w0jkt9mazhaow s \
32f2qpqbn0gqz48irt 1em8zn8gulgjctnpj4 1a -91j6q5x64z1at4chfq3s6vbpoki6mvkf8orr euaxxejzmw9bw41owrwn0fcu2uhrmjt04934 t iaym6avsia4iykulr4kqc4x1 \
21rdtf0gr82zwez9g2ed3jeww 12 -74v8bn4vozyegq5qprls 8n5x8yy1vg3f8ww89tlx 1b w3r932qu7ftdbjwq03clqhgnmmtjgf18025tef1e6r \
1f80vw4cz9yzbr2je5hio0rlbw0u36aokiya3r2bo54 1k -32itjc0kx7ggxk6qi19ts abo2ppqo8k837nahvqd6f 13 -6laxrq1fo4t34yzbhl0098knbjqm41fy6g2eww \
fk1renylxhjifde4p0jqouaq2ux65wsablgesj 1c 17fj87w5yvezvshbf58mlw4ghtnuttvg30ymk2rpnx2zqh97bhivef5c0 \
1tont4yzqwltrxbl66ltsvz360u1qgqkig1fhwdr0ehpryyxzl1stokdv 1l 1innzz6uv86z80edel58ptimzmfk5yiz1vq8e8 @6,1 23 -b6982ugeyzm864p9b4no6pnaynwg68jox42xvk 0 1d \
2ee8gxs45w2ng57c9v8ksqup1bcls176kuxjd7ativvhidfq5s2rslxdu9x9pctekf 6phcbeynk1vw9j5zl34iixez75841dg5xz8yf2s1gvdye2d4airlpqc0ohhuivddag 1m \
-72vuxjukdlzx8hwn6a17v1at1vs0v0lwkngu4xz5xj4 uqmsuvg3hkr6oeicp6nsa4uqy7ykarcy6jwn6iez7dt 24 -7lthrtva769r9nfysyq8edhycz63a9acsq1sevyisqo 0 1n \
5he56zwdy5hf34pu9n2zaphebu753hque44gimtqqt78t40qzaotmfvlxhik7ic5e2lga28si8zd2zvx9qhm5b3oitir12ww \
jvpmc2tmqh5w87ymfnrtj8bkxzdrwbw0p32qfmodzd54hlz7xdx3zlaeo0oe8a5uschkky8f1z6czt917i1zhnj2zxve2pv5 1w \
-b6759pvi6gydgws4hw0ruw8c0907x8b47b6ij16a4svwz3oil8aj85dedy3gh69f6dxkx1uwojyl3lm1x98yi8t1v7lv2m80 0 25 \
-3kcs23334sapjsu4ogi8hwbaw4o4ti5quml46czwm7ctzhm2yvdo0n5zd8bv11kl0cucvq3bluxit57lxk5x83piykef4 0 1x \
-2axrv7shq5f2s59xaz75wmm252cq70wtdndf1fgicxka9g7e2r35hml0e3wxyywwuzoslwk7x9d9nnwgtq5stw1wf377zjqfruixyuk9 \
2sv8ui2wqkp7ulany5utcxyptmzuc7asrkld30mhvrjazee49wtbhimv4mr914n3p841bxubtmw3u1zqdpk62hj6dv7ygiowjl6w9flz 26 \
1xv1fuhtq60qpfh6jbmgtsxqrc7816m7zd7sz084qpd9e6qy9qlek180xt3wyx3vfq8ogux8trng4sf7cioqgb2aiwuby0zfjsambk00 0 27 \
-shp6lpyj14139ed0hcbcgf1vl5hpgh528cbuljwq2j4xzbwbsuxdg3yixqnco4p2kcyto9qcrpg19zcjbm61n92mx9winpu5kw2g5mjn3veo00 \
1dbkrm35mh6kkw4t7orghef26p7ovq985yua3seq02aznsysymaz30nbbcu1goqbh90e6v95hpns2vna39s3pojj3fuqzd4s7o6vyo8361lgjj1 f1gwgt @23,1 326n2r93qfpv rmzntw5re6m8 \
@18,1 1c7vf0q90lw2e7ocvht2ps @11,1 2o393eh0rn9uabpq73rohn434js316h7zlbf0n4 @u,1 4adb79xfemaa1aidd8sj4ukgtxx1raxq25rhrd3dpuyo @q,1 \
3bjjxusy38bwc9gqxyz98lif50j8vw5vgo6nck45jkdfum131ccej2s2a6ku654u5dqwlu2642s94f00mwrmfgandoc7d6g3k @j,1 \
471n3rkvbfvj1curmz0weo91bwqwpg02qxaw1yfrwsu8q08s9rjeap4rkmn0oh3zsdobliqys61b6s13g3yqkt3t45mm9327llbl5yl17k00 @f,1 \
3jq30mbk4hltwqfzy1fzs7n360cgg50c1j56n5k8549m79u5h4pzsbhx7vhzl29u40xsj5rr1fl8sdr3lwr8infp8oj2410gcnlfbffkdw3q5uz45c0 \
eb2hpb9qqlvljrv7dna68nolxyltifnf3ekt7zz0f8sr7k9yt2af1jpszqh1im8y7vtgmie6tejx1x6nkx5zgml6g177tl1x6kj64lhz7j0sfhadthk5 \
11h002olgd8ruxijnpd04ev07c3g74spxktzejl9q6gn618ss46aabzdwowjcygclbk8aym0dfs822ofejpp5igpg0gahfmu5q8loqre1wu99g50cejdos340 @7b,6 -8c9wm3 @2t,1 lpkv9 @4,1 \
-232h5j @7b,7 -2iokbx @a,1 2ewbc5 0 reu7 4ng5w @7b,a 3178tf @7b,5 @1ep,8 husuay3jig9pb1f gzoug7115z9hv5s @1ep,2 nmct25 @i,1 @71,4 97 b4 57 4g e p @8,2 \
@sx,4 1l 2 bkg29t @sr,5 8c96v @7b,2 4kjx6f @7b,5 11nru9 @7b,5 9vlr 7fx28 1 vf3t1 @o,2 emjvl @7h,2 83xd1 @sx,2 tgjnp @6,2 tgjtl 0 7 agz53 @5y,1 4 b40cv \
@k1,2 2gvxt1 @1nc,f @ri,5 1p02uh @ri,2 24gby5 @rc,3 @6,2 @rc,e 12 @1n0,6 7 0 1 bs4ros 0 1 4r8p7z 0 @tf,4 @25g,6 @fg,e x @1gp,3 @9,3 @r,3 j 0 1 gjdgvv 0 1 \
p 0 @1o6,4 @13n,6 @16,e kuj6x9 @3h,1 -ulqov 0 36mx57 0 irkh 4ng5w 735a7 @b0,1 1po2e5 @a,1 v2e9 @12e,3 @c,1 1amujka i -2ixq9v2z 2vmrvh28 r 2adbavxcqjnl \
apmji5015mgw 19 hxf20za3j9m365cl6452nvod0cq69 e4tbmdfxkmadltszy7648kby8bo4v4 j ddndd1ourdund 8p0vy6c85mnxs s oyd4uttini2dna65v g6e9iubvetuuzqyrk 1a \
-lf63r1gaxr25d4xvd9jkgdmn5m0p7oye8y3 16ovvuod07qxiqmjm4ck0qgxsk19ghfr2k4w t 197an58cmwm6p69gjze3ubhj 8i0wlrzgjjfp5ed1oc11x7cw 12 -3sy2pxufzab1gtyi3nk \
aa3043yti79g2sjmd81 1b 3kw4fl3qrs2h8eu7cxhszxzep8h8aiwgd76tney1l a3ems3hlyb9i3yas4nijitd53bbnd1x05kbtugz41 1k -3df5rngch152zdibbwg @6,1 13 \
-1n8qdckn3d42a4eqxxr4jttd60iebwlowlc0 1ffm0usko8cfjv2grpntqhql98a6sts8def7 1c hgiwsn4pzojz0w3wo8pngawfkh11n1t8x0ed2e5xq7hkc4fjbjctmo \
u5tr3vazbfowln9jt5n5gqi8n4920qhh32xvvhhvaxe346q58kc9un 1l w7x16ish4m0p99gl8dj6dtbvco0wo2odips 4aau2kdq0p1anl7eb4zh7h7rroukehcp479l 23 \
-w3973agkjt70obdacan38bf9ffn1n7790xs @9,1 1d 1a1rlhw6ud0s80itc255h74tmzgxho9lg5hxjip73znhpvg355w2x1a12x16ndu \
2p7qn4allrfcwvgb51m0gepomn2i3z2b20bmuulx5un1xyaj0su5oas8n614m2t 1m -hy4028ou24t54gdifh992ybogkqb3uhafuv5bhts 2r01hyf9qrpzyh088cu9kv39sohmxqyb62ykm4bat 24 \
-19n0th8l19ia4krv60tu9857fqihigkpgd8hjb400 0 1n 3p2o0f03dfmxzcqhex1ucsyvflz9tcb13tb3pr8evqfeuh4an8zvzri5qb9j9qh4b1olcbji0qdfmhz5wzck5619yk8w0 \
a8w7pkelhicom58vsaewi5yjjonia0chkk82x97fqgahwbewh1kljmlbdwixz904nypntbn61tyoghsiye440ml494guz 1w \
-6jyxp3433kmx29jmp0uyw9tuwjubh3mlwn00c17orbky3t4ff3s5o0i7aarcqxu6agnhdi80cmm29gp3q0xgg6dzcnx8g 0 25 \
-2wwef2rsuzo2dbfs9h3s4exqomo9fydz0mb00q64wqemmlsz3t88ucf2pf9qf8hyx0zcwzktecdyqwtbpd8f3q93i8 0 1x \
-gcufcnotyk1ht2d5wmb2iivdy1qwio5yrxw64lphbxjl1mw3jx9ipj5iwazcupavnzx2zw3en5n2m612wux8fikw9yedfoj5hboc \
jx28brt7f76eul616s26qcxcdctl1ojipdd8r46r00k1z8pqgjcx1s4r441bt9rbg62dw764weatpa13d656q5edx2k6qa5zafrh 26 \
f3dm3etuugte0iu6b8aja92lexk7861j0v1mi0hw96tb2pdhnno6f08fje7rcy0af8ajaa0zcrvas47ftx5bimf4iicd1ceqh3wg 0 27 \
-glykxeajwnp6xkhso6kq4v74815jjpzenv57ynmea3y21riynl3gjy3sg7c4p0me79ytkxgdixh93xrn7t9tcp0x30hp4jon6dlx6znrbwg \
shxbfht2d2028r28hc4u8esillsb1t76eaapxdxmls857wnklh13n29tz6ult7fakny6nzww5yv8yxotths58g8jh8o0z5yg43rm5x6wmff nbf9s5 @25,1 3wuzz6gavbzz 16ui60k04mhvk @18,1 \
vyeud7ws9qj6jy5k7i8 @11,1 1lep53usn0xxzgvd6dukwmraz2twza0p563gg @u,1 nmm9uad3lk0fixgq640nx9rg7wunr7hciryxdx98g @q,1 \
2o90v8619wpunaogpr0t48mgzh7zn8077yc1ox54eky8z7zf34st1wfumumdoy9klctqh6mbj449720qt0nyse2p5xe0ow @j,1 \
py8a3aj6uweavxkm2emgsqmxbyf9s61ny9ija7hjiaatkfppx8imqhnyw2tjw02lmu6i1owwoxk4gm79fstt4bpo4ee364munay8k8hs @f,1 \
23ny7ocntq71d0whftpytok0apqhddwdn5jk0mia9bv54u5lgsogqx3jqx2sp3bnrvtdqijwif2mxz2hz002l0o6ihhf8wk9y9dbl8h9ninx2g3k \
h9jriy3mun51vvfihxewss7pn2ct9hqhvrs9ecmdln9xmwxyhwxu4h9z25di1acw80klum4qvsf5srhwww2lgkfhiwuam5y5ipquydbxq1nlt3hmez \
17aweme5m3u8tr6cjpiyepwhsig4796quk0901g33g0j7f2q9jcxqttymcsixjgirh0as7v4042nuy7qg6pxhpuyawxsc6fxfls9ykdfel7bsei90keifpc @t6,4 -2gqrex @6l,1 -29tt1x @6z,1 \
-1651ux @6s,1 -5okimt @s,1 kx m8 0 1 -85rd2b @31,1 -pm5yl @37,1 -dk8hn @a,1 blgc9 @g,1 @9l,2 @9p,2 0 1 @9l,2 @9p,2 @9n,e akgp3393tgsle5 89kudpspv4i8ow \
@9n,4 @9d,4 5v 5k @6,2 h 14 57 4g @8,2 b p 2q 1 @ti,3 volfl @9q,4 @1h1,3 2 5xt9n @1q,1 2 94tn1 @1gp,2 @ti,6 u0h1 @9,2 ihi3v @r,2 eqdn @9b,2 226tt @9q,2 \
h0761 @9,2 491u9 @2v,1 b 276o4f @6,2 jsorf @9t,2 @9n,b b @7q,6 @qx,6 3 0 @1dy,4 c 0 1 1g 0 1 2cgmi0 0 1 e6wubf 0 1 14 @9b,5 6 @8n,5 @1by,z a @2li,2 \
@2j0,d @1c,6 @2f,6 9 @ab,5 1m 0 1 4h5jb 4h5jh 1 1i 1i4hwj 1 19 @2l9,2 f 0 @tx,4 @2l,f @2o,q 8 @tf,9 @21h,3 @ee,3 @t9,3 13shoz @6,2 9wmip7 @l,2 b @f,2 5 \
@u0,5 @o,4 @tl,m @3,3 ws3c9 @82,1 -1w8qwz @71,1 -27lptn 0 dy5v 5yc1s k0hs9 @6,1 7i6jl @a,1 -1v5t 4rgu8 k 9 @c,1 81hplu i -17hof5dv 2hcksilc r 7mv3bs96fzb \
darls5qz85c j 1thf68ivj ewdnjw2sw s -bxwbxy5dobdn 27u48538atla8 t rop9yoizpajeba8ativ 1a919vwv5zwg6aiye5bk 12 -2k196iqv4uhcgcg0 8mqhan739ci63xvz 1k \
-2d0dgkp7a29wo9a8 0 13 -hvqout9holmfdva74u2j4hpgikh91c 9hstehaqmlrf0v2zyz3cqtvk6u237sh 1l 1tb8bzah7dk1o41876iq0qk294yty4g 0 23 \
-3ulmamz6ztfxzr3ne7zrdtvqjpauk8w 0 1d -275l1pp01lw2m8pl8s953n638salan51cm6q 9twhc7du4sup3g54jt965d4kd0uex34iqxw1 1m -1ahl3d7rat55q0yzd3q83pdirn92p9l48ytc \
0 24 -bnx943attsdjeqqy5p3cha0ozjaumynolxc 0 1n -arkno0meudxmbck0ins8rr0f9a5dzv61p41yw6tc 7gf1i2fwgj9g5a3n4c7x5da35bcp9jdfcc1vb8in7 1w \
-2tangb5qd4xn927i3y35rh138k2xrjeafbbhfzc11 0 25 -2y71y3mc8eanjkxunn0uymb0gztm0ky02psgzvslo 0 1x -6bc2dgedf0azn2tb0gzdnj4day259prrwwnmse9iruemmfhobhw \
612p4dt6nhqfws32d3hporfsvo0zg2qri3xsgykhuxk8jbc7c2x 26 6nzwhdiws2nt19bsyyrj7f1phmxrugnigm0v635arnjr3jomcxs 0 27 \
-2kinrgp2lmma847uz2c0aosm34sxk5tum7oxrt0akldebouutwbk73nun8 44vj3ukag3o9cchslu7reeim5xlo9goc959fthghwgjyiyf2wsfc17mwz7 40qusx @1v,1 1c9va2iz 7dzc3n6zkiyo \
@18,1 241vp2sv6l00tdczk @14,1 2plxl18dlh8wi5g9kgejfqrc2vkx8f7k @x,1 4d0r66ggjt3ytbes9wjjyhwimvjeh8q4afpq8 @q,1 4ikw9th6xznfaivrywuy3n6scpu3zpnrvtnr9fm5ts \
@j,1 sbnmovljtsqkb9pl7cfgz1p0h5yb52n7rqp75dsb3tzjk4z3d0jk @f,1 95uhct3p3wsqf74zwkl7izz6qzgjy3knvalixq5z5ix7yski36agqklo040feo \
4kdj2f0lwp7ncb6hj9py486f1yrwjtgdi83ezz1o3ugnifdqmeovrz003s7cu4ji9 ah12f74ngkft9wfyxabfkgdrqvue7rtyy2so8irmy7kvezzwmvddps5ijqazeu4i6twjk 5v 5k 0 1 -g80e8h \
@m,1 2v5bhl @2h,1 m1yhj @4,2 0 @mp,4 -1dxjet @ai,1 3ykvxx @c,1 xeduh @a1,1 8d63bp @e,1 ycp uv4 @cm,2 0 1 @cu,2 @8,2 476ukl @c,1 -iyk9fr 0 -1tui69 @ay,1 \
-10i6kj4o9kx 2dqj8tkhzlt 25ks2v876kg 0 7l4u2dzj9m2sep2j 9uheqzv689icy54w mrei75ylsu8d837l 1d8f1qzbv5bjsqpog 1kskewwa84klc5m09 13dxmzzgox21fskjk \
p3tpqgc79dak1jw7 ucjc9jy52gb5msa4 ovecun @i,1 @cg,4 @cq,4 e p @a,4 n 14 11 2 3fx2jl @cb,4 4 4tezh @2vw,2 8t616r @tx,4 1 9is4t @md,5 1kkd qsi8 1 16i0pt \
@f,2 7eecr @de,2 1c735j @6,2 19qi39 0 1 5pti1 @1y,1 7 1igwmj @m7,2 2t5wvf 0 1 2t4olv 0 @cq,c 6 2 @cq,2 u7xzu 0 1 fp5ixo @98,5 @i,5 14 2 0 @2ic,2 0 1 s \
@9h,a 12 @21q,3 fmnuy5 0 1 wplzh @c,3 @2ap,4 19dtoaf @1z,1 -2xz2r @2y,1 vkgld @ez,1 6tmsh @4,1 29w639 @8,1 1n5mwp 0 -20zf9 0 o 9 vkgld j9zu2c i -1kp7qwkx \
1zecq0n4 r 2gdg43tvoyir erd0xai9o3cw 19 32vo4yyzzker3eftlkg6ep1pki7yfh 4bsudl6ldqmbf1ohssenc77dwqqbzsw j 6ecsqx7qju8k3 4i2y1a6bvnzzk s 1xspbp3tix2c6o1emf \
xi8p4w6wrd3b29b0g 1a -4g8hh4k0v9gyzbbwo0kgjwz991xmyo82o3l3 9toltknxzv0n4delznzga0x31e07ou18jx8g t 2mwkz3ppcexbnv75u0b6hdbv cmh9z8hjivdw8ar67itvasyo 12 \
-cn6zmlh2uk5a0sf854w kctfplyzd8qb7xvtw17 1b 1zup7j8xmo03z26h7tvdvtnfgpkno9gmsphd9jywv4j 3p9b4jx7hj2prz9nbzj1wqsnv704z845rom92o1ppao 1k \
-1n23mrb5sl5mdqapskcg 537cxehqub6kszgyh0ar 13 -19610vakz0r9tony6m3c8j61n1e1e66oddz4 1y58r3ug765a9r54kn5uf9mlfo5g5u6tc0s9 1c \
5i9khh7haf7jf91n9uz589wl9cslmtegz1y8gziemk43y5kmdtecgg 8866myaqgofxlslt66yymtmfvqmme1wm9twr4i6ngosdmkwykheig9 1l slfgat955zfe3nq7r1a07tgy56a4xn5zbwg \
5ufq9bjclifut9fdpxhj9svsb0gchikg02cr 23 -1fas5jwat8ipfcz2griatwg8k20k4banhh4w @9,1 1d 4ezme7ienuflbr2k24z22t09qlfikellkvhm3j6wx55my8jv1j8wuo9uqbf95h6n \
bkrem1j54juyd64fw0qmzw3k69uwdnxidimelepbprliqdvi0m15e1vvydh5anj4 1m -1ogf3gpygkxmbab46tbsew41d8j3gw1wyr4b0f5ls 7yhdbwl95ciwl80qxkrnuta5t9wwbxxwr2j96eo83 \
24",
  "-typm8y0c8r736opb3qhipcq299j87h0trxcic64g 2nhsfyv31s6av2o8z6x7y9rdxrayrzbax0uf24w2p 1n \
564e8lubiunzqztb0se35rq3ihi17xg7xuc2w4j76e1nkpyxbbn9d4qapvckencwgs3kgd5lxp9wwjx57qnhp2lh975ds \
gu4l6i910s9w3uyd076hga2ns091fnxj4fxw2tqofe2gbjqhwoki0zg9trzm1uhf9wbymjqvdn7znxw6y8olah4owhett 1w \
-u29dep9s3gqp3ci0vu1wyk9536qdrnw1xffpjfh618n874o7vkssl211qwr9dhc3rqb47u8lmbn3grwrqx2qkil9b7dog \
1eidrjir32ctobkv30ljgcu7zc0r4azsldbto8h81a67cyn7hq1pi2ycthbyu5jg9tozvvn8m4xnyztokuq1rvfe2pg8hf 25 \
-cdgqn19fcjv2zehz4iz41kk3i40oeer1pe0nw65uplcifi9usaahfenkijs2ughq9onnpri9txmk33qxxhalf63xts 0 1x \
-kr7kphjzmnfudtye41gzbpxlcn60m57q2hx0z9clc9kr43yz9ji1uyqtpemd67vql5ghetg7e8kc1li9nw0d75jera8nwclnbs7ri \
oqa29qfh5s8yqrg5coddgve4mmscb4sj2x3118rv22513wkfhuf8o1gzpn7cd4xw6rov4qwvn8z5kvqawreg8ykjsjjnyg9o54xaj 26 \
ipn6081wmie0cxlewz90i8g2k5htany7b0nq1yplywnjc67c1h0o8mlx5fgm460xtk6rxhlkyjm9l0zh09lw9dgfd3db3vc2n5beo 0 27 \
-3hlqz1qiodymvvdp4yf6jszo972xcm0zszxkxjhkzck6jwto9sivkzu95tze27m2hkbjim8w0ucp0q0s6u7c3ax65q2uujrbitsa272j3czy8 \
5yff4mj90cn8czou82sy2deqnls7agf88ortyn18t05qksrtcp3045u0fs45yp1sry4vpjedv8dnqnv0dkgudhj5uuh4peotbyir43aovtcuj 4thyil @29,1 20xq46dncg77 hpmtwr0blpmo \
@18,1 mzbqrr2f28397tjjwr28 @y,1 hrfi3aijrxtzqst8bjb58kt2ubprpsd9ux34 @r,1 g41ga5swjr55a8np7sk5v3rkoqrzfjilb9jd2fr40 @n,1 \
abd4c6ocgo4sriuqcbszfx01cctblpwl5fmsl7x73183gtre266jhv4ad6hj4qxd7tzdhxa80myu9kljkjz3b67xzgf18g @j,1 \
vz9nef7zy9mejfixyoq64fjltrutih23y5wc2moaq0ytfr5s6z3uehcveawe1venk5jene63pk6vwholqrjm79h82z2eazbhly3oc6m80 @f,1 \
fnns24hbfr74ighqu6tldrews8js68xxq0u67ncst41398u28dn002yjzmtm20q1xeekqtmtm5zecdyu49jduep55dd8j8v7qmfdjsvv5rzujxedc \
4fxt64jkdnclm86t78jv57i4hbz44n27bjr9s76n66hn7ogyv8hnhzrl6v88p3llxhmf21qdtgge6ri5wx65v7uleylsh7n5lcq60nzkyhrqqdymxxrd \
bba4tmj01ndm07vnr1wi8zqfl7ktkv5wtvlfimojcfpdg6i17wsyc3smf18lwn9rutr8syyl6u2mtjpnxvm0lbit0jliq4fnzgkm4alykkjz3f90tdjowf7k @7z,6 -3ykvxx @5e,1 -1bt4r @q,1 \
@4,1 @6t,3 @7z,4 -2v5bhl @c,1 jnhwz @3d,1 b36dn 0 @7z,a 8kofz @5x,1 @7z,1 @q,1 @7z,2 @kp,8 3nt7wzm9a4l30n7 @291,3 2rol07 @e,1 @7p,4 kx m8 @4,2 e p @4,2 \
@c,2 n 14 27 1 @kp,3 ozomgb 0 @82,4 y928v @kp,2 1qzqvh @1eg,5 adwh 9awbs @82,3 @o,3 3 pjqgb 0 1 1cvi6t 0 1 74nad @85,2 166701 @10,2 3jjqb @92,2 1f0ph \
ntc74 7 8ze9r @21e,2 2k2u3f @c,2 2k2wmv @85,d @ui,7 @1lr,3 1lv3x1 @9,2 4z64br @6,2 4 @197,3 @uo,3 @19d,p @3,6 t @md,3 2 0 @iy,4 o 0 1 gjdgtw 0 1 1t 0 1 e \
@f,5 @ly,z q @2kl,6 1 1dm4et 1 g0s1vn @9,2 9api5 @1cj,5 @19,7 @j1,s @3,3 sopbrl @58,1 -c06pz @5p,1 3ztg9 evu4g 1v53it @6,1 1vp3x5 0 1htatl 0 8o3x 0 o 9 \
27wd1 v8s5v i -usmzc1y7 12kmbohs0 r jjsk7sql7uh 2e4b21k2obuo 19 cqiaa8enn6g0cpm6dgxp5fikq3cq9 dgtnnvimttikko2oprg0sjbcyv083k j kv383qi2d0q7 ddcio1hxlvpc \
s 3t9sno7cey70f697 22mpfhb85cba84u8 1a -64vpat0ld60pgdij6643bfsvvi9t08c6ir e069urvce46n4ku32r79oviqctfl37n9q8 t 3iszfklfmfev67i44izuhws3 \
kyht5srvh6w5b6zxp1ed41gk 12 -1fqhfjgpj1fukvrsepds0 34n8iiir1wnti6d0jz8f1 1b 4f2sc9s3mxbmmbrufz3gvoe7tj32dgt4vt8ca6xp4b9 \
9tymsszuh6gbhd9ljo5pf4qgz2l4rpzwp2yjwwirekw 1k -11cnaacu9x9qvvfpfif40 @6,1 13 -2c2ias5bseo75fcpag870yp835lcmfkndf85c \
2pnbcz0hiiwiho5q5md6w3kq638gspc6s1vz5 1c 7jc05opuxls4b2r9q01azr2k2nuegj0n9uvld23o24sdgxzvg3fdai0 bgaiazuiatd096q50c0ckyp9988duk9kebzx7he64tt0frtmtxviglt \
1l g9tz48eli25yelvglpse6wx4mfc56sinl2ps @6,1 23 -5t516475a3ve52sga07jqzaxir2n2cwc0txq8 84xy2x1gjkpjh0h6gv3koaq6i9pee40kc5nxf 1d \
7rlfvpw5cw39ghc57mwcbnmtxrkuc6sjonahp1idu7nterb6xv4a7bff4yuedc5d it0k7cz1gec8f9wknzgi51m5cne4wp2n2a6twqgzuj7h8v08xps6k7hztms9pssg 1m \
-77um1v035xfadtb7m1v520v2p089yyc02egnhs00 11ag42fwmh6r8h1t839pz0mtx12l74ul2tpcetemn 24 -54wbw9254ptkebf7qwu8017d1yibvjzedvwvleayo \
dgrtgvqs47fu25njx6idn88sxdxnkr1m0q5hcma6b 1n eialee8izi0rfsglqrogxy2m6knn34dgyav4nodjq5a7v439pujed7nm9dbf93q98q3lgkqx9nnwbxl3crij7ka03i800 \
16wuao76rqntqzdrk4cgmlknqk8e4g4i33jgpdj167iekmysu5fzbaoe001apwaqcd07ha4dshemy757hh3lrzj8iw4lz5 1w \
-qpgdzy6nbij2rhgodp8wfl6b1beu8xw0y13v7jwz1esq8mr0cnok63jvfp89853vow3u0fb9ffnck9yavnqkn6cgz4jr4 0 25 \
-ccusvquxrzd3750hik4feyu4hezknzx55m6vok9darxbgfiwp46fm2l6pzxymwwwlfqzdxkjwr8ubkizwdji3v5k3k 0 1x \
-6336luwdcm16nx4wm3j0e29yfpgs253irbhwhjzizlrtibr3z2z5eqc7epibxekkpi30r4hw24fugocezac1lwrdcf0kssb7pycwo \
7a2vp448rkut1gmsqkokt0a88wts88s68uxa3pvf5q1aplzdnm0x8ip6a22d2kj56r95joi05hbospcdum2qzpc719vzs6jbjauoh 26 \
5ladi8s6u9jpypll8pkdfw3czmqzsh390yteolnn5j4q9wafc2610vxk87fthwnrmnurxkhr267st7iq3pv1ertu2c7wvtq9a6olc 0 27 \
-c2fhahcogoqpcqqfg9nn1xrycdka4eopwyt6nfe9gd58v9xhrf77f7s5s8hl5pdphokean3fsaj0wppc1fdje47c1f8d3k5ko8ot4a6e28zk \
kse0an1c25kis8phn9p24kodft684cij1dqy7kapquup83vkw2f3437rvy4t6u7k3ct6oj5lv43iu5pr9yxsgm00wm02r98wrzglxo5x2bcr 7t71gr @8n,1 1i5gi062fif ecpuc9cg1z4 @18,1 \
cmzuxed7lj89nakhmn7k0 @y,1 2qagdr2hehcq99gjkpadpohz659j08sv8whzwg @r,1 2sxk0a3xqvaayk35jjrtbhgal3i6kdd9r6w0rbg7fk @q,1 \
ah1klyoskacy0mv6t12s3elzalh54v6k5bgstiehfvw7aifymzulrs0rb96qp8sd40yqcri12wxhtyapy29ulb9ebh77r4 @j,1 \
920zclqlxcagh9g3uxt9ogurlv4kza74ub5q79lep4xelh48zhlj4mld5ujmietqeqq1bzve163j4d8re9my0cpv5qo0xc0l8ormo6z9c @f,1 \
1jb5sqxpa0l9z6ury555tjajzlk3a94y41ax7s9o40lorxonzji2v8bsplt9t4qq0qtl4t4t2b2a1fs9imx4rb3kgjzxjr7x8tatumb1eeiy3b6rk \
afbphi4t31aethrf0lt5qanqqlcjzpbayspe0iz1kwb1aovhqkwi9fygfuu6gfsz06j2hqxp5gmuitc7d6wfapvihjqp5vel015nafiyk9kyqg0zrh1 \
qbnghbcvgygyt6x4tkwzm1llojuttn7s60682pe08d1lab2a7uim3itnh0xqf6j0omt0cqlllm2otjsihcabcsxa7e8ww09ykflcnajv6mdwzz1tmjw4qo0 @vu,4 -hyz8rx @2v,1 -8rwmnp 0 \
-2afp3r 0 -4dybbv 0 @bt,4 -7rtuwl @3b,1 -37m2n9 0 y8ap7 @g,1 16dx05 0 @bf,2 @bb,2 0 1 @4,2 @bj,2 @bh,e 134r0cx0yyrfcxz3 xzdowe22byizqbk @bh,4 @b7,4 @bj,4 \
15 @1pu,3 @8,2 h 14 1w 2 11gqbl @1d4,5 p77x5 @be,2 19wkwp @wc,4 @w0,4 71mct @i,2 h6kuj 0 1 jv7r @vx,2 clqx @2cg,2 7mjrt @l,2 f93dl @1pi,2 287a87 0 1 whd \
6p4k @b5,c f @w0,c 5 0 @1mr,4 duss5l 0 1 2okoqa 0 1 n @9t,5 @13z,k 10 @jp,3 @c,7 @jp,2 @u,3 4 0 1 h @i,2 6vm93p @c,2 1e2hbu 0 1 i @1x,5 5 @f,2 @lg,4 \
@kj,4 @1o,f f @uc,9 @1nc,3 1b @aq,2 1dm4ee @bb,2 h @9,2 5 @i,5 @aw,b 80z1 4ng5w -1pkfkn @4s,1 -190l7b @4x,1 6wbib @55,1 hh7rv @6,1 3bv9d @8f,1 -6c2v1 \
@4,1 k 9 @c,1 30qqrr i -5ppj6xn ex02f9c r c6ztpeumldh gngwfer5340 j 1npwuh7wr c6y3ubu68 s -611ny3usgq1f nc0j8z2m603k t 1kyfyjvljjge0o7tiym1 \
2wvghupkd05u5466o93c 12 -7b3mngdezq4xz0u8 nhic3nxl4tcl7gdr 1k -76nifx4dxlb7aozk 0 13 -1kwacbol7ms6g4a9qzpduyhyjdk70hkw leri4sjz79q1wo1utugng7myfzjegayr \
1l 3urimz75wassoqijbh4tdtafonjuvgn4 0 23 -2z05l53uo0ec5g6k2lhep5qiskw0lf5s 74x61linqf8omw0m9y5jtejnhbugtfnl 1d -cki5s8hf5xstg9suidra9j2fw3mifgjezbqz9 \
1lb4mo5zvklh8t4896n0ju47l0wwhc9km3akfk 1m -ip5ru7eqc0cvnyas7omou1lsem54lptmb8hs 3ky1f0dhq1cbstiiknxs8mrh2b2130ljdperz 24 \
-a0h8h4dilokqhk3oxhhga297n02i9trjh1c 5ltstr714r57ii0t2ltegn3vekfp6absrpop 1n -bpjsbljvd6ssn1nkriatrcq8ezlt18qx8tocba0hs \
7dkilugclbmw1gz88u1s3feazvjoadssjlw7m0n503 1w -xfvt1pitk5ftnb9vdckpeic74ue97peokqto9b1u8 2giu7a5g73vmohnqqy0ld54rnyik3gllijaqjc7po1 25 \
-4x0t75pquo1ewapgyr7hymwxkjp3fopp0f9oq5r0k0 cam70er8zje5egapqq2ytpnubskshazzkohoop2kc5 1x -24qtg9qr20x6526v731b6oolmfsst6vfbnrml9az6f675pa5p67l \
1z6myf9s4r8r9mg6uu7ckciorxhodw5lc7ur6vekzbmp7zgis9fg 26 jt15gaukp3gn5xttnsuh5hpop70ol4ysxcbwreqgxtxjme3o2dc \
hsnqltg16t6tem1ppju534o6zdf3h1ec1yospun8twoazv4p2cv 27 -pvf9epjaiv62gnuboyipgnoip4csmj1t6cbmio4lqwaup9o7u9rvd8go1s \
161nx45dtuzyuv6ex9rss86mw19627onl6jy70r0wtfcm93a6rz8aevqfet @1m,1 @1r,1 4xrups7 oz7cn44pmo0 @18,1 6wy7g6qy1iio0b8jk @y,1 \
29z1mvkdkgpb5c42n9zkg82f0n0lv38cg @u,1 1ue2fm5pflonnhroct707yognmyrr7k8sh1rc0 @q,1 59k2p7vyng0ejyk62u8y1i34z12jgmnqr3z792p7t34 @g,1 \
2svtdufopobkwnjiu8570awbp3g8vv31xt4564sevl1310cxfhqio 3i4zrcg5hkzwklj8rtbecojwo3ri6n1yrjnul292qga1ur9ukbxov8n7a8f \
7ieuyayx0lvmgz0vos6b0ivjr71x5xcwr59xj9rqzdj5p56ztdai4ddroyu835s 2f0nsj574t8qesqgjo1miwuhsm8h56etm9rflliihqflem8l5uv0nr9lv5mgoufo21 \
5jnkjbu29hpmoo2rj9fhhqwchp60k0slk34s7zyhaz2hw3uar1ycwu66v7hd7zzr2jdatc @9w,4 -3vwxgb @2f,1 72ex3x @o,1 h45cl @2p,1 1rlq9z @to,5 -d55op7 @a,1 9cka5x 0 \
4hbdcf 0 4xcl0b @e,1 @lp,a db9d7 117lb4 -1terip @jm,1 -oyiyx tro8w -764zwnaz4x jh85z99en5 i3zfjw3hj4 0 6pn1mtywzguymkyn 8y50cpgcbhtbttkw k4x4whwqyekvvqvx \
18qp1rj9plh2n53wg 6uvp68l18p9gzvrf 4h2i6cq65qwnwwsg 5x18nc47cwj4qkpp @7,1 6lve9n @1c,1 @to,8 n @16e,5 1n 2s 1m 1 @lp,3 v4novv 0 @a2,3 @9,3 3 1rcrn9 0 2 \
3oeeah @33j,5 @c,2 @tu,4 zo555 @r,2 1bhj5l 0 1 h4vp1 0 1 3f7qr @1ni,2 ch503 @mg,2 1dwb4n @33j,2 23abjd 0 4 jvhlj @aw,2 2r6nfj @1g7,d 4 @284,3 7 0 1 wivev \
0 1 fmulhv 0 @1fa,a @1fd,j @28p,5 gjdgu7 @7z,2 v @8h,2 b @1vz,p w @l,3 5ijdkp @i,2 b0u3ch 0 @2c,4 @kd,7 @x,a 14bhbxr @3e,1 -74ukp 0 1xbrgb @4i,1 2479kj \
@6,1 98xqp @ft,1 1emj5x @4,1 -9bph @1pr,3 42t57 2j85vm i -16qb6qr35 1h6mvt7y8 r 28tgqj6nocx f5picjphy4g 19 3bgnlotguxuqq780c03q6e5z5frp5c7029 \
2vrmpc9hhdewcc8g5ra2lbqirwt6ti4btvk j 85gfqy7d4eyzv 7qa5rbs0jx874 s 4xx1wjie0vaburpv3 2vjugkg62pzx9y8sg 1a -6wcodo1oygjc02rhmcqurf6n8m4v4i8ilzjes3f \
f2ycqa9k8itkyoqoo32uphiguk12y3lr5ueqghs t 39karro0vn5zlq5abn7t2ad3 juu6z0emm8athysini9ja4q4 12 -4mplgh10ultl3yom7pn28 8w6a7j2rxbgdsf64wnd9x 1b \
3d9pvx3gge7ga4js3b2ulsegfwibvvloxyri9r2v7r8ptzt 5s8a3nsov2i6h1jyconkgwlptjw3asr5glebwgycbwqypgw 1k -zo0kha0vymf4bmnj6zgg 2yq3eicxb3tglh21mvsfb 13 \
-c13qsf60slh0k61nyo8y0ujfzuxtkjim9r7k0 kp6d0vbxxcjmgz7u4g2a39dsmyq9tl4301mrv 1c 81246k7gh827p1z2bnw9s6anoy9svsnopjvz8vk87yxzhtuman11fpku7u0 \
aupyrgg292me9qkielkcw9jy46ilkol3wsixjntp1v5sjlr6h1kzrjgyj97 1l 2fy9w1k4n8jzmvu7b85nqsbb5ofiw25dqi9s0 @6,1 23 -g0inq1bsep9rdb7ls8yjo4f1knytgsvgtyio0 0 1d \
f38h8u3klh928i4m5ymifi00hw0ub61laxkj8lf0hej70hxawetaaylkjf8nidlrv2p9 15ti63n703knes78n0sr3lgvgnx018eblfz4cmw6lmevbaermcf4pqnhjeigk01qsj2gk 1m \
-hes2a1dxsjf09reobqv5c5ea57um11spz6vtefa22o 2dqhhxrhxwcc8q71wtut7vytfwdvvscqi71xv82exy5 24 -pntlwueygww52d6cbib7juu56z5eozl9cx01k3k000 0 1n \
1ccsckd32ep33y051pkd4xgijib9a5ats3vd9id5bcz6juyfpt700lr2pxye1qdalr60b0x5omluvsml1hh3p999mn7mq5sauk8gwe8 \
4ajb2c6twk4ktecfup9oen3kvka0j5orddejqgjiubf34evpti3ds5857dhpgfbp4808otez8rqh7404v9mukcdohg0y7kn89du8msf 1w \
-u9njw98zf09jf7wl5qqm0smzbyrdtc3lkstkhq38b9misnq83qz2dwv3a8n5i3yyn7nsdmwii9ari143y4gidfycl8sh42720kg7wg \
1fifos29yupixss5a8f84vp6yirc6dw94gguktiia3t11gyklu14ldqpqghwhh3wdeo2w9szqx8tqdc1mf7m6s4k5tcbeivqr4m2vlh 25 \
-23c5vr8kmfcesf7sa6j6n2b96d9cwu52f2kctxkfthihef22jemwjhra3iw0tbd6lqc408dw7qw08h5po9ldsirnkklw197kwhds \
cvlx70khpodqg71bk3t17xaqmou1lh2a447n7dmkiy99d8n5gia5cfofm4h4d9z3co0q2g8xqb7flc0elswjp151gc2umpxos5ipwd9 1x \
-5ct1vhpx1ad48m7xp6j4bvbxr9kxnv9qxuiyccmlw98xlhtmbk2p74ra41dghb0db94fxdbp573fcfbe6xrc5a88r0qlcnbxvgksagrq2l1yn7 \
6s5uvqv9hur1l1sogz9xj29v1ropox9nn4pa5ldkd1vtieb1ycitltzyxbsfs6892yixbgpn3ejoww7im73x9wckpxq3sbnqgiv32vhblm3ztb 26 \
dpduniwzfudtb9133knaznpyo0j8zs0ybb774xxoczcmuzupnlglnhsy67q0kxzl01d49foxo5907telljg7wevr4s5iro6vp24cxioy8wqigw \
kchkn8lshk94r5e1extsl6tl5b252rsyxe3ugs4p35ngj6x5v1kgthzwrzdbcior8vkrye4xa7n2qomjulbrtp1q5t6bcyz7dkl98mfysubzfx 27 \
-amlsr9loy5x8wjvpp054cvpmxmdbyjn4pus5i0u6ub2q4ksspldrjtts710qi82o8wrs0jrcj1xu9ozib0qm3d9x35ibcnqyu0e3bttvz5i99guny8fsw \
j1dshx0ap3q556bmzjgigqvh2icl9uxpj9jmw753c0asfk3r6gr96t8298e9xbnlhwlvavwf48aeq836zhhpm20rx6n2nhm5rz6eorgwcx3nz3q5dbb5z ljfdyp @2b,1 69epjm51vz7 \
15wq20t2qbr4 @1e,1 119jisjcmkhg4taszudaf4 @11,1 568y72k8z8pwql99l6jld2h9vjmem4tq2r88hs @u,1 e9hsgr51gc764jbwh3i39d3hsyqyfvdnju0qwpm31mo @k,1 \
2a9oaf67alka2j7ckb0t4pk2yxkq89050lwfnuomfz8tmzjxy25k2m5uxe9rs4chaak7eb13m2vywekep7fmxa6sknjmtkbzclcr8ge8 @j,1 \
avd4t7u0emc1uhknpz9nom87m7605y9psn63udd8t5v5cqe9k2khiye5drk32xxqg315jfnn1la4hbqqq1mx55ki0oloxb2ul3zngul5jf1c4flmv4 @f,1 \
1fj17vh173ltkz1v1nokdlx31o99zfcmll2stfn3h3eqfch53ra3vgb1j1orrdm0ktbqddfa5p0hup160kr5ltr5cir73y4b191h6zr7je7wtkkvxsau9fpedc \
5jc57e2fexbaq50k90rq8eeb0g8tjhmuqpkpp187huon013h5xmew789xr0rtf964gaaffqzs647i3wrpbku19gwrzn0iiu23t41l2z5j2w0t7gmya9dk6rnnnqd \
egpzn3p6qi7x979f55sci5ay4miq0s0kqe7mfnsuwsn2eid1t82l4vf15insgfmz582uxjj4mz42jgbeqq7nw4d94odequxwcu1e7cl13oxqb6mxejhauccl5za53dhc @9q,6 -9cka5x @2t,1 \
-7vd6h @q,1 -xnmm7 @2v,1 @9q,6 -72ex3x 0 33ccab 0 1n7kdp @vf,b 4t59z tro8w @9q,4 -klim782qu89 q2g0wdu1qbt fz6gti8n18g 0 boqe2nb5ma6lcxwv1 \
bz46077cazzp876rk z2767xxguujs2tql3 1nvku100pizyi4zxts 6h77xn642mxa35w3l 5zk303lo5hzum3lds 2m1mazbr5xlgkvitj @7,1 blcd33 @18,1 @vf,8 n 14 @k8,4 1n 2s 11 \
2 ak9hv1 @1pr,5 9w76r @1fy,2 s2cpb @1fj,2 @8k,3 47447 @9k,5 3481x @c,2 5gv3n @v0,2 gpclz @9q,2 17blb @2x2,2 k6367 @x,2 14c30n @9k,2 1rr4yl 0 4 10y11j \
@9,2 10cfbr @v9,d 5 3 @hj,2 89oqgq @hp,2 @hy,3 @f,5 15 @6,3 2js4fl 0 1 dzlchz 0 @13t,a @6,3 ejgwej 0 1 1zwkj1 @i,a opv225 @22,1 1xf7h @2g,1 4aeffb @4,1 \
9i5sl @2n,1 cq4f 3pyj4 16oqwr @6,1 4puf @7z,3 @c,1 1hji8ae i -d0kx9dfd giwqk3fk r owspj1titer 32oofxnyoiv4 19 2xq23s2b9bqq2j0m0u6dasfsqsxzjqlek9 \
1shg24mz6xwacauhje54wqxpl57p7201v5s j 2iq7p8jja9by5b 26revltn2o4nsg s mg7k32p6uwvcrz141 enjhegvevwnd6nhkw 1a -3qkag1wwgo9zvxhs2jvicx4p76rer9yzgcvthecf \
8jcazqt3wx60lhryea64n7yrfdpoozebqmhvvny8 t 4vv0kcq2h95spa6ag2g532d5 147ican70zihbqx167elk2n40 12 -sn5ty7py3r15uhejgu8 291ifp79f4eq9hfsl6ol 1b \
49ttp6qt0qb4ba26lqvrj310h8qzxghtwjta7dfuenufiv 8s8o4izjoxrj0y0erwr5derfwqwlq04jva4veykv3k1huo 1k -2b2znebilif2rjknaujk 6r4jb3ls9d86sgbdrk1r 13 \
-1f1ptezuo9c66pemz9cpzaw061s8uhi6qraio 1zhet96jxzjeoce6el7ccx27q44x7jsqqd4v5 1c sjzqu168rz95hgbwrwmaml1apfz0ztbk4y35b8iw8u7dy4atbhtcificeo \
11hbqysqtcocod6bo5m3b4wy6lql0uoy7kbmm7yfeby6ub63ldmjwndlr1t 1l 9gw1ox5ce80rorhiwctwde9wfmm5h98rcbgg @6,1 23 -1kjzxsjay9n5m95i9ljmb33lxuuyevr0y3280 0 1d \
1g21v8tjldu4rzwr1hyuvhhxglam2qouk4y556zwej50sslp1domikfdut7gr0p2gax 3t27gb2gtzzixo00ge87ezlpkr18zrttr6ydsj6dirautrdajmxr4fx99tncjju4eej 1m \
-sygj4ae5thok6qapq93soo3x1p2n4v1ek1fijvzeo 4c3vouuowgctipgg184ml20pjpikk6n2qmnsrf7ccn 24 -1k9lcdqrfnzn4vkjawzo8fovjuzk20fcbmgkoi5p1c 0 1n \
6t94g0fvngmp9zg1zfnulz81m2ovsbsyr2idf7ah1zthn8j9r5y9bs18lszmbfafart5uogiwqc27u1wq81mn8k6we81b3xv89gjk0 \
jmqp3nr33aff57qf3611iqkqfkv4gj4yxugzmy1ekkugehgo81kmzpencwlgu1cd1nnqu6czjmw4pne3rg3y6mg0ecsiov5wo9yudv 1w \
-c3zmepcghpochjp7yrp47a68aniyv3mak7m858do8air3sfnmo59xxqb2vtzmt5oals2l9o810f3sdt6d42zjoxq62bi01crsa4c1s 0 25 \
-3pzozwampos02k2svjn5zbi0m2u3w67n6buuw6oq5y55d40u38u59hisvupa5vzykegnmuz5v1qxupm4tkjyh9z7pp5ihg9258g 0 1x \
-235jfcbu848jrv148098bsxqed6yg6g84wnzdpl48uzlnovqo9w13xo5uymwubxgk6mv4krbzqhgb3kp0qd8htf4043a71pa34mtk9g7iq2bkm \
2n7fgle3r5zxgf53eweqmk91ittjtab4ibz2cxpvi480i0vznbp9l0rx72a30wur77zfw3fjsmn3h0yx1eiso3l4o709evmfp0wpf3ra51m6qr 26 \
d68nigcofrgtehi72lxyt7pukf0ap74asy4rc1ur91vswkx2zi2ebbmyz6q975xkjeiqu5w229mj5qmy3yfxdoq7iph83c5ysg8sn9gduq29s \
j1hhpvmcmssahff2za5bpnepd5wrggmi2e7o6qrwf8sweksq9jgbejzft97szdcn1lhkthicxbthszs7hayj7x0xn01vrxac7dqomcnmlx8jr 27 \
-42zwr004qnuxr1ow42vz58ksyx0rss1k05tqchuuszpqq4g39y50vlsg0xo385cql9f2mljk1yplbb7l8l74v5fsc5u5iug4t5l1mn03puodbzyrkpmv4 \
7c4vx959w9ct64yesr1cxk01biwwd2qffftpi8hhi9nkaobqqitlrhina77zbmwz394sdfh8rdjtrkqjdjrns581mgm3upqkw14s3jvha083clvrcusxn qrr457 @25,1 736qlri9ykkv \
1d6yv2ynewdts @18,1 p4k9sewmnso9gzj8b7r4 @11,1 nkkluih9odu44xem895h6w5te7dv2nizu8740 @u,1 wu7iqogrf0o31al6817ep0tbmqz9g2ftr78q7lbjsw @q,1 \
45smg2nlx3s30y1g11i6oy42htk3srcbizyrs5u4brwwtr3oybk7nni5o7bz9ifm8vshv66gadgemsqcp4jjwsb8e0yn730469a0su8 @g,1 \
ttwc4wwcpeqwzfn109wq7y9g6cyffy0pf302fszhoslnnpjpl5enmju6l7ttwvr7fgwpeq2qd1ki42xcjyrq03ggblexwq0g1kbmcnc1vy0hohv5s @f,1 \
k3c02wwg813n299r4acpcn6j5xa9wg1il2qu203xhabjozbkpbjcc8wnae9uyopzhw95hu8qw29x6g5xy6s2ptktyi9udvaxhyud5c6h332gh3btbbfm258g0 \
lpre6fc4cl48i8ehczau3s231tdhevl9h5p6yj6rhq4u0r4oialdd46nla3ngie25cyi7yos46dxcrfgeyfjw8bh7ejjhd8o7b1ewps8f2bynl1zupx2851gazff \
1jqs2ai09lls85oa5adc3p05162ch1u9c2m3sr8dcml4mp1qmu3cm6pghdz0u9obecsoiaatyp8okpqqojz65qjosh8tt1mk20ps7x03vy8debyd09y0wt6h5sz8d8zr4 @rx,4 -h801id @m,1 \
-acunpr 0 -16ky3n @51,1 -nawzd @qr,3 0 1 -d9azh evu4g -zn7zh @8,1 2g03f tro8w 16qokr @i,1 @rx,a @7z,e 6xem483rgw3so4qij @7z,5 @rx,6 97 b4 @1o3,4 @2hl,4 \
2j 2 29e4k9 @rx,5 9641v @2qh,2 2f35wb @34y,8 8312r @9,2 hbc5x 0 1 nn8f @h1,2 aehgb @9,2 dnc1 bwo3k 1 iyen9 @rx,2 9q2yh @8e,2 3w1a7 tro8w @7t,c c @1lr,2 \
@c,7 @1li,9 1 @1l6,2 1p @l,2 n1g0u @46l,2 c23cn3 @6,2 1i 0 @1oc,4 @11z,12 p @f,c @16,6 4 @c,3 @20,2 k @20,2 31 0 1 12owv9 0 1 fgojwe @l,3 @2l,2 i @f,2 9 \
@2x,5 3 @2c,y @3,6 7 @wi,6 @4i,6 b 0 1 20 0 1 gjdgta 0 1 19 0 @20,4 @49,9 @1i,h fkqj7 @6w,1 -eeian 0 -u0489 @88,1 yvsmr @6t,1 11lwd @oh,1 5s99d @6,1 \
-831jh @tu,3 -3c0gx hapdb i -cewkdur lcrrjcw r g4lgortlkt zrasdrolog j 6mjsxuf9 1pjd8oha8 s -3w3x808eae2l 19sprxcszt69s t ctjyaay2e9e9r6wxdir \
jqarwdpnmz3o7bxlc34 12",
  "-71z2ilkuqx2bwn4 qif9l1ltcb3a7bn 1k -7b3ckko8zq5lm2o 0 13 -4kenciv24a0wbmcfsqcbfefuh41czk c34mo830dbeuh7toj8xj0s1dce1yasp 1l \
20ir7cnjmdg8648bdvsl63tq8q8zk00 0 23 -4uafroi2rp8z5rdl0sz6cj52eig8gzk 0 1d -2ppnfn1qwovwceejyhscqmdv61mpvdvm7dwr apqilrm6gcr69k9376612l21w5taaevkt2mp 1m \
-1i9hmq2txyf5zjqw4os57wwe1mz83vvltudc 0 24 -3fhlu91us9dmyru5emscthexj949fnwi70g 0 1n -h7b20kihsz90zji7djmntbdjc5g8i3r24y7z7k \
bh4714u69qgoxkuwczgzudbdwh1ozh9wi4ck1o1 1w -33gkhikjtg8vkla05g8npwxaqsd1v4tzuvfyahp1n 84mgzaxdfw8tns9vx74je0fkci2p74qiiu2w76ipi 25 \
-13324cmh4eha7lfwj30g1zj7xods86iiv4g9wpftz 2pjhnrn4haqxvxfan2digo56s60wedku6a0yqe68i 1x -1s4tgoutzu39tfnvvnqlchflq1g0fdaymetlr8o7bhvdsmn6p \
1ppt9xrfxbonxwuty1oyqpr1k0o5uzwd4stiurqwh8c9jm9pd 26 1x7b1c2jpxopo48f88yiwmvge44g060qbuuu3cf8wxez08d1c 0 27 \
-dfjq3hxr20csfiqi6696nag19d14m4ztmpztcdkjukyzmrws0uekvq4wx lez79r4jr394l98yakn93iibwa8n3i3qt72wmrwzb1ptwo5sjahen203v 4bocbr @1r,1 ox8297 3z175j2qeps @18,1 \
6zagam4s4orp22v4 @14,1 2ylixv8mq9dmqjlg0ziaoph2czhr9r0g @x,1 5jw8c4w3tmtn3nzkj6qri6stn0ir5l84bct8g 42b8hngopy4etw4xylk9p07s691clkd99f1g3l9cr \
2gloss3fy6v730webwd0jcidoaqedl3ak8edap2ha8 @j,1 7xbzw7tkfsrzt0ea825pe0dmwa6iqv9ofe5ndnu39wm8c8z5ds @f,1 \
1bg4i5h8drn3vwvzcy21zuoil5svsmdhq6kmw3ygzrz26v3546h0kmvr542yo0 aw4wkcohtlkyjofochdy6i0n7iy91v40nrksourvj0tva1pw7gab1tumubz6pu29n \
ouwekdcrobs2ep3sshgdq7352jwu3gr0zs5rmpmhhjcbfluwzcmjsnuraw1s33cea01ds @bt,4 @2h6,4 1hjdr9 @2h6,3 @k4,4 -63hj7h @c,1 72ex3z @a,1 2k56gh @4,1 aycuon @1ni,3 \
@29v,4 @c3,2 @cd,2 3nemrh @e,1 -8ghfwb 0 -cv48hl @g,1 @1ni,8 1phgc58vczqhewqaj @1ni,3 5i6rjt @la,3 kx m8"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0105Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0105Rows : Rows :=
  SourceModel.build half0105Geometry HalfCapacityData.lines
def half0105 : Input :=
  mkInput 35 0 .bound
    (2173576704963245158945994273952201784286687098894931 / 9999999949999999990000000050000000000000000000000000)
    half0105Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0106Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0106Rows : Rows :=
  SourceModel.build half0106Geometry HalfCapacityData.lines
def half0106 : Input :=
  mkInput 35 1 .bound
    (25415681501660549852179077571169915761013303348416536971860689233677247 / 272187398713512579595573716387548573829216725187500000000000000000000000)
    half0106Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0107Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0107Rows : Rows :=
  SourceModel.build half0107Geometry HalfCapacityData.lines
def half0107 : Input :=
  mkInput 35 2 .bound
    (81475977801097233529438801019365586397270829586914015592502183749968667629701769 /
      544374797427025163546145838321288854464763153413755399500000000000000000000000000)
    half0107Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0108Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0108Rows : Rows :=
  SourceModel.build half0108Geometry HalfCapacityData.lines
def half0108 : Input :=
  mkInput 36 0 .bound
    (1437807243803756406999613351325125495936709 / 6249999968750000037500000000000000000000000)
    half0108Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0109Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0109Rows : Rows :=
  SourceModel.build half0109Geometry HalfCapacityData.lines
def half0109 : Input :=
  mkInput 36 1 .bound
    (40406094197246914463146358729604756028542616532542248972062774011186669040417372754203 /
      1259971727519443538757349026145046900540515710619650337270698125000000000000000000000000)
    half0109Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0110Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0110Rows : Rows :=
  SourceModel.build half0110Geometry HalfCapacityData.lines
def half0110 : Input :=
  mkInput 36 2 .bound
    (6597982441791527267133179353148146050280239981986483617289895945502773792823710920789 /
      50398868395193578372910566872996753012835798844078365802759750000000000000000000000000)
    half0110Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0114Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0114Rows : Rows :=
  SourceModel.build half0114Geometry HalfCapacityData.lines
def half0114 : Input :=
  mkInput 38 0 .bound
    (4703609473889725754020867549775352314458087 / 20833333229166666750000000000000000000000000)
    half0114Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0115Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0115Rows : Rows :=
  SourceModel.build half0115Geometry HalfCapacityData.lines
def half0115 : Input :=
  mkInput 38 1 .bound
    (172622454595404014795025886183483552108276113768640650201480703 / 1471283251002089667598332796178294283750000000000000000000000000)
    half0115Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0116Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0116Rows : Rows :=
  SourceModel.build half0116Geometry HalfCapacityData.lines
def half0116 : Input :=
  mkInput 38 2 .bound
    (20871418611616176845924577852162118339019129817783764960540978527990898809038953 /
      147128323481797395954154345336106349996779345944765702500000000000000000000000000)
    half0116Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0117Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0117Rows : Rows :=
  SourceModel.build half0117Geometry HalfCapacityData.lines
def half0117 : Input :=
  mkInput 39 0 .bound
    (2792416690060925767900388483562489099414771437857 / 12487512412587412649850150000000000000000000000000)
    half0117Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0118Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0118Rows : Rows :=
  SourceModel.build half0118Geometry HalfCapacityData.lines
def half0118 : Input :=
  mkInput 39 1 .bound
    (1447751468793094701127422568273809347867882425768072326331743694450953161 / 10887496013865479332340800667414646149933733801500000000000000000000000000)
    half0118Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0119Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0119Rows : Rows :=
  SourceModel.build half0119Geometry HalfCapacityData.lines
def half0119 : Input :=
  mkInput 39 2 .bound
    (381436845666219995881689688290165155306090168361392905340505021953380457 / 2721873998022621815264964465042789800154366900750000000000000000000000000)
    half0119Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0120Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0120Rows : Rows :=
  SourceModel.build half0120Geometry HalfCapacityData.lines
def half0120 : Input :=
  mkInput 40 0 .bound
    (14394084614054784987738249200968584186607529824993303 / 62499999437500001624999998500000000000000000000000000)
    half0120Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0121Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0121Rows : Rows :=
  SourceModel.build half0121Geometry HalfCapacityData.lines
def half0121 : Input :=
  mkInput 40 1 .bound
    (352518493776667070489611482150522628982996778965061221911987400080369947339 /
      2956933627445957157512283397727157772651349641638027343750000000000000000000)
    half0121Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0122Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0122Rows : Rows :=
  SourceModel.build half0122Geometry HalfCapacityData.lines
def half0122 : Input :=
  mkInput 40 2 .bound
    (1450897355928618725016526098316431376298038117615640011022375417956841 / 11354625208874851878843380009671331862610997500000000000000000000000000)
    half0122Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0123Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0123Rows : Rows :=
  SourceModel.build half0123Geometry HalfCapacityData.lines
def half0123 : Input :=
  mkInput 41 0 .bound
    (110328654880138713406017088790658621033482261 / 499999998999999998500000000000000000000000000)
    half0123Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0105, half0105Geometry⟩,
  ⟨half0106, half0106Geometry⟩,
  ⟨half0107, half0107Geometry⟩,
  ⟨half0108, half0108Geometry⟩,
  ⟨half0109, half0109Geometry⟩,
  ⟨half0110, half0110Geometry⟩,
  ⟨half0114, half0114Geometry⟩,
  ⟨half0115, half0115Geometry⟩,
  ⟨half0116, half0116Geometry⟩,
  ⟨half0117, half0117Geometry⟩,
  ⟨half0118, half0118Geometry⟩,
  ⟨half0119, half0119Geometry⟩,
  ⟨half0120, half0120Geometry⟩,
  ⟨half0121, half0121Geometry⟩,
  ⟨half0122, half0122Geometry⟩,
  ⟨half0123, half0123Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0105_accepted : GramData.Row.Accepts ⟨half0105, half0105Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0105_check : half0105.check = true := half0105_accepted.1
theorem half0105_source_check : SourceModel.check half0105Geometry HalfCapacityData.lines half0105Rows = true := half0105_accepted.2.1
theorem half0105_box_check : SourceModel.checkBox half0105Geometry half0105 = true := half0105_accepted.2.2.1
theorem half0105_geometry_check : SourceModel.checkGeometry half0105Geometry = true := half0105_accepted.2.2.2.1
theorem half0105_role_check : RoleBinding.checkInput PartitionData.boxes half0105 = true := half0105_accepted.2.2.2.2
theorem half0105_source_rows : half0105Rows = SourceModel.build half0105Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0105_source_check

private theorem half0106_accepted : GramData.Row.Accepts ⟨half0106, half0106Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0106_check : half0106.check = true := half0106_accepted.1
theorem half0106_source_check : SourceModel.check half0106Geometry HalfCapacityData.lines half0106Rows = true := half0106_accepted.2.1
theorem half0106_box_check : SourceModel.checkBox half0106Geometry half0106 = true := half0106_accepted.2.2.1
theorem half0106_geometry_check : SourceModel.checkGeometry half0106Geometry = true := half0106_accepted.2.2.2.1
theorem half0106_role_check : RoleBinding.checkInput PartitionData.boxes half0106 = true := half0106_accepted.2.2.2.2
theorem half0106_source_rows : half0106Rows = SourceModel.build half0106Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0106_source_check

private theorem half0107_accepted : GramData.Row.Accepts ⟨half0107, half0107Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0107_check : half0107.check = true := half0107_accepted.1
theorem half0107_source_check : SourceModel.check half0107Geometry HalfCapacityData.lines half0107Rows = true := half0107_accepted.2.1
theorem half0107_box_check : SourceModel.checkBox half0107Geometry half0107 = true := half0107_accepted.2.2.1
theorem half0107_geometry_check : SourceModel.checkGeometry half0107Geometry = true := half0107_accepted.2.2.2.1
theorem half0107_role_check : RoleBinding.checkInput PartitionData.boxes half0107 = true := half0107_accepted.2.2.2.2
theorem half0107_source_rows : half0107Rows = SourceModel.build half0107Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0107_source_check

private theorem half0108_accepted : GramData.Row.Accepts ⟨half0108, half0108Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0108_check : half0108.check = true := half0108_accepted.1
theorem half0108_source_check : SourceModel.check half0108Geometry HalfCapacityData.lines half0108Rows = true := half0108_accepted.2.1
theorem half0108_box_check : SourceModel.checkBox half0108Geometry half0108 = true := half0108_accepted.2.2.1
theorem half0108_geometry_check : SourceModel.checkGeometry half0108Geometry = true := half0108_accepted.2.2.2.1
theorem half0108_role_check : RoleBinding.checkInput PartitionData.boxes half0108 = true := half0108_accepted.2.2.2.2
theorem half0108_source_rows : half0108Rows = SourceModel.build half0108Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0108_source_check

private theorem half0109_accepted : GramData.Row.Accepts ⟨half0109, half0109Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0109_check : half0109.check = true := half0109_accepted.1
theorem half0109_source_check : SourceModel.check half0109Geometry HalfCapacityData.lines half0109Rows = true := half0109_accepted.2.1
theorem half0109_box_check : SourceModel.checkBox half0109Geometry half0109 = true := half0109_accepted.2.2.1
theorem half0109_geometry_check : SourceModel.checkGeometry half0109Geometry = true := half0109_accepted.2.2.2.1
theorem half0109_role_check : RoleBinding.checkInput PartitionData.boxes half0109 = true := half0109_accepted.2.2.2.2
theorem half0109_source_rows : half0109Rows = SourceModel.build half0109Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0109_source_check

private theorem half0110_accepted : GramData.Row.Accepts ⟨half0110, half0110Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0110_check : half0110.check = true := half0110_accepted.1
theorem half0110_source_check : SourceModel.check half0110Geometry HalfCapacityData.lines half0110Rows = true := half0110_accepted.2.1
theorem half0110_box_check : SourceModel.checkBox half0110Geometry half0110 = true := half0110_accepted.2.2.1
theorem half0110_geometry_check : SourceModel.checkGeometry half0110Geometry = true := half0110_accepted.2.2.2.1
theorem half0110_role_check : RoleBinding.checkInput PartitionData.boxes half0110 = true := half0110_accepted.2.2.2.2
theorem half0110_source_rows : half0110Rows = SourceModel.build half0110Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0110_source_check

private theorem half0114_accepted : GramData.Row.Accepts ⟨half0114, half0114Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0114_check : half0114.check = true := half0114_accepted.1
theorem half0114_source_check : SourceModel.check half0114Geometry HalfCapacityData.lines half0114Rows = true := half0114_accepted.2.1
theorem half0114_box_check : SourceModel.checkBox half0114Geometry half0114 = true := half0114_accepted.2.2.1
theorem half0114_geometry_check : SourceModel.checkGeometry half0114Geometry = true := half0114_accepted.2.2.2.1
theorem half0114_role_check : RoleBinding.checkInput PartitionData.boxes half0114 = true := half0114_accepted.2.2.2.2
theorem half0114_source_rows : half0114Rows = SourceModel.build half0114Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0114_source_check

private theorem half0115_accepted : GramData.Row.Accepts ⟨half0115, half0115Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0115_check : half0115.check = true := half0115_accepted.1
theorem half0115_source_check : SourceModel.check half0115Geometry HalfCapacityData.lines half0115Rows = true := half0115_accepted.2.1
theorem half0115_box_check : SourceModel.checkBox half0115Geometry half0115 = true := half0115_accepted.2.2.1
theorem half0115_geometry_check : SourceModel.checkGeometry half0115Geometry = true := half0115_accepted.2.2.2.1
theorem half0115_role_check : RoleBinding.checkInput PartitionData.boxes half0115 = true := half0115_accepted.2.2.2.2
theorem half0115_source_rows : half0115Rows = SourceModel.build half0115Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0115_source_check

private theorem half0116_accepted : GramData.Row.Accepts ⟨half0116, half0116Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0116_check : half0116.check = true := half0116_accepted.1
theorem half0116_source_check : SourceModel.check half0116Geometry HalfCapacityData.lines half0116Rows = true := half0116_accepted.2.1
theorem half0116_box_check : SourceModel.checkBox half0116Geometry half0116 = true := half0116_accepted.2.2.1
theorem half0116_geometry_check : SourceModel.checkGeometry half0116Geometry = true := half0116_accepted.2.2.2.1
theorem half0116_role_check : RoleBinding.checkInput PartitionData.boxes half0116 = true := half0116_accepted.2.2.2.2
theorem half0116_source_rows : half0116Rows = SourceModel.build half0116Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0116_source_check

private theorem half0117_accepted : GramData.Row.Accepts ⟨half0117, half0117Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0117_check : half0117.check = true := half0117_accepted.1
theorem half0117_source_check : SourceModel.check half0117Geometry HalfCapacityData.lines half0117Rows = true := half0117_accepted.2.1
theorem half0117_box_check : SourceModel.checkBox half0117Geometry half0117 = true := half0117_accepted.2.2.1
theorem half0117_geometry_check : SourceModel.checkGeometry half0117Geometry = true := half0117_accepted.2.2.2.1
theorem half0117_role_check : RoleBinding.checkInput PartitionData.boxes half0117 = true := half0117_accepted.2.2.2.2
theorem half0117_source_rows : half0117Rows = SourceModel.build half0117Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0117_source_check

private theorem half0118_accepted : GramData.Row.Accepts ⟨half0118, half0118Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0118_check : half0118.check = true := half0118_accepted.1
theorem half0118_source_check : SourceModel.check half0118Geometry HalfCapacityData.lines half0118Rows = true := half0118_accepted.2.1
theorem half0118_box_check : SourceModel.checkBox half0118Geometry half0118 = true := half0118_accepted.2.2.1
theorem half0118_geometry_check : SourceModel.checkGeometry half0118Geometry = true := half0118_accepted.2.2.2.1
theorem half0118_role_check : RoleBinding.checkInput PartitionData.boxes half0118 = true := half0118_accepted.2.2.2.2
theorem half0118_source_rows : half0118Rows = SourceModel.build half0118Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0118_source_check

private theorem half0119_accepted : GramData.Row.Accepts ⟨half0119, half0119Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0119_check : half0119.check = true := half0119_accepted.1
theorem half0119_source_check : SourceModel.check half0119Geometry HalfCapacityData.lines half0119Rows = true := half0119_accepted.2.1
theorem half0119_box_check : SourceModel.checkBox half0119Geometry half0119 = true := half0119_accepted.2.2.1
theorem half0119_geometry_check : SourceModel.checkGeometry half0119Geometry = true := half0119_accepted.2.2.2.1
theorem half0119_role_check : RoleBinding.checkInput PartitionData.boxes half0119 = true := half0119_accepted.2.2.2.2
theorem half0119_source_rows : half0119Rows = SourceModel.build half0119Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0119_source_check

private theorem half0120_accepted : GramData.Row.Accepts ⟨half0120, half0120Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0120_check : half0120.check = true := half0120_accepted.1
theorem half0120_source_check : SourceModel.check half0120Geometry HalfCapacityData.lines half0120Rows = true := half0120_accepted.2.1
theorem half0120_box_check : SourceModel.checkBox half0120Geometry half0120 = true := half0120_accepted.2.2.1
theorem half0120_geometry_check : SourceModel.checkGeometry half0120Geometry = true := half0120_accepted.2.2.2.1
theorem half0120_role_check : RoleBinding.checkInput PartitionData.boxes half0120 = true := half0120_accepted.2.2.2.2
theorem half0120_source_rows : half0120Rows = SourceModel.build half0120Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0120_source_check

private theorem half0121_accepted : GramData.Row.Accepts ⟨half0121, half0121Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0121_check : half0121.check = true := half0121_accepted.1
theorem half0121_source_check : SourceModel.check half0121Geometry HalfCapacityData.lines half0121Rows = true := half0121_accepted.2.1
theorem half0121_box_check : SourceModel.checkBox half0121Geometry half0121 = true := half0121_accepted.2.2.1
theorem half0121_geometry_check : SourceModel.checkGeometry half0121Geometry = true := half0121_accepted.2.2.2.1
theorem half0121_role_check : RoleBinding.checkInput PartitionData.boxes half0121 = true := half0121_accepted.2.2.2.2
theorem half0121_source_rows : half0121Rows = SourceModel.build half0121Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0121_source_check

private theorem half0122_accepted : GramData.Row.Accepts ⟨half0122, half0122Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0122_check : half0122.check = true := half0122_accepted.1
theorem half0122_source_check : SourceModel.check half0122Geometry HalfCapacityData.lines half0122Rows = true := half0122_accepted.2.1
theorem half0122_box_check : SourceModel.checkBox half0122Geometry half0122 = true := half0122_accepted.2.2.1
theorem half0122_geometry_check : SourceModel.checkGeometry half0122Geometry = true := half0122_accepted.2.2.2.1
theorem half0122_role_check : RoleBinding.checkInput PartitionData.boxes half0122 = true := half0122_accepted.2.2.2.2
theorem half0122_source_rows : half0122Rows = SourceModel.build half0122Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0122_source_check

private theorem half0123_accepted : GramData.Row.Accepts ⟨half0123, half0123Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0123_check : half0123.check = true := half0123_accepted.1
theorem half0123_source_check : SourceModel.check half0123Geometry HalfCapacityData.lines half0123Rows = true := half0123_accepted.2.1
theorem half0123_box_check : SourceModel.checkBox half0123Geometry half0123 = true := half0123_accepted.2.2.1
theorem half0123_geometry_check : SourceModel.checkGeometry half0123Geometry = true := half0123_accepted.2.2.2.1
theorem half0123_role_check : RoleBinding.checkInput PartitionData.boxes half0123 = true := half0123_accepted.2.2.2.2
theorem half0123_source_rows : half0123Rows = SourceModel.build half0123Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0123_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0105_check, half0106_check, half0107_check, half0108_check, half0109_check, half0110_check, half0114_check, half0115_check, half0116_check,
    half0117_check, half0118_check, half0119_check, half0120_check, half0121_check, half0122_check, half0123_check]

end DiskCovering.N19.Hexagon.GramData.Block006
