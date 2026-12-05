module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block021
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7155, String.intercalate " " [
  "g kx m8 18d 18g 5b b4 @4,2 5v 5k 2p 0 32 1 1 gjdgxs 1 18jxh5 22f6m8 1 1 5yc1s 2 @9,2 2 5ynnj 3b2ozk 2 akz6e1 @f,2 @c,2 6 @l,3 @6,2 4 akn de94 1 f74vz \
89oqgw 1 3ghr 9awbs 1 hpohv @f,2 m4cin 0 1 5j307 44ud8g b 2avtep @9,2 56hj1 117lb4 4 @r,2 1 1 0 @3,6 6 1 gjdgxo @9,5 89oqgu 1 1 44ud8f 1 3 5ighn8 1 b 0 1 \
6h51ct @i,2 2ik3v8 @c,2 @9,3 5 @f,2 2 @9,2 5 @x,3 @9,2 @10,7 @6,3 @1c,6 @3,p m 1 gjdgxv @c,7 2 @3,5 4 0 1 6 0 @26,4 s 0 1 30 0 1 gjdgkb 0 1 5x 0 1 17 0 1 \
i 0 1 a 0 1 7 0 1 5 @10,5 3 @1c,8 @3,6 @2r,t @59,b gjdgxp @2x,7 3 0 1 8 @2r,5 4jftrc 0 1 bzxn2v 0 1 14 0 1 d @2l,5 @2i,f @26,t 8sl06z @8b,1 -1344xt 0 \
-37g11z @80,1 2savd tro8w teedv @4,1 b1qc3 @a,1 -2b4tl 0 m 9 @c,1 13s3nla i -2yo9ugfj 6504b27k r 2h6ybnap1m5x 4kh32idnvtog 10 4h1wf 0 j 19yn639dz \
yc6sr9kvs s -2b1ddw87mnhyv 1f3zjkc1430m4g 11 -3jhmmame6x1j 0 t 4k9d4rqekatke2n46iisd 62khnw326pmkwzcg4gf7k 12 -prkckpu611oaapkko3c7 0 1k -g3vem7jqo4yv48w \
3o5rwxhj8418mget 13 -1jg6b8xax9cubf3n6i5329bi791xce3 1vgznm64mfskk5pea6hwmjidfduakx93mh 1l jnxqol362tzn1agm2qtgbb3a9fp1n8w74 0 23 \
-n0nj8ipg3dp2s0xn3frk2c9qtyczphpfk 0 1d -3dy9t3bls90mz3qwyvljk566u45vlhxfw07qwlq6fg4rgg fuodavx9ptq5f30ic64d1w1vwrm4zzo00rohxsrnv1digl 1m \
-xh0kdxkwhuda18nss8ifa4vgby8z3xfiib0kslisf9s8g 0 24 -1wfjunpwdk8yzcdob90crgbdjjyxd3j9i5t8bo7wwhs 5a84fmn38lwpt106421gcmommx7dnzw00985z9l7ycgi5j 1n \
-318embj9dhdo02p6e4g0inij41vf2g47wvjpye24ipr4u91tkw 508jeoc9c82ejtnnc2z0yiong0gpeqvducds4l0nbp7e6iu8g5d 1w \
-7sslirfekkng3lggt8eit8hbvnk63heir7nzbhf52cy481azq73 k0y5mpd1cw9m7amlcbw3u2qls1utmzhjddj4ic2lastkq3cxslg 25 \
-7pg63hjukygyxkrtf714ivwjde0bqud81i8l1ui8y70l7udxn3l 0 1x -7ev3vpxyjksi4c5f398a8huva5wjt39gid4cb7a2brh771fn229k6rf3cm6io \
85jynzqohjli9fv9us36bxeouxrdo1yggmmz2j21vfn5ssghcwybhggg850et 26 8mfpcnaa49ir2likhaww6uap5zvux05o2no1763bid5fbgk6zntvjhu4im4lc 0 27 \
-1lbvybpv3tuhs7xir2m4f2mexlsuc3ymrp2850odk6o1rp0kjralg14l1u2dqo5h3pw19 2mqn8gugcljb0m2envf23v0ws50x7wpypfzf9nvcyae3ccopj5njhvwl604zsb2eokkkd jw1tsn @21,1 \
66ii4won 10jsok31b2lfk @15,1 8rhy2jqpjfigkbnk @14,1 e8iyh9nf4g4z2ojg5ezy1ztkbrtft22ry8 @x,1 4aiaawv0rpj72436l4jjmyubv9kndondxuloaadcnbwkwzk @q,1 \
1tjhksi63j7tjv1xvnvdqczqzjy0sftmc6rmqc8ns0w2i5jflh1c @j,1 j0ofsxwfg741v0j0ab3yybwriz725jl9vaqq6qepu00n14rxiysiac912whudc @f,1 \
6vt5pouz4l3vqgpfv26anm8gx1crbntd3shuwfgp6wkybkr5ngb44c72yqdp9rr9ov4mmtdkw 8uif0vsdz9slvywwzww27z09g7zcg9ha1ja6vkm83s3k5alhtdcaoymoj5288aj9zecjj7b1etyb \
jzshgf82yf6ipdcozifwt8iqt79rfsl1yh4q730y9cvubw5cq04yom4v97mi4e603b3kq83jn2ultkhs kx m8 0 1 -8onz89 @2l,1 1jxaab @o,1 -wgunl 0 ryn55 0 @cg,2 0 1 -865xep \
@c,1 7yqz 1hl0g ekn1x @e,1 2u43ar @6,1 c5i9 dpts 1inwp 1ivb4 0 1 @4,2 ycp uv4 we3x5 @c,1 -130cxj @bk,1 -1jdjxx 1njchs -77imoultqsh cog1e0d4mw1 \
afhnsau40lc 0 109i6w6xgegngxcqz 15xr6aw30ot758irk 30sikoksd7dyes28x 5torvigf3g1zq6lts 7nczch0kmv2gsibyp 0 2xbhlz2kudbdyp8sg 51biygyna0b9cmrqv 276d5t @e,1 \
@dm,4 @dw,4 2v 5k @a,4 5t b4 3t 1 @db,3 cgi0pn @d5,2 @cn,4 @dk,3 0 2 j4epf 0 2 hujd4l 0 @f,6 5 1 @o,4 @ek,4 h0m3z 0 1 2anf7 @23,1 1 vr81 @1q,1 1 pcy15 \
@10,2 r5mip 0 1 dktbd @o,1 7 bpht ntc74 4 9iqel @f,2 4rddv tro8w @e8,c 4 @bz,6 3 0 @bq,4 d 0 1 1f 0 1 gjdgh3 0 1 bo 0 1 15 0 1 g 0 1 9 @o,5 @bn,1n @3,c 7 \
1 gjdgxy 4 @c,7 89oqgz 1 3 @c,1 @2f,5 @9,2 j @9,2 13 @6,2 1vwwon @6,2 engk0h 0 1 2r 0 1 t 0 1 f @3c,5 @ez,6 2 @16,5 3 @1f,5 @23,a @i,2 @3i,1e @6i,4 @i8,6 \
a 0 1 z 0 1 9do5km 0 1 75pb8j 0 @6o,4 h @33,5 @6f,6 3 @3,5 @6f,1n jckdjf @9z,1 -15ahkd 0 n1w6b @p2,1 1r56p ilsnk 13cg77 @ad,1 7enj3 @oe,1 -fzgx @pj,1 q 9 \
379gvj 2aoo69c i -ttu97ejp 1f1g973eo r 46ffvjuehstd 9hv6c6jpi6tc 10 990j 49u892y2h6o 19 1p5qk6jz9s5xk987fazqg8lm6lud esktd7ee2tttqejhv0np8d4xo2ayo j \
z0lbytgvfovdb 5w64j5nq7zejk s ws4l3s6w23i3xdy85 5hdjagrnllpbmzpfk 11 -6evt60tfryb cc3gejq83ltz6qc8 1a -wyd8jfphh6vwtktnz2tqqxcf7znmx3snz \
1phvq23fyr5yqktgfwv0zohdwlkqa30um8 t a73lk70qt5scs9orvub6z5yz 21mhd0fkcq3fuzka81gj6puww 12 -5br1j6s3u552oec6k857irb d934i2sv399c22xiq6kqeqg 1b \
2mjexea9iq3k8wdspfm8cfp9nu0eb6vqknknit4jd 762es1o4vc9nqrm0dr1z7hkk1nntzc3c83yzyyg34 1k -9a3fiaucimc0ggmd4pog oqcwldz0an29t2tydv5j 13 \
-s1m1fr2czgsro3oj4ok1rwa1xqfd5gd86950o 1bwtfkzkjyxxnci3b9w0xjtmk8mtjeor3m5gnt 1c 1n9rawg0o90qnzfbj0zoulv91t0fgjs4errxxlfbems5hb5hhy847wg \
2lartybc04rpjc1x4zl48f50mkfqdo51qhei8sy0y9rvty4bg61w9l5 1l 5wg005qh8iw3b69qktzjlqyxg9aqw1zqfixa8 @6,1 23 -zma2xwaaug3um38yli2arnvebq3jmkj02lukg 0 1d \
88n8747h4490m3n02rzas4ih7w40t7g7fh5iv489zjee32oax2iuwb1trk6cdfeke5 106rpvxmwlvitpuxnlq1y8p07yya45vfdkxwmdbdprp5jzfc90ez4eyiix4ivpdrcw0 1m \
-jshuszc9bp679hw3bcegn5luu2zz8v41yhxqcu94j98qvkq 2m2ueotwxfirjvyv4brttfit8xiegnvrqj1xlxvph5c6mukr 24 -a27tbvd1nwmbqzwir9k2o3r2puq4zvah20kavvwwwu22xkn \
vcy4w9yz5696mnmdfx9xt69qz64tjyl8ucn7bakhps27m6x 1n 9pviv4vtfpxwaafui6mipl9lkv7jywz6826eiemx6m4dkz0zvoodlo5hrnm1g0h0d4m2cbg34bghfv7tfwlojt9tervle6kn4 \
ry0s7r5fcvxiu7m43hdnzuupnjugi81zc6x49xo08sd2vjot8r2qx2yzw2d05qef1ppivab338hrz4td3qgwk6616huemcqgb 1w \
-j3cv0ze8h2t2rsgj7h89vy86an3pqomrlj4wquns63c9bv53rfwyt19sf8tfkw1jd21iu3eib6nvkqtq00g4ltw5nqx5wfls0 0 25 \
-2dbxlt2bpctku8q31wwtr8lf0t71wvs0r71wlnlsesfmemh0rq4dfn1ijbrpcjsnf9prxz83b0c85pz3y5sx3r79u6gdkao 0 1x \
-1tbh2jm6r21prz5ajdawf23qpyxjtfsmmwnr83i1471e0f3tp2cn5zn2n0e012mc6onqcnxaqdql27xm2jjpcwrfz963p76m6c66k0wjc9 \
20ae04y5k006oo949qq9ibnfbqcbardghm93fut6v4p0hthec7g93yy873zjoixyldioi2n262y4ozsmdfx4zjw0rgwwn3fqr49pcqlenm 26 \
10c8m3wdosvceqxokwix9vbrjqp22p8ohla6aeepzs9qux4adpz2u7x58x14uft2w0rj3z3xex7w6zftwox1yx49szwkyofttoyf7l2n1k \
105702h2s003cc4k4vd4r5tpnv65ndoq8t4jpxelfkci8wqp63q4jzh43jzru9gzaorc91bj31h2chwb6pykhry0dqggbjpvdk4uodapbt 27 \
-1qn5m8gcjhhe87fv63jicr6scpbhr9c03thb82mkdipw7x1d2gu7g3h9c9gyqfjbzgo1sjx2d0serl1xcgif2uudmenzydsbe7le0t6vcwrq7galc \
2vgujw3v0w5qf2qa21pqeafw5uzz0bo6jyopg0wwozpbk7ctljbzeep6xfk7nfkfry44fah21w4rxe3a2tzrue14sts6nicni7a7mwe7vjgsrbezd 561ie3 @29,1 1bqktidfssnz 23yxepgdo1iio \
@18,1 46ez96s4r0py5bv3ukef4 @11,1 j6kn6n66ww118nensxm9i1wn7itjyjhe9n3pq8 @u,1 rrs6qa779gfeis07dbkj7w3eue3ki0z8hcryo1wnnvr85fz4 @q,1 \
cg99zewi8fmmyst4aail9cm6ozzlrv3dapjzjtyfcgssnzb64giurmz1url45fi2ybtgaqlhaklidnic4e67soh04pf3h337k0 @g,1 \
7de3oivsdr5thqx7iqjkaa1wuu3r939q2fxheuz7qj8k5b57659cjqoypwa4e8klfvzweewrwspt0fjz738s1lp73l3zgcqtpx4rb7ta86tts @f,1 \
7mlv64fxvtqowu4rodk1rc88rmasz0wn3c4a6euuaa7n494ts41bh46g927c6u137kyj7zltxvj3822go5n7vedudya6iwzvsjep3j6jf1q6g1kwzw3cw \
4p0gtzmh6lmolabxkr3cb9d44qp1ivkaewkvfrk9akflco2590e7b3xw3aafzwxneuwxx4pa4ezyhy9gymsfd6dh0n6o0zneaguirtmqtsvrakhz3rnj2p7j \
ax1trv9m9oygetjoxvxfk80waazmbsf490ia6iuhl9vzvwmugs2h5nda78na9g1ptzxglyjhrafyu1lsvdr6h2pj9d4ceikncob133khd0733hjrywpdbx8fvwu8 @gh,6 -7yqz 1hl0g -182s0z \
@33,1 -7yqz 2z60w @gh,6 -1jxaab @a,1 2ypoj 0 x04eh @3f,1 @gh,a 45sjv @du,1 @gh,4 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk \
5amfffguvtmkerf 9m6cnv4zsomv1ts 4oa3ztjc4mvu14b 3ugxv59749uqtj4 1izrb9ovcd1r0bx 3j2yaab8l7r1lua 1b1q9l @g,1 @g7,4 @4,2 kx m8 2v 5k 5v @hz,3 5t b4 1t 2 \
cwml 6uww 1 @ts,3 538nx @u7,2 ik15uj @u7,b jy9dd @6,2 6n6yn @i,1 1 4gmv1 @gh,2 6saaf @28,1 1 7q1sh 0 1 fg3k9 @g2,2 4f3td 0 4 k4hgj @i,2 a215t @27,1 @ua,e \
gjdgxn @9,4 2 @8z,5 7 3b2ozj 1 gjdgvd @f,2 l @c,5 @95,6 @7z,e x @vj,9 @uv,3 @v4,3 2aidzp 2r88tm 1 xfpn9 @6,2 j @c,2 7 @l,3 @vg,2 @v7,k q @rp,3 2 0 @x,4 \
gjdg62 0 1 qs 0 @ce,4 4 @2i,j n6hkqj @4e,1 -2g3kqr @4v,1 2xwrzx 0 babnt @4e,1 18j0wh @6,1 w5nd3 0 -8ze5 tro8w q 9 @c,1 2qb75je i -35l8nb59 4urwpugw r \
87gspp70metp mkxxro6k5ngg 10 -qzqiv 195vvjcd4baww 19 5nipxf563yfn9fl6fahp0yazi2yv 1iytpm4fxt4cm138lo45r80focx5kw j gw5m9d143tmt5 2xna4ixysqkzk s \
hkni32fndjsjrqmvz 2qa34bsq19mf3mhvk 11 -6wdoxl4kdjkn rasv79z8co8708yrk 1a -hz1objmklfvb5o36lld1lsl59n8uyxpcq3 x856oixc2gkrlbf53qd3p55errim29kpfk t \
76xcrgeokbhtk7s534gaen 17pmthldy3azc0nusulraca 12 -o0g499neix7crsrj54m5a29 1ckhcrjrhvo79cqi8206bhn4 1b c72yq8s27i7cocqt658zdn49lzbl6a157rj3xtll \
tk0mgr2as1y97mvbrbzxodvcu1fbv7khat7dfzat 1k -4tbi5typsl3fwkiv5kw d1vudre2ll2vytvyfs1 13 -1weat1lq2lexckdjyp7o07xym0fg9o8s0j3h \
3r0045ztejdm2otz3ij9v552qoswgb953iw4 1c 5kpt7uuwnd309mqnlwifwtaitxw0ysc9dag4xtre0fpuh2d0um7i8 94lzc3hqp4de533y1pfy9pechrlemveo2jab1btr6htwq9k22hdrh 1l \
3riks4eua0jgj87txwsxqy3siyu7d192ark xr011hycmueio7hrvmtgsa9oo7842ta9vq1 23 -opn1g8itgyfztzjhc11rf3c3iuwpoxg9wcg 0 1d \
x4tsc2w5lpc1ppuuc47e1cjn21pexwqhi17p9084ga169xd60ct910sk3ie5qx32gr4 479kooznfjlp5p9is3bs4tsgcy11uoel3o9onq28cnhk7qmmwp934oxfgwenak9x6jot 1m \
-3f3gqhtp2anmrcj50y16cvbb966xnv4vjd6325ykffdosolma8 fjaefj6zt9s5hfced5k1egpxk3eaozkzkp8rd82lrockjcccgp 24 \
-4jw8e9rpt1j5ol8f7d4dexl664rr401u50tvwu1j92sa3z1wu8 0 1n \
krk98b0262rcya69x1r71tv92x9d1dcezbmrso9eshh45g44w4vbw4oawcj0e2v5lfkdgcopvsjqq7vbj8ut1rut1byjvi7fo64g \
1r64b7536nh5rh7bnprvccp8w6bcvojcoxwerbl53tq524ujbac4fyh9vmwg2ff36r2n6dgc0zyje4ux16obfcqxsp7c4ctn2racp 1w \
-166m1pljvw1t709szuxwi03xj52zrgxlaa35gzgleok9d7tuuyjov78nf33c54bbkm3kkiz80m3dc0a8ftgoctz1rgni2ha3ff4lc 0 25 \
-575ar0jsik7z2cdl1dtm2d15qjf12s5njoqdviwfdmlk0os1yi8iva2k2u04i3hk63qr3nidtve6sl4nrdjf13ggbv2145qb5s 0 1x \
-cqadywav4vhm0ib03th5e9l7i1ji6ftynkq5ktprktr0g42w2vg6ubplzzvwmbbdsyyci66m8eprnxk0mid16jyhhb1cpcg2fhnm6as6fpn \
dtmy1v6r4zfu5gfusmb50x5toymd7z7t2sb9dueqcbi2u5v68fpfj9jhxomoisj905u06i6x2fu5bz76dtrlc90ggnb9lcx8j63l14v5ry7 26 \
6ozgd0th917174g7z8kkeezxi4wegf6a8jizsd2xyvyflwb6lj6h06dppmlik1x5mdkot9qdpcypqhpr966ne1ucyy9y9frq37x18ckas8v0 \
6izu2vq6tcqh8krhjij9dfnr0sck8rmoqbdbfjcyftfjc8rpxzf0c3i7gwmpkvh392r632l9m5h8inme0j212s97rv0bj33p11voxjapq75b 27 \
-p0c4141l6idojboejec700hncwby8w0p6pv3ilnv1oz2cg0os07aj302sss3f4tz0nt7ofjjpjq3u1xzj7q4pm6r8upy83jjj2tz9hv5i7ov8xtp40 \
1432p8enwd96onvrhv48oceu8ccu7kb29cgygve5wxtmrhuk86ngdo5kia6308inkyz1x6g0hm4es75t58wvxn8y4490aet57w3hcxqh0y4ykh307zh 1d5lkrp @2d,1 1nfcg1nltnyb \
2ibrr2oq8mlts @18,1 2ea50e3zcm9wkd8c3j7k @11,1 be05vsb3zmnvocwoqkcfyh6w1o6t4lvbp5og @u,1 4533c5danjwhcgs0sm4zs90d4qfurbdrfltoanp13197k3etvr4 @q,1 \
ppai5icz3n38qqfkvj5rr0y4fr4e1ben2a9nfqcqvs4b3e7jrdoxzrhwjtx2sxffngy0aewpml30un6fnw8z04kt96shurpwx3f28 @g,1 \
1bzrpcudfecgevolxtro9j2dj5t1g66mpjmoob3k18bncwjgnxrtlhrdzpa44omxo54t9gsqmvfth8qbcpoyj8mv9tuhagtrrhn4xalmdcsnk9a8 @f,1 \
2x0tcxz5wfi3y3zmrd1tuxj8qkdt9h4hszffs3mad5hqptl2p321z9nrtobzw1z9vdv7hhvyx44hxlzzyw0qp991t0ci74lzbx7k14vrga37nqoyo5aj6yo \
x1p7vthfy19e2794dnaiv8u0g3ya0d94nt1jguk70onj4605a4gvjqdwqlbxjan125s9a64hq10nk4rci5mp6tb9hqnjl6sslqy5qlc1u96tqhuhou1q8bagh \
244y9mhgjnb4lpgxt26j198xmlc7red8anxs2i5rscwr9qq5vgpihgfoeqt4awmyyiwfvnolol1z6fikqzp3mzbe1qrdy2ev9anvgmiww193uxijxs7ta956jpz2ww @a5,4 -gfmc6v @m,1 -2bqc8j \
0 -4tyn3 @3b,1 -kxl25 0 5v 5k 0 1 -feszlj @c,1 -1gqkc9 0 10nnt1 0 3pmk4n 0 @ab,2 @aj,2 0 1 @af,2 @8,2 @ah,e 29mukjzed40drwn @4,1 @ah,4 @af,6 @4,2 1b 2s \
@ar,4 5b b4 31 2 72ryd9 @a2,4 @q7,4 6o3kn @ak,2 419lqf @qj,4 @ak,7 c5jtj @6,2 es9lz @f,2 2wifv 0 1 ghzkj @9,2 5ecmx @an,2 lleon @6,1 b 13z89v @f,2 27yfeb \
@6,1 @ah,e gjdgxq @9,5 89oqgv 1 3 @9,2 3 @6,2 f @6,2 10 @6,2 gjdgr3 @6,2 27 0 @aq,4 5 @o,3 @88,5 @u,3 @10,3 @1i,7 @1f,6 @3,m @14r,a @cw,6 3 @a2,5 8 0 \
@sp,4 18 0 1 a4 0 1 gjdggr 0 1 2d 0 @12f,4 e 0 @ms,7 @t4,6 @12c,15 @3,9 7 @1a0,f v @f,2 89oq5z @c,2 i5 @6,2 11 0 @14r,7 5 @u,3 @o,2 @eq,7 @3,3 @1a0,s \
ces7ir @7t,1 -10rnpr @7y,1 -38aujj @4,1 1ijq8l 0 2p5fz @a8,1 srmh ntc74 -2i3sn @a,1 m 9 @c,1 t9hc4y i -gy0bjc2r 104lejfr4 r 3r4rhkb648oz 6pzbv9mp1ji8 10 \
1wvn7 2osj5b1vm7sw j 2wlpsdxc1 1vk7xbq4w0 s -2i8x50hdbzxv5 11pkqimtcfutc0 11 -16wqlp18ewdn f313enixrxxc0 t 3ay2jzh8410otblvdpogt 4oik26kirgxmzppusuovc 12 \
-n9l7p0aqzba6lsc608iv 0 1k -mu5eiipp7vrr3qio 46ye552slivc3ijvv 13 -7ecugyw601smpuc15wma9xk7h9m6jwpj2 gp0iw3v6z3xa0ufif9s2fpsmwi1hvdsosp 1l \
4m8iupa9dkrhj9j6xlzamu6jw0i57scruo 0 23 -5vuydhyznxipl50ba238fwtlg8s4vjxmo0 0 1d -40hthgy8wrjhfsvqc1a35cpicaw5jw91r04hai40pslgsg \
iae4xjh2q3pmmnoedtajt5vgegg2re5im7wj09t7mlltez 1m -19hd0em0phfr3e3mufmq3mfu0ne040tuj48jd9on2gmngw 0 24 -r9219vy1e1jrurlpp6yz7h36z6uisxkk7x8fag95v6phc \
3k0qyisbj2pzeelqsop1uo546t74jbr2mbjbp1wohe78pwt 1n -3u773p21ssktxc9wcgs64btxoky68do0jeyuj3o17i6q4usyx8 \
5enso72qi97xzxszwhob4gebzjorh809zcf4ho0l4k5emk65gi3 1w -8dr9eemlg0e1pif5grktj4yoienohvisbcn1nu7lwn3iyoqxvch \
lmn6osay10vrzr7zlyp8htlby6r1ww13xdohyo2ci8lmi8olu0c 25 -48clj3dkii00u0qlecxe6b4eqdiytyoqeg49bkljwdzpted5h2h \
atblce5h0ifvzvlzszcm8wsnz3diyg0jyou8zc1694at94cax06 1x -f8brhw2y1ve3iob79idgv9vewu0vthzx0f89vzdvrpps97kshsqdzmbroxt04 \
gj0k3t7pjho4ptp8cwxbs4pb3b78clhg2973zymtv0503hpb831zbwqvxy24b 26 3hb5so3mvqh8l2cfol22kxrie8qgxjdhxk47l4zu5g1gyh1lzmieooc69qwsw \
3b040rfxwp4tqrjg2kzgr8527v1g2ip37nftllbrklmlmaqnuf0e9ky6dzm0v 27 -cxov337h6f5k7b8tzv7dqeifsv5h4dasx9z3k1esygaupqkzo9jks70jikfgm9engsia \
lloulf4x2oxtwldvc2knnjzia0qytlov3jpk4i9oamwds6cnwyisicrkuk9h5xuym0un 2xcj7p @b2,1 4k6amaur qvxbh2is660w @15,1 crta53pefrzi3hreo @14,1 \
3npuvplm0xbehhrj4y8sakzmcr4mcbwc1s0 @r,1 128aqf3n1ao5azluc9464uv7opvd0mivuddgnu6xvuc05vr4 @q,1 23m5i3jjx3zg2qoqn3x2t9uyu1q6n6sw4k68xbc61r49jbsft1fk @g,1 \
87se1y7eokos3bhf323mdos4neqq4x7gidfv40b0zorp3js2f4bjvhriaujx1c 5ef7ncs89o8gh5cgu0n5wvzvki6qpef7rvxe14kf2nq3g1l5z8mp4l6w7n2dahgqni7nr \
dyalg38qh7ci1052tnnl4j6xqhuxddjaxsruopd9sv398jsx3jb1d4oatiyjs3rlefjck0mww e2jnxq7lwurn97aeyqpi5dq860fnbozgi5uwjqdxynycs1kohseu5nk2u8io0liy771pjfld33c5 \
vwvoknxlg7d42q4m6g94z7i59syw589ibpgkyhy3qodeqnu7mfxdtiebjjnnpeegv9dc34fihys63itc @oa,4 -7ru0x 7fx28 2bqc8h @2t,1 -3gg9 1uz9k 11ogb evu4g @e5,4 -g7qck5 \
@a,1 epn27 @pa,1 48d8t @12,1 1js5bd @oa,b 12u5n3 @3d,1 -h8oqxl @k,1 -1ixz4d @3l,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts u9y70dn0twzmdxl mkfy7z6556cfft4 2wtc3xf2nakudswof @7,1 2tawht @y,1 @14r,8 5t @1in,5 1h 2s 1h 2 \
poom6n @db,5 4nsld @dq,2 1mivwn @13f,2 @9,2 7 1 0 4 4e9f1 @db,2 9fgn5 0 1 9g5gf @o,2 ditbv @de,2 e5c3p 0 1 72odb @f,1 7 5ox9f @9,1 4 y113 @dk,2 ivxe3 \
@10,1 @1ih,j 5 0 1 318e2n @7n,2 agwort @mp,6 @7z,3 @7q,a 11 @9,7 @8h,3 @np,2 1t @o,2 44ud7q @1iz,3 @x,3 @np,6 @13,a v @10,9 gjdgw1 @l,2 a @1jz,6 @x,a \
11n4bh7 @3q,1 -210agz 0 12yf2r @3l,1 t1v5b @3k,1 13hmad @8,1 5uqxp @3i,1 -3edll @4,1 o 9 25wu5i 149n6hj i -1phyls68h 2rfd8gm0w r 2v5huqnct5d 70d23nomlfk \
19 79051juij2j0lijdpo237m91g5j7rf9 16x8syz528e13inctwxrhqyi9izwplvy8 j 2yo0sw465ryfnn nt03lbl93ozr4 s mff6kckcxny1n7hv 4wmcb9mnpqn0qz28 1a \
-4lrax2hrel0djqob8hajilhk09vzu3xcrgpn3 a9z4g4zjg53znk9vtynvksa86nz3xsd2dawhs t ta6dan125ay81ew7yy3ppf5 65abod76hj3z6cwp1h0o9xw8 12 -4bbhxhvr56vbtp5jcow \
b1xg3wezfth04j2ca3z 1b dogmli9n5mg4pqb13t330s3gri2zt1yx1danro2b60sx znndioav9jhdyjnbtb5e098xas1sx9x5u951vxyi5nrg 1k -usiqmcw1eetjcfjx8mbk \
2alexd57yt781xughrjoj 13 -1v26jieref66o1soz2j90kblyz4syc4vcljwg 392danj4t98ma7ffj9t6c37fxkr3w05bt076p 1c \
zg9j368n57z4cvmiqm07qew2ilfyfhiyo8f2f2zksd7ux90ig2m5rmo0 1ibr0vuxkx28a25dwwn35yoir6bx435t3hymjvubzbwlnfd164vjjn91d 1l \
dx4nvz6pnkxfzjve610mx5c5cpce6pk59szk @6,1 23 -2geg2vbj22kvhmeqc8w4e37zkopnpyo0nltkw 0 1d \
1fj8m9uaxgmlfum2v3tnqfu44j21lzdrnr6v4f6rswtm8zuocmpskq7b8bk50rpqb 6679ylytywfmbnlxdt15558mg1xd836y6pjby590usm4rlfe9jhcibmdwzv0riti0 1m \
-pptqlnkcqtg2cp74geg55eesmabetfg7my5ut81s 3fwrk2g9kjwuofpkuauwoslhzdh6gys7t5kq6rdvx 24 -tisxvjmd7i8l5onn7bvpddkzgp0f3mzb6her5n30g \
2kxko1u76exn0bs6mq56ilg4hj3vuq35uv6jn2jexr 1n 1ucshf8f4qp4rc6vrh8zovr9r2gnebqukckh36u8vahri4n0pb3meadebmttdzonl4h40grsvbrjjmlrhj6g4l8cfflv5n9c0 \
59y8c0y72nk1xcjxhqahqs5tnsmfe1uoglgut0kfpxo30quuw68b7slh6u3jx98f44dh6150vzhyqavm9b9lm9sw3szp0ras5 1w \
-3kifjeifrt13a1vhmg5epr2zpoq4kf9eaw7n4ixhkc0nng171fi4ffbi247ozsknequ58gp98ld6rt59j86ca1vktvon37k00 0 25 \
-99qhaabkboo5afs0a2p1bl3tb3z9erggip5v3q7cpi6373jqflqigre0q3ba10takyq8gp26zlp7sp029xaq7r8ak7fi0w 0 1x \
-93kny6urlszga33trhu1z64ejwy93niwo7bj9rkyhdnjt1q32yrplq2yuzreiyxj25iq7puj5wxaf2otjdrq02arw9kkum548e5btjaf \
a5dd5yjozjgz7aahsxjt3phydtiojz1wwlez71qly5n7mncn5xmzh918cmh6doe1bflihpd7jj7qjj3op0yqt9c65ywxi9fcukkcydin 26 \
9v5lxul02qwdv29lz4iorv4r0v7xh7emkbze4dnzytrwi6oj0rt8kjrrzehzuct70c2zjotcrr7ep4nn1m9t88jiow5wwgpk5j39v1ts 0 27 \
-he2pu31lorcr0w8rnbx8gjcl7e9l1s05dhsh7q28kz0p1pgtks6dkz8l155ia0ntlg13mu7ih5rz72p51p7s57ug7j57x73pn8hq8n6cp95fhmo \
swq9xbt889s8x3xqfnktardowuhb3ynt634dvursceyoirnexudm9ucq0axbns0mi39o5nywxerj0dozin6t481vifs4taq5qgd7u8525ip2mv7 @1y,1 @23,1 hcr6i8ruad gnd0hoqznwg @18,1 \
di1umd3fx3lq3kigak4xs @11,1 1a4h6l4peq75n90ow5tgp1ierdm9bduwhiwpog @r,1 qw0zcdy90bmjje875vgs6is0q69f89uzqj0cjrvf28 @q,1 \
26l28b0sog907lmct8ica1aap16ostu9c9srrwghpzit0110pysjz8ho0wprbkl8651c30duxrcfj5zlo7wb1rle976bvocg00 @j,1",
  "3c9h13sdq7vro5ugei02pxgvetnb1pijii30lzq5lprtju6h0tjhl5oiomhy33ceznzhdqb9i2rrq50c8g2wzsr366aqky5xmt29u4uggs1s @f,1 \
253x3t4oh2mzsa7rdqcxmm0odin7vq89mriqf90of1w31yyq8tr1ekaruidd5fdi9gy40jq9j6e6tfedfi7tp2fpf11wbkkm6m3qd4j4nkt31a1e639c \
1akvs9ku1rchqhf629uta46nmxnm3advxkh2b4w1wpr1nsne3rqzgspxioli9uws7g7x7ozqywmhwfgbzjztrhueexrvs3whoqnynnphgss7iz6u0ny9uxn \
31thljqiqevb38n25q0dabk4yoyuv41gql4f4tjaa9r05hxn7njo03vh6jn2i1z84g0k5y9tc7jqbe6balee2ttr14ir7sjfvhsliz0jjrco1uevz964reo95hc @9b,6 -epn27 @81,1 -9bpyz \
@2v,1 @4,1 @33,1 @9b,6 -2bqc8h 0 iy2x @7m,1 3eeuwf @6,1 @9b,a 4lddf @e,1 @9b,4 -gnah56n30x oiv82j94b5 i0b4xiudj4 0 2lz9e81t5y7r9yl7 2te93rii4f2z7728 \
7txs6o5fhun9tvrl e2z9itkim3evzzb4 7ihk71zpt9cg3iv 68mppib31hcot8g 489g3j9lafw1el53 afx1kw78nsv13ucs l4r0zz @g,1 @xl,8 5t b4 @8,4 1h 2s 2w 1 @mm,3 7gbign \
@8w,2 @1dn,5 3 colj 7fx28 2 223qu9 @1sa,4 6 @1dw,5 4 1yhm3 @9t,2 3d3qj 0 1 98n31 @x,2 rxifv 0 1 1xa8r @1e2,2 18cap ntc74 7 5zg1h @9k,2 2ppz5h @f,2 2pncft \
0 @1dt,e gjdgxr @9,4 @17e,6 @1ms,6 3nq8g5 0 1 cvn8dz 0 1 12 0 @km,4 @i,3 @i1,4 5ighn9 @10,5 @16,2 @kg,12 j @1hz,5 1 @3r,3 3 @9,3 @10x,2 b @6,2 @k7,3 \
4h9cur 0 1 c243yd 0 1 3 @3u,2 h @f,2 9 @9,3 @4l,3 @56,2 @x,3 @1ct,4 @c,3 @1o,6 @1l,6 @3,s e @bw,4 @d5,2 7 @6,2 h @c8,2 5ighlx @9,2 1h @ek,3 @9,2 @f,3 \
@dn,4 @mp,9 @1wm,v 171vi4t @2w,1 -jbpwj @3g,1 3vgh7p @4,1 71vsp @8e,1 leyyj @3d,1 unmcf @6,1 -39rt bwo3k q 9 @c,1 2jj6ykk i -3s0u3xpz 5nengtog r \
wk2t5u03p0r 2mm12bxz7se8 10 -2oaff 23otngr6kmps 19 7gqc8xjtg7s56s8s6ogn70c9teyam9x 1cs92fwm2u2vgterknnapb3lufqtpa4u8 j nhpepeki47777 5gkn6bi82sddc s \
q8fcy1rv1ewmte3z 5dmg9sbob2ksmstc 11 -5rl0f8pdqbz odrdrkeizshh05ts 1a -196ip79lfijvo6yihrco5x7yy66xnhkqom8vd 2ru6bz7oifgjq8jk1opzy7fvof81ttqcvw9hc t \
8ujl7a5xraq3p8v0d8gumqb 1l22w4x7no5l2ccj3w4i4jrs 12 -1hpy87f3z9ee0avyp3estfvf 3645s9ufbcb64op27s9093jk 1b 346wjxzwu7p4bt0zzxmnkrrbcz1z9ojimd2mq2fipajb \
7csbak0saxtr6e86byvxp0q8ecd03e2jpo4ouy4sgagg 1k -bc6xklyyuyn748royyo uo0rgqjbfj19o14643n 13 -jfe0nnaoyspb0owwfnw27thwsk8tok50mcn \
12khyxbrvavlxdb2dtrhoc8vejtco675wz6a 1c 5msorv81dq9w4s8xdvw6s5x7322g3dupr78w5qij30mn51kegrho8bk 8y6fb44cj0jy7ebab2gcklg00j8gal8j9yadb6f6cavbg1xjrs7y5yh \
1l jynig8fko7039mmaduz4yna0f5al23tvk 52fhzncuwymuntkjoo3wd65paqzaso2cqp 23 -eakrtuo562cpjems55rumzrrj9miekguwhs ja8zgnvxnfsyonj6wvqu64fp9woc33kyhl5 1d \
39r1b2yv7zhgqvbsb03pglvv4w3s3ezufdn7dza90lkkf75loezz8pgvfqbkwq7bbr8n9 ejabuzxpfontmwtj86ipkbinwikew7wpd4uw63o3su7orv85x9e4l1ifzwhs8pjw4x04e 1m \
-ohr7plh42qszqcsyo50en4zgfw1mjkj8boiklzartjb6jgz4 34rea2sl6g8ikois0eaqgjtlye3ratl79mv2k11kdsyct5f2b 24 -x0778u1lwn9v4btecn8s90svdenw78x2ukrpysy9jtuvpi8w \
0 1n 28dsq3knpnv7mqeqszymgsyaar08e9p75rycbjmw7tfaw13nrnil8nkposioagbel9zkecqlp96iult5sflwbp2s0dqt2yu4wa9xh05c \
6r0bbkqhbe5dkujp59mjsi6nhp1vskn0n8lplixtw9vrq2df0nmdb0e5lfozszinlp4o0dkrg4o89v8j3cqrj2rc6zxfmio6l5so2fon 1w \
-4h1d5atyjkugce0i7f22r1vfp10zcqt0arc9mhyi64qva5ifqepuar7riovpiwzv9jy78rw15om3qiqovjygmw206rxdwyiufo5lbw1s 0 25 \
-blmj30tlmvd0wxf4vcuxqhg9uffgud9ievahxbqo1ttbmfxgbfwyu28wwiyomzqt9oy0e2xtjbmbfubxk2m9q6xyurbda8611ts00 0 1x \
-3u75ll91wve69arnjuk3yu6rgmowvgcm91btjy6k3lu9xtwu32nlpx1240t18v1aihlqtyg77e9j76ut7gkswcx8tqbw638heb5ae6u6vu55qob9 \
47qknb963f59diahfkjn4gazolpp0bei8jvywriuwuhry3bb1as3513dj4zs4ogcbkj996tij99sulkdm39xuk32gbdymjw0bdayfy44qyq7x565 26 \
467dp0yfx8jzmxpeddi9jp2zzpznt60nunjjmu6a9v3xgi5679tpr3xbuf8lpvzpqw8llvvh4i8gc330rl7mfjhutmsq46bvmg0xski8l2bk6ti0 0 27 \
-7iv0twjao5kf7juufqoh114kfp7txk22vfgfgmyd3pbnh98pqoq24ta3r3xxxfphvbrk38ryh5vojjlmlihh36yhhshcisd209b8o8dqwdzumncdk3o5c00 \
c74hnchwhcsy1gmowh49ox7vkbeex5nfdecenky5bj044vpdksremgujsjmdfi046ulb27qqg7h6omva7j347xw6729qwz7wveiq3zbtk1ruxlv8y3aik5v 4krcj1 @ah,1 2gghmn6efnkf \
2c3ky2m7ax8n4 @18,1 5kod7yqlht8tfnpakdmo @y,1 6otysgwbpc2mcehoaflbw3au584mpqk43xfk @u,1 uo126falqsnssidgtn7l5sdsmj0ijl3nmgmrv06jjeppg4pvk @q,1 \
2ncoh13jfwy1ylpiz6fi9v822sau1ilutoqv3writ4k2o5uuybaneqgzlqowz6x359a8gzbzh81sfj4xouoo2ltcfgyuqfnhyaml7in0g @j,1 \
1fa9lbcy7i4gxvguhe5l4s0h0w4e5uvp1lxqlifq7wc2flwj0xmdtv33ymzsixrv4s24ine8vecuvx78r8wku0jsk8hczvgrvm47oi0qlo60x92izk00 @f,1 \
w0u2mfo0n1mb7bngbltch0gijo0l6f898jqkfb2cutqg5ur79eyi0vasyvo5pu9eof83qac4p81bhxrxzedq7fbazykoubdw9nsdb02z7ux23va4ff68f4ohfcw \
d5xvl0d3e89hjp1yl1ob4ifjf4c04az5ub4apehbk1pruzmgxmxs7seuzgxo2sk00yh7rgim51o8oqyxoerecr84adsmcszba69q29dyroh2srxutwlo7yvt5l5ev1 \
uw35yrg3ipmw15x7uzqh6vuonlwmm4bknuihyx0cxcpl8c1gens7xhoz6ineyerr1nutbe9ow324i2elsch7cecyzxfh0hxr3tv2nbzvy9ldx9yacif0ozkjyks4yb8zcw @de,4 -432ypd @35,1 \
-dx35n @33,1 -c2sw9 @31,1 @4,1 @6,1 @10u,4 -7n8gfd @3b,1 -26yks3 @a,1 12tp6f 0 chfrz @14,1 @10u,a @dq,e d5mc2ml6mgdh4km1 b9l0f220hobwss8w @dq,4 @do,6 kx \
0 @25o,4 18d 0 2p 5k 1o 2 aie2sp @n1,5 x80wp @10u,2 9pyxdf 0 @9,3 @n1,4 byxs5 @i,2 7d0mj @92,2 63v8v @6,2 owb7 ntc74 1 bp6or @92,2 nedd5 @10o,2 14s26v \
@6,2 29k4o7 @10o,d 9 @18h,6 4 0 1 1d 0 1 gjdgv6 0 1 p @c,5 @cq,e 12 @c,9 @16,6 13 0 1 a05cxt 0 1 6j83ws 0 1 1a 0 @oa,4 @1cb,k @3,3 m @9,6 @u,3 m 0 1 \
gjdgw8 0 @1my,4 @16,h 8aystz @3z,1 -9s57n @6v,1 -9h6ox @61,1 5r9n 1uz9k bh4pb @8,1 1krk1 @6,1 -49tl bwo3k k 9 -fsn5j 6ahwok i -1xov15sj 3l23nbpc r \
1flh533xbbzb 2w1uq74j0tfk j cou3rxsz 8pws77xxc s -afew1kwe0fet 840sy4f71nf9c t 41rnyfmyxecvfhu2yt91 56e5fokfsdfd6wggcrks 12 -dq5l7rrpbw8c1iio \
3v53mqc1n03labui7 1k -hlzj7026i7z617uo 0 13 6o6p7ltrvm2n1zdprox6qml5onuamq680 7a4z2wcz7rczopyphv5h3p930u38zg8dap 1l 1yfuqp4jlchn90noa1rvn0apo89jo04h6o 0 \
23 -2hq61vysbd4q7vpdsp6wq7vel7d2shqolc 0 1d -2f5xeh25t3k46iwcjzd4e0h2wlbsgtdto1ox2xh 9s7t8wqul0jvl9q1kxcsaveznybtdjzkdv97uch 1m \
-pf4v60g25a8o4un7o03e6pnhwygfp0qck3deyo 0 24 5fpjkbhigs7z0r2w987oo8fpixqcczepv8rgg0 0 1n -8gamv19r8jn2cx8ghd1bcyu2dewz0wt61744pfoy1hc \
bw60rksj9jqkgasha3uj3k9d5y1zppc3007w8rhse73j 1w -4p5tb6a5eu6crm1o6s4mvcykme0r4uv7aozq8qeyfkhn 0 25 -4p2aq71pnqomwvo6abkaf7ctep125nqzbadijw9zc4no 0 1x \
-z8gf7orw3cwmt0p2x253erg7vvs5jg4qza8kixgwvl5vvb1ugookkd 1376ulwr9yummxh5s7s19pbkuf7naf6sx2f6zh79hro241cco1c9oxl 26 \
dtzbzqm6jcwj99u7s7lwaxmivhsshwbx9jxcvh658n06rcy7t2ldz4 d2ea7ax3bm7jn5pxelcf8fuy52jrh29n0t2btqf5x80pcg480g38b7 27 \
-8id2g88vq30dby0uhhwsbqymwh0ww1juw90kjbzrm4l0bn2r7gvhyg5w63q3 eaz86tfdjwwzym0nq3tglxxoaf90cygbywi9c7uv3lcqgri0vmprofbzaimm 4pvfif @6h,1 3j4tf5x \
kt658mi7d34 @18,1 9w2je8re8jioduayo @14,1 1el5g3p9wov3rcly84bpemn4wmmao0799mo @x,1 3cfaaxqxi1nqf6d3tvxo1p8ju5yxs5ugphq9h98g @q,1 \
4ht0wxrjfn9dzln2txgzdmgettp1oqzu6x8t5excblla8 @j,1 2id0i952gf2fws6ekw2qupzaqfmgda9tz8zuznejzz2whzlb4546opog \
75hm3eporyghzb0bv1wqayyu57mi6h85zg94o3xfjsod8dr0ftcvu7nzn9bb ivja6d5pmepiwjr42wdknq861pmkzh8133pkczuufo5r4o1jo9y87xb7jfvzhz9c \
o90s8v56k2vweeth9fra644ufxoratvsk8j0i1staut7cjepsy3a53kx5zs1oocdf9j 1ica6gd19w8mg68hf92gnwznvr7kdqxlyd5k5kstpspdfupu2wvhq7qmvdgaz7luejoc988w @na,4 @1ae,2 \
1gqkc9 0 -1cusp @2j,1 4cgbt @1jp,3 0 @1ae,3 2bqc8j 0 cmk3 5yc1s cym7d tro8w @9i,2 c5i9 0 1qoiz @hk,1 @9i,2 1inwp 0 1fwfb3 @3b,1 -43mlmz @1i,1 -2wfwy1 \
@a,1 @21c,8 sr1of0lr0r4hdkg9 kyvl5g1icelkm9ds @21c,2 bpzhld @i,1 @9a,4 @9k,4 @21c,4 @a,2 5t b4 3j 1 @hj,3 53ker5 @na,4 4 2sjo5 @4s,1 2 n5959 @95,2 @n7,3 \
3 @ja,2 @f,3 evny5 @o,2 75oht @9,2 8p2l5 @6,2 c6lcr @9h,2 5n925 @9,2 5n91b 0 7 3xm3l @n7,2 2183 de94 1 1972sj @6,2 @210,i 2 0 @mj,4 b 0 @my,4 h0bu1 pvw1h \
1 5o5wm6 @l,2 1h 0 1 j 0 @2cn,1u @cn,8 @20u,9 @3,3 @20x,8 9 0 1 a @c,2 y 0 1 4cfdo4 0 1 7uipdn @i,2 29 0 1 e @f,2 f @9,2 @20x,28 4 @pm,4 @py,3 @79,2 3 \
@89,2 d 0 1 3b2oy5 @9,2 r @qm,3 @vj,2 @f,3 7 @rp,5 @r1,6 @qy,18 @3,6 3y7w3h @1w,1 -13iogz @1g,1 2iryd5 @19,1 avbgn @1t,1 rwq1l @4,1 2cb71 @a,1 -58uap \
@4,1 q 9 @c,1 1w8b428 i -c7ig7pj3 l24bh4ow r a8jjyea970r mkggeao3rwg 10 4z7lr s7kkhvc4pvk 19 l8rl9xkqindxgcughqd4vsqsa2ax 48lgbmx449ieqxxc6zwcfmqeaguuww \
j 1qkt2d1ssgigcn bbm8hvbcveq9c s 1zcb3f3lacg4nt1v1 c4tzncj9qeftj6yo 11 -19o96zgxqoil 520huq81200lazwg 1a -fpvwij8hd7w9afkpw9hny2ruoyh716iwej \
rcjx5c151qbsyvs45znz3ggtfqodrx91j4 t vu4zfotntjcbshtdtqd367 9bfypthvxzkuuauzv6gysxs 12 -79b2jo266favdzpkcebq509 nalwsjqpuyy53r5hny6f0cg 1b \
2y1128dlganbezxgywufvjpgs6ubj2usve1qchl23 7vii06rxid2bjpx5bu6ydkidblswd4142dw49xisg 1k -7tep5pqsg18pve5b35c jk9q8ekjfk0x8fczu0z 13 \
-faw0eleyb16fwckv3t3h2clr2mefl536om 14pjyghs5vovpj7x583j0rvlwrjx0s34zbl 1c gwexbgh0o4t5t396ao4smzujjyao4g6oh6ys0da03pk0wmm9qw8 \
qfauqavfh8umrnghy41d7iw80gl8a8x3yx5k2eun8cvdarqh5yj 1l 38bj9jayb0jh8x8ovl2fnihy6va46jnqbk @6,1 23 -vuc0uwl2upik5bpirlz34xz3hw0egqstts 0 1d \
1s6a56dy02cr9w5tgqourskg6gjgbsy687c81cbpotrydslmy5tskrf4xv62s99x e9ibbo7bio4lqihxbd8h13iw34yuxnw7vzhwj88fcbkfpxkkvknq1fpp5ul4exhy 1m \
-142sx64umelk5wpexe9aqspvf0ygafg2ojkabzdbaf9ls4 59v3v2jb05kv1dq117v5prbqtsneamr5geng6fuqvsfzeb 24 -1f2guye73bixju1w46l0hi450jnhokl2qo183e1yuw8d8g 0 1n \
6ke0x6qgutrrgb02beyq33kpkivx3crctk41u9t1xyn4ymrrwtvaohgzlf44imhhm0wa5jxrhoq7coirtzssreck2q22jym8 \
iefq1psy4tjmfeaevpdvx3c8fkkg0m9ekffsev3xt861f6t83xdgbxyb5n74cw97h91qpyq28ltkm5kjmrsrrfr69kl0kwk3 1w \
-4a9irm8xj0cogx7mqq8bp9dhtokb0r76syniqdicxumoovcf3soxrnkbi3i4cwvpjwp3lve4lkp9x7kv7k7ipyuqennzd340 \
64t8oklndlujh4rgykgmn142t6utc7f4ut59gydb9qq0h29qpb4hfzbfpvqdgar2hr0kwnkoqv9uvduujl9l959236v06yup 25 \
-tvv2r6xu423oolfh9sb5l3pn2hpellmib5pebadmzvompm4km2va8376r4mbtuusp1oqzi193vtpffoptc6xisfcga9s \
auy2dzvu6dw8ij20iplrouarei1fy05jt65rzbv8qovw48qoun8j2x0rtvzhbqphzk3dzz8w0cvm768l11ngz2t0qw7ojf3 1x \
-txtansndtqdjh8hqjqxt1a0ol3vvkt3r2t4dmwzg2jpsc9mx5xhb0odd171ueew6cmu45zog1nt1l34gjrmqyfl06hiaemrba7biddlu \
xob0gm571n61x75m1hg0uqn7fbnfcevb6jgotsf7znlxh37wpzy62q8mq9iorf4bx2lr97qnd0zslgppben96oaomjnasb13buf1vjn7 26 \
xhs5feve2ieiwoflig3m2xnxja1cn9tzl7qvu34vzn3s7ulnzvv2x3d5129lhswn9a54xe4b5k8unqh8xw9frh00dpp5khkz81ayirls 0 27 \
-1kf07bdv7y4vkivcylr30e24imr6ro46w89g2quw7aventruzd4k3b87ykd392ourkm67ptgtvpl54c7y9wb3bj6b0hc7c3dekv0jpalalsjh1ts \
2nfxb2fjumr11dn9y3yo6tol7s7opj0r9yw4iqfatd7hx5c8tycsdkk1syw5byhry5hpu8rpw2qt7we9vs2agv3rq5i9njdv6zs6cu1ls5c0e4lv 49ip05 @2b,1 7c4wksn76tf cjd53xxe3i0w \
@18,1 3m1f9v2wl81lvzan7thc @11,1 fqcc4kwq5r46e50tw4jiaiwxbrqs2krs7i8 @u,1 1v4d0uejczd7tx4ltpit9l6f2vqp37ei7yh40fwrs721eyo @q,1 \
8q41wm0pltnmk5bhad0c37arb1o4tylm8eaniyhiryhnheiy00hxwkiu90uexp8r7tcx9uplh90d22lgvrl9v8fiyyi8b4ohs @j,1 \
7rlrnbph4hjo3856rtxyke1tz6c2rhdes666bvz67wyln33u4morom9oqs7agmkt52rbcr3tl6hyluuobc37t73cu98vv8731we3380vv6yo @f,1 \
73uj5icedqihwdc9pdycmhlprxixo6qf4qxib3sb2lsaxjv3o9ok77sh0kwy86w6iz0vfus40pvh9steaasbrj3c4gw99a24oj4lfyoak24mq4kchc74 \
8p4dbkh8sz7vnw5595jyk7kcz6idxehxk2hmz4yv3fvz0a3r012z5p3j25ixp8dv6qg9oy9294hlkh93by10rtmke4mtkjyatz2rpcjq6sp0sus99u33ftd \
k54jre98eheu9b1xkvzq1ejw5wqfufrxtfk2inyjccw2ebliqor59z1oj7h21w3gm4k0nfo6rhw7h8mdaqb19di5nf99v5tmsri5s49xko57oqmkakx0u8nsuf4 @fn,6 @1q1,2 -uyk0n 0 neh9 \
@eh,3 0 @1q1,5 honqn 0 2nhxwf @2gz,3 @fn,2 0 @12x,3 @fn,2 4byzx @gb,1 @fn,4 @1q1,8 4wjxb2ince3kolb @20i,3 5jmrf3 @143,3 @fn,ft @25o,4 @a,2 5b b4 3m 2 \
42vfxx @1hz,5 1x7rj tro8w 2 7dwhud @2g5,b 5s82j @l,2 t87rb @9,2 1gwvt @7e,2 gnkcx @6,2 n3ydf 0 1 3bsv 2dqf4 b 13hd55 @i,2 13h70v @1ib,d 5 1 gjdgxu @c,8 \
89oqgx @2dn,5 @f,2 h 0 1 1t 0 1 cwete1 0 1 3myncp 0 1 21 0 1 4 2r88tn 1 d @l,2 4 @u,2 1 @9,2 2 @6,3 5ighna @19,7 @8k,a @1u,9 @cb,14 7 @i,d @bn,5 @1jh,6 1 \
@ch,2 7 @f,2 v @c,2 9 @1nk,2 44u3kl @53,2 12aj @9,2 17 @6,2 n @i,2 b 0 1 d @1jt,5 @1wa,4 @d8,5 @1f,6 @1jz,d @3,3 @dh,p 4 @4l,7 @5c,5 5 @c,2 2 @5o,2 n \
@c,2 6ugjog 0 1 h2q8k @9,2 v @9,2 a 0 @ik,4 @70,3 @iq,4 @6c,6 @69,9 @66,17 c8rul9 @3k,1 -11aujd @3y,1 -2n4hrl @4,1 6ilkn @5h,1 w0hn ntc74 7mrpx @8,1 \
-68yk9 @8,1 m 9 @c,1 svh5r2 i -9rno74ff htnhbt8g r 38touuqylhd3 6mris63aokxs 10 -wdfqn d9j1kc6ld5vk j 4f7urae11 2s3kkl1iw0 s -yyz05d8j9ozd imgkq2kzb61s0 \
11 -x0ofdz3nvar 89zd7l5boyosg t 9w1v42vqrjqqllv40an8z df3e0sk9ak0eojqgnq6ww 12 -seblklhh9o1jksttqs4r 6pjp0ea4na07c9v8bv3gg 1k -3m15i19he5dd8g0 \
nd9tczb23f0jcld 13 8ixugadef6jn7jf245j3rp26gbw5i2xra hml7gsd3bsryb4mlve128k1kipuh0g1msp 1l 4jy7w8t2garvy415f0ejhoyk6nbezxxaf4 0 23 \
-67fyizhqmaf2ttetjjlw9wn7z8tdgkmmm8 0 1d -e48bke7ad4q7klkry8g882d3oed2hacyiefoubs23gdtj4 1ko4ll8alrfsp38moxnk83v5e33p4g9g5xrvcgipx1ons53 1m \
-4jonsrb7imjcempnl0qli8ug6d4wam7anvb5xat8a4xktm 0 24 hbvpxyo5n8ctbqj9bjms111g7cy8xd9y2zhs6zv0amvy8 0 1n \
-1glicyf1z8ndk4ir9w7kwm4sipgk7jg1g4tau3q6j1ha2sd51p8 1ufl599ppjgbg8glg9v958jkuuquop255u2symn69sr2rhakmk4j 1w \
-q7ti9rw7x7s2ctw2gcauou5oqasw13trpubaqysjkn7197qx5nr 0 25 -qdy1qild65an57nijovi9nsev6d03fclr0xp6pamgixd73rpm92 0 1x \
-l6fg0jrom0nn6i3zhpq1z1cwn08fqzizep6jtmdnltfbm97tc8lj30aldshbuo n7daq1xh45a13tz9t91rmp8l5ssg9rdujep2g9kzovbgaq0hmgn29mcuvu6xwj 26 \
okt3qmorywkhi2wtdu71g3gtre2icq7f36ri701d0gc1peeowo7yt997skc3xc 0 27 -82yi62wtnwpb9kzmib7e5ij9fmcxpxsd1e1hsivlitv109boz28ewsl8f8nxo5rr0xg5c \
dllwugb5vbvwwqo3quwqqgafc4hl9gfha67moz6zydgx6o14qp94dcvn09tx2msoxckgt 2vy46b @6k,1 4i5sab1r qj234od6qbr4 @15,1 21kqdffzbxwccu80 @14,1 \
3hv9gmmlz03459t302ucdpq1hgj61g9x1q8 @x,1 k6la707mfaza0n5cb12k55cprdiq0hn2txg7cem1vbt2hvk @q,1 q17zedxc2g6ue56jxmr690kp8gbo23cxfjun67ab9pb75wnwmvpc @j,1 \
1k2wn0ikq00s8w1qeawz6vopt104o5zljpef6ilz4sicmfp425kmgbkai85xff9c @f,1 z9ckaks5z47k6417latz30yxtjee3gj0yrkj3y1f2ygnqc3luldpwhaiyis92zbk2z69qqcjk \
azwxol1tydruso2454wxb2h40hqyi654bn6k6syre7q52n6kuqgv71fmxpitsqxi16jbflmlpsn \
osr7xyc7lvtkwzq3kudi6st24hesarj167mrb1pn2tk8oodtqe5tt87kaowtekzwful07zio3xeo934 @fk,4 @1ke,2 26yks3 @2l,1 -54rid @2p,1 19s4jd @3c6,5 @1ke,2 dx35n @33,1 \
16myrd @e,1 yhwtt @4,1 @fk,4 lrnz ntc74 @fk,4 1nbs47 @i,1 -bqswj bwo3k -ee4o2z @i,1 @27f,8 3w3zu6uylwumdn1ml 2sauw3gbav078m9ds @27f,2 5zagw3 @fk,9 @27f,4 \
@a,2 1h 2s 11 2 50alzr @v4,5 4qrov @27f,2 2znbob 0 @9,3 @1ke,4 en5mr @8t,2 966kr @l,2 wp3r @ah,2 6cnbh @6,2 3jesj @aw,2 sb9nr @bq,2 ahnnb 0 4 b5b9b @9,2 \
110h 6uww @fk,c 8 @2jq,4 @2k2,2 89oqgm 0 @2ht,4 @i,4 @f,1 17 @1sg,4 @1sp,2 1202zb 0 1 2ek7tt @260,2 @27r,8 z @13,3 erklp @13,2 7ux5v4 @10,7 f2kl0x @44,1 \
-1yhy4b @27,1 1qxq7f @4,1 rra2f 0 6tr8n @2j,1 ic6jh @8,1 -4tse7 0 o 9 @c,1 wmbo4a i -bzoelog9 k4w3bz28 r 1bamnz2xq76x 2zw8gh34c83k 19 \
dszb9iwyeux7t7o1zeetv3yb9pioxu9 1xjjb15ru0r6n2vetgqgdgtgqq6wlan0g j 10hlu1c5wtbsw3 8lmjs7dyygm74 s 2xcb2lccl60t0rpk9 n1jnl0mt2je8ircw 1a \
-13bvnbg5sa8iixqd9ld8el0x4uuevfmgl3kef 2a99pwsu3sru7rh32i1wi8viz1160yx4ui8zk t vicold16rcod1knpap9rzr 9os19to0qw74o7x6xbktkjk 12 -20hhntcsb2dwoxgn77cw \
6s37rnnyb71engxqw9c3 1b 2z3twekycby3o798oas8pfb7vful1qcm3tq62icgfc93 7t01s3twtkkcgdnif0m21kojvfym4003e7z7jujz8h7k 1k -wgnawh2mwpvkqpa08ao \
29d2l7vzfqcgvtn8yr41 13 -2f7jjex87eqog214kgc5kk74e8jkves67yf4 6elay8dnwcxoau1a33ugpykz8ew6gpywlpvv 1c \
1ye5nkuzkcpzdy2ynotosz0cspce84w97nlxeggvl4k06zydkdw55bc0 2z0d2pnpntyt295fcuhb8kyn4nej3a1pkjo7y78913xqqfosg5p6xyuj 1l i7mlc45n6j4dw9un1ymp2jpfy1u48wvls00 \
@6,1 23 -523jko3rrac0lr4bwn583y0kxkph4h6qavi8 0 1d 2uyellgg7nlohbutskk3s9x0jok7tetue9o4qz5ozqv8deu7a3cwf591y1tazffs9 \
la4r9bt6wqgkj1mj97syjkqpukfbjk62q7lzrm7wijzyhrrumpir9znohwb16spog 1m -15one8sf8natzu1y5gmcdru1hwvz81og00ui58g0 5jnbzzx3sqd3oodi021to4r38mgcgrpogxk8d55b \
24 -462dv18r77um0k5f07ijsaxzo8ankvgt1rp9w5c fcvduge4z9bcz3t2rulo0d5scsy6tto1aw0n5xn 1n \
2h575s5hpm5uncywu6d1fm9176tj38gc4jz8gltt9d2hxartgko1lxow6bi831bwd8aozjbaqe2imnco6wwe031nvcvu2o0 \
6xdfwpqjihgcpfaib6nngswe64tsdibjcsfj1r1r7tszn3rr191w34ff5suj0fw09vsy1ogu7jacn0ov4xxtn8p08esclz7 1w \
-uie4qemfor4lj0e12x7mexxw0lxns6sq60s0vhm98hdl1j5oax3z3e3ytphmefh1ma7n11xhom1ebbpewv1cshh7dz46bk \
18095ru3fyuey4tdti469bgayyqflfxstsb7lhh91dqaiwfhh5tzb50lqfog271eve2znl9bomgnenez53vdpa06e6uexix 25 \
-yusj1677i2oy5yr3wt75eyhjrda8wb0sjq1g8uhcjlc9kwyjh2rkn321chiuvkeqif3dcxslx08hxh5130kej4ovtbsw \
ks4bq57mjgd249vixjyyeep6iehd4iym2dal5959nheyxbb93r5o9da9hejl1bo0tneu51eimlv1x22lettgxq30p8d1txl 1x \
-3kq0w9itb9pe7zprz1mcn5xsfh0mqp5a8bmiww4ximqmx19ey0kuqchydp10yzh3t5h7or0s0e3nwe1t9pc2gwwl93l5r6gii749kf0 \
422pzqbuhbe6idjljvpnoenw61edigxwgiu79z8yl1upr14lgj0p69c4kw4ihwal8ls7uz4m8rd1jet3v71xpvz0jgmontivz72stvp 26 \
atvwuh2zpdxy7s93pmqxulh8sq1bbe923f9pwi08z4lwsdsaoe4x0canuvslg4szsh6ozo1h7r5z26vp9fc5czyku5227cqfpvqbk0 \
b8im4slq96mnkfcqgaa4na58rssqcdonfampov5fgraadxl19rquxy5w2gynj3l0ntv2ds1plhm9stxj0jj7j2oyq7a7dcj2pgtwrd 27 \
-6r6ojjr07wrxfibadiixslty9pymvfvsdrfoabsyjrrxiwo54dbrnk8misebb360yu9aqnez4lyo5nww5kp9omauk3my0hxfilaessf1qp61vk \
bhhve9g622a7q06y0csvj9hnre0wetvre1141wa7wk2ze9atdqdkbwt5f6pc1uzxpalhmh6go23kkyow4j6umgqf7sis1loq254tzm3kyd45gd gb5u25 @2b,1 dxleroxfl9n ezh6adflp4hs \
@1e,1 17wg5o0jqyumbt87yof0g @11,1 2ivfg0dij5xub3aelfn02n7kcwnog0kfvc54w @u,1 1zi5nz1b19sg30kajl1ttrmh6ctox7k62y0oq2wpc @k,1",
  "9dneqgk172qsfqd3mn7u8d3grgqmpy3xh7hwgu2tg1m250bmondq7rfptfr84r278vz2cvarkx3hb3yfwg8zlorxrg51pvcw @j,1 \
1gmme7m32qts9gin8dqpxx2nyir8y286s3pj8mr9s6ur5zfyrs90k3avys92n3r2x8097jzrw1slri9c0em9fld2u8t7tfghnp5x1kl1b7k @f,1 \
uttayg6tsx8mu45b89ow76hmvxzz8oegppwcb0tnpnmepl06efbie2k14eb108ep8ejj22lw8opmm4ijvf6qh93s42u0zbi5ng487k7lbeh8pjhkao \
md7gxv7vxs23bs0fewm0ivd3g9gm2qqw17asoe4cpu4r5yswdg4t0o1vjdu2hdgn3ie17nze42icarkmh57k0gvgrzqbgn6wcpg40f721sefdj64b6wnh \
1gcxiyaqhd7rrgq06fspm39l8sqmvjiek5ehlotcikidhsrfc5yopc7q4plcw1mmmxnh809ap2l14r3chf9gbelq5q6d74beo5zy3ixclh5093drow2w080utc @7z,6 @1sd,2 -ypkxj @2v,1 \
-3ldxv @7z,7 @1sd,2 3mzdb @6d,1 50tnlv @263,3 @nj,8 1y9wyv @c,1 @7z,4 @1sd,8 e837wq7fz0o1nwrr @1sd,3 4fzg0n @w,1 @7z,83 @4,2 7v 8w 5h @2e2,3 kx m8 1 2 3i \
1 @o9,3 i5vq3j @7t,4 3 @9,3 ag44h @1w,1 2 17cpt3 @29k,2 @vo,3 28h0j @8k,5 7hcvz @pc,2 5rtp7 @pu,2 v4g7 @7t,2 2kwod 0 1 1rmbp @o,2 s9wj3 @88,2 1gj1 @c,1 4 \
2juo2l @13,2 id9g1 @2nm,d 5 1 gjdgxt @c,7 @1zo,6 1 2d1x9z 1 g @i,2 1h 0 1 fgtfwa 0 1 12k0v0 0 1 1w 0 1 o 0 1 c 0 @2eb,4 @2yx,1n @33,b gjdgxv 6 @f,9 @326,c \
e 0 @1bh,4 3v 0 1 pvw0t @1eq,2 5q @1eq,2 1e @x,3 @9,2 d @9,2 @3vg,f @1ew,1k 4 @273,6 6 0 @24l,4 338b9l 0 1 dg55kt 0 @266,4 e 0 @1e5,7 @2i,c @29,12 ga22lx \
@9q,1 -2iypu9 @97,1 -70s3v @9c,1 4mp4j @hy,1 d6rcp @8,1 h096l @8,1 -74uyr 0 q 9 -s34fg z3ytaf i -97hbzamn hc6iwp6o r 10c8lptxq44n 20kyo1n7mdhc 10 \
-rvshtl0f 1drquvzgjgg 19 ed6d537s5sgrwoicdwldfqkspa3qn 26cg6u1iehkbebdyso4m7zkabhh3xitc j zpa0vt7b1y2j 13k18ev96f7k s ietkbinegxa7zgn5 iedb5gvwfy33g1s 11 \
-3za7jdu0qxtd4gdf 0 1a -1nuae6e3zqrkgyfwl8ioff60uu5xnasg04v 1tuoebra5vbj4vpzcf2hm0b5lmynbglzon4 t 1nlmm232cswcml5dn81xmo 3kqw6hg7t6jt8fm2cl3qmt 12 \
4q98hbvlx7uyccgpy4eqep aq8ojgcnfjnfpau71rb7wf 1b 3m3b04lz7sa1fnlp7ohyai0wjtveohj5lu7ra5o39j 14j6tldzykaaj0o1o3z7i1u8bfew4a7vjlbmk3mile3 1k \
-fnucj6x0xa4lh4hlog 1a4rl3l4e4soazuc04f 13 7ietacvtp4htnypdds43pe49wl8r6qdhd5 gmzex1stm8z9gvh5h7h4a829y4n5rplpmb 1c \
pxiqia1nwujzcio15wdo43na8mf6400ixhfcqjtubfvf0x8yeef7k ckkzh76v5gxt5ta2iahm0tqxot333spwz8lqon69yuggtvh42mb5vn 1l 2pkizg5rgi5avqytmdw55zu27xf48kfv9c @6,1 23 \
-76k86ll1r3j7zqvxtylfhndb4nwj5v7vuo 0 1d -35boie5hn3rxioq1ykalvyik5c575hxiioz6whygad2zzpub42duamen8l08nrigueg \
2n8x7kusa077s0l6br5u4fbk2xc546u6godpjv5c83m0vw6gpef6xxxhqrxmnfx3jxv 1m 2kwm2w3y3dg8bcqxfqq8h6x8v2mhky1bf675wntx9ftmgn \
77bj2y7unvvmahsmr7sz0zj414xbknef5zc7bxks24c4jm 24 32zadouitcnqcj23f3jb09sfy2x9c2fzolq969xuhod9r9 3lnrjh3xbxxt58wbdlwhihrk0kgnsbp7kzo3nyse12629t 1n \
8cgcq8ga8l3flb5m70curzwuvb0o25svakydl4hjlft1p5j5hb5ugxhyr1zdlorzvu5ho5ayxpvt56y4auc9695cq0lyo91o99kao \
p4nkpbzpejofd77plac687536ar60mwo9303iz4axg4buroqxbhpma6n45i22l5ll6fo71zggjgk35pkcy3el8tofd57bvbvfy30j 1w \
-hmzxlq7fump6rwjftxxl264qddg4ir93ew6g02uvlso0b6yv80d5c3l2cjh4iqa9yheptdabz8rn49k49v8nfhudahu9n4ag3wagw 0 25 \
-2ttp2odx9zesjk6jdodz6fmny9bl83v5jrh9p1592qb5qr1s4sd34184e0q03mcld73wnlk60y2uj5jbwnod5350ti2909heskcg 0 1x \
-n2arx1zma8pb40sr1gi9a96nrjmd8qelumdnzigwgj4bbb793oi6mneghf1f0r5fz1yls7yv6sngpe6i1okd0o32s6ttc3l5jmtld0y877xxs \
pj7p46k2ygnr3ter9zi4ad2j0av4hwe75gfkr69zk7bh369eb1lv0x8mewvjcusqc3r86sqqzjt6s5idqrzq200wtui53mfxi14ze2lxn36b7 26 \
5jp678g2w09yd301oa0yu6d8p3h7wkmfhll6bwhdz8adcjzt0g7s2y8mgmi9nx5b9oj7awdzhgiesvusfw7c90vxckjj7iikc3ja07102h7ci \
53uc81b7shqcmd2y973mgh0i79dfas2u8ahiju1zwu9htfnh9epz06nbokz3vdcy2f5g1cy5eb5u5mp9y5ljm006kdattivzi0872tbl4m8gn 27 \
-3g5neo1vvcry0yozujmbxjrizlhuahkx773cgc95rzfxumtj8sb64ylfe2lvu607ud0yxtzalvmbjwqev3cv8cj8zs80uqc8vr41zns6v0rahga9an3o4 \
5kvrmeexs5ctyb4ssqux0psr1bsctahls4dht19c5uqrxjicwymfsdav0izgu36coq36w5tut1qwuitb9mtxfkfwash8201vov3b4twf1wlc222rnbspz @24,1 @2b,1 283o3jb3ab 415xc3af8qyo \
@18,1 8z232vc3hldr1orgmbk @11,1 3crdk579kqi4f4un0ts0273ds2h7vcyczcw p7mcsbrhblko0qa7n9belgcw3z8mi9wh2xopnriq7f6fwn \
mbp6woxmy1nkgrarkbd14wai1lsgwpukfn88ob3nd53atxc @q,1 \
e4nh3k67n95z2ku4pb4yqm3jgdptuddxh0szqsrzob2f1rmm5l84abwuvhy7h7q3wzfxj1fwf7h0fkaguhqqqqm4iu5754tiu5h81s @g,1 \
zpd7rocmkpzsl7vm89587m5l4loxzu4e4i5t2m7e3blcj7ri77nwrgxtd3aidrdkpqrih5owtkhhb7h5p4jpc2opbuwp4jthoqeh5xzhtydnh8g @f,1 \
ethbtds4cqrsnoeme1wdovwii4sejlavjd4fqm7fxayeif5zyihm2jyailzobh6vx6hunin03genzt7i7chc75ekzrkh9ouexqndvy8s8u3zd2q24mqxz6zcw \
j7pviuz47682usuhjdk3n1381nt45rg2he5mwtzvblndknwvf3j8pug85mbvt7vfqpfkyj78fyu5gcwqjdakfwfffms1ib8jsswj6v7emkog12m1khhrx2n2bugj \
16e7ks7mnc7r3kdoa9e627s30g6oet5swxltk9mo1cc9lqzyuyora6m6i0poeryj71ryty1qmlp1l1ci4idcz1e6vdevsos01okas3i3qstjavwyurq2wqsw6oy65rhfk @f8,4 -fke95d @m,1 -1 0 \
gxiij 0 4akar @39,1 @2fw,4 -wvdwt @cx,1 6ll1d @dh,1 1jtynz @g,1 1kqd27 @4,1 @fe,2 1psp 270g 1631 4ng5w @2fw,2 @fs,2 147oxr @3t,1 -gf7u67 @g,1 -1ghv93 \
@3z,1 -izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 36tbvpfg57opp6yb 3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw iheknmucnmnh4y8t ediwreg6as3s56v4 \
1nn3ckhb8l3vpb0a @7,1 bb3l2j @i,1 @32v,6 7v 8w 1 2 @a,4 5n @3r7,3 4xgsth @ez,5 2qd2v @1qm,2 jgyy8p @1b2,5 5t9c1 @6,4 4 7uu4r @fe,2 5wk61 @fe,2 1uuvp @r,2 \
5ihor 0 1 3nshd @fk,2 wy49 ilsnk 7 2nbyv @2fw,2 1adk9z @l,2 4mvvd @479,d 8 @n4,6 @2o1,4 1dm4et 1 5z5j5n @c,2 vont8 @6,2 @323,3 @4l5,7 @326,d @3,3 x @9,7 \
@o,3 @4m8,5 @3cq,3 44ud7j @6,2 @2py,3 @1o,3 @1f,a @x,3 @1i,d n @bq,9 8mr67v 0 1 7wmap3 0 @2td,5 @b8,g 8kxn0n @4n,1 -3mw6v ntc74 -16x1l @4c,1 c383d @6,1 \
ryug1 @4j,1 hthxp 0 -741k1 0 q 9 -eb0j catw7i i -9zv2frh i81mds0 r lrfkp5uf8cb 197gubuysveo 10 -53vsu7egwn gyatdg41ts00 19 59ofkh6iufkuy48rhoru6c5xssw8tp \
3m16ohjfmducs5qlgxxrwe1zag9oxs00 j bwpllzl012q3 x28c59olfvk s 2tvoakk9v0k1pfdjr 6u1wx766a9x8wm4g 11 -6hb5e138jg8cshfn a92vdsr9fevvcx6o 1a \
-28u84ojs7b2obphnk56rgmya8aj8aad569bt 26my90qsxisa5jgszmbo2upg486g3p6dxnuo t 62utsxg56rxljuvgt0n 2bv6794uosxclhw6jyprm 12 -474ao1ftkd423w3wmlz4kb \
jsuypnn8utvh2q3jpp30p0 1b 1cjskoqsx75ufeodkwwj8pns7d1l7kaap529cos5cb 3dia1jpzanmxheqgxypblu5549syh0pz0cmzy9phk0 1k -o3m23s4h1q40o1tkw 1f33mnm6eazrpmcikf \
13 -2bjl15qq9dmlfrbnsgscaqg71j6mq1aiq 570ios5v1hntwwfmamxue9qyq9hnidxwfn 1c 2fnqi124zfg95fwo76ak9akyjo3mdrx4a2vqwltp8fhzb38wqiji8 \
3zg1igibh24e4di5d413cy9p2616j4vujomeb58o05q9kdjbnpnrn 1l 91q8ehekvx9j2a9ceg5qys76ufrmu3nk @6,1 23 -49w7vl2oi2gqah2estgm4poqs82c39mpkw 0 1d \
-7mxcdovtsxpnz0h8ovzwfndftwvo9gw9sdlr4y6h6lf43w4hmtanxp9eeyt1kxstow0d 179l8y7vak5hn3vg4zyy6cthzrvgyu9mq520dtjr72yi6qf2dmpo7h4wb188ss9bul0uw 1m \
-4zcdtgpsaxq8evdorivxggsqn5yplmts1su7bvuiqvllsjo6 1erlypu2wexc4fl4byxnc7w4e3nqs3ryrywfv89n1tf2cfodz 24 -cy0pzhovha8ejgdm6nkytfg8fidha4h06mqxyt55wmyklo0 0 \
1n 2nfxuu8pksn1kns8s45zysdg871fgsau7uxgehc0j6gcmoecox69i0g15ep7y4txe9ovwtnhlwb45mb643262tsoreqkwr0ml35kw \
7vmggkris7y9lx35ife6l8zkfjvowwhwaldazvxdkwy3tlmvdvv2i5ntefeq08x7caw7tdgt17vlqdumxv48w9q2157ii623p0nzl 1w \
-yr66i3jg1dhyk6upbvissg6hzamox3e0f9c6my5a8b6bzvfrrp9awmqdgy7z80yy8m4yn7nj0bl3oes33vjdvkg4x4uanb6efojk0 \
1dwa88ziayqd0utjywphtqkx9ehwpsdtcj3c9na7e0go07h0urxsruzuu7dl8pkiahx01i1afvpw5n3q1ah2wcdl0v8zl72dbeg7xd 25 \
-5jul7gdt4qwaxnp5b581h7aap82asn1906x7ntya3uhcqukea62n0tljtupkkxkb6ctzg5w20lh2wgh7zb9d3l3bti0j7zoxi2v4 \
ch2k28vkqol97pdzq6dgfn8bcmh6g3gc4ru2etjui4601v97ozg6yqypjueb6e4kmh90diblyxh1erxibm9q33e97t8warlbum1zc9 1x \
-aym1dfeivyno83xklxkg2pjpxjwotq00vft64sncgirvneh2s16u1dapatc4s2ebv5uhcj6cy87qciwtx7gru4ub5f7zkizfa3xf9uht2r72o \
c2qymyx3z2igfoj97u2ryx8753syzslxt0emivfakvrb02txcyno34qin268inexmlkxrfb5aq0435cz9hpoxreeo9sza528kjkrfn8swfp2d 26 \
cwk4q7pyimodr48vwzdhwdb0jdjugjsjn5hoi014jg1rf2jj1fsci10vexdvtcdstfe986jvd5def9vi8x99tmiqve7w192xure2ki3e6fdjk 0 27 \
-4kq6ci4zszyutrej10t4ewnx0knzz0wbyps52yqxlz0ukb41zdsis60lzt81awgpwp7a4b6vhclkhxk5gqukhtqk8ympgqhyx2lh1ctz9n7gw74od4io \
7g2b3kjbx2ie7r5bnh2qve50jzxl5by3ac1dx8kwgsoajzx9cvj4kbb419ed654coxqhy6gdk00dzbp5np45029lbfxf8slvbsf7m1epckykyobvvrnd ig8ub9 @2h,1 7fsvj6ofmh 1vt79hsg7b40 \
@18,1 di1454tz2ypo9b981s @11,1 1xx89nu0i4nn1qcl5isp48w2qtzw1sonqww @u,1 d5zaildht8snk1ykq3zt7qx0rz2z57qagq7kzyxrh69qi7eo0 @k,1 \
6ijzrwp3gdmq6gaag2ffamfuhfkffrd6hv8m6vxwv0392ob6v1hvk64w5t3n98v0zi9rq5w25fgqa9zaxghahrbydwjv8ml42odliww @j,1 \
jya37c341yk0ukbul0k2hg2fidrlj1zms7grbt9iqz5dk1airappo5440zijpiuouh8jq0pqn5fggt7rqtgdvjxdutz87htblxgavggcagsbbu2o \
29wpe39wn3rmcdamk67u7lbj63z9gmnf05of95mdx4rf83z5uxmue7ge8dve0vkbvmb3hfz054049skoq8o9j0oxihv7noqoklonbqfhquekelfmqpg4z \
61wo3in8lhjqzn8e6reellvbzw27ca1cpixg3b6bk8ked11a6jtx4cmohwtdwoefp8cjj0g5e8ujw00rwy520yfyfdgivu3qj7ljgy3pi99vxv1tvdizhsb9c \
6byz9tmvhmowsb2v5aavg1907xegk9lp5ejm97e20l9g6jdl9eihn90y2q7b2kbzkgbi3r91d1yle9rqixmxy3w5y70s7v4t9gi695ctrq65bootum1cq0ymu16v \
e55mnvnoesjdxvbe4iuxu7t1ga2aaj60qd74wi5td73pqlhmpw572ey20hmizg1a0wotwxgdj2gsqn1q3ig5l1lkqjm0z9dtvn8ubb18pcpipme6kw8m0jivojtirgg0 @ah,6 -6ll1d @33,1 c6m5x \
@4,1 ugbz ntc74 @ah,6 @oa,2 a7t9h @8d,1 5xqa63 @4,1 @ah,4 0 @2qd,3 @ah,2 1yesez @c,1 @ah,1 0 @ah,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 32526v52h3phm3x7 2ewkwbjdekvey29s 9k3gry4x423jqh5 @7,1 280fj3 @e,1 @a7,4 7v 8w @1o,2 1 2 @8,2 @c,2 5n b4 \
2n 2 jk8g6n @a2,5 101ah @1q,1 2 81qicj @3r4,5 ee7r @343,4 4 1lg45 @6,2 99ma7 @ae,2 49wj @4vv,2 kjiap @u,2 nuo5l 0 1 nuo1p 0 7 2kor9 0 4 4j3ej tro8w 1 \
199utz @213,d 5 @85,7 @8k,3 @xl,2 5 @92,2 4gs14t @9,2 1kioqd @2z0,3 @9,2 5 @40x,5 @3ls,z r @3rm,a @3t4,8 d @6,2 17 0 1 2b25mu @9,2 bx95j3 @9,2 q @6,2 9 0 \
1 9 @o,5 @3t7,18 @3,3 d @4v1,9 5 0 @4ib,4 3z 0 1 gjdgr4 0 1 x 0 @1m1,4 @ts,9 @ns,w fdlrxn @6n,1 -8vix1 @8i,1 -oow3 @7c,1 51t6d @4,1 os1yz @7a,1 4erc5 @6,1 \
-f48f @6,1 q 9 -88ap 5jmwnn i -1838tl6o7 2a5kp4veo r 7l4o4ioi0k9j fa9ptnwrdqtc 10 1xs4nvcxr 965tw75988w 19 vyfs3cu6nnqo46qd192bqqq0fz0vl \
jjgeh32qewql90at5py8u7yl4gy8u0w j 9boam5cpnecu1 ohtdzcfdkb9c s jlt7wi209exlfput 1iosfx5ynh0e07i8 11 -cb7xrn3iwi9kyl z5nfdltznsjaf4 1a \
-vkjvaoquevhd4q8ten6i1fgl8de1r74aux tyno1p54sor4s15lus10vaj1bv3ybpd7gg t f2voj9ymbnuucwdwgzpc9d db0rmmfu5vxxg9sb19qfaik 12 -199gipzgltxtxg4uu5cvwgx \
6nidtb7x2xyyq4w5imv7n9a 1b fyw031zjrzdfisl17i0v3z0u3tyvwyz3a76s6ciu89 1f148ql456cexlqc2d4jm38x1vwelcaji91gqjvgz8s 1k -v4zdez8hm11bvd29g5c \
1zimoglkjnsvtj3ehw2j 13 -1frengplb489hh3cei8vnmyflw2hposuzgqx 514fwodfd1o2edn4sovbi6ng2a33110gtj9e 1c \
1dcv2rwyd44f4k1ztkef0efyl5avw7mfw3twphrsat15ji74dxmw4s0 1xgopd87iozr3bx14jstf2k2345v4x5pto1tboepcrlx9qbvxwbkkap 1l 3avzuqz7nhj9rwry5cdt9ysfq5pxg76ox6o \
2ik7yc6poiu176tkecfnr3bq151jiii8ermp 23 -27du8fqrcpi7rce4zh5ms5z5r6tblrx1z6dc 0 1d -19j472w5i4a6bztzy75k8h7vmxkcmk066a8xj7ozhczmksc5vtjlamf3mpp7meamgsm \
z2nn9o1qb1v4xz9iiwszgtyyws25la0aq75hpd73wuo1h1uuac5ykfwzstxraxf2y09 1m -4nbmjw4f74qg114q206odyla05wxr30jtdaw714n25ufws0 \
10kxj39bg2k36m7cg3fi7n2bnfjjvr0hj0689wsuhwytq70t 24 -gr51r1wawdxshi6j0f97kp0eqt0pwqftfsft6jp82i2edjk 31qsl9ryc7o9jum1caaimx6yyamnn91gl0iotqejhqwh6l2f 1n \
qwj8lbhqgw8hc9601bhzjxfvn3ualdehz4t2au6vzrrdz5mqp44jqq223upnii84l54vg0s26y1g6wlqsn6i2d2u0epxgqwdwxs00 \
20s5hoocuy64ghmswmsajz6hffba69266xb8rox4nzot4e64w5l3xgsra9jy3939qls7c7gz1zbv4xgg6udvzfq6weozuj78udp7yp 1w \
-1ghdvdjnr0qfwhpnzggfm1u3dm5mt032ox5yqxrt6dn4g3iucdyeyjxw1eb5v9fhb7y7sz57zizs874twv33jvbm8w702yuy4lyww0 0 25 \
-wskinqviq84ntq9l6g8h8tcc0ws12h0ecgiimukaasvng1p211ghzh67dqo5uhpii90djq6cq2vjkabx07lk124zym78ggnoa2o 0 1x \
-45ju5r8daq5x6dx5wax80fxymqe3c9jze3oeivwp2asvrs6vfdqyynjiml5bpw1tqwpx167unnvmw57t53815rbolf573iww0fn9n8mxm0xytc \
4qkcyljke23yl12wn4rwzgkwrz0cnhh3hk8h15qaynwx5dpmxlmwtolahid6iqahkp0o82ap7om0ipbute6p4osfjmuztxqw4qeugrcpltknmd 26 \
ywzvoez1d60re7h39hmabab92c887dem3g4tt0sma0a9zmlta3nik99rx1xiwijf3hkzyjb59gi5o7x38fr8z7238e8888ada8ssniwu38as0 \
y42lbiba0f6x07s4mjzeaikye79qap0p41p08cglbzdtvjiziq6kc49ap9u3quwbc7c1m251jblpc9kka1c84yhibrsrl5dmjokhr2jirij4h 27 \
-z0lyw11iiw62y8ywj1o8jldc7bqn1ijzmdwf915luwxlhtfq67ajx78uyt5rzzzuw87q78yfzmzauksxxpr0shre5jurdzzhih1hj4f44wbsskg87zeo \
1nos1zeevv7ujm287ucvzksqtqyqksyz3cpe5hgk5pmawrhpg4z17ysop2iw1p3qqqgpz3i5b7k68ypi76l2az13rbom7opm8aqfhnaj6u045j1w9xvqd gmwpyx @2l,1 4ykfvq6pp3 19ut5gzqa58g \
@18,1 dw4hc5f63bviwaki1qtc @11,1 1aswbn5f25jbgh61nyrkbep7264pbpusebf9c 958drtbv0n0snju40uvjwrkwuvvyxr4dr1k2h77mh8pfjr79 \
2vovuev43ut55v53if697mhds6ejyyq5z25dpsirfosnkwkjk @q,1 \
1694ttqpwrpn675u2x6369s9c4xq66wdo10q05sd7fup43ve3o5zl8lg2vbpkregujponkgct2yxfegf3ejpf1m80z6aro8ia6vvnk0 @g,1 \
1jao33b2okgxfnlp2fdfdoivvslbsokqtdcz8g0yrobihypwuphe9pkisp4pg38mz2jd33cp8kfdjo8i40hahnoghsai60fyhelo3cgma1afvr1mo @f,1 \
4hzg3fjliupgibmoeml1aebqybykn3c92qfgrrhaexax0sx4g03jhz6qhnmh4pntgpjlw7m7z3k3w0alv8eoph2wsqirta87bq1ve4y3gkri2tauehrg38h34 \
1ei5vxz3emzozcbt900zk54s18frv5ztvkzydhdadcn9pybzhcx2djkpx8h9i77re6oewnmoxokl4zgjfjz6258xro9avjg907sfjpdfdug4x5aeb3f61bao3yt \
36yu6fzo2lex6ppgpu1eqh5qassepbn739s5b9rsb4qo5irh3020w2ay5cb26oxs1zt1us8hoxoaallgu169h4pmlvm02rbjxz1vv214f7xsc7ftdz03ojz0u11don4 7v 8w 0 1 -8q25lt @m,1 \
-eslcd 0 -s21pd 0 4vyij @33,1 @13c,4 -3apwn3 @l8,2 @e,1 -gln11 @3f,1 @cz,1 0 @cx,2 @3h2,4 @cx,2 @d1,2 @cz,e 1m6q6ll604q2b6c1 17gag5ropafph14w @cz,4 @cp,4 \
@ng,4 2p @4en,3 @c,2 5h b4 1o 2 feckc3 @cz,5 sujyv @33c,2 1jjbcv @3qd,4 @1yi,7 e2map @6,2 13i1b @2eh,2 6i5f3 @6,2 9k8pp @dk,2 3fyf9 @db,2 drtld @6,1 b \
2fysjn @c,2 or8x 4ng5w @33f,e @cw,9 @lp,2 uhwzx @cz,2 3tgnmz @9,2 @3bw,3 @nd,k z 1 gjdgxm @9,5 89oqgt 1 5 @9,2 f 0 1 5l @9,2 89oqah 0 1 d @c,2 3 @9,2 3 \
@r,3 @6,2 @u,4 @10,6 @3,4 o @n4,9 fhddu0 0 1 12032y 0 @1u6,4 @n4,e qhf3gh @3w,1 -2e3jsp 0 -1shjd bwo3k 1j283 ilsnk d1z2l @47,1 1ozzl @50,1 -y037 @4e,1 m 9 \
-8yfot 5s9z78 i -7t0vb4ir ea9iwxz4 r n8403ndomtp 1bu9f6yt29z4 10 -q1hf 8p4zhmox534 j 1okwnfgl 1l8wavmv4 s -t8o2ax8ekv 1egaga87okjk 11 -nmqku6cwvkp \
7e9z5xzcjof7k t 1v9vdw20umo7dbgpvr5n 20auof02cxshqea2bqbw 12 -19rz8h03qannzvyzy5x egkja77o6raqvnm2cgs 1k -2zpfnh9n80hjaeps wdt7daef5h8uke6l 13 \
gqrzodkv23nluxehnxbpy2ey030lydt2 6n05c11l4jtt5a6f2cf3204qxlnho4kq7 1l bmnielv2hu7hbcfgd7jf45e0h4q2vq4g 1bstv7eptpkd121a7o30m00y6pxhxmijn 23 \
-fzr3jrte3l05m7r6tw7wepis05j0ke0w 0 1d -2wsbw24nkx9dihna0v66azwvliluj810wd7dtieadzsm b8fvp4gvw494b2sv818rvkofur8m5qlv0u6sb8lk499p 1m \
-1qjvf8thjsvu7agil3o2q8o8uvd3tr258ca5kbe8rkmh mgvre8xrs8i8m5lqg2hjr5cvpih8bh7q1odkmh748ije 24 ib6qd922fs3wppsqndmlfb28k1buqmukj66qh3bgwpk @6,1 1n \
-3hr5hhop8wrz8z4xm45moe26kapq9zo359dqnrb8ljfqskbz 4f0orvs0r9mpl53hdx73wtb0d6s12a716rggksk1knz01kcie 1w -5yura60nm3nb2w74atesrjq4ufi7hvbsdj4rd6q2rm6x8vg6q \
fgkepl82nfphjzu6uq6voukja5q3pzom5o3m0ry5ibwi5h7sd 25 -61ezdhxsety6hivlffvm1m2sq243eqf5cuzgq2fwsc257qto8 0 1x \
-e1u39m173ka6g5t2h17p6cq98mavkg75cgf4imw27ynzx6ruyfwuhri856o fmb94d56i25fkweol8qh9bawedsjumy92nwl6in2byq96wowz8loswf2s6d 26 \
guoomkior1i54xcrno2q1y07boo9a2kyz1wpxhevchda3p2ax284lm6g7qo 0 27 -22vsrxn813sw895gqhwjs6diqcm2vbs201vfsebbgdhrooipwx3zm22tdacd75myxs \
3fglftpsmdkfou1s9u44q8um9xpu6eedo35b423manqe83xl5rlzu7f7dbsm3qnxcb 1g2hst tro8w 37xbetv j4wkh6q0wsg @15,1 1sxoq1wsujkohqlfk @11,1 \
7j9k0d1e05lhmwdku6bitf1wpvrwtf7cw @r,1 3f57f4gcm1vhaavhcveqmgzu5jmatso6yaxzoxla1mhog @n,1 55spsx859vi0wmkw382z447ktofufzkrhymrvpbgnfu4od57gg @j,1 \
xk5hvvvy4f88if9wym3j72nsd39tri23zh9296i5owa322o47evtl8suz4lc 18kzqpqbc2wdnyun7jvhph721l6bwb76xp4x0grb1ukj4xf4n2yxxwohnt9bzcmn1fz \
3ao6qx9rjpohyrb8x2qlxeg2yk0ignihnol6zi412jbnnnxgl0rr6fopcq2pfd1j7osvtog 2anqxcvjovbk6d59i613eqc4jycxmngtgrrxnfdu538whwu2i8vb2d04a4bywhwxzr5wg9hf4x \
52dzo74gh5w4n9efrgqw8hpwxk9tn58ntb6mn6rxoi1toq1vk54u40t1o2uslhgf9394q0w6nzq4u8 @mp,4 -33yddn @9e,1 cegfv @2p,1 i21kh @2z,1 9ttiv @6,1 @mp,4 -ek73nj @8,1 \
1gqkcb 0 1pihnd 0 6pj46h @4dw,3 @9s,2 37wmn @m,1 @mp,4 2kbclz @i,1 -21tiy3 @3f,1 -ej7pur @4,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah \
63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 7zl0otl19hv39vm2f @4,1 2xq8qshidcmjnqsxx @7,1 biwnmf @x6,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0360Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0360Rows : Rows :=
  SourceModel.build half0360Geometry HalfCapacityData.lines
def half0360 : Input :=
  mkInput 120 0 .bound
    (16277298666254116966492844563595225186504015684291793 / 83333332999999999250000003000000000000000000000000000)
    half0360Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0361Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0361Rows : Rows :=
  SourceModel.build half0361Geometry HalfCapacityData.lines
def half0361 : Input :=
  mkInput 120 1 .bound
    (2429341584498224607568531604705067628366571812300768812639671761319633 / 13948259660752976804484652286969459481067852450000000000000000000000000)
    half0361Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0362Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0362Rows : Rows :=
  SourceModel.build half0362Geometry HalfCapacityData.lines
def half0362 : Input :=
  mkInput 120 2 .bound
    (250721898840115686959070264231317800813673180546345227581725437777406541539003 /
      1452943684149950725978408594375205645827876561261162343750000000000000000000000)
    half0362Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0363Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0363Rows : Rows :=
  SourceModel.build half0363Geometry HalfCapacityData.lines
def half0363 : Input :=
  mkInput 121 0 .bound
    (1559738077523342364154288272763862350454028571518037 / 7812499976562499921875000187500000000000000000000000)
    half0363Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0364Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0364Rows : Rows :=
  SourceModel.build half0364Geometry HalfCapacityData.lines
def half0364 : Input :=
  mkInput 121 1 .bound
    (97240203479208546710599885684053007635911581432328254009443407 / 573540687641592499710348761077145804437500000000000000000000000)
    half0364Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0365Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0365Rows : Rows :=
  SourceModel.build half0365Geometry HalfCapacityData.lines
def half0365 : Input :=
  mkInput 121 2 .bound
    (216882380046619020295401705290611212083313094316344158538014304050499627121 /
      1292378348193343416528264108946516004371998120667500000000000000000000000000)
    half0365Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0366Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0366Rows : Rows :=
  SourceModel.build half0366Geometry HalfCapacityData.lines
def half0366 : Input :=
  mkInput 122 0 .bound
    (48850563003447250681059338567160603 / 249999999250000000000000000000000000)
    half0366Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0367Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0367Rows : Rows :=
  SourceModel.build half0367Geometry HalfCapacityData.lines
def half0367 : Input :=
  mkInput 122 1 .bound
    (245023357780008514436215433590788217594936717187586929329797576731545111 / 1394825966075297680448465228696945948106785245000000000000000000000000000)
    half0367Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0368Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0368Rows : Rows :=
  SourceModel.build half0368Geometry HalfCapacityData.lines
def half0368 : Input :=
  mkInput 122 2 .bound
    (245023357780008514436215433590788217594936717187586929329797576731545111 / 1394825966075297680448465228696945948106785245000000000000000000000000000)
    half0368Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0369Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0369Rows : Rows :=
  SourceModel.build half0369Geometry HalfCapacityData.lines
def half0369 : Input :=
  mkInput 123 0 .bound
    (3324962955738734220038767620316579 / 16666666700000000000000000000000000)
    half0369Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0370Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0370Rows : Rows :=
  SourceModel.build half0370Geometry HalfCapacityData.lines
def half0370 : Input :=
  mkInput 123 1 .bound
    (55308621008990859081638666391013613132473266005688209718314921064840966143 /
      323094586725241266760635585733132532352874060333750000000000000000000000000)
    half0370Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0371Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0371Rows : Rows :=
  SourceModel.build half0371Geometry HalfCapacityData.lines
def half0371 : Input :=
  mkInput 123 2 .bound
    (55308621008990859081638666391013613132473266005688209718314921064840966143 /
      323094586725241266760635585733132532352874060333750000000000000000000000000)
    half0371Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0372Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0372Rows : Rows :=
  SourceModel.build half0372Geometry HalfCapacityData.lines
def half0372 : Input :=
  mkInput 124 0 .bound
    (2345702643461775023265543352911374246611732976040748399795007298785053221096193623011 /
      12625342564129675339403980610661901709012676809539172923288750000000000000000000000000)
    half0372Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0373Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0373Rows : Rows :=
  SourceModel.build half0373Geometry HalfCapacityData.lines
def half0373 : Input :=
  mkInput 124 1 .bound
    (32368346431164446563451651173205781687281395850062162727327976583348851317 /
      178008073812421902886309779885433077810367347607500000000000000000000000000)
    half0373Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0374Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0374Rows : Rows :=
  SourceModel.build half0374Geometry HalfCapacityData.lines
def half0374 : Input :=
  mkInput 124 2 .bound
    (8187872024123070642962259782799820735830421718448670293700130650561123253160947407 /
      44502018364101438815366493528203379509875297996691326196250000000000000000000000000)
    half0374Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0375Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0375Rows : Rows :=
  SourceModel.build half0375Geometry HalfCapacityData.lines
def half0375 : Input :=
  mkInput 125 0 .bound
    (3953109111007105587350944909990936741396912366408969 / 20833333062500001124999998500000000000000000000000000)
    half0375Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0360, half0360Geometry⟩,
  ⟨half0361, half0361Geometry⟩,
  ⟨half0362, half0362Geometry⟩,
  ⟨half0363, half0363Geometry⟩,
  ⟨half0364, half0364Geometry⟩,
  ⟨half0365, half0365Geometry⟩,
  ⟨half0366, half0366Geometry⟩,
  ⟨half0367, half0367Geometry⟩,
  ⟨half0368, half0368Geometry⟩,
  ⟨half0369, half0369Geometry⟩,
  ⟨half0370, half0370Geometry⟩,
  ⟨half0371, half0371Geometry⟩,
  ⟨half0372, half0372Geometry⟩,
  ⟨half0373, half0373Geometry⟩,
  ⟨half0374, half0374Geometry⟩,
  ⟨half0375, half0375Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0360_accepted : GramData.Row.Accepts ⟨half0360, half0360Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0360_check : half0360.check = true := half0360_accepted.1
theorem half0360_source_check : SourceModel.check half0360Geometry HalfCapacityData.lines half0360Rows = true := half0360_accepted.2.1
theorem half0360_box_check : SourceModel.checkBox half0360Geometry half0360 = true := half0360_accepted.2.2.1
theorem half0360_geometry_check : SourceModel.checkGeometry half0360Geometry = true := half0360_accepted.2.2.2.1
theorem half0360_role_check : RoleBinding.checkInput PartitionData.boxes half0360 = true := half0360_accepted.2.2.2.2
theorem half0360_source_rows : half0360Rows = SourceModel.build half0360Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0360_source_check

private theorem half0361_accepted : GramData.Row.Accepts ⟨half0361, half0361Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0361_check : half0361.check = true := half0361_accepted.1
theorem half0361_source_check : SourceModel.check half0361Geometry HalfCapacityData.lines half0361Rows = true := half0361_accepted.2.1
theorem half0361_box_check : SourceModel.checkBox half0361Geometry half0361 = true := half0361_accepted.2.2.1
theorem half0361_geometry_check : SourceModel.checkGeometry half0361Geometry = true := half0361_accepted.2.2.2.1
theorem half0361_role_check : RoleBinding.checkInput PartitionData.boxes half0361 = true := half0361_accepted.2.2.2.2
theorem half0361_source_rows : half0361Rows = SourceModel.build half0361Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0361_source_check

private theorem half0362_accepted : GramData.Row.Accepts ⟨half0362, half0362Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0362_check : half0362.check = true := half0362_accepted.1
theorem half0362_source_check : SourceModel.check half0362Geometry HalfCapacityData.lines half0362Rows = true := half0362_accepted.2.1
theorem half0362_box_check : SourceModel.checkBox half0362Geometry half0362 = true := half0362_accepted.2.2.1
theorem half0362_geometry_check : SourceModel.checkGeometry half0362Geometry = true := half0362_accepted.2.2.2.1
theorem half0362_role_check : RoleBinding.checkInput PartitionData.boxes half0362 = true := half0362_accepted.2.2.2.2
theorem half0362_source_rows : half0362Rows = SourceModel.build half0362Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0362_source_check

private theorem half0363_accepted : GramData.Row.Accepts ⟨half0363, half0363Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0363_check : half0363.check = true := half0363_accepted.1
theorem half0363_source_check : SourceModel.check half0363Geometry HalfCapacityData.lines half0363Rows = true := half0363_accepted.2.1
theorem half0363_box_check : SourceModel.checkBox half0363Geometry half0363 = true := half0363_accepted.2.2.1
theorem half0363_geometry_check : SourceModel.checkGeometry half0363Geometry = true := half0363_accepted.2.2.2.1
theorem half0363_role_check : RoleBinding.checkInput PartitionData.boxes half0363 = true := half0363_accepted.2.2.2.2
theorem half0363_source_rows : half0363Rows = SourceModel.build half0363Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0363_source_check

private theorem half0364_accepted : GramData.Row.Accepts ⟨half0364, half0364Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0364_check : half0364.check = true := half0364_accepted.1
theorem half0364_source_check : SourceModel.check half0364Geometry HalfCapacityData.lines half0364Rows = true := half0364_accepted.2.1
theorem half0364_box_check : SourceModel.checkBox half0364Geometry half0364 = true := half0364_accepted.2.2.1
theorem half0364_geometry_check : SourceModel.checkGeometry half0364Geometry = true := half0364_accepted.2.2.2.1
theorem half0364_role_check : RoleBinding.checkInput PartitionData.boxes half0364 = true := half0364_accepted.2.2.2.2
theorem half0364_source_rows : half0364Rows = SourceModel.build half0364Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0364_source_check

private theorem half0365_accepted : GramData.Row.Accepts ⟨half0365, half0365Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0365_check : half0365.check = true := half0365_accepted.1
theorem half0365_source_check : SourceModel.check half0365Geometry HalfCapacityData.lines half0365Rows = true := half0365_accepted.2.1
theorem half0365_box_check : SourceModel.checkBox half0365Geometry half0365 = true := half0365_accepted.2.2.1
theorem half0365_geometry_check : SourceModel.checkGeometry half0365Geometry = true := half0365_accepted.2.2.2.1
theorem half0365_role_check : RoleBinding.checkInput PartitionData.boxes half0365 = true := half0365_accepted.2.2.2.2
theorem half0365_source_rows : half0365Rows = SourceModel.build half0365Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0365_source_check

private theorem half0366_accepted : GramData.Row.Accepts ⟨half0366, half0366Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0366_check : half0366.check = true := half0366_accepted.1
theorem half0366_source_check : SourceModel.check half0366Geometry HalfCapacityData.lines half0366Rows = true := half0366_accepted.2.1
theorem half0366_box_check : SourceModel.checkBox half0366Geometry half0366 = true := half0366_accepted.2.2.1
theorem half0366_geometry_check : SourceModel.checkGeometry half0366Geometry = true := half0366_accepted.2.2.2.1
theorem half0366_role_check : RoleBinding.checkInput PartitionData.boxes half0366 = true := half0366_accepted.2.2.2.2
theorem half0366_source_rows : half0366Rows = SourceModel.build half0366Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0366_source_check

private theorem half0367_accepted : GramData.Row.Accepts ⟨half0367, half0367Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0367_check : half0367.check = true := half0367_accepted.1
theorem half0367_source_check : SourceModel.check half0367Geometry HalfCapacityData.lines half0367Rows = true := half0367_accepted.2.1
theorem half0367_box_check : SourceModel.checkBox half0367Geometry half0367 = true := half0367_accepted.2.2.1
theorem half0367_geometry_check : SourceModel.checkGeometry half0367Geometry = true := half0367_accepted.2.2.2.1
theorem half0367_role_check : RoleBinding.checkInput PartitionData.boxes half0367 = true := half0367_accepted.2.2.2.2
theorem half0367_source_rows : half0367Rows = SourceModel.build half0367Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0367_source_check

private theorem half0368_accepted : GramData.Row.Accepts ⟨half0368, half0368Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0368_check : half0368.check = true := half0368_accepted.1
theorem half0368_source_check : SourceModel.check half0368Geometry HalfCapacityData.lines half0368Rows = true := half0368_accepted.2.1
theorem half0368_box_check : SourceModel.checkBox half0368Geometry half0368 = true := half0368_accepted.2.2.1
theorem half0368_geometry_check : SourceModel.checkGeometry half0368Geometry = true := half0368_accepted.2.2.2.1
theorem half0368_role_check : RoleBinding.checkInput PartitionData.boxes half0368 = true := half0368_accepted.2.2.2.2
theorem half0368_source_rows : half0368Rows = SourceModel.build half0368Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0368_source_check

private theorem half0369_accepted : GramData.Row.Accepts ⟨half0369, half0369Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0369_check : half0369.check = true := half0369_accepted.1
theorem half0369_source_check : SourceModel.check half0369Geometry HalfCapacityData.lines half0369Rows = true := half0369_accepted.2.1
theorem half0369_box_check : SourceModel.checkBox half0369Geometry half0369 = true := half0369_accepted.2.2.1
theorem half0369_geometry_check : SourceModel.checkGeometry half0369Geometry = true := half0369_accepted.2.2.2.1
theorem half0369_role_check : RoleBinding.checkInput PartitionData.boxes half0369 = true := half0369_accepted.2.2.2.2
theorem half0369_source_rows : half0369Rows = SourceModel.build half0369Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0369_source_check

private theorem half0370_accepted : GramData.Row.Accepts ⟨half0370, half0370Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0370_check : half0370.check = true := half0370_accepted.1
theorem half0370_source_check : SourceModel.check half0370Geometry HalfCapacityData.lines half0370Rows = true := half0370_accepted.2.1
theorem half0370_box_check : SourceModel.checkBox half0370Geometry half0370 = true := half0370_accepted.2.2.1
theorem half0370_geometry_check : SourceModel.checkGeometry half0370Geometry = true := half0370_accepted.2.2.2.1
theorem half0370_role_check : RoleBinding.checkInput PartitionData.boxes half0370 = true := half0370_accepted.2.2.2.2
theorem half0370_source_rows : half0370Rows = SourceModel.build half0370Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0370_source_check

private theorem half0371_accepted : GramData.Row.Accepts ⟨half0371, half0371Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0371_check : half0371.check = true := half0371_accepted.1
theorem half0371_source_check : SourceModel.check half0371Geometry HalfCapacityData.lines half0371Rows = true := half0371_accepted.2.1
theorem half0371_box_check : SourceModel.checkBox half0371Geometry half0371 = true := half0371_accepted.2.2.1
theorem half0371_geometry_check : SourceModel.checkGeometry half0371Geometry = true := half0371_accepted.2.2.2.1
theorem half0371_role_check : RoleBinding.checkInput PartitionData.boxes half0371 = true := half0371_accepted.2.2.2.2
theorem half0371_source_rows : half0371Rows = SourceModel.build half0371Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0371_source_check

private theorem half0372_accepted : GramData.Row.Accepts ⟨half0372, half0372Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0372_check : half0372.check = true := half0372_accepted.1
theorem half0372_source_check : SourceModel.check half0372Geometry HalfCapacityData.lines half0372Rows = true := half0372_accepted.2.1
theorem half0372_box_check : SourceModel.checkBox half0372Geometry half0372 = true := half0372_accepted.2.2.1
theorem half0372_geometry_check : SourceModel.checkGeometry half0372Geometry = true := half0372_accepted.2.2.2.1
theorem half0372_role_check : RoleBinding.checkInput PartitionData.boxes half0372 = true := half0372_accepted.2.2.2.2
theorem half0372_source_rows : half0372Rows = SourceModel.build half0372Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0372_source_check

private theorem half0373_accepted : GramData.Row.Accepts ⟨half0373, half0373Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0373_check : half0373.check = true := half0373_accepted.1
theorem half0373_source_check : SourceModel.check half0373Geometry HalfCapacityData.lines half0373Rows = true := half0373_accepted.2.1
theorem half0373_box_check : SourceModel.checkBox half0373Geometry half0373 = true := half0373_accepted.2.2.1
theorem half0373_geometry_check : SourceModel.checkGeometry half0373Geometry = true := half0373_accepted.2.2.2.1
theorem half0373_role_check : RoleBinding.checkInput PartitionData.boxes half0373 = true := half0373_accepted.2.2.2.2
theorem half0373_source_rows : half0373Rows = SourceModel.build half0373Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0373_source_check

private theorem half0374_accepted : GramData.Row.Accepts ⟨half0374, half0374Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0374_check : half0374.check = true := half0374_accepted.1
theorem half0374_source_check : SourceModel.check half0374Geometry HalfCapacityData.lines half0374Rows = true := half0374_accepted.2.1
theorem half0374_box_check : SourceModel.checkBox half0374Geometry half0374 = true := half0374_accepted.2.2.1
theorem half0374_geometry_check : SourceModel.checkGeometry half0374Geometry = true := half0374_accepted.2.2.2.1
theorem half0374_role_check : RoleBinding.checkInput PartitionData.boxes half0374 = true := half0374_accepted.2.2.2.2
theorem half0374_source_rows : half0374Rows = SourceModel.build half0374Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0374_source_check

private theorem half0375_accepted : GramData.Row.Accepts ⟨half0375, half0375Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0375_check : half0375.check = true := half0375_accepted.1
theorem half0375_source_check : SourceModel.check half0375Geometry HalfCapacityData.lines half0375Rows = true := half0375_accepted.2.1
theorem half0375_box_check : SourceModel.checkBox half0375Geometry half0375 = true := half0375_accepted.2.2.1
theorem half0375_geometry_check : SourceModel.checkGeometry half0375Geometry = true := half0375_accepted.2.2.2.1
theorem half0375_role_check : RoleBinding.checkInput PartitionData.boxes half0375 = true := half0375_accepted.2.2.2.2
theorem half0375_source_rows : half0375Rows = SourceModel.build half0375Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0375_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0360_check, half0361_check, half0362_check, half0363_check, half0364_check, half0365_check, half0366_check, half0367_check, half0368_check,
    half0369_check, half0370_check, half0371_check, half0372_check, half0373_check, half0374_check, half0375_check]

end DiskCovering.N19.Hexagon.GramData.Block021
