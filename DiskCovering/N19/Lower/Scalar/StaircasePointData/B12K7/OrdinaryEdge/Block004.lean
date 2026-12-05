module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (64 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block004
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨2817, String.intercalate " " [
  "1s 1yh0num3fcft 1 7c9xzzwolos8 1 s2mbq1prooj 3 220ss2xla2cco 7y nnn66jwmbkvg r 1ndxhwe3eqa5u 94 g24rrlwp6zxo r 3le9vppy9a17 7 nbrw88i594al y \
2h2xijh86ma0 5 6rqe9qbqkgmm v -qlaeg9x9iqhj av 1504j72zdatp 6rqe9qbqkgml 1 0 3 1 0 0 0 @4,5 101a4wjtot5i 6yex5kst489e 1 0 hystx554xrw7 \
f5cp686lac14dd1jzls 1yh3nue6h9ng 1 7c9x775tv8t3 1 s2esl5nl266 3 221cn5qpfsusb 7y nnnugb98zkxt r 1nehnkcby9xac 95 g25g1d9bv001 r 3le4g5o7wiuf 7 \
nbw5hmvba5gy z 2h2h9clysaql 5 6rqe4uzeg3i1 w -qlaeg8gkxhlh av 1504mm33y1o9 6rqe4uzeg3i0 @18,c 1005202ifemw 6ygd1fnle2n4 1 0 11tza8rs0eadlt \
dgradj9ux6ozvvldrncw 1yh6nssll6av 1 7c9weeqwod6s 1 s279he0ip3a 3 221wig906vvsu 7y nnoipzr5w4ag r 1nf1tfio15tec 94 g264b1r8rjco r 3ldz0mpw505x 7 \
nc0eqr0kjv2x y 2h210cr8x70h 5 6rqe00vom30j v -qlaeg8sjim0g av 1504q07xg0lv 6rqe00vom30h @18,c zyzxx9sbdnn 6yhsx84k7n69 1 0 wuqdk4pxnsw33 @18,1 \
1yh9npstlumz 1 7c9vlmo26nro 1 s1zqes60hqy 3 222gdycytl21y 7y nnp6zl9xcw8q r 1nflzhtiw99qp 95 g26skna08bay r 3ldtl4vyh6ru 7 nc4nzl3arfyb z 2h1krjwdmoib 4 \
6rqdv7zo9a2a v -qlaeg8nw9zy3 ak 1504tdi2vzeh 6rqdv7zo9a28 @18,c zxuso1kjka7 6yj8sy7qkk3a 1 0 1xj6ey9wp5gnxl qxikr2jpuddzrr6rjaps 1yhcnlf1eytb 1 \
7c9usux8lw1k 1 s1s7dbo5uz4 4 22309o3uzr1gp al nnpv93uyasrr v 1ng65ra6ptou7 bj g27gu5v167tz v 3ldo5o63aubo 8 nc8x851l0wdi 14 2h14iy1fsphl 5 6rqdqgbncgrt \
10 -qlaeg8s46kzo cp 1504wpxdage4 6rqdqgbncgrs @18,c zwpm89rnyfs 6ykoolx5gf2w 1 0 2djht5vgmnh9 ywhqlu3394e3qgsxds 1yhfnfmxgkif 1 7c9u03ij2sz8 1 \
s1kod1ddkum 3 223k5lfk26c91 7z nnqjijfid2f8 s 1ngqc7uhk6mm9 98 g2853lfl8hhg s 3ldiq8kwe69z 7 ncd6geyodow0 10 2h0oaj5ym0b0 5 6rqdlpv1joa8 w -qlaeg7r0f3au \
b1 150501i6x3ni 6rqdlpv1joa7 @18,c zvkelu9lkwu 6ym4k78tuta7 1 0 2oq7mnkieyjf2x @2g,1 1yhin8hgg9ky 1 7c9t7cfodxjg 1 s1d5duvsae7 4 22441qigmdm3n al \
nnr7rw79ym57 v 1nhaivox90l4n bj g28tcy7cu17f v 3lddau2nooh6 8 nchfoekvai76 14 2h082bauood5 5 6rqdh0nekkvz 10 -qlaeg9gdfllo cq 15053c7gp4wt 6rqdh0nekkvx \
@18,c zuf5smxmcc8 6ynkfq6srbag 1 0 bgo4fx38qjamx 6qdn6rmxglchxxsovtog 1yhlmzxjd6dd 1 7c9seloyzrzi 1 s15mfuyujzy 3 224ny35djvu1g 7z nnrw15xc71jn r \
1nhupqm6ouo0q 96 g29hm7xf2glv r 3ld7vgpcr2z7 7 nclow473svaw y 2gzruaetvf7j 5 6rqdccmwxseo v -qlaeg9d6xzfk aw 15056m2gkgii 6rqdccmwxsen @18,c zt9vsjmcw4t \
6yp0b6r35h5e 1 0 623ide0t9e7eh 3d6tldtgqao8yywcfwu8 1yhompzpqe99 1 7c9rlva9qmhe 1 s0y3j0aufmt 3 2257unfwo228q 7z nnskacpyivj8 r 1niewspxftrrh 96 \
g2a5veq1ealg r 3ld2g4g11al4 7 ncpy3jnxgw0u z 2gzbmgickm6l 4 6rqd7pufeqeg v -qlaeg9mxlhfy al 15059v2kye9q 6rqd7pufeqef @18,c zs4klg5shdw 6yqg6kxq0ud0 1 0 \
2iv0nk072odfv 1olesowqd5c4hhg67yf4 1yhrmenuop1r 1 7c9qt57lz0o2 1 s0qknb9dzbc 4 225rrfd5o1xrp am nnt8jgjwq844 v 1niz41z8k6c92 bk g2au4ijzln6c v \
3lcx0tay7ege 8 ncu7ap0pv22d 13 2gyvetl54stl 5 6rqd349on707 10 -qlaeg9muanfg cp 1505d380ezra 6rqd349on706 @18,c zqz878d8tpx 6yrw1wqqcxvm 1 0 t48rqx2ao84l \
je1us4ppt2fu2pc2jnk 1yhum1xrqanp 1 7c9q0fh1h4op 1 s0j1ssc71p8 4 226boevxbm4rn am nntwshdlcnlf v 1njjbicw13bqk bk g2bidjdo82nn v 3lcrljagvzrb 8 \
ncyghkbawt85 14 2gyf7dmw6j9u 6 6rqcyjwcmq5s z -qlaeg8jg1gw3 d1 1505gaizdskb 6rqcyjwcmq5r @18,c zptuls1dy3w 6ytbx6655a40 1 0 10i3kq90pso58f @9s,1 \
1yhxlntw8n86 1 7c9p7q2g74rc 1 s0bizehymsf 4 226vlm322p0mk an nnul1facamtw v 1nk3j5xrmir1q bl g2c6mhaf61w4 v 3lcm6adu1i09 8 nd2po5fe5elc 13 2gxz04nxnszh 5 \
6rqcu0r3av8p 10 -qlaeg817m17d cq 1505jgz12m97 6rqcu0r3av8o @18,c zoofsyy81ne 6yursd7zdcx7 1 0 180uz019x6tvb9 @18,1 1yi0l8c6ymvc 1 7c9of0zuiutx 1 \
s04075v7csk 4 227fj0ybpevb9 an nnv9aa9qnpin w 1nknr0pmuay0g bo g2cuvc9tj4kv w 3lcgr2l4rxl1 8 nd6yugdcphj2 14 2gxit2o3s6mu 5 6rqcpitt9c51 10 -qlaeg7w93az9 \
cx 1505mmk7vfiv 6rqcpitt9c4z @18,c znizsov3cav 6yw7nhwa0nmm 1 0 2awad9bk8kaln o8kbh5w59c1sldo36kg 1yi3krgmn5pq 1 7c9nmc98u4vl 1 rzwhg2kfyxx 4 \
227zgnhhyv39g an nnvxj2bdixdr v 1nl7z2o95a2yw bk g2dj44bgecfz v 3lcbbvwg7dui 8 ndb80h5jp8cu 14 2gx2m7n8rgfj 5 6rqcl24f3vfm z -qlaeg7wo81co cq \
1505pram66id 6rqcl24f3vfl @18,c zmdiktinxkm 6yxnik722n04 1 0 4l3ir0f0msdkf 1ch4mybsaio3l6rc6d4w 1yi6k971bybg 1 7c9mtnuorxkp 1 rzoyq521fxv 4 228jehnh74hn6 \
an nnwlrrdrtcej v 1nls7bsi4wpeh bl g2e7ctduorgr v 3lc5wqc3z5yg 8 ndfh67tnk7m1 14 2gwmfjl1tkyh 5 6rqcgmmlq6t5 10 -qlaeg7b7ox0k cq 1505sv6fruev \
6rqcgmmlq6t4 @18,c zl8058mxn6a 6yz3dk4cir9y 1 0 1ip687royvap0l @3o,1 1yi9jpjwkj4f 1 7c9m0zs1pk9h 1 rzhg1c56fm1 3 2293cjjinxmjx 7z nnxa0dkr7cd2 r \
1nmcfs5om857w 96 g2evlfku2rfa r 3lc0hlv92xph 7 ndjqbo8s2ebx y 2gw692hx6tgf 4 6rqcc8d4m8jf v -qlaeg81do188 al 1505vy75e5uq 6rqcc8d4m8je @18,c zk2ghtx7vmn \
6z0j8ho6cg4q 1 0 lxtm9ghouows9 @b0,1 1yicj4ixcgmu 1 7c9l8c1eml2h 1 rz9xdomyjdd 3 229nat3kxz2pi 80 nnxy8wtpjkr3 s 1nmwofppxmejz 99 g2fjtytseztb s \
3lbv2iigcmzr 7 ndnzgui0mg1n 10 2gvq2sdepauj 5 6rqc7vbgcc7o w -qlaeg8r2z51t b2 1505z0d4o4no 6rqc7vbgcc7n @18,c ziwvmh25gu2 6z1z3cukj4pi 1 0 x9bqbgltb3u9d \
@2g,1 1yifii3tdcc4 1 7c9kfomubmmi 1 rz2er7aoqia 3 22a79a9r8yghw 80 nnymhd26gohb r 1nngxaeo568s2 97 g2g82f29c3jj r 3lbpnga9biqv 7 nds8lqo9amcv y \
2gv9wp72znpq 5 6rqc3jh2nlxf v -qlaeg875ghgs aw 150621oqepuo 6rqc3jh2nlxe @18,c zhr9j1poil6 6z3ey5nk27ls 1 0 ad5mgt4zu7srr @c8,1 1yiihuazh3cl 1 \
7c9jn1k8w162 1 ryuw5v4cxor 4 22ar7z4suri6v ao nnzapqddomi7 v 1no16cbbsiuut bm g2gwasdgk1kf v 3lbk8f5xw3hg 7 ndwhqcnd6o0u 14 2gutqsz9e6qk 5 6rqbz8umlner x \
-qlaeg7zyknod ck 1506525ig5c2 6rqbz8umlnep @18,c zglm7fj2928 6z4usw35x2vh 1 0 8vqf5r8jfvlh3 2oy99wnkl1c76diocq9s 1yilh54kjsyk 1 7c9iuetl2lle 1 \
ryndlnt05yn 4 22bb6vpmo6rta ao nnzyy0sa8jde v 1nolflgm3jpg0 bm g2hkj2sd3yfm v 3lbetf5a0hcm 8 ne0quodziwgf 14 2gudl3pyobm1 6 6rqbuzgavx04 z -qlaeg8myci1g \
d1 150681rc37uo 6rqbuzgavx03 @18,c zffxni4uv8o 6z6ank5f340z 1 0 dysxgbsl30zuj 5dwijtb562oecr1cpgjk 1yirfmltqh5z 1 7c9h96cdnoxk 1 ry8ckquatco 3 \
22cf5bsumudwu 80 no1becn7to2i r 1nppyp95oqvg3 97 g2iwzenap34q r 3lb3zih4dvx0 7 ne992hhixcrd y 2gthaa17ostc 5 6rqbmk9yb1y5 v -qlaeg7bq1jmv aw 1506dyfk7z7c \
6rqbmk9yb1y3 @18,c zea7v54xdb9 6z7qi5ucjo12 1 0 dkxg3uxived89 @3o,1 1yixdykc4p9c 1 7c9fnz717whp 1 rxtboeswxl9 3 22dj4moi8ooor 81 no2nucs2dpt9 r \
1nquilxfby37v 98 g2k9fes594vh r 3lat5q8lpr71 7 nehr95rd8y9n y 2gsl084njhym 5 6rqbe9yyz8eg v -qlaeg6rq3x03 ax 1506jroqy6yv 6rqbe9yyz8ef @18,c zbyokmnt5wp \
6zam764c9pqs 1 0 1qi310r07i2tn9 @64,1 1yj3c59vi7cw 1 7c9e2tay9mal 1 rxeavzbe1xm 3 22en4u6dadbkd 81 no40a3dcjms5 r 1nrz3dc38rhop 98 g2llv5dff1ud r \
3laic1y4llsn 7 neq9emhbuaug y 2groqy9nkzei 4 6rqb64z4hpio v -qlaeharals0i al 1506ph7u5qkm 6rqb64z4hpin @18,c z9n0awkfwcb 6zdhvwxcxswv 1 0 2mq7i3iuazvtclj \
@8k,1 1yj9a66qa4o9 1 7c9chotekqgs 1 rwza8ug9fsk 4 22fr5ulx892pa ap no5cpfxjfdtk v 1nt3ovqphb9qp bn g2myahxmasvs v 3la7iilqpx6q 8 neyrj15s8jig 13 \
2gqsifucfaig 5 6rqay4dptao7 10 -qlaeh97wx350 cr 1506v3nrjt8f 6rqay4dptao5 @18,c z7b70z02mni 6zgdke9me9rm 1 0 bbyv80q3p41orx uapecgd6ko28qq33z7k \
1yjf81l5xtmk 1 7c9awlnnxnyh 1 rwk9qalrxj0 3 22gv7pw5vfg18 81 no6p4gr4ct7p s 1nu8b73812is1 9a g2oapir7889x s 3l9wp3oyp9ns 7 nf79maxkjfcv 10 2gpwap4ml6qz 5 \
6rqaq8nbnuge v -qlaeh7y4ktbs b2 15070mowkmti 6rqaq8nbnugd @18,c z4z8ptsbztd 6zj98m5ch7vl 1 0 17nc8517pt89kud @4w,1 1yjl5qtuz8bn 1 7c99bjzyui5e 1 \
rw59dz21fy3 4 22hzabnlahc55 ap no81j0iu5cfp v 1nvcy6xvmf73k bn g2pn42ix0rhx v 3l9lvuegpt5w 8 nffromb5bt7s 13 2gp03pevmbn5 5 6rqaigpbf8ui 10 -qlaeehqalq7m \
cq 1507632cqnfl 6rqaigpbf8uh @18,c z2n5cgf2x2k 6zm4wkkr0i61 1 0 6op75kmmpfgw9x @18,1 1yjr3b8t4fue 1 7c97qjhii2xb 1 rvq94ird0r4 3 22j3dww81exfy 82 \
no9dxe2z7s34 r 1nwhm4f8csn51 99 g2qzig32375c r 3l9b2ob0d6kd 7 nfo9plw7kj3t y 2go3xi2v1kb3 5 6rqaauqak19s v -qlaeekpe0ddj ax 1507bf8zapkc 6rqaauqak19r \
@18,c z0awvu2985e 6zp0k9k1tqxa 1 0 2jt8sgoyflja8b @fw,1 1yjx0rvl9oig 1 7c965jua1bhj 1 rvb8vask3un 3 22k7iop973rt6 82 noaqbtxn9u69 s 1nxmb6q0041ua 9c \
g2sbwvxq598h s 3l909ji7nv6j 7 nfwroz7jrgwt 10 2gn7s476x02u 5 6rqa3gfqg51s v -qlaelscw2ql3 b3 1507gm1nnyud 6rqa3gfqg51r @18,c yxyjaxjq6bo 6zrw7p3gqbsy 1 0 \
eiwoeozq9pxhpi5 @64,1 1yk2xzkq6wd2 1 7c94kmfsld2r 1 ruw8zd0560m 3 22lbno6ir10bi 82 noc2p5zde0uh s 1nyr0egd44j6v 9b g2toa7zg9fwp s 3l8pgpeg2gj1 8 \
ng59o60dekgu z 2gmbneb6u6th 5 6rq9w1cg5f2c y -qlaeeqol9nzo ba 1507ltegvjqb 6rq9w1cg5f2b @18,c yvm0kpd4w7t 6zuruv77jduc 1 0 n0l15aux0hyhfr @8k,1 \
1yk8v3hyvsox 1 7c92zpwh7ive 1 ruh93ngonk7 3 22mftua2wr15j 82 nodf2kbqgdv0 r 1nzvqr1zn0i7h 99 g2v0nmbtbsx8 r 3l8enwl7p8jk 7 ngdrlqgx4f68 y 2glfjhtvegwc 5 \
6rq9otxhhpix v -qlaeetlby7mc aw 1507qvdfk04x 6rq9otxhhpiw @18,c yt9co3nqqbe 6zxnhrvi1tgq 1 0 2q4xnrf74du323 @po,1 1ykes1xiotwq 1 7c91euou8hb4 1 \
ru29ciwv1ep 3 22nk0vdfrjq32 83 noerfmx4gsaq s 1o10hwqh2yvsr 9c g2wd0ox7c7cy s 3l83v87diu5v 7 ngm9i5u0h1cy z 2gkjgcx2bj4b 5 6rq9hrcywdtz v -qlaeew4xkh5z \
b3 1507vty0f7xu 6rq9hrcywdty @18,c yqwjk289i3y 700j4f4k2ahs 1 0 2ldpazee3tfl69 @18,1 1ykkouvoq93t 1 7c8zu0st3gz7 1 rtn9pyvdxnc 4 22oo8ripyssnb ar \
nog3sdt0gtej v 1o259vjxtuyya bq g2xpdft3c8gr v 3l7t2o8jxfo7 8 ngurdg0mtfhg 13 2gjndzk4cm35 5 6rq9atn4310r z -qlaeeyznoxqo cs 15080p423mhl 6rq9atn4310p \
@18,c yojl7iipnsj 703eqsyld85t 1 0 2g2cniz04v1wdf @18,1 1ykqlicgdg6n 1 7c8y988ecmw2 1 rt8a7zoqkrz 3 22pshipudi7qw 83 nohg4sy7hchl s 1o3a2ni9d6f14 9d \
g2z1puyacrjt s 3l7ia8oyqvw5 7 nh397l11d5co z 2gircdq1x9e8 4 6rq940rlgeho v -qlaef1gyvg47 at 15085gvsr0h7 6rq940rlgehm @18,c ym6hldm8cgj 706acxdtqt42 1 0 \
99rnz7jsuah1zl @64,1 1ykwi0c34405 1 7c8wogzjusra 1 rstaukzpwhu 4 22qwr50msswf8 as noisgwdtczht v 1o4ew8n92u1m8 bq g30e1ydw8ek1 v 3l77hxkbbjz0 7 \
nhbr0ksnq7wb 13 2ghvbje65m1n 5 6rq8xcqk2gqm x -qlaef42fb8wo ck 1508a594uuhu 6rq8xcqk2gql @18,c yjt8ok8xcpx 7095ysegyzf8 1 0 fq18fvi8kktyj \
c4a5qky2mo0waou1la8 1yl2ecuo48a4 1 7c8v3r295kn2 1 rseblqv61oq 4 22s11mfq1tla5 at nok4so3i8e6k v 1o5jqmzir7y5l bs g31qdq3l3t8s v 3l6wpqumjfaa 8 \
nhk8sfaoxj2v 13 2ggzbgjljs8i 6 6rq8qtjul6hz z -qlaef6jal9gp d3 1508eq866wn2 6rq8qtjul6hx @18,c yhfufyroznx 70c1ke0qtgli 1 0 gg8xw1y78fy9k3 @7c,1 \
1yl8ajweceo1 1 7c8tj2ggs26k 1 rrzchh49xc4 3 22t5cz0gwvqli 84 nolh443tci4n r 1o6olukeio91y 9b g332p63w7x6v r 3l6lxojqcjpa 7 nhsqj4h9w64v y 2gg3c55kmpn3 5 \
6rq8kf7hxeog v -qlaef92nvysd ax 1508j7sw572t 6rq8kf7hxeoe @18,c yf2auh61u3e 70ex5q8v1pl3 1 0 7pb3ddtohhneqh @3o,1 1yle6lha2jfc 1 7c8ryf671n0r 1 \
rrkdhs17q2q 3 22u9p6qyhtyhj 84 nomtf8dr61na s 1o7thvdy6he6k 9e g34f0adu1gpi s 3l6b5qnswzpd 8 ni188ocei7nc z 2gf7dl74ye85 5 6rq8e5p80m9y y -qlaefb3r5vgi \
bb 1508nlzht1ms 6rq8e5p80m9x @18,c ycoluz1ydy5 70hsqt31eysk 1 0 5tscgsjubs1c05 @ks,1 1ylpy89lsdmx 1 7c8ot8jyfkhk 1 rqqfw28x6v0 4 22wig7wvgoegr au \
nopi0hve4xb0 v 1oa3ccyp9wtbp bs g373ljvh0cd8 v 3l5pm83k7wqw 8 nii7kbtig7r8 13 2gdfiric9hua 5 6rq8217js1ya z -qlaefftethhw ct 1508w45w0643 6rq8217js1y9 \
@18,c yaargbnmluq 70kobmjho833 1 0 p9mkxh40j926ur @134,1 1ym1p98lt9x1 1 7c8lo77d6vns 1 rpwislh8nhx 4 22yraq4crcc9k au nos6kgjwuc1u v 1ocda3wghhn9h bs \
g39s5ijzpr42 v 3l54375mhn77 8 niz6rdgyr4uk 12 2gbnqzaikvqh 5 6rq7qg22nrmn 10 -qlaefjtatefi cs 150948rw3bgx 6rq7qg22nrmm @18,c y5im8zzdp5q 70qfghc2tjqy 1 \
0 jsh7h2o3qi6z9 @vs,1 1ymdfofpuo9a 1 7c8ijb44llo0 1 rp2m7ch8jiq 3 23108pnlioiac 86 nouv34iqmvci r 1oenb4h95ay4w 9d g3cgo6itiaeq r 3l4iknsu7gyt 7 \
njg5tswws1mv y 2g9w28dhju1w 4 6rq7fe8tsyna v -qlaefo8iuve4 an 1509bzthh1u2 6rq7fe8tsyn9 @18,c y0puz85bos8 70w6kaoccx2y 1 0 96u4s3nuyc7pb9 @64,1 \
1ymp5hvrdsbx 1 7c8feka3v8s4 1 ro8q4bkfg7q 3 2339a6okyb7ld 86 noxjkhq8prtj s 1ogxfeuul1ial 9g g3f55jqbl6vr s 3l3x2m16hbdn 7 njx4rlxnm5xw z 2g84gikg8b95 4 \
6rq74vqtybyo w -qlaefrnfodjt au 1509jdbd2tul 6rq74vqtybyn @18,c xvwhdjpocuy 711xn2m01sk6 1 0 7spq6969chr7t9 @18,1 1yn0upm8gg4r 1 7c8c9yozmicu 1 \
rneujhbhk47 3 235if5i1bd27k 87 np080kaf5pi2 r 1oj7mzbtebgvu 9e g3htlmai14ka r 3l3bl1td85ja 7 nke3ks4ns1ys x 2g6cxtpbvpu4 5 6rq6uwk8dyio v -qlaefvho5tcj \
ay 1509qd9fe2zc 6rq6uwk8dyim @18,c xr2h6bmjooh 717oot6rjuwz 1 0 ch6xgplxs97fzb @4w,1 1yncjbnv43ze 1 7c895icnza5m 1 rmkzguaejma 4 237rnm9c29xc9 ay \
np2wfc4vun39 v 1olhxu1aseboy bw g3ki0e4yq25h v 3l2q3z5jo63o 8 nkv29bb52m6l 13 2g4li5l98bui 5 6rq6lgnwh5f7 z -qlaefxxl9k9g cu 1509wzoh37t3 6rq6lgnwh5f6 \
@18,c xm7u3q1euom 71dfpigcf1fe 1 0 avo8z1uiaihv rx6zoo2h03ihdz1ji8 1yno7c2agkib 1 7c86178s6u98 1 rlr4wcohz1t 3 23a0zla9mroq2 88 np5ksteu1xcg s \
1onsbzaxxh28j 9i g3n6dvewxceo s 3l24ne0664f9 8 nlc0t7145q8i z 2g2u5i2bxywg 4 6rq6ck2838tw y -qlaeg10toerw b1 150a38k8m1g3 6rq6ck2838tv @18,c xhcjvq4cw4x \
71j6p6gg3i7d 1 0 7zw5v9fibx3nkp @2g,1 1ynzuqui3vi2 1 7c82x1d5s710 1 rkxau0cxcc4 4 23caf2s4n81mc ay np895043wokg v 1oq2tfbtzw8dx bx g3puq246s3mo v \
3l1j7acw4cb5 8 nlsz8f13q97v 12 2g12vuxzvha8 5 6rq646qim5ca z -qlaeg42l3jco cu 150a93x7dt78 6rq646qim5c9 @18,c xcgm83v2ndv 71oxnt8rxoh3 1 0 9z3r3g3e52nex \
@m0,1 1yobhk1erx6a 1 7c7zt0pn1vl8 1 rk3h9te4lk2 4 23ejy2xob8059 az npaxfw7w0zgv v 1osde6aih00ql by g3sj0y7ywej3 v 3l0xro7i63ig 7 nm9xiz2egd51 13 \
2fzbp81mj1v6 5 6rq5wcnytijr x -qlaeg6219qjz cn 150aelry21tb 6rq5wcnytijp @18,c x7k0ufvlmv8 71uolev168vb 1 0 3ju5qdib8ad2j @8k,1 1yoypd2o249j 1 \
7c7tlf8rl3hy 1 rifvpm5v2vr 3 23j3aj7ojpxvi 8a npg9xmy9665n r 1owytgy2ndjnb 9h g3xvioyc1l7v r 3kzqxxmea2nj 7 nn7tq8zrs8qt x 2fvtkxheloo9 5 6rq5i9371aq6 v \
-qlaed7w9iduq az 150aoht1519k 6rq5i9371aq5 @18,c x2mrg36tece 720fhzcwy5pk 1 0 1892t4n2jfbba4d @7c,1 1yplutl4kpv3 1 7c7nee7jdcz4 1 rgsc22ezgsy 3 \
23nn1f9ucw3kt 8b nplmajtyxgea s 1p1kmckk6hf3i 9m g437vlu1svgi s 3kyk623unwcl 8 no5pecshjiya y 2fsbsn71zj88 5 6rq56csokbrr y -qlaegcjx0ivf be 150awu805xce \
6rq56csokbrp @18,c wsq7dojxyn7 72bx816c585c 1 0 3frzauikhbsf 5l1ec4talmaw9zt3wg 1yq8xvol0e7w 1 7c7h7y4vcwik 1 rf4ugkg5t4p 3 23s76dv2j4ssu 8c npqyi5aovc4n \
r 1p66sfoemlrde 9k g48k37arqr6v r 3kxdg5hgcqwe 7 np3kjtdufxxl x 2fouc9kk9688 5 6rq4wk5z6v4j v -qlaeggd1n4m6 b0 150b3pke1hp0 6rq4wk5z6v4i @18,c \
wiqvjbypjk6 72netz2kk6vx 1 0 e9iam6z9anesjr @fw,1 1yqvykb0fmom 1 7c7b22sc5w96 1 rdhev7xvg5u 4 23wrplrjnimsj b4 npwaklcd1oym v 1patbx2ev5lkr c3 \
g4dw5ncfx40u v 3kw6s6c45qpd 7 nq1f6df69x4f 12 2fld7rx8y0uo 5 6rq4ow8osspq x -qlaeggntkev8 co 150b933tt5zi 6rq4ow8osspp @18,c w8opbpatw8k 72ywbtf3l64x 1 0 \
f29poe7rl474rr @18,1 1yriwvqc7dnk 1 7c74ws3xv05i 1 rbu19u9hvsq 4 241cn52jghe8u b5 nq1mhwfoi1mm v 1pfg8usb3jg7y c4 g4j82yfrdgou v 3kv064h2tuw3 7 \
nqz99y70meec 11 2fhwf4vya984 5 6rq4jcyy3b7h x -qlaegh2vv80z cp 150bcyvn7xo6 6rq4jcyy3b7g @18,c vyjm1g4v1gt 73adpklczc7g 1 0 1sprmsvx3q98s69 @8k,1 \
1yssmfz6mu4l 1 7c6snwko0ggo 1 r8jg2jc2ehc 4 24ajpdi6jdes0 b9 nqc9x4ocu84f v 1por7an8uxwdp c9 g4tvi6ofpn6n v 3ksn3s2f2lno 7 nsuvvw8oueuy 11 2fazt93qxg59 5 \
6rq4eo005135 x -qlaegfj72v7p cr 150bg9ecewfv 6rq4eo005134 @18,c vobiuywfgi1 73luz8yqv6fy 1 0 o5c3pc517wwj2t @64,1 1yu22mf9cxx7 1 7c6ghb4xbc5k 1 \
r592tnqic93 3 24jsdishqqksj 8h nqmwrw7br3dg r 1py3o6ifrupfr 9q g54icy7emifo r 3kqa933u8bin 7 nuqgd3p7u2o2 w 2f44ib8bl632 4 6rq4igjfsu4l v -qlaegci1dgk0 \
ar 150bdlmk500h 6rq4igjfsu4k @18,c v3m0w2axhjy 748t6es8htat 1 0 q0cm95jz4xcp 17mm69alv2ehmo305q8 1yvb9h0v3lwt 1 7c64czf0jwjv 1 r1yxib1h2j3 4 \
24t2o0g5s5exy be nqxj28w3vd2h v 1q7hnxiw4nm4u ce g5f4naw6qs4p v 3knxm0ibqrhf 8 nwlyp145s1k1 11 2exai0c87i7r 4 6rq4uptgt47n z -qlaeg2xk0vqn cp \
150b503qxng7 6rq4uptgt47l @18,c uiji6hxvvfz 74vqxdtt4f2g 1 0 b5x9cwerowcqr @b0,1 1ywk71s5r0ca 1 7c5sax0o0vaf 1 qyp03enct98 3 252elangg9x1e 8m \
nr84s96fb1r4 r 1qgx6zh3vwoa0 9v g5pqdb6i6gtc r 3kll6j2jrrc8 7 nyhev4drj1xl w 2eqhs1nv76sc 5 6rq5ff6bemvi v -qlaefs0bb5kg b4 150aqhahlkoe 6rq5ff6bemvh \
@18,c tx372bvoplz 75io890zqx9l 1 0 10pyz7faamfkx 1w635a0tnsi51o4ozy8 1yz1alk7oq4p 1 7c54dinghdej 1 qs5sv3hg7vb 4 25l7e12tvngck bn nrtajgyuzfgi v \
1qzwwqzo9sa2m cn g6aw4iyxuuiq v 3kgwy769regl 8 o284nlnap48v 10 2ed05y7b04zi 5 6rq7a38h8std z -qlaeexove3zt d3 1509fpsv61e9 6rq7a38h8stb @18,c tb893wnie7k \
765l33alxkst 1 0 1uvn4fj5ejdnsr @2g,1 1z1hdp98za31 1 7c4gp0z0tbor 1 qlngwukbagh 3 2646vd0uo0jzo 8u nsee20xut9zo s 1rj2x0rh2dg76 a7 g6vzn2xxop1w s \
3kc9juckwwwr 7 o5ylm5bsv552 w 2dznlocbialu 4 6rqa2b2b9rfh w -qlaedt48fd4k b2 1507hf2ftirl 6rqa2b2b9rff @18,c s26mkz37oaz 77fdh0kxbq6a 1 0 11kjyhp5335evx \
@1wg,1 1z3wgtw48cof 1 7c3t9ch7y1xc 1 qf5zw3aodfn 3 26nd5eax09gj6 8y nszfctsfxk2z s 1s2fbtch1wpsf ab g7h0xvsisz57 s 3k7mz48cwyl3 7 o9otlwfu9q2m w \
2dmg0ypb1vks 4 6rqdrzxap043 v -qlaeka2vi7qs b3 1504vmx7o680 6rqdrzxap041 @18,c qr5u850m6j2 78p43slf3zjd 1 0 5b2s3ct5f0pv07p @134,1 1z8nolh4qsly 1 \
7c2j45cpyvy4 1 q29meiqcp1r 3 27qagz8cy7t8j 97 nu5bb1xndjrg s 1t5npyhy40gao al g8mww3xq8yto s 3jyga0opyksg 7 oh4i9rmbvn6u v 2cwfkz0o0goi 4 6rqnysh53v5j v \
-qlaehb67vxdo b8 14zxqbcqgdo5 6rqnysh53v5h @18,c",
  "pduv88075f3 79yt01xtiapb 1 0 2otak2uk5qcwsbv @b0,1 1zdb190ca4o5 1 7c19x8uycuxe 1 ppgmg964927 4 28u08t1pkggpu cm nvayiq7tz7v0 w 1u9mydyui5bc8 dr \
g9sk3s7wumx8 w 3jpcssa9dt7i 8 ooj5ndm91yhv z 2c6ycdtbazva 5 6rr1tdcp8fwo z -qlaehuwv74h3 dk 14zo0hl26l05 6rr1tdcp8fwn @18,c mepa7bln1hz 7ci1nhjnyi90 1 0 \
gnnihgyal70522j @b0,1 1zmahtfya4mc 1 7byubrw8r0p6 1 p04kcqww89a 4 2b3wtogdx9yzg dc nxlj5qx9iu99 v 1wjxixop058gf eh gc34qsxce9bh v 3j7fa90hrb0m 8 \
p398o8mgkpqm w 2atjlorbiajk 3 6rs4czs9fkw9 y -qlaeh6fii58i d0 14ywyk03fwlc 6rs4czs9fkw8 @18,c izmu7l1p4us 7f13k6ceiumu 1 0 4p5ztx5vej4lbjn @b0,1 \
2032ryjctch0 1 7bu9sukazzcs 1 nmiuf0pa6m7 4 2fyei8k4odbm0 ex o23wgkre1zqp v 21emn9z3med2z g5 ggli1mrgxesx v 3i8kjevop8h4 7 pwbskpixeidv s 288krqi0bk2e 3 \
6rvfxn19cpe3 w -qlaecgewqwr9 d8 14wkybmfzxlc 6rvfxn19cpe2 @18,c 8xgd6taxtoe 7k2no4oxg85x 1 0 28pxxj3ies9l5pl @2g,1 20wdmezgqw1s 1 7bm7umqmmv9f 1 \
kza7nv1nxa1 5 2r1ohfbgfs55p nn oau94ynm2cvb z 2cfsu9fffr705 oq gpbuq0noxrxj z 3gekt5rnfk76 8 rgsfnxxk05w7 m 23nmrhj1qmp8 3 6s6m34xh1y4e 10 -qlaee4eubt9s \
gk 14opifq7jbkp 6s6m34xh1y4d @18,c @4,3 0 28tmvdtw2rww1r @11w,1 224ye2t8s5ve 1 7b9s0hpjxl6j 1 g2cqg1xxaz8 6 3lchqp1lx17du 1cc orbbx20yuxey 13 \
3696v6kmamr07 1d9 h5sxi411qch6 13 3d35h7zcu7h6 9 udorhf04mu8o 5 1weehz0nbgfq 2 6t9lhfzs28pv 13 -qlaenm2euoj1 me 13wx4chhvlwo 6t9lhfzs28pu @18,g \
a6ng0nl0qy4md0z @7c,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k7 .ordinaryEdge ((StaircaseData.B12K7.ordinaryEdge.cells.drop 400)) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block004
