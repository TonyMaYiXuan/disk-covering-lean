module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block009
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨8256, String.intercalate " " [
  "g kx m8 5v 5k 2p 0 5v 0 57 4g 1 2 51 0 d gjdgxs 1 6awwx 89oqgw 1 mphaxj @6,2 2z 0 1 2xa1v @9,2 161omz 0 1 @i,3 dhhh 44ud8g 1 7 @c,2 62pf9z 0 1 1h 0 1 \
8v 0 1 r @i,2 3 22f6m8 1 b 1njchs 1 3 @o,2 9z @c,2 wj 0 1 1 7fx28 1 bw6uf @i,2 3 @10,2 lj40n @f,2 h1ac9 @6,2 3m1on 0 1 boq9t 0 1 4nwbv 3b2ozk 1 3cvx \
2dqf4 @l,4 1 0 1 3 @o,2 b @9,5 1 @1f,2 @29,3 1 @c,6 0 1 1c3jor 0 1 c13vb @1l,2 7 @29,3 @i,2 tr @6,2 6b 0 1 1f @9,2 2t @9,2 2t @9,3 gjdh57 1 9 0 1 y 0 1 \
1v 0 1 h 2d1xb1 1 5r @f,2 a7 0 1 jl 0 1 189 0 1 83 vc2sp 1 fknip0 @f,2 ypez3 0 1 5jx 0 1 1z8 0 1 12k 0 1 ov 0 1 hq 0 1 dh 0 1 aq 0 1 8t 0 1 7g 0 1 x \
@1f,2 5m @10,2 4z 0 1 4g 0 1 41 0 1 3o 0 1 3d 0 1 g @l,2 2w @l,2 2p 0 1 d @9,2 2e @9,2 29 0 1 b @9,2 21 @9,2 1x 0 1 1u 0 1 9 @c,2 1 9rd9j 1 1m @f,2 8 \
@9,2 1i @6,2 1g @3o,3 0 1 1z gjdh58 1 3 89oqkm 1 5 44udab 1 z @9,2 1j 0 1 15 @c,2 3d @9,2 2h @6,2 7f @6,2 5r @6,2 iv @6,2 y1 0 1 10n @9,2 1oa @x,2 6qkamb \
@6,2 32820z @f,2 8yh 0 1 2vb 0 1 1ix 0 1 z1 0 1 op 0 1 4n @o,2 7b @o,2 bx @o,2 4z @6,2 49 0 1 3p 0 1 39 0 1 1g @l,2 57 @i,2 2d @i,2 4b @6,2 1z @6,2 x \
@f,2 1p @6,2 1l 0 1 2z @f,2 p @c,2 2n @6,2 19 @f,2 2d @6,2 @4f,3 25 0 1 21 0 1 i @l,2 1d gjdh59 1 1 1u5hwl 1 4 0 1 8 0 1 17 5ighpr 1 24 0 1 bj @i,2 mw 0 \
1 ia @c,2 5zy @9,2 1u5e8q @r,2 eg7 @6,2 4l m1tyv 1 1hy @6,2 vj 0 1 l8 0 1 fk 0 1 c2 0 1 9q 0 1 2p @x,2 6v @l,2 5y 0 1 7 @u,2 1k @c,2 47 @c,2 3t 0 1 e \
@1c,2 38 @9,2 @df,3 2s 0 1 v @l,2 2g @c,2 2b 0 1 q @9,2 22 @9,2 1y 0 @a9,4 1s 0 1 1p 0 1 1n 0 1 1k 0 1 2 @1l,2 1g @o,2 h @u,2 1e @6,1 6uc0cj @cz,1 \
-2lojff @bg,1 -381st5 0 1za131 0 3pv3i7 0 3fi599 0 -1o3kj 0 q 9 @c,1 21rqa8a i -s74hok9n 19jc83by8 r hazcoovevs1 17klr6kjwa9s 10 j1t6oy9 xw0x53zh3zls 19 \
14qucl0kp5m6fjsgui17qhy6wbhw8gobh2ojwrirhq6yd fdijjopu22esgrd620wj5x8gqi70ulwhqm3si1nb6aj9u482gw j -qjdqr2o9m28z 2mocfefaj4gw s -4f962ue6cms09rlj \
hm4yi06j7ow6kxs 11 99dw64hn1grpf e3b6005865ijny8 1a -1myeubmbt33ct4h1er453ubmbt4h1dtuzfdypa2f95bewftic7n \
vyt7f8xnskn7j316fnjrfcgjs54l80jwlx3x42l3m42zerp22cgjk t 68f20q85fv2gc3uviig3del 7udwm8rs2nan35cmku0812w 12 -8zgfz8raww8w27671f9y0kd \
vdjmgz34al6kcleibc0w4bk 1b -6e6sf2rb9d25ruxqm8bmdnrt6q4wzal09y00hgwjaz63mdlw03wsenp1 748d8pvklwai8wwur7emoeq0idehil6k6ixy0wtog3wp2f819vngd1sl0mwme 1k \
-1jb7mm2hagfl4epla80 l2vpjk3fcpautgkh62z 13 -52sdqajmdnyqyk9is025cr5fizu4z5ewyyf ndx2pbw8wpe8qw0pbnusz6gk2q9eizbzjbw 1c \
-17tim2rggcz8i5edoqqh0424zl0nnmkyyz9ukdcjowv6grjgnp8mlye1expbjf2eh6m8 uk2s5or3li0x8rnsm9fo3a0lro82s5bfpivpe4m92xnesu9yzwvkocpyydzhhrflseh6zmeb 1l \
ege49mtk9q6akaxo7qxi1xw3wrkn97fnk0 163gc2e7n8gwu578gs6xuk4fejb9q5d76d7 23 -140qwl54ql18u7zs5342ebbb6setvg2fvnk 3iad076mxpeqiflpecktjoda7lxt6g3lj3l 1d \
-29zo2hb814apktz8dci6clb6a7lcrvyiwwxsuqbriwrsqt3is509ymhbl404xve4ajbl05mb85jpbrqr4ef5 \
p1xsclunlvq9h7de4htp8ye1ie7z2f0wuminppxyrdpr2oyka58gf6ts8r3zcop35liyxi9u1gsu9d2uk6ps 1m -2jjo53bt78dr52rnw3iab6gmp1w7221oq2r2ngn5zfcy9 \
4bb90o5zr7gmvssyxjoa2wmp0a8kgdafnon6qyddpy9sps 24 -1akl08z4uta6xsctbtl401xvagcqh2p55i2lcpb7hgp1l 1kh6jvp36mcleu3zm0lx4bv5tk345yac8m1vwpl89fqgzk 1n \
-2a75lb4s2xzyh8syzivkg0hp7r2hcflebnlbtjdy3tlskqpegvy3epm2tbqkefs17x7s7lohjok0d6eewa11f4a7s08yu19hzvft3o7xp8z1g23kp8udwr4i27bealcpn80g3cw0 \
bme4bdbjvafcy7l90h6bb5vuxoy57oj8bcz6kwgbbz1vb9zly3mnu63mec337baimxo8cw9msptgdxsv0tq39puybvqcg5n2wvnki4vxb36toknmg613vln6007n3yu5y3mkqt0kj 1w \
-cm67fe6qio5lxcv3yxtgjdawjxlfnrp4q7l28nzwr81xsjxyuu0f0qcg70ie80tunb6nft9lta2ispisshytn1bir3jl3q22qhevxz8jr43jly0ysbzrwjygqjrh30z5vir5zx5a8 \
yv6cy3ynlva2umrr1fixxhnkt2ufn1loy2xjqpcxzx5lxtytuavziiav7099lxvjwt0p2oswe5gd5tel2h69t5kuzn71cgx8qmypienrx9kh1pyvci3bmsxi00mxbwihuavq8f1pl 25 \
-by95hunrptzxjurmb6bhkc4hl31tyr2etenb376xv6h3sx4a7eilojd7v5rvm7mnqltfwpw000aq5yf9lsyq3d8r12vxnisb8d09q89xgtwn76szdp810v02zu2bna8uk2bpdsgsg 0 1x \
-3d5npg7kjr7zxmfy1qbm282zuph5uz0cringqfaw9tsgpjjtj6nqwhxb4ypgmm9z9fz6x0kprrgk3ajod4i9993rqst3k35cv15ggkjoyg6jt4ga85dnclicuim78dzrazzgnbn4vmfl20blofkips \
3il4vgaedlpaw2874zs6yteoty3itm4udgpqjm8kl09hecej1jqn7ldc7y0jurjjbi9zefdgqodf9wrg7dz63swkkl6aniot6sqbdjeidkw3euewjloip2p43c1ccmdy5pp09qz3vlbk7mf3osulcp 26 \
fbs5a6ti12j5bb0z5ayre0i0u7l18iemnqdbchhuue05tirdzddccy8njjzxf45osdnt2tghmbg0pvpaj9kvjnuzqrl7brwf327u9qx6folxt42ol95g6tyfvuzo20mchmhiu3ouogmt34m3ks8xsr \
e2cjht5liet7k8wsjz4rv9mrbse3agjdhuuy6gyac11xldm466ykudhcvs27f265a13xlphuyphp3n1stjwof7maacp6m2r8r6x9i5m1ibkdndnm6eq2sasgdc5dehjsmus12zwfida8uhoer7edes 27 \
-49e9x0tvbd51s613fabpx1vjc0x6b4p3sch51b8p9qtxwdob7myz54vdaocwejcvgcec971ytc6u9l0pe6jdoxyj9202y8yij1hupcijiunm99ctud8acxs76q7z210i4hnd3cqwz38lft9l0pzqavhvo\
6pmm \
6ys8v3uxlr7c2yr2eio2n9ug6t2kng8lxtujyf6pcqqyx0nppfn8jxii835k46k7m0mok3rz4zr4k287bci1nma8sb0gy9nwtikiiksf2txv57ld04dt38n0hk6f7n9ektg8mk11ef332nisaae6u7vnmt\
0rp 10vv545 @2j,1 49dioy61xv 1vs1ua7yy7z7k @18,1 quixqovai3k71oa7rb4 @y,1 qhj0m1ym9tsvnxmdq42q39xc3jxpq4mc9a8 \
4uq5n96qq3w7qrwlaqmtc9pj4tin0ey8m5833bo1xp20t c77o540kau2ktanc5o68pw4ppfbbt2u1outhsykdhwjsg @n,1 \
8xckt0eyxyq7yvm7gnmjjemqbghwc4s5hbpsqrfzouesizf4wpamnaexq3pdk624zq2m84ql1bnoacx2yg9ni2fn3i6wbk6watzrg073axo6uwbzaltbkrk80l3mcwimaufngmggzk @j,1 \
7kiyb4jq3k4ye1u80nbdc2n2erpqfr3gyhlfjpppzxhkxknxov99mfgy27ntitj5ets4zpgx9pbf98wozpmrr9afunu7z7ldpp52nqn7tj197uxyvq6h1iut293zqzg0ls1tvbprzmgezks307mlbls \
@f,1 \
g11sj1p51sc2y9touvfux4cq3meuwsccbsqbe9frj7p2aa11xc545mibjk39nb6xar9vcq2nmnl8ionzc1zxonyoo500ik05g4t66cs144xqjt1q7lq0nalcx9s2xmzktj5ifztnhx1kr9f6o5v2s6amvy\
76kklxc \
abox4mnuiegocaywgvjl4y896v38z6y63vn2mgretdyjfgwodv89jepk0cbehdssfro6k7jxb9o9hajgk7nt3bwvczxo24aa0vexvstzn8vuj6znxs2j0dalaukrei7ovsivcpn739bllnjucduzzykewv\
umyj0mlet6p \
nitietb9q52nbqikzo4ki1mam3wmerl56xd623q28q0gshs4ahs8r8oaq9qirtasunam9aqccl02m3pptte7la0n068k8y3wxqfc6ajxq1tcxzxnu7y48z584vn69bybkjsy1kafpa5l4an0w2iunyza36\
1nud1l9kpbsr9c0 kx m8 0 1 -9nx6mx @eo,1 -1 0 -1vq229 @q,1 -1 0 5v 5k 0 1 -132zwj 117lb4 gdd15 @fz,1 1yool @g,1 58wkt @6,1 c5i9 dpts ycp uv4 0 1 @4,2 qzd \
jr4 c4idl @q,1 -53j191 @i,1 -gcldo1 @4,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 \
776f88n37iozwxatl @4,1 2xq8qshidcmjnqsxx @7,1 iwc7u7 @e,1 5v 5k 57 4g @k5,4 1 2 @a,4 2v 5k 3r 1 j @gk,2 14iz7e9 0 1 1 5yc1s 1 l @h5,3 0 2 1 0 2 38sjqr \
@ik,2 @f,3 50aix ntc74 5 @ih,3 d @ht,2 @i8,3 @9,2 2 oxzyl 0 1 q9hv bwo3k 1 8e8ft @i,2 reitt 0 1 52kgj @x,2 pcuuh @9,1 7 3yck3 0 4 y68lr @j5,2 2q5w3 bwo3k \
3 @jb,3 @1c,3 @j8,6 1 0 4 1 gjdgxv @k5,5 0 1 5 0 1 c 0 1 13 0 1 eyp0lz 0 1 1kog6n 0 1 1i 0 1 k 0 1 b 0 1 7 @r,5 4 @10,5 2 @3,b @1u,8 @3,13 c 1 gjdgxu \
@9,5 89oqgx 1 1 5ighna 1 1 2r88tn 1 b @f,2 t 0 1 19 @c,2 89oqb4 @i,2 3b @c,2 6 @i,2 h @6,2 @33,9 2 @13,6 @1c,6 @1x,9 @1u,6 @3,17 6 1 gjdgxr @9,5 5ighn9 \
@4x,4 e @c,2 @lk,3 1sd4q 1sd4r 1 1h @f,2 z @c,2 5 @6,2 1 1u5hvr 1 2 @6,2 4 @10,3 @c,3 0 1 2 @9,2 @63,1h mup9it @9e,1 -3q2fzx @9s,1 85zq9 0 1oa0y3 0 \
2mk7bp @aj,1 4x1gtj @8,1 -dbr1 @4,1 q 9 85zq9 5af010g i -1dxtvrevh 1mrqob8xs r 1nj41n241kg3 8qwx1pgh3bwg 10 5ql80r 2fh56h2kqxb0g 19 \
3np4urj6uor1dib2fovzm5g6ch1snx 4nqptd5qnqphl0ahgr1qi4u68k806o74 j 10kt7d0up0kjgv 2grnqksqx02c0 s f8cq6fhg052pix6pp 13myjxfav24xib400 11 -2q57e9ba7si1 \
3o4j6ff07j4fp11c0 1a -2opb0i0knwvr2xxmfg74a8pdyd04u7h5klzp 2cgc1y92dbikp9cthjyj7aq1esmv4rs69j40 t jebkfp32wvru27k41as6425 12jmjfnkh41cvi01mu0l6fmo 12 \
-3ytk2xgm3sxzjofgh66wutdb 3khf4s6k91gix005g41ylg3k 1b t53p8mep8s1129bogy4erqlr8wg90tlf3mrs5iv80x 3f6sk8svn6b9uj5zhj9cpcizh6e9zyder2kbkutqfsg 1k \
-994r79mfq9ygkdhri80 175sanz4ojk7zf6kh86v 13 -4yyqzw9ellc9qbv4arwfopqyxug557cox0nn 3t4g74csq96d2kax87xvqxrlnpjmcv0qs1fa 1c \
2k08jibfpdfnac1rfbjsj01jd0ed6c12kcq1g16kxui9hv91rro2uo ain1wtsgwxm0etny3fxdqi25frk3or0o7j3ntg3h5qdeqf9ugjc37j 1l sw6ttpv5ylrr2oie0j1ra11297f9dbqygw \
2qq8s60konvxw33jlrbfnpr2mtwuhwexoib 23 -152s3ekt79v8jbflngv3t24l11o609y4phc 0 1d 2obwl45kfx2fjpvb0xvto62tiiopn6gbj3hcre27c3dvn6udtbsy9skrjy1bvltrva6l \
4zpcip0an5fjd98z2ydbjkfserg2z9mq5sk5a2uko533cw7uhck9beqtya4ethyaesdt 1m -s7fwxhe3t2608mxekm0wp5dbjubdujjknfm5rf2duxojcps \
3hvusbdp2hxh28knk5vr90je3ek650wd7t3721jjbn2pb61n 24 -2zs8pjj7zc67ytmendkk7ntq0qb612h3pduxbhcie6cd8a7pc 6iaaap6hnndar5yfuiy3ps038c3jfco8lj4y4svcyny13s91t \
1n lx494x5nslf02y4paurjwibt6pt1ys1k77qa6k9vwfbtq2nvee32io68s98oyccei825poj0q4nss0q3d7u9p5iomaog77372hhc0 \
1zmqduh6szoh0prld3fhw5xax70a9b4bql4h5bvsa3cg0x0hvvvhr91tfb72m5f5ig3exff542sd3sol2uu6xdlk3l8i3gwv2y6d25 1w \
-1dtlv7j4mj0j3j50dy6ppbvay9qtm7p5ereibj4nwcochkmy2tqs5umkmte1ugtdm951r6u4m686jfm08whjl0zenm2f0vcm7ev5ekg \
25lml00mdenifrww56psduf2tylb431opsvukrvfmxmhczrjdjj48isyvl4ntzveyzfp67pejf0q742mu3epi5qcrw07lrblo70w5bf 25 \
-cyki2ddulcfrg830xwrvjlzok800gwv4xwlpummx0x2e1x6m2kelxfp1xwkwphk4gy39ewtyujfjl6ac43wmxav90dfasbrldybk \
pv7j007ggvu59aypq8lgm50xzj3pd0k8lmm6xah7n7hsbx6giideu9nmj1jxzygznt8e2kguh08qdcvm14wi1ws9ao2j93v82caprt 1x \
-bgtlxvojzw4wh4f4rdf3buhwgorsvanggc320x7woen9kjwx0fzvgayd0ysnfg952lzf93x9exmu0nuu026dfzq0393ztqx4s8i3copcgl8q8v \
bueyhu4dfclw5d6box778zbdt2rvc59shpx7m9m1iyrntauvpedmg45p74ssfwaazzqn4phhqsio929rcgz6871zufoqafnml3ugsstvfqkk6w 26 \
bk8ns4ccut6xcaky5rluh9c9atbrtda5yy81px4cs6fnjxy96xchr3jyu8pqxsmk4jz1290ezphu7i40d5q981ndu0b9ctuczw8szszho1pju \
anrv1nic30jpc123bmohbol1mkhvsxjm1jqagfumz2hp1666xnqnswjj2tipli99we5z7u4xywv7fcudt82usz5e9e499e39izv0px5aakbaz 27 \
-4di8hhjsf321w7mucs6gk38l3fih73zcj525nla5a6qru8ytabh3oqcgbwijcikb51l5ll5u9p77rzaqexypg53ce9l16lrgdvos8l36mbjbqg5d8yoxio \
6j3flrbb7kkblgqjelwtcnpvmyee32njixatmjbhllmbarc5d2rp4sjvcfu4coznyhy4o382xalnbjgz792mrcp06zrr6ldbnsvg5epwzkvmloizfncy0h 5y7vj5 @f7,1 4skd0z8xw6r \
yzno6ttwdbls @18,1 471a360nqtxc15jpon40 @11,1 q143rb524fe2bfejcl7ii90634a3xqmoutc @r,1 1gc1kuvbwh1q6928qgtlkzzmmnks34ftfcrrh0zkizkhbslgqo @n,1 \
u2gepzl7bimdstmud6u71i2l63ijd2qxs3xpcyq641plfps6brj4w5ajb1b6vwrdnq7su51zl0dfmtyhzjsbp3duzidt7qmo47p6dq8 @g,1 \
dlssx5vqn3qcou2d6v2fi4gcwccy3o87oeocc7kmr79uehayxl2yt9xdmm5gdnuxqjydjrhq3y2h6zk05rrvv91btpbtkrmp5pegw1fohkjs8q0w @f,1 \
g8y2zuoi0ka4kpqfw0125puok5ggpg60pyvdyd1w5fih1zlfisavf1zkc53jj7j4sfqzt88piqasafof79b5ogenwd2ff2gsgk2h94n6eiawgzb223zazmrthc \
ano4e6e09yjg02vy0m6g4dvxtkyh9sw76ryfsa4rfhlj1yewe9x0ws5h39uguv38zcfsjir0qpp6ff7ihmkvk4faa705kx7ouymvio3ko5mbary198crmmql1z8ih \
ot2llbpuc967lnqohuuy7jyxmle0naxdv4qyroibvfla0a1rbuni2bzru0jnhovdsmjaua7m2r4tpwcapk8ydssa7px0bp7tcx4j1jq2ymi0mkwyqkmocpf7ygpjmwg00 @gb,6 -gdd15 @39,1 \
-z4mix @4,2 @gb,7 @dw,2 a19x @dg,1 1f7r6n @3f,1 @gb,a f97d @i,1 @gb,4 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg \
1mj5w3yxdstvt04x 30mq4ef7r839oku8 1dkq1ylhtdp9gb3t 17gag5ropafph14w 9k3gry4x423jqh5 @7,1 iawrj1 @gb,5 @4,2 kx m8 1 2 @8,4 2v 0 2k 1 n @f2,2 1azugsn @xp,3 \
@ek,2 @xg,3 @1u,2 2 1 @fq,2 ktxii5 0 @f,4 1xf0b7 @c,1 5 @c,2 @xp,4 @6,3 @o,3 7dmwz @fk,2 ruqaz @9,2 3xkn7 @f,2 7cat3 @9,2 63jnh @gb,2 f8ugz @9,1 7 jik7 \
@h2,1 4 46h1ep @i,2 45rtm1 0 3 @zg,4 @gb,a 6 1 gjdgxp @92,5 0 @fe,4 6 0 1 g 0 1 2n 0 1 gjdgrr 0 1 1b 0 1 f 0 @d5,7 @g5,9 @9b,q m 1 gjdgxn @20,a 7 0 1 o 0 \
1 94tkhs 0 1 7ejwcu 0 1 x 0 @iq,4 6 0 @i5,d @20,q k @6,3 3 0 @12y,4 2oyo5r 0 1 2rok5b 3b2ozj 1 g @2f,2 6 @1l,v 1qtypj5 @5t,1 -l8of 2dqf4 pdhn 1njchs \
e9wrv @6h,1 iol9 1hl0g 5az5l5 @69,1 -oiop @6,1 q 9 pdhn pyvow7 i -1sidek6c5 285fla15s r 6v2e91yus97 16y4cz4utwcg 10 -go4jv ttp10edergn4 19 \
ykqvm7s2r2zedbkgapx99ej4x63ix 1l6w1sn3tykpb5n8fh7yz3x43l55lu9s j dz535wu28e9wn 109u8v9paxgcg s 2fhd2nqu50i0j5c33 5ed66k3hh3drrnr4 11 -fl6ao1p5hhp \
1hznptkyuqxtpolj4 1a -v5g6tfbwv4uzwueeogpbueepl07kyxgw1g3 pvrzn8mgje1l3yqejnx7v13naptkh1pli4g t 8kovw02btrcdty6mzszj2g1 eev9jjrhw80wkj8d33una8g 12 \
-qow6y6a9pu70lxkbejzhs8n3 k0nf95g6ur598ipm6bckc7q8 1b 1nl0yc4ou8jlp4kaqhqwzj93ixwb95683t4c5dfdwr 6inujgv8n7c6qr4ogpnzxka0rn72vqg7m2ytipl404 1k \
-2emcglo9f6kl0ig8vwu8 dg5zulov2phdijt8qro5 13 -24ltsnctnkoli8wuae1rtmffgx52bov2257vl 23rd32h0byt67ghjhdji51bvya1c59xzsg6be 1c \
1riq37carc86ra6dlsglacccb8o8qa2umlcgd87d1oiez61qyishatc 5t735ecmvsegv1xs2fb2aova06bi5rw28iwlgbhprm3ssaqdoy8cid5 1l 1vq8kr5bqqbk6dl199kp2fctfsnj1lxzuy9s \
7kqib1p8ea47y1r5c5jtaxl7104tbslkuf15 23 -3rrc1s2i3tsacd4jknbxz9n5megginc0iscg 0 1d 9rhbfolexpac0uis05ofuduf1wp6cgdy7bkmxnlpqxb871lcc0sw0flyx234haxb14d8 \
ikb837skx7vy9zqppmrilqdbi2sc5wwd9fnqnv5vxz8d62txazoeuxxwaiba0d2ukz2v 1m -16rigxjtscc4xrfdbq0leepx9gu249v55dwwctr63d1hqvx20 \
4u9ckd1aja850ovaxywv2365mo3py0izi8mhbdwlk2kvwra2z 24 -1ygrwilyn5a68wzfk9o6suqy5lnakff97i2zbfz6qrkb5solc 0 1n \
pvucredu976rfnx606ah7j37ajug9l4jp91rkuvub784e3qupsxh2izg90gv6kp2tavqws2beuhzrmz8hfcsykjy3ox19z4h3a3nk \
2orm72d8w3x16awniarlu730rh2lmpmwecgq8jgvyr2tct5v1leja7opbcb2oxshs7sjdjrn4rj58hqylhx7vkshgf7jimecu1jmjr 1w \
-1nkgxrku13xlks8n3cuv3oedywujt8ayyl60c3j5ujd4cv16t5w9g0ckzguatkx0ekcsc5xjlikxjp20jsd117oj5r6kprt2nuchz4 0 25 \
-1cij1s2e6msyizf2a5s97xhhudgo1ukur08r6pbry1yme0nkadeyl3lxxkifazdokdhtoemitxq222ayk57q2uo2rgwxpvtpzj0g 0 1x \
-agncqwmufj1qi0m95govby2ap9jy4ofsk262psom0xz5a8ib1cx5d8w1zti7mdg1viwmvgm9tinrl02yyk1mbz53nkuqhnmgbshe5omy2udeek \
aa49zqcxyn1jve3aix2uc5q7t89or0s55yz5ra9nw0s8dvmyen5llofgak1wvcc6ach2rmdsl5gpiqjzssqp0l3whhgaedyu97q2cc9pqsuqdp 26 \
bsu6jrqydmbamfurgrap14b96dm04rhfrwew3w3ot9wri0wnfxhaqe9d607lqwjunl3dlx47gp4xvu6p5gvkrd1rapkgbgsx2y48r77rkgv8ts 0 27 \
-myuvy74yiiwkpazs6dvopo4hp9yy2biqixtcvdootuoqi1mm8wqg11ni5tdgyw2h1w4asul2qqm0gwhxyv6651dhyoebz3k9ufbhd0zajwrnbt2g4ruw0 \
wntr5uf7kd6diwal6rnhca00fr5rkoj6si8ake2wdf8vhj6rigwpwdwfbfqgjqmcqb77x8pixaeolgq7jfbqm1t65bqe7r9l3hmwdky0d3lj5s5xee785 @24,1 @8t,1 7cfkp1vhs7 1hong7x2jdfk \
@18,1 1ffiys4wnio039wn3zaps @11,1 1vlenj8o8afh3eun0l8ucckpv1neemm0wnvnk @u,1 yp3y0tnsl9u4nmxc1xwb7dy8tti9yt6pcckwso51btnibtb0g \
82aul73qobr3iwpyiwatil92af7sw4wp71e6pmenw98g2fhl4s7lun23y0x82tdhcndm4naxealfph8vshrnmqdgd9mmjv72i4mvn9 \
2sn1n8wf1lfs53xq4y41v81qqf840rtgcdqhrqcbnc5eijhghe9jp5mo4v4ozunoa5dmquyfp94kl1uec4npb8ppn4qomm3ud6xbd34 @j,1 \
dm4l8zp0lu0vygorteh7o7ckiawxw5r1q1t6kr6mydjxojbx2uibulkp39b4an41hz8p9qcfle0i4q4j0n1n1ivcxwwhjspc93sfz83s93i7x0h6o @f,1 \
263zm3m86mhw73e8yz6fd9yz82wan53hdwbte3d1wc2k31776oqjy7xqgdpyvd7al93epedk5swhst4xqhn3uyxxeeoo05lx295jes2akodttytsu06u2bh1q8 \
4cru8itk77qllrwregs1q96anhb7a0ue6hu7dqqc150gjwh2fezyv5knn99i3lf6ixbcx5n8lnt1b0stxi653box2b5x86s9mknmm1pjvklwq5c4hof1tidw1ua1 \
9xc2cf4k8cublhlz7b33dc8t174u8nelrxf8sicha14kr6jab2185vl8apxl1s6vtst94k1amyzic5u35f4dlj5nxdzb38craluo2463e54di052yw4hxinaqn1mm0hs @ce,4 -8q25lt @37,1 \
-3p00j @by,1 -ggoz @q,1 @4,1 @9f,1 57 4g 0 1 -7qycyl @9c,2 0 1wytob @3d,1 @cq,1 0 @ck,2 @cs,2 0 1 @co,2 @8,2 @cq,e il84iw1sb0uu49f hdps2b2oikol7nk @cq,4 \
@co,6 @4,2 1b 2s @d0,4 2p 5k 4n 0 @bt,3 2lt7 @1br,2 7tgb8b @bz,3 @b2,2 1mr97 @1w,2 ygygb @9,3 0 1 17swl @1cl,2 @o,3 386b8r @bn,5 b @1bc,6 @tv,4 @r,4 \
@1du,3 39 @i,5 6dx39 @3b,1 2 g42yb @9,2 f34e5 @9,2 5u44p @6,2 93tvb @6,2 jsdrv @6,2 shtx ntc74 4 @13,2 7 2axwjd 0 1 gkh4j @44,1 3 h @ee,6 @de,8 2 89oqh7 \
1 1 gjdgye 1 1 @6,2 @be,6 b @c,2 h 0 1 f @f,2 1j @9,2 39 0 1 bj 0 1 2l9klo @c,2 bcuajb @c,2 9d 0 1 a 16iyn1 1 15 @c,2 4 @6,3 @f,2 g @9,2 p @6,2 3 2d1xa2 \
1 9 @9,2 f @1r,3 @l,2 6 @9,2 @1o,3 5 @6,2 9 @6,2 4 @13,3 0 1 1 @u,2 @bw,4 @c,2 @w7,4 @r,3 @6,3 @3,5 @36,3 @vm,c @3,6 6 gjdgyd 2 @f2,6 @3,3 4 @13,5 7 \
@dh,5 d 0 1 i 0 1 p 0 1 12 0 1 1o 0 1 2u 0 1 5q 0 1 ke 0 1 65udbf 0 1 adj1jc 0 1 k3 0 1 5d 0 1 33 0 1 26 0 1 1m 0 1 1a 0 1 11 0 1 u 0 1 q 0 1 m 0 1 j 0 \
@5o,5 0 1 e 0 @gz,4 b 0 1 a @3,5 9 0 @1b9,4 @3,3 7 @3,8 6 @3,5 1 44ud8k 2 1 89oqh4 1 3 gjdgy8 @3i,4 1 22f6ma 1 d @9,2 l 0 1 z 0 1 v @l,2 1p 0 1 2v 0 1 \
44ucr7 @x,1 1 g7 @c,2 1x @6,2 1v @6,2 15 0 1 1l @x,3 @9,2 x @6,2 d @6,2 b 0 1 j @9,2 1 117lb5 1 7 @c,2 @1l,3 @f,3 5 @9,2 9 @9,2 9 @23,5 7 @9,2 7 0 1 3 \
@2l,3 @6,3 @r,3 @2r,5 @3,6 @39,2 @iz,c 1md4qf @cb,1 -f7rfz @bm,1 -5z30d tro8w eqauh @f2,1 q99f 5yc1s wgmz7 @bo,1 -9b7z @dn,1 q 9 -1nqu3m f9uyep i \
-9qe99827 iuu7t934 r p2cfltp3zo1 1eiqh46yu2gw 10 1b5e7 hredbvp6mt 19 -6nqp1yblf89 aaja5d7ysfnwqboya j -ae29ipakd6j 22f10i21jb4 s -4e14ngbk7eq3vqv \
ym4201qwcwycjk 11 -i8sguama4th 5rooc0ahe5hq39c 1a ednz99ss417cqubv a5kt9tw6jhvlmw9hglg0 t 9i0syjupxnmsqdshox2on diw9y1zqwie4q7vzr48t7 12 \
-hbdd70s464g1vioznkfad 1i3l3s7yzm1kiwvjz0gz8s 1b rzytr2bcumg0iazio82j21s 2pyzqyt6u7tr91yrgotcjb8ds1qvj 1k -12i2gogt1036mobi0w 82rtwbwyur07r0s7on 13 \
-38oc7bpg37vbv1dthk0za02vhc0jyovihea fnqxyd4gxl0kh69a0bzhc2aliciow3z8wu1 1c 1tvl2pbkyszftqx6sgk494bir0oidbyaw333k1udc \
59y3rynsl8abwoyoiu1o903ppztp7bfvmhuemr5onw9xht 1l 50ncgaotj0dsk68l3k269uble87jcjnupkw @6,1 23 -5ap9ely9jrlhsg3waskfffj0xv4nsgwxvy8 0 1d",
  "-8tukvcx4rhrrxfga7zy6jld9jn44z16dztk6es84pew22sl26e3kwfrp8w 1y0vrvgznh8sto1jl4mj3mid1dp7r7r3rfmiiloz1ohl504duv7th0cfqcl 1m \
-2uv2m3gmmaxjkam0zrruny3za9zkc9us7xbdtzxjnijkpg8 1x9xb938l8k1ql4zjamms8crqyctcg54f4nz71w1r6nyr0jz 24 -2idbngw2sygf7rth6szakps93adbtrdzohr9grgt2irtbvk 0 \
1n -k5s9rcdj9f1mghylmes06a6d6ss00xoeuxc0ljpyjlk1zgr8b7g7mtcf3xidyiwnwleo7b3e 15pgssan1sblhnxo5xc3cz19z484sajisx3579y5skzp5cfho995eysfbqvaufjhgmjme721s5 \
1w -5yur1oa908d5v0r0ovpy93v7sjzk2ycleph949n6jh87y5nr0jflpz339owhwi5amdyi3vi3i3 g7wj704yp0icvb3eaypb1mhvnn5v03lb8v80tva945vs2u0vflk3tj1ykg67u1ksgrmpiqsoxy \
25 -bnmrs748ef4t7th4ui32clarzwtmpd9lwtb6n7ndn2dewuuaca1ys1b8koqp5h67zeabsf9w0h wft2e09xe10pqm6slxem38zrbabq076mhqg1nqki8brk5o1qv747n23x4wcfo35kxj9f1hldvw \
1x -4urr8hb7j6wh1syyxcog5pc3pgbtruzjkb1nd5iqzfz77golrpeexsq00paht6188d4x9m9wsvq4kw079a9l \
4zzwfa5t1c1v9q7gyo6b4rlnxqp7h17drq7utxhqp5t7lvghg38kh3iaqerkgegvp8kn6zk5e3zicp68xbrd 26 \
5dpl0fi9ciur4ltvww228gz4s5wsx7tic7ad5usqtn91augc1xm8f7rak3sfp7bierqh28up44wb3w6hk39a 0 27 \
-3uli4nfmtypqgedm6by56fypbdpgleu9bgx6svdl0ykbjlknoimrhz5us5r1htqmntjyff2vhbihah7v9d0tb8c9uojv \
6np9l2z2z948l56tbzwnu5egglqz1rju86smnr38nai37crmdt0qryxjjov0vzzveqjmcr3hn2w3lo0f87mkcjen9na8 @24,1 @e2,1 1vt9iojy9 35o5kifodnk @18,1 l3piu738huyz5psmww \
@11,1 3wyd4ksewa8u82g4ivvpkz26cj5cpscm3h8g @u,1 8yqn44wgickzblrksxke0x8qufutgr1wi1s4jzltkvcpwp34 \
83y9li2hci96fnjp5hcnit8xttkxi1snmfm0exn4k2xw1f0fpss1wriza833x0se8dtcrdecgz 2pjsapklw1r71dkceevxnx7qt8uqqnnefpxkrqrpuq0u7z9r4dfnnts02i723xtx2hc86u5d56o \
@j,1 d7b5rcr2htmagni8a9lvxzfprs5ahh4ya4ls4550d8rhdaqep8t7trno2ran1uej3rseruezuskg3elsrep6o \
1hxl21khrqcnj5o1776g5vtcpc3daap5wfxfwce88u9gx5km4wmo0w5qwbw6hzzyytdexgwa9oy80di3fciks0rlfo5 \
3bnqfl3cewakqikvmh0i95rtwjxungygd9jrwlo9n06tanvwsaivhtddc28xtk1fz42n80dmmbytadwxsd681qd6n0ud3kw \
2t5cyutomzfpczhwn5pwqql4gwk1guv3fjbn7tfe7iq4vrrbenyzk97gpls5ehzmmigpc3xdn95vwakiwdrrt9tp20qbdu2cxwd \
6bn51jmc0fw7jwlmr99512xj5kosugyw00l6vfbuiuus3jn6hy43i43suth0d9p4jcswtjwwiqhhla7xe4042kzjlr1zjd7ovc2lxq8 @vp,4 -j8r6zr @m,1 5wstn @2x,1 -gjm8b @35,1 5wstn \
@3b,1 @jb,4 -254h17 @3j,1 gaqvb 0 386tn @c,1 3vmeq5 @vp,b u4pn1 @c,1 -42664b @q,1 -g4quc9 @4,1 @3f,1 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 1r1hii0j77ipkctn7 1e5fg1q5nfi3mb4ow 2wtc3xf2nakudswof @7,1 946ud 7fx28 @1c0,8 2v @1w5,5 1h 2s 3o 1 \
@gk,3 1qu68v7 0 @gk,5 @1bf,3 @vm,2 3 0 2 rshod @xr,2 @f,3 c04yn @f,1 5 @i8,3 @1tb,3 @iw,5 2 p1jah 0 1 7fxg3 @vg,2 94dy7 @f,2 th2sf 0 1 prb3p 0 1 6od 4abk \
7 24een @f,1 4 1ojm5z @r,2 uag0h @37,1 3 @wm,4 @1c0,c @1f,6 @1cl,3 @kw,2 h @9,2 15mxfv @9,2 5yeviv @6,2 3 @2c,2 9 @l,3 @i,2 @1wz,4 @20,2 @1ei,3 @l5,4 \
@1wq,8 @1f,4 @95,a @3,x d 1 gjdgxw @9,5 89oqgy 1 3 @9,2 5 0 @c2,4 8 44ud8h 1 5x @c,2 eirmh eirms 1 2f @6,2 7 @c,2 7 @r,2 9 @9,2 3 @6,2 5 @16,3 @f,2 @13,3 \
@33,4 @f,2 @1u,7 @1r,6 @3,1a 7 @60,f e7xnv @8f,2 1c5sr1 @5r,3 @60,24 z1ikr3 @1k,1 -1ieyzv 0 988pb @23,1 1fdhuv @1h,1 467qhb 0 yh59x @2u,1 -l7z tro8w q 9 \
988pb eotod8 i -25fkj3mbb 2iociuy9s r 5m7yiamhcef ud81npo0tts 10 1vyp9r xqoxuciox534 19 alo2dat8zgz0anb0gt96x84m9vhn 3nesjpbcnxuxj0viu4gie8endvo4jk j \
wsgv2og27ni2h 5szaz3s7p83wg s 1ghqixllum5lov37f 9pxp4gky73l9a7y8 11 1k7tt2l33wr fjwbec4pwyjm1ybk 1a -4zd7xu0qntb55mguyyuq7s1du44l28e1ad \
8ev053oi8xlgazrckz4n75ywtwpsvwlrsw t b0x8h8qhqi5xjuwzvxtzjuw pmmzpam354i3tgt7gw1yloh 12 -dwqm1dvxoe0odj5ehq0csl2v e8kru1w9qui24dc85dt381lg 1b \
vgdbbz6nteq0htz7kc47kf9nh7xigvqmxxkc3witn 32wlvhie99dfmdb2v0avnbnxb4xrtppom1v45hmxcg 1k -iiq24lwe3kj6tnbnqgao 24izfmbtfjbzpi6a27gqh 13 \
-21yz1t2uipfqcvdl1xiv2e4t5r04f1vd75yqh 1m6k82rwsijuqzfrb4bs34tr1kpo7p0y26sjs 1c 46chyh43dhxblw6u8ec40aatxdac7qu8jni7g5ccj4j4efsaskwe5 \
e5uiyho9yv2xm1zutlqmt798f6fndqqr6u40dpfrg05d3hbxv2zxt 1l 20pueg7blwjzyhojjzgh43vpu5y1y5870kqo 79tj0chlkbhcdfgww1h0e3pvp37iymm99ukh 23 \
-3ahqvln0hgfkj9oi7hr2ljb39cur05to6io0 0 1d 2uf26balp0klwpylcjkbtod521357a5qoj1zaeuae6mpdxqhteg9xbz5iv3cy4k973 \
5bipbtpqc0fk2l5bq5e1j134fmrm349n52hebpb6ocrazpxdgre0lyyvuv6m5hhy88 1m -2oo74y9qrui26rsjav6zzjogkr1d8sfumrz6od43nmsnizx4 \
cakqtyj0glnvovrkqsslk4rd8lieigv222ial94jmpz7afxd 24 -5ke38sp15h956ajda4xynclbuoj1s7wlkjxt6vys0wko9vg0 0 1n \
2cxwlal3dxhvj1hjw8raqnbs3w676aqa8n01x41u0jihqf90ygiza0mlxxasal9wxhjoufu9i8oq7ie7jalosi258pb2hbrshs \
7mic3hk0g6m60o3nzmux5thzfo5pit894pnhzp8av4sysigbv63vtv0skr92r520cbzfmsmtrnmc0blmsln66etabtbiucicrp 1w \
-4tzo5sy9q3gb5e6x9ko9xup4iwno51usmy9eniltty6a0vxx6drqfaa055vie8mxarbede4wcrmklgzxvg1rz7q0qiebpseb5s 0 25 \
-1lrdf1l2qjs7c7t9lekdzj0bjn5jk5cn8omb8pmw3pi92wqytywfgx6hfvmiya6zhczgeerrwdwogeparjws63c6qjmppmo \
l46gvt8cbl38cxigl55bivuf1uwfak0paa45ik0u34zwnkn2ebdiwuitaejlh05kbzyfll524l3oy4fll1s6150sln1g6i0zd 1x \
-g3z42k1oillove2kc1m11w7j8bjtrs36mwg9owggmsahsjzx98tib61vvm0zlhko3tg6x94d0uga74g3ne2r6n0rcyasu27t0hbl4qnds \
gq0qf5ufhs41xwviajfa2ulk55m3wy1l8mj4ja8vc3pwk0gytxwf0dnv2uq5wu96o3g5hrnr1l85dmjqtspnghvq6ni2fmyrds8bgv3tx 26 \
iwco6wofkliqcqekls6uu6a6jwdbc3ihms66zw1i83t9s7iudq5uvywj7je09wo67gh0qs1heuvy6e5kfehcnp95r9pajkwyws2dmfeo \
i8qzd9ndmo4f7ji0bhx16dqsipre37on64xyehq1gh5cltyvgastgrzumqz36ddajqo5zqwgetp951ot9li5ycym0pmzdsbqlkz98kud 27 \
-tn211osx3wc978jexav0bj0xplmh4nusqot2eavhb6oqhjs51wewr651no9tfoahkefbo0t5a2lzmbiosfvsonylfjv2rp7xomr3s0olibeem80 \
18ygnd2uzdeoql8li6qsbrmzvxsztk0c9h98wemfobuekokoznodf70wydl9msu049qnzix2paffl5klduqymc8rkf0w28lpsb4l712uplrpal4t 3o7f3b tro8w 4p9vkijm2sj 6qxsd9pc6mm8 \
@18,1 88b5m62p5ytiyceiookxs @11,1 234dzztxhk9yaajclbx29dhkwr5yf7ozf9on4 10vq8hvl1dszn2naq8edsoea3psj7jel667ivrrdmw5xlvbs3 \
8bs15arp3wkjtmqi82kxsro7sclrj5az0q3g0wj48syyerg1s mvj0ago1cjui20azywkrhghyb0h4kfore4yhz3owleewdjczlibnhl2dq9r89f610zyawdwhayv00yswdsxij8fuzfykj1j2b3 \
84vp94t5ebvni0d9c4u3by9zunav6sk8jlvh7trsmcrcs1wp5e4gmny2f70g3yyw6u81912wjezhrcip40qtyzu87l08clu6xa8 @j,1 \
3mcl1uk570lck71xsa5mtqihn2itvpetb92hytkbvh2emaydulkv7cp063f5hkggwlt1o1ux2tty4bv35lsqmp6phvlrymm5j0dz3v4iup2ps @f,1 \
33k2vg0n8tzdsycmv6hg0rm4zyg2sulb5dt4ko881x27d5ysf9eiz9sxhmmv26jt29dqp7t192euo4z6ifnkas5dz1tjt6s2wy54hh9890ngj7p99d6o \
a7j99aabrsyax7opddnqr5v80fkjdb4zlwronsozjfogmcgi5ucp9lt94tqc2eog0ckjptbgvx0tm1i3wrjxtwy9ta4zs7bd1lnvhdcgx03058h636eyx47 \
ob9bfr0k0o2lkcwlo77d2wp6umf36dhu9p4l6hmjqdni8h01oykzrg29ii4efw6gnn58tcefrd1d0uzzpgjkmki43mzwd7n1psaqdl6tdfj8rjle8fq77tcs074 @g2,6 -gaqvb @5k,1 -21iyqr \
@4,2 @33,1 @g2,6 -5wstn @3h,1 1e2d9 @a,1 wb3p bwo3k @g2,a emmlj @g2,5 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf \
9m6cnv4zsomv1ts 4dlvultkadwj7l7 3ugxv59749uqtj4 1izrb9ovcd1r0bx 3j2yaab8l7r1lua 6vxj9 5yc1s @1br,8 2v @8,5 1h 2s t @6e,4 133518z @wm,4 6 gpafm5 @eh,5 \
30o9ev @6,1 6 @6,2 4 4l7r @2am,2 7oz3h @8b,2 4mq1b @o,2 6mzwv @7q,2 xpb85 @o,2 c4tl 5yc1s 7 5s7b 7fx28 4 1vl29n @f,2 1vwkr1 0 4 @fh,b a @1lb,3 6bdcdm 0 1 \
3eo1ip @1ke,3 @9,1 16 2nv4ee 0 1 4mi46g @9,4 14 gjdgxn gjdgxq 1 3 0 1alg8r 7fx28 -1p9kdx @1a,1 2qpl35 @1l,1 217jx ntc74 4usx8p @4,1 4bvlap 0 -2dn95 0 o 9 \
@c,1 5ylofyk i -1hnk5sqop 1u8gvlby8 r 3sdpfosf0dv1 ona5g5dujzsw 19 dtxud260p7fvqc4tadchzvsdgxd 5zz79mx3jxhgqydc3h61wdx1npwhs j 6onof2ooyefnbt \
1ajg86hqc5jxps s aquhvj32362jkt8c9 1qcf4o9zs11602t34 1a -2mkt49xa59u73t0hkohlj4x75xyhn76ewh 47r9a3lsxbxb0i8ebrrsy6wvykm4rbsnu8 t \
2h9sxppnu18vrdsf5oagbl4az 4uhdu20nokpwzre3hzi9e3280 12 -jm74x3b9iwegl9obs0e ghgduy7yatwy4n526a9 1b 7j8872a7gw8js6316r43c9ulrpfkme3egub6fqkj \
nw1x63ibwvye8p4ngihku6aay82w71kk1rw5btg0 1k -3gbv6lmtzk5jpfnwnbs @6,1 13 -2jbgjvmw40yiehkufgu4dvdp7q30ffzuk978jk 2lc1s15cshm0h87r0n1m7y4t0yvf6cu9lkglx5 \
1c 1smzxl1ehfsuw1fbt4ttcwprqhyrmmwmtbd2v0v01vcwmxnyi3kxq0w 51r3duzp9juqh4bjzxip5j1ywk0ru459ftbkjeea4qqe43ctcz3bieh 1l \
ln31xng0f0ftddcl82eykgkvo9oog7otv9dkw @6,1 23 -1dlfgzn0cemtjroc8b6lm2mlexozpnefp02680 0 1d \
b0d9k5uc1n519zrm8dizn3unhz1y3dahwup1l1yca6rol1d8achad9muspk9vkp l0wthrb24is3autaryijygfte55q0yjvm9h78c1lq9rqytp5y1h5uwcsyocfisk 1m \
-jsv9jvl6i8kqgwfrzojd9rf2505472gk6b3q4e0w0 2bkd1rocuyvodvwpdsexte8td6zmte2y1jren2rifp 24 -wy9ep2nrbrbkmd7c5dunwggy50usgve9mrfxsiscg 0 1n \
36h48rikqmhlv2fceki45l5i8dup4jxoegf1p033j6i57jxpiyt22zy4if3l2dv3s05te32q87kvc3diynaaugzmmtc \
bebkd08wy5h7rfbj42q7a3q8mroljnhmrxwh8da65l8vv1y3h9crtsq8wohexmi73y1j56dpwhlhao7t4s6mjt6fjf7 1w \
-6xqllla1vwyg62uzvvixg4bpp0mha5ofesgm0y4c7270ji1dv69ic9e283g5oz4d6m0x3dn954cwqjpemiyr0mdh3b4 0 25 \
-syywan96k7vn1p0ymm3gydlso6qx9o1gilhtx6osmg0tmiu30sb52y05ad6csjx0hig8w6qszbofdfnrofx2k8w0 0 1x \
-aq0vam9wlwohxq4sr9blzo76nxipjcrxryfs7sqgnn8p3s5o1om3jpba0k72nrr8cr190ad6ehv3h8fu8pcyi8f0e0u0d6e7adi \
anjikrs8w48dm6kugj7iv31yxp9o3sk0ungcmldsewwbaky3jckp9nyicr5d17qhlfl9poi9tw4cf1h0t3hjjyf1lvtq08ma7xd 26 \
bii6f2vpwqsr7v7hbszsp2ad0x212p24ckxfzl503d9rzkvhs1mej1b221pyjjegrlip4jb3ifeo8i38kj8ur68b0gg3nedq800 0 27 \
-mzv21bpk9p9t62ggnn2xcctwbqev5awae3hko3inizd3p6ooodfzi14t1oijchqy8qwrfw1xdb7xsasxtit60jtlh9w9id3h1hlhv5s000 \
xkk1g94m6ait18vpjkxjkfpvm1w0b0lbq2t661rps17f85a9dhbgim1yhf8df2q2b7k2kdoraufv5hsqngibn9fauxxpdoru4rz3e77cyv 1hnf3zn @2d,1 46sgkqsnewe7 5h697l72sfyf4 @18,1 \
1utaado6wcgpwgcbxszk @11,1 mqaneiju6mw5flc8o0ouieoyqt0n5qx9g29ds0 @u,1 ffov75ldnnpgtvpntezbrmfga460eub6g8mm6oamww @q,1 \
3gfcnvladq9myz1g97pk98j6fna75l8z41ug0rq11asjsc0bgua7pnrc7hxhf6h7fhqe8hoadsi18e5tk4b5kyugyjnk @j,1 \
2elffhi27zvlxw89hs9hdj195mp7msyi92tzirp4ium7gi2w4povzhda3e7er0quf2airu80u6iiqojov6rmomyy8a0xdi1kth2xs00 @f,1 \
28xz17h7saizrbeum3kao5po26ema56yrj58x5qw989apsg3rrkfddobb1vxcs97qcckfydf6zno2avemukj0nb6l7sg7y4kbp7u6v86izlgg00 \
r7jijxd8gprhk2r9m0fjv89wp64singhbguy89v8nipyk8gejmcyftxmvug8lk5sheb9vxangmgzpprnimqpzzcw4x1ffwv5pxiqwr3mb2rkoftaf \
1rrif8ejtnotjg3xyevzv7vtj9vpamx6ngawnuixp21v1n2qk33lv7wp2iz40migjtgyovhb601vv7h5u1280uq3g1xr76mhwppf43or0fqsc3dqofgem8 @6z,4 -8onz89 @m,1 -epn27 @71,1 \
-nkl9 0 @4,1 @4x,1 @16c,4 -7n8gfd @c,1 -1gqkc9 @37,1 20oq7j 0 o1dih @6,1 @16c,a @7b,e ighi4ajg1av6ph hb48e5ne18ccow @7b,4 @71,4 97 b4 @6,2 1b 2s kx m8 e9 \
b4 1 2 3v 1 1n @65,2 g6jhmx @75,5 1v @6,2 2qkxqp 0 2 l @1ih,2 3bwqj evu4g @f,4 @7z,2 5 1 0 @14o,3 2 h @15o,2 7abiv @10,2 l941h 0 1 372u9 0 1 htmmh @10,2 \
7pzt @17l,2 h5r3b @6,1 b 4b3mj tro8w 1 2e8axz @6,1 @1iw,f 3 1 gjdgxt @9,4 @123,4 0 @zo,4 29 0 1 gjdgqu 0 1 20 0 1 3 2d1x9z 1 1 1i4hwj 1 1 @6,2 5 @x,2 \
@1z4,f @jy,1b b @1x7,2 6 @f,a @1xv,6 @1y7,2 5 @1xs,2 4 @c,2 5 @9,2 g @6,2 h @1z4,2 80q3uv @f,2 49bodj @9,2 3d @6,2 7 @c,2 b @9,2 @1m8,6 7 @f,2 @20d,3 \
@1zj,3 @39,4 @1zm,i @3,3 @1zp,u @os,1 @7i,4 @3,4 @pa,6 @pp,3 @9,2 b @pd,2 6 @9,2 13 @9,2 57oofb 0 1 6403tv @c,2 2n 0 @1ne,4 9 @o,5 2 @x,5 @qv,m @26,4 \
@6r,16 g6o913 @9z,1 -156zbz @9y,1 -2te6ll @4,1 5how 15v1h 1xyf0l @4,1 1ru5kj 0 -13tpz 0 m 9 @c,1 115oj3a i -3j7f81pv 4l590ukg r 6zhpkabvg3 m4f5klexds 10 \
9g8lj uq51qlqqd4w j -4a02uzncb qdmj9dbkw s -392osqw2bc3j ho203mzpyaps 11 -gx0pirafs09 c9pe2iyt0tfwg t jppn6p18l8w5v6mcuhz 104shxwlsygfynwvx76k 12 \
-njqgvmy1jairqzoditap 2sdb5u6kkfpocafco7y7k 1k -3ufc43qch12ipczk qz1ablnry7awklin 13 -41oa3ovafl7y4peb95nhqf59grb3qnp 9ftvl33fr0bf31wxw9qouvtk0ls2lhw 1l \
1bdocjrwyoce9vku45u651zu36etq8 3ec71twx12zsgxt503i8y5p1g22wm5 23 -dh4k26qnhx4ap5fk2t1dcwpkeg5kow 186ejnsvxe2xa47it19l8c21isr1rzt 1d \
-1es86jolng1z8taizvg6kypqi7sloz904hq5jd18g bph9oawajq2m5cdubnrbgvnn6gc4soc9p6qyhavdv 1m -3wo605v7w5sdtscm4u4y0rhrsmnc000nzla2ahc 0 24 \
-5azzyx54vep1wp6wj3i8ydfins6i001p3qjtsm7og 29ycvq4a1u2ib1eow9mb8a5li96cxkqdvwb8pd43p1 1n -e8ige4a4j2e3y3e4vudc66spk7dzpx43ecnlio2x6go \
3so6j55ntbkceg7o2q5bhr8acj1broeerepw0ffi157xfb 1w -5so1cx7y2oizj7ljrhg8dxgw2hh5wunl4mea3fsybsr8hn f6oq4kmn9a9dlsuoawl9z0x5e45b2pln1mvk1pq04kvpp8 25 \
-5j0186u939mjv9nre5sqsq1qas89ayp9nqydxzm40vja3v 0 1x -5kqz4ob6veke27718u98yb3avo9fv9io33pkm219zzml2pil8cnkrcc3 \
62sh1t09gad3f98bgrvzu5zl3qyfepuzhpq3yh8xnxz0xfol4gkrbnwa 26 32zipm1f1tvd6ftnvuv8vbg58hua903p9du0uantu6rzu7huirwlrc3g \
31e8iwi4q56jpmm5qdxzx2zsjvh7pcxhquv1z8mgtyzigpuak8adnty5 27 -3p9evl26rer1nc9o9j4rhcw2gz8dxhzw33cgcxmagg2ea0u2cys9vm24qmzhkmj \
61to7xorrjgm2d9gpnmupdtxhgp95lmmh63ndcxusw6tldnp8j37xntf9fxp2i9 iku9jn @21,1 5xnyxlwb y51lxk5palfk @15,1 1huwcdnr08j0ikcu8 @y,1 \
c78hk9uqyelwu6ircplb19q8qgi14ow @r,1 b7f0d5jef1q2fe8nwileifh1bydru85ut5y47y6uww @q,1 1cemj42pfwrgapxj8pbx7k9zd9x8hgrnje7s5kajz8fn81s @g,1 \
77lb35lycxkwhadt2m1xh7a8ecfb0fx7cezs1fnt06c4kdzfnq1fss0hs @f,1 fe391r9f2wzhq84jekmwq9hsr05ssacj2qhir6amgzssmcpoo9xnve1xvckwfvbmnls \
1z91qt0fls3y4gem36rra2jpgknk1sfm8ut4iw7qtltk5cathcer49nbkoi2hbdg449hzup 4nbxkg1ly4h9jgaj9miodww815lqb4g409hj21fvdgvpqhu86nsxm3i5p0y62mthx46shxozcw0 97 b4 \
0 1 -als7o1 @2fo,3 -3rg44h @2fo,3 @ny,4 -izinof @8,1 3z2tfd 0 -1hknu3 0 41g4u7 0 2cjd 3fgg @g7,2 0 1 @gf,2 5n29 3fgg 18sr63 @i,1 -jyphbb 0 -zcmir @tw,1 \
@13o,8 kibwb3rosw4sbsnx ffiljwyywgn9mt4w @13o,2 l2ou2j @i,1 @g1,4 @gb,4 1 2 @a,4 1h 2s 2l @uf,4 1k9w291 0 1 @eq,4 @1yy,2 34ddg3 @9,5 6exub @1g,1 @1z7,4 \
2t 0 4 189ax @vl,2 ndtdl @fh,2 8i6ir @c,2 ca3ix @6,2 41w5p @nv,2 a4qg7 @1z1,2 def xhms 4 31f3jl @f,2 lw90h @1lq,2 @13c,g @1um,2 @1lh,4 0 1 37uwrp 0 1 \
dbik4h 0 @1fz,4 @1wp,6 @fk,q v @20g,6 @3,3 @1je,6 9 0 1 w 0 1 vjz 8dvob 1 ghn8fy @o,2 13 0 @1hn,4 @20j,f @hk,w j @zl,7 @2ki,4 1 @10f,3 @332,3 1h 0 1 \
gjdgrd 0 1 1b @i,2 b @o,3 @113,6 @tj,2 @u,4 @110,6 @10x,s bs8kq3 @15,1 -q9xsv 0 8zdht @x,1 c69 3fgg iei75 @nc,1 1xkdff @19,1 5vg1 0 q 9 8zdht 2scqsvu i \
-cadr1pc7 ce0n4dhc r 1o85cyn3bbt b2bkcp0e8e8 10 1f8ypd bix1p81wtqtc 19 8sfhu02zoujyu0r3z65c3lkobd0h 3bcfn3irp8ftogdg4iaz29xf5iquhk j n9qedtmrp02gn \
304libggimrq8 s 6qqdtsh7v2b3k7j03 148gx55d9jfd0jqww 11 -913pyo33ij cknacuxe8bjtf65s 1a -2jxn9dn9e4cuac89si2ma3wwdkgwzp0x0k3 \
2esqq2ybr5ub7zi757jh11fe7bofqorgf7g t igzo105ymcdm7httzb49ey3 1dx7s20fuz30hmr7np3r8pf4 12 -5n5224dclikg5e10h7vly3mn 6xm2wa27avf2g5s2ahis7j3k 1b \
2m00sos8dvt2tn47p53qsi52frtnw81efbahxakiy0 bysbtsofnuorqnsnbf6o1mdvhg7vuqmwyxe1e29g9z 1k -hcaz072qk02s76qkb9c 1v2wmlfjfoj2mz2ksb8n 13 \
-1bxtiln9wosoxcsy2dhengyd4dim2e923quf vvifs32box3x4iwtiicbql4iu0rmal2lb2p 1c 5ivjysj035ltxylj1q9hk0a5l71dbgiia3p1nkdt5dtetzac153wg0 \
og6byx2fwn5058g81roh01syagwa8fsw6ypogrwf0zt59t9bpldrqp 1l 9sroh5ymrwi04w9d1q8w3ocbwgwvpthtds0 @6,1 23 -baffj9yensjkd4qq4ziqhcdk81kdvd8696o 0 1d \
2290tqgivy485eapkq4kahurwglefr6xyummv5zdmkd6abahwy0oghek73npc0e9yclc 3ug59zhssft67sug86k7536yvr6ofmh3x0zhe2hucuz0y4gv89iyk0mi6pivwdmwqd01 1m \
-10vxxn4a0ohoxww8l2y2tas1um203esjv41okmf2zfv07cz2o 50hzf7y4mw6j4f1i0u7j6nutystzq2sleitc3jwrwicl5joc1 24 \
-2jwgvpuscocpv87sw91xd1oxwp5x2jstq3ssvl0weuqxrjnk0 0 1n \
105vfvxw6wvrlpc568nbdv481wdpcapre9wgxqj3tzxohxio9w1yyjq6noxvfd5vnahie38xn780w3ch30stalhxjjlj9t8w9x4w0 \
2wgod9hqt96ks72r9pm44ljooinw101p24ylo2vyr2w4u6a8lu2ibxq0525oqaoqar26mwje2sq83zytxwgecziqpfsp7pforadyn 1w \
-1xnz9huqxwg2ijxmus0vtdesvcsuqyo4310606cr9ndbd8utesb42iccfj3whvstpymmf5erjt51etb4t7qv8w4vut7k8lft2snpc 0 25 \
-e8000n7fwjmia3yvczw8jb5jpgtaklc60osjoqy9spjwn4kohc3jxw7hknbvfmfe1lvasftx8tcyao2qeruxra77s74x57fdz4 0 1x \
-4axxqpaxv5j83xslugch87yh37h7j2l5u69x3z8g5964l6j17bdfinlo8pp96xvntvgb6atrpo9j1nw4fx2jzx4tskiniju5moyys42tvs0xr \
4lwjgezjxwy6wvj0z5guuriretses2qhivpuvdjyn2djln7t1yrwez5atx4qcximuc04rpg10zx881iolzhh74fjk8m1lx61uc76wtoay6wp4 26 \
kqklt0utv78bnh8qhdfdgbiyvjsisyhehe8ok5lcoee3ippdvy6nctpyrcvkt4qh1yc420klaxk8vakg2xg63ql30jdnni7h0xnh9cizov20 \
kqkfjvfzqm9v3xvme6luufufcq1uicb6uyqcx6ztvsoy7eh4quhjve5uqn3am6tusi0lgoi4mhnj06u2qxone1xy12r78n98aiwd3pjd9v35 27 \
-8s1zko0mfke784fm81rk0nbzqjgt5fcubcbzokv3yo2n26i2qd0li89ni1fo62tbbry0gfznl1c82waa664qbk391ub53zajj91212swsjv0h8wv4m2o \
du4tdxq7kb3oj8xr8hgc0p51q47y9fcv248zxfmiiqln71wu8ejgcxjof02qvas9giemsh27zyf8epk0xkpg8x3qvgpgf8wlcq0hdrstxo3nddb0k5ov 1e6defx @2h,1 obu1f6eilbn \
2k7cdlsfalyio @18,1 64rpj8jrzstdhksrdgjk @11,1 9d58yx81dnff20fr8rda9v2kqhyt3dgd71fk @u,1 1eotv9ds2wlzp4p7ixr3n2ekj3vhl39o5moy3zsvlgtse8okxs @q,1 \
1awr0r1pn8ydpcymwmvukelt3i03sgp86wwk6q67ygwzadum783l6uu2eoezpuufft1m5639f3ex705sxb9im9koita1hxt45dxvr4 @g,1 \
2r7hday2bl27kygtmq4w643frrjh9cg53d6jxdnqjfzrriaqqc1cu5ysnpa8nfjn8skfp22u3j4hjzhxbyhi067xp1xiffrmyi4vikk8ivtfh0zk @f,1 \
z0gk8kes40xe5flb0a69xi9clx7pbn7qltzj6arp5sm6k2164f8jkugcsppgcape2bqga0n78o2tylydjm9daiyc9wxa9iuwwwi4khk5hayrs8izolxmvzls \
ltef0eq2obfmvlkc6928jpceok5bb3u4e9a3ehijqra7vd16ixftqid1nddzks71sxp6ydduezs1cxm0jx529w1g8q064wrdfr6i5zky40cnhjlo5c9d9s5a3bz \
1gkakd0qgi4km32r7o4w92uc89eyh7qz2bn9ikk6fakmyvyerijbeng3ybei3gq72h8rsvdqvfcrypwvgs576x5tjk11gjhauo893civryl0qo5ktt35b9u1tef4kpvk @ct,6 -3z2tfd @o,1 \
-3zfnjx 0 -1zjepp @ct,7 @4k,2 -1pk79j @4,1 21wq4j @ct,b 1uysd @b0,1 @ct,1 @g,1",
  "@ct,2 @1zg,8 30exxs3nmxl96y5p 2ewkwbjdekvey29s @1zg,2 k8hnyj @ct,5 57 4g 97 @sy,3 @8,2 @c,2 1h 2s 4l 0 @5w,3 a3 0 1 197j37 @ry,2 @bh,3 35 @7b,5 @6e,4 \
@5o,1 2 5m6zv @bw,5 24hmst @2c6,6 @68,4 2 7 0 1 l @u,3 @7n,4 2 12i3qj @l,2 cesdb @9,2 1otjp @f,2 ymmi7 @9,2 17z8az 0 1 17z899 0 7 4y47 @11c,2 4ozvh3 @c,2 \
4q9ygj 0 3 @1u,4 @dk,a @ly,3 @1vj,4 @1e5,6 @nj,6 @1dn,3 @1dt,3 @nm,3 b 0 1 2n @c,2 8l 0 1 65fhix @f,2 48igtv @9,2 2p @i,2 1x @9,2 21 @9,2 1b 0 @o1,4 p 0 \
@1uv,4 4 @l,2 d @i,2 @1rp,4 @1l,5 @og,3 7 @1fe,5 @1rg,4 @1ge,5 @3,3 @2f,3 @33,b @1sa,7 @3,c 2 @wg,1 2 @2g6,9 c 0 1 n 0 1 4 19sq85 1 4x @x1,2 5fel9p 0 1 \
b3yuzm 0 1 7a 0 1 2m 0 1 1e 0 @ge,4 @r,3 i 0 1 2 @xv,2 c @u,2 a 0 @1xm,4 @y7,3 1 0 1 6 @f,2 @30,6 4 @3,b @2x,j @3,q @2u2,7 @2te,2 18 @9,2 gjdb8j 0 1 5g7 \
@39,5 12 0 @21a,4 @2u2,3 b @u,3 @r,2 7 @6,2 @2u8,3 5 @6,2 @2x,c @2uk,6 @l5,7 @2uq,8 @2x,s @3,s 60x71z ntc74 -gi1v3 @k6,1 3rzi9 @c9,1 1lqorh @bt,1 didnj \
@ew,1 121bg3 @br,1 -7o4oh @6,1 q 9 3rzi9 4bc1rue i -1wen6vsv 2eaozgvs r 1mnlkt2kb9 ihvekchn5s 10 -137pjch 3ypwjhvxgxgxs 19 12iv7nk9bh24ki9jzv393h1ih3h49 \
usdv3ocbvt99ezshweoxrmwwhn7n8w j 24duph66cu97v clw5fogvlydg s 8ryo4hzysyvcrl8z xs29ndfd8cg0a3k 11 1hijmho2n4mu3 kunmefedi1gjq8f0g 1a \
-2i93y853en3dd4ff5vjcxp555j61x5nn9 1yehse6oqsjankroln4bkj6vky32wkq94 t 5cpi71uq5csrc5sjbz7kzj 8ql9klwhh3v8wdf8cr2t40 12 -ys2io7nbv79w9twtj1x8r0t \
o9v2l8u8jiqspxab7f7sv40 1b 66guqtwxhmfo8iqoumwwi5kox2l0ktiig9bw0ot knqfhjy81m75apcm6b4lv6e47uhx3cr2u6zqjby 1k -4tv2o478y6m3vc03fk tcs71j2tx0k44w555r 13 \
-2w80ot2bdppqxv7tje0e4t8q288xtp8rn 4iysosag4z8tsejna6u8aq9rpbymjnlqg 1c 2zm33rfdy55w8rd0flu410d2p8d27apqlhc5phcbhl1kqop1eig0 \
7q4ila1lvtm1o92p66t3iwonbbwzuipu2p5iqjjdheot24ywx6e5 1l c7hhmbukt6r0ml8ypdp82zlwevojpn28 20iq33y63nlqxp6xxvheup0dy4s6sjom1 23 \
-15gvacvdm9bvcr54mvcwaq5db6kltgxs0 0 1d 2ax8j966014fus922ga1p20o0sdv07nq3b1snawd26dquhbx138q1k1qdusask1hts \
4nud8v6b8hn7d5x6hwxhq1n8n118q82o5os8mqvrnugh5q5i7c0nahv7zpexcr5qhl 1m -1ll7er3a7cr1wvg8j15lszg17sp8pq6et0ezi873c5hy6f4 \
62tmasby0wd2bgi463rij6inkhbh8tckmcfibhr5igza0hl 24 -21m5hpfytfa4n1rn4gojs7l33pvzfnxu5fhdqrqnerwijnk 0 1n \
6taxgfkizkpsd5qwpi31ud8oocsqspde5s7z76amvpzz7uyb9ko5bujqhgso7nigc7f6qvmwll8ceieokq6mztmjcc3oms1gxs \
rxvk4my7ali7e3wcz8kldc6b9g6ztywp0v1dsrfwpiw69d1yptvx54a4ju129binsplghg08tlugpzl6t4fdr0q8dc01lpagvn 1w \
-ghouz4rt3ei00tp5bzfyey967x3g3ykarf0tp9ahcyhgjg7xt6smm0lvs27nvacgtg1ubmt8515labdnv9xfspy15rgu82zsao 0 25 \
-33x9azcxkcfvl95sgsze7qzss3ad5rzrky437hssun94r7pmirima90ed6d89bsogf34kcwqq4fzqj2p5ichjdl4lwqxa6f4 0 1x \
-84q48g840aqned729zt9i851l1zealtqtfz2jr4uxlyrtfoqw6p59zkum1ftnq7ly6h6lkxg5xjii6alqar8fnrn92wn6ec0s2ykdsbskhi3 \
7m2o2u8imrezo2jcxr381jjihzgox3w6b2ii3jcrozpdv8d2crvlf0qo27f2h755lz1xl84t0opiiwd99qk9ssaywu0kdcmomb0ucjdf9h67 26 \
8u10fxy8vv5l2x10tdbecizc4f1rgtgoxkd3yq1hl0yhqw7pblryoud2bbdqcqmtdni48abxtuun0xx8aprq5o146yncnejlin1dcf650dq8 0 27 \
-1f9f2zd8jzw6uwsa8a6hc2b8ycsx3hwhc2pl07jvhg2l9igbf36liebdnf9h2y1pi2ku8h1bvqh988jbks08yhpd11wo6bosxxduipauqdw2b2dgvb4 \
1ywymi5bt9pomp4mrn1m6cx535qx1i1sezalsqxbv0ubr257uanh5jx80guz56839nvzscsd3by0w0v6x8glhc3s3lexxrxb9495ncjek4j3mgp13zl 25o0vx7 @2h,1 mp09s81kwbh \
1zcy9qxyqgqgw @18,1 37ub8g5jv083xlqregw @11,1 da0t8l3hg2i9qukw21jl4g09nff8nf280 @u,1 10uvvzy63mxqsdo8yf80wz260doay74yvc66n6o7ompnmoe8 @q,1 \
7vjfs0ckuzqug1wbjeer10590va1y2b7y4af59nxg2a61ah1xcqt5dh7zzjdq5bfezrg806suqol4a7ibezlogp29bpiigyox6o @j,1 \
163ra5tu84yxkwx22l0bjymdntgwy2ftjcqmzjgntj30x2bm9wwe3td0nmk6sf6lp5ktbradwn45fsjounyodwuvxskkykfxd211tceg7ala1ekg @f,1 \
4g6bz43zzx89x53aweozc4rmicxcfxunjwxl30kk0vej9o9l050w6ts4x22e2519xff7ybq4l158x40e44nc0q6jdxpe6y9ukuzkj1e2s808nj68hy3o5q8 \
q7s5dxnoyznmkcjrrdjmwkvsl7djxhckgv66el9bj7agmu05nto8w9ge7edia2lnzm7hriezacq1aqz5plhem5liqax9whl3kpzyztvhnct5g7sb4xcedfih \
1nv4tsswd4ubat8f5wpxnd6gdnk22681hyvxpvc4jxsazdab4e9c89hl3ct8bigx8mmjuxlstkyj24h5rplv2m68mizxoay2u59oashj2svarhym7o96xl7oc6utc @1bl,4 -fke95d @2v,1 \
-2x0a0n 0 fgr8n @fm,1 -d4j93 0 e9 @j5,3 -dfy1fv @f6,2 0 3vt6y3 0 @it,2 @ir,2 @iv,2 0 1 @ir,2 @iv,2 @it,e mf3wgjbbx67mjux @4,1 @it,4 @ij,4 7v 8w 1df 18g \
2p @1jc,3 @vs,4 3c 1 55lcx @h8,2 pfou99 @u7,5 5bhq7 @6,2 ithsp @55,1 2 4jt5 @5g,1 2 5d4fox @1ar,6 @oc,1 @uv,3 @ih,4 1l @1c0,2 o5vnl @ie,2 dtbl @3b7,2 \
11iau1 @x,2 1fgzj @ht,2 lq5wp @6,2 54vpx @qg,2 43won @9,1 b 4p47t @1c0,2 4p3hz 0 3 @2io,3 @20a,4 @ie,7 4 1 @1j5,2 @9,4 89oqgv 1 5 @9,2 f 0 1 19 @9,2 \
89oqdw 0 @2t2,4 8 @a8,5 @l,3 2 @i,2 3 @10,3 @6,2 @13,4 @19,6 @3,s l @1e9,6 @bk,4 0 @ee,4 @3or,6 h @6,3 @fw,2 1tth36 @r,2 epjzo3 0 1 5 @hb,2 n @9,2 c @o,5 \
@3dp,9 @1eo,1h 9 @xg,f @420,3 13 @9,2 2knr6f @f,2 be1yg5 @6,2 1d 0 @1ym,4 9 @9,2 @xj,9 @1ym,1b gi6ujp @18,1 -mx30p @1j,1 -qr9cp 0 6xy3l @9q,1 togp7 @6,1 \
326b8n @19,1 -uujt 0 m 9 @c,1 ht60pr i -j86rwiw7 tbf3edxc r b6bkp8rloez tgdfv7lups0 10 8ipt65 awqb7k5fdjpc j -gsxvwl79ajql 1h92y8hhlo8w s \
-8zpxqh0ug9b5lm5 zo1xnmi5djto1s 11 w65tp6ou0bf jtd2p4i2zj0hczk t oqcw45u8i3fzyx7z4vts33 ypc1g2sqyo6d4zm6se8wyg 12 -51ins1jcjm9zm0fcdayrse \
lou0wjqyuo3z7m9d8qwklj 1k -y8ysg2db7hp731juv4 cyb7tail4xhe8jqtfib 13 -ryie59hiiqniu3ps82nc5j05ngsgqwnwe3t 25pwo91pvlxp9xvpy2qrykqkrnr7299du46d 1l \
5ug8197eq1royk08vq25u78walna6eicetc fjkxneqrx6qnl6ce0jr6wy45j5ft91vkf8h 23 -4oh7imubnotfl8k4ampkmh6gh0n275rdvk0 0 1d \
-15an1mn0qjup39gfhrhgp1ts94mwx9ysorm3fl44114y9v9c cmqtm5d2b7eaby6nuuyugyd7cn91r04nvmjge4qzuzesf6kv 1m 1xh22twm8oi82h2dpfhtfaxgo9cl0kexovqyzprhwk4791k 0 \
24 -gkh9jrc63fmrmkjsqrr8c1dzlvbol1ylvpawpibo733jy80 0 1n 110za9r9ct59fauli9cw3dmyg7moqpnjkbvskyd0g4k5r49nf2xc \
kngsvl4354xk7imfjhwf9urannbpw9gom66jt72cdbh55gjye95id 1w -7mg5a0vis62cxruc9ubt8p05tubj4q0ej7jhfs780rb4mfhkaof1j 0 25 \
-75hrdb2up3poylgsn5zkyj95jzxm4qxdclhcc4e9peklaay32m2rp 0 1x -di9zfh0dbkk5fymlo1apafj3157teeuloxqvqz3n1enebeq10a8pyllstxd3uy2 \
ek122r7ji42ro7spbn64zuzkp103otvby4im38yttr6h1c6ywgqq4x3s357m6wb 26 fdwxcfxfqezbced36pn0aj8p5zqijgkb1tdgb1m6n7yw8ynvnsou28a9jgyrgtc 0 27 \
-2j9c9kjbwioykupa4usxaor5uyvjsb6ffktipfxbthgzxdom90nwfmdu55hlwqhsrkck95 4ejkske0plctl5k3v0wh2r6fj4o7beacp0lb79a60bw6w6krbpeg27b5jlp60hvfax14pb @1s,1 \
@29,1 25n3sqwzj @1p,1 @15,1 f3n08mtzly0n3ufr9j4 @11,1 3m7c4rj6s2sk8x6243yhpvjovkf3ndwl9gcg @x,1 zlf1zm53hn28eelksh1c6yd7at05802ds3l0iy1s5dgqw2rk @q,1 \
5swnh4d2pmzh2a2rcw99vt3p7s7yku41riiy9je9c9dtv4bygub0n4 @j,1 vdpa7pyn149aqaw3axyw8htcnzboaxwrcps0dzhopbt1ijkt06ow24kl599byb5s @f,1 \
a1xt0dbh6edokavqnn67nfo3gi0rokzxhv0j4wqlhvkotetzqnrbd3448oskflhnhote91vmrk 1htfyqy7rk6zghseml0eucr1w4pxrlvrcypx3rt5c1tl65fjy78diiu6659vdjthv41rh9862s40z \
3cgclg16n4u6zzr9vtoc8y78axj7jtwjz2rvr1c7i6hylsurwrp46r3d3lm03r9ww7d2k9a4itu6iuhvk 7v 8w 0 @3q0,5 -2cnkkt @1ac,7 -95isd1 @c,1 @3q0,2 -bp5p1 0 298z91 @e,1 \
1psp 270g 1vu09 1ivb4 0 @xj,3 @ey,2 jgc9 ilsnk -i6ynqr @e,1 -41pkr5 @k,1 @3q0,8 7a1er0tigvgb4eg11 @3q0,3 9of4nx @10,1 @eg,4 @eq,4 @1ac,4 @3q0,4 4g 1 21 \
@5q,2 119ovev @3o9,5 3 @de,2 @7b,2 2 @394,3 7r8jz7 0 @f,4 g4gur @2ef,4 @5q,6 2 d 0 1 1h @xs,6 @x,2 5whfx @19,2 2j8fj @1b0,2 fg39 @19,2 qnqlv @f,2 2wi3j \
@10,2 15su9 tro8w 7 3ca43 @9,1 4 4tznvh 0 1 4tzvi1 0 3 @8e,4 @xd,b 1 gjdgxz @2sw,7 @2bf,6 13 0 1 s6 0 1 gjdfzc 0 1 1z 0 @2rh,4 e 0 @1a0,4 @3qc,c @s7,i \
@ct,15 @3,q @xy,1 3 @9,7 @114,8 @za,3 @111,3 f 0 1 2r @9,2 3chozh @f,2 sco5y 0 1 v @4f,5 @1vn,4 @10g,5 @1oq,c 1 0 @zs,a @1ow,d @2l,7 @3l,z gjdgxu @3l,5 \
@3ti,5 @1vb,3 5 @9,2 n @6,2 12 @6,2 dgvn8h @6,2 32htfn 0 1 x @l,2 @3uo,3 j @c,2 2 @6,2 3 @c,2 @1v8,3 @3ur,6 @1v8,p @29,4 @6x,12 @3,7 3r7lds9 @bh,1 \
-2dz4j5 @ba,1 abl4d @4,1 vcuv7 @4,1 4za4an @4,1 4oqoq7 0 -1233 0 q 9 63ap 4laq0s i -2bzzb5fcf 2eg37ov5s r elgrz2adybl 37sxgr7xe2v4 10 1dalduf \
3ko56m8t3n6kg 19 2486v40em4dk0xn93yvc3ok8uufef 4nldrsh1k5zc6gpz54v324y4172lo8w j 2v38lvk6gqmnz 5s4snkj0o84w s 365548kw2qvvwj5t 7qtaebsjekb0nnk 11 \
1dkdcleh63rh 8lsjjx3pk6k8qa68 1a -btf5kk7p08318fh0gdqs3eljrj1pxu9vf awlmfbeqnbwfc46uuuvjqocda6kymmzgg t 3bx2xtk4673lyh7di8illrx 7a04i9j26r3rnpukk5kh5ps \
12 -18to951fzwpxy9mtic81h8nbf 18h4rjm8hd9n10xytn614uxj4 1b yfz1t7btnj023v00g0x4yoxvm5vmgyl52qu8hdrqx 44ynvd44vu79vtnkq2c3mv3biletsbwmbv2d6n3bcg 1k \
-hiitnwllchdwdtauk8w 24u4h4ibw4fdgusi8nyn 13 -4ywh409dtz11x90nt3ot6x9pgoi6p05ot3ap 3i06ixutoa7wj8rju2f7wzbeimmya8w7ks1o 1c \
8q5yz3nudqqcy4bl3faafvqlp94p9ynp1xjn1k2phiasoguk86ds 13e0hvku3w1w72tuekl88i06uj40vh8342wh4b8ebn0ct79uef2vh 1l mzc8zbw44kkrzb3u7rc86umi6m3px2twjk \
23lpikbalrqcbjnqau94qzl8pks665c4jo1 23 -ssk10rst4h21k4b3mynb6hpe0t2apodpts 0 1d bfmjsg15i7hyaad7pf15m73k0voumxwbi9l9w0zeee4e8xp70jzubcwjvb4y1dceth6 \
ky280hl68jlifcjou52abzrc8f4ur0zmmjzw9tx94e7clux84tf4jp2pkfzyn73fe8j 1m -1pwq5vmy0375b4wr9ya06i3wdet2v1wky3fbgllks4yukul1c \
81gsefah7tebijgjakd02lx6xff5w2ar8pjb0n1aq5b8wrgn7 24 -3wsrsctkf8xav8u32667dklu1nb9ckwam321687y4jmd9cidc 0 1n \
9a7vntjsqd79oqigorja80fflm2jypv04t5dt50aa17kct7yhe9e0wyr0fjxvkihbyjpr0rlubf9x42razbo32159w31nfx5jpc \
svs9mi4prgndm01bmukjcby7g2vtw270i99dywv1crrsbd66mfkxty1jp7eg23j1xiq9y82qfubi7qi1lxhewsyilv9eg74sq1h 1w \
-irmhmnc81ewnzmvj3apg0cw7tu638ipdxa85i7eaeo5xre5hs4fnunwetjggsqil72x4kzockbquuap8o7jzrmy0i1ooz8vhh4w 0 25 \
-in1qs2qtgjjyhfarqp6kylo9qzzmqoyylpwfvzlu9y0d8n7zl7wdtt80cbo5zdopejkv9qdz21r2zaqejh7nxc4jzgr0ns1z4 0 1x \
-l2k7tia3n9sy8oe0rszxgsi77xl4mr9pbugx75lk7fyqs3ofgwrzjbv6nzmutmtdl9jysn1n8yt4zsaub6an5u5mhdxpnpz6vzgy0q3dmp44 \
mf6uhf6do2mon3klh5wt4upz74og4jxul6hy1twy6zw4ohr31z2w1vuiugncffzajw7hzgvuvojqsp6armn58pzfmo396bw5hd6jojmmfub7 26 \
nofqnxu0qpzh9vm9x03jc4kbllj6ibikz8iv9fobpcan7ju6p46obxal5fp01hmhd96dany3yzwhnmmh5tde8p6vyv52dzigwxvqehw6ob5s 0 27 \
-5h9goua16dtchvx80abeol1xwaami1jxcnfobkjuwf12cueap4y2mtzq9yqfnhuas69gczzktrvf1f21v0otmxr96qf7mlxdu4rvfy8k30m6mi2fke8 \
8cl2bvbtq45chmcb5uwbdbjmal8w1pg3sc3ayes7av24rvzw5pp1zpzslwzmopm5snjyatlk6py8e12ktge60ayq14x21rg5d6nzxoyp2i0qtv7tawf 1y0sitv @2f,1 qz2dzybfn 62p4jda4r28 \
exuvbvkb8uzm9zjjonqh 1e05rzwidqavty77f5tkw 6at4joxvtb70ymz6wire8yrq4qciig0dn03 1pfr6m6x8348bfwv87hmqej1bj5tl8ugp8n4 @u,1 \
1yj7g7hj1wv0hxb6cwwwqhkc7jitatapkyeja6zinpvzadpyio @q,1 \
bn4ggscpr01tzlc401186hmhrsej0k3ypvs7zbwpe5aiizwklikoemk1v61y77ln9tkd4f19s7oyx59tbswdlkpuvn2fsx5mmby8 \
1v9kjg9j507w1xapsfhqfek5xle1cdntjrjhu5hqukzoe1h995x8o5njkjdy1abxvnomhyenkn1n8e3iwavxfq5yaw09rizogg3jn1mvvbixl \
1sm1vwe5rbhvr0zof7iozilufyafmx2w1ehydb732841nwtsnyyxpojfvszamcx557emj2enb79nzm7vgpo71gtnmkgut835o2m0lqpchwt8gikg @f,1 \
lakxqa3oyn9tjd3hmtvx4wefyjtm39o7akvsxdtm1pb2toca6p1ecom15h68ermgr0qb19rtkk43pwv9qt2n6evu7bv1lidpj15zl8widoelnhasviefxts \
90fpcl3l286z4lj4cu12mk99op3hm75jfrtm5igx66e23cbaeekdpd27elfno0xvq1s6afidri348it7gd2lmvxyxc4sivketf8jka91sv7yldho6tb8pz1vsb \
l58gisdr77rs8zgoqzaqnv6tofqscpd3ox6l9wxkgqbf8lsy4b4m8ioyir1xxunzhf4t9hk56wrfa5448s4kbpmv6rc9w3fcy766du55qm09pmhs49m70onlv1w2yo @ie,6 @3s3,2 -17lasj @4,2 \
@ie,7 1 0 -1dbnsd @3f,1 1ci96r 0 @ie,a 34shb @s,1 @ie,4 @x4,8 1e6z5am85sqf3ylv @3s3,3 ixr4wp @1fx,3 57 4g @ic,2 7v 8w 1 @3s3,3 @2gi,4 @1fx,5 2j @gt,2 \
636rxav @vg,5 1x @2nt,5 @hq,6 eecn3f @gz,5 2j5t4h @1fx,b n 0 @38d,4 @pp,3 @q7,2 2 8xxfj @ik,2 qy97z @o,2 8fxqv 0 1 c00t @10,2 120s6h @9,2 120s47 0 7 8fal \
tro8w 4 3h2j0b @r,2 6x17sl @29m,2 @1on,4 @ik,c gjdgxv @1fx,5 0 @vd,7 @3bg,6 c @i,3 pvw1h 1 1f @49k,2 4m 0 1 b6akr5 0 1 5d2vm9 0 1 5s 0 1 22 0 1 14 0 \
@1fo,4 i 0 @3ca,4 b 0 @jb,7 6 @1i,5 @19c,9 @1c0,17 @3,9 @cq,1 @3o,5 @ez,8 @e8,3 @495,3 j @f,2 3j @6,2 fjiwnp 0 1 5z3az @eq,2 4n @9,2 a @6,2 b @ew,3 @2x,5 \
@4ah,3 @f8,6 @2ag,3 @gb,4 0 @fe,e @3,6 @fk,i @33,a @l,k @jn,5 @20w,6 c @kw,2 44ud41 0 1 5n @kn,2 1j @2av,5 @me,3 @7r,4 @31b,b @16,4 @lq,1r @3,m 10ryoob \
@dn,1 -6up1th @bm,1 54v61 @br,1 64eu9 @dh,1 6liqp5 @6,1 5zimux 0 -4mqj3 0 q 9 54v61 8d5ujf2 i -h555t7ffb knlzum29s r r41ibnu2v23 8nais9bahxa8 10 -lhtzjn \
1x6c6a2ibze9s 19 ee9bpcu1u4x3qc8gbc4to9l862yc9 1h25vnbhfwxcg8ls40606amf9zg8gkxs j k0d5gvjrxxsh5b 1c8pmyu516ru68 s 17onczs4wlyejr047h 28s3um03lkbfym934 11 \
21c3705mqhb1 1smhhaeha1ur63egw 1a -46dptahap92hvjzo0hx9mfh0s9684f5asg69 3fx7ii0jm457zd7yp1bivr7avkwq2yw11zi8 t w8n426ig64755emxkndz3dfz \
1fcrggpcx6g7cyzdtk8ons328 12 -84fwadqp2ow96czudwandbgzn 5pf1tutfopstfvxja8yqn4c8w 1b 5vc7soeo7fb11inuvevf940ysxrf6updkxtb7qfc49 \
m5nmqcuq3179391yl9nf9yk261mpz27vr2thuwluvq 1k -1e5tv34vc2i4113s588w 8miredzx8tubyzak5ulz 13 -2v5eezw5f9ocl88qc1wvo2xs2lte7m4cgn03b \
3fasijqcwobqbxuttj71zpn953o70y56e1cng 1c bofgcpmdgw381tel2tab3igjquk89z5efl6ech4p5cxyupobvwfc00 y1opz0aiutfkvedl3bgdjazya4knpfc5e06i3osrr5yqchn5pkfk17 1l \
sdw2zb5lp0v84iubpxlcig6oaw80htw81z4 3p5w8ifi9db8a0kc1nm0plxr5id65ce8ca3l 23 -1zk26768576dokr1yy5d8wyw2atlilmnq60w 0 1d \
5od2kkd0hefg245sarhzxvlw3db3bftam7pmasxcd8mxv6h6q86wdwj3uosiii48otsd at83s4gg8ymqc2ytvc95szqzujb942ryl5hqm5l48050jr5j4mej2mgr5u33xallykxv 1m \
-3l6t6bh8hprjgz0lq2o9az2srgvokw0agzhal4eo628ejxxhk e3g0ben0gqp6vbci8ogew4tgqwf2374lq3vebyhq85175xc9v 24 \
-5adj1841hvbi2h8028x4q9c4v7rdj1duvlpnld9ebmkfccg3s 0 1n \
2rletoh5o8oqd1dyae59jbtnwzk8jfuhgq80unlnz45hx4pn0uc2zozzx6hk7nmx2alj4yx90cnnw2sl3lkjg87qnkvuar8psvfmrk \
axt3buzi8i4juworva35bycsmgwiapekgy5yrz216ee19q9h77liwa1dvhsz4vd4oqq0dpoq48g6m5n9t1b2yxmmar3odti030enan 1w \
-6ka9tm95qreg98njw0llpt940h4b31w4l0tiyusxsy8c0qol8p6qgup1h9rlry2kl92vhn8udlfd7fv6wdvvmn7v89bn3c9h4cmxog 0 25 \
-65l8l0d4gnm5k4g8yf0giwdb1b0bj6iyiqv60plfdgyjyboq0fzlk91p0u9hftjdpluunfyvd2qni9f98vo2qxstxjluypjqgydc 0 1x \
-x4sti4epqkwvxu0zu13ntiwrbp0hail9y72sb3o6l9i0j4ecjpbf5vtsp157yg4om2vst8qqp0l4njoimdppp50u11brcp8ee73tvcnns7plmpx \
w0d79e3vq1i69ufvouq7eyuim5x9ryvy6zx16h2um8083b12ufeuy2fbnhydn1b5923ha09f90j7ga6w1opcv4bwoam48ilsofkwbxfwvjwaskg 26 \
9eyjv20knhyrb42fb4udr40ujk0fjgskasncfcgqmv70hjrdw8pqcik062v7c0gw6k22cisf02dyh2ldq3ai8tt9wxoacb6oytt5uxcj0ae7m81 \
803atciyxidjkglyx7ojuqpmnjhbfzpzjqz9am9pnk020tr9plupqiltwvhlerbsb9ivbi2ct94sv2jq0f6c7s2z62nj24ng63w82zcz7vz2p54 27 \
-10weg500amkm55hgor7ndc4linuejs1nv9igypak7i941l8pnyusum8z676lj6610cssymky2n48i0ap6yo81bm9ss9du3e7ic5yo2zjcykhy5g7ofem2zo \
1fan2206eerslwjfdk6a0z55nlir52cm6g82s5yalu7u57nvh3beba34cc6wq31yvoyxrcl7rofn2olkij6k0cacwrag00hghihv7n8e5ma7f1g3vsxjl25 46kx9pj @2h,1 jjd9hckeca7 \
3ucock50nysjk @18,1 us3q75ywhaeulu1a8cn4 @11,1 rqtuc4lkpgwhks5ity8l55on2ouppf5z3ncw @u,1 2g8gaaiwz6ewsx82830raprp9lyy52aymp3ql0z67wjy5q5ji8 @q,1 \
3984l5k6v3vokpm9bm7suydyr8rdico4lj9vsc1ukjwvgzcz9wbro0wbd53j6qpes9w5tvvfontyvsr1pfp8ppio2w8ahmcrtl90ge8 \
100euo2dd6soy22qv5gkhcc7bxxnxhyqxyvents7pg0093pwpp8c7tbq8lxp6cez1eouwxralnn3lvtgr1waiz0de9bxvrkxirhj0df4ehhvu55 \
12yhhhcpb9fmr6eqeue01omg40qb0ajic7kyd4970vmw5thummbvvaeel4lxffkwm5lb1d5a63cj2brz83mo9nx4y6irsrpaz2318mniojn99qp3ao @f,1 \
3dlkk235tt9tlhk18sir1ocbwkv104aghxzaj9a3gbqnm0llvviknitphwlidbnqczl35sf9ztm39t7lo89et3hxwbsqdnjvq3m1c9tgonm553augfxa0vgazuo \
hfse7ubqsuf362quq9qiqldzm1ewzbquaxpe7jqw6ztod171yimdb0fop07ttqckothwm1xccaqk8vz36mz0ze3uv9ne8faeor6m06vxl4f8wmkoag9zfk3et06mz \
12yzo5u8bm3ndxf930yo00na5sq42djl7xuxamt3qy7l4gg8jaotz5ylr8184tnv9c2u7sr386zmf576qz13subznzhfmofk13n3uvdbw3o7ijh7hfl8ffxpqbd83dqu4g @h7,2 0 @1fx,3 -1gqkcb \
0 1cr8ez 0 -d6n33 @s,1 @1g9,4 -ek73nj @1fx,3 h5xd1 @gs,1 @it,1 @6,1 @ir,2 @iv,2 0 @2ru,3 @iv,2 @it,e 2fzbftgu994jyx79 @1yq,3 @it,2 @ij,4 7v 8w 5v 5k 5h \
@1g5,3 @11d,4 11 2 lb8bqh @in,4 @3d4,3 2 mpbgiz 0 @9,3 7 1 0 4 wcz9 @10a,2 9axtd @hw,2 3liub @he,2 104qn @10g,2 5i8o9 @9,2 b16j1 @2ba,2 hk91 @10d,2 \
2pjefh 0 1 2p1nax @2z2,d 9 @29s,3 debqb0 0 1 351qml 0 @en,6 1a 1 gjdgxo 1 1 5ighn8 1 7 2r88tm 1 44ud82 44ud8f @x,5 @f,3 0 y @10,3 @u,3 r8y9y 0 1 fs4inl \
@13,7 a8gf0r @28,1 -1bt7vz @27,1 -2kf5bp @26,1 abw65 @4o,1 976mj @8,1 7e0sn 0 -2uwej @8,1 o 9 @c,1 2faq50y i -1c18ak6xd 2zrwprdz4 r ml5plv8fsl5l \
143qxz6rtmvwg 19 xti0wnf4nime993trc37crlubugy8d 47idcswrykiflvjkgp4fdveoupz8ha77k j 3h9r9w1odqjqb 1irtyk10q20w s aase99hyijgfs26ad 53fmjka4jjfbq0w0 1a \
-2x1pi8mmg58fjhnbib6nufvrddoixzlv3ffyn j8zzs1rpcvjikeyul571cy5ahnko1ho20740 t 9ny90ah5uxdz5rlznid7e5 1wtexr1tfsqjymezx54vyko 12 -1x4c5tk8byni3nhcu0w \
54xrowdmwwecsy8djbx 1b p89pszpu1jottgv9qbvoep2l7j33qnzamc3vfcnkxp 2entt03heesm7f2gmvarup7hhfi496a3jxblcv7pbp4 1k -1xwjwkoovwy2u1kzc3k @6,1 13 \
-jtxzuquyh9qwgjgkes2ebci0z8me211aolc sg02gjvuvpmmilea2bnl6zyuzsvb0uhi9z7 1c cxjpeeuzg629coqsf2g1py3rgqtg3ilbgnhsetvhzomn8zwx7ve70i8 \
lhpxazzdhkh0k01ghmxyxdgwbcifpb78cdimodb3opyqtaml9mm6d1v 1l 4904cfw28wms8z6n33qcd8sl0bnir7vk4qo @6,1 23 -k9kzg1avxz2nlyl20u8thhiwkbcl8fyy2o0 0 1d \
962ih8su8bss4vh2tqretvi0aqcubo2i8h9s2l67fg4s9dsrsx2gmyuxwg4bgrx5 15mxwxdq7eigylciosvwlw05tyrzl3o8qa9mgbdta409ht0zraisypb5cqa219iyg 1m \
-62zjyprtmp8zikx7y4qryi4ghkfnkhmpta7790xs",
  "tm98f015l5wqsung6k9gqflv22vam01iuyhgx7sn 24 -aapqrjz18ss6e6o3pi22fabb0sy6yo18047nmdc0 0 1n \
27w1rmm1v6ou2qvu2ex7jzfkhn7byz2eoecic40334gr2m62eqeuvtw876dg13yhulm8goox4v95lo9fx7p19qwldzatvny8 \
6eb16sm9d6hx161agqp447cc7s0we6x5rvrjl93l6n9kawrlt8hvvu23f5adi00cq5cfo2h0otplslwmaiobn13ei2d1o9jv 1w \
-4h68rrl2mt1b34uoqogyiep7qtu173ojjnz2txvhj43ve11vp9w59vkiq97iixhvlq59v9l2g8xfdn3r1xoi5gn9gtdv3bi8 0 25 \
-2rrzidjog6zr1um5zfgwqnvk8f5eobhd7um8d3xvoucl9utypzex7v86omm2w9bqa9fiofr216kfi7dknplvj0v0jipy58g 0 1x \
-om2n9uqsm60nmtheosi4gd1opfkpegbl8t40cs2iledjqolaivyxp5lapypsuqevbs8qccefuqh1mrux0oz8vef55h2w9quglgzp2ehy2 \
s0k5133bqzkws52kevutfzytdmtuy4oq2fi6bgzjfato0rk7eaggewy42yk65jzgfeei420d03umd97x6iq2jtmsp9tt98iy2fga41gp3 26 \
t2xvx6j7adcawp2dtbvfk2k2auet38ebiur0hyb5ncz63bfnp23v4s0jhez3cl2a6xvcet7t9vkbz65tbqxpfox4sf0dm1bafxb6tgav4 0 27 \
-504uj9zfnic6zhrih775jlhf0eua1nn8kh0bzrs6wjtcwtqz0f0b4nbyrndic2jqdcjet4pombh9tuv7if064te8b1t3rwvxcrw7qei8g58kcw \
8b9vymf6ur52x0kkw3xc3mfqo93cfr0gks2eh7oxryt2s61lg61wevakwsf96jby3v37dx06oa5x8js4889do1nmu5b4jr53mugevzhvq75bjv 17nd2ih @23,1 27uxj29u7r g1hz6vibur5s @18,1 \
v2bvjnkjm9wrjw42vi8 @11,1 dg3zwng7r5r9kn69zr9dq3snfd24l03aygw0 @u,1 9stc7uyoad5kjci0xfcibyqc1b4c7owf5h64nnclc @q,1 \
3osfvrdjpqp75dw2p14nfhk8w12novpllufjnkzmb2cbmn0qhwtdccipecbwsext66te42qmcfoq6g1euoy7i2pj6eooqr2m8 @j,1 \
1clrdqruq4naik9wxuva4zl4n179y0jg35qnlzu4nx8eqmkco66argozt6w3f3c2ut1wykic4dvr8fbp87gv9wp5o1qpbeqrymngfe1i5m9s \
gmjrx8udpia5u155s7uo78vhci6ovi0x5k4syfdvjxm5kc36wc3stql5tkuid2nw7q6eru0dckbuh3k8ggirc3b9oam93ia79owtryzrgean3q \
18wbktfa1pbtro02d09v7bchenr6s4f9gr61cv1ul91int1nwt9mdprlw9ipovy831a5gc4lhbjx4cxweg95zsh9w02tbqzwguasucrjdgy121t5fr3 \
rvwp7ihv6pcksw7gybpbdboaglipddykcswkpn336si8wuxrhh9834qo68eln3an6lhxinnt3w3q3sxyfhqw1e55om5snb8hkqo2nhrdy1e7rcrf8orxl \
1r5qy5asip0j3u8r8khimvp6pmpxslxfmm6cuqv0011wstiahgfaxfya22sc0z8c6f39bldt9kzrbxzr57qnpga8b0sx534xuzeqzu28elbh31npyj8fc5yi9s @qs,4 -96zo4d @4z6,7 @qs,4 \
-hff7ip @8,1 flaz7 @e,1 -tkdul @4,1 16kt7x @3b,1 @7x,2 @374,4 @7x,2 @87,2 nyp5b @g,1 -3gm8zp @3r,1 -rqs0h tro8w -izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 \
36tbvpfg57opp6yb 3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw imxbpi3xytnbbend ediwreg6as3s56v4 1nn3ckhb8l3vpb0a @7,1 am5cg1 @196,3 @qq,4 @4z6,4 \
@a,4 5n b4 1z 2 msu7ar @7z,5 39bxx @7z,2 4f6iat @24p,4 6 @4xr,5 4 1im85 @qy,2 11cw4n @o,2 3v18v @82,2 aqtqr 0 1 mymz9 @9,2 myn85 0 7 iay7 @3mo,2 2q5pxx \
@9,2 2q7arf @82,d @4ia,4 2 0 @oa,4 bvpql 0 1 g7hr60 0 @op,4 @2hc,9 @fv,e z @8e,5 @3,5 89oqgu 1 1 @8w,2 b @f,2 1d 0 1 gjdgtp 0 @9b,4 1 1dm4et 1 1 @6,3 \
@9n,2 @r,4 @9k,7 @3,f n @1l,9 @19,3 2ubyuj @16,2 80dkcn @10,2 4 @c,3 @1i,9 @1f,g 2laijh @dd,1 -2onqkd @4s,1 -18hx7 @59,1 6ok2v @j4,1 1ibl7 ntc74 ewt8p \
@6,1 -1erx1 0 q 9 @c,1 186tylh i -1e01wphr 2y5thpj4 r 4edcd5off193 84bs6g4r2uww 10 qann9 2jcok0jhgn5s 19 4kuuvlnsgv7hq69sptrns89ebuvqz \
3w517jw4i09ijcth63xc1s4flm2ebnk j 278utqri7hsm1j 4oaiqj9vntjeo s 1qn2gvyebjd1vwsd7 46amoh49p9gq3lz4 11 -33ptts7rh0p a8wmxw77g6v8feo 1a \
-70fibpbogpwn60q5ti470qa6vvaautq4f6v 605gol2h6v712yzcr5mdkwqznc3jxyfmnpc t 163upx7j3qh40f56uuky3xl 8klfvmbtn0aq5l8lq9ee0yw 12 -14i8y4zxea2s4n74mry41vfj \
2z5g0h93shlq2xvhjm9hvc44 1b 6fduqgs9uxpgbuf0zrh4u3gle3fb7kik5qyck4eo47 kjoyzvb6enm5shgtkorh035ge90iu7aktj5wrn46p1 1k -5zltvjsumic8qgbszf9c \
fzwvsqxaa5iciv4vc3zt 13 -8bwva5hwqbtf66or6zs10vge5f1r1lt9l4uj bzii1ghbc2qsc7sa5w4laqwj85m3wulymfl1 1c \
14zq1h2cywhi0gt7ueog9c69fjdz7iypq9gc8hzanbsy7vyirx8c7pc 1u731rs6iho75nvkxjhzxn0d9cfzuz4hn0nuvkq7vi7ualpru0ue81t 1l ce2rndxtwxz6aqxpylma11794gsh1hhqhhc \
2eaweow9gtck2fygfktpuy6i8tx7zdblbopt 23 -1qoathl4qxz764qmsm6l99x6uyav0ymtu9ds 0 1d 315qextha0rd1malgpey5cw5h9q68bvqikhwdt6wa7qqyxx8sw851zvqgsfaymfmy9k \
d29z1wh29tc20dsrz7to5b7bgvgnh3rizgh9pi2txzmmiiqw09ezjjq4kb7vprraa8h 1m -3ifey9s9f95lloemvxpelhopjo0x46id6ja6hh79gz5k51ig \
h144fn9xrm3s4if025f3htnwmb1qhnyu03zp3akajc0cbawh 24 -5y54iiq1sn6rsmrsz7jyaurn50p1cup8yppua7ilbgiuly68 0 1n \
agbjuqrvx4rstolj3kvlcqbau7xhgd0qhoo32eu2ju3ihx0f5l53z114mz15s4x2jguf9tt7cihuzx7nbkene25rdrzz1lv228t8g \
t4g0x2s1lto1sex1tznts1h5jztc21uajn8phw1hotae1uugc76kfuh1b00nl1jfcxwnwro4zonzjgy6bnku1514qe8tfrjjz7t6v 1w \
-kg6yg8ngdkfantvjy3w4glfljfuhg6e4gtlv0c0lbiv4vpph9cnofrjbs0618oukd9qfwv62v39ak69obuyfalragxf3oi8q4lj40 0 25 \
-j5vj8x45m4fovf549xnhiygmieony7b2rufgrw3g3enkm4fgp20kmyy31zqltivkkadyac0oeo0nyi6etuxbqzbzv43x34up4ao 0 1x \
-537a6glqmb8s1catxer1n2qmojhnirddp2n93jbbdt2yly1qm9oprht32srangrl9wio00asdomcfekd2n35w0x78vhs370cgex9itht7q4l8q \
5qm0vsopa130xq3id9xge6vub2xj96kq7lt11gj65q5j62j3tlft7qc6s6yogk6zaqy4xq99fb68iih6fvmk3jvhgyfwu90lk65nz6i14oojln 26 \
5vti7p6h33gdk73obiwc9svhg312nqj8iqrgya01ddchne6f5b8iyt0do759hd273gponnqk0wif88oklgnsmge574us21m345ydngvx95sweg 0 27 \
-ozb9exo4sjgffhqxauxf315kucfp5sx8x9ic3d0swc1r1u7rxxb8ocarpf7lhg33luju2p7nojf21vjlcqhnm5sbcbloul6uzd4coguzva3vie8pxp9c \
15jqnn0g7xjtdj9fip7lhqnwfe09o6xssvkwvy58lfb406c860fkd4k5qvh66g7ptc612le2t3e2vzk831uky6a33gib46o5882ppwpter284sxynshch @24,1 @2j,1 1w5p885zbml katgg4bvp5a8 \
@18,1 2ng3teuz5otuirskw97uo @11,1 1479fnzb3lgovzsfo41eem9un0ju8cril6fb4 @u,1 5hmo5t82p7ven851ell0cbmyd3e41652slkbvceuycka5dmgw @q,1 \
fqjoxhsno23mnwzfnvhvz583uja9jup6tvytfwf2td7mnwn6gceukrt2rbtrq4kxzzu835b2bdpd5z40k25s30vi12nqq3c5l8pkhs @j,1 \
659lern7593q5xy4p8z92t638py2a4wfoph6u0q0bc3x3rjm0zp3zwcxtmiloo8onzudavl1eeh2eb4jzt0i23gaxvhvsoq6i6hqjp7ij4g4uuwhs \
82u6lh35jiupmqu0mwh6g6nazq1vpcklm52e7n0o5z5s18dl630yjvx484c795i0pd67i5qjnnqk7wxklcy2n7ylo7k5tap0lkj01d0pv9fkxmlqmjdfb \
lsvb7syiztmjwlrjnj2rz3toqgk9i8p5h2s68mqw576aiybb5d6mb9omthuqyik1dz0c3d86qon10o0tsidfxc5rpit8vra85aogeo7mymjjyj40ufeubctmo \
9u9i7w11t90duhffbi5sd11gu8uwoh6ockyzunu0avanryggohut728r2uomgwpzqx9zasex4oyngkzxu6037zg06cylzimmuwci8418aodb1x3ots1232na9ez \
mjpjobjri9lqzi29judp300zirkhqa0y281p2j7qbdsi8dgmsjjo4adhbbvtllyc6bsgtu2r2qc6h7t2tbgx5asd1519vrqf4cn06zmkyxupbn8yaqfwy4lsddacoao @az,6 -flaz7 0 -hx1cl \
@8s,1 @4,1 @10l,3 @az,4 @yx,2 -9fbl 4ng5w 25cyy9 @4,1 @az,a 14hwod @i,1 @az,4 @iy,8 rrn4ezd1xvixoud @1yv,3 2ltxl3 @4d,1 @ap,4 5v 5k @11r,4 @8,2 @c,2 5n b4 \
1y 1 @10u,3 6kis4v @at,4 4 c69nx @1jz,2 anprvx @j1,4 6 @39m,5 4 3xy3b @l,2 3d6wj @12f,2 7cg5j @u,2 qxf3 ilsnk 1 uqpt3 @6,2 uqpdn 0 7 2qft evu4g 4 1fhkj7 \
@r,2 klznx @b8,2 @b2,b 8 1 gjdgxm @9,5 89oqgt 1 5 @9,2 h 0 1 2w8tw0 @9,2 aqvt3p @9,2 3 2d1x9y @l,4 2 @c,2 3 @u,3 @6,2 @10,7 @3,a t @9,7 @r,2 2 0 1 b @u,2 \
9 @1c,2 2d1x9d 0 1 i @f,2 @c,3 @ct,6 @1i,4 @6,3 @1l,g m @ae,7 @at,2 2f35sb @9,2 7255kb @at,2 3 @az,3 @b8,3 @b2,d q72dxv @4k,1 -6c63b @ay,1 -16q5 7fx28 \
1e21ml @4z,1 bah0z @7t,1 5v91 2z60w -3bd8j @54q,3 -bv9e dt9z8j i -hkqcrked ra9xlqf4 r 8xn43hnavrt9 pds7zuqquo74 10 -omtvl 6cg1zyoopo1s 19 \
1acgbu963qxzma2vyjeusukglrpyd 17t0uot1f3j5rldwsunvspvwtlrldog j ghrddbv3e1cv 14e4f5mxvtmo s 1qpy63ejywqczysat 3h93lfdb394kjfnk 11 -6sgzhc2lzmt \
1aywuj9hnpx7padc 1a -tn2rvhsfx0vy5daa4mwzapwpzp3dv5q7 o2fp959820e4f4v7neeqiyfpdgwaoyeo t 8nqo5hwcqkwsymailwhlm5l 16ch6x39jdu4m8ubujfczv18 12 \
-6gsjxvz9bxx4ypljdgpb32t al4aq9tdugj5k7kymuu8yrb 1b 3dv6i3h5omjt772jxa2hrcfk4qlj2mq83g5zzmptes 84bvj5hmqilhl6y79w3g1hr8fgijlnfnluzqre0i3b 1k \
-gkvwpg04hffxn1lahhc 19iqrq8ua40jojf43k5z 13 -68gmf67qadym0r0xyycm4ceo63kyedi37q1s e8cpp2h5pd3maufmnp5738fomu46qtg5dih5 1c \
62fn2ufnhlabc5uygh6qsfkdnjb6ucl7jt7kbh3on56v05su5cmf1mo awzn5bzapcpw2bv9p64jsfmix6aotuu06f5nxvcqfmdhe48nccxu9t5 1l 1gwn9cm4b5geq8imf2y4uqvsavrr7hxi10qo \
@6,1 23 -9z1da9wzbhv5w85e74t47innau0jcilmg9vk 0 1d 756xabnhp4qlakkczhsb50taujak4sam0gvxslf9tf1k04sk2xtpygsigf0enznx43t \
z81xglyu827pp03izmbb1mrcz1t628tfty4qxzoqcvc3143auro3txjmj210w77qi2o 1m -1cmj383azvupuqjys4i91yotrbqgliq0esuyu1dp4qbzvjt5 \
5qnefbq81s1hqvjyu0x4g5ewyw168cmnk6gntiort17iql9c 24 -e6gcrwc9x4y25r03hrqn0d1x6rm40v9ownl4iiub4jciq6t 1fnultxk0g0dfpvzpi8a41cq8q0ak35nw1m5ydo6y9avonbc 1n \
hvra02bxr9o0g2rydg6tz6try6ob8j7cqiv557ijm9t54evm875pu96rzrgpp29xxctumj7vyadws2sb2tgmr8bh7cgbzcwr58g \
1mcimalvhh95lsysoill4zbk7wum1nmdtzj6vhoshjhyn177vlbudpppyemb22n1v0p2gls3j09d3xgknyzzja9z5y4qfjvg9ond 1w \
-5jvmd2n1jf8i0n2x6gtaqquxxda9uhzh9rfetbzdpojk7gcwkgcvyr62ybnm485tx2tk5o3n2ed6bthvrsvz8egv7q8p3slaf40 \
8c2nr89n2gqijkedsddazwibez8aiswtzxljxdts7xf8fllp31owtdykcdh0anv4fj0cnol2pr1vf2d8kffd1guqkaymsjx6iy7 25 \
-ywssih0nbp1t2t0tv3gcwbabz4edrkml3glsx28y0bkq2pa59x8bkmsi7ittilqy6p3dw0puwsyzo766pqrnzg69yekfguha8 @6,1 1x \
-2qcq7870wwlhn315c93hes4bqiuc3z3pbshq9lq60rpm1mbv92e928k5um6l7jiwpmm7bypbyjkzi0n2a4xis5m0ajmlcrhy13lfmja7nwr8 \
2weaxi3xreid9rnqtgxx3w35zrsfr2zsr2c5avi7yn9qwjm11lf1xt654qkc2bxg44fu3rr5o8fno3tsl7biy9hrov6x3tbgqblgl0wonls9 26 \
ctxhtsizzotxtb4yqie3v6yv7qz86pq11ki0zyner8gllfqsmalvpfvm53qy895f9wtj4c83tj04tcfp8dbmlxmhuo0bpzsnfkgsdxlye6c \
bll7q0fr1m1h32mz9vrofkcnz35r0bz709cl7i0vul2zm6g46do7r8okiy9c9bpsghrcf30moxqmofb6cta3t1z2rgrof99uxaduc3mqmf5 27 \
-2rsonkc8qsjt38k1btfomo36ywt8q4utafx2yg8jsfv5sn2jgnhjzskc0w1ofv8ewnq0q5yn1jnp1cewloyw016y343xolrgryblsik0bf47pvxyhx0 \
49k4tbqi4we88uq1evec7ufcil8joyxo27paohkc3cs2s9hwogdsiadqgxi8hgb6fbysyvhg4hs0k65okvrhe4bndsv7waqnxwzozpkk56i7fdscitz @24,1 @2d,1 mpxzix5k5f @1y,1 @18,1 \
a6jcqr3mw2lyu8n3smio @11,1 4evmy4ep9x5jhamnul4jbr68e9xqi1fetdhq8 6ghbq8p0201ogqhyos19i63a391bie7hi79qspiva5uykwx \
1sg6jlyrfsl3igz7bcapxh24jtfg0sxl77jeepmius2q17ve @k,1 qupg6jpjjm9omkrtx7ly5vej54q4xlpeyc1071ugwz8a89u0i9n03ji7wjpvcmooko3v9rucwgml4n9k01kg5uwrt2vkahb7cmio \
@j,1 3inn38nzm0tlgkhlv770dc5bm7serid6l1bdnqexqkvbpln8677yq7owplt5e1vm59rbao67itbvshqzgii6326sadq6jfop6h48nul01u0dlvk @f,1 \
b0kwx3quwl482xq8259oqmi93ettjehgfpoy637vyvv8bjrhywa6epwxx3vnt058kg58igr480c4syr1rwjpaqacfu2nqttni0mlpsxyssy1ra0dq8b3wg0 \
53ln8y2vtqd2uplll4urudugv0a682aeatortz7e5ytzxzwjtvz2he118i3fckgrvpmzmhae6v3ztbbvsp42uvgm49f85nk2h3ihm00gawlgygz5d460nwyfn5 \
bcc24cqo52d27m8i3g5w6xvtkg5wdgx4zm6pjqilsi3tgx3vfr6r0ckafqawtluvggy6quggj0u0q1vgey9d9cvg213n2iaqqw10j9f15rmtwtd6e5rvzisav0qp6o @3lo,4 @tu,2 -6ll1d @o,1 \
1wo61 @39,1 @4,1 @31,1 @u6,4 -wvdwt @rs,2 @e,1 h057h @e,1 @aw,2 @au,2 @tu,4 @au,2 @ay,2 @aw,e 6cxc2ysrk94p54n 5fjb0pyl5syomn4 @aw,4 @am,4 @lv,4 2p @nb,3 \
@c,2 5h b4 17 2 1fidkj @1c8,3 @ae,2 6ogjn @at,2 glo0v1 @m4,4 @tu,4 dkhq1 @9,2 zc97n 0 1 6rrlr 0 1 inypj 0 1 lgffb 0 1 lgnmb 0 b m9wqh @mg,2 ocjt7 @lp,d 8 \
@6w,4 @72,2 zgci7 @78,2 11so8q @k1,3 @7h,3 @7b,4 19 @ma,6 4 0 1 27 0 1 gjdgux 0 @26o,4 @4tf,6 @3,5 w @ur,6 3tzgkx 0 1 2ipjlb @kd,6 @8q,7 e4md71 @3e,1 \
-1amtbn 0 -3r53lz @36,1 1lfnpv 0 8apfl @2s,1 q2hhl @6,1 -3afjr 0 k 9 @c,1 1pgoqnw i -383i32ln 7l65yi68 r 225y9vj8wz9b 3j283u703uv4 j 13v7450gj 16ko53bazk \
s -cm4apfs3aj0t 9wg7gbgckeogw t 453rx0usg3zsshppaslaf 5sijir9llzpxkh6wkwom8 12 -2f81musbg1qec7pc s0ncop7zu1kfdap1 1k -2kvj8fxxjgcp6oe8 0 13 \
-rmg5tyj169bbk9t8g9mw86yh8fw919mo oqjqmu62i7rj1a0kni1qd1kd2ydcp8w9t 1l 8auuzmn7tu8ktr0welcj7d2rpdhhmh5hc 0 23 -84pzu48w758odw8iu5x9shse428nyqiv4 0 1d \
-9bo2085ir9bu25evyi0ojv0gxfzbqdu29aao7t 1c0sbtj6fnvg0sueltq8f99zj7xnn9amyfw4wyy 1m -s3r6cggtrh9j3i13ybhynl0c1y407zuvzctmo \
o0e5wrl7txq0ef7awv47mmzrlyttmnbh7y2ghh 24 -9hvirhgh4j1njik1p6vftiwrjiqyg7ov9a5mo 0 1n -728hnkeap3fzcek32tlb7o8ayxa0rq82y5sbezv0n4 \
l8m8zn72oi8h9u4oak3z8g9lxtufshodd2xxof6tce5 1w -owcysypisxcx6i3zexwwy90y8mzx6eeonxb16vu7s1y 1rpuqyxl81ipftie0vobxpcstthjbdh1438tt19kg16f 25 \
-ofjuohtwh72dqrtxetu7qdv6vmd4hiw8r6davp0l6m8 0 1x -ml0krk8mc7vg0d6pybn93yfd9r2x15ytfvhyglw3dyrdljv8t2prw \
pljtau8jwmqascfnszjy4svuqcvxxlt0f0d25e162ontvvfymrujl 26 qdv6z62l1c9jpb8hbrc7f9zjge6wtysegvfqgcigfkie4ts10y7sw 0 27 \
-3ko26jnc8yfhyt92efsgbyilih6qiugvepa9fb6qpz6g7rdz3qt5rdy8vmj4 60v0nsoxjb3nww247f33c3hlrtx9kqh3kw5l87beesm2v58tunf7ayewghf5 fd66nz @23,1 9kumqufz \
1kgzlpf41ppts @18,1 17gnxk0w9c3lj670g @14,1 5fkvy7vvfgjvyalo8p4v7xlmofxzk3durk @u,1 5ok0qo7q2c1iybrd9hnmzhcgpv3f4gavxchnzls @n,1 \
m26z301h9zn452jgel12a3rbkb90r4kd3vaiccgpuscg @j,1 1hseih9bak8dxd44w9iyfudfyz8z35ooahsjmtjv3fsu0q1hq656134 @f,1 \
g7giu9eil7bw3x764ks6itc954l1emxrg0e67ila9kjjsnpr0twqrlrxot4563r4 3cr1uvrir1nbdr6cjvbop4ee42a24lu2krtfffg8ta83yznk5bs5i1sl34fzyw2qzc3 \
7mloe3f7f7rbx8xbg26keclht6z28gc2u575fsh5r7ll9wthh1fd2ysuh05ivwxwfwwwrnk @j1,4 -gj4e9 evu4g 3p5c3 @6v,1 -1omch @4,2 @2n,1 @j1,4 @5cv,2 v5d39 @10,1 -oh3wd \
@2v,1 bqqsx @6,1 @j1,a bh867 @83,1 -v4bfb tro8w -3u993x @236,9 792zsepx3bzlz56h 5hiq5gfve5qmvozk @236,2 lo84jp @k7,3 @7v,2"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0162Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0162Rows : Rows :=
  SourceModel.build half0162Geometry HalfCapacityData.lines
def half0162 : Input :=
  mkInput 54 0 .bound
    (6602780893436838279875763456269838397581480392008740347889445433526036544130210078161 /
      35452365131829729270781633680431110846078318755223051018635000000000000000000000000000)
    half0162Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0163Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0163Rows : Rows :=
  SourceModel.build half0163Geometry HalfCapacityData.lines
def half0163 : Input :=
  mkInput 54 1 .bound
    (5212955877665171279224935125671484061562281002520114371554029014523661377239652341 /
      29668012628418454428580606821550404168531884223875637699375000000000000000000000000)
    half0163Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0164Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0164Rows : Rows :=
  SourceModel.build half0164Geometry HalfCapacityData.lines
def half0164 : Input :=
  mkInput 54 2 .bound
    (9781047221816797919981752559333105137899821450392506724593453580612567523 / 56962583563012425075793785248418078076296939043000000000000000000000000000)
    half0164Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0165Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0165Rows : Rows :=
  SourceModel.build half0165Geometry HalfCapacityData.lines
def half0165 : Input :=
  mkInput 55 0 .bound
    (27424906733380140868793112224061755338677133759007980783937841125937 / 138587951481549092487892234406396753277175900000000000000000000000000)
    half0165Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0166Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0166Rows : Rows :=
  SourceModel.build half0166Geometry HalfCapacityData.lines
def half0166 : Input :=
  mkInput 55 1 .bound
    (2342337265380430448770661782459397570239014301931664939692489 / 13948259591011678877322776970792856100000000000000000000000000)
    half0166Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0167Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0167Rows : Rows :=
  SourceModel.build half0167Geometry HalfCapacityData.lines
def half0167 : Input :=
  mkInput 55 2 .bound
    (3795410159527871370058458831213097928405696470622618718853413125521199 / 23247099155623103597814684810154398996494046750000000000000000000000000)
    half0167Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0168Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0168Rows : Rows :=
  SourceModel.build half0168Geometry HalfCapacityData.lines
def half0168 : Input :=
  mkInput 56 0 .bound
    (287697428387413773433489561962208486484850728042347 / 1488095248511904782738095250000000000000000000000000)
    half0168Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0169Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0169Rows : Rows :=
  SourceModel.build half0169Geometry HalfCapacityData.lines
def half0169 : Input :=
  mkInput 56 1 .bound
    (2485948439856417854414390244484639580292223563986414939015294047031353689 / 14240645890753106268948446312104519519074234760750000000000000000000000000)
    half0169Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0170Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0170Rows : Rows :=
  SourceModel.build half0170Geometry HalfCapacityData.lines
def half0170 : Input :=
  mkInput 56 2 .bound
    (205589157577309504539233151982245416772986203667998478375092663994324019838706647 /
      1271486255503648044396196365488298020064460236150911077125000000000000000000000000)
    half0170Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0171Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0171Rows : Rows :=
  SourceModel.build half0171Geometry HalfCapacityData.lines
def half0171 : Input :=
  mkInput 57 0 .bound
    (92381848925947062869876350264267644502458493 / 499999999499999999000000000000000000000000000)
    half0171Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0172Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0172Rows : Rows :=
  SourceModel.build half0172Geometry HalfCapacityData.lines
def half0172 : Input :=
  mkInput 57 1 .bound
    (242650487340819473200373889166487439303488338637917074894144778018817062091098399 /
      1390688104473307897032696603650802509070390468489955381523437500000000000000000000)
    half0172Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0173Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0173Rows : Rows :=
  SourceModel.build half0173Geometry HalfCapacityData.lines
def half0173 : Input :=
  mkInput 57 2 .bound
    (1971288411001744227784331755489033224490475732691655199855640619582768259629277521 /
      11867205110703407087605176901954309483847709843048979681000000000000000000000000000)
    half0173Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0174Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0174Rows : Rows :=
  SourceModel.build half0174Geometry HalfCapacityData.lines
def half0174 : Input :=
  mkInput 58 0 .bound
    (1175748968787850842803194167444093992595986109154175923572910483825012117727 /
      6312671231563467596250755546829564657112009717807500000000000000000000000000)
    half0174Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0175Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0175Rows : Rows :=
  SourceModel.build half0175Geometry HalfCapacityData.lines
def half0175 : Input :=
  mkInput 58 1 .bound
    (2162880651099097333014352389461615969920919108976240526891092588398680069 / 11867204920828126859087318659028871854024489840500000000000000000000000000)
    half0175Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0176Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0176Rows : Rows :=
  SourceModel.build half0176Geometry HalfCapacityData.lines
def half0176 : Input :=
  mkInput 58 2 .bound
    (396498843102161070296368296774065191503578097579292865928240449851701983 / 2225100915979970998087142526356107560290433690187500000000000000000000000)
    half0176Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0177Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0177Rows : Rows :=
  SourceModel.build half0177Geometry HalfCapacityData.lines
def half0177 : Input :=
  mkInput 59 0 .bound
    (1983197509857869632284794294922277916483707 / 10416666593750000125000000000000000000000000)
    half0177Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0162, half0162Geometry⟩,
  ⟨half0163, half0163Geometry⟩,
  ⟨half0164, half0164Geometry⟩,
  ⟨half0165, half0165Geometry⟩,
  ⟨half0166, half0166Geometry⟩,
  ⟨half0167, half0167Geometry⟩,
  ⟨half0168, half0168Geometry⟩,
  ⟨half0169, half0169Geometry⟩,
  ⟨half0170, half0170Geometry⟩,
  ⟨half0171, half0171Geometry⟩,
  ⟨half0172, half0172Geometry⟩,
  ⟨half0173, half0173Geometry⟩,
  ⟨half0174, half0174Geometry⟩,
  ⟨half0175, half0175Geometry⟩,
  ⟨half0176, half0176Geometry⟩,
  ⟨half0177, half0177Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0162_accepted : GramData.Row.Accepts ⟨half0162, half0162Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0162_check : half0162.check = true := half0162_accepted.1
theorem half0162_source_check : SourceModel.check half0162Geometry HalfCapacityData.lines half0162Rows = true := half0162_accepted.2.1
theorem half0162_box_check : SourceModel.checkBox half0162Geometry half0162 = true := half0162_accepted.2.2.1
theorem half0162_geometry_check : SourceModel.checkGeometry half0162Geometry = true := half0162_accepted.2.2.2.1
theorem half0162_role_check : RoleBinding.checkInput PartitionData.boxes half0162 = true := half0162_accepted.2.2.2.2
theorem half0162_source_rows : half0162Rows = SourceModel.build half0162Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0162_source_check

private theorem half0163_accepted : GramData.Row.Accepts ⟨half0163, half0163Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0163_check : half0163.check = true := half0163_accepted.1
theorem half0163_source_check : SourceModel.check half0163Geometry HalfCapacityData.lines half0163Rows = true := half0163_accepted.2.1
theorem half0163_box_check : SourceModel.checkBox half0163Geometry half0163 = true := half0163_accepted.2.2.1
theorem half0163_geometry_check : SourceModel.checkGeometry half0163Geometry = true := half0163_accepted.2.2.2.1
theorem half0163_role_check : RoleBinding.checkInput PartitionData.boxes half0163 = true := half0163_accepted.2.2.2.2
theorem half0163_source_rows : half0163Rows = SourceModel.build half0163Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0163_source_check

private theorem half0164_accepted : GramData.Row.Accepts ⟨half0164, half0164Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0164_check : half0164.check = true := half0164_accepted.1
theorem half0164_source_check : SourceModel.check half0164Geometry HalfCapacityData.lines half0164Rows = true := half0164_accepted.2.1
theorem half0164_box_check : SourceModel.checkBox half0164Geometry half0164 = true := half0164_accepted.2.2.1
theorem half0164_geometry_check : SourceModel.checkGeometry half0164Geometry = true := half0164_accepted.2.2.2.1
theorem half0164_role_check : RoleBinding.checkInput PartitionData.boxes half0164 = true := half0164_accepted.2.2.2.2
theorem half0164_source_rows : half0164Rows = SourceModel.build half0164Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0164_source_check

private theorem half0165_accepted : GramData.Row.Accepts ⟨half0165, half0165Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0165_check : half0165.check = true := half0165_accepted.1
theorem half0165_source_check : SourceModel.check half0165Geometry HalfCapacityData.lines half0165Rows = true := half0165_accepted.2.1
theorem half0165_box_check : SourceModel.checkBox half0165Geometry half0165 = true := half0165_accepted.2.2.1
theorem half0165_geometry_check : SourceModel.checkGeometry half0165Geometry = true := half0165_accepted.2.2.2.1
theorem half0165_role_check : RoleBinding.checkInput PartitionData.boxes half0165 = true := half0165_accepted.2.2.2.2
theorem half0165_source_rows : half0165Rows = SourceModel.build half0165Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0165_source_check

private theorem half0166_accepted : GramData.Row.Accepts ⟨half0166, half0166Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0166_check : half0166.check = true := half0166_accepted.1
theorem half0166_source_check : SourceModel.check half0166Geometry HalfCapacityData.lines half0166Rows = true := half0166_accepted.2.1
theorem half0166_box_check : SourceModel.checkBox half0166Geometry half0166 = true := half0166_accepted.2.2.1
theorem half0166_geometry_check : SourceModel.checkGeometry half0166Geometry = true := half0166_accepted.2.2.2.1
theorem half0166_role_check : RoleBinding.checkInput PartitionData.boxes half0166 = true := half0166_accepted.2.2.2.2
theorem half0166_source_rows : half0166Rows = SourceModel.build half0166Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0166_source_check

private theorem half0167_accepted : GramData.Row.Accepts ⟨half0167, half0167Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0167_check : half0167.check = true := half0167_accepted.1
theorem half0167_source_check : SourceModel.check half0167Geometry HalfCapacityData.lines half0167Rows = true := half0167_accepted.2.1
theorem half0167_box_check : SourceModel.checkBox half0167Geometry half0167 = true := half0167_accepted.2.2.1
theorem half0167_geometry_check : SourceModel.checkGeometry half0167Geometry = true := half0167_accepted.2.2.2.1
theorem half0167_role_check : RoleBinding.checkInput PartitionData.boxes half0167 = true := half0167_accepted.2.2.2.2
theorem half0167_source_rows : half0167Rows = SourceModel.build half0167Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0167_source_check

private theorem half0168_accepted : GramData.Row.Accepts ⟨half0168, half0168Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0168_check : half0168.check = true := half0168_accepted.1
theorem half0168_source_check : SourceModel.check half0168Geometry HalfCapacityData.lines half0168Rows = true := half0168_accepted.2.1
theorem half0168_box_check : SourceModel.checkBox half0168Geometry half0168 = true := half0168_accepted.2.2.1
theorem half0168_geometry_check : SourceModel.checkGeometry half0168Geometry = true := half0168_accepted.2.2.2.1
theorem half0168_role_check : RoleBinding.checkInput PartitionData.boxes half0168 = true := half0168_accepted.2.2.2.2
theorem half0168_source_rows : half0168Rows = SourceModel.build half0168Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0168_source_check

private theorem half0169_accepted : GramData.Row.Accepts ⟨half0169, half0169Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0169_check : half0169.check = true := half0169_accepted.1
theorem half0169_source_check : SourceModel.check half0169Geometry HalfCapacityData.lines half0169Rows = true := half0169_accepted.2.1
theorem half0169_box_check : SourceModel.checkBox half0169Geometry half0169 = true := half0169_accepted.2.2.1
theorem half0169_geometry_check : SourceModel.checkGeometry half0169Geometry = true := half0169_accepted.2.2.2.1
theorem half0169_role_check : RoleBinding.checkInput PartitionData.boxes half0169 = true := half0169_accepted.2.2.2.2
theorem half0169_source_rows : half0169Rows = SourceModel.build half0169Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0169_source_check

private theorem half0170_accepted : GramData.Row.Accepts ⟨half0170, half0170Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0170_check : half0170.check = true := half0170_accepted.1
theorem half0170_source_check : SourceModel.check half0170Geometry HalfCapacityData.lines half0170Rows = true := half0170_accepted.2.1
theorem half0170_box_check : SourceModel.checkBox half0170Geometry half0170 = true := half0170_accepted.2.2.1
theorem half0170_geometry_check : SourceModel.checkGeometry half0170Geometry = true := half0170_accepted.2.2.2.1
theorem half0170_role_check : RoleBinding.checkInput PartitionData.boxes half0170 = true := half0170_accepted.2.2.2.2
theorem half0170_source_rows : half0170Rows = SourceModel.build half0170Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0170_source_check

private theorem half0171_accepted : GramData.Row.Accepts ⟨half0171, half0171Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0171_check : half0171.check = true := half0171_accepted.1
theorem half0171_source_check : SourceModel.check half0171Geometry HalfCapacityData.lines half0171Rows = true := half0171_accepted.2.1
theorem half0171_box_check : SourceModel.checkBox half0171Geometry half0171 = true := half0171_accepted.2.2.1
theorem half0171_geometry_check : SourceModel.checkGeometry half0171Geometry = true := half0171_accepted.2.2.2.1
theorem half0171_role_check : RoleBinding.checkInput PartitionData.boxes half0171 = true := half0171_accepted.2.2.2.2
theorem half0171_source_rows : half0171Rows = SourceModel.build half0171Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0171_source_check

private theorem half0172_accepted : GramData.Row.Accepts ⟨half0172, half0172Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0172_check : half0172.check = true := half0172_accepted.1
theorem half0172_source_check : SourceModel.check half0172Geometry HalfCapacityData.lines half0172Rows = true := half0172_accepted.2.1
theorem half0172_box_check : SourceModel.checkBox half0172Geometry half0172 = true := half0172_accepted.2.2.1
theorem half0172_geometry_check : SourceModel.checkGeometry half0172Geometry = true := half0172_accepted.2.2.2.1
theorem half0172_role_check : RoleBinding.checkInput PartitionData.boxes half0172 = true := half0172_accepted.2.2.2.2
theorem half0172_source_rows : half0172Rows = SourceModel.build half0172Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0172_source_check

private theorem half0173_accepted : GramData.Row.Accepts ⟨half0173, half0173Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0173_check : half0173.check = true := half0173_accepted.1
theorem half0173_source_check : SourceModel.check half0173Geometry HalfCapacityData.lines half0173Rows = true := half0173_accepted.2.1
theorem half0173_box_check : SourceModel.checkBox half0173Geometry half0173 = true := half0173_accepted.2.2.1
theorem half0173_geometry_check : SourceModel.checkGeometry half0173Geometry = true := half0173_accepted.2.2.2.1
theorem half0173_role_check : RoleBinding.checkInput PartitionData.boxes half0173 = true := half0173_accepted.2.2.2.2
theorem half0173_source_rows : half0173Rows = SourceModel.build half0173Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0173_source_check

private theorem half0174_accepted : GramData.Row.Accepts ⟨half0174, half0174Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0174_check : half0174.check = true := half0174_accepted.1
theorem half0174_source_check : SourceModel.check half0174Geometry HalfCapacityData.lines half0174Rows = true := half0174_accepted.2.1
theorem half0174_box_check : SourceModel.checkBox half0174Geometry half0174 = true := half0174_accepted.2.2.1
theorem half0174_geometry_check : SourceModel.checkGeometry half0174Geometry = true := half0174_accepted.2.2.2.1
theorem half0174_role_check : RoleBinding.checkInput PartitionData.boxes half0174 = true := half0174_accepted.2.2.2.2
theorem half0174_source_rows : half0174Rows = SourceModel.build half0174Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0174_source_check

private theorem half0175_accepted : GramData.Row.Accepts ⟨half0175, half0175Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0175_check : half0175.check = true := half0175_accepted.1
theorem half0175_source_check : SourceModel.check half0175Geometry HalfCapacityData.lines half0175Rows = true := half0175_accepted.2.1
theorem half0175_box_check : SourceModel.checkBox half0175Geometry half0175 = true := half0175_accepted.2.2.1
theorem half0175_geometry_check : SourceModel.checkGeometry half0175Geometry = true := half0175_accepted.2.2.2.1
theorem half0175_role_check : RoleBinding.checkInput PartitionData.boxes half0175 = true := half0175_accepted.2.2.2.2
theorem half0175_source_rows : half0175Rows = SourceModel.build half0175Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0175_source_check

private theorem half0176_accepted : GramData.Row.Accepts ⟨half0176, half0176Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0176_check : half0176.check = true := half0176_accepted.1
theorem half0176_source_check : SourceModel.check half0176Geometry HalfCapacityData.lines half0176Rows = true := half0176_accepted.2.1
theorem half0176_box_check : SourceModel.checkBox half0176Geometry half0176 = true := half0176_accepted.2.2.1
theorem half0176_geometry_check : SourceModel.checkGeometry half0176Geometry = true := half0176_accepted.2.2.2.1
theorem half0176_role_check : RoleBinding.checkInput PartitionData.boxes half0176 = true := half0176_accepted.2.2.2.2
theorem half0176_source_rows : half0176Rows = SourceModel.build half0176Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0176_source_check

private theorem half0177_accepted : GramData.Row.Accepts ⟨half0177, half0177Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0177_check : half0177.check = true := half0177_accepted.1
theorem half0177_source_check : SourceModel.check half0177Geometry HalfCapacityData.lines half0177Rows = true := half0177_accepted.2.1
theorem half0177_box_check : SourceModel.checkBox half0177Geometry half0177 = true := half0177_accepted.2.2.1
theorem half0177_geometry_check : SourceModel.checkGeometry half0177Geometry = true := half0177_accepted.2.2.2.1
theorem half0177_role_check : RoleBinding.checkInput PartitionData.boxes half0177 = true := half0177_accepted.2.2.2.2
theorem half0177_source_rows : half0177Rows = SourceModel.build half0177Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0177_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0162_check, half0163_check, half0164_check, half0165_check, half0166_check, half0167_check, half0168_check, half0169_check, half0170_check,
    half0171_check, half0172_check, half0173_check, half0174_check, half0175_check, half0176_check, half0177_check]

end DiskCovering.N19.Hexagon.GramData.Block009
