module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block000
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4395, String.intercalate " " [
  "2s 1287v1a4hujf 1 7itqzxv5nexl 1 1tis1lhlhfz4 2 vpqg9we8vrf5 10 kk8iw13v4z0i m bzvydmxhq779 12 cyq4h33y0e2q m 4ga75xq8xjcr 8 9n7cwnrwd0vr 1y \
5zgixvovgsbq 18 6urptnl8d70z 13 -hjmaj1klv3fp 7j 12thovpzcm1s 6urptnl8d70y 1 0 3 0 0 1 4hcwihzecleu -249mpmmtnrzt 1 0 2eodhampm7yzrj dgradj9ux6ozvvldrncw \
1ahdndx56tew 1 7hj5xc01j9mx 1 1ny5ga0r0jsv 2 ynvg2p5tu38q 17 kznxjn2845ck n g9xa2oq7kfqo 1g de5j4p2azkes n 4b5kauic9z9k 9 ch2cwkrdpst5 1l 4ml4ca7o0joi m \
6pmbv4uavbgk 12 -hjmaj5coc0mf 6l 16gmjd1f8mox 6pmbv4uavbgj 1 0 3 1 4xabpxb7uj0l -3es6e55znds7 1 1 44x42g13o1b7 -1239s8zn9uw8 1 1 3fsbndktpd11 \
14lbfupyqb66 1 0 kdnjyz6pmfo4vb qxikr2jpuddzrr6rjaps 1dvn61fq0ldi 1 7gxa8frljxr0 1 1l5jimtodjro 1 10cw3rbsfm59e o l7jsjy5iaf10 k iicy8ty9iqxs 18 \
dm1e505l5u38 k 48nosfv7xljl 7 dtarff4vfgfn 18 46fgdny1qm93 f 6o3hecenc33m v -hjmaj1mjeyw1 59 17hh1apr7b54 6o3hecenc33l @18,4 3jz0xnis1965 rjlughd3b05 1 1 \
3ci5ffeu4k0i 1erbxuxxq5a9 1 1 30mwdduyzf7x 2et8cdma18pi 1 0 3yg8i8iei1uz y31kn0etw92iu2chz4 1ffjrspl24xp 1 7gmqxe8n8w5k 1 1jrdqkjr6tna 2 119ljknuph5hx 1d \
lbinrwcagsby n jnxp8pjfksqx 1q dq09cycdc7e6 n 47fjfl1s9n0m 8 egyl0s6b08bv 1c 3zlhkrmo92y0 e 6nixk9ix4gio z -hjmahuu0sjgl 5y 17v2riqjnb1j 6nixk9ix4gim \
@18,4 2xqdteg3rzsm 2nesxcj6fq45 1 1 2z6ymwgkhyp5 2j3iv05lt8c3 1 1 2tcjupw81cj3 306y7dd44jsy 1 0 6i7cf94hh9cm9f 12s3pk9ffm4vo5eo53b4 1gwbrliqbvvm 1 \
7gchrys413g7 1 1idduixo4gzv 2 127v70imxn0jr 1g lfhydn2zz44k n kul3mj7d4yq6 1u dtzjyp32uj6s n 467yrmo12t7e 8 f4d6yeea1d9h 19 3tf7vgwbhbbl c 6n28q6kpe5gt y \
-hjmahs1jgyu4 5t 1861nvkog3kk 6n28q6kpe5gs @18,4 2me1p60yda3e 3jwjetcks0d9 1 1 2sk7epbc6rtr 32gkrqyr6tdg 1 1 2pq7zaulgyi5 3ajisbph1lu7 1 0 kch9owvrkmkovf \
3d6tldtgqao8yywcfwu8 1hlm30fq4cju 1 7g7h3bbnlpbv 1 1hogm3zsve5q 2 12pm05199kttz 1h lhhpxl7af4en n lgcoiuyz0o59 1v dvzbin7dajgv n 45mej12chac8 8 \
ffzc6ruvge5r 18 3qjv59696fcl c 6mv7am1duwbu y -hjmahrnbxewm 5t 18anhk1wkugb 6mv7am1duwbt @18,4 2aj4se1utdj3 4fjqeptybo7o 1 1 2lvanp76wnyp 3lciytfeuai0 1 \
1 2m3u9f2909ez 3kouvhr0b5lr 1 0 vu4t0jgq0fg3il 5dwijtb562oecr1cpgjk 1hxzqc1iv6kl 1 7g4zqewb6g5j 1 1hc0r5evf15s 2 12yn2osfwde3x 1h lihmj1s8esyj n \
lrcoq1wnwr79 1w dwz843sba80r n 45bohc66amj8 7 flrnwg945laj 18 3p5yur49196n c 6mrzihnyunuk w -hjmakggeh9p5 5q 18cr3l6fzoly 6mrzihnyunuj @18,4 24a2zj0utkdu \
4v2p8c08by4x 1 1 2ihblnk4oe6z 3umjrlqplk3s 1 1 2kahid1f6ez0 3pp09589hnji 1 0 82jsoadgd98319 je1us4ppt2fu2pc2jnk 1ia76hkwk2lh 1 7g2j1arqjkoc 1 \
1gzlfk8hx579 2 137rzjfkfdq38 1j ljhjkf9pr6s8 n m2flb3abjrvd 1y dxz55h9smlug n 450zu5cimjlb 8 frji7o6y0ct1 17 3nt78fd7bzcx b 6moyq8wvfgrk y -hjmaj3c3v2v2 \
5r 18eq25mdmybw 6moyq8wvfgrj @18,4 211i43mzmz6p 52rnr33wczo4 1 1 2grte2nzblpt 3z859n9m6wci 1 1 2jdqqed1tu9j 3s6hequt20co 1 0 dgvuz62adhab3 \
1ch4mybsaio3l6rc6d4w 1im8jgwe40on 1 7g0300rzsib5 1 1gn6nw6kez57 2 13h0sq0rbxpvj 1j lkhgzx6d7b9k n mdlgzyza3ftu 1z dyz2kz6g2qbs n 44qclpuu2w6b 8 \
fxavfx2qhbwq 16 3mhiuzilxjvx b 6mm4qo57qbfl y -hjmal53w1jly 5t 18gkiitflmd7 6mm4qo57qbfk @18,4 1xpm3z9t1wij 5aezeaewkg6l 1 1 2f1wm1rhbzwk 43stsqnzomqk 1 \
1 2igxzspwwgyi 3unkm6cnxau5 1 0 248ucdpp9uml843 @4w,1 1is6yucj1q3v 1 7fyv8d4x2tsv 1 1ggzhue6jis6 2 13looh37gw9xi 1j lkzftzlacq0o m mj7jqbf0biad 1y \
dzh1f1ld852w m 44l1iqmrjfn7 8 g06drk31jiov 15 3lu2ylcewrh1 b 6mks8a4i4lfh x -hjmakedvjn0o 5p 18hg3klhz3kc 6mks8a4i4lfg @18,4 1u9u6vletev1 5i0peocso23c 1 \
1 2dbjk5helbyj 48cm1xs547ie 1 1 2hk30mde0zjz 3x4a619kx7vf 1 0 ca2atoq1y1zs2h uapecgd6ko28qq33z7k 1iy3wrsyt93h 1 7fxnmpb9fxoz 1 1gash2lktuuk 2 \
13qdk0k1dxvpj 1k llheqn426r86 n moue6ce787oy 20 dzz0bp4526ae n 44fqsmhfgqu3 8 g31rxwfebuo7 16 3l6wd7nc9x71 a 6mjhccrtoi99 y -hjmajlwp77wc 5o 18iam0n4w0ey \
6mjhccrtoi98 @18,4 1si9xkhyym2c 5lsz6g852ndh 1 1 2cg6d73ftrrt 4am6agn5sin3 1 1 2h3mlo1ep487 3ychwuta90h0 1 0 k0r1pgsl1in9tp @2g,1 1j3zdqmywicq 1 \
7fwg71crnjlu 1 1g4llmiewlib 2 13v3fmg5u0yrv 1k llzdppqo1ips n mui0ozgplbul 21 e0gzarqqwxs0 n 44agfdvryd20 8 g5x202kf5i0f 15 3kjyx52ltl79 a 6mi822q0slix x \
-hjmak6xpb2qx 5q 18j42g28xgbd 6mi822q0sliw @18,4 1qpgid76rnkw 5pkuzqd1o42f 1 1 2bkoeubt2idt 4cvipl94tbd1 1 1 2gn5irnfj341 3zkmcmhgvmo3 1 0 \
99xs82vw1mwt3dz @c8,1 1j9te3nc88d7 1 7fv8xe6pbw4a 1 1fyevodozdbo 2 13zubhea95vu3 1k lmhcqo9s9cyf n n06fj0vjx02e 21 e0yybq9v4s0n n 4456f55v4wnh 8 \
g8s7zslu7s22 15 3jxago4fku2s a 6mh0ci4qoizt x -hjmaj21k7abv 5p 18jwhirllh3a 6mh0ci4qoizs @18,4 1ov9koqmio3f 5tcczro126j9 1 1 2ap1g5iejdsf 4f4ne9eclnh3 1 \
1 2g6nqmp6ccrg 40snil1bzfop 1 0 l17q89d4219od @eo,1 1jflybsbkvhj 1 7fu1trtfiy97 1 1fs8b9t5deqz 2 144m7vmzat21l 1l lmzbtcykg77e n n5vn1hrey1t6 21 \
e1gxeeynbm9m n 43zwrwoh3bo3 8 gbn9y3bsblg5 15 3jauudfzjvhy a 6mfu6upzejb2 x -hjmahmxp2aiq 5p 18knvsxt3l15 6mfu6upzejb1 @18,4 1mzk5h98p0d7 5x3hbqf8ylp8 1 \
1 29t97usjcn1d 4hdkfde9bb0q 1 1 2fq57y7keavz 420lfylpxyb3 1 0 28glly7uardmkct @18,1 1jihp2zgtieu 1 7ftgc7kos8hi 1 1fp533zrfhef 3 1470jwo8ij1ev 2d \
ln8bdg8vrwr6 q n8qjpp71l6pc 2l e1pwyi8ynbte q 43xa34jpzf9t 8 gd2rer75hg24 1a 3izqaxoroxef b 6mf9ot8zqwm3 10 -hjmaj2s7z2gd 6i 18l17a82q51f 6mf9ot8zqwm1 \
@18,4 1l26ibng3zee 60u84qc4wrct 1 1 28xbgb8u7r75 4jm9vs4dqeu5 1 1 2f9lxept0rg0 438g5ypi8mfj 1 0 4f37hla3vwqo5 @dg,1 1jld2xe99fj4 1 7fsuw5wl2a0v 1 \
1fm1wel8poyj 2 149f54xecvwdg 1m lnhaxrblwl54 n nblnn511bwnf 22 e1ywitbos07c n 43unhn8qe3fx 8 gei7vp4upe7g 14 3ionx07pc7eh 9 6mepkel7ipwx y -hjmaj2pmywnc \
5m 18le9t4dwzi8 6mepkel7ipww @18,4 1k2t290yilyb 62pgi6xxwe7v 1 1 28haepfo3urx 4kqjslrn8cuh 1 1 2f1bz9vagui5 43ucc2nep9zu 1 0 5klzg18n2lbdl \
1olesowqd5c4hhg67yf4 1jo83wwggm0j 1 7fs9hmucm38a 1 1fiyr5zich2w 2 14btzljsiz8wy 1l lnqai8wzk75f n negyv9kcim64 22 e27w3ax2fm7n n 43s0zgynpl46 8 \
gfxnd27tkbaf 15 3idnnxpxc54q a 6me5tj54oc58 x -hjmahm9ho3x8 5q 18lr3g60dbow 6me5tj54oc57 @18,4 1j2xz2vsvas9 64kljskzrlpu 1 1 2817vhwghqkn 4lurub17gmev 1 \
1 2et1to8f92rs 44g7ps9z37zl 1 0 410ncsfkdpoudt o8kbh5w59c1sldo36kg 1jr2s7g161pq 1 7fro4lkn2cw3 1 1ffvna5fmzpi 3 14e93f5suletg 2e lnza38mhu1so q \
nhchjnhpgldr 2m e2gvoamkpguw q 43peki5iempz 9 ghd1udfpjrpd 19 3i2pj7urwy34 b 6mdmg81zkjyb 11 -hjmaizrg6kbs 6n 18m3o6t5yvyd 6mdmg81zkjy9 @18,4 \
1i2k85k75xn6 66fna5ili1ax 1 1 27l3td5nwoay 4myy18dsqj85 1 1 2ekrgfq6wdvz 4522b8v1x3ct 1 0 x1xt0615azw3 312jfn8ino082o7iebk 1jshzk44vn5a 1 7frdgnhz1s3l 1 \
1fec3wltesw7 2 14fgqt5y5doxx 1m lo3rvr5nebc8 n nisbn2mymtvj 23 e2ldgt5q9qeg n 43o3e9s4h1d5 8 gi2qptpn3omd 14 3hx998fjpog3 9 6mdcwkflmqo2 x -hjmaitjoygsm \
5l 18m9va4jw2jp 6mdcwkflmqo0 @18,4 1h1mpijhy3bg 68alpvuk0y2k 1 1 274y6yp8womg 4o32dq72ge55 1 1 2ecgve8afkub 45nw4ln6s687 1 0 1pa8yf1xyat1n9 @3o,1 \
1jtx3qjcdcnu 1 7fr2t313vjl1 1 1fcskw5e6ll3 2 14gogj9lbszc9 1m lo89objw44et n nk87lepatlme 23 e2pv9djyzjh1 n 43ms8uznt2bt 8 gisfcf4sj69w 14 3hrti2u80gqw a \
6md3g8rlesj0 x -hjmaim3twtar 5r 18mg06sr4qoo 6md3g8rlesiz @18,4 1giy5t201syu 6981pgem4su1 1 1 26wus8dz5wia 4on3v64dy3ta 1 1 2e8bhw6r8156 45ysqs8gv74y 1 0 \
68z9vp07simhrb @b0,1 1jvc4qxvplaw 1 7fqs5w66tn70 1 1fb928tvid8v 2 14hw8lm1dcmu8 1m locrgxnl2nwz n nlo5eub0a7jn 23 e2ud1znny2z7 n 43lh49szotig 8 \
gji3q6aw6jju 15 3hme9o9ryqsa a 6mcu38m5v055 x -hjmaidcgvsz9 5r 18mm2x4ulbji 6mcu38m5v053 @18,4 1g047grzdaqf 6a5gvlj7wa3k 1 1 26oqywzaqhqr 4p74w4rm1osy 1 \
1 2e462dl37ah9 469p5ztmquzo 1 0 1x14wrpd9ozbh1 @4w,1 1jwr2lk9wvct 1 7fqhj2xalfbq 1 1f9pjyolpk97 2 14j430cw3rk3f 1m loh99lc5t852 n nn453keuprz8 23 \
e2yuunc8on7a n 43k60i8o4bv4 8 gk7rv3rnz1f5 14 3hgzjxy5tr50 a 6mcktjjy6v15 x -hjmai3iu7yek 5r 18ms3hfm6fyy 6mcktjjy6v13 @18,4 1fh4od18zwjn 6b2v8dybh7wg 1 \
1 26gmqu42jzkv 4pr5gnnlekhv 1 1 2e00ktnde9xu 46kle91vulzm 1 0 j6fxquqkjmvtr 4uigp16fg9lyioc0mww 1jy5xbyxcna2 1 7fq6wn0hgi3g 1 1f8620ali8wo 3 \
14kbzst7csz26 2f lolr2eploo5w q nok6p535eqsr 2o e33cngpok384 q 43iuxj2vck21 8 gkxfr0w1v4qc 19 3hblcum79xbe b 6mcbn6p3lgbk 10 -hjmaj7oo2j3n 6k \
18my1uzsvndt 6mcbn6p3lgbi @18,4 1exze29ld8tm 6c08rwdiz57s 1 1 268i3tclrymc 4qb5ksazwymw 1 1 2dvv17llp9mw 46vhfkkcr00r 1 0 8tkral87xrf6er @ks,1 \
1jzkoun4anrx 1 7fpwal82xx04 1 1f6mkhstibz6 2 14ljyvvq36ijb 1m loq8v1oxhxbd n nq0a3wsul123 24 e37ug3p0dcdl n 43hjvftd4ba3 7 gln3eih2v8je 14 3h67o79sn401 a \
6mc2k19xyjji v -hjmahqqvxrgg 5n 18n3y4xlabl1 6mc2k19xyjjh @18,4 1eeo5t91031d 6cxli7i4h4rc 1 1 260d1o6m1d62 4qv58k8aqwqr 1 1 2drpfinouj90 476d9z0364i1 1 0 \
40zz7pjxuh2m8ol @eo,1 1k0zdayxtnsp 1 7fplowhcagqj 1 1f5339lnhcye 2 14ms0e6z0jy23 1n louqnylebp85 n nrgfhd3tqs9n 24 e3cc90lh74ad n 43g8u3oktbbw 8 \
gmcqst7q6g98 14 3h0ui30qll7h a 6mbtk8u6fpw6 x -hjmaj5xa466x 5r 18n9s7o6l0au 6mbtk8u6fpw5 @18,4 1dv6si9gmuv8 6duxfe123ngl 1 1 25s7k815og6r 4rf4g0xsdbc7 1 \
1 2dnjrq1gcy6x 47h8xh02023x 1 0 tey7of1l45c4op @18,1 1k1oobzprt33 1 7fpge7dy19jk 1 1f4bctdsuihm 2 14ne20ir1xo9u 1m lowzkcv6h8iw m ns6iurp7q71e 22 \
e3el5ev9cnl4 m 43flbrhyo8sf 7 gmpkeslic8qk 12 3gy63w4nyoaq 9 6mbp3jqbbg75 u -hjmaj0g1x7qs 5e 18ncogt8limq 6mbp3jqbbg74 @18,4 1dbj2o5i0fgn 6es8jimy2ekw 1 \
1 25k1na8lx7fa 4rz377xkkyyv 1 1 2dje1symilbx 47s4e375bagp 1 0 1hqaari677qel3 6qdn6rmxglchxxsovtog 1k2dykr13iwo 1 7fpb3lpqwc5b 1 1f3jmgl7unzv 2 \
14o0481xnagtx 1m loz8gr4pjngl n nswmp4rczhq6 23 e3gu1t4sf2it n 43extmt9ks2j 7 gn2dyllbmews 14 3gvhua4qpgo0 9 6mbknntsclhy v -hjmairvbhi0l 5h 18nfk6u49hqe \
6mbknntsclhx @18,4 1d1mrlwe51qu 6f8vspk3mhg6 1 1 25fyiy4jdza5 4s92eq96j42s 1 1 2dhb61i4nhq6 47xk1tkhwi1a 1 0 1zvxag7g0es2o7 @9s,1 1k33819rsle2 1 \
7fp5t3gsdzdz 1 1f2rw788wvy5 2 14om70t3099lu 1n lp1hd5cw6sv0 n ntmr0gzi2d6s 24 e3j2y7cz27x8 n 43eabpmpd36x 8 gnf7g8acmvse 13 3gstp8ooayfl 9 6mbg8l2jcduu x \
-hjmaig1z8xfj 5n 18nifds92v3p 6mbg8l2jcdus @18,4 1crosfc15ui9 6fpiuo02q5i8 1 1 25bvao2l0b5k 4sj1i6pkjl1s 1 1 2df89qmubcb6 482znu86d5pb 1 0 3dtw1n59qnu9v9 \
@og,1 1k3sgsbw506m 1 7fp0io2cjv9a 1 1f205yaddsgt 2 14p8ah7jkwmmk 1m lp3q9scagixv n nucvvnpriiri 24 e3lbuucdby03 n 43dmtxe9m297 8 gns0v9wzwgeg 14 \
3gq5oujezopc 9 6mbbuel7j9wd x -hjmakyavs2qt 5n 18nl9zmnxu1t 6mbbuel7j9wb @18,4 1chp42kigeg7 6g65peautld8 1 1 257ryf80a95c 4st0hlhg8epq 1 1 2dd5cw97cx9s \
488f8590x71p 1 0 7wunijl5777uwlr @ic,1 1k4hon67wabh 1 7fov8cxm735g 1 1f18fx835tyy 2 14puefc5e4wic 1m lp5z62bdsic2 n nv313ov9lmqd 24 e3nkr4bgnxea n \
43czcgfcw897 8 go4u8r5vnxec 14 3gnhsvqpbb9k 9 6mb7gwh679m7 x -hjmaj2q2x2rp 5m 18no45i2tzzi 6mb7gwh679m6 @18,4 1c7npgo878kp 6gmscwsemj75 1 1 253oi6pwahzw \
4t2zcyrissip 1 1 2db2fi9nfgfr 48duqqpvm9zo 1 0 nfp0l33mulv73 @4w,1 1k56vpp6ftid 1 7fopy59edip6 1 1f0gpzsizn8n 2 14qgiylhkvedw 1n lp882bo387no n \
nvt6slhx8na5 24 e3ptndo63mpw n 43cbv74dc3qe 8 gohnk36v9w6s 14 3gku1gb7e9sa 9 6mb3475xpm4k y -hjmagxmlux81 5m 18nqxsj41krn 6mb3475xpm4j @18,4 1bxkjhme5gue \
6h3et7so4aqh 1 1 24zkxxp5m4ot 4tcy4aqh15oj 1 1 2d8zhkklyjne 48ja7mpkbt9y 1 0 n6bvwbf02qmaup 2oy99wnkl1c76diocq9s 1k5w246yqabo 1 7foko05km870 1 \
1ezp01b6rg42 2 14r2o6r1v6z9c 1m lpagyy24pga5 n nwjd2trpo4ps 24 e3s2k027kvcd n 43boe1ij8szx 8 gougsn3hy139 14 3gi6eooad0vf 9 6maysfizyj2g x -hjmaj29xrde9 \
5n 18ntqtk18chc 6maysfizyj2e @18,4 1bnfl09hov05 6hk12bnkjvb5 1 1 24vh9naiad5z 4tmwrlkzb6b1 1 1 2d6wj32i654x 48opmtawqyy5 1 0 1orqglvu5h97 @h4,1 \
1k6l7q297tnd 1 7fofdyl10yxa 1 1eyxa6v8mcxs 2 14rotzrhtn2d4 1n lpcpvimvnqis n nx9jtlvo5bfi 25 e3ubgkmyj5l0 n 43b0x3wxdo4d 8 gp79z3w2bc3w 14 3gfiwfbk6qv5 a \
6mauhg5v98wp x -hjmakjifto4q 5s 18nwjc3329oy 6mauhg5v98wn @18,4 1bd8su9n08p1 6i0n48p0fxv6 1 1 24rdhamhqa2a 4twvavhplsio 1 1 2d4tk1nr2hvl 48u50akqeou0 1 0 \
673uiu3272bd0dr @4w,1 1k7ach6wow50 1 7foa40zzfyjd 1 1ey5kiu1fkzd 2 14sb0braa7njr 1n lpeyruh1rokd n nxzqyq3q56x7 24 e3wkcwh4n3ml n 43adggbq545y 7 \
gpk33t7gbuiu 14 3gcvilj2fwa2 9 6maq76jao9nm w -hjmaj2zk8wj1 5i 18nzbdrj0pq4 6maq76jao9nk @18,4 1b305s2v7le3 6ih8yz8vkyyy 1 1 24n9kutgohhd 4u6tq4nbh9lj 1 \
1 2d2qkg8rg3yn 48zkc2lunp0b 1 0 v8sxv8t6m0z3 @eo,1 1k7zghqh2d77 1 7fo4u6j9x155 1 1exduwo1jjel 2 14sx7ae33hoe5 1m lph7oaty16vf n nypymi1a5t00 24 \
e3yt9cu0wlxn n 439pzywdu15n 8 gpww64u6m0n3 13 3ga89bkv1qwx 9 6malxrdfq6ly x -hjmaj343wfw0 5n 18o22vj3nwk1 6malxrdfq6lw @18,4 1aspmkvb6smi 6ixumjn118tl 1 \
1 24j5kazl4ssb 4ugs1d8g373i 1 1 2d0nkapxvoxz 494zm5h2oia5 1 0 j2gkzhmt6oth 2f98cil7q4sz9c60bgg 1k8c064qgtzt 1 7fo27avizrb8 1 1ex006ee1hif 2 14t8ayidq51vh \
1n lpic4ej31o3o n nz32le6ae090 25 e3zxpgj5x35w n 439e9uac9sgd 8 gq3aoovmpmlp 13 3g8wobt260dr 9 6majtazcmppm x -hjmahlcn8o37 5n 18o3gge8rv3i 6majtazcmppk \
@18,4 1aid5yhazbbs 6jeg2y7b4x8t 1 1 24f1fm8u9veh 4uqq8lfq6jye 1 1 2cykjkzoq46d 49aeuj97hgo4 1 0 5qngb5eoepb6l ywhqlu3394e3qgsxds 1k8ojqbkn6ab 1 \
7fnzkfhhn1u5 1 1ewm5dwzclyd 2 14tjeug5wepcb 1n lpjgkr6soem6 m nzg6ri1b7rp9 23 e4125t6vjtoe m 4392joy0l7mz 8 gq9p6aemcwfz 11 3g7l4jks0kl0 9 6mahp5024jeq w \
-hjmaj25pdzk0 5j 18o4tugyenn8 6mahp5024jeo @18,4 1ad677ajt49g 6jmqqgwfyplp 1 1 24czbpr2yw8e 4uvpapg8s7ci 1 1 2cxj10in89d4 49d4g39hp5qe 1 0 rnq28obyqzex9 \
@eo,1 1k9130rjyzyc 1 7fnwxlj3ac9k 1 1ew8apc9vpqi 2 14tuitasq3prb 1m lpkl0uxe41qx n nztaz126ef0e 24 e426lwxgzgt5 n 438qto1zdnh9 7 gqg3nrcozm1s 13 \
3g69lsoawnpr 9 6mafl306cakg v -hjmahkg0vqr4 5j 18o675xakvm7 6mafl306cake @18,4 1a7yqlddgnnd 6jv1c79ji3p3 1 1 24ax6rp0eslo 4v0obtfs3pmq 1 1 2cwhiaye4d5r \
49fu1811wpv3 1 0 wej000zs65wqr3 @ic,1 1k9dm8fqfnmi 1 7fnuarjlmse7 1 1evufwyz6yoy 3 14u5n18th315l 2g lplphc8j4kpp r o06ff9yx9ek5 2q e43b2e8lzzrx r \
438f3l3kkp1g 9 gqmi423lj4be 1a 3g4y4atdsg0t a 6madhd24t0s7 12 -hjmakk8mbgr1 6n 18o7k9ixudqi 6madhd24t0s5 @18,4 1a2qryjplvdc 6k3bw5c2uao1 1 1 248v0rykjvkz \
4v5nbxf5vckc 1 1 2cvfzgah4tdd 49ijlxk8oy4a 1 0 6ah8qrzwk1f9jcb @7c,1 1k9q56cm4v80 1 7fnrnyzwgrhn 1 1evgl8j8hqdm 2 14ugrc36ji4iq 1n lpmtxkk0sx9q n \
o0jjwxgktffr 25 e44fimk3ocby n 4383dmm5d4sh 8 gqswk8dwsid7 13 3g3mnu6m12zz 9 6mabdr286184 x -hjmakkqy3xpy 5n 18o8xaj239k4 6mabdr286182 @18,4 19xib4k42nav \
6kbmeb5j0v93 1 1 246stqfowoa0 4vamb1f7sh7a 1 1 2cueggifzhv0 49l967vem9ph 1 0 36bwac5gf1jd3xp @c8,1 1ka2nvw7cckd 1 7fnp17linqh5 1 1ev2qmi07onl 2 \
14urvr23d880m 1n lpnydock11hj n o0wohfqq19oo 25 e45jyqcmwgjr n 437rnrb44y1k 8 gqzb02qnizm1 13 3g2b8ga48fx9 9 6ma9aalzzivx x -hjmaj37tx441 5n 18oaa7wcc13w \
6ma9aalzzivw @18,4 19s9bx1o8jy4 6kjwuord1rum 1 1 244qln0ajv1c 4vfl95grjjxf 1 1 2ctcxbludshg 49nyq2yw8q10 1 0 6rfja7p1pn94rx @4w,1 1kaf6hl81ug9 1 \
7fnmege9gequ 1 1euovxve70gu 2 14v30e65rzip0 1n lpp2u27hdfzn n o19t9jgzaq9s 24 e46of47k8v1v n 437fxuy9e4ki 8 gr5pewsekyz5 13 3g0zua30h1cb 9 6ma774xkxbj6 x \
-hjmakxgi8p0n 5m 18obmy8tkfmc 6ma774xkxbj5 @18,4 19mzu5jybyvu 6ks79a71vcl7 1 1 242ochka46nn 4vkk69kms4hq 1 1 2csbe1k80l1l 49qo9iv23ynw 1 0 29acijm74l1fvx \
3vlyyfccd0hkexv7pj4 1karorhsctc9 1 7fnjrr2a89sb 1 1eub1ffzs5rq 3 14ve52d3qv372 2g lpq7a0g6hppt q o1my0wlmcflw 2p e47sv2g9d4s1 q 437484zezo2o 9 \
grc3txfd8aww 18 3fzoh2qblqy9 a 6ma540tecoai 11 -hjmahloe1jvs 6k 18ocznjhrr5f 6ma540tecoag @18,4 19hptniwohsx 6l0hm3i2ebdk 1 1 240m29zjsdk9 4vpj2drn4u1l 1 \
1 2cr9umd4k98d 49tdsjk8r9er 1 0 9vcg8txkq2qfn9 @jk,1 1kb46yxstjb0 1 7fnh51myndu0 1 1etx6sw32q27 2 14vp9zxsdtdny 1n lprbqd8a063a n o2031brq1ja4 25 \
e48xbf8cvl5i n 436sico3ztyd 8 grii7qb9m3wl 14 3fyd54j75zrb 9 6ma319280y89 x -hjmaj2xlbv4a 5o 18oec4saqoqm 6ma319280y87 @18,4 19cfa8asuksf 6l8rx4pvhrz0 1 \
1 23yjr05zb2z6 4vuhxi2m7f63 1 1 2cq8b203ookw 49w3b52spia7 1 0 9tz2vt90zvyl7 @18,1 1kbgoy1lye2l 1 7fneidcuc3o4 1 1etjc8q6bb4c 2 14w0f1ntlqpcj 1n \
lpsg6liux8lm n o2d84mpb4xi2 25 e4a1rnixsnnu n 436gsnipreqn 7 growl77kxudm 13 3fx1u8x7b46l 9 6ma0ymuh2s6c v -hjmaj2r2m87h 5j 18ofoieh361r 6ma0ymuh2s6b \
@18,4 19747p44q8dm 6lh26dvxz81k 1 1 23whenzfys2h 4vzgrmidkpx4 1 1 2cp6rcgp18em 49ystbf2h7jb 1 0 2ufbq5aj72s729 @4w,1 1kbt6otv7xx7 1 7fnbvq7tjydw 1 \
1et5hqxrlhyd 2 14wbk7jnmwdse 1n lptkmpdcbk9d n o2qdatybh709 25 e4b67rdf6zbl n 436531isfp7z 8 grvayc1r4a66 13 3fvqkfvjxymg 9 6m9yw66iyg5z x -hjmahlnr4gr1 \
5n 18oh0sdsdyui 6m9yw66iyg5x @18,4 191slv3jirqv 6lpcdv1qmj8a 1 1 23uf19bslp32 4w4fkr3qsnuq 1 1 2co57hqg8rra 4a1ib2lekhob 1 0 13frws7kqz8c5k9 @7c,1 \
1kc5obezinpp 1 7fn993couv9h 1 1esrn6yhkixu 3 14wmpl9pbigxk 2g lpup323uvo9u q o33io9p19ru5 2p e4cao43xr3c2 q 435tdetb5ofa 8 gs1pailliori 18 3fufbtx07o9i a \
6m9wtztyk25b 10 -hjmaj2d17t33 6g 18oicvn0cd8u 6m9wtztyk25a @18,4 18wggj9qnfa7 6lxmjk8q5z78 1 1 23scms2vlqgr 4w9ecvvjea2h 1 1 2cn3nhswxnd5 4a47sem5h3gw 1 \
0 5mbjr2turgtg3 @2g,1 1kci5r3dv1tq 1 7fn6mhc0fm28 1 1esdsnsn123y 2 14wxv4exnf2gw 1n lpvtjey22pls n o3go639z0hr4 25 e4df4gy4y4o0 n 435hntxv7hvu 8 \
gs83m5itx7y4 14 3ft44bzu26d4 a 6m9us0nc8i9n x -hjmakkbbiqba 5t 18ojou7oy8ub 6m9us0nc8i9m @18,4 18r3rijekrl9 6m5wnhida7pz 1 1 23qa784iwdxz 4wed40ukvp8c 1 \
1 2cm23cnmppkx 4a6x9bhnodz1 1 0 gcrslfqxyfqbr @eo,1",
  "1kcumx1ry22e 1 7fn3zwr52ln1 1 1erzy8ksoqhc 3 14x90qgqap52k 2g lpwxzir1jz8p q o3ttpbuwqpre 2p e4ejkkr4feax q 4355ydjn0pfr 8 gsehxo15kgss 19 \
3frsxuyhbsl7 a 6m9sq5cxezqa z -hjmaj2wlu2pu 6g 18ol0q86feuo 6m9sq5cxezq8 @18,4 18lqilp3isu2 6me6pmw4mapk 1 1 23o7qlcjynmh 4wjbu61oq5m7 1 1 2cl0j2a56aby \
4a9mpt89ncj7 1 0 in5tefhglikp3 @zg,1 1kd73w2p0tfq 1 7fn1dd0xxs7v 1 1erm3u7mhi90 2 14xk6hwumtnll 1n lpy2fmk1cfa0 n o46zcxap7p1f 25 e4fo0ok47uc8 n \
434u8z0gr0jz 7 gskw8n2u1865 13 3fqhshum9vu2 9 6m9qoh6u32lu w -hjmahlmip6r0 5j 18omchl76qx4 6m9qoh6u32lt @18,4 18gcplf63m68 6mmgq0fgroaz 1 1 23m58vmrsz1p \
4woajbhodz52 1 1 2cjyymnzw728 4acc5vubukt2 1 0 fr61wupn8xlub9 @n8,1 1kdjkqxfrev9 1 7fmyqtkj1m92 1 1er89dmzrp5u 2 14xvch88guxi3 1n lpz6vzasw5nm n \
o4k57sfjyhev 25 e4gsh1avrkpu n 434ijjr89qld 7 gsrainstpmd9 13 3fp6oboakp7x 9 6m9on3br1zwt w -hjmaj2qnadys 5j 18ono28f1jlm 6m9on3br1zwr @18,4 18ayca9nugt3 \
6muqom5ua6x2 1 1 23k2q2uyz48c 4wt97h7dale7 1 1 2cixe1sqfqoj 4af1ljc6qaru 1 0 33b4tivthsdbf @1e4,1 1kdpt32oqubj 1 7fmxfkb0ljrl 1 1er1c6fjy7oy 2 \
14y0xiatcrpwp 1n lpzr43g7hs48 n o4qq64whmu5u 24 e4hcp5gad76g n 434covgwbtrb 7 gsuhnkkd1s1v 13 3foj4mrxhpel 9 6m9nmg9lp17e v -hjmaj2xyj2ke 5i 18oobtbuwfji \
6m9nmg9lp17c @18,4 185jego7n618 6n30lg4po3av 1 1 23i066wxk4pd 4wy7un7kujog 1 1 2chvtbnwcpid 4ahr0rq6qcr3 1 0 145klfcpx6btwf @7c,1 1kdw1ev8tjay 1 \
7fmw4ayq0y0h 1 1equexwob0gl 2 14y6ilyisrdz2 1n lq0bcc2mqjoh n o4xb71357c8o 24 e4hwxe2plyqp n 4346u6cqnjx2 8 gsxos516nr98 13 3fnvl9cqx0r7 9 6m9mlwkv6ufu x \
-hjmakkcefoac 5n 18oozi89ukhe 6m9mlwkv6ufs @18,4 182tpsk5xf3j 6n75j77sgkn2 1 1 23gyvu7r12f6 4x0p5utvstjl 1 1 2chd0wm8ximr 4aj3q89cjcqm 1 0 5oouqsf6hhyb6p \
c4a5qky2mo0waou1la8 1ke29m63xbfg 1 7fmut2f1k3mi 1 1eqnhsnxt8ti 2 14yc3ohr1likl 1n lq0vkbq94dkm m o53w63irm5ck 23 e4ih5dqbzsmu m 4340zkaqcli1 8 \
gt0vwzjpt002 12 3fn822u4n1wd 8 6m9llbgtupm5 x -hjmaj3885gqg 5e 18opn81mk3qw 6m9llbgtupm4 @18,4 1803vwxy1nfm 6nbagidje0lu 1 1 23fxl7of68ib 4x36gtj4fh1g 1 \
1 2cgu8g916d83 4akgfl0oa7f2 1 0 fgbg9qmca0sy7 @c8,1 1ke8ht3ytey8 1 7fmthtsnleou 1 1eqgkm45iegi 2 14yhotlthry2k 1n lq1fsftr38oe n o5ah7pbxs446 24 \
e4j1dhttynqm n 433v4xf82tzl 8 gt431htgsxjg 13 3fmkj7ry5v3e 9 6m9kktpqwoka x -hjmaj2xv8a16 5m 18oqavo94fw2 6m9kktpqwok8 @18,4 17xdwsu82v9h 6nffddm5093s 1 \
1 23ewabaev9vc 4x5nrjbeekik 1 1 2cgbfyk7132t 4alt4u07is8l 1 0 13yzkim0i0vtrl @3o,1 1keepwya5max 1 7fms6lobpsae 1 1eq9nhauv1h6 2 14yn9yubfi8fc 1n \
lq200fh1qjxg n o5h28ybv1n91 25 e4jllhh4lyzo n 433pacat8i10 7 gt7a62mga3nr 13 3flx0l5bppc8 9 6m9jkc5duda0 w -hjmahlu18pu9 5j 18oqyj67hn1j 6m9jkc5dud9y \
@18,4 17unsf9dhk6i 6njk9sxrv0g0 1 1 23duz516yr6y 4x85206te4av 1 1 2cfsnfjofgsz 4an5tz7zsxt6 1 0 7tz95173qnspcr @y8,1 1keky0ffgdfe 1 7fmqvdhbr1rl 1 \
1eq2qb6pl0ag 2 14ysv6njeq3z0 1n lq2k8jjn64yz n o5nncqk8nnok 25 e4k5tljq1k17 n 433jfqd2ja3u 7 gtahab7rn10g 14 3fl9i9yj9ei6 9 6m9ijxxp4743 w -hjmahld19690 \
5j 18orm4hmcm8z 6m9ijxxp4742 @18,4 17rxir7gz7i2 6nnp5scmhxcl 1 1 23ctnow8a6uh 4xamc85h22q0 1 1 2cf9uv7fb9um 4aoij0o2ohvn 1 0 7wfwx9k27tfn6r @18,1 \
1ker63kubrez 1 7fmpk57cuftq 1 1epvt3q3vees 2 14yygh2tluf6c 1n lq34gs68nw9e m o5u8j3livymk 24 e4kq1u6bjbbm m 433dl3kn9nci 7 gtdoe7dsl699 11 3fkm0a8wufgi 9 \
6m9hjn4ay74a v -hjmaj32b86d0 5f 18os9nlg1u7v 6m9hjn4ay749 @18,4 17p73roadq6f 6nru1buvgiy8 1 1 23bsbyuzm0sf 4xd3m77h2c3e 1 1 2cer29jdm8h9 4apv7ychp9cm 1 0 \
4xor4qktd5l83 @198,1 1kexe3m3dzvz 1 7fmo8xfl4bh6 1 1epovy0r3t3e 2 14z41rlyd8fw5 1n lq3oowaesuqr m o60tp3524lqc 23 e4la9yaho9sz m 4337qijyb6li 7 \
gtgvi66qyc8w 11 3fjyiixl6fac 9 6m9gjcgrt0l4 v -hjmaj388dmkr 5f 18osx6l5ok2a 6m9gjcgrt0l3 @18,4 17mgjfnaiu7p 6nvywfgpa8sl 1 1 23aqzywxpmh5 4xfkvxcx2qq0 1 \
1 2ce89mjha1s5 4ar7ws9af09y 1 0 3fpfaemqhwz2xz @og,1 1kf3m3b7s03z 1 7fmmxpkxmvdd 1 1ephyqzefdar 2 14z9n4qtnqbtk 1o lq48x4x8wnx4 n o67exn3j3mgl 25 \
e4lui6xbs2zc n 4331vwoyslyk 8 gtk2lsmsdbtq 14 3fjb132kgz0v 9 6m9fj56zf06c x -hjmakl4flz1a 5n 18otkndn41hg 6m9fj56zf06a @18,4 17jptq3n3djo 6o03r36aieu8 1 \
1 239pnp1jbarc 4xi25elwr2wj 1 1 2cdpgy7o8do4 4asklieidhuv 1 0 bjjjpdfdeyq0dn @2g,1 1kf9tyhgzdkw 1 7fmlmij6hofh 1 1epb1n9s8yb4 2 14zf8gpw1qcij 1n \
lq4t54gka6kp n o6e04bsffgzc 24 e4meq6gn5lmx n 432w1dxfxslu 8 gtn9ppbovlbd 13 3finju1nzsfy 9 6m9eiwg740jr x -hjmaj31b3izn 5n 18ou8546123b 6m9eiwg740jp \
@18,4 17gyym06iicl 6o48lazto9gr 1 1 238ob58949sk 4xkjemyjr2xg 1 1 2cd6o8jweuve 4atxa4s74gg9 1 0 iwfv7uj6jl1r3 @dg,1 1kfg1ryeb1ty 1 7fmkbboxaljz 1 \
1ep44jqz23bj 2 14zktu2ev6egp 1n lq5dd42dnhu3 n o6klc4qhdqj2 25 e4myy62giwwb n 432q6vlxocpq 8 gtqgth1hq7k0 13 3fi02uyj0pwp 9 6m9dipi1fhbh x -hjmahluu2lb1 \
5n 18ouvlohlqju 6m9dipi1fhbf @18,4 17e7y2bfswp5 6o8df2xhaxgv 1 1 237mybgjsoxr 4xn0nmexqf34 1 1 2ccnvhk3r2xr 4av9ynee7lk9 1 0 9rt364nk857fd3 @9s,1 \
1kfm9nu66o8r 1 7fmj046xawgr 1 1eox7bu0xi86 2 14zqfchscljlu 1n lq5xlh4r6voq n o6r6pf2adt1n 25 e4nj6j4u2aqy n 432kc9v278o4 8 gttnwhkgk7nz 13 3fhcmabzhud8 9 \
6m9cip478po6 x -hjmakkkqxgqe 5n 18ovixzbjbt2 6m9cip478po5 @18,4 17bgs1zmftk1 6oci8ezfxg2d 1 1 236ll7pvzmnt 4xphwcz6cpnl 1 1 2cc52p886m8a 4awmn2956lul 1 0 \
6clx69lyszqb18r @4w,1 1kfshduv8msw 1 7fmhoxs06m7j 1 1eoqa8qlmaex 2 14zw0sjuumiu9 1n lq6htgqe2dkz n o6xrzewfiioa 25 e4o3eiqgxsn7 n 432ehsh3752b 7 \
gtwuzzkvxrn4 14 3fgp5v20bh5d 9 6m9bilpcdqzh w -hjmaj3hvi7r8 5j 18ow6c8i97b7 6m9bilpcdqzg @18,4 178pgjym8312 6ogn1b5w2qwd 1 1 235k7tzqb2fz 4xrz4und9ix1 1 \
1 2cbm9vk7mzxg 4axzbdchl54d 1 0 1545r44lukbz09 @ic,1 1kfyp3ip65x6 1 7fmgdradeehf 1 1eojd4c2bh4r 2 1501mb71i3qdd 1n lq721ks3s3ck n o74dbyew0ngm 25 \
e4onmms6nies n 4328na9klfgh 7 gu0235cygm11 13 3fg1pr6hutx5 9 6m9ailn5c2is w -hjmaj3amc0u6 5j 18owtob6aaf6 6m9ailn5c2ir @18,4 175xzj5z51u3 6okrtrh09o16 1 \
1 234iu69jbwoh 4xugd3fm4d5d 1 1 2cb3h0k01q0y 4azbzkogyuc8 1 0 4tgwfkrx7qb3 hg8vax1jmk71v8egow 1kg4wq2p19l8 1 7fmf2lawhkq0 1 1eocg1ondu5k 2 15077ty6qjwxt \
1n lq7m9kbpxiwo n o7ayo4lftx2c 25 e4p7umbssxyw n 4322sttnkg7p 7 gu396dr0nqte 13 3ffe9voeravs 8 6m99ilquxnn0 v -hjmahlqc50qd 5e 18oxh09pe3du 6m99ilquxnmy \
@18,4 1736cyix7fxx 6oowlrwz0xyi 1 1 233hg8irlyky 4xwxl3c0komd 1 1 2cako47jc9bn 4b0ono94vbmf 1 0 4cksdnh4ok6shj9 @n8,1 1kgb4dogte72 1 7fmdrey1j8f1 1 \
1eo5iw5q3d6b 3 150ctgk50dibe 2g lq86hsw9mgs3 r o7hk4c96pozj 2q e4ps2uwchvub r 431wyb8ji3tc 8 gu6g92bm1suz 1a 3fequd40hsv4 b 6m98iqtu25ti 11 -hjmaj3e65ok0 \
6o 18oy48zqhzbl 6m98iqtu25th @18,4 170eksycc4b1 6ot1dchyv7lf 1 1 232g20qvny2t 4xzesuco9vm4 1 1 2ca1v6irg1fk 4b21bo2iu68o 1 0 4nh102yj7fb9l \
f5cp686lac14dd1jzls 1kghby66c5ny 1 7fmcg93efcs7 1 1enylse7qiog 2 150if39ua8w3z 1o lq8qpwxurnq7 n o7o5k6c4hqfi 25 e4qcayxxn2sf n 431r3uf9uyjd 8 \
gu9nbtjntk8n 13 3fe3f2wegyco 9 6m97iw2czs68 x -hjmaj3ezs9nh 5n 18oyrhlv3f61 6m97iw2czs67 @18,4 16xmn1cs6ro9 6ox64h86b0am 1 1 231enixbzhpx 4y1w0chovaeg 1 \
1 2c9j27hmagrr 4b3dzk4oeymb 1 0 8gpenlmtu61j49 @2g,1 1kgnjfjqw8jr 1 7fmb53qzyjgn 1 1enroqe96yh8 3 150o0q362fxse 2h lq9axwg2mvc4 r o7uqzmpbb5ks 2r \
e4qwiyg5iaec r 431l9fdyj164 9 gucuenfoqyj1 19 3fdg011cf1gj a 6m96j1gaugts 12 -hjmahlols50p 6o 18ozeq46code 6m96j1gaugtr @18,4 16uujmmg0idi 6p1av63ruru8 1 \
1 230d8r1l14ku 4y4d7lr6079f 1 1 2c909741swke 4b4qncfn58c2 1 0 4clslo0dp1hj2x7 @18,1 1kgtqxznpiuk 1 7fm9ty13brty 1 1enkrli5i6a7 2 150tmgrwude0t 1n \
lq9v6513ccde n o81cj58xa3r7 25 e4rgr7167rfm n 431fey6x5vse 8 gug1gxfjwiy0 13 3fcslc3ww578 9 6m95jbu0ynj7 x -hjmaj3rsolow 5n 18p01vdnonr1 6m95jbu0ynj6 \
@18,4 16s2ajn6if29 6p5flf4y0ug1 1 1 22zbtp338a5e 4y6uem57buh6 1 1 2c8hg5dzwouh 4b63b0zgki4h 1 0 cwift7ae2bs0f @n8,1 1kgzyfrttd1a 1 7fm8isas2f70 1 \
1endufn2zgyy 2 150z89s3ydaml 1n lqafeh2q39yu m o87y4w2bu06a 24 e4s0zj2syp12 m 4319kgglvqj2 8 guj8iwuhi18l 11 3fc56y7o6seg 8 6m94jp7j9lz1 w -hjmalr0qyo7g \
5f 18p0oyoz88fh 6m94jp7j9lyz @18,4 16p9vrahnybq 6p9kb8bvbgrj 1 1 22yaed1aza93 4y9bldnwhebv 1 1 2c7yn2bej4fx 4b7fyls689vl 1 0 2u0da61ruke79eb @8k,1 \
1kh65pigaevm 1 7fm77o45mdvn 1 1en6xh1ggtcj 2 1514tyfn9db5x 1n lqazm8ihuh6g n o8ejl0gnf2se 25 e4sl7aikpw8o n 4313q55ezjl7 8 gumflpjcui9f 14 3fbhsn8pw3dz 9 \
6m93jx0oi361 x -hjmahlvvsbdy 5n 18p1c5luvseb 6m93jx0oi35z @18,4 16mhb8filb4l 6pdp0loq8rw0 1 1 22x8yqvoncxe 4ybsrwbd3z46 1 1 2c7ftxw7lgzj 4b8sm2tto0my 1 0 \
4bw20zzqvihpdar @3o,1 1khcd2rv33h3 1 7fm5wj1da5fi 1 1en00ct2klpo 3 151aft6ktugkg 2h lqbjuh1d145q r o8l57t6ouae6 2r e4t5fj1fwj7y r 430xvpd7535o 9 \
gupmnl309gmm 1a 3fauervsg6ef a 6m92kcnzvnan 12 -hjmaj3kbwiiw 6o 18p1z7fjw8j6 6m92kcnzvnam @18,4 16jokxx1do02 6phtpj7patci 1 1 22w7iulokmcf 4ye9y63oun4l 1 \
1 2c6x0s4d0ywr 4ba59g4gf6m1 1 0 17qnxtlquy2j23 @2g,1 1khikcxdncyb 2 7fm4legsgfxp 1 1emt3ac3ifid 3 151g1o1ac0tc9 2h lqc42l18tw57 q o8rqu8dry070 36 \
e4tpnn1bpb7f q 430s1bct00dq 8 gustpj9wssrn 18 3fa714ur4wmn a 6m91ksgrv9ho z -hjmaj3n9mxud 6s 18p2m95enmmy 6m91ksgrv9hn @18,4 16gvoulgxcxz 6plye0wyzj3z 1 \
1 22v62o6r22p0 4ygr470zceo6 1 1 2c6e7kzsqtfw 4bbhwpo4175j 1 0 22yd3q09cshj8p @180,1 1khormqnx06f 1 7fm3a9tdzbtu 1 1emm66jdpac5 2 151lnlhvbxmsi 1o \
lqcoatj35vk7 n o8ycj846oxj3 25 e4u9vvj61amf n 430m6wicdbhp 7 guw0r567sxxk 13 3f9jnt6q9ieq 9 6m90lbmhsemv v -hjmakl76oxkc 5j 18p398oksbte 6m90lbmhsemu \
@18,4 16e2mxaurxxh 6pq322spsrlh 1 1 22u4m7mcdm3d 4yj89z3c8822 1 1 2c5vecigo6lp 4bcujvgu1gsb 1 0 78evw3e3gco3bx @9s,1 1khuyqod7imq 1 7fm1z698yi5o 1 \
1emf97le1fm3 2 151r9gjz4btnq 1n lqd8iogibo6g n o94y4w3lywfe 25 e4uu3qgl738o n 430gcm1pwmna 7 guz7t8o3ft6n 13 3f8wamszccb1 9 6m8zlrq0vk1z v -hjmahlyt9h33 \
5j 18p3wa6v1zur 6m8zlrq0vk1x @18,4 16b9f4uuy609 6pu7pov489nw 1 1 22t35gvws0h9 4ylpfiav4zly 1 1 2c5cl2oaq77n 4be76xinzd6i 1 0 jfqfvkw3fs2ml3 @3o,1 \
1ki15vnteviu 1 7fm0o2bqqbsj 1 1em8c5rxi55t 2 151wvfh5qoees 1n lqdsqsesp7cg n o9bjultwa8z2 25 e4vebuevkmeo n 430ai9fydujm 8 gv2eusduag57 13 3f88xtandox0 9 \
6m8ymcsc69mi x -hjmahlvr8859 5n 18p4j8gz8ure 6m8ymcsc69mg @18,4 168g1g2rruve 6pyccv4cromb 1 1 22s1ofywgxih 4yo6ksnnpjnt 1 1 2c4trrh8tyvo 4bfjtvtne963 1 0 \
12xe31petgwh0r9 @qw,1 1ki7cyxojsjt 1 7flzcyluaafh 1 1em1f45uwtma 2 1522hfrkbdoyt 1n lqecywdvc41b n o9i5lfjcdwkb 25 e4vyjydy7j3j n 4304nxaomqkf 8 \
gv5lw77qu0g6 13 3f7ll9mmvr4t 9 6m8xmzm8t81z x -hjmahm6hn0rr 5o 18p565ll0irw 6m8xmzm8t81x @18,4 165mhtrhpovq 6q2gzlklwk80 1 1 22r074urmwh7 4yqnpu5tkojy 1 \
1 2c4ayex8wk04 4bgwgqdttgqw 1 0 4asdukuk84fum45 @7c,1 1kidk0heox46 1 7fly1v3ny9f6 1 1elui2rt85p7 2 15283heopeffj 1n lqex70bv1qhl n o9ordcmm6t2a 25 \
e4wis2bxx5jt n 42zytlmfzzz1 8 gv8sxh8wu18d 13 3f6y8zs50lxa 9 6m8wno72119b x -hjmahm901p6v 5o 18p5t1l4gb11 6m8wno721199 @18,4 162ss8pj6vf1 6q6llw824coh 1 \
1 22pypjiyfc68 4yt4umtgd4n9 1 1 2c3s5108uzrt 4bi93h78sb26 1 0 66jjzo7vhp8cxt @268,1 1kijr0b5wfxw 1 7flwqrt6kles 1 1elnl1lmekw8 2 152dpkeoamb7n 1o \
lqfhf499gd7i n o9vd6da2dx08 26 e4x3069cbs9q n 42zszaf3ccvi 8 gvbzymgjs5rw 13 3f6awzr5fmb9 9 6m8voeix6tm8 x -hjmahm97m4sd 5p 18p6fwfi4nco 6m8voeix6tm6 \
@18,4 15zywnp0epje 6qaq7r2vwenf 1 1 22ox7nywyitg 4yvlz6mnpkb0 1 1 2c39blq6ma5s 4bjlq49xu2f8 1 0 dwjkg6kw5nbxl @1j0,1 1kipy16orbvt 1 7flvfo5bx5uh 1 \
1elgnxjw763q 3 152jbr9yt3rf2 2h lqg1nh7rvyp0 q oa1z3fwman8z 2q e4xn8j7urdr8 q 42zn4x2k3qw0 8 gvf6z7wf1h4c 18 3f5nlckmomky a 6m8up9tf4179 z -hjmaklfz9hcv \
6g 18p72o1tljcf 6m8up9tf4178 @18,4 15x4v1hn62u1 6qeut659pz94 1 1 22nvpi63bly2 4yy33hlj8lx2 1 1 2c2qi5303dxg 4bkycnlyi0av 1 0 cx9edke28uhbe2p @3o,1 \
1kiw4xkodh3r 1 7flu4la7fcqf 1 1el9qwt9hymj 2 152oxwzvhl0dm 1n lqglvl4g7b0e n oa8kynw46j3h 25 e4y7gn4j2q2m n 42zhamsunxbk 8 gvie03geo2b1 13 3f509w68f2er 9 \
6m8tq3ngic0p x -hjmaklh0w1i4 5o 18p7pgludybe 6m8tq3ngic0o @18,4 15uancuqosf3 6qize5fe2823 1 1 22mu723xkmav 4z0k7jq6ktvu 1 1 2c27on2n78ma 4bmaz37cbdbz 1 0 \
38dx27ipxxmzqoj @64,1 1kj2bph49cgv 1 7flstj7tii78 1 1el2tzdtupz5 2 152uk1k9vnv65 1n lqh63fyz513b n oaf6s13zv76f 25 e4yrohz20g5j n 42zbgfm1liwg 8 \
gvll194pcxtt 13 3f4cymjuldlo 9 6m8sqw0yzird x -hjmahm9th1v5 5n 18p8ca3m0gh8 6m8sqw0yzirc @18,4 15rg9kj7etz6 6qn3yoxfe73e 1 1 22lsobrvqfqp 4z31bd0pcqma 1 \
1 2c1ov3p1uqk0 4bnnlf24tdaz 1 0 7psa7bm2yq2uo9 @vs,1 1kj8ijt9hf80 1 7flrighiuktg 1 1ekvwxj2wvdq 2 15306b9c9220m 1o lqhqbodphmdu n oalsqxo143cs 25 \
e4zbwqdsd1g2 n 42z5m4yyj3u3 8 gvos1nk1ouxg 13 3f3pnr9x63e0 8 6m8rruyveuhc x -hjmaj3xvl1a0 5j 18p8yzbw6f29 6m8rruyveuhb @18,4 15olpn9itis5 6qr8isnk6uus 1 \
1 22kr5b5dst4i 4z5iexh76sk5 1 1 2c161iy5yque 4bp07n6dj764 1 0 t1udioo74kk0n @qw,1 1kjepb1tediv 1 7flq7e9f3xl4 1 1ekozxfqpxsa 2 1535sl2876k1e 1o \
lqiajs9en0iz n oasepgsf11p0 25 e4zw4u9hifl7 n 42yzrw3nxnd7 7 gvrz24ma75uu 13 3f32d4a99xkk 9 6m8qsu22j05g w -hjmaj432cyu7 5j 18p9logg9srg 6m8qsu22j05e \
@18,4 15lqzjrr8im1 6qvd2glyx2ai 1 1 22jpm07vqc7r 4z7zi93rpe5t 1 1 2c0n7wtxg3d5 4bqctrk4011p 1 0 3j6nk8hchuw3qh @3o,1 1kjkw0kijam5 1 7flowc906hwc 1 \
1eki2xk92hc5 3 153bew82isv3u 2h lqiurw4j4p9q r oaz0p3ksqwy0 2r e50gcy4m04by r 42ytxnp8sf8k 9 gvv62gv2e75p 19 3f2f2r32ct3g a 6m8ptuw6gbur 12 -hjmaj46v7s62 \
6o 18pa8cfy71z6 6m8ptuw6gbuq @18,4 15iw38rjmqh3 6qzhlosu1ktl 1 1 22io2eytghks 4zaglbwiivw4 1 1 2c04e9ca7ks1 4brpfs7dr07j 1 0 1vm7xxm1s0lgzx @c8,1 \
1kjr2odb9nqs 1 7flnlagaj1fp 1 1ekb5xwohve7 2 153h18qtn4j9m 1o lqjezzyvhpa7 n ob5mptzbyiee 25 e510l1yyd4cf n 42yo3frr721b 8 gvyd2oar8gkc 13 3f1rsno3oc2p 9 \
6m8ouxh3nddq w -hjmaj46xugpc 5o 18pauzagacwt 6m8ouxh3nddp @18,4 15g10oy3f51w 6r3m4h8c12bv 1 1 22hmijdmvkgq 4zcxo5vj9k94 1 1 2bzlkkh65yin 4bt21p48b93h 1 0 \
xuls4m2fuqsxt @3o,1 1kjx9ag4vf6e 1 7flma8vauoqf 1 1ek48yh4rr0n 2 153mnmmezbiy0 1o lqjz83s4njrv n obc8rnwzz0fx 26 e51kt5s7iyu3 n 42yi98baajer 8 \
gw1k2qxvlojb 13 3f14iu13b8d5 9 6m8nw1spavkz x -hjmaj3zrd6fu 5o 18pbhl01pk4a 6m8nw1spavkx @18,4 15d5rv069esd 6r7qmtwnc35v 1 1 22gkydfruqq6 4zfeqr0xjnr6 1 \
1 2bz2qu8j7ysc 4bueniap7vbd 1 0 1o42y6v4c5kx35 @2g,1 1kk3futr051m 1 7flkz7hvffl1 1 1ejxbz8rocap 2 153sa1vjl83re 1n lqkjg7mqxial n obiuum79zi3u 26 \
e52519mtsxct n 42ycf1b4j0t9 8 gw4r2ooeenb7 13 3f0h9a6oikkq 8 6m8mx7vttjn1 x -hjmaj4ei3fny 5j 18pc45k6sudc 6m8mx7vttjn0 @18,4 15aacpm3uhid 6rbv4qtyf459 1 \
1 22fjdx4o80p0 4zhvt3cszcxv 1 1 2byjx2mbaakb 4bvr97qtzxmq 1 0 f53ydeyfmrn3v @zg,1 1kk9mc37hfow 1 7fljo6ms2n1d 1 1ejqf1smci8j 2 153xwh7u7dwiq 1o \
lql3o6vxxdjq n obpgx6b16168 25 e52p98w0ssly n 42y6kw3f2svo 8 gw7y2p5fxfk5 13 3eztzyl2b5fp 9 6m8lye3cz07n x -hjmahmjv9zjs 5n 18pcqq16pxeb 6m8lye3cz07l \
@18,4 157er7froziu 6rfzm80fqike 1 1 22eht6frs92w 4zkcv6v96sde 1 1 2by139mg9llf 4bx3utgo6hz2 1 0 fbnedtdmx1qzsl @zg,1 1kkfsvt2qgia 1 7flid53mocr2 1 \
1ejjhzw9j7kf 2 1543j1puar5w4 1n lqlnwjs1bv4z n obw35awknzix 25 e539hls47a77 n 42y0qnepmg4d 8 gwb51yajmbny 13 3ez6r1aybcew 9 6m8kzqvsml5c w -hjmakmd5ylv7 \
5o 18pdd68drp4u 6m8kzqvsml5b @18,4 154izb4kxi1j 6rk439g9qk6z 1 1 22dg85cib4vb 4zmtx1kds0n0 1 1 2bxi9f8w2ie5 4byggbg9alft 1 0 6kqaahsqwy41utd @y8,1 \
1kklz9mt6259 1 7flh24nyfand 1 1ejcl2w24vgz 2 15495jrzgogpz 1o lqm84izcg0o3 n oc2pa29znb01 25 e53tpkzfbfqb n 42xuwj4y0ml0 7 gwec1p6131py 13 3eyji985p4mp 9 \
6m8k10kmlzvh v -hjmaj48hbsym 5j 18pdzoflzode 6m8k10kmlzvg @18,4 151n0zbi2qwm 6ro8jv5mvf9k 1 1 22cemtubj77v 4zpayngad2cr 1 1 2bwzfjhklm8j 4bzt1ppmv8ac 1 0 \
1xcxyziaof893b @4w,1 1kks5lr0vq48 1 7flfr4fxcvaj 1 1ej5o63hl0z3 2 154es37byxdob 1n lqmsci6orycu n oc9bfxm9hxf3 25 e54dxk6rndf2 n 42xp2fbuy0hx 8 \
gwhj1b72bqvk 13 3exw9qwvrsu2 8 6m8j2c0fr81h x -hjmahmarywqx 5i 18pem5hqsq94 6m8j2c0fr81f @18,4 14yqw6n0tlfr 6rsd014pl6i1 1 1 22bd17wn5tce 4zrs00j2jw5r 1 \
1 2bwglmcfrh65 4c15n08ufdxx 1 0 uruw2rdq5uxz7r @n8,1 1kkybyxrt4d5 1 7fleg3udz6pq 1 1eiyr6eizucw 2 154keqj2x45u4 1o lqnckqhph7y1 n ocfxpw5m6g1f 25 \
e54y5shscn09 n 42xj89cwebxi 7 gwkq0ddq018q 13 3ex91le0ik97 9 6m8i3sf6sjfl w -hjmaj4baaoe7 5j 18pf8jbn2qnt 6m8i3sf6sjfj @18,4 14vukvp5sydr 6rwhfrdobt3g 1 \
1 22abfbiwv6f3 4zu914styeq9 1 1 2bvxrntfglzz 4c2i871xi0zu 1 0 1063jxpowdpobb @8k,1 1kl4i90y9acf 1 7fld53r2weps 1 1eiru8h97u53 2 154q1dygosj8l 1n \
lqnwsu8to206 n ocmjzh2m7ijq 25 e55idw8wjh2e n 42xde55xrf2p 7 gwnwzi8avg7r 13 3ewlto3o1n2p 9 6m8h58yso586 v -hjmaj4ljqx2h 5j 18pfux23utor 6m8h58yso585 \
@18,4 14sy313gdisf 6s0lv1wpj6q6 1 1 2299t4okabgt 4zwq209o6gr9 1 1 2bvexnwhliac 4c3uta4xm37i 1 0 2b7c8krg93rser @3o,1 1klaog025j1s 1 7flbu46464ya 1 \
1eikxccad0xl 2 154vo1gypyiji 1o lqoh0te87cpv n oct68nrsr6uj 26 e562lveb2rs3 n 42x7k2rhgp9y 7 gwr3yptml1v8 13 3evylz15hcod 8 6m8g6pmmp5sx v -hjmahmksef29 \
5e 18pghapjufcx 6m8g6pmmp5sw @18,4 14q1eleyddr9 6s4q9wpzn3jz 1 1 22886nd11390 4zz72mxotuz8 1 1 2buw3mlk2md0 4c57e9hwahhx 1 0 24gu9kwcl0tqv4l @64,1 \
1klguo1s15nu 1 7flaj47mpfnj 1 1eie0dau7xdu 2 1551asw1dwxnh 1o lqp191nlaxqm n oczslxupbxqr 26 e56mu3no6csu n 42x1py737imr 7 gwuaxdkieut4 13 3evbemqge5k4 9",
  "6m8f8b9d1wcd v -hjmaj4kvrpx6 5k 18ph3l4sj1df 6m8f8b9d1wcc @18,4 14n4jj87vgwn 6s8uobtp3885 1 1 2276jvjqo664 501o30szic5d 1 1 2bud9jwksdas 4c6jz54v23yn 1 \
0 1u0dpp23xh22j1 @8k,1 1kln0szuell5 1 7fl984renfn8 2 1ei73g19kuu5 2 1556xkelug2wm 1o lqplh5chr6n5 r od6eyu5q072x 2b e57727ckmlpd r 42wvvveu6xn8 9 \
gwxhw4045uc7 19 3euo7innsq3c a 6m8e9x0ppl6x 12 -hjmaj4ozhaj7 6d 18phpvgrc3h5 6m8e9x0ppl6v @18,4 14k7ht3ayvhz 6scz2b80b5v9 1 1 2264wt84r25f 504535vntl2a 1 \
1 2btuffthn4xu 4c7wjx1vftut 1 0 4tq4kvz676t4gl @fw,1 1klt6uue983g 1 7fl7x5tf66n0 1 1ei06kjgpx9b 2 155ckc0qkpovt 1o lqq5p4h7yuhe n odd1bcs43oxk 26 \
e57ra6hau9jm n 42wq1uen1jfs 8 gx0oux3t0emi 13 3eu10msry94x 9 6m8dbiwspx28 w -hjmahn15wzdj 5o 18pic5pdnbuc 6m8dbiwspx27 @18,4 14ha9djri01y 6sh3fux3qe3p 1 1 \
22539gdms2ja 506m325td8jt 1 1 2btblac8j9ve 4c994l8yyhlt 1 0 23qofy40j5meja9 @3o,1 1klzcxr0prst 1 7fl6m6i17x9o 1 1eht9m5s50n3 3 155i77j1x1yab 2h \
lqqpxco6cx9v q odjnryb44n4m 2r e58bieo98cc3 q 42wk7r90e4kr 9 gx3vt6gb5g9q 17 3etdu3ogbmpu a 6m8cd9r0tjcu 11 -hjmaj4sz656m 6l 18piycqaic05 6m8cd9r0tjct \
@18,4 14ecu74mtkde 6sl7syx5sb1b 1 1 2241lszo8bz9 50932pnjqvgv 1 1 2bssr3grd3fp 4calp5q74wt2 1 0 20vrffbyal4sp1 @3o,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .ordinaryEdge ((StaircaseData.B12K6.ordinaryEdge.cells.drop 0).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block000
