module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block001
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6939, String.intercalate " " [
  "g 5v 5k kx m8 2v 5k 57 4g @8,2 1h 2s t 1 1 gjdgxs 1 133518z 89oqgw 1 1 5yc1s 6 gpafm5 @9,2 @6,2 1 30o9ev @6,1 6 @6,2 4 4l7r 2dqf4 1 7oz3h 44ud8g 1 \
4mq1b @o,2 6mzwv 3b2ozk 1 xpb85 @o,2 c4tl 5yc1s 7 5s7b 7fx28 4 1vl29n @f,2 1vwkr1 0 4 @10,3 1 0 @3,6 a 1 gjdgxr 1 6bdcdm 0 1 3eo1ip 5ighn9 1 @9,2 16 \
2nv4ee 0 1 4mi46g @9,4 14 gjdgxn gjdgxq 1 3 0 1alg8r 7fx28 -1p9kdx @1a,1 2qpl35 @1l,1 217jx ntc74 4usx8p @4,1 4bvlap 0 -2dn95 0 o 9 @c,1 5ylofyk i \
-1hnk5sqop 1u8gvlby8 r 3sdpfosf0dv1 ona5g5dujzsw 19 dtxud260p7fvqc4tadchzvsdgxd 5zz79mx3jxhgqydc3h61wdx1npwhs j 6onof2ooyefnbt 1ajg86hqc5jxps s \
aquhvj32362jkt8c9 1qcf4o9zs11602t34 1a -2mkt49xa59u73t0hkohlj4x75xyhn76ewh 47r9a3lsxbxb0i8ebrrsy6wvykm4rbsnu8 t 2h9sxppnu18vrdsf5oagbl4az \
4uhdu20nokpwzre3hzi9e3280 12 -jm74x3b9iwegl9obs0e ghgduy7yatwy4n526a9 1b 7j8872a7gw8js6316r43c9ulrpfkme3egub6fqkj \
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
1rrif8ejtnotjg3xyevzv7vtj9vpamx6ngawnuixp21v1n2qk33lv7wp2iz40migjtgyovhb601vv7h5u1280uq3g1xr76mhwppf43or0fqsc3dqofgem8 5v 5k 0 1 -8onz89 @m,1 -epn27 \
22f6m8 -nkl9 0 @4,1 @4x,1 57 4g 0 1 -7n8gfd @c,1 -1gqkc9 @37,1 20oq7j 0 o1dih @6,1 ycp uv4 c5i9 dpts 0 1 qzd jr4 @8,2 emmlj @g,1 -42664b @5h,1 -g4quc9 \
@4,1 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts ighi4ajg1av6ph hb48e5ne18ccow 1izrb9ovcd1r0bx \
3j2yaab8l7r1lua 6vxj9 5yc1s @71,4 kx m8 @4,2 2v 0 5v 0 @c,2 1h 2s 3o 1 h @6e,2 1qu68v7 0 @75,4 1 @23,1 @7n,3 2 3 0 2 rshod 117lb4 @f,4 c04yn @f,1 5 1 \
@6w,2 2t @7w,3 @85,3 @o,2 p1jah 0 1 7fxg3 @7n,2 94dy7 @f,2 th2sf 0 1 prb3p 0 1 6od 4abk 7 24een @f,1 4 1ojm5z @r,2 uag0h @3h,1 3 @95,3 @7w,b 4 @f,4 @1f,3 \
@92,2 1 1njchs 1 h @9,2 15mxfv @9,2 5yeviv @6,2 3 @2c,2 9 @l,3 @i,2 3 @6,3 @20,2 3 @10,2 3 0 @13,5 @1i,6 @1f,3 @1r,7 @3,10 d 1 gjdgxw @9,5 89oqgy 1 3 \
@9,2 5 0 1 b 0 1 8 44ud8h 1 5x @c,2 eirmh eirms 1 2f @6,2 7 @c,2 7 @r,2 9 @9,2 3 @6,2 5 @16,3 @f,2 @13,3 @33,4 @f,2 @1u,7 @1r,6 @3,1a 7 @60,f e7xnv @8f,2 \
1c5sr1 @5r,3 @60,24 z1ikr3 @1k,1 -1ieyzv 0 988pb @23,1 1fdhuv @1h,1 467qhb 0 yh59x @2u,1 -l7z tro8w q 9 988pb eotod8 i -25fkj3mbb 2iociuy9s r 5m7yiamhcef \
ud81npo0tts 10 1vyp9r xqoxuciox534 19 alo2dat8zgz0anb0gt96x84m9vhn 3nesjpbcnxuxj0viu4gie8endvo4jk j wsgv2og27ni2h 5szaz3s7p83wg s 1ghqixllum5lov37f \
9pxp4gky73l9a7y8 11 1k7tt2l33wr fjwbec4pwyjm1ybk 1a -4zd7xu0qntb55mguyyuq7s1du44l28e1ad 8ev053oi8xlgazrckz4n75ywtwpsvwlrsw t b0x8h8qhqi5xjuwzvxtzjuw \
pmmzpam354i3tgt7gw1yloh 12 -dwqm1dvxoe0odj5ehq0csl2v e8kru1w9qui24dc85dt381lg 1b vgdbbz6nteq0htz7kc47kf9nh7xigvqmxxkc3witn \
32wlvhie99dfmdb2v0avnbnxb4xrtppom1v45hmxcg 1k -iiq24lwe3kj6tnbnqgao 24izfmbtfjbzpi6a27gqh 13 -21yz1t2uipfqcvdl1xiv2e4t5r04f1vd75yqh \
1m6k82rwsijuqzfrb4bs34tr1kpo7p0y26sjs 1c 46chyh43dhxblw6u8ec40aatxdac7qu8jni7g5ccj4j4efsaskwe5 e5uiyho9yv2xm1zutlqmt798f6fndqqr6u40dpfrg05d3hbxv2zxt 1l \
20pueg7blwjzyhojjzgh43vpu5y1y5870kqo 79tj0chlkbhcdfgww1h0e3pvp37iymm99ukh 23 -3ahqvln0hgfkj9oi7hr2ljb39cur05to6io0 0 1d \
2uf26balp0klwpylcjkbtod521357a5qoj1zaeuae6mpdxqhteg9xbz5iv3cy4k973 5bipbtpqc0fk2l5bq5e1j134fmrm349n52hebpb6ocrazpxdgre0lyyvuv6m5hhy88 1m \
-2oo74y9qrui26rsjav6zzjogkr1d8sfumrz6od43nmsnizx4 cakqtyj0glnvovrkqsslk4rd8lieigv222ial94jmpz7afxd 24 -5ke38sp15h956ajda4xynclbuoj1s7wlkjxt6vys0wko9vg0 0 \
1n 2cxwlal3dxhvj1hjw8raqnbs3w676aqa8n01x41u0jihqf90ygiza0mlxxasal9wxhjoufu9i8oq7ie7jalosi258pb2hbrshs \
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
ob9bfr0k0o2lkcwlo77d2wp6umf36dhu9p4l6hmjqdni8h01oykzrg29ii4efw6gnn58tcefrd1d0uzzpgjkmki43mzwd7n1psaqdl6tdfj8rjle8fq77tcs074 kx m8 0 1 -j8r6zr @31,1 \
-gaqvb @5k,1 -21iyqr @4,2 @33,1 @ge,4 -254h17 @a,1 -5wstn @3h,1 1e2d9 @a,1 wb3p bwo3k @g0,2 @fw,2 0 1 @4,2 @g4,2 @g2,e 4dlvultkadwj7l7 3ugxv59749uqtj4 \
@g2,4 5v @n5,3 1df 18g 97 b4 2p @8,3 kx m8 1 2 2x @7n,4 15kj8d1 @eb,6 @5c,1 3 d5o45 0 2 bq7psp @c,4 6 @et,5 4 ap6vh @7e,2 1atr yakg 1 sv23 @8b,2 bar3d \
@9,2 1o8yf tro8w 1 23b83 @8e,1 b lbcdp @85,2 1h9vv3 @c,1 @ng,c @9k,5 @c,6 @9q,5 7 @f,2 7 @9,2 n 0 1 379 @1c,2 gjbor9 @c,2 1l @o,3 @9,2 @9t,3 @o,3 @9t,1h \
e 1 gjdgxt @c,7 2 0 @1o,4 5 0 1 a 0 @2o,4 2s 0 1 gjdgo7 0 1 6 vc2sb 1 u @x,2 2 2d1x9z 1 8 @6,2 6 0 1 4 @10,5 @3,3 2 @3,8 @c8,z a 1 gjdgxp @1f,4 d 0 1 \
gjdftw 0 1 121 0 1 k 0 1 8 @23,8 @1x,t tc9zvl @5k,1 -2y23ed @5d,1 -1u0hkn 0 pdrg3 @6,1 1hinn1 @6,1 jm3ff @4,1 -1u5g7 @65,1 m 9 @c,1 3fa9fba i -65rpc54n \
80dwd30g r 4r6gn4wfi6kz sbgd8v7dzugw 10 -4g8ig5 1kmwqhqerzoxs j b5w9pdgjh nggk06bfeo s h35gupmnoexj 4d45owlfax8utc 11 -i2afcvudl7rd 8q8bdt6uluhpmo t \
2druizxbctess0s2zz5ay7 25x87ymto86uf4ddxreljs 12 -w1fohsamgpo1lxtpuqe8d 4bugfx9ncgdou8qrvit73k 1k -i5yvvac78c0xf11c0 5teqahkmeyjvjiity7 13 \
1xl6mlt0w32569z6utdm7uq1229a0w2god cdwcg7cprv2attmm2c4tqd6xz5nemy6kaa 1l 1r9y6b4buytwbll0nxtbzk6d1d73mqrk0 8x1osy3e8jhhvjw4d7aoacdn0tzkma7lt 23 \
-30ldjj0bi24uh714pu3f4yp2ypyyot5a8 0 1d -so7p0cay7n7is5i60p4236aazmr8bxa5o47tnotv66p7hk 3q2ypagvw2p8ojkq44mmqq1n1zesrvnokdb7mrqg0ztzi5p 1m \
-bf22rackjd4q7hdl38vtg6simyw9yiwsvevioayyv3p6yi 0 24 8x4rghtofe0unepet3basjfjbtoqdm0k83jf1tuimuwnda 0 1n \
-r5dpllgno9u905b42h503h1rok4cm9aj2nhdwxmsctuabwh3yc qd2nxbxnmuv2vs0l338lbr8a95qlosdbky0lh6wgzicrja19akd 1w \
-2c5wo7tzunojras173vwynzoy4epwk1d313zzwj3e8xhuhp93ka2 6l9nzbzewpprpy059rt5bxt2kafnf73bw8i5daq48vl6vtibbn39 25 \
-sdpqgg6x771fdko3ov3r1ivwntcs1qurjj1h8vhi3q7c4znpclv 2737zrzsywkl8nc1r99prz9ourh7t2d3yqu1sfkpeyj2alu3rvp3 1x \
-5p7xv7jvjnhdv4x7fmc1j23c126uoutv2h5bcjld4cliagicqzyhwk5nq8kjk 5ul5low0aukasyb7zvwg8kwue9vff8di691bumnq86qan7h66cz2uayl1n68j 26 \
6pv0llqe2lhx9fq4x6f1kzznc5n05g6n452x1mcnqzkfpqs8ff1utnnt8zzeo 0 27 -30hwn9wfmfzv7lw0sj4dessxoo0dedcd4sdmbxjle0pvvkxaqrn0o8b31mdqmxo6wwnku \
4gy5pngpectj1ou2s8zs74ypsm8amyzviil9j3ij8gocgbrxsk1xlyak4ni466lxbpmh1 1pn4pnn @21,1 3ssw1gv3 mnkalhrie9z4 @15,1 daxr7z2w9gnwfvbfuo @11,1 \
163kski4jy9qbicymuv3ojq8roporlt534 @x,1 m5q4geahhkebpr2ryjwdn2lchx68okz87dh6w8van5devi8 @n,1 1plh5pnl80f0s0fi41wtm7ekuehzoer74krm3w4mxl4j8xvt6tgcg \
hjrgt2o0wjoweuxnznpcpqqj6tma9p4iir3zjvz6ok6vxmfij2x8iwvr4xipl 1424gk5cz3s9kg11wvp4y4z28v4nawmnp4px95jpazc0kah1p3kvbz629ipj7y8 @f,1 \
b3zili50emqm8qrpdeqa6sqh21gjrn8gdzo38n2zspt47sxyzefeo44tbf9patvcg49xqu0w0 ffdp4aodhzb8p2rvq0d6oel0x8iyv8kmspfglx4uie3svmlqgpvhz3i0rov67jktq8a0pij5jss5 \
xytaub3p7ofe0aatvs22t5zy78orxfiu596vjgrfv7913mlc18vmnbrqyd7272utduyv2tmd0k73q1og @bv,2 0 1 -fke95d @m,1 -1 0 1esjjn 0 -1 @s1,3 0 1 -jmarx ntc74 1gqkcb \
@e,1 1ipzg9 @31,1 ir0op @9c,1 1vu09 1ivb4 2cjd 3fgg 0 @tj,3 @dp,2 wwwej @e,1 -i6ynqr @i,1 -f5cwwd 0 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 \
5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 7cdnpwfbh3ttdgwjp @4,1 2xq8qshidcmjnqsxx @7,1 m1ce71 @g,1 @d7,4 @dh,4 1 2 @a,4 2v \
5k 21 @ah,4 2w0yq7 @t4,5 @ab,2 3 p2yrv 0 2 sauul @c,4 7 1 0 4 bqsah @az,2 cfiz9 0 1 1hgbn @be,2 d2cgf @9,2 70osz @6,2 70oph 0 7 11tip 0 4 1ii5nh @c,2 \
1ifiy5 @10x,d 8 1 gjdgxo @9,5 89oqgu 1 1 5ighn8 1 1 2r88tm 1 7 @6,2 3f15o5 @c,2 38fpub @6,2 9 @85,5 5 @u,3 @o,3 @u,3 0 1 @16,7 @3,d p @9,7 @x,3 44ud8f 1 \
3 @16,2 a @6,2 5ighm1 @6,2 j @f,2 d @19,3 @26,2 @l,3 @1o,q m 1 gjdgxm 1 2 89oqgt 1 30xdvg 0 1 ahip63 @9,2 @33,6 1 @f,2 @l,3 @x,8 1t8l2kl @5t,1 -1h30zd \
@4v,1 -12upf @hk,1 1ek9ep @6,1 suqen @6,1 15yikx @4,1 -1oilr @5e,1 o 9 -25peu 1w9ldvj i -84w9s1bv aj9at35k r 1n0efec3ryx a2w6fvc3lwg 19 \
1c7qou9w43hsx65owez1708p1kwm5 wof9q5l0i2jevoqsrphp3h0zemujgg j 3gdzfmm3g0pot e6kq9uuleafk s 1skvmlgmc9zyvovf5 59zmrouffk2mgtq8 1a \
-1l0rog93u2u9wv6zqpeumy8eo9u0afebe9l 17zrbg8lr8zwaeo2583at9rn2bj9jdx89og t 80benjlxjjn3ioqqx4da1n u6gkr3f2ibir5hzj1zqsds 12 -vkq8mn4ofpka00rvls \
14jvacg2trxm6r8z73z 1b dwjtf44t44f7ckkseuv2z7mhyqgyfae8resrp3bt vg3em6iyyyx1l545ki52vwhq1ke9homteuegrkkg 1k -dlqwp1oipnaosml5c0 @6,1 13 \
-ery8f9kvlb192db6yesrmejq5ossk3r4 zzrdd20f00zqn3cj7f3ju7bgdbp79fw1 1c 5yrza8y2ridbbn5rum4dw47wwmsp8zd0cgxmn1x1r479ez9047 \
bjfwh1ish469hay61otqbovs86g1udf9yoitn76ttj148100eg 1l 3nq1578wii38hfoo063fjmrx3qpkdmo0 @6,1 23 -o4gr14elr0hawqqtmh5serp6jlkpw64g 0 1d \
oi4lic2z5q8qyzrus9jccs7m13qgtbgrmf0hm6efd5i3prg76ypix8wfp4z 2wbxy4e6azvxu0kg4s4igtfjcxi1jz3jx0ef31fskmyluy9421bee6qwkv9c 1m \
-5jrrhbucohs0nrjkg6hcn340m835sluzgaio0 mf8e1239a7srjicopvhj7ozikht73fa1owq5j 24 -hus3fm77l9hvsv0788kv9m7dmg1ikpabobh8g \
1v9p6369runeamj225mgln2yjphfla9u52q6gl 1n 4zd3ofim8t2r758vq5wmjz85scfaerg4gt3sc31qggid5i5l1pyo8l0mphru4e6u4xxoce5a7yl8yxjs3z72pw00 \
hjnez6mwq89drajmqmdych9wvp59jxbulwobprkip4y71kvfai0s842af7ntzgeigpnlts9jnjp7ylvu24zymk5p 1w \
-bbteqz94vi0fpldecael477q1rqxh943vjsc3dt4wm8e6k367puaqtzetuzf3msnlf9y3asjne73ks0wgq5hfy80 0 25 \
-433nfqg6u7b1l1ud3apbtkacildt2qdpqqbpmwtye8c5hhkk9yfskiy0twxui4timwn1ug9ntzn6qsv4ojiq68 0 1x \
-3kee60dwl4zu8ji3y0uwxfd45vm7c8r3fzm5cop21uhy2on249focb11757vqhrrtbm4q5j7db4x0f0b4uoosdbgdj48jc7z \
3mjuk3og6c2quqdzqkbmmpkxh9ypgmw415c23gnf4ppquiagln421uzlm43p1d1z5gsy574gbi4zgvwwe24sc5uh0qoqp97i 26 \
2pohgm26afif45ezmjcqgxtr5g2kwfnc74uvpcn2nxyw9660fui46cdao3ztxore70rlsmqubh6gjwizls31h6mg7773hrk \
2f18degas81twhlbtpjr351ybin4z39eork1eb3m3555wc6z2fepd8nqeqqgowpbfn7argqyvo3bn99xldf6w3wbchshsu5 27 \
-5nzugcym7lzqmz83fgubl5subj2fa78yukx8coywulpp1uysz7fvu4frqyri4f7wffnsf3zoejd0z3pmutbslxlsmgvzoygnd097u0 \
8e4a5ngx6tte0ealhf9ccsf6ux3jttawhrsdpe9dlitxnysz5v2sgr6ogius38lgs1lbd6igp3tvcu9pwhlnybq955panrbypm84gz @1y,1 @25,1 19y9kbrybq5 7u910cdet18g @18,1 \
91rrja5nn9oefbin3ls @11,1 966czklmt9v49p4na28zcgh7f180ajlz4 @r,1 gj9i8ejsyc215d41uc5usmjoc2fnl9ygjgi5ts @q,1 \
7640ul7a1zkfggjsflp2ugkt3klnubjrdfxvz2oq1qrnvestf8yeziqhxkxxvxdsayhvwmp6elr33wcvuij82kyyo \
1t9xa1u8361dfd6zva5tbcsgqmzcqbg20ko11qbpkcuvf958atk10xhst21uioizkqeh2lk85r2hqfyg712e62x8idcdcmlr \
5jyh4s36uexxee0wm1s22h5kz8nk0ppdob71qb04zwg9i4g87wvoyhp4y8cr0sprm635dno2420qpskhwhxlkv8exyqpcfply4g @f,1 \
knwfp34vp1hoezyu4fdpkuui2a9tz62xykdmg8rt734dyyl9wws7zbjdf7h2yw1x3ej7gjt1wet7s6c2su9gbf4jyhry79hote2hvod6o0 \
seb0fgg3dhyjclum0wpjxztx7gterfg8mauws0jpkaau5mmra4gx1ht2r6e5hmqeftdefy04qfgb5qgvw40p8y0psartzj6tpj86zffbnadjt \
1rrcw4dltzl43jltnyf35lq83gssc3eu2cknq34fc4fvt60rsdh9wo7bcwfvhx0c7t58aokircgd7d4v0r3itqcz4aay7c3u8b32v5x0pgx8o94xkw @az,6 -1gqkcb 0 1810l3 0 -d6n33 @2z,1 \
@az,6 @98,2 1fc7yz @a,1 w86jd @37,1 @az,a 1e0k1f @g,1 @az,1 0 @az,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg 1mj5w3yxdstvt04x \
30mq4ef7r839oku8 2t8qw5ad3ng5oha1 2ewkwbjdekvey29s 9k3gry4x423jqh5 @7,1 1bzuw7 @a0,1 @ap,4 97 b4 @1o,2 1 2 @8,2 @c,2 2v 5k 1d 2 cgjmhn @o1,5 6cy385 \
@1bw,4 1 2jirz @55,1 @1bq,4 2x9wf @ah,2 8a8d5 0 1 1y3in @n1,2 24zph @mg,2 acvfn @o,2 56fr9 @9,1 7 4q0kh @10,1 4 2dyinr 0 1 2dyfv1 @at,d 6 @iv,3 2 0 1 10 \
0 1 gjdgwc 0 @ks,4 @ig,8 18 1 gjdgxn @9,4 @j1,4 3b2ozj 1 gjdgvc @c,2 1f 0 @88,7 @jd,b v @1o,6 7 0 1 2hs7bg 0 1 e1l9ll 0 @kg,4 @95,4 @3,7 4n4zmj @3k,1 \
-gk37d 0 qmfx @rp,1 1hezef @38,1 15lmf5 0 yoyk7 0 -1tz59 0 o 9 1h8vu cstqe7 i -2py29snt 6bkgl8cg r bytv57vt61z l64dvo80kcg 19 \
4up0dmesirir0k2bl8pxptdlh8r7z3 193t07s6gvir6xka6ilow4ty1zciot8g j 187wxh8vpgrtx 4zlzy547pmgw s dtp1aasmmeyf05df 1uu1zrk1hvh3l5vk 1a \
-12v7teo0nl5gzlgnrzc9z0rxchrkuojxgmir zllwb0qvd1o8cdznq0z56te36xltkmzsc8w t 58o0lobila37b134qrofv 118n3y17nhdug3cj289zm8 12 -ct8aqq9ymyhby0p2bk \
yqz9tkvz70mlrmkszp 1b 1xqkgpaclq4crwgj8hpkopjlytygkgvkgk0dcxzqcl 6vybjsldzy7e2lrhh9p7wg7i523tfyribm6zmrpz2g 1k -cr8nxhjspd2vjxw8hs @6,1 13 \
-xu79nwr4px9rr8meekvfvs1fpl316heyo0 12vp9zlevj70ufv9sjrvu3i06hyye2nyqup 1c 2gecpebt7qq7lkodzi99hh91bpa0iiewt454ktbc7n67mh7fi4iro0 \
4542cw23ez6rdt624lb9bbd19ftp7lodtsv5fgrterd431tibjpdlh 1l 6u8drphy9kizpw2qcp2xmlo3w0ckvee60w @6,1 23 -qggn460obsmv5zxvhn2cyimtl5mx4qakg0 0 1d \
579s6q55ke1tsyljd7i12rityvj2fxbpch45nnfn5ixh29x8p2e2i2njdcfqkd iiv9j5nz7gcew9z1i153q86dijsh1smud21b31py8sbt6ii2099m83wmvzvsfs 1m \
-b0ivcaykhnk9adq7lm2y1t6r106msmzfcpzmm0w 1iimhqhu840gradb2v0zba1azyj71sa2hcrdqyh3 24 -10bzz0s2og1xzed3ea6f0p35di546ew1o27sw00 \
2lghzjpftc0sq7ho4wm93wmt52mmdch9ebl852j 1n 80pxu7ly2ffa9w510czl2w32qlxic9b1s6ur6v3kpfqmr8nyw94rmr5jf7w9v0tzrp9dta6zt9vuw3oi19u1vx1i3ym8 \
m13qtmo7bak10si0klq9m57z31h2h00eeiq6sduyhhzdyo2sn6b6as0rgng72z2twjdt6f327810mdxw26k194gwmy9f 1w \
-fie0slnmeu9wq0iph0t5zntcxu0l0kcf1xblzwcgv0aoqc380jp3buf3d01dabxi00oxeuafzvkaf6i0v4r45vg6lh4w 0 25 \
-475hfm0iy0l22qruoa91253mc0sqof8wn1kaylnxyb7dzuu4wugd29dsfq0jnzrs66y0qocqk739qzpnak612y7rb4 0 1x \
-1yjl1e5xo1hm5ipb3wip7q8kmypc89qgacx67fniq9hoyv9rb2xuffcf3y3bk700w3vfh94xkw5156b9r4w7lmtoixi1w4snkwytb",
  "26a5xiqmppicdqvp7bz9nclowlcqsbda44skd9r5tni8oyyw43s0sos095hw6ae8l19013ir5orewik7dt6g5y5duta3isbyjs3su 26 \
130zrj5ebxrdthyrufifcq6172obtquylbhra7pluepb6k4i4l9j1rvdw19eyc3v7r4j6tdwjenzvaocge8dneq7eo2haze3iepz4 \
1352yrdbcur66vfulnzmtoaugaode5on22ea6mvkwtr4chhg21w0ece04kqy3574aimi0jrdkudpg9a3owl82z2oxen1re5z9w1wf 27 \
-1eqezsqy3einusva0jeb6yci6n7muyhhximf5zd7fxfvhjics2iv7uwh5qnoum6ciuaxoco042yzd2nzy7lc9sr7jgnlmybnj1971kgnj5ds \
2ce43zyrsqoc4a7v987xifn59n3d8y79wccea6v9p4b1asgfkws2f03iw6d0gznxpz0c6rpra23as6mttu4kb11299qqhkojg9u31mgrj6e7 @1y,1 @5n,1 51utnbhbep qgnhcla0pfk @18,1 \
53cz3jy3ewx32sv2dj4 @11,1 jeljwh8a0vr0sga7tkkhq4t5gcr7bjeevb4 @u,1 hv0iisg18gkbio0crihztnt3e3oa43g0rehpb4sg @q,1 \
bzsserzk5og1ybk9a6ovl80rume4rbpln6h8uqrmrzqed734ffg6mv7srqmcrhiedfejeuunyawlfbf3kdkpja2sfpaf4 \
d1ozl4fsa922aha77zvlw3m5fk4gpw7oosre7miyxx1g5ttcomo4s4o1iwzd1qdfi7i06l4iy4khf3d8av2ozowb4vol4pzraomt \
1cth548hsh01t90ec10yfp62yqqo2ynhlubqbtfpu571pbshj81zbfbvdi4z0zcun0bkquvjxq2ropud7a02tyu57510st1es01lo24g @f,1 \
6715rxecr3mxnjwjgm7suqi6kmj0uiuxfg7ntj28fgkbby8cekifpmo8w2zw5jy08szhu8byyu1g6ikis5tuywwj8w66os2ltkg6urc4tettwf40 \
1wtdgaax2rozkilefx6yvmrir9wudt282mz2lbb0qmt8929qivaeyu14f0lqmne1g2olawub0mh6q1rmo3zbfp3qgrdotjew4c4kgah92037zwimt0d \
4gaji7bnya96tzglywn31lr74wo8whpxoz5s3vq4mm82q0fshxnasnknkoxs19rf9ljfjgox98xht302a3yrslacpkkcpxxtv8ocwhpry6km8dc12kw5e9s 97 b4 0 1 -9nx6mx @m,1 -gdd15 \
@68,1 -azy3p @6g,1 @4,1 @6,1 @xr,4 -95isd1 @6l,2 0 -1dbnsd @3b,1 @8z,2 @8x,2 @91,2 0 1 @8x,2 @91,2 @8z,e 7txsiz8az91li9 5wi9j4fuqooni8 @8z,4 @8p,4 5v 5k \
7v 8w 2p 5k @93,2 @xf,4 32 @jy,4 c8afij @8w,5 @jy,3 96xb3 @9,1 2 dnc7an @xf,b 26qvd @x9,2 p1rwj @9,2 6ft99 0 1 adnkx @x,2 3mo8h @c,2 1tc43 @xf,2 2mayzd \
@f,2 iuumt @1d8,2 @95,d @1kv,2 @c,6 @82,4 @1ks,2 @6,3 d @i,2 18 0 1 41i65j 0 1 1dzh6k 1u5hvr 1 2 m1tyl 1 j @f,2 a @u,3 @r,2 4 @16,3 @6,2 @16,4 @9,2 \
@uo,15 f 1 gjdgxv @2o,a @3,3 4 @ah,5 e 0 1 12 0 1 7w 0 1 gjdgjj 0 1 28 0 1 q 0 @vl,4 8 0 @xi,1l @3,3 8 @d2,6 5 0 1 h 0 1 9oj21c 0 1 6uueu2 @2f,5 9 @i,5 \
@26,12 4knifn @82,1 -2l6677 @7y,1 -13n4gl @89,1 6p5c5 @6,1 138og9 @6,1 s1nvj 0 -7cm9r 0 m 9 @c,1 137j2gh i -wpuck76h 1cemnh83k r pp6fj6ngu7j 2920jgdjkg1s \
10 -1ird87 i0g4bn0cjke8 j 1tz72ceb7 3qhc07a0qo s -ihe4zh1q0c2z 1e1i40mu08c2yo 11 -5mvqw061r6d5 2s30819o0go5xc t ef3sjeek1h6f37dowhxq1 \
eavkgo3zu2xaqkqb698r4 12 -3qomh7jo0wn307t24v3wb slr4xc7zo5ulh5gmcihi8 1k -1lrfak3qhy0p6zpxc j7u3yc3il0p322sa5 13 7h1xdps7obyzoylxgwhckzabtgu8g6ms1 \
1yo5lk6ainwoncxnrprtu4ozsgh4pskirm 1l bssf3uem2nl09yglmpbrd0hvxrdwcsn4 1evsieixhrakmktzu19yfxmbdaf7prrqh 23 -h028exvxzehusepgusk4ccxdt7gaul1c 0 1d \
-1nggzf5udplcqz5g50j08vujpv3f2g4n2kqycz7c6bxg074 7ei63ofxfx0jtordm2uoyi9be3v2inuzj7319cy9zw3nor9 1m -k7fnsfv3p6ucd7wnngkgob6mxc6iqnod4ussku0ndc3aag 0 24 \
mexowxdjf19trkldvwuojtnihxojga9ds0o4y815jyee8 cov5bg6qh00xzgqd1ulrcvattbrjqum9hhacg1mrf8qubl 1n -9tlj8fsffa3hpleajb40d6kbb0cvaqgcwkasfxkqrtdi76224e8 \
bive2ynqqljv63qo13rz9pjsipfjwizvi1raur6j24w0xptwolj7 1w -49o9nctal92uldo2b0qn62aghiptc1k1yndmf1xbkid1107c95yi 0 25 \
-4a74zg7477gcyftgsiazsjrqzv7odq1g9jweeb4zovgij7rx6n3x 0 1x -10ox4f3ya1br6zhkgytxaq25e47qijvsrknxt7okjktgnjoo5tbehpz5t0zkxk9 \
1368zcqktcabfyzxnf0iq41b86875shf475bzjtwdzgm0toz04mx8ij6hzwmvmt 26 17lx3b27l3kuhao9wzjx3w4eorlr9c5q059arrkida66m48oym3gyy8a6g6lf90 0 27 \
-22ehpaxsc03n95o1ro68gviv79i8k73hpjxg92bin3l9u00sjj38mxucbrzdn4z5si3chi 37j9jq4g8k343g5rfrr7vk9axyqpa7skuxl61zpdto775jf7m3b9a22r611rwykrc4kxnz 1kglp5 \
ntc74 30xha8rx @1m,1 @15,1 124vybk0nm7cpl1slc @11,1 7q66vdd11djo7zj6u0oz0wf3okhzdiqkg @x,1 1k6x48agw6t2bgvtz71u0zv2h9n9fdews0zi6rscrphza8e8 @q,1 \
3efi0t4ygghw54py8isiworonszqvcopj59rxaxavx7gtrp65h8g0 @j,1 2fk03lsi58pfcdddh5k41ufcdubopw59yp1thxxvdcxu5uoyx7fb3320eeibds00 @f,1 \
89mexboyrwgkbc6kex0p5c84lffvl6om1ory3f1fb8jen55j5clg2m5eiyhyptjnevbv8wvta8 b1ouqqtq7tcqhtvszflhs958z0c3ceq3rrne31swa9pc25m3b63cto4637voq5k91cfhppqxj7snf \
ods5aouwrphpz0ws2kip2mnaayl92yslquq5ls5fvsplssdc72cqmfkduitr2iqlxau54raza6b3o1gjk @1az,4 @xu,4 xv113 @xu,3 @n7,4 -ek73nj @c,1 @xu,1 0 23npfb 0 19st15 \
@ec,1 @1b5,2 1psp 270g 0 1 @e0,2 @dy,2 bh867 @bi,1 -3gm8zp 0 -3u993x @g,1 @xu,8 7eriawbn461vorpsx @xu,3 lo84jp @10,1 @dm,4 @dw,4 1 2 @a,4 2v 5k 23 @dn,3 \
1 w541hf 0 @de,4 @e5,2 2 3rolmb @mp,2 @dt,9 9sedf @dk,2 dhudd 0 1 qi5f @my,2 bz4qx @9,2 7p84f @n7,2 7p84t 0 7 3dfgr @n1,2 2t74n3 0 1 2t8daf @n1,d 7 @v0,a \
@xu,5 j @f,2 63qxlj 0 1 3h7ifb @c,2 2 1dm4et 1 2 @w0,3 @o,6 @w6,m r @c,a @x,2 @z0,4 @1f,2 e @1f,2 44ud7b 0 1 1b @c,2 d @l,3 @xu,6 @1r,6 @xu,j l @ps,3 2 0 \
@dk,4 2o99rl 0 1 dv4758 0 @py,4 4 @i,5 @13,e os2esp @5b,1 -1dog59 0 -bynl @5c,1 68rkr @az,1 1897ln @5a,1 fv9tf @a,1 -c531 @1mm,3 -26au 4re6dv i \
-2dzgc6xk1 3lb52b534 r 73hksc0ep9v lnhy6hotbnk 10 -2nzk6x 1c47vyfb55wcg 19 sow4bf6or8rhhtdi6roq3ibc7vls9 n2exeuauabd8k2qmfwkgoyrlqaau1ds j 1c2b268e8jr0v \
3o6dpdqpvg3k s d8lb9j6c28a22lmd tidq9kwzrvyvh1c 11 -5r3fsgk4h63 2qd9rjxpz8yk8wsg 1a -seq4ynv0d52r96hdtujx5hkmw6q7cnb6jr \
nktxderkbws2vpc41bgsezafm9nggnt1kw t i6zi73lgoyazf7b3o5opgb 2j0v3qc181amnzkv4seo3c6 12 -2j8g7ghbtp7uyx6g2zx9iw8t 47pfu7w21e5przarvzcg5ka0 1b \
3dlonv53knu4gfv27vaxu4wt228exknt68ushut1u7 82wpsjtn468748648bbr0eh9tex1etrk51ob5tsukp 1k -45j9l2crwzsm4zzujp4w bboztqk8wzl5i9lro4i9 13 \
-ai5uqbec8d1cekpui2m4m8yyn00wi0lnt27 oj3cwxxgtjm25ft8rvsmqcbs7cs7q0lu7my 1c 11nv5dz9m8lo57lsxemntzi3220cd7la17pz81osjyxt2dbxvf94w0 \
1vqhp3jtfy99y940cmfbi1io6m287hw2k46g3mmju00olg05axu0mp 1l cu10scy4i1qb7heli8zdngc3gz9y97da8 3j5yejaahi36cvni976501rwkn5i3qvda1 23 \
-2hbkgkf9wlv7kfvreoqqh02t9vae962xhc 0 1d y580vzg54e4tccrsm1c9l9xrr5zskqzyhbqilufrz3s7jrj4jiqp2neeghsv0uq2y0 \
4tdix7p6lcxy3x3cqk88dbxtcqupqga59cbiojv2aa5foxz3wywjtjz86s0ov459b51 1m -1h74xzoom16b4qpyl4nbzae4a8wvp2yo2svzkfyyksyr63x8 \
6a19miiih18y09cgr542ze1b3trlvfuqdid65z10ff6hzah1 24 -1pfv10yw1kce9qbp7cl89wn475agmex2kshltn1ivwj42a80 0 1n \
jc67ed697mzoy1pyjticm4qj1u3598u7h1xw39ym906bsd9eq6czha46f37yyvyygoz1lqzjjpx22lm6c7l6ooojhxnsgf1z5lxxc \
1qzc53w9qceswxmm7nvy8k3p29swtm9ta81yfwbz4vxxp1n5p5if16gtb63p88bwpnel3pc02ah3nee7ji7g61tz3bfd05s5rvxv3z 1w \
-160hea2tr4tqbgesyn5gedws4fx6ey6h0q5w871zoqvjzalmi861ctqry5txfulkucbxkc58gqiyxevmvgx2qadpioh8f1p3pkdatc 0 25 \
-uh53w4ew998k950tc6mj5enlpp59wf7xw6hph325y9r7eneb6tt80sqkhrhv0eeiio0ub5cumk16ajux4u69d1nyzshb15vokcg 0 1x \
-15sctpw37tl5ectk4u1bk1l72irhx8037aaw812g1hq9zqtpb8l1sduoxqj7k1f7necurzzgtjfhg3zvisxru3z63gmgwo3yb9ii93yfyjkasm0 \
189zj0fnhm4cny8s7tkdtiwacpo4rubdllpmm3nqdjwhhrtmty3otxlg4p6fxqxmpkyf6onc585h2l8ymj3ipyvmelkuqav7cmum25v0rzpww87 26 \
1cus61bj0v5t7yal71dpf6h440ezmnu1sjaoaggluwffkknj4zx3gti9kxm3kjx8s272i8aikv3p2eqrcols2c8ou7m38apam8jc6qmh0p2hn40 0 27 \
-2d2bge7ccxuan2anak84snj3e7qwa2dk7dhgmrhsz1oe31sg5wow3rou3r6neakwzl12207qpjbueop9lapmvyl6p8l5c26g3h6b7vlazfstyzrvtgn0g0 \
3muk6sb8habr693huyyewlyhz4vh1zdtlbncv9o49bbdzz599jhzt6832h3jjhl44zi6fkrdaaxjtedtwqzlq2apw9ryzecnfeiaxhf0bbncckkq63rvt7 ah2e1p @8h,1 8x6v55o8vf \
26qjgaii8g74 @18,1 2jmg1lxzlisirbvh92h34 @11,1 13cb5x26w9hmr80syl2gxbk0kkih1p7lg5c @u,1 1r70zjizxz34hcv56li59z50o7fplsbcju0tnxt7ffwxevi80 @q,1 \
t0c416yo7t4hysox5g1n7kt4wwfi8ea81pos4m52397hrrtmqle3juodh7zs5mim1uz29yppmvwusgy565asxnt7trjm8tnv11s5j4 @j,1 \
1ugitt15ddrsv5d85pijkoit5p7zdwx2pk5fq2kl9xfyjg8gmnxtsim6wxxb952f9dl6w2tzl7yx5cp3k0r2cp8clrffcc4dgarpr15xrceuf3jjeo @f,1 \
9ced5523gtj4iyq3fke3f9h9fzz0sse9845j0ow0lqvncuh3o8tp11h8k4p43lxvml5s2s9px0g99hwcbw2enx8yb5uu6xzi7a1wot2yspvjk8fxkmz8se9pmo \
cdy05yltevd9zzdtb0airsiqfbpyluo9xqemv3bbjmgvbqoakg5sjgfyyoab6eums5rfer4avu1go51ca6vybivkn3i5lacqe6z17y9ib0vtr0yc8e6ta1jharmqr \
rm4mrj1v6wtbd3l4vup83q0ov5xn4qs8fv98n7dxlgvonz3z97v9zjr4ll03smxg2rjjyamv437hakoum46a996kw56p4lw2awtpckwdnmojkwxwuvbqy2q3wosrh3bi8 @bb,6 @y6,2 6ruz3 @37,1 \
@y6,2 @bb,6 1 0 ds0ux @12,1 4ctxyf @6,1 @bb,a 16cgi5 @c,1 @bb,1 @g,1 @bb,2 @p7,8 pkojf54f5gr9yw1 @4,1 @p7,2 ky5mjh @bb,5 7v 8w 5v 5k @y6,4 @c,2 2v 5k 4f \
0 @1j7,6 cc0c7 9awbs @az,3 @bn,4 @1ky,2 2 @bk,3 2tbo6l @bk,4 1 @236,5 4 h 0 1 2t 0 2 1 0 2 erb6j 0 1 9bo6t @bk,2 3vyyl @bq,2 arg5b 0 1 4mvxx @x,2 1g4zh \
@pm,1 7 fhu1 @x,1 4 2d30f 4ng5w 1 95m5pv @qs,2 @75,4 @bw,a 1 1 gjdgxu 2 @6,4 89oqgx 1 1 5ighna 1 7 @c,1 @kd,4 1p 0 1 css @f,2 89odjy 0 @py,4 g 0 1 h @l,2 \
b 0 1 4 @x,3 2r88tn 1 5 @c,2 2 @16,5 @1o,7 @c,3 @9n,f @x,2 @l7,k @3,w gjdgxt @46,5 @3,5 @qv,9 5 0 @qa,4 @1ny,3 r @1ny,2 1q 0 1 6j 0 1 gjdg29 0 1 di 0 1 \
31 0 1 1c 0 1 r 0 1 i 0 1 1 19sq85 1 a @u,2 8 @9,3 @13,2 5 @9,2 5 @1l,5 @rm,9 @pj,c @3,c @3l,j @ud,1 @79,5 @u,5 3 0 @fz,4 b 0 1 p 0 1 2d 0 1 abil1i 0 1 \
67uvla 0 1 38 0 1 15 0 1 m 0 @uy,4 a @49,5 6 @4i,5 @33,c @30,14 @3,m pr59up @be,1 -93aygh 0 2vgr 9awbs 1h3win @6,1 vfin evu4g djf25 @c6,1 -33hnb @6,1 q 9 \
2jyw0 y5nzc1 i -rsqfhfz 1bfvb2pe r 1ebm143cn3td 34zaan6zqznk 10 1vmijyb vdsuyfxxhwjk 19 3w3k0vbie5ghjd7ssom9gdty4ewb3 1vpadpebdkpz4ydf0puh51g9l0u7n9s j \
10yrpg4ty56pz 31e3bdaigwdg s jwieo8fi8h013mj9 1t4mzbdvr0vjyosg 11 -265lq1dbdxxx 2s74w6ftgni30r28 1a -56yzx1wkzkw0rh7dj0da15a55yvphg6px9 \
4vmiwwt9t1hg5otvzra63646glvs2nwn21 t 1pya01mmg43ztvp8flt2op dp46f5bz96liuxztefhgu8 12 -c6r9qb5cz8rd8r306r0ukv y8sg1vby4yht5czji2po3k 1b \
2le8t6ntwdu6klt329g9zjinwpw8xwa4ua3y5bn0x 87huld6kufhpsno2jaa62cahr7vvsdv9p9be1dxg4 1k -4delzdzere5x9057ds bi4f64u5xvavd8452d 13 \
-4enho1yg4km340b7pe75bs9so1pw20eq4n 6veotf594dqmv1y101rjifbdhq4o3j2s2q 1c bxajs38tsrpp2lssgk3d21oqmdxf36t49fn1axnsl7a1sprr3t9c \
iz63ou8juc5eo1n1u6ikmdr4gj7oby0q6vzxpc1mcd7ogh1t7sjh 1l nl6rw8bgzy7n2o22mrm9ei6nv2czpcsg 4y4tdzdv1pqdkx2wefo5epfe18qegxw8p 23 \
-3o8rxjjr7a4csrhwadtel3k9jrtj7p3b4 0 1d 31e81ptuqb8x1v696a27j5qzt56rzkzp815oec5pjwb9pduj8kn37jsiu0nfvhink3k \
ecrf1297nr6wrc7gtn7mwdydceu2pv0e0og7e98ehjz48wljb5s51dnyykvk5m93xtb 1m -3uzexxbya0q8764dthqwrqd2zahf8uavasffbks0vqpvy5mo \
ippucezlfi4n4xdfkrg4nci4kxonnasanq0nyh8d3jtxj2hb 24 -6bzg2xcgy1900hjilkjenpfvg8ucfcxq4pyxsko6nz668cn4 0 1n \
777o1ago6tlaa3rba1kxjpn0e6je2zvz87me33lke6tjzkp7xp9hx8coaco1hf65gabm5h11o7jvm9lrycbcz5todw1vijkto0glc \
jy1j7ooq2al0v8ab849f0ek113d9kcrxpwoi9yi1ztdvdyozopr5mozse67azjwccnixjy7idm5x45p1v8bvp7s19e5lix7iqen0v 1w \
-e2exo1gxtwacjvtg8infq5zfzx4c5stfol16gi4v1c3zh3rql1i0m7u43zz2w8o4h2pdxq825mdf5aw112iix4a62lz6pph44jwn4 0 25 \
-71oyjdt2x5m7pnplgxzxuywtliavyaty4uanscxc7f0ix88q7u9t2rvn0qkx46tjmz0aygpfd6g8sfagmp29s5839y0mlwswbuo 0 1x \
-mit1os4bggu1wdg29ov2f7gvuktjtsv3p5wu1f7550shdoysmq5d19fiq7lpv5nb10wuu24q52q3r8f4qcqrt76zfweptcwv6odi8ar2y0n2c \
p9ko1kfyqd7abhikzswikmefb6hrohoxbo6ti0yv84xcgdqs1hyph3lhul5olhtgo4mxrp08bz0m9bwjyv7d06vzb5j3tnsnuxmrumuknua6p 26 \
ppfav7o1nue68digjo5t6dymr4wl0ia0ix74eqt661ulwi9yy9uefjevnz9rxgct5kwhsez7n3kf84jf0bopolzci6ah7n3chtayxe3r7kjr4 0 27 \
-diy7pndw2aeogwip2bzapz19geqoa93wrhi6id5co3h724wkpshmbn9j5ynrqsbztc0bexm7q5kihkgen9eix6zm1au3o34tb133dwo2ulupd2o67ls \
mltpz8azhdx4djt49a9pazhpybsmyspn1y3o6ehbg9xwa501zu59hdcldc8hfav0lmazl4yk2k414m0jb6bo5ui4xklscpnjuhh1vex4n39wnrun18x 6txlgt @eb,1 13dpo93s8yp 7ug7qlzhdh4w \
@18,1 1xsoq62dci5tdr6mq68 @11,1 2b966l4nstdeuph5fajjsmg5lclfkvre9s @u,1 67tnnszcjm1c3ep5oldcs9it5hq60dkidkq3xell2cst8x7gg @q,1 \
at3bdddb37v3dcuuvqrva2b6cbjeq8ahc61e4usb9mz5zyst7onh42bd5q84pq5dz8ntag2079782m0lc9q0k1jm9vk7wae3bgpkhs @j,1 \
1eig7o0umk2iyu06uv7dczo8jo461kbzep8uma9njed3ndppgtmpaqvefox4ujqrumdhk9psjs0ny43e7noll70xkmzqb9bwdopt4bfxl9m0numf4 \
1vth5xowyg5rd4nfcrut3wyh5uzdwwe4x5ub0j7fycttouf05zifsg41s40pg9wl1suwyrevo7oc3du1lxiz0hjiesptd24ynjgf5m8rdx9tpzbjx3qr \
51ut0u6fqacqv3whx1q9ey2u3w0i0cw4coh2l87c9ru4zs0ph2rptxebu68lt0kqabk1zlkbex0etx44fa8iu7j1n9vy4jim3cnw9he9edpucu6u75e8l3wg \
cdtbe94a2eulz0w9vmecjspveshm1bu6h1latsb3hvtm22s22rjre8vxg0ethbthu15fg51acxl40u2j1pgts5op7nl9yo3h9mhnhca89dh32zx1i0hi0pgzdf \
smie4khurya33ftmtft0up7bf400vgvjw0lhba6syc55woyf1m3dtso5h0f00g5o27s6c5ntaza462rtso95t19yyk4tlznhyjmcyff9fe4jal1ivp7eqneqe7qzgg 7v 8w 0 1 -96zo4d @2x,1 \
-v5d39 0 -ixg7d @fa,1 @4,1 @31,1 @17i,4 -132zwj @1ph,2 @e,1 -6hrqb @ib,3 @i9,2 @24x,4 @i9,2 @id,2 @ib,e rx4of9ssu05lkxl @ib,5 @i1,4 5v 5k @24x,4 @8,2 \
@ts,4 2k 1 @hz,3 glhjpx 0 1 @t7,3 15d7z @t1,1 2 gi0hqt @17f,b f9gc7 @6,2 ccl57 @hq,2 6c8qp @6,2 5kix @hh,2 f2qq7 @9,2 u5ik1 @9,1 b hwngz @hz,2 18rrdb \
@24u,f @2rp,2 @c,7 89oqgv @1f5,5 @f,2 j 0 1 27 @c,2 89oqcy 0 1 l 0 1 f @f,2 4 @c,2 5 @2sp,4 @3,4 @10,3 @16,4 @1f,9 @3,g m @140,3 @ck,f c 0 1 16 0 1 \
53mlyq 0 1 bfquuk 0 @ce,4 f 0 @c8,4 @c5,6 @226,w @3,9 c @29,6 6 0 @hb,4 gjdgvs 0 @240,4 7 @1u,5 @1r,q 5rwr9j @6h,1 -17zc2h @6g,1 -1683jj 0 c3rdn @8r,1 \
rqnsf @6s,1 8pp9h @8,1 -96w8j @4,1 m 9 @c,1 vd31oi i -18edcy65j 25fv2tds0 r 25ov9oq4xezt 4swby1fcrl6o 10 -41ijkh stdzo8k4lj40 j 67j8dj2tz 605ur3ctj4 s \
-emrj3ianerm3 147ujm1k8zcb28 11 -6rqhsqk59mnz 28fp3834hyom4g t 5klc3ndgprb7w71m03kdn 5c94v4a7vkwfmx9axay4k 12 -7nh2p666o2w9fbetkk19 24wgcg435fk6963pyx6g8 \
1k -2jjpvpn9lnut5bmkg spbimz5epflmj8b91 13 28pywsopgsuxajhaqx51npnt6bi0xa4f n8cuhqfak2tum6tppp9qixk87hum1h9y 1l 3ig4o9a4j6wlw65eh2vhtey8xn1n8l4w \
g9g6y0hwl96htxkssshm61w5quhttu3d 23 -5d1v9iv3y2fv39wyv0sjunbed7q5oy68 0 1d -7o67ja980aw7pailt0by57hsxkx4n5hbk2x9subux1us \
sffanprifm8vsi6erhucsfewf6hpiem665jl014qf9th 1m -2hh70ovaso2eyug0xphgx01ynyzwvhzzzjtg2hlsywxc 0 24 1wpnbvw5dz8dthutirtk224i4yyjlf78h5x0530uwrfc 0 1n \
-3skdss0waq57w5iufkltdnniw9j3gocdzri2kdkfhegbnonc 43kkxqo30q5ke0gvjl3b1bph04p3h26kd1veluf83auhawh65 1w -7tigg06otu4z6l5kl4wq91lwj0t42q7mep2a5ew3d95m17l1c \
khuwopcf3mrty2cdpxgj6mjd0nhhdawtt9d11844gi8eiidup 25 -fqr396na35wrpvujbg8p4skaei8p16phe5hwliqtqoyhrzbpb \
14zptdeou79jnw4orfux2d92q1ayyqltnmiq22g88x0gt10rpe 1x -cwbwdrva9e65wbez91zcanm3x01gmfgzgc2nl3zfagh51cda3yq9h7q8vja \
e3r5jlbdmimq31xfsnsc3rh2ht1a3npg8dvn86qqsa9xqi277eqsc8zpzkp 26 fnv3v0a5u018mb82k06sidhjy0b08kkuwwvim8e17ds2x052lwtoox92rn4 0 27 \
-ch0qjssog0x6xbeigwy8h7rev3l15cq21w39rebn9ldknbq7sdpqr1eyru1fyc8km1k jub4gxy7pom1vjbjq3xl3iac7nhpr899vy9qrcy218f6gtc6inesmkhgpanms03pj8f 34wpd9 @9n,1 \
2fjnfnhz eeozu4a2ark0 @15,1 1paqzl5pmu3vzjnsow @11,1 295b2vk3nqblmpejpx3vn6abeo11h3nr4 @x,1 8b94h9516uh40gd0i1l23fj1klsyayqh90purny7r6br4 @q,1 \
1b0k2pziit3vlx3xitquae9qoichepel07y88b2fij42qgb7y8 @j,1 v56i5hurawz8omg7j377mbfnw5z1xevllow0xxf2kg16yakwkia0onskwcn4 @f,1 \
1g39dqm1m3k8e5udqyckuekhn34g0y8km9f91r4zm9hfpcwvshdikwzjfnwvyizhfvpt5ukg 3ugm7nhs7kz320kbm35h7m5goscrwoy4mnwdnanjwmvpgri3wuc1dkvtzni8du79hncyxt5xwdj \
8dhywxmgh1edst03fy8w1blgvsfts3chn9apqh1tfdp5jh2irvvt73qp0iiqc990sdxzata8uwjrytc @up,4 -emj849 @23u,5 h5dd5 @up,5 @1sv,2 1djue9 @e,1 9h003 @12,1 o03lf 0 \
@cc,2 @1jy,2 1zixh @1t1,3 @cm,2 1cxmmx @o,1 -393623 @8,1 -edgn7b @k,1 @160,8 7s1j9xlu83kk3jnph @160,3 n8rfzb @up,3 @un,4 @23u,4 @a,4 2v 5k 2p @ce,4 \
nls7s1 0 @bz,4 @uj,3 afwi2l @34x,5 1l @ce,5 4hgxb @u4,2 1q7sp @ep,2 7m7qb @c,2 nshs1 0 1 xypuz 0 1 xypbx 0 7 3i9nb 0 4 c2qlx @v7,2 2olkjr @v7,2 @1jw,d \
@ch,b @bt,3 5 @6,2 x @6,2 51g97n @6,2 6ggyef @6,2 l @6,2 @ch,9 2 @6,2 3 @16,3 @ch,v @3,6 j @c,a @1i,5 3 @6,2 6 0 @ew,4 eedowd @c,2 12hvya @c,2 1f @6,2 9 \
@6,2 9 @o,5 @dk,4 @2f,9 @2i,y @ct,5 @170,2 4 0 @yd,4 gjdgv7 0 1 11 0 @rp,4 1 @17l,2 3 @17l,5 @ct,n 408u4x @9i,1 -nn1sv @7g,1 -eaah @7u,1 9tcgr @98,1 \
g30qx @4,1 jr6g3 @70,1 -9h8nl 0 q 9 -eaah 16r2a8i i -70l7lglv bq8mk7i8 r gdyx5ohehrv 13a2laaiivi8 10 -4hl1et vf99tu0f3ls 19 \
6v6f6r5brfvwkn70jub3fnqpblttvj 46n6bzyz4clfzsonc7i558rcdas5s740 j 1z95vrpmvwv5l9 5z4lsu7ov4vb4 s 8kuftbdacbxqbgfcr k0gizisfjqfps7b4 11 -bqpazyul8308r \
281u3y35q6xqv4t8g 1a -a6bfplputenmemv8elwck321m8p5wqtog9i1 8j09q8n5g6oha9n0xm3xr1uk6itkkpm4tji8 t 1e00b26uowvck8q3a0ldjub aj9y08v9vxjjsm2ttvkkmpu 12 \
-epuitpy2veb2owjekskonpn vltu0qltnsmndu8hhmppw5i 1b 1ykcnoyt9422ggboeg3f2uflzi1olwspnbugyb6sbjj 4hmbm7mqq6b8uwzio4jruxi65jcbhklc624muqph2co 1k \
-bc03df3abr417ypgfim8 sb9ewsmxooudwszh0h59 13 -1jmbvofv3nx6vmu8hcdg2hhyi4to3s66dyb 611hwxjugt52tg5xfdxph8ni6eprq63y6rk 1c \
a4lovfu9pk048qa0w6vy7hhibmaefuao3tzerisjv4r5aksw4m6d iq8ebgvy0abc2zvazsz2xd4ondv9hazcg2ew8ljxrmpy83wn8inv 1l 4eseotfpbsta7fncli6m82um7wnpoeznk \
2191zv4g4ru2au7efjjxckgxl29lia5tzl 23 -his387xe3ccldv3y7sqwndt3gdsvd2f40 of0nydhdla0rm2gt6in46tn70r763dxzv 1d \
4smi3wil787xv2esv2m4m8c5uiu7npojttmkzdfky37jnnc7h93w3zmw5g15lgwl01c 1ibuvbo7qvcr25kguuofbhjw5wc13anujgkf9m9i8h7m30x9hsozegnyxwn8uwtasutv 1m \
-1duhrgkto6ncinvo695irphpdxgvv5644jhvzciqin9xnte68 5whqec33kh7rvf9c1s8gdefj2l5efg2i4l0bkxlqlmb68iuhl 24 -fhmfcoug7lbigtav9p1nc746z77vmu18zz1kod5fi0z25xc0 \
1ytwss116tqlah340letggt6cv1st5cu1j03uz78v7fq2ua5v 1n \
ie94l47yoezswxhfq3d3bv8v1j09n676dn0ltuuufuk50lu27yl0wbnpfe360el55vy8pr8nkuim3sw7jol03j9p6w0ezqqqzkyxvk",
  "1li9in8os0vaixdffrrjn4xb3y309s0zs0bjh27ekjmill2i3n4bn5lf3k5mhu6x052evpq96lu3nzfdrwq36kotpaknm43autk0fnr 1w \
-d2s7a5icc7tizrzmma1mnufl0x74uy2rkxv14stjcuv2qb7oalrwfayczhgsg8i7uyzlc7ji8o0vhutgf3bpa1ia3i6yib2c0lmvwg \
j6367qw9cafib4h5996jpn3pbd039cbxc3uhoqguuji770u17pfvpv516pvhy2b01osykkr27a17zt4lawp26w9wfivvdd3m9uo57x 25 \
-7g5dzpxar4sqiqplkeb6v3hmt11b1rwpy04knx2toegdbkkn3vo0o411kr2rosw4y3wfi85h2dyscv28k3ziigdgd42bywyw9se8 0 1x \
-iet7x95968t0achp03xtej2uf4rzw6hocdzh1n5n8yekz27pxgyk7m6vio4j91tpeiiy83l1r8jhqwfrxtl8th2blenexmsc5kh5l3dexjxjp36 \
jzla4gtc80o3p3idc8lz75cqmb1db5ydhcxqi3gg6urlyqqgnp092g3blhguzoehdplpez5mgup34sz09wm84nqlg4vyp7ktv32f8hdfhw7kj57 26 \
lu00uxllm2z8gbbinkfmshuk01u2kjww6ci16n2lu5eilmw1vl2m7pv89kxcsfvpx6ccuf26pgi6vyplczlj9xu236rykf44b9g0k9nxds3nt6o 0 27 \
-623w7bjrhrmz0o9cw55t9n5oie4jwtdwp27agij9jmqtdys4fqpr98r6svv1pzoqxzm9rzhphwiww7bi9l0zhg8jqkfcdj7bonqkpjq9n59csslzbrzdkw \
9mddmasju68euwtwr8uob9obin7y089sdvg0dz4fdmvb4brmgyhdzybcxdmruwp4fvtmxxf8pzrnjh042hzu1xpykcenjvryj3zkcaxiqky2musl9joa8r ldj549 @2d,1 2f4kckvjyxh \
jn1an599fr40 @18,1 6s0qwlvaby4grtyzjh7nk @y,1 6o4ot6jyf14qwxbwqj92ugngs6ba0qpo1s @r,1 n0cywj6dim0b1k7tjfyjmmqpwlm1sbsbr1mpcivla418p5qtc @n,1 \
939728f2kqvhxqmx0v43sypeqfl7nicilokw9bntbfxrolyzmqel2vayds90appv71w2w4vq7808pm80vgziz79iaghf31mlbkd4bgg @j,1 \
10eqp09n8euz5mhtzi5zqkx2imnmlafrbeq8octk2455zjlkp69o1bv6ftaivhrr7jbopg4w10bmgctezr1n3vhsgievlzg7zkws2p326dh7npno5c0 \
sv44uwdniip8kqhq9qk0xt0yjxnu0otd5mc15xda4wlxczavevg5zuy2s4wbkq3dbngwts9q5zaymf0c7hzi5t5vp17ynnbvlbyp0wsk7qu7wkdrsn0uq9 \
23xk39pkynyi3qr12wxd7jx3g91fwoim4rd4ugmrs82jvxer74wssweq3slrrj800mcas86eqwnlhrsfe2hj2amz1zwjlah1ksa1z08dl1nvhi82e0bpc5vqi9s \
b24k22gqr200fhve2kzlfvcz71utr2b7givh9xfipcx19zosqqd073y6mym589f5hhc04q90vk0i78tscwjcsix9n0vqjya2v5e9m6s4epee8g6mniv5wwo590nt1 \
od6tvri1ohk3lqlm0qzv5kcrxawlzz02vpj9k2fkw3fh4om3mvw3m4evjxyqqa9ionqhzttnznbhs36k0pdjeci2grzv0x4q7ue18piuyvjugnu4zrouw6r4xkou46olc @d5,6 -1djue9 0 15tgy7 \
0 9itj7 @1j5,5 @260,4 16vgpp @12,1 liwob @3p,1 @d5,4 0 @17u,3 @d5,2 12yev9 @d5,5 @pj,8 2zlxpo1lqgue4r35 @260,3 miqzun @d5,5 97 b4 @17u,4 @8,2 @17u,4 1d 2 \
karx3 evu4g @ct,4 lvpch @2ry,3 @pd,8 2y17r @cz,2 krk11 @de,2 7ty5b @c,2 k3b61 0 1 5l52f @c,2 mckbx @9,1 7 2z031 0 4 2hk2n3 0 1 3kz4l ntc74 @cz,h @9t,3 0 \
1 89oqgh @7n,6 @9h,7 18 @ny,6 3 0 @zi,4 30md4f 0 1 dir3sd @8t,5 @253,b @3,3 v @19,6 @dw,3 89oqg0 0 @qp,4 @e2,3 @bh,4 @1u,7 e6bhbj @3h,1 -lvfir @3a,1 nn67 \
@4,1 1g2eyh @3b,1 4q3r7 @5a,1 3gwfz 0 -3entx @yo,3 nn67 uu71a5 i -16wfu639 1wj3muj4 r av7n5v4rsxx pi131xw1q4g 10 41c48p sc17e5nlx0xs 19 \
359asyex9wq6dusfhcehe6wc1o45q9 1ibzmwub5vsb2tamacshuw1hd2y9rj0g j 1ec9qcqfkuhj7 3y46iol8p8sg s g0pjvrso3m73vcmh 1gvry48mmjiyub5s 11 -2lknotxxn85x \
tdniycskiujcu77k 1a -9bimmq6pe4flankz2h9y0j77ae9l6ai4ccr 8o0pqot3j5c8d8qoydxkzvs73otbrnwg7wg t pdy7rwxznnf41j1hdkro5 9i6z38yzsqki4wxmou9o48 12 \
-16ug7qy6ng60kzeio0hqsxz 5a3vhszfvyre2qaolstdecg 1b 5pjxf4vljhexp2v3fet9srxtr7f1rc30jdi2eysr59 k939xhu9bb48zralznb1mk9htk8ubosfq4wrfrpt28 1k \
-a4c0zrtf88js7rnpj4 pjlu2jhtnri71kve3b 13 -lsh8dsj14axccvornxdm15y3p7eu82h5 18kq9svu26ck37qd06e61y8zr35zb1usg 1c \
zs2ifjwk9ilh26a3ceu6pazy2eha0m4obrs7o1bw3rv8wve39cr 1hf8qnc3ljpxz6fqwabmkuvg955o8or9i6e2q95oq48ogw5jby0y 1l 4udfbk7ei207t19c3k4px8vnkubn3ls \
1e5bk0ztbg54lm75mp6xt7147z287xl5 23 -14hm5s1bipic14efsss261yixbpsdkao 0 1d asxqisss9vbjs5p7nlmefqujxubjeaog2uoek5s45koeocefik433e8k9pdw2j8xa0 \
28s8k4ps34xsaxjld1ia6n041uzwmtdljloexwvl48wtb3ht76onk23wxgtn0sb5u6t 1m -ks2sypes7y9iyt0tl3sktbsgococ0ithxkhakbkklq5cmio \
2xbk3ja5qrekgxu1fh9itpfy63uzppzr7fovwfj7ihxdzyut 24 -xbaq7tc0udchxiertbwr0yo9xez1km36q6ripwxh17x00lc 0 1n \
2wweoyho4aiuha45tan7s4ug0atum8lwffs12ozulu5h6q47xq5w1n8muh0x1l3udwwcm7m7zktu9xv59jenj44zqeqrtfr7irr40 \
7hb1hrjx4jyy401xowk8f6bi32x905xw7vf20widppkjec3g0h6c4p8fprcdcbz8e0he81piqept4prg18mes894nkk0ym0an0ekj 1w \
-gf67hgowfrihouzt03ogkjdq0qrnlxfy59i728w3clle135jalt4uqsk9og6sl8ri62qjkvr4emra8embu4l882xdt5xbu5tue1a8 \
mfx4hanrdnwuc05t2pop9iyi98rr0htonm962pj554pm70ac1fj0e3pb5a140zxp61g6o54k785fe5ac3pv8cordypo2vu0vx17pl 25 \
-2rhgd64a88airdy7ozydi6jvmf7gdb0310bxgcvjclhtheweu5yyyetieritg2rr1yycx4dhszh5kudnbs9uc09yv3l0y83wn40 @6,1 1x \
-pddhrnsufkj6pa73250gcsl8ire6e6d83x9j15ag9q6xvv1mrjirzknx7d3mtnsvz48t3zdcj03p8xa68iwd5hwiijm4ydm84lljlj87z4tdy \
tih52x73fektvn2grrmc53g91ppxxn0a2smy9opv4dlvn1sfq9y5tifvd446bnb8fux5py9eussyuvrzp2rf6i2azmjcj1oe0z73yn5di86x1 26 \
tagzs0vrjqbpfxd5e0eev4284ujktt23nl9wcu9allprtesak98edjnfo6qm1r0beebtywlo8pyumbp3nh7uxdybp23fd6cltomvz0rtsrutc 0 27 \
-3v7uqobir9r7yv9ilu118rxyagsf2fqil1iiqaxo4cx7ghyzfse9e5an2vw1m6tk70s6h4gt8x5rjbli0ilxe42or1f6od1g23xsuob3yad0tlq5m5740 \
6srxfqg2n4ajxn34nyldf3ljm0suhye9wws5q80vxj3pfj4druo7tstam5dnwy09dgs8u3gr4abvvnkwj3ewp87wlfwzybhojmtro1aflk6kbqhbx4tvj @24,1 @29,1 3743u948uj @21,1 @18,1 \
412zahnmf4msx6gxr7k @11,1 pzxrkv0xogtp41z4wxq2hq0guqy46fi8 @u,1 17r9bhih1m2bcw5c275datghnh6fmkbtvfsq2vqeller3c7i8 @n,1 \
dilwgm5i90ms0kt8x6zd0198bx553vvgy75iq4m7fetnpyvkezj13gqa4cw1km01ik5osdt0tuuy2riktuvb8d27dyo2fxqx2oqry8 @j,1 \
1ku2dod5q16cgy7jmxjxdzdhyvjuoy6edw8xcubrjosw4frmnyic3d8353pz5jcpzt9a2kgin2b47w0klvgf6v3lxz3pvx0tgsqfmynyvd7bovim8 @f,1 \
iool4ivo73hr9fu1dn7d9218rsnc2cwdoy4eq3vbph4ehnjutl82nvtbxaeqofennierezaz1rr08fd16whj93k4ryt0nf3umrqpbflxl028syc5gucaeqqdc \
mg97oy7jshzipu2pmjnyt7tz4582v8k6e32deje21idui994dkpmh8zx29knxl2tblvp8djjm31wd9unt05flud8zuwcf4hfyhtaraseje44hrvhr0eed0gik53d \
1fnowjc768h9jg96h90f0c3h70qlmnm3jdvwxd16tp44f5u9hw9o9c9bldexj6rd588nmyxnq5siav9vforbbko7svf7pfiu1oh9i0287pbemouwycvd2tgxdehoxqj28 @266,4 @yo,4 -1byvjb 0 \
3isz ilsnk @z0,4 @yo,4 -9vo8f @3f,1 5z92r3 @14,1 @93,2 @yo,4 @93,2 @97,2 @95,e 1o39pbvl4lpcrth3 17gag5ropafph14w @95,4 @8v,4 @2q4,4 1b 2s @2ff,4 2p 5k 30 \
@3ak,4 6h2j25 @3bb,3 @82,2 @1gq,2 3 1exs5 ilsnk 2 u5y9 2bq2y @c,3 @2q4,4 h0u4v @95,2 lji09 0 1 5jep3 0 1 rj3r @bm,2 ewtwj @10,2 2zd75 @bm,1 b 2m17e3 @i,2 \
2lxvyz @2q1,f @1e5,9 @1f8,5 @1fe,3 4 0 @1fz,4 q @9,2 gjdgdd @6,2 4v @i,2 9 @1g2,2 a @c,2 b @c,2 7 0 @wo,4 @1gb,7 @1g5,9 @1fw,11 d @33o,i 8 0 @x9,4 3 \
@33i,2 8md46m @r,2 7x0ckm @i,3 @1et,2 n @9,2 c @o,5 @zi,9 @269,1b 7 @266,9 l 0 1 gjdgts 0 1 20 0 @1e2,4 @zu,6 @11o,w ynwewl @7t,1 -9b8yj @7y,1 -d8omf \
@a3,1 d41ht @92,1 14i8ix @8,1 5vh6d @6,1 -2dart @6,1 k 9 -4ew7h 4yxa68 i -i889dxnh n0cr3h1c r 82zyfem7d9 1lsltmmonls j 4wc3uvt3 8k5jcyz9s s -b4q46gg7yd \
1si02py5va9m t 7m2k940pfa5qfuvl6ga0 7sfn0gxo3qqvvjuq5w4v 12 -18l886t6ylog8khs0 4nh305on2y17oqy2z 1k -npo643lltjf9neo0 0 13 1s9f28i05ik30kkka59bfxe69hhj4t \
ji56gr2wrsci4phkztgrwtyjzs1uzu 1l m2lmtorit3j0hooyz6cgokrao4o30 390v2sihgmq30s8xhywsngzrbyob5z 23 -3fm3z92ix181v6x67vj2zkqipa16jp \
9r2l8djgdw692cqshwqdyez9zw0xhx 1d -980rt1digzc7hpy0agb8sln83ajo7ecwo6u 14qckgv5mpj7yx73vk4twr3km7nseu6fuba7 1m -45fz9wlc2hvmxlqhkkspycxm3xzqun3bri0 0 24 \
1y5ledldtcyo85hx9tozgy6oct610dvyxjq 0 1n -1jaz0x2cs9cb9ohgcmsjkhvee09u490oik02hr0 1alt2fdocaff3j09a5jnm3ksea1bsa9247j85l9z 1w \
-lmqfe8j0l8b71r8hf59o8c5la2nz2avl3oa7n5q9 1njv53nh3pbpaiabuz3468kka8tp253kpdmkf56qq 25 -b1s7c1ppm6pxfe56jes3oent8xudgvst5u5ycx8q \
trxkjtqjunun955xhjk34aa54euj2jscota7kldd 1x -1u1kn0wtixjo8a1jm8m3u2dbiverzurrx8g7sr0xmlen03oaf9 1ufbapdpk9chbokrkiswlol4ibl70d0423q50w4vd7e7rliyc1 26 \
24dyravchhnn21luvpfikyb5jyw2ynvmj0ipucual6x91km600 0 27 -4mpwvrxu0cz5qtg6qn90fwfgs4zw9znhcx7i995rrffdokvtffl2eujn0 \
6x3khxdxtnm4aycnrx23ligzj9to3kw8ah79fgzp3l896qk5e4hd4033p 1odxl qsi8 5jom1s5 wvmtc2ny2gw @18,1 i7dzhf9j0ov4lh9mo @y,1 1g0lt4sg7c5hqafn26iggsda81rbev4 \
@x,1 8yk6c3bda48ujqij93f7qn1q61xezrt2madc @k,1 9ctd7ds2oap73u5mavm3zn1s6qkqzorqmwfa8zm68 @j,1 4x1lhwezbejmfinqn322zcy3eo5zw82a19zxcq6aolg8qy8kb9c \
kraphs5tgyucwv1zbr6asjeylth0aqoovflsaez3arork7og6dg3c09b3 1dlr21t9ut284ntf82dbzosc0rz538un6ccfowinalu4kw61i7u03m8ssao8ow \
1pgt12vz8wsg0he7x8dywvubrcw13t65h67rwmuzoqjfr9qt3ogw2wu2bunnrlwkt 3sollwoyu4fqmadyicyfo0i05py1zpjjh0grmafxocywzgcwfmb6wkkvgb6ln3asusoow @md,4 -5kuhz \
5yc1s 1ad4g5 @2j,1 11gs7 bwo3k bla41 @2sp,5 -dfy1fv @a,1 2x0a0n 0 3c44pz 0 m5w7v @33o,b 2iedxt @i,1 -9210ar @q,1 -3qis6d @3b,1 -6nqp1yblf89 c4o3r42wbbt \
a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 52fyhfff23ml2y8x 40fmvtgaiiq7jlz4 2wtc3xf2nakudswof @7,1 5qubkh \
@3yd,3 @33o,6 @44i,4 @a,2 1h 2s 1r 1 @3dz,3 oplkib 0 @d8,3 1 @2jq,3 403qp @yx,1 2 b6nb11 @ms,4 @dk,4 6im1z @e5,2 3h1p7 @zc,2 8r7rp @f,2 ugh8x 0 1 4rn1h \
@9,2 j2k97 @13,1 7 szot @ga,1 4 2s87t @ny,2 w3wj 4rgu8 @dn,e @2s7,5 @78,4 @uo,2 i @c,2 3b2oyp @6,2 2j @6,2 e 0 @xo,4 @7z,n s @353,9 @25i,3 5 @250,2 \
44ud7t 0 1 h @c,3 0 @34x,b @25c,d @26x,4 @27x,3 44ud88 0 1 b @x,g 6t9cy1 @6m,1 -e393 2bq2y 186wuj @4i,1 1ihrqf 0 7mb7h @4g,1 173p0n @6,1 -81tyb 0 o 9 \
@c,1 3yfxg90 i -n6wx3xkh tb4nsdc0 r 2zw9bsko6chd lt8uvsmiayo0 19 41527hd657lgvunpckfjgg764ch 13tk016x2akvv0kuzv9p825sutag0 j 62i74idbbjlbwx \
1i7ukerabe6zts s 6h938t65m3s7i8xl0f 14clmhk6l6c2y0umm8 1a -4k33uvnnunvffpzdrwgz3pu294p5vla6qr 64znsrm5s42f2p9ul3c2h6qas4tgo8yens t \
dyy0409mtge7sg08xxp2vts9 1kx2z4u3re9wjuyf53zl37n4g 12 -1ko518i11y9tb80e55zi8 24hc5k6t9c9y2ayuipitt 1b gdwbta6kx4uewt8qtju5l5ewwpga3x2ur5jeh5r90 \
ymxzluk2xsa5yq5t5bihbinzsai3h01kkav4t9ash 1k -pu0k8g0jxknijw3h0d8g @6,1 13 -35jx2halvartqcahqnuxfb3xufwfhdkrn8rgg 7l3og85r6ke0o35pkusvhf7cxxgjd6rzqo2ep \
1c 83i1e1d1jfuh1nefvbznc71625pjyb8iav8oayck84o666rc733400 ertfle1378h86uh9hcgjelewz6z94wluzixpogq5riydm1hwjfy65d 1l rit9d03zc52jubofxfuj5n4s94ncpcy0c8w0 \
@6,1 23 -56ee7o6ouw11khy3ptrj3fecj530e0jx57ri8 0 1d 1qibhls1wwgqyug5m1ydsslq0abob0zy3ci0af1ng7ji1ghszyw22jq6ynyggw4 \
6zp3eyxajy3csanmjzl7vs3144pjw7am7iy9cgwpmnc0x2ibnyaz2e1mpwhwij3 1m -3qoqvis0uexxrr2w1d33hx7krpswq8k8lo8zr5gbnk ffrijabnl57cuvcoxo268g1i2tez133yji24ezmz33 \
24 -41pea5gb42czwf0vdovukgmoettm8mbm30u7e5hhj4 0 1n 2o0pdz2a7kfnutxrxqxjdsbde9zpzxfpaqtjyfyh40n4wl66aaa0cury7fdwbq3141n8dozshfs2tjl3xk65kxvgqpkw \
9a1jjg6y8zpmbg6zg0wsnvhurd8znf7qcj2q3otm4onp6ejhjhfl9vo2x9zswd7n2fkrcyabkahm5jkp3qs2yht3b33n 1w \
-5vo0nu2ezqrnr8q0qsw22hq8l6tfyprpnbff9lebddlw6s2zo5cem57wdvc0w5yahm7jl8rt48hji41zu8pf1isaku80 0 25 \
-g8n6p2oqnua6rendmaqcrgo57rz3x2z4s0y6yx542rd98q49mo2l1w6r68pisl1qdvctz933sfas5mt7iw0fr3ncw 0 1x \
-5ke3k1522lgordkcf8mr0xk71z93o7e9hlthmh04r4z441pu7q6cosn8pvgqkp81rwu5by09do5xnd2h0jto6cmf9yxfo6ndctzp \
5rs49wro46r0hgf73egq7vhjhmn99io0hbwggv59ld8bgupoqzdb09ttx3il4e197nbvaubo0jliozjwt9n63d5ze6tjf555zhml 26 \
6049pst7dus4cpdr9ppen7fvzl4i6z5obuxlubhacqucv3nwuxnvdrk5hcfwsoy33hw6ld7oy2b8330juzs58kfnu8af3ijvxngg 0 27 \
-3wbybczxmw6snbg7f2yk1htbfiiobfzsbwsk34vfdwe7aljtqy23tudsw1y68qh08qwaeoprafl8g6sg3ptz6u8e6p2o1vdq7wy3t7jwnwg \
5x61k7vbgo0mzxdr9rxqgrhjp4z5izv5z170ytm3yxgaufqiuyyhj905i8muoirh8utqhgy7jo0xpj2bj9b73n7sgqi3fih0isjzegzol83 74e9t9 @2f,1 2ftzu6mlr3jz 3mvh5arr1ts00 @18,1 \
fdhxo6f14zy0zpcl2d1q8 @11,1 1uqgpw3flx70c60ujcmdv6dm748il7pie5hkow @u,1 3hglzxwdjv02dcdwqu3oihm06s7l33dkkzl7vodhgcg @q,1 \
36xkmgpbke9eqio0v0fphe8ibwqc7vh4n2z1ce9zb80uayadbv91bjafdroygvb8p67j66iov3b3lhfnpdtyn8tog11xc @j,1 \
1yhwfoxvekm17tzt1s126ks777qluyoy4852xl8hgjybjm6tt9h0uqes2f5hhbg2fwxq2bl5hu4hvatrsjjx18d1uhgq335zltm43ocg \
1z20iqmftk07nz4l39b8tl5ukdnpubydzoecblvdbn5fm58uabnhuf01u2vm8695qy9wttneik0b8icruf3qd7qlhku1565o69instnw72p \
4vehqoqo1zapq3r66bxo3ifyvct19hq5h5wppvplm01y55adin36pshf9awolp6ogpc084gta96afucgb80w5pijxjp17u6h1hezd7wy0musge8 \
jc0lov8xssbittr60tn36ia4hzft5vdwmskpm3edsrxbcn30ure7ifkrjygfs7mm0n86jueh21359bbk0zigysro649lvgvlcwqlfzh94pjemnowpn \
18zjs7n6fchwijkkvsr3mgqsjzg89n08l17y53kb0m64dpw7brm8s983kcqpt7ey89xcp802fzi6fu2sxclyrm8zexd4fwqo1w64w3k3v7fjc90czstdkw0 @a5,6 -2x0a0n @2t,1 ixo6d @7a,1 \
-d4j93 @47c,5 @a5,2 -1ad4g5 0 2xy5wz 0 94e25 @7l,1 @a5,a ebl23 @o,1 @a5,4 @3ra,8 271y7gimx772elf @4,1 @3ra,2 lo20f1 @3dt,5 @32u,4 2v @47i,3 @47c,4 2a 2 \
d66kcp @wi,5 @46i,3 2fq4dh @24c,5 ra9v @1t,1 @32x,4 fi1zt @l,2 19pb7t 0 1 2m1v 4rgu8 1 dxzb @25c,2 4j1mz @o,2 2twix @5p,1 7 9xavn @19q,2 2d0fb7 0 1 \
2d065x @np,d 4 @w9,6 4 0 @kj,4 gjdgu9 0 1 21 0 @wi,4 @2o4,9 @hs,k w @1bb,f 6 @6,2 v 0 1 89oqbj 0 1 3b 0 1 t @1bq,5 @1np,12 l @9,6 @16,4 @13,2 p @10,2 \
1tdf43 @6,2 cwmmmr @6,2 i @1an,5 @3l,6 @1r,t bhjfyp @7t,1 -g3kx 3pyj4 1davvr @4,1 edped @7x,1 lqx4x @4,1 1t5a1 tro8w -1g4p1 @62,1 o 9 gfmml 8g13qv i \
-2vjllzsj 697hfwao r uaw5vt4bjdx 1jv8sy0vrq4g 19 r8b09f5nx98vj0liz0pgin4cvqut 35bq6q5d8usu09gswb3utqu8lsr3eo j 2z8rfq38bawpj mhqkylxfmv40 s \
mvt5401am5tlr7mn 5kvgk6dpzf5zwyyo 1a -2j3dywfoopyu6q9vujdm3xzlxuh4l9y16j 3rtknjzacf3qgh9vz1kiwr1mxkuzpjzv9c t 1wcwjepk6fttr4ae21351u3 \
ee5e6lnfoklnipp81wpyl74 12 -6pkb1h1lzmh25v8oao0 jc8fitljbcwqf4rsn35 1b 2w7wqcrwk73r5u4wlj14snruu0tuothx3v3cysqax \
9qcjrrh4rjat8v7t6fqxfw6ef6ldlk88hf7c3s148 1k -71to1eqqjcv78nwsn40 @6,1 13 -6ajbqiizna58az63i67qa3s0ozu1ox7og 778omzlwhjeri0xfmg0mv6kwcegcgtr2b 1c \
175cype553mjiq38i1rgl91d3hfrudpk6ai46f0tklpguyedwc4 1y44ng3vgfqhbc2kg268de0ec458kopsekkj4z1927n4oz2h3a7 1l 18umzkf7j3cbuq9zveokyo6gky72xacxc @6,1 23 \
-4z7x3a604yocptqxbxaqd7zbjw0jzmgow 0 1d tbaauic7koidw3vbl0y8q8g55z35yonpljs9gkpukvqofn3wflkuojn2j9l \
2owoj9rqd3u8cum246er5w5h8x6j2pup3vhcjqtfibv4k5fwjpw0wz6ukctg 1m -248w9fhslpa50erj0h9nkeci4dq3du7f1d4qlu ap5udiibg07a2s7nhvfle687fo9rb3rcb2pz2t 24 \
-lnpsths1p0szlhpbya08ign7v7l08hne96ov4 1j0u1xi1muvwaolnxerxwvqvx3gtm5oh6q3pkz 1n \
4xz6qvjn9asvo97zqx5fjs6lx2e2si1qio1yrie10xloc7g6wd9zalqq6zkx3riduh3m83vl84uhfgwerqtz1mo0 \
diesbdho28ed7sjkpiyqbxf4b46lkoqkt2etublseb4n1umatgwlqqlkssjh19t8buck2vj6esiv0ua7pg6yre8t 1w \
-4f6ra2vzhbid2twtpn0y2thz59mecqym7m76luboulp7c993iuq08j4uj6gkhz36yna7au1n0c0qvpwuv9krikwlc \
6dozdddcd1ys8oh8s1yefms518z46rojtq503bhaer96vvgj3wze9mk6tlh71lmsxlbxhcw20zgwneatn0naexq5p 25 \
-ceo80vpcqjizi8x4217tgisoggztq5ar0divv8sisaorral8bxsrwvtwdi4a48h6j31irj7b0wlge7u9ci445c 0 1x \
-81l4s6lp3o7lzgkm9odddig94smb1gdykgh1pkw5php4rneml8qnn09lt5wpoi038x3s28vvj7rbhmwex8138j580apqsqy7 \
907nruy1unxx8p3254liejqujur2i4hv8rtz3oq0x4ww9fpdfolfxwnjm3r1lepw4r9wtb9h5emw8u7n90krbgxi6xwu2ccm 26 \
4ajsant5o15tjk5ixk8crl27aimm9rqndac97pj51rfuyjn4f4p23kbmb6h34qgrynj68o1yjxqgr3eh24klhlq2fbvf9fjc \
4i3tvxh0xbyymcjj2kar79vf9xdj928xmdwzjud0gkgg4puopuapyybrt1vispcy2dmyenmqkpbg4f3tmiadnqgr3gyf166b 27 \
-q7jhkmr2qxk47x7v9j1p4fgqz5bdxc7yuuty16igkib8i9hspkj2w2gf11fuwuuv74alq2gp037yzf5p330zh512lp5811vjsdcgmpc \
17yy1in3k9friej5nh0aokrt1o912a7z2yhsx0xa1rtfc5g92qp6ct07enholz03gxsjdh5b7sqxh86x0hmogbwaadaj5i3bao0zdbih 10heul ntc74 bdxhd0r1u9 hgii1mrxeww @18,1 \
2jukdmy83f7qa655gjk0 @11,1 3f0qpkmzirhyahl0sd6nmr8t7l8ecmnbi8 @u,1 3b3djbydewvcmtupmmc5l0283f80swrko80y1vk @n,1 \
2y7ajcb6vjzgdzmalvkyuhr2p1wjbm4yt2mj39spyko5jjr3025j4y99lks1ler9clxs9g06cvir8qevt1p8h2v1mo @g,1 \
1fbrdfs8ufnonp4ohigvozhppay1fwo5uqpnt80eo56ydeovwff4x2820s9f4e1tc9oaeyf6hottqernucdtrsa36qwu84yv42kg @f,1 \
38bgv6jchv7vd8tn0x4hvtvwb0nrzcgnlijj89tqzxrajha6qz8n75f994w6qxn5fps0rujy00fonnu6osmv0kbetkamvp5xebqrbrwwgcn4 \
3wlddyp9w1jn93eop43qnkz8nzimdmtye80p9pqul1w5j1bzfgun9g62c0n4iwalqwt9k47ttmqqoh93bq7ekxmrb4t6iet07s6zse9adxqiscr \
9a2h8cctnqec5hvo859tga0x66ovmz5rwchp9rhghjw4eznxsevh0590wrcdak4c4dsc4wax8xjwrgafxculsljfz8jtjoffgx8bl1gbl0de06sjg1s @zf,4 @430,4 -epc9d 0 @430,2 @1y3,4 \
-4ikazr @6,1 -1k2gd evu4g -mgqpf @39,1 1wy9ht 0 @35l,a @bq,e mksohsjzkvbca1 @4j2,3 @bq,2 @35l,8 1b 2s @2go,4 2p 5k 2i 1 @lv,3 3sdq6v @zf,5 @lv,3 508rv \
@lv,2 66n08l @lv,8 7b4rz @o,2 1g6pd @11q,2 k06l @2rp,2 4g7bd @u,2 q8f4j @l,2 d48bx @f,1 b 2c67vl @6,2 16a7ip @1y3,d @2zx,4 @c,6 @2bw,6 9 0 1 u 0 1 ez1 0 \
1 gjd1v8 0 @32x,4 d 0 @32i,a @u3,t o @439,d @4kb,3 @f,2 @13l,3 d @6,2 17 0 1 5xfg49 @9,2 3dbxj bwo3k 1 1h @c,2 h @2o,5 @44x,3 @45u,3 @x,3 @44x,7 @44u,s c \
@g5,9 d 0 1 9hrezu 0 1 71m1w9 0 @1nm,4 @43,6 @40,n jz6hbt @28,1 -2b035r 0 -zgc6n @2i,1 q30zp 0 3x69f @7d,1 m1z19 @a,1 -3vtcd @8,1 k 9 @c,1 mbcp7e i \
-a4ua1bdp drwa8474 r d6xcqqelwlr 1gpzxg8e1nnk j 1ac0nmxwt 12fq5zox40 s -3cazgmb0n5yb 5pyim7balu9s0 t 109q5olmg80yofvx8e2qt 14iyim5uh92o92h0aut54 12 \
-kocgealsab014ao0 30ws97y3ckxa6tah1 1k -fab3y6uumbquygw0 0 13 1a518ckxhvmy1tra3v9uw419fg1s7sxkw kfseo8zmefblfmgq5r8pdd0f5g6yoi9qr 1l \
d94573e2gpfubhl9yik27szwyorwxwe0w 1pbd80qyv79ysave6h9q44319gckw1it89 23 -lpjioef6l5f3a1f5su6x4aeknnwec9gjk 0 1d -e872ainyy151r244abh9ubt9a8g1o9t2rjuz6 \
1o28em7vl089cv3q95x1u7kmyqch6zm6ko7ldt 1m -38ln4it225aefry6fidps84nlw1qpar313kf0g z1awiylf94tgi56bcga2mf1e9da12rxu24fh1x 24 \
684hrr8lcnumg0uxp00t8v3au89c7ge7aabr4 506p7unmr0os2lb6rhr5impww71fkyujq0ms5f 1n -6ri5zhicskh71xyrg8l6i2cbv4ih0xga8bnirml24g",
  "6lcv0w80jlqfjjg6eqakwx41k6ana0d41e5qep3mzpl 1w -yhkcrqk4i9r2sbzoo6r26br4vwu4cp55isj9vq0d8 2jvos7tt8qzs2x2s121ru5uli9ekmged6cg5ksap5p 25 \
-2hwdkbferavm4udbajjtyjeg51iyqoj05vbmpjks6wb @6,1 1x -1saczawf070or4rn6qfva2lf9pucqg2s8fh4j89ltvjof0aj4zofkz \
1v2xx7w8mju5muko2otav7mhqa0azucxurtgbk85aqhpk112jxgcld 26 22kryjkw172fecochsnncrt3dg1ti8qwy41e94j3bgvhxlkd6km58g 0 27 \
-ayqvch2f156eajy9tny86ygj32soypthqu7y7ftu9co62dkj8s3qd91z8lm9s h4gb73e1bzrjgwbbow006z0p52kjl9ycfzl4sq3d91fgtxdmmxkpllgsbigup b5oclp @1r,1 1q9my6p9 \
a91zi5mqblkw @18,1 awe49pim674zdbsw0 @11,1 ak4js2teipr18tgcxiq9tur7qctyo0lf5s bofmubj531lti1q3s5fcvh0gr4fccxba0ph5on \
34o79zp23wtclyso24l932frvg0m6w92kqcld6o 274acaqo6j8t6ihe4wriyz1ciq3jrc4dcgpwswd7nwj rlbdzz05ntx0k7ml64efs7snhy0a3fr29zkpzjl46bk @j,1 \
4vbnhl1abjcyvo7kyolhbgfmcgzv3mpf2odh64tuxdamahu2zne2qyo @f,1 16gysqliimsq9kl1y0f88239g6um79ly2g8awn3dy8jidbjzj2aoc2hhnnhnlvpslc \
t3z8fotc5buyn0hmi7sgnzs4drd4ycn63cd7ra9nw659ahyxk9gf6ygprsxdblyrvykd 1t1rdxzrcs7wq7ytiwmz2homvfcwsrp8wmwj3e84nxfmzlwkx2aphmwdaugbrnzq41bst3j7k @1km,4 \
@ns,2 1djue7 @2h,1 p9xl bwo3k orx73 @1jg,3 0 1 -76lqkn @y,1 @xx,1 @8,1 hb9sn @5s,1 1iaysb @33r,b 52t83 @a9,1 -4b2xa7 @e,1 -1w7fyp @3f,1 @xx,8 \
53svry8gtvza89jz @xx,3 5ntu27 @g,1 @33r,8 2v @3hn,5 1h 2s 1t @6t,4 6vaqnb @nm,4 4 1twtb @1xr,2 gwqs73 @bz,8 12loj @1l1,2 y1yh ilsnk 1 8qjkn @f,2 ruo0f 0 1 \
gzr9j @7w,2 6spaz @x,1 7 2fexd @u,1 4 2tnou1 @f,2 pencf @6,2 @2a5,d @7n,5 @bz,6 d 0 1 fww58z 0 1 mhbn6 0 @o4,4 @xu,9 @7n,h t @42x,a @wo,2 @40u,3 dag37 \
@wl,2 ffi4mn @6,2 7 @f,3 @339,3 @336,m q @1c,6 @y0,3 gjdgwj @r,2 j 0 @mv,4 @13,e 51caav @gm,1 -18z6bd @4j,1 2b1cgr @4c,1 1cxyt evu4g 1ar89b @4,1 wm409 0 \
-6k68t 0 o 9 @c,1 2ye53pa i -idk7cap9 q9ppcwow r 70hvd92cu1cr ofrrr2jv3qww 19 649mp6619j4vmgb081l9l8cnl8t5 1nhhve12rg9fiujqhe03l9g8vol75s j 2a2jukhx3tu7sv \
fq0wnum6uq18g s 2o2if6l7ilju8330cd emk2i2zs0rtj4nocg 1a -kwhq3w49ome0iv5aq3fr8jyqibdkcgrq5f zlpxntivfq5nvsl8pmny1wh510pq3hjjcw t 319nis591od8ywe7ublfwupt \
gmd8iy0twn151y4ufz251df4 12 -2irbhm5jdjf9fw7qf0u8 4gsylez2awncvcraepcj 1b 4hxvv9epje83mmyuag1ifeizi9ynjq6vtstiq2oex \
a44nlqa164odq013lfeiwzfyuw7t2ytb24mdciztb 1k -1mranpn9ye0gra58u1og @6,1 13 -19e44jssv41i90x5myd12sj6esp1bzrei2hog 2yrozfnsclevrfh1lzfx9hsqi50vpvgps8ns1 1c \
hfpubbmgktp2citmrgtwptu7xgim2aga3ma1vu2l9w9ynwc2b9slc tp9sqhue2crl2zoqt451bm0sxnuf1ebig3bvlfl1lkq090gqvv8tj 1l af6m36huo26w6gwihr0wci7ec75f3z5xmmf4 @6,1 \
23 -24g1na86u4p7imk1ulrj8fz91eqm6228zo7pc 0 1d 2ijn7mqghxczl4pakpjopme3qt320kmwhsoqgfhbth3qm1a7egyl3zxe9esay9t \
bz3j2lzzj1z58os77y9vos8qxljhg3m8lneap25r4852af8gbmir1alxovnvx3s 1m -5gni66vquc18t5llmzeacg2onhgg9xxu9v20e39c0 nspd081px239a0etnifuvr7xh0liq0k9tnj74kpsv 24 \
-6e2a6vhyczssjz05wtemay39cx6edzdjco5667h1c 0 1n 5a570z7zbwbcqmh72a9ddcaxi6akbejpo8cihili255tkyhgs4cuk9m4wrou0nejfdyn6ai4e5atu24yy6w39t6lji8 \
gu7x81gd9imsuz0oqbbzkxvke7jnugzq584q4jr6jpz0pgstpg6l5i52627a95n7xw5jjqqsbtpjl09c7i4bjsqa5ol 1w \
-b1tlk2bxffnulivbkh9ahu3v36awtaoqk6d0wyi5iqnro3wtcgq05q66oqi63tqvyxj2dx6aetfmrtse12nxleo4e0w 0 25 \
-18o670reusmfpk4dz2b2ic0kyhy6zzgn8gblnk159x10acx6jme6na9ritiiuytt5kviqtqk7l5cx9d1wka0h5iww 0 1x \
-omynysgvrc0cqi35aoxqoz7lfo8e4ppbjby865jzoh0znk8o31miuyuou4c2pl4w1e883v4u6c7nepbul5lpmbxgytoytksdfv \
qahwct7q2rdkm30l9ggpbximu2nbx50j6npeqasecp4biranhht1a6oaabim4mhw24whj4w26onxf91e6xi6ar8k67ckofkp83 26 \
5c1s561ycelmbkvg2vvopoagottsey7vdpgzbhglu0rbhjq95nqjzkw8d4ucp1r97jpldg7vjxvznhkavyyxs7x2iqqmsf25gcg \
541hahoi2jbn0al44u78xbimfuijbfz3qalxv43isgvu8nb2kegn8zaq008mawdh8eybepy8fasnhyr9rcij83anx7fg0r10wkl 27 \
-44aogni13srp78unvu20rlxux95d4gdwf9pnhkykxz7vacixgmnmvqownjwernxe4pusyxccd8jyofa3ws67ar9ve4ouofgde9gm019ts \
6gnzdd1p1m40uxtdifn2obzl34mag7ifpbpfbikqcv19wdbm6s2t5zppov857gsx21fq0ddhhm7i2seblccccffja54ngthtzqjet96ob 1h72jun @27,1 1roeh2zso5mn 2pr330a7geznk @18,1 \
w3ojilojtli5ccghtxj4 @11,1 v6hxhzreeb9qg9jwgckf9g7g4yavbh4oyrqbk @u,1 64pyirrr04081zdrt94xpkoxm3tidned2k2ny9jku8 \
1einro4d3sjwekx226xzyqtmp6mmzjez6foe6dn9jn5x24eeh4cjrgif6i6lurgxntogmn88czh4mr0s0micyne6uh1r \
joo38p2nqggvwlb5jjyvvr4us9prr8b24uod0gdrdc0hhmbyi6tsu67w3ls6q17wojbfv1zmd392oulslfb9r45kbjls @g,1 \
16n9b7k46ptopriho63b02ak8badhed53oueztirp229sv9izbtg7v7orur2o7kit9s7t21k3fkdb3u7t2ehe7vtbw3mkv68lkq2x34 @f,1 \
gn94itl3vycqisxlpspbcais8zx9dd4iiararvipt2jy13vbn0j0577ximhszv6isckkk9qnit5iup8hpixg0dwdgw4a9p5rfnq07q33gmcqo \
45envwovaao26x3r194lkkzo67qbua45v9fy1ajjtp8tcxf1l2gm3imtbgbp0bijer6pefeyaboamdxlocl2si6v5buhe5vfsiuekj4j7vuvlrudz \
9jptin6vhpv2g4rm87x085bzhlw11lehuzm7hss9ccldk5dtwnyw96u21hqp9piii85szpdqv97waichxb3zckk7c989pufpqbzshz2ajpywmjhreuz9c @ab,6 @y3,2 58cax @7a,1 @y3,1 @1ux,5 \
@ab,2 -1djue7 @c,1 20dxjp 0 3vxsxt @282,3 @ab,8 67qnj @a7,1 @ab,4 @md,8 13wzmbop7m2alnj ym8gsbas2gopds @md,2 24qqht @4d,1 @a1,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0022Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0022Rows : Rows :=
  SourceModel.build half0022Geometry HalfCapacityData.lines
def half0022 : Input :=
  mkInput 7 1 .bound
    (3795410159527871370058458831213097928405696470622618718853413125521199 / 23247099155623103597814684810154398996494046750000000000000000000000000)
    half0022Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0023Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0023Rows : Rows :=
  SourceModel.build half0023Geometry HalfCapacityData.lines
def half0023 : Input :=
  mkInput 7 2 .bound
    (2342337265380430448770661782459397570239014301931664939692489 / 13948259591011678877322776970792856100000000000000000000000000)
    half0023Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0024Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0024Rows : Rows :=
  SourceModel.build half0024Geometry HalfCapacityData.lines
def half0024 : Input :=
  mkInput 8 0 .bound
    (18432770870975936320053709377005979552927417 / 99999999799999999700000000000000000000000000)
    half0024Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0025Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0025Rows : Rows :=
  SourceModel.build half0025Geometry HalfCapacityData.lines
def half0025 : Input :=
  mkInput 8 1 .bound
    (1957111111307633009376751053140009397856412992154104634001262085118423 / 11195476306817464141318956107452113510895263850000000000000000000000000)
    half0025Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0026Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0026Rows : Rows :=
  SourceModel.build half0026Geometry HalfCapacityData.lines
def half0026 : Input :=
  mkInput 8 2 .bound
    (1225967875453168784666765573756025477549542478202424761354941741481411 / 6717285797525050126862474675520999773148223943750000000000000000000000)
    half0026Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0027Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0027Rows : Rows :=
  SourceModel.build half0027Geometry HalfCapacityData.lines
def half0027 : Input :=
  mkInput 9 0 .bound
    (62402636422130078194450722636579301976774844379431533 / 333333332999999997000000003000000000000000000000000000)
    half0027Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0028Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0028Rows : Rows :=
  SourceModel.build half0028Geometry HalfCapacityData.lines
def half0028 : Input :=
  mkInput 9 1 .bound
    (2116689435755486487753476360021454178095361144473770819789363764977805791 / 11867204897093716946227835202275784165707483067500000000000000000000000000)
    half0028Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0029Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0029Rows : Rows :=
  SourceModel.build half0029Geometry HalfCapacityData.lines
def half0029 : Input :=
  mkInput 9 2 .bound
    (18580892224378724700165559927144778574440080547348698590875443945665474877781794267 /
      101718900643729644839154997696747035377029167008140670745000000000000000000000000000)
    half0029Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0030Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0030Rows : Rows :=
  SourceModel.build half0030Geometry HalfCapacityData.lines
def half0030 : Input :=
  mkInput 10 0 .bound
    (46615141888941302915335895621384742696982489 / 249999998750000001500000000000000000000000000)
    half0030Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0031Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0031Rows : Rows :=
  SourceModel.build half0031Geometry HalfCapacityData.lines
def half0031 : Input :=
  mkInput 10 1 .bound
    (6344046469424786649862543191990478229623312639349294477181057295778428537 / 35601614762484380506058725953695245098248724601250000000000000000000000000)
    half0031Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0032Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0032Rows : Rows :=
  SourceModel.build half0032Geometry HalfCapacityData.lines
def half0032 : Input :=
  mkInput 10 2 .bound
    (65081082085751165258708593668719316777890207872236329605085527430462820349 /
      356016148336876103870436363707372490908492347607500000000000000000000000000)
    half0032Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0033Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0033Rows : Rows :=
  SourceModel.build half0033Geometry HalfCapacityData.lines
def half0033 : Input :=
  mkInput 11 0 .bound
    (1518811572320265128127932211261392956929411488830607 / 7812499999999999945312499953125000000000000000000000)
    half0033Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0034Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0034Rows : Rows :=
  SourceModel.build half0034Geometry HalfCapacityData.lines
def half0034 : Input :=
  mkInput 11 1 .bound
    (23091288167908604479533963155207267433732380801331715059065723882779481 / 139482594096843051984456381013388885039642805000000000000000000000000000)
    half0034Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0035Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0035Rows : Rows :=
  SourceModel.build half0035Geometry HalfCapacityData.lines
def half0035 : Input :=
  mkInput 11 2 .bound
    (60886173697036976757470952746676169458635671124851023510342733489456779 / 348706486636933578601114188851769357342232103750000000000000000000000000)
    half0035Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0036Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0036Rows : Rows :=
  SourceModel.build half0036Geometry HalfCapacityData.lines
def half0036 : Input :=
  mkInput 12 0 .bound
    (196640170661051505122639782879776879 / 999999997000000000000000000000000000)
    half0036Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0037Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0037Rows : Rows :=
  SourceModel.build half0037Geometry HalfCapacityData.lines
def half0037 : Input :=
  mkInput 12 1 .bound
    (118176242763257051513845650498975745810134065168462522976239724454384751 / 697412971879041207864842164624309533118928415000000000000000000000000000)
    half0037Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0022, half0022Geometry⟩,
  ⟨half0023, half0023Geometry⟩,
  ⟨half0024, half0024Geometry⟩,
  ⟨half0025, half0025Geometry⟩,
  ⟨half0026, half0026Geometry⟩,
  ⟨half0027, half0027Geometry⟩,
  ⟨half0028, half0028Geometry⟩,
  ⟨half0029, half0029Geometry⟩,
  ⟨half0030, half0030Geometry⟩,
  ⟨half0031, half0031Geometry⟩,
  ⟨half0032, half0032Geometry⟩,
  ⟨half0033, half0033Geometry⟩,
  ⟨half0034, half0034Geometry⟩,
  ⟨half0035, half0035Geometry⟩,
  ⟨half0036, half0036Geometry⟩,
  ⟨half0037, half0037Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0022_accepted : GramData.Row.Accepts ⟨half0022, half0022Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0022_check : half0022.check = true := half0022_accepted.1
theorem half0022_source_check : SourceModel.check half0022Geometry HalfCapacityData.lines half0022Rows = true := half0022_accepted.2.1
theorem half0022_box_check : SourceModel.checkBox half0022Geometry half0022 = true := half0022_accepted.2.2.1
theorem half0022_geometry_check : SourceModel.checkGeometry half0022Geometry = true := half0022_accepted.2.2.2.1
theorem half0022_role_check : RoleBinding.checkInput PartitionData.boxes half0022 = true := half0022_accepted.2.2.2.2
theorem half0022_source_rows : half0022Rows = SourceModel.build half0022Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0022_source_check

private theorem half0023_accepted : GramData.Row.Accepts ⟨half0023, half0023Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0023_check : half0023.check = true := half0023_accepted.1
theorem half0023_source_check : SourceModel.check half0023Geometry HalfCapacityData.lines half0023Rows = true := half0023_accepted.2.1
theorem half0023_box_check : SourceModel.checkBox half0023Geometry half0023 = true := half0023_accepted.2.2.1
theorem half0023_geometry_check : SourceModel.checkGeometry half0023Geometry = true := half0023_accepted.2.2.2.1
theorem half0023_role_check : RoleBinding.checkInput PartitionData.boxes half0023 = true := half0023_accepted.2.2.2.2
theorem half0023_source_rows : half0023Rows = SourceModel.build half0023Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0023_source_check

private theorem half0024_accepted : GramData.Row.Accepts ⟨half0024, half0024Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0024_check : half0024.check = true := half0024_accepted.1
theorem half0024_source_check : SourceModel.check half0024Geometry HalfCapacityData.lines half0024Rows = true := half0024_accepted.2.1
theorem half0024_box_check : SourceModel.checkBox half0024Geometry half0024 = true := half0024_accepted.2.2.1
theorem half0024_geometry_check : SourceModel.checkGeometry half0024Geometry = true := half0024_accepted.2.2.2.1
theorem half0024_role_check : RoleBinding.checkInput PartitionData.boxes half0024 = true := half0024_accepted.2.2.2.2
theorem half0024_source_rows : half0024Rows = SourceModel.build half0024Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0024_source_check

private theorem half0025_accepted : GramData.Row.Accepts ⟨half0025, half0025Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0025_check : half0025.check = true := half0025_accepted.1
theorem half0025_source_check : SourceModel.check half0025Geometry HalfCapacityData.lines half0025Rows = true := half0025_accepted.2.1
theorem half0025_box_check : SourceModel.checkBox half0025Geometry half0025 = true := half0025_accepted.2.2.1
theorem half0025_geometry_check : SourceModel.checkGeometry half0025Geometry = true := half0025_accepted.2.2.2.1
theorem half0025_role_check : RoleBinding.checkInput PartitionData.boxes half0025 = true := half0025_accepted.2.2.2.2
theorem half0025_source_rows : half0025Rows = SourceModel.build half0025Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0025_source_check

private theorem half0026_accepted : GramData.Row.Accepts ⟨half0026, half0026Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0026_check : half0026.check = true := half0026_accepted.1
theorem half0026_source_check : SourceModel.check half0026Geometry HalfCapacityData.lines half0026Rows = true := half0026_accepted.2.1
theorem half0026_box_check : SourceModel.checkBox half0026Geometry half0026 = true := half0026_accepted.2.2.1
theorem half0026_geometry_check : SourceModel.checkGeometry half0026Geometry = true := half0026_accepted.2.2.2.1
theorem half0026_role_check : RoleBinding.checkInput PartitionData.boxes half0026 = true := half0026_accepted.2.2.2.2
theorem half0026_source_rows : half0026Rows = SourceModel.build half0026Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0026_source_check

private theorem half0027_accepted : GramData.Row.Accepts ⟨half0027, half0027Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0027_check : half0027.check = true := half0027_accepted.1
theorem half0027_source_check : SourceModel.check half0027Geometry HalfCapacityData.lines half0027Rows = true := half0027_accepted.2.1
theorem half0027_box_check : SourceModel.checkBox half0027Geometry half0027 = true := half0027_accepted.2.2.1
theorem half0027_geometry_check : SourceModel.checkGeometry half0027Geometry = true := half0027_accepted.2.2.2.1
theorem half0027_role_check : RoleBinding.checkInput PartitionData.boxes half0027 = true := half0027_accepted.2.2.2.2
theorem half0027_source_rows : half0027Rows = SourceModel.build half0027Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0027_source_check

private theorem half0028_accepted : GramData.Row.Accepts ⟨half0028, half0028Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0028_check : half0028.check = true := half0028_accepted.1
theorem half0028_source_check : SourceModel.check half0028Geometry HalfCapacityData.lines half0028Rows = true := half0028_accepted.2.1
theorem half0028_box_check : SourceModel.checkBox half0028Geometry half0028 = true := half0028_accepted.2.2.1
theorem half0028_geometry_check : SourceModel.checkGeometry half0028Geometry = true := half0028_accepted.2.2.2.1
theorem half0028_role_check : RoleBinding.checkInput PartitionData.boxes half0028 = true := half0028_accepted.2.2.2.2
theorem half0028_source_rows : half0028Rows = SourceModel.build half0028Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0028_source_check

private theorem half0029_accepted : GramData.Row.Accepts ⟨half0029, half0029Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0029_check : half0029.check = true := half0029_accepted.1
theorem half0029_source_check : SourceModel.check half0029Geometry HalfCapacityData.lines half0029Rows = true := half0029_accepted.2.1
theorem half0029_box_check : SourceModel.checkBox half0029Geometry half0029 = true := half0029_accepted.2.2.1
theorem half0029_geometry_check : SourceModel.checkGeometry half0029Geometry = true := half0029_accepted.2.2.2.1
theorem half0029_role_check : RoleBinding.checkInput PartitionData.boxes half0029 = true := half0029_accepted.2.2.2.2
theorem half0029_source_rows : half0029Rows = SourceModel.build half0029Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0029_source_check

private theorem half0030_accepted : GramData.Row.Accepts ⟨half0030, half0030Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0030_check : half0030.check = true := half0030_accepted.1
theorem half0030_source_check : SourceModel.check half0030Geometry HalfCapacityData.lines half0030Rows = true := half0030_accepted.2.1
theorem half0030_box_check : SourceModel.checkBox half0030Geometry half0030 = true := half0030_accepted.2.2.1
theorem half0030_geometry_check : SourceModel.checkGeometry half0030Geometry = true := half0030_accepted.2.2.2.1
theorem half0030_role_check : RoleBinding.checkInput PartitionData.boxes half0030 = true := half0030_accepted.2.2.2.2
theorem half0030_source_rows : half0030Rows = SourceModel.build half0030Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0030_source_check

private theorem half0031_accepted : GramData.Row.Accepts ⟨half0031, half0031Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0031_check : half0031.check = true := half0031_accepted.1
theorem half0031_source_check : SourceModel.check half0031Geometry HalfCapacityData.lines half0031Rows = true := half0031_accepted.2.1
theorem half0031_box_check : SourceModel.checkBox half0031Geometry half0031 = true := half0031_accepted.2.2.1
theorem half0031_geometry_check : SourceModel.checkGeometry half0031Geometry = true := half0031_accepted.2.2.2.1
theorem half0031_role_check : RoleBinding.checkInput PartitionData.boxes half0031 = true := half0031_accepted.2.2.2.2
theorem half0031_source_rows : half0031Rows = SourceModel.build half0031Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0031_source_check

private theorem half0032_accepted : GramData.Row.Accepts ⟨half0032, half0032Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0032_check : half0032.check = true := half0032_accepted.1
theorem half0032_source_check : SourceModel.check half0032Geometry HalfCapacityData.lines half0032Rows = true := half0032_accepted.2.1
theorem half0032_box_check : SourceModel.checkBox half0032Geometry half0032 = true := half0032_accepted.2.2.1
theorem half0032_geometry_check : SourceModel.checkGeometry half0032Geometry = true := half0032_accepted.2.2.2.1
theorem half0032_role_check : RoleBinding.checkInput PartitionData.boxes half0032 = true := half0032_accepted.2.2.2.2
theorem half0032_source_rows : half0032Rows = SourceModel.build half0032Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0032_source_check

private theorem half0033_accepted : GramData.Row.Accepts ⟨half0033, half0033Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0033_check : half0033.check = true := half0033_accepted.1
theorem half0033_source_check : SourceModel.check half0033Geometry HalfCapacityData.lines half0033Rows = true := half0033_accepted.2.1
theorem half0033_box_check : SourceModel.checkBox half0033Geometry half0033 = true := half0033_accepted.2.2.1
theorem half0033_geometry_check : SourceModel.checkGeometry half0033Geometry = true := half0033_accepted.2.2.2.1
theorem half0033_role_check : RoleBinding.checkInput PartitionData.boxes half0033 = true := half0033_accepted.2.2.2.2
theorem half0033_source_rows : half0033Rows = SourceModel.build half0033Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0033_source_check

private theorem half0034_accepted : GramData.Row.Accepts ⟨half0034, half0034Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0034_check : half0034.check = true := half0034_accepted.1
theorem half0034_source_check : SourceModel.check half0034Geometry HalfCapacityData.lines half0034Rows = true := half0034_accepted.2.1
theorem half0034_box_check : SourceModel.checkBox half0034Geometry half0034 = true := half0034_accepted.2.2.1
theorem half0034_geometry_check : SourceModel.checkGeometry half0034Geometry = true := half0034_accepted.2.2.2.1
theorem half0034_role_check : RoleBinding.checkInput PartitionData.boxes half0034 = true := half0034_accepted.2.2.2.2
theorem half0034_source_rows : half0034Rows = SourceModel.build half0034Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0034_source_check

private theorem half0035_accepted : GramData.Row.Accepts ⟨half0035, half0035Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0035_check : half0035.check = true := half0035_accepted.1
theorem half0035_source_check : SourceModel.check half0035Geometry HalfCapacityData.lines half0035Rows = true := half0035_accepted.2.1
theorem half0035_box_check : SourceModel.checkBox half0035Geometry half0035 = true := half0035_accepted.2.2.1
theorem half0035_geometry_check : SourceModel.checkGeometry half0035Geometry = true := half0035_accepted.2.2.2.1
theorem half0035_role_check : RoleBinding.checkInput PartitionData.boxes half0035 = true := half0035_accepted.2.2.2.2
theorem half0035_source_rows : half0035Rows = SourceModel.build half0035Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0035_source_check

private theorem half0036_accepted : GramData.Row.Accepts ⟨half0036, half0036Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0036_check : half0036.check = true := half0036_accepted.1
theorem half0036_source_check : SourceModel.check half0036Geometry HalfCapacityData.lines half0036Rows = true := half0036_accepted.2.1
theorem half0036_box_check : SourceModel.checkBox half0036Geometry half0036 = true := half0036_accepted.2.2.1
theorem half0036_geometry_check : SourceModel.checkGeometry half0036Geometry = true := half0036_accepted.2.2.2.1
theorem half0036_role_check : RoleBinding.checkInput PartitionData.boxes half0036 = true := half0036_accepted.2.2.2.2
theorem half0036_source_rows : half0036Rows = SourceModel.build half0036Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0036_source_check

private theorem half0037_accepted : GramData.Row.Accepts ⟨half0037, half0037Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0037_check : half0037.check = true := half0037_accepted.1
theorem half0037_source_check : SourceModel.check half0037Geometry HalfCapacityData.lines half0037Rows = true := half0037_accepted.2.1
theorem half0037_box_check : SourceModel.checkBox half0037Geometry half0037 = true := half0037_accepted.2.2.1
theorem half0037_geometry_check : SourceModel.checkGeometry half0037Geometry = true := half0037_accepted.2.2.2.1
theorem half0037_role_check : RoleBinding.checkInput PartitionData.boxes half0037 = true := half0037_accepted.2.2.2.2
theorem half0037_source_rows : half0037Rows = SourceModel.build half0037Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0037_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0022_check, half0023_check, half0024_check, half0025_check, half0026_check, half0027_check, half0028_check, half0029_check, half0030_check,
    half0031_check, half0032_check, half0033_check, half0034_check, half0035_check, half0036_check, half0037_check]

end DiskCovering.N19.Hexagon.GramData.Block001
