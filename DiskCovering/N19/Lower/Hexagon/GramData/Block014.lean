module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block014
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6537, String.intercalate " " [
  "g e9 b4 3 5 1 2 47 2s 97 b4 1h 2s 2k 1 3 gjdgxs 1 73w52r 44ud8g 1 1 5yc1s 1 1 @9,1 3 lyzmj 89oqgw 2 paoef 117lb4 @c,3 7 1 0 4 1apiyt @o,2 ln1j3 0 1 \
8h1hz 0 1 3q65t 1njchs 1 85yj 1uz9k 1 10ahh3 @r,1 7 jus37 @i,1 4 42ifn ntc74 1 cpu89 22f6m8 4 @19,4 0 @3,6 7 1 gjdgxt @c,7 2 0 1 3 0 1 5 0 1 9 0 1 k 0 1 \
29 0 1 gjdgkv 0 1 6o @o,3 vc2sb 1 h @10,2 a 0 1 1 2d1x9z 1 5 @9,2 4 @13,5 2 @3,8 @20,8 @3,u 9 1 gjdgxp @2r,7 4 0 1 c 0 1 1v 0 1 gjdgsq 0 1 18 0 1 f 0 1 8 \
@39,5 3 @2f,b @23,t j 1 gjdgxo 1 gjdgvz 0 1 f 5ighn8 1 5 @9,2 1 89oqgu @l,5 @9,3 @10,d as1l6z 3b2ozk -1arfnp @6m,1 -d614d @6l,1 2vkg7 tro8w f9pwl @6j,1 \
2mwzn ilsnk -rk7hv @8,1 o 9 @c,1 35fxhno i -21ilf66p 2x1f0ckw r 5hl58zn46lv 1333jzl6v2bk 19 cs13k72zs5sypy57t31rrqsv88cm0n \
1umex5yn3ejr6yyjpmeuohuisdxs84cg j bqz3xkn5hmgg9 3zhwahm29rqnw s 9tklxjaaj4gya5ozx 1he9xri0yvu40ldnk 1a -46ebcfytiy1i5rmavokbmxi17zbf78z9ca3b3 \
2j0jf8y8n0htgwn8pq91d7zivq74zwiif5b0g t 1jwa2rhn2bf282sqyokyx5b 3noyvsksk31v1ny7m88708g 12 -1933zo00mrlpui4lm4g ze2x7c6mmf5scatpgv 1b \
b4mm4kepq94ca5eig8shzm4db1a4vcgm5t4ajy6yqj mg3pm4pncqm5pxejpkdm31m3ev04ln7tfokj3cqf7k 1k -7ziykdl5sfzyaez29k @6,1 13 -9hkgbhn2rcj6cvys18hphw2gjjejkbtmv4 \
1e9zhxq0gj31c8f0ygt9uzbt4tspuynlxgr 1c 6w0g805biux1hvn3s7e6hw85u8r366kfinywvvh3kc2q9ll1klph hgo4e3q3ekjkbmwsvu6l9fmcrdfwypx4juwbb5naeprvdbc9x3fu 1l \
w5oghfonvjz0lzyql7f4w32drkhehhjsw grbtz8o5id0g2t0bhlrabrxplxkmbjvb5l 23 -t7ue7z5778em7zixuabbltizhilc65c35s @9,1 1d \
2yczc3922fpp5jq0lbmtgkrmd2z9iw3anvh9ucde48yr9vfdac71k3tlkor5kqf a4n1udfodtteqesfg5nr3sl0x2r11c4n9zglkajdp34104oo1k35mat2qj52568 1m \
-102wwfhg07p41yldgn5jowszrk6fnt7eel802fpc 3jr88853jyfrqh1utp9ch01hmxf6tvot2gksmj0b 24 -2edmr8pueazeih1opyz9tjmn7ircc931gxvvtvk \
bm40qx6v9occ83fw5khhwqbf6b75zlw3hvcf501 1n eijb4ew7qywm2c3vi1utcgyxosjpo6w3kl66xtb7vjwygm4aolvsw77catgjlr74yfuejyciw0os8ovxouohvo34x1sao \
1ruk7d8ksmwpk9gnbc99v1wr246c33a2uvh1eyrgh19wcxjs4q5c00zu7hqde06e0hcbaoag7oefphvfw9olooohflctdn 1w \
-10y73craukpko7ibdpcqnqomg9gqgwqhvw1c6upmru1u7wheeirsg0tn9dynbwur6dt7i46236pc2u2ghwzm3stt5fm70g 0 25 \
-23g8g2qbcdijzxzccb80moidy7wq0yto3bw94u8z1cmv449y7a90s2hon6ksyvmq2f3tfqc1ru1lon7ak3544fjq2v4 0 1x \
-1jlnzod8noqenl97gg5b2ofv49qs7uiql9ptkgvjzcuppwdhcflafx2l4lljo7kiumyh0968ge23mrg0gfajfjppysv95wktncx9b \
1h497kaxuaf9njy3kvyb2bmj6i55avaxdvdym6ffz8bdwa27cjjjteqy47n43bx4jj6t2m0sfqsnrw05dl15grvm7txmbdty4a43p 26 \
1l31osnj3o7swfydy63owzj485k747aeewdpzfi9c0rdw1dmccq8sb2477w76vgtusno5fr5k23i0t4o5g6gprtzgwuc9fsw189xc 0 27 \
-q1hzski4vqdbxktq5m4s5takt08z8dadhhqracdd0f9b8knr7095xg1ngqaxve41awzljrb1mjixhted1zjp3ngnban2s902j4iib65jz28 \
10no2k4b0mgw57klef83xjqmc025jsguyfrdciolmfphng1aw24vc4btd2li2v15x5tz3uvwnq801v9yohbyrv6lhks75kk0mba2f2v8h4pd 5o72ol @95,1 1fnq0w9drzwn 2w89hawiau6tc \
2y68rm0jvv9hd0wh4el ib7swu6jyo5ix3xwl4w @y,1 4tpevf9ufyufnvu46j4bm5wn08dh31bl2ps @u,1 n3huyvve0so38drf8x2scudik1hg3wyivd9mxds0 @q,1 \
ge9j3qr6j3lnygfpv94p5k1y64wlb6nmn2crelfm7mjirbum9zsagskqprardzp4oh7myu5x36fessqp5s2khx74zhqj28 @j,1 \
pj4j2mloi5d32lkbq361tton3523gbmwv9perpkw15l88vso61pvcpni2n9ofojhh9d1lflzpzlx2opmrggdkzwsb42yukblby0q2ghs @f,1 \
28ponbmgsj84nifmf2q3qdhqe3vwbh6wnswrwkth4c2kdl75vjp8r34662de4rzr1zcdp75vn86d5neq4a7in002k16vxv3axhb7nm7kr3y2iha8 \
jxbnq3jquzr7r8jtkcp05ovlty31nwoz1c8rrubor4flyky8rmfefqthfrhu5uatsdd6jjeggr6o0yzgrjykb8cgjcue73ubi0zxrqiysnz7lhf3e1 \
1af1cauzw1ce20ez8xzn1lb9fjn2tn8ly0grbwn57dgbcfqdtbe4fduj70q1w18mbfgua78wcszxoeq1ynhsrnfbq1x7qfnrvpob6pbmnx7jz8690h04kcg e9 b4 0 1 -doo735 @2p,1 -2kbfjr 0 \
3abz95 0 -2b337 tro8w 47 2s 0 1 -70n93 bwo3k @at,2 3t127l @3f,1 7608lt @4,1 5n29 3fgg 9 p 0 1 hld 7ps 2cjd 3fgg 20o9xx @e,1 -abyttx 0 -690giz 0 \
-3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 2xhvtao9csr69zx3 2ewkwbjdekvey29s 9k3gry4x423jqh5 \
@7,1 4xwq8b @4d,1 @ca,4 3 5 e9 b4 b p @8,2 @c,2 1b 0 51 0 1 @bn,2 3 @15,1 1 5f4w5x @c2,2 2z 0 1 1 @ct,2 1n3m2b @9,2 3 0 @aw,4 @c,3 1m4qat @c,2 2t @9,3 \
9awbs @x,4 @f,3 1 @6,6 @1c,2 2v @o,2 1 @22,1 @6n,5 @i,2 af93 ilsnk 1 24n8r @d5,2 4nt11 @i,2 2ybx3 @r,2 ba4iz @6,2 ba4ix @l,5 @3u,2 @8t,h @l,8 leipj @13,2 \
h4ek7 @1o,2 7 @c,5 3 0 @2o,4 1f @r,3 @et,5 j gjdh1l @dn,4 1a 0 1 3b 0 1 2x 5ighoj 1 127 @f,2 a1uhkj 0 1 6hit07 0 1 2dw 0 1 8b @f,2 cs @f,2 88 0 1 5y 0 1 \
1j @c,2 3q @c,2 34 0 1 w @9,2 s 0 1 22 @c,2 @cz,3 k @c,2 1j @9,2 h @6,2 1b @6,2 @d8,3 15 0 1 d @c,2 11 @c,2 z 0 1 b @9,2 v @2i,3 @6,2 t @6,2 s 0 1 q @3,5 \
p 0 1 8 @i,2 n @i,2 m 0 @3,4 7 @c,2 k @c,2 k 0 1 j 0 1 2g 0 @eh,4 5 @x,3 0 1 4 @o,2 g @o,5 q @20,5 15 @c,2 1g 0 1 m @3c,5 10 0 1 1b 0 1 57 @i,2 72 0 1 9z \
0 1 4x @l,2 n1 @c,2 12j 0 1 24d 0 1 6dn 0 1 5idc5p @f,2 2wrw 0 1 6s8 @i,2 2cs 0 1 1e5 0 1 vt 0 1 lh 0 1 fh 0 1 3y @o,2 9h @l,2 2m @6,2 6n @6,2 1x @6,2 52 \
@6,2 1i @6,2 41 @6,2 3n @6u,5 31 0 1 @cq,3 v @i,2 2h @i,2 1t gjdh1h @3r,4 6 0 @7o,4 f 0 @3o,4 r @39,5 @80,3 1o 0 1 27 0 1 2x 0 1 3w 0 1 5c 0 1 7l 0 1 be \
0 1 io 0 1 yh 0 1 24m 0 1 8f2 0 1 66g48d 0 1 acwm2w 0 1 ju 1i4hwv 1 2i1 @1x,2 1a3 0 1 se 0 1 jb @1l,3 @f,2 at @f,2 8o 0 1 76 0 1 63 0 1 59 0 1 f @i,2 43 \
@i,2 @3f,6 30 0 1 9 @f,2 2j @f,2 2c 0 1 26 0 1 21 0 1 1w 0 1 6 @i,1 3n4oh evu4g -11fez3 @bj,1 -2rr831 @bx,1 f0l4d @c5,1 185j27 @4,1 kc5uj @8,1 -y1br @4,1 \
q 9 @c,1 cumk20 i -2dz2m4lz 3ysamu80 r ong39759ciz 1h4qzblj7cw0 10 1b2cad 2d0edbcuq68 19 4arwqtmy6p3737pg5u35oz849l48tppw9smnwicima5 \
uor7lhhwp8jln04wx3eeig4yy5iwnnr061wdfwhw3bqtb7k0 j fu8cyh11 nngygqdww s -a6m4r8zq4dab 1rd8wnpgjr1j4 11 -5e0nez1s85dr 3iqhtbex3i328 1a \
-2kfn0vwrl4g9zc8n4lvzdej57lf6mkl74sxhd8xckzi2j6vav 52zydk84g4q68bj8vwciklkdhbe14wzi94wnzatdig988az9q8 t 7suqat4acloozdq2oux3 p6usw2k8yi7rtwlzqi0w 12 \
-2ny86rlblwspgl2c3w8j clfeg1a4h93vwyazv90g 1b 415phczrzn6botse7os5baclzu4wueddm5z5qtxhsiqtaxrgwnbb \
93czbkmtluw0v0m6s8c32ifulw5663sohu4eh4jo983m8coan9xvxgw68 1k -asjtadwmxpv4qps0 16b63b27dpbviyxdn 13 -qseng0reu29apnivvvfo8jc2mvbh0oyhq \
14wjdasewcfc9ritekho4wfhmwlr0y9r3l 1c jo14sbsvb989incsttbny00qy66sef1uqq1efefkj299f949sr8hmtnv0q3xmf4 \
15dixf9rq9v7lkb0xf11kmm42o7mr2h8rrn2921xqcxns4xvvtvwaelkmgznmj2vwicmx 1l 5g96rulg8mvxiw5n4qgp9gvic2zzvfnk0 dmugflgys543969sutw1mt5vmv90bf917 23 \
-41kfpuanjmxjubrmjs79948ltuv6xqn0g 0 1d -c4gih3brft6877o9okscbotpiurpe648ydemh70xri5l542cqooh9b553mkqcqk4qf0p0z3tajc7d2hru1 \
2fr9qrnm4skelaztrhsieua43eoq1s0hl1p7owir7ellvky8adll1vjag5h629ifgwt22gv15uxi6memb3y 1m -f8v5fisrd7jnfljtcvs2kg1q69vpe40td2omtsqcfh00 \
1oryf3drlm2dweotsy5ecuxrdmlrtob57ce8lpxqch8237 24 -798g8g55werbgmzqcoqjcp1cious0vi8pblek3wd5u8lc 0 1n \
-82052udv2fg8sjawwi7dh026dhpqt8vi3ak6yw30hzh5z1dfwe1c3nposyvlg6woulzggfqkeah46vwjfuivagfm8tbaman32m9dalq2xqkmx2y4xkaq5wb2mzs9qzohpmo0 \
2wg1v2rmfncfrk7c17kp4l3ettdggqosl8vmr0q9konl7sbfc1j82c99avvf1ngyzf6soa05u545oie8rpg8f8j3c53btgc9827hyip174wuzlxec90bki1pwdu211x9d01ip7 1w \
-14y3pabe0cn8aknx9flswzsgvraa3ot4lswyrf50u9itqdtxfzqj367bbbm0uyo7l77iyu3yj2wnmk5gwude7n7a6dpmrrzoik9vtwzf5lpsw4jw8uzp1uug04l19mtf5wok5c 0 25 \
-13nmkhagt99uteobufis7rl9mr9yrxv6leegnii1jqj2s2iru8oizh4zsus4sm7ygog23hc0k6i15j8p9agugw7glh8xah49063oj6awp7bn07jm58qbkgsiq6vkjvsvx84268 0 1x \
-68vdboik4607xps74t0ll38vqw9ac3npdg52pzamm1u840367fogmmxt146ochng2plg28ec3xip2xcp30ruzoz9h0pwvv8v1olra8p7e4212iysi8qj2q2c1lsn0st2nslmvav2k1eisvz3 \
6p1kv5n9zh8riah4kniqq1a9jbieb2spcz8dxrcb4eput3xkdk4v4zw7wb1cxdzjgqozjqacq3v6ehxiedxfirgr1rw1tostogr0ud66q8f8obsq26td8lzdwu1cc5ud47ve4wr5tjezblx4 26 \
su785yf0bbowk2tjle4jsdpby8s60tmhpg7xq2rzlzkrkaetp7tg4brbaht6xnl2nwnfq9uexz1io13wgqwu2xxjylhnlecjsm6gzfxylvjm4d8i7fksl03vs9rcaevau9qi7uj6zxdu000 \
u4p3w7eqxnlfsb52kxuc95s6wxssdul64ejqpx1e1u8cmzp1p0lw4hizjdo468xxlc4fysal9heat8ossqofufldpzi87llpk3dlsn9ua1wl1h399uo5kqx8lr61iqan0zf9m3e86xdey8n 27 \
-bz9qt5rxomp3rlbeoe5nalimc3md2erb1bgftfi2d9vebcebkgjdjcrvt9xiime5yzp8gxjqzr0qi5mfwo3ywz5nmjmjvetfmqf0r5k7w7lmqu8enat9v6axl3rq9jga455wocvz2s5dcq6x27lpfk0 \
k86wewpgtek17z32diwjlzbdsyxnwqi5wdgh80hu4h87bpcuxwzfbuzlcj79ky6dw7mav15b5e7iyur80o4rij8nw2g8vvuz8tgtpvxxltu9sxj3o2wjlcxor21pltxqmnyi6xxarvc3ralnmvd5iz1 \
1ltti9 @2f,1 fbr46t7 2d0edbcuq680 @18,1 3cq85olgrv2kjwtfk @17,1 gep0fli0imb5bxsixbxk5ydk07cb7in6rk @u,1 ezj0cseq60mtybr8ttjo72iizdgudhg61aa92qegdnxatc \
@q,1 1lbgte0b3piey0net01s1ds7rk2bl3ou51oq7ryvhih3ojlhmxc4bo7gi6873itw310s0te2potfbf72blhc11w4n1t1u7rxvfzboax7l71q9piel5y2x592vvy133t76bpqu4g @g,1 \
2r6w0j7rgeqnx8mjbe0nut7xqtvz2ehxpw870usqtdtqsxk2qrrdoogdhk2zertez19pv0iryhhkb6v9cr8jehja2lfwn5voapbewn9s0fzcfbhey4bqd0m0xb0g4jxf7qljg5pq242itceyo @f,1 \
1evc6v363dix4ungcsedkjxs1a98kwp76hp89lf76v6ijmoxwd6jzkz0u9faqwvohjd2w1m08tn3hdk4t6g06hwalbh3dl9om8smadlhmznxq3h4t876kniaeqpob4cng66tsv4m55ti5hjo1nhcj2cap1\
xc \
1qoex9nemhywuscx2zgf4kaoiz55oue1uvsthw0198syb4h9059ljpe5lvfah3recvll6uq95a2ryvkhj7hk3nj014npxsaif3d7wmtbbxe70jt6b2otruckx85kkofhmu74h7wf6pxku9phytszugovse\
vobh9 \
49ogjskctttebvn9r70v4nguneucd0p4ozobrrdneg9uopps6sk30un6fp5gw5qx0nn5mte5em0tsj1vprd3sue3zstg3vtmdvasz5sdo8g7h0anrtqq8125wtvhlg1fibg957yiub6orquokdrka94hhl\
otzq5oni8 3 5 0 1 -pfl7 h5a8 sm5vv @f5,1 -f57v yakg 1zjepn @31,1 97 @kh,3 -9uz1nn @39,1 2aqjmz @10,1 -kse29 @4,1 1jj3pl @ng,1 9 p @k7,2 0 1 @k3,2 @k7,2 \
7se26j @o,1 -a5dn1r @g,1 -2d6yyh @w,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 \
4khd46no37cyi43 2g55ioen04g5l34 494szcu1gd207yxy 5nyd7j8tbbfl51y5 2se8ev @i9,1 @jv,4 @k5,4 1h @kd,3 @a,2 e p 18 2 at0mev @gw,3 5yc1s 6 3fwt73 @6,4 1 \
peyir @6,1 6 @6,2 4 741ol @h2,2 11zsf3 0 1 2mcy1 @hq,2 6hobb 0 1 ibvsx @o,2 ibvsz 0 7 hrhkl 0 4 2bn5dt 0 1 agdrx @wj,d 4 2ijcmw 89oqgv 1 biarnv gjdgxq 1 \
1 @6,2 1 @6,1 1c @rg,4 @rp,2 2 44ud8f 1 gjdguh @9,2 v @s4,2 1 2r88tm @s4,5 @s1,7 11 @1f,7 @u,2 @ss,3 gjdgvd 0 1 5 1dm4et @x,5 @13,3 @x,7 98sdd7 @2t,1 \
-1isxd evu4g 85ac7 @2l,1 qeen9 @3b,1 1ko74n @8,1 1fpjbd 0 nw5l 0 o 9 15wc1 evet9 i -4re8vhpp 7520wo00 r 48b7les32e1 amm0ovaeio0 19 \
99z5bk7xi3dys9f44rn9wq1zkpuwev 7wi0lqvzi87ilc3950tutsjewy9dmu0 j c9ugcigc7s1p 55fcpt0w7tds s 2rcvq3t21fagvgi9 1j75zris31fy5a0w 1a \
-i2zuwo9kc64jz210wo3cq8y0d3apky0qgo5r o875nee8ta80rkb4zireq9ij8r47nrbeynig t 7bxjdsvhc16336yjkgn37ob 1w1uu3j9cho0t4iw80p8eww0 12 -26ty65mztnr0o4zfnr4 \
8km0c3eulp4oiffdtcr 1b 17lhp7om7s6brj3q992lgk2nj8xgbzdjlpbb624986i8 5z20s5t360xg6sodawo6cl97gov89m0q2ni0hlaod7g9 1k -z8etoya6jicdr3kbgg \
2uvc414y78dk6554ls9 13 -5fkfs66xdsfitmqg6nnr2whxut3yyfueusum8 4184o6cwiif3smlvl1j5el07zqaxzi27uenq3 1c \
60ybcmrra85isnv85lcsuuho8vr7m9kgov20mx6gzxzxmkictdo213cs1s c357nc0qqy6o5b7vd6e0gp6g9ubvjnj94a9skfq7pizm9ykhkvhptp06zd 1l \
bpa7bkbhskll6p1kz4aeos8fn5t18reopmv4 1cepk24au6519jjaj0idsv02nwrnbu0qm4vwp 23 -p94lcybhshdpybctt3gdnr67j4rjw41u1qtc 0 1d \
710j2uqnvrw80umsucwkukba7rhutyue4dg2pdo44fr5iqhedcost6nwciairlq0d5f gezfq678ufjsez9vxwqq9ubigtp7tzj2e4syfp9gk7t9qots4wcnrmaoo8j5aur34nb 1m \
-1equbgvl5m5xc9mfb90xfts0xsy4dj5b0vvrn8dhxc 7uoxvxcn385nb9st8b6rr5dnjq5bhhyo4c0dep92wn 24 -3zygrh2h0qaduyetudcn9pcw59o1sjzro6i8c88tmo 0 1n \
dv93z3jxqa7y243frjqm8s4ecqcanak8aqp3nq7ibhhngglr34rjw4i96ledt0orpzievsvfq8r82e8vvoatqrzf9mzun57x3shs \
yceo261xc8x2phgnhem6naeng4plan2lrdcjtit6ew05j7yruw2zljkfdak0cnsnrlwz9pxjab7ap049zufkzwl9t873zgis8q6r 1w \
-61apt4bzk45gn8wtjeslbg9hwah63qeeco8azexbi2c6jlzmtkpfm651esebako9t1qbfvepltt68s4bwr3icfo2pn1q01cn788hs \
8l3o0jihc289odd5vcnjntlnv16ebnrnfuc4ydpalq01dszoyq0qwdw3ubn035y5xwh8tfhdtksto912hylw8z5bgb1rzv4p26jor 25 \
-1sx4y9bctz02m7adpyxbn27qjc7erjvid7v6x5y0d7e7vems4n27dqlmwn88ter6ceno9676c7wxr7dqlxavh4xab7whwwnm68 \
2v1806i5s0qr84gdyg7ujxv7yce4rvx7ta41ngkfj8o0glnwbko8ysmpa3vo11zdzatqxt5sluxlw30ctzjaqzprtfolbydkcq6k9 1x \
-6vp93cqxx602ompqhtzasty3lka4cuwqhwll6d7vgt1f55jefdllc3b5z626ah6kagntjepyb6ug9myc49pontjzcnhsyj6m0ucnwi33vqg8 \
82qkt1il3n7i0evj9u3xeipae9m442zk1hcnpjtea8zl8m8h8u12pp4pfpe2njhu4yldpuchr5x1ju8ubizd0w0ify6anvs8i553lto9uzzr 26 \
26rrawh480v2hnlxz8p99zolsuk6in5i1swo22tp1g5wvetih4tb6lrne8h7yedm5w4zcxr1eqjamcs6zzxv4rbeji6n5e1bv2q1jwtf1qm8 \
2owuxoi717qi04yifa1b4u8fgr7ddczuohs7wilsrezv2vetqy0cwkdkh8govuhy1nj4km45x1z0im2y3ubscao65be3jyleu1pp79w3abzx 27 \
-1422x47hr9osmcy3c0s0s9cx8fzyvzea4fazrartyixq7ef0rbu9ok04xs0d8mhp1dkt68hs5sdjt1c39c4uu4w6mc14lj9dzwc90ri5yr1ursw2xclc \
1y3rz8n1dbi9tr6g08rl8kzt4zufotr4n6fs8zn1ulrkmnp4e9lowoe23z23k7pm41hdca4htpn6689i6osbabk0qt80quwfrwgv891o0onky5e60j7d 2w3vor @5e,1 233inetcbt 1phojfbbc00 \
@1e,1 n06b8bgnl2gqm24sjy8 @11,1 nn2ge2xa5tad4j5mh9l5halh1yqgh0a7q4yyo @u,1 2s2nk7pyd03ikfsa1quw2oeedmp44zpefotqr8g8jk0 @n,1 \
3uetago7aui068ef290vv0z9wgql3jzn1gfrnv92ts0tbuecv11a6qgcisacjw7b7qo6lvue138czonpixcaqr3cdkhcg8lnmpaj28 \
wayb862ceku01ni53cfpm2t5l2gggby85xemu79l4zycygxwzc4ausitqtkam5zcjudivddz0no67czda3xg3k21rsp6nj4y0kkefap3fzz \
szqkre8jsuq56z70c5m8ytvlfdm1y1fxsx0xilbkc9z7drlcsz3caklsnrfld6fn4alaipf91e8bk1xh3p59o7jpyzu2ioz97md53vtdnflpts0 @f,1 \
542ogfrivkwmw4f2cy6i8vhlqdd8ccg26789bof8rrjue82u8mcsa2bwt4dn04s3g2km7gzmqbu9146qmfj8ki2zv4hcfcp3xnycrb9n1t3n9kgqpqqhz400 \
dj5ic9ynwfciusok5hf4sbazgr579f5f9uvcupxjwekra9szmnwu3ba0c7zad7zav3rvjv7bfhedo6npyv6bnz9ehev3k6fc5navcnt25j4i45lo493u6oe41v \
xaekjkig52znplnirpe1bq770ot4t5i2ymwxhp3m12s77huxrnfnjcjl0e3loz8wum67zfxf768jfy7kuzdhdj47y00zwk3omm4vx2tmvvcdmqkxgcq96q6ehqadmo @8k,6 -2aqjmz @o,1 -ghzkn \
tro8w @4,1 @31,1 @8k,6 -sm5vv @80,1 -30my43 @39,1 5r8bp3 0 @8k,a xvq13 @g,1 @8k,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 obx382wbua70mzrj evibrxqu4iiv7ssg 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg pcyiil @9q,3 47 2s @159,4 1h \
2s 47 0 @c,2 e p 2h 1 1 @4t,1 1 g50vqv @p7,5 @15i,2 3 1fejhz 0 2 9yztph 0 @c,3 @159,4 1p280d @8e,2 3cmat @r,2 1eu17 0 1 1db89r @9,2 28b1fb 0 1 a1dgj @c,1 \
7 1f0lxx @159,2 lcwfn @qs,2 1c017 7fx28 @8q,c 5 @s4,a @tj,5 @rm,3 j 0 1 j @13,2 gjdgfj @9,2 r @17c,2 7 @9,2 @uv,4 @v1,3 @u,5 @189,3 @f,3 @16,4 @1f,6 \
@ts,i @3,m a @159,6 4 0 1 g 0 1 cbhja8 0 1 47vxl2 0 @ly,4 a 0 @mg,4 @17i,c @20,w l 1bomeh gjdgxn 1 31jdaz 3b2ozj 1 3 @6,2 @19,k 1o41rhn @3z,1 -12n995 \
@4a,1 10jfv tro8w 1sncev @6,1 3ssl1r 0 177uq5 @8,1 -2yxkz @6n,1 o 9 52p7b vjf4tx i -dwrwd1ob jgvkbctc r 4pjjs4hn59d 17gtbyls18jk 19 \
h4hokk76lgylnr1d7e9rqvvxhnt3dhl z04ec7erlmh77y2uggesh2er5kwquw3k j 251tf806gf5b5 1l3rfh1njcs3k s b9b7w0if3go7puw9 3bixv5watj6l4s28 1a \
-6ff38y8j60khpm1gzmi66op3u12bksjf3941pr9 5w8bhvdm2dra15vd1ghu7i22pfiscnslyqanim8 t 9gynho4qcq6y9wmpygt7ild pq3gy6o14vzzpf19tji6giy 12 \
-9auv7nk8mnup3tqf30g0 7oj41zj4e52rtr8d2zgp 1b gh7g6mm0cbm5t2tstw1okqh3buwk9lcr6otz4xepmou2df sjqkaythx8qorcxds2qrwv4jt929v0art3dctpiv7uphds 1k \
-1tm3yppp6qbesi827w1s @6,1 13 -1tsc6citnlwvsg8rvs4255ohscqgmqrz0vsw 8mi1emg2fa0y9xf5hxrsgxnt63s8f7hj8z49 1c \
omeczhqn3gq1dgco2dmzx5jlutzz7ctlwyzpii0f991dat1euaupodwsd 1foq8cn8jo07u3qnhhr2l0jslv8sved4r87rtbjpxrhblng0y1owxw6bmu 1l \
hzx4kx5if1p6f2sd70m2pj0ul1afrd7mxvk @6,1 23 -l36a0holwipgpw836bpef6ank2zbdvi4kqo yi05mhs9p43t3polzr35vqn8of4xoty4zwh 1d \
v8h50l7bqh7b606s41crx5ckwa9qko84rsouqfdcpysupof4w1fp1y39f89w8wauknx 2qu7j5hzef5nzrcaf5e6mc3taee216zzh6etpeahpkg06ohyzft6dkp9u0gxtb0764cg 1m \
-bwl9wb60bpv3f9zk9f3flddl3za3qqkeitm5gp34 17inhc2f7850m80nqy0kjqfj1zvho5xr6e7pjx37j 24 -2n36aroz771amxsqvc5cr3i1hu7ubbez3xen8lxc0 \
dap6aoqn7hj6sg798e6a12qtlymedtbaycct33zat 1n 80n2yhyj0sok1revfi33adbfkekv3r3tfuwmvupax5kn65juhcjuxwuqmh9xgjfai5j5xqzkux8asdx1ihs8ibt472gstmiwgxz4 \
z00lwkrdvgoxxhwrpmdbs19tmdp58znwsto4gyybqau1i0omfp1b6fwk8ljy35bvffk0hrhuc9q1pwbnq5kbhzbbu7o031bam8l3 1w \
-7rss8ofo2o1fsu4yvas3952p12f2snhcn9c98v5h73runl0s6te0wklov9ervbrwfhf3odrnj7t9pjqr55crymxeiurojlo1s0 \
e0h24p9e9glbvsmgmswp01pl3nln7yxj1d434hqbki7tnso06a82c964p727pikyvc2eoe7lzn2sdpdwr5j41brq25jdvodqaz 25 \
-a06mrlxnnpy8o4v2junqsy4i2cr86li17q8qgey05p1ujwwahseypyi9es7yefkl5un1ilsb3gnti0g3vrunphm9x2vyxvzsw @6,1 1x \
-2pbut51gli56sb5jcgafyfcb3vxbkwd58jtzxhw5mn5wu61clfnor4b6tlf0hrlafp9wi7ikushjlqwk4zba601ob9qh053yiwg75zpivytc \
2zitwd0g36oomzq2rty40k3olqr42t6znd5k5dpwbc5kyio4ef81egjirek1h7ifdn01vbeu6vy19b0764k62qh8f17w4zyitcbu19e31b0t 26 \
2daw84d8h0ow4m1ckocclztpqkk3d79a7xr3395vz9x0istg9t1h6mpn0dy573l3d6ve435xuuhe108m8be0jmfzphuab7036wxbnnmlq03k 0 27 \
-3gss3w8mqatyfzs0aipcs1zoxi9c3xxw42bunl2b04hm484dpiluert3rqsiggyzrlnzynt1p4ej9vztvlrillk999n5brdj93sm2gmuyt3oaed728 \
5hcz53qu4mll8nd54f6o58pubbcnwhq7yag6bnrku1b5h765rkrfi6x4tj5j5mycmx4n0tuqn7f6hak8idgduyf3x57bb1ybsbi47c68d0ntggoncv @1y,1 @25,1 6f9u39mwbsd 3mefzvtc3pmo \
@18,1 14hevzt2ih4t0436g5hj4 @11,1 u5t59vh14snse0lq4h5kslrr0dmu1k6n1o8w @r,1 1zbk5x9yqo8qxlhfjh9znnpxgo0uzokwh5e23jnls0",
  "@k,1 6ido7p35dfh95mzi2x5dk9rh90d1oy5pndzuaypdykzhzdm4vy7tj2c4zqgsq5i5vvq6mo1x94ngmfk9iubvqsfex30ibxfrmou0w @j,1 \
3oyibh57ie6154a9vbdv9vgywpesfa1y5enc1o7dk2mh9s7zq5xk53n4qm6mssjd46w9ioqk3hnhvu3q3l3a4ccvyqppph47bjiem9u7mfj93u2o @f,1 \
crifastigq5fzv6rt9o401yju0a6yl7kv4x1tpn1do1sxgnkxz5enjak14iuzsbgdf3oje7ahty87jmb511xe4dorsxh314u7u0je2l6o644jtcf4dlwiw \
g8h9to63kmp2ro6th1wgx6ytnapr6lsr50lbaqfwucmiqmzj0bcd68on8tf6fh7bmkzv68hxo5o5qjtwkaq1umj3k68yh2u4teyg74yllx6lkdey7tpeuvryj \
15ng9zwgivbvs9og5bijlkaa3yro71vauwjyss1cghhstvsgaffhb3beotjjd7o7ioodvgssbcbg4ddk8cl8b4xi3dtdp93kroq16dfdjxmkiv7kopnyfjdj1lpibk @150,4 -dfy1fx @2v,1 \
-19ca5z @7k,1 2v274d @4,2 @s,1 @150,4 -98502r @8,1 -gqfnh @c,1 1kor4z @8a,1 1pouax @4,1 @150,a @cb,e 9q7q1edgog3u6616z 89i6jiqwqiahcbzsw @cb,4 @150,4 fv \
m8 57 4g 2p 5k @8,2 e9 0 1 2 1v 2 dgiikt @kv,5 l5m63 @1hb,8 2clvh @a5,2 9ysj1 0 1 745xz @l,2 8zuml @9t,2 i4eff @6,2 i4en5 0 7 l0xx 0 4 le1q1 @ae,2 2o8v9 \
ilsnk @c2,e @72,2 1 @78,2 1cxjwc 0 1 9qppfb @7b,3 @7h,g 16 1 gjdgxr @c,7 @1fe,6 1 1u5hvr 1 d @i,2 cuwwaz 0 1 3kvov g3a6r 1 e 5ighn9 @c,4 2 @6,2 @u,4 @9,3 \
@8z,j n @lj,7 @mp,3 @ma,3 @ly,2 k @6,2 5ighlt @6,2 n @l,2 b 0 @123,4 @mg,4 @ng,a @3,9 2et7g1 @a5,1 -8amzv @r1,1 -18dq65 @50,1 crldz @4q,1 3396h @6,1 \
pxpjf @53,1 -1pj71 0 o 9 @c,1 lo1ugc i -49nje3j3 8x0bchz4 r 7x9zhdrvftr exixl108wzk 19 5xl5jrfbhrqkuyk8eyv1xg7t8dtabfr a573gkfsz9p2v19199g05vsuhp7ybt81s \
j 36qvpe4fqif13 1xbt9qvst03k s 3w2i2nrivaemzbl9 3837p0ktkr7zc1s 1a -e4vw5mtp9gdesl7gcfd5ff9b5kn8uewcnpuxr 26vdfz1y3zpovw5iqj9j9el5bdlc0zxkdm3sw t \
1b52rwxxakcbj68vbtv9d9 ehaslimglxwdxegdjg6t5y 12 -10qjqnaimokrr4u1urk 4bnqg9o65cd7jntwhq7 1b 11nn8003bsjhvc1nt3rfd15d1bim21m1fnqq4y76gik9 \
4x3456srb301uuodmpkhjj3i6fc2i7x3kq9outzjsqcv 1k -1n8kvsyat1eiwo0bda8 @6,1 13 -nr905sd4a80j973s6cbbdlwv4z2ibrr6dc sdzxweihf4v55fkc7u6h96s4khoriribsh 1c \
2fqf4xh9l13w1eyno0hvoyagmw77p8s82b2npt5f5x3075ebwfmnu000 3uvbe822b4ccytrchebz5sxbskytmb50zj6xk017vd7w28w2a4cus3oh 1l 4mjghpa507pqcj5xclexdfb17iyf3x7nk0 \
@6,1 23 -kcx4qkovifqi8t6fa77lmchy5ptrjj32tc 0 1d 1ozc9awu3jtjr05svmtkr4au0l8ywncx9utw4z487afxcxttjytltp174wzfwflt \
7iupa7linjsqqz920eglsw73by9qg59g5bb3zp8woz5btmlb13zexus8lp622zki 1m -g79iyzz6gl7ki07yx7fhiu73e190rpa7szm29s 2d11190ln8lfqhuaxihgo8b9raorxb2gd6mj6gr 24 \
-q6a2g7nfcy3qch6klxjms2vogq74cnqd4cdgcg 1u4ssz0gu2oo8lvki2dkyugrl8b9pwlwq95ix11 1n \
m58rxig4jzoaee46e03dknr8m0i0a3slv43ujyrqvro97pystq0v895ca09d8nzxabq7hit5j4op9vqea3ulnrb1bhavyf4pa8 \
1kviire66zc6tjea5rgocjtj7dwci61292d17trbzepc7pb66mulyoefv8yhw86ky3znghlnq5nt3nyelbk4y0fc8ty4dwd2g0h 1w \
-15q6p1byx6nkq08jvhqvjzq5errvc48spai3k87repo6j5c2ktd607kfxngarkcfdnvrwgkgupkmhb2h9bqjtp34lj66808feo0 0 25 \
-cb1wqvq4hn44z80ifxym1ysw2mr3iwv9ctdzvsgpqqb6zh6rrz19aus61pgfihbmxqqkgyrl3qxdc2slxmcffi79t6kgeqyo0 0 1x \
-2vox383d39a4qaj2cx8dxgatm0q0veslpe788k93d9qewrc7dsvd1nuegmtcceumrovcyw90dd1b6mbwsqezfkjfpnhh45czqglm2gffu57h \
3dnuuzx53qtlor4eoyvkg5oexq61sfglev58f13a7vouabj9m26tm9u58pnbarhl3ht5gii4ucwtg3v0stvlaeh3rjgq9djezims250d36ft 26 \
3b9mowst4j2f4b24qay30g8m9u2dwqglxjh83w56jnwz3us7lckihafs0yszbqqsjko94wj6eupbzcc6gi75tszb0l4q9ipq49daxn697mrk 0 27 \
-obv5isodgwz1y1mf0yjfg7ab4svg1qli6w3z0ngqw4ge9swk78ri23dfhtx5u62rg0qb9xqqmnxubzbjgc36r4om4i3jfbi7eo1ijrmixrtey18g00 \
16d2c6y2vmlcf93cu5rvh5h7ozcvv78vu4ns4qzfl98w6g82s96anvzo8uk8t5vtc4n8s2yz1cc2h6b2grpi5mu1xdsc4xyxllbabee1s16lbdo6qo5 5f0gm3 @29,1 1k5lwqgebz 9ycme0o5xzpc \
@18,1 jnr4k4gx0485zuwjz0g @11,1 gz7ad4ej6hc03mg9xxqga81vn9geb8uce0w gj778r47io625gw4ile8pm6wb2tfh5h6kadq999 6iqzq2c8l22x9zcx2l8wqtd8mrlexi42c5wcfev4 @q,1 \
12ctpszmt6nk4fpfbh9yojinqopawdn3ydj0ek581t5xi8wondzj38g22go2wiyrfn1odqszd8kj33vh33koup8pcas2bh2ot8g0 @j,1 \
c041zannvt1awi6714c6wgy7rbtle8u2ms7j2mpu58mnx0knqubvdigxsf0rd9qsga36mf0srzhb5l86q34lualo8vn81ovbwq5bxo4l4m3474 @f,1 \
37jigj2c7gvghvenf5x0gm54wzeqql2uhxl03r1rbylw9u2i69mdynpxflszhumi34n50l9b5ebc5jcobumvqn9k23maggs55q4g4r548yggs9g0redos00 \
1agetk8tu40hqopckl4gzpn71fmch06sfcyombxrif2143lm55cvwae3raftot4zmq5b3jpl5nncy7ony6xaevs3ah4ro8b0lrr2obyporzfmlolqtz9bfv119 \
2za8qqvbkmx3zm73p2vbahg2ytxk8uxjj2jojo3nz2s9accftje2r90g0cobz528d3edfwpalh6x76hp5hdq7rh4e8jqs3t3h7lm1hepf5nfm7mac2m4u3uiz393b4 fv m8 0 1 -als7o1 @2x,1 -1 \
0 -4pb55l @2v,1 -1 @la,3 0 1 -3uju75 @8i,1 1zuw0p @a,1 -17ilb5 @g,1 1beij 2z60w 6zkp dpts qzd jr4 0 @ms,3 5n29 0 um1mv @1g,1 -13ho0h @9b,1 -dqgclf @k,1 \
-7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 9aor3rw0lf6bpax0x @4,1 2xq8qshidcmjnqsxx \
@7,1 o1dorx @ms,3 e9 0 @ah,4 1 2 @a,4 2v 5k 1a 2 73j00h @mp,4 6 hh7zx tro8w @ah,7 2hcif @ah,2 1gj9nt @a8,2 21u8z @a2,2 kjod7 @6,2 jjscf 0 1 hlev evu4g 7 \
11gdp @c,1 4 177pcz @10,2 at841 @v9,d 5 @v0,2 @7b,4 gjdgx9 0 @lg,5 @3,4 1b @a5,6 @19z,6 3snl0k @9k,2 55epv8 @f,2 d @ae,5 @9n,b x @wf,9 44ud81 0 1 h @8t,3 \
@wf,d k7z6a5 @35,1 -2bjpth 0 fhvb @3i,1 6uq63 @2w,1 w3e59 @8,1 6o5q7 @36,1 -deff 0 o 9 25hcj 198t606 i -2919x5e3 4nkmowm8 r 6joq6rmspo9 cgyix33aghs 19 \
2bov7ly3c3654tr82nsevzbc9dw59p jxfd9j38lsawcfjtl9x9gk28n9dp91c j 4c1a8jl3c3xjr gga6m9yztpps s 16o7x10l6lghqfia9 64e68z1tiiopv6v4 1a \
-qaa5bduaegg0dag7cwklijauldiyu3dqn1n nh8qeewwfdmtswiavwclxyd7equupcgsznk t 19h7bjy3brqsdjcl5t0i6e9 eq78idjiyljobefstbf3zgw 12 -mmuojz4n8nncxe4kao0 \
2qy4ws5zgktl55c56mct 1b wrdp2t3nptib0d3tw1p11opw8eryjh5ccjlfg7wt13 3x7hym4ok7qs82pxxc5ffemtmufj25qo9sb0pe4z814 1k -111u322qmidniszsxon4 @6,1 13 \
-4zwofyensh7ryqb87aevpgcj5szrm7hof7k 5zviq6x95s3a7t6brnbj3mqgoohl2smdkk9 1c 55wqs4s9qurt38ula64hbb8rdidock8gv4zknc9pe2xdbi67iodq8 \
7vuu1awnhk8222kl9s6zhfcyw3ucnrdaff99fmowwov9s27gdpuz9 1l 1yp3zfi5bn136eiddpxup7ba52x4ro64g ciitox8cuug8stl12x0l2vsmat6ylhgyl 23 \
-4e5t76xt0pmw79emyshtv7ckjamfdtfafi8 @9,1 1d 2jnk3lra264grvny5eetie0axakqj6vpbm0ek2kikp4yn85ekae6jsi8sp5yz13 \
afp563wpk9d6z79vd9artrbrqamn8l0rfgkokuii3yqy6l2aiaho2pcjosls48w 1m -mamjjl96dbwsfp7yqpwfnpglo9bu4stiv3jyo0 3agu1u2scyifdo7dhgd47xcfat769efz8cybg3b 24 \
-1bb9kcpzytrwhkmfthy564yta0i9cx94ceftyps 0 1n v190u34v4x7k1y77uv1kwltmtt62osiqi88y973e0b9j45tmfumrhm1rakkkj1aa8rmoqcdykpr68zoh50fbr372vb4 \
25qzi4ulg7mobnirx21l9goho75u0lj55uczpxov1kmc80tty8jjlxd4468xm8perynxco4ubijm7t1hhhzn77al1t2t 1w \
-4q03mza5wguez9nxdokmf9kvdanw2p64swuvbhhtmq9o7b1r26gnxug6mzapzvio976hngtyd6yxysdo88g682trdiww \
6h8yiejscmw0yykbr64rse1h0lhi1slfhj2z5t2l4pv0o2hhupmmts3cciqsuq48bvzs20eiyjmunf4gghyxllvr5f8f 25 \
-eo4ctgnlitprkox7pvnw3o7n242h6s0h0jf0a2rdtpbdgqcoeeya7zm1nccw4dix1n97wlc6auueikualw66gosu8 @6,1 1x \
-3x19zpr00ii0uqmwi4zi1ui2d38snykv473qtrni2te71ar1809dj6t2e2m0y68z5ol90vx8wl37vjmodls2vo9qp571h0p7s360 \
4jneihhtvb7gbqyll323n7n356s30coy3ho52c6v3oy24nh2rzlc6ksrylqarubmyj6c2km0kb66lyp0i9ibhaj0ovv5vazz6o6t 26 \
4co6642rfn94dnxnz68w8yifnkzw3qet8bq3itfvgcjb4gbb5ps5qpxqwjucq2frsxx3niqh8wn1p53you8q4zozvtm6j9nptpmo 0 27 \
-79bnq2uerotq5vi8smppuzsiqtpsnqhsbhpggvqomxtgxat6jaxvt2mrsoobxwq406j72dbsn0qxwrlo59vcn4j9jym82459akjwh2fi800 \
coh12esr8jd8vt0nzoq6dv2mok271wsntn7ee1h741k2blfumr70515ftbzes9zxjwnm0xd0byuk4yoh9lgfwzayj8nvl1rr2rj3fbcp5tz mmel03 @27,1 7eizdmhjpyz 15kj32aayuz9c @18,1 \
bnw602qfojzvtd086w3k @y,1 3gbsqycsujpou9dl7lk1ivziem4euz8u1urk @u,1 18ml145elmnjgmpudfod1o9kk2v1yagx1djrgy00 @n,1 \
3su4yq6qp6ydg5vub0tljpfpmta2skytk9sa1sahi363yn2jlyrh2mpizyujgmz682du1x1fb65x921lpp65z4fmvzs3k @j,1 \
gepduzl6jzsph6ag14ebmmy3r49iqrwt89cki48921jv25h6dvrpfzcwsidw6updlh2tudpuc0b42el9qvfj3ealtrcuozpca4ja58g @f,1 \
yjc4af4cleynnlh7sl8bhlgj5gp55srydvflbag3453c5yyop7oojivcnn1vdego7inpt9xv345cb80x1gtsf788y8h2vphsc62xnyj2tn9i800 \
55ms6ojzbbbl2s2zno0rzd3fj1s2eylbm91ig436vhini7knpf9gbyw31ivc68796mnlg30rtw6tf4p40uipx3vxwysct3orovcyvur8q7pthdq9v7 \
c1ib1ns4wrvb6tam8vv9hlm8y3u4xueor3jtd7tt0f3lv4csf23tg3o8pgvk96rjm5v404pc3qfxd04n3qfk4xk0xqzunnrj4u6r4zjwrsi2o1jv9a8ruo @8q,6 -1zuw0p @o,1 -52bghl 0 \
-zxg0d @8q,7 @qu,2 -1e0qz5 0 1kusqb @39,1 @8q,a 2sx4cd @s,1 @8q,4 @1o7,8 3lg966f487ikxofd @1o7,3 nchw1t @8q,5 57 4g fv m8 1 2 e9 b4 97 @8q,3 1g 2 1evb1b \
@j1,4 4 xoi0n @q,1 2 ecz64p 0 @8t,7 11s0d @1mv,2 bon7j @8b,2 7mjg7 @8q,2 20kp 16v7k 1 1807f7 @6,2 1di8l ilsnk 7 1ejmf @2k,1 4 1apqg9 @i,2 iolxn @6,2 \
@8t,b a @8t,3 @9,4 @142,2 3 @9,2 6 @6,2 arlnqp @6,2 5rrt5r 0 1 7 @9,2 5 @14n,6 @r,3 @x,6 @3,4 u @kj,4 @9z,5 9 0 1 cf51l3 0 1 448fbl 0 @ah,4 @9k,e @3,3 s \
3 @uu,2 gjdgxf @ig,6 @3,4 12nk7fl @3h,1 -hzlux @37,1 -5kba3 @4,1 ox4wd @3e,1 6rkgf @9a,1 yq7a9 @6,1 -3hflr @61,1 o 9 -1urrd rhzs82 i -24yzc647 36kz3lkc r \
mtwcoysk7uj 2d9vnul22aio 19 w9ygwba7q9h8k0gs0dh1wldf4j9r1 9ouc8ej8xhct8nnndgitnee5p4bnxfk j 1cwvbqvuruuwp 7cv0s51djdy2 s d8glds5f4k9kbfaz9 \
17sx22eh8ypt5pgjk 1a -2k6qdq26nn3hl34xch1khlm8pzdgwz5o5skx 1v733rc64hds0vd5v82z3w0jbg0w3rxhbnr4 t 97aqmevo9cw2wy4esempjch 12bva3qz7udskmua5hbp4qgw 12 \
-4lxbnn31qdnnlnixg0 5sl6om51vx67ht90zh 1b 6nb04gttw7qzkusihfzowz4fgtpkv503cuima8rgl d8a34cubraqevh8h1z1tfb2mzj97pjr9e6j810474 1k -1zmzw9okgpsvg71svo @6,1 \
13 -9ubsss9tl2rfiiu89qnyy4x5443btu47nr4 14btyo8jsryc0y7daffxq67j5imwew333437 1c ermj5pzvjs5kejolpfsza8ffi7aysedjtokfroiy85wf6t1lb7r1j0 \
uxljmmqkq2ozi8c87p2du0ne5iy4kjekirzqpwb0axktquezcajwr7 1l 7mfpx9qcpsyx74vi0jb1ufbgv3w40be3a4g 3czhw0pnebv02um3vabt6imlgjwp8o999c9l 23 \
-q8pg3m6ngjdj987kx7ah885j8git7wqycxs @9,1 1d ehxa9rpkff6r4rramxaxnigv538el0yslmcr3tpkta3ix0y12y82ejxgr0orp7n \
2dcd0q15hkef2ihojczvuwkzheob9ekev7bh2q558a5sr4klw1ugv3drdf1144ow 1m -9n8c7lcehp4ivdf0vruihspyw06hx14kwra5zla8 11dju3p2e38q2ugthxkqgv0xsmcpoy27mi4uvtfsj \
24 -7x5e99g5rvdmbaj687ohmz9l6p52l1ii2o2biolc 0 1n 1e2lzqmo1vvuwkteukonaqgn7ofw8klziqrvlrjpcavum1yesizwblhvvzim043ooiyeovqfej7b8brt1511g6zy25j7r4 \
53wl7phvwmm4slubbewttzy8rs5ry6p025xs6yv4z8t6sgqvr64g0m7wvjb0gc0ze1euolbbd500dj5u843r32j92s0til 1w \
-38y23ugh4yjey502n1ovcnk4cld1kyuktiqnks1i3c09ukympambc365uwrn0quc5c3f0liawhjwpeevqpex172t05zvnk 0 25 \
-powv2deoaak3woy9x47v6s70bayefvg1j4loq4oqqn41i56h9coxey5m31rhoep0yxomcavlffc8nsfeezg31mzg9og 0 1x \
-7ur5d7sh9k0idohc82115274315tg1r0c27q7yioprnjmqzkpmna63p9w904c6lcrrdw4p34c6rm3h6o8vc4fgc7b7op3gq5bmt222 \
7x8n1m8amvqvvcj67mdqdl6ei0vzoumip64tg2tkccxmmntfq2zbs7312mxfymzrywrh6jpql1t9ea3c09p50793rx6af4q0wbgsnf 26 \
8ydk25genhztk8g2okp1qo9wftarcq8scazize5p6ohbshvlg68n6miqtsdlbgpnagm4qr1bsaqartz2a15ga41xp4qbeudxa9moe8 0 27 \
-1eqnejxk3dpjnj9t1gf0k7dplyducbhg7pgacfkr56iujkktp4auh897lsjrf9zgvss9vc575c3iv5xrgjtkdvmnwg9lm9qncva9n0k0m0lerk \
221wb27geqyq7e1n599n2tos0f5efmdpvh8411z8fjuejbv1b8b8csqtmdxbq4eh229kcr6tqb6dbtsmawvctohd5uzosy2izjznuqbbv1zqx5 158zoc3 @25,1 5ap7rgl5fed p9ldqe8m0g74 \
@18,1 1ep4xe43apijexstatc @11,1 mgx3pf2buze52fzslbz4alodb2s7ma08gmww @u,1 99hbqhtkldg2onm5d9mrh1uc4r4jm6sd4gxfyk3y8 @q,1 \
1x2pffyvvv3qh6hwbabx5wzlnu923dyrimfkmxgrf8d2f8ctq0d7z8slqka0a2zvyet16lgwueirmipfblzwysvv9kniu4g \
2n2vojerjmkymg6e2jgksj24u0anwa7i8e1ltcxus4b7jjxt8ozrxed0cvn5bjnxbmx5q6kkv0lr4rd4038do2f19b23h1koartljt \
cxqplndcf42rsyh7aqb5lk3glb276c39xhx3vro3njhf3k6wsuvssnm6hxaemi3wxd6o8or0qrkb43atwprhf5g1n21gr2i2ref043c3k @f,1 \
50lcxu5nv0gbioc17ua3odhfmsc3zjfsw9zcafd2ofgs325i1bjsosccsby2vfzd40iam8h9uiq71u10paj3u81wgd0nafx67mqxspqhl90tdfr0g0 \
7xo4ckzy5xlr0cwdu0k3v9mk4sh699e3gxfq86fpgf5txy2o00nxqyoxyuho7pey4jbta7y9vawn3116cdq115nwcajnq0nf5y9967mjffpy06jmhnln \
hky0o44l73qql6l5lqzd08jzz08jj6t099ppbrnvv6gs75oo16ja2r9nla00m14i7wis58h64hfscw6twkltk1s8809tl1sj87tvj5xx6ry2hau5sguk3tsg 57 4g 0 @1xf,3 -4mwuf @kt,1 \
2l6x1j @4,2 @35,1 @sr,4 -br28un @6u,2 0 6t5w1 ntc74 @98,2 @96,2 @9a,2 0 1 @sl,2 2cjd @98,f 2wb20gkg5863byeh @98,5 @8y,4 @hy,4 1b @sn,3 e9 0 2p 5k 3n 0 \
@11b,2 2 1xakat @29z,4 2 d @29w,2 1 0 2 9ahzd @1w3,2 @8h,4 @c,1 @1dj,4 26jfp @bj,2 mwj03 @8z,2 68e23 @2h,2 fx3s3 0 1 gpk55 @3,4 b 5851z @ah,2 2bm4m1 \
@14w,2 @9e,b 3 @132,6 3 0 1 7 @f,3 @at,2 dpiyr 0 1 3ibncp @k7,3 evu4g 1 7 @6,3 @16h,2 @1yi,4 @14h,5 @14e,1e e 1 0 7 @f,a @1r,5 @20,4 @17h,5 b 0 1 b @i,2 \
r 0 1 8x @c,2 tro7p @n4,2 r @21i,2 1l @9,2 @f,3 1 @4f,2 b @10,3 @3c,2 @17t,4 @3f,8 @2aq,6 @3l,a @3o,u gjdgxv 5 @c,9 @2ft,9 8 0 @182,4 16 0 1 7a 0 1 \
gjdgha 0 1 3q 0 1 12 0 @1b5,4 c @r,5 6 @10,5 @18h,6 @2g2,c @2g5,15 @3,6 vee39 @58,1 -1zdubh @47,1 -4pbe3h 0 1pppth 0 60d5r @54,1 cnfzn @4r,1 -1xg4p @a,1 \
k 9 @c,1 wk10n4 i -1txat9xp 50v9nke8 r 2l5kz9fpwtb 47fiy5ftk3k j 1diy2lf5z sku497kzc s -25kkly2y23q5 nxdz6cw6dv4c t 2zthcfey15plsqzxagjp \
69srbz0sxurgoev07ysw 12 -6mk5bwyk4ww0uc0 1ooiebnlmnd9tnbz 1k -a3n48ps2nzmxmw0 0 13 -ayiadccxd9ojtzld7plkp91uixlm9z4 1ksoewljj3ol2yve2mgypyfjufz80du9 1l \
7alp1w9f2urgeudvdsjx3o5q66brk74 ixk4yv6id870zmgovhnknh6m5bqo4m3 23 -67s0npi7adzdccho1lwcoxwjba1osn4 0 1d -h7jzyux83jso9swh91oeu6qyw4s2q5xuhts9 \
2o10i8pwwx7ic6rwt4j578rqx7o4cyo4wm98e 1m -m7lnavyghf0nmx8qjlkxue39qygzeg07h1c 1c0i94cygglr63dyek9klmdvglu26hc2gb4m7 24 \
-2u4mxj0lgkxad2kx53d4jc6xi4y82760b1mo 0 1n -dgklz1vafrvaj4gaey0blu84w90hxhyh00ldx79c 2xrw0mto4ttr5lhjcqf7syyiogbx0liqmulkamf82n 1w \
-16gq826sfcn2n34qttlehbzug973n53bi58slbkgl6 0 25 -1559smvcvm8zq9gqmp2z5glxmrapzrbom3gzpcu34w 0 1x -1exog46jmg1g2i1olv65lu1vi631xka9kg2kitza6ndukm43fw1s \
1m8oe7wgr0capkbk9pcpsps5afxcg7kjcnhxt5abxmbiibiwz2kf 26 1lcg0j7pssuq4cchwyg05oio5tkzn9gm5p53sdk0ko6x3axjg7b4 0 27 \
-6bj6a68vhhl0wyfhaphrpr6e36r81hc80vpqkmgodnu3oqeo9la3sx3bwg b17ziaksbclyyhhioq02ysdfq1j5h7wav53bdshohb59czfj4pt7nf4vwn 1txcv 1uz9k 556v07uf twuequoi6xa8 \
@18,1 3naerkwtlctboetc @14,1 gjnx9tqbx89a9mbnoqdpdf59ke1wslj4 @u,1 d1nmalqkcwrwtx3l9u8znuyiczyva42xpc8w0 @q,1 1844ox8jtcpx2cg8tsbus3wynknzgkepyhgwelak3cw \
4uq16npe910w4oyot425e5cfvbs1cmpm1yhtffuzsuyjiykqx7p9 b5ta1salvx0jflqvk7leug0eg53yzluzulihxmscs063vguz4mqkg @f,1 \
thyz66y5eflu4du1ixxcytv0wr99t916cyizd5riyi8p2am1nf4qf9y14tdjb4 29esf824gkerd3w3xod558srxmjp9xxw2tewson0us213j7fees4wfatxlpw919kp \
58mabzsddubxcw8oowrqs5prxiq4a6bu1hziklfpcaywmp4qz5rt3jee51cdv49ghggm8 @op,4 -l46fj1 @2d,1 6jqt9 @88,1 -4nm593 @4,2 @2n,1 @op,4 -izinof @8,1 3z2tfd 0 \
-1wtqof 0 8gfkjn 0 @op,a 627d3 ntc74 -hh1pzn @k,1 -djv02j 0 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl \
rv0kwyj50m20e6lts 8tcbc57521uz40kjj @4,1 2wtc3xf2nakudswof @7,1 ovqiof @xf,9 2v @17w,5 1h 2s 1f 2 fda0eh @17w,4 4 @fn,3 98h8av 0 @9,3 @op,4 cq8o1 @i,2 \
sh5cv @9n,2 4oz6z 0 1 ajnl 7fx28 1 l5pu1 @c,2 aktwl @2pa,2 1o7c7 @oj,2 16ruv3 @i,2 2dhgkx @fb,d 5 2 @md,2 acu9ov 0 1 66j78l @88,5 @l,8 18 @9,6 3 0 @xc,4 \
7t31w3 0 1 8qaf0d 0 1 h @x,5 @8q,e w @x3,7 @16e,2 p @9,2 44ud7v @xu,2 j @xr,g @3,3 4160cb @38,1 -ifzf9 @do,1 28i0yj @36,1 1n858j 0 w4hg7 0 6nmcn @8,1 \
-4cqf @6e,1 o 9 @c,1 192rive i -emdrvro9 rtpfndj4 r 2klblc2qfcgp 56de13cvff28 19 9zgvo440qoxu2rcjl3beygt70ltb 14bpc3nm97ys9gsdqr3axap7vk5n28 j \
26h1iw02szag9v f0hrqb658x3z4 s 4ed4rrdtfyu925ob3 1482xyfn77hfar5kw 1a -esvbbtw3lxqsijtojtd0iff4q8scdqosc5 lrasotywxzkl1wawixv8m4su0v6fqy03y8 t \
4l2ve7blv1oe8lbzpfl0c6vl 1mm576q217ymeh7etd78ops68 12 -89pzagupiujndlfbpfy8 13doy1vu3yb0tpsizvnbn 1b dz7ymataehruu8j92fc4kokfz8mtyi7r53xbrw8gb \
1l2kb0dueymthho36xr6y6vjv9rj5mu56cofau9t9s 1k -entl9vjo87ia4apvnwn4 @6,1 13 -36i9oawrr4o9rd5sdnhp78xhjx4s1c5qwog74 3x5j3g2i2csr057qxpwgvsuznzg4e1qfsz75r \
1c 10ipr54godncbplnaap9qy7yfo2x82b2t0s5yb7ek5f6uej1w982o0w 1hg3l6w8xvgzu49pagoa64ieroqpv4c17jke5uyq6sdav4ixf2qsqg9 1l \
1ddeo4pg6jjrldr6upx9yry6kdmz6tnvgr8jk 95cwk1hu5hv30c62uofre7cb7ypm8s1ovm4pf 23 -6vulkrz0pooul01cwomvjkoch8fopxkjculfk 0 1d \
1tzvnfk5johiiiwpcjk694cg6bsm65jxq5yc1jrnvzsj6gtadqudy2xok1ilqgh 74okmvc1vyyslhkmlw8ss5zqbbq95rw2ybs303esehpmyt4bvfb40gx7k8ajmgw 1m \
-4398tj4je0v7fykberri4z42lozoae925shpjrdhc m50v59oyx75aoq9cuok93m9r3t25wcrmaw0gcin7t 24 -8w55lvn2bnkkygvr7hz7q16qu26450bxd87t210qo 0 1n \
qz6ilekf00122smwc8slmxx7sxl9nfp5d9lwk4fjnwl82jd9qo4ef2ksi556fbcfrb6t8yyfc12gk8meht2uqdwjdog \
1vcqort5uutj4xssk9nfhkc7obe4vd68l4rp3ii5nrmxo4kdndkor031lmihzfm96uh48ilt8ywqg97yvp792fxgt0wj 1w \
-1cfyosao7cafkkm2jnpiipaxu52mw9dwa5k3g346rv6vjc8730qn1ydj2mz9ba5mnplacwy3tsan1nab4uv39o0kvugw 0 25 \
-bftaysyd5tltnwn1wz0aa74wxdu58dk3hkeldd8xmxaf9ugyw1fomo8l4zh1tinn1b7lhb4ci1ata81ib3l4nkxz4 \
5m282bfhkkgletedosyagp0n0y6em3ipreb3ajigzawt0dp4y4q29094svjhyaurkjfcpjtfqwq7crnwn3lr7bsef2pl 1x \
-kni2ar3iszp8zle4acya9t5ayy5gp0w6047ir8fmqkk3qsyf7yz45b0v7faxv3khfuvhdl499pbjbe61pte5f3y7wcjp7duxwvh \
o58b9ae5wkkg8wg6vpbse6guymth519vtrv6ofbbtiwzq8kmlnyawy66ct3hjgjgncl3vyg14ws8dlxh8do65ol6fapornmryfj 26 \
m9cmrjdjomwj12ohfogfzux1ht8p630ihbw7k8wzin6tnjvofcs03ih4xf3qrp5tix1apj333o9d5q7ze4izgmaxdv3isdzo6ww 0 27",
  "-csag7qqmw82o1dj97u2hyev6f9tb04irg8o4cm0hmbw6hl0rdlfvfsieuhf4yclymhlfeml04yz99wvpo6gv31bqher11hcej1akln8pvk \
mew5ck11hcx31u3zfc2mnk2zg9yibeq1pm73ogevryafaiwb8smyt01va12xzq970r0fpduh8pwbsslfr67vzacsnqn04uai8suctkemtv mjdrfp @2b,1 obll5whvjhn 15ez48quzfchs @18,1 \
499rh0q1wznelnickrw8w rg2po4highl910i8k1ba6m0xnw4uqc52mue49 f9sgd1htp4bk9uugyf5cxcwxhijpq2lp2e8kjk 35uzb1dupbb1iylwoyd6fy1e5oq0uc3y1k02c2nvz \
15op7q76qrmmq3j02v3h5vkibfldbhet6ynoev2340 @k,1 2uk34y7o8w091rhh4j2raqo1omlscstip9zo19gzwx3y5htp57g61rdgq084i9abo1imjhnqgmytwzc9xreb95atw67ls @j,1 \
73v0v0tk9t4a3l01k3cnn2rnj8ozfnriuaxskwm948z4h52qpquwevvcrypgs41c8rbtef4wdeilleq5ksbqvwg65oa4vpu2tkbpla8 \
1v8og1o34g2r95ibya07vyo8yctviy8654ulb1d8nbuv9vkoxqdwwf05lu38tz6rl291b45jfq5ozedsb9innxv2dz7x0eiviqej2gp7whl \
53g0bk7okba9tayk4r8t6fvdjszul5phrvpabnb5j8dw5cmk5zgjn0cus8q7w746ij27s0061y26787uq8mgxxuiyuepgqmyrodiinusm1ru70g \
1zn2fpin2sxkxjov3y6idd40cqcefun5ptlkkgvxrqsiq8fusujtetgqobz23unnsbi89qyghlcmj40481ur4t3mlxx6yh8ezzfens5kegev41gi05 \
4qae7p7kpydbtm1iq80xdrh0tkrvsyrei5tp0b7pt7m28hmsb749gadah7b67hgd0kre4z1tlwdr5jwigiy61bhf3uo9ld6td0dmn347z43nlk4exe8q2o @95,6 -3z2tfd 0 -12ubrv @35,1 \
-1zjepp @21w,5 @95,2 -6jqt9 @33,1 -2nf8an @4,1 2s2pvv @6o,1 @95,a 2zigv9 @e,1 @95,1 0 @95,2 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 \
1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts 14ngx5dix46g3z7 rozkmnftnkjri8 1izrb9ovcd1r0bx 3j2yaab8l7r1lua 16f2u3 tro8w @xu,8 2v 5k @ow,4 1h 2s 12 2 \
5tvad3 @oj,4 4 xmuil @95,2 2klce5 @iv,3 @95,5 1dmvj @js,2 33g27 @jd,2 47my9 @8q,2 27ah @xu,2 18e78d @95,2 8vo0j @o,1 7 1qxx5 @16h,2 1ux4v @2oo,2 1agasn \
@i,1 @95,c b @1qc,6 5 0 1 a4i246 0 1 6evet1 0 @om,4 @8e,8 z @98,6 t 0 1 gjdgwl @x,5 @l,5 y y59rb @y9,2 7sm3l7 @235,4 2f6rl3 @gv,1 -1a3hv 9awbs 106sz9 \
@2f,1 cuqfz @3b,1 rp2ex @27,1 yqx1z @6,1 -ck5e1 0 o 9 @c,1 2anwk8s i -8tk1biof cr8swgrk r 1sv5qfds1qov 7lf7cb0h6g3k 19 8x0gjf5d6j1ef0l2g5mc0clofoq7 \
1a7vm00t9mt4b8e7oo61vnj3ivbxts j r343ic6lkzz6j 7lw1xibzi0u0o s 8zvwmt0zx32l37y3n 1ict20wk5iobst8u8 1a -7topcqru8zq9f20wpzuq7rvfbvkgybh9gp \
96rwr7akeb6czm80qxzecffek4e2r6opj4 t muzzkxdi6r92f1gqawgjj03 2stlf223xmoxkkhurv5qmku8 12 -win2f83r5sk1gr8dww0 16c2xjlgbqoyrzl0p9ft 1b \
28yaous0znsrwcd1hc71mt20xm4b2739w7dqg09f3 49dv3hkv1oj69juqr885hyau0mfld6sulbrgcnpvs 1k -ejdznvwfltc3dicwidc @6,1 13 -3qc2gmvsgw08lf20t2wvp8krpwfhqn4whds \
eh37cl1n77ev2h3j65larouj3k3ulkuhn0p 1c yygn23e2n8e0bik1xjwxkw4zadmin3dl6d86rzco6wwbm4gyisjk 1wgc65kdr4a2r52fym1rsixe8z1k4vrkim3mjlc87avm9nefgcg1b 1l \
g1zq70u073wrpe4lrcquvpiqkwrghxh4d1c 6u2igxxryei0o62o1wn232qf0ohtg6uebvbt 23 -1d9iyy17mpjbetc2z8xsj37qiyqvwp0y1hc 22fvwnkt1124fs5nb5xwe8oxl2vennjs8fj 1d \
35jfg0313fkgc6ps7rk6evat2maqhanwzrribpn9aafjmdkndnv0wea1sym85 gv0md8501kh9khpv82menhffbgrlz2xb4299hs0spqgxavrzpnnmw8cf48jxo 1m \
-2csont9fat61clkjhfu6wblr0oftuj7saohep3i8 9b30ovpx4c3fgikwxybje3uk7wtlfrq26b2rbbrf 24 -1yuhgp4opt6t2cdtib3s2gwg1mzdiecf90xhrz7k 0 1n \
hsm8yvf437zwgqhjorhw58juu876crvden1bpn62q0lt9pg1q6etkndutrhvvp9cww3xwwvqzkuyzhp1jg870oopog \
1smgy1ryzqmbhl61nop6mwrbspec1qhc8vtvn5scmmcqj2um9p7q45hg32ljah3inljydls0aa6j3v8szv9281p9gdd 1w \
-14cntoz71n5420u5iugif4p16yi8q9dws16uc3bbxe74ig56npfx4vozoyrij222vax8f20vciy7dej4ylx4v9jf8jk 0 25 \
-2pth973oruqmooawhosmaj6x4us7mk26uv57c8x9ictqm4xyzeth4owa4cetq8lk37hles9lafwsh5fdj64y914w 0 1x \
-x303hrzihzci6yz2csiml0owrsgskalh82ft1yhijfb6xzd3eku2s887x533jh83k74mormro05181g2nhc1zk320yq4zzdx22 \
y8ogd0g7hi26fkdp7dyi6b3mzuhtiy25nof0yw7p1emj2h2iavajflsvj6zpl4och066wkz2xa10dilywq2xtqk3s3e6yrz36h 26 \
zpkkdo8adqn37knmoxbmuf7hdsrw4xbu20060jd4vtdkzxeofrl5nsl31j9g0pvpajcizla99eklvzwv8osn285kvg2jy0xr7k 0 27 \
-bpenwxzutlxv24xqlwdakaiukosm8vslt4dhwpqn8ta8510l7qhttlz01ntutf6eglx463b8c7mpbrqhqpixzyozvmoawz9eufb4hm7eo \
hnpo11w4ecn1idals7ebogcbfnh2enyg2j2ff2301d903u6njal1o696i637r8vt4g7kvsfq8ft2shsozxifpdd6ss5uo7gsx24ij2dpz knz527 @27,1 1dat5b7x1313 23y81f24rsgzk @18,1 \
9piclzg0zs5rfk74ujuo @11,1 1ba7wv8fey8b2p5skb58vviwt57gchd23gj5s rx922n5rd0aadjqqtuym6bjonqgsbb66ix89xza9 6nduxszvlnab2t4op5tp3pxcbhleq6m43e9sk5ngg @q,1 \
ltcmmubp4hboa2epg7m0vq2ase52mwnkwo0wn07spn89rbbnlij7wwbmpk056gu973fsema0q7y85p41kshay9k01kw @j,1 \
dmzfm6dutvs5be9rds6flhrzyvsxngmib29t74tj1qgr3qkwqjs2mqcygyulbduu41ajyey7d91ao7omvdkgms06vr76owzp5z8xds \
1gz5035od71x4j3vtcm6z1d0yayf77zvc7l7a969043r0bijylvr50irjii9n9qnfdcmqndb6pbf8dhe2zsjb443kechk0meer6djl755x \
3m2nqxdv17eh3cj98w4rxd3psmq2wdbx5lz3ovzdqtpwosmiul6j648pv5h9fd483bo5uxpnbovans0dkypfdbaldhlcf8qxjtdbp3gbw10hds \
grt0zerr73r1xmsba12nnknkwrrkrbp71xndbpo7qaxiadxbg9r4ntfnbyiny3h2s2zq0u6jr1rxeyn7ov9lh0svje8db4uxwkvjezv7bdln4y3 \
12mzvka6cio2bw3z58qc09bnd9g9b3e7jboq637b2lmo2rgi13obc1jhku66vcqvab2fwnjenz7wqdq459e52u80ayncu2ul7vqwayf3n37qlhkszv28 @wo,4 -dmhhdz @2u3,3 2dinb7 @2u3,3 \
@wo,4 -2wcsi9 @37,1 -2hza9 @3f,1 2ejbbr @12,1 5x4d6x @i,1 @wo,a @82,e 4ihxrrg3x2bx705 3ugxv59749uqtj4 @82,4 @wo,6 5v 5k 2p @17c,3 @1es,4 3d 0 @h1,3 \
84rza3 @1ep,4 4 tqr 3pyj4 2 3fhdb @gs,2 @9,2 6 @qf,4 @f,2 8qsnt @6,2 1bmkmf 0 1 6z5hv 0 1 gn5l9 0 1 jl723 0 1 jl75p 0 7 3ndt @82,2 2cqd03 @l,2 16e5d3 \
@88,d 4 @1ed,4 @1e4,2 7 @6,2 z 0 1 gjdgnd 0 1 2g @c,2 q @i,3 @1oo,2 5 @6,2 @hv,4 @f,2 @1oc,6 @px,z i @t0,2 @w9,b @1f,5 3 0 @1x,4 7 0 @jd,4 t 0 1 28 0 1 \
9yvtpt 0 1 6khmxl 0 @2mu,4 1c 0 @2s3,4 @t6,9 4 @3,5 @t6,1e 6 1 gjdgxu @9,5 89oqgx 1 1 5ighna 1 5 @c,2 b 0 1 j @c,2 5p @9,2 gjdgmv 0 @2v3,4 k @c,2 h @c,2 \
3 @r,2 1 2r88tn 1 2 @10,5 @19,7 @1r,6 @1o,6 @3,14 h5x24n @8t,1 -2b611n 0 -dfwgp @hb,1 9aox7 0 fve4t @8,1 2vepf @bw,1 -3i3ud @2p3,3 @c,1 7t261w i -9ls2vg7 \
eyfgp4w r 1qxv16ndebj 419902c7ghs 10 bixbl 14cki0ne2kxs 19 6f9xt01g8ktnprvezlju7gv0vfkfvzr revpxftkdu9pncz70z3xq3pjjmes3848w j 80bb78r7dtvh 1zjlqyeuf8w s \
23vz2gf1hi4o6h7 nykbqklx6nl0w 11 -k4qi8ux43lz qmel1iwcve7czk 1a -1umvj2k1hxyt73awjidbv6ww63bv0p5aifcbl 4isanw13s1erkptw29ddufn4c0jayy74md0g t \
2hdtq40wm0tlqlsk6khl 1cjvkl85i4hd731fvqxle 12 -szbznqk78lryxipyvvjo9 5zscbic8gjx6nhiel3pb28 1b yahshmzxok7yur9zkqjm7tbudg03uj5clat1xhmbdf \
4kxkjs6dqx1wz66ha93jux54gxdsjq8t3gb3yexuuqq 1k -t7olrlpe9ulz753pc 20hke0sxd7qnpgcbep 13 -430ouh9ejcdr412ivupp8gcpo0vpexr5b \
an5o7dtv4jgrfa6147tq7px3qowiuwj6o 1c i4ax6lxl2u8nrm5myx2jdun4fexu6s8y51d1gyx9qluhke5g6yyw s44a9pghmp9bgvswhngu8nekcp5r0fg1h8oowzp6ygbg47icssyj 1l \
yb61z2fhgh0r8xdi2icjx1qsixwqo aw13rsh2d4u18a91tpd26u5od7o3u1 23 -eb1w54srf9u98p15e6gu2y1q458foxs h8pqz030qsnjy48bw15ogtqzkx562jl 1d \
bnqi2xu1tkw30edpn0s9sed9c4864mijfoe96qvczp28gg73nu5a8ikczjrke7r76 6qb48q0bm87ld0ym7iw2mgcxb7cbk1dr0f5jzph6zhzw2dtl4cmiy64h0w8kl2wig7 1m \
-920737bhji41ugsh2tyfilsdkvoc72800g580e5m766i 1dj8v3kzc7xj0mun4uh6qugy049k13mjbxl6u66tdb3o7 24 -eou9biniwqiwz2uw75716l46vo7zkhh1rrbtummrtyyk 0 1n \
9ycql6gb6zbq6i02ld6rr1hoglvvmp7k61qcj4j4ib5wa68if69ez7t23gzzsj9yignvzwf62wn9r89y2blkoxf1kf5pt9qxu4sx4ao \
py2qf05uib4uhtz5uzhg6hvsxj4vti8yl41nag7vu6k1zks7xqjceu1fo878mi6s5xh4a28j5ch774c5hji45vf5iwiqre06vyyspz1 1w \
-j9vqeodhzlffjze41j77wjfnoeub1so53lm2cowk63m00ds766g9f23f0owmvpz14becq61ugwle08rujw0d97nvslsw0xhxqhpzu2o 0 25 \
-we4ubax3pqh2fcdom88hn8rw5knttgbpmouok1nzpsci34a45ysh6ybefckznff4rk7qvtvqz1mx3sfc3z6qzjpd8btqgaz54plmv4 0 1x \
-34s8i7swfakcvz56fb99vbm7zukgd1et7ncvyfhgg45v0pf1qunkwnnmt16p7r9hbylvphu551muiok68lcjbczij4890v5n1lon4dr0cq0envjd00 \
3sni43ye1d1ckdx6sciybdfricwyqs8uv1vf3cbdwjmjmbtkhjnhmf8j48xby2tbezzt5co2f6vkcl1bbi2nbyk2b3dzieallax4u3bj8mthk4p23n 26 \
1hxv62o5eoo269tvoauxhpmfoxvmvesp7ms1iokboazwwktpy35o5x1vkj3maxs91vye0s3k9lmu5phxxag0oykvijkmcne3rf9ogsmhcp701da4i \
1j9wt61rxbc9xq9do07nzqvgdwbps86th0cpiqtomvedlkk1tcecshhlw1zq9qmdilu9d33o1agt9jfhxddlz6ajjgc4nmd6plt6elkfvehl9ctjv 27 \
-ndugii98f1v3tblfpav8n0pcnf4xstxgplsygu27zr3ycxtytggdxnet4o603f23c10ahezjyqvv6oxyhdwmwdnhvydxzmipdv354p6lv6rknp2wgat46ui \
17m9jmkmdgz1d21wcsfaxixf2su78y4vcpjs3hnah33i0rfwn748mzdxb4r56y4buxv8xqo5d1b9sqycmgpzj2j28w5bfvmuua8l062h2dc5fbp4gwlurf6t 1y9jih @m7,1 99sqla1n \
abuvon9nev4 @18,1 a56uhc6ej1gtnu3mrk @y,1 a8vjst4e0l87sgdu8mxu353pfqd96igw @u,1 rf3apb2uv73pyvqrgbnm0e3upn0aofv0hoktothqp5clc \
25u8790hjixejhhxhkygcjhneslengiqvrc4xvcnnijo5yqcnt7m18i4b0olpvikchsfcu6plg1flld0ggmichm9gkpk8a60knwwe5x3 \
1lgia2qp2lp4xgdfwr838432begnituq3f9bc1gzto4ucz7dj9omuj1ri5clxm3g7ibz8pb25wyu865ib87abtd5czip64fry93el7ke8 @j,1 \
2fm2qjboeywysmvoecd10spmager2ii71hmk1amo3lsbv4ci02ont928o61g81ujo6eeoi86ke3sf40c7reqeayhfmmsa1b7s66ghfk6v8l4z1ka9s00 @f,1 \
3dqv20riisvdhpu5ndgmd7lz7q83j9ofruamza6o9hw8ejh1u40hkflfdsobhr281gayyk03x1b2k0v4vhx4um2ukhyt72p10rxr5rabezsyqfzicrl44a74q5fk \
t4px0mdp8zu6ofyd2i9z5w7i7i9a89xtk0bq7yyvpy5iud6jqrnklodvxm95apyepou95mzlukhukzh546q9416bd2tn8spycilunktmpqfpr8d6119m234twaknud \
1ua0zvqej78j1seq0b7zxak8a6y4de19defeui72u3ck3q1h1j2t47zs2m7anjbtlfz2656dymiazrgko9p6i0fj1ew0iq4z3z9p6p9ae32zwjre37zbwltyst5mxneclxc @n7,4 -9nx6mx @1tr,3 \
-3rg44h @2z,1 g3ntv @2gj,5 -132zwj @f3,1 gdd15 @3b,1 -1cyp0v @c,1 9nxjbh @wc,3 ycp uv4 jkagd @8,1 @n7,2 @fd,2 4xs8q3 @6,1 -7zwl8p @q,1 -cebwql @1tr,9 \
9skochlgyy637q35l @1tr,3 cscwyz @16,3 @n5,4 5v 5k @1tr,4 @wi,4 1i 2 g2dg2z @en,5 3gum3 @1bq,2 3lgbmx 0 @9,3 @n7,4 jqdj @16n,2 bzvwh @ns,2 7nvzl @o,2 ws8z \
@ng,2 405kr @ns,2 k0s3x @9,1 7 1lxab @et,2 2btil3 @f,2 2btk6l 0 @1tu,e @n7,2 3 0 1 3cm556 0 1 d6rbs6 0 @mg,4 @b2,8 19 @db,9 4 0 @w9,4 ti 0 1 gjdg2v 0 \
@cn,7 @ce,6 @8k,b s @wl,9 @r,3 5ke7e1 @c,2 2qqtdn @wo,2 @yi,7 @wo,a 8amedv @3h,1 -29gfst @3g,1 -3segr 0 4wvl3 @75,1 fvprl @6,1 5p1nh @a,1 -ee09 @2dm,3 \
@c,1 11u4mpm i -26lwd499 3c47udvk r 1tzfcy60pxll 4cfs1zeeoq9s 19 1ve9n6ojvw56j4b3f878exwe26c009 gnypjk9l9s2o8otopmzbp7lmdtztkow j u9msfehe14e6f \
327d4lbtdt0ps s 4gtyvy43by0enquzx ki58xal0v94orpfk 1a -2g7wurwejf3miufwi88j70wyijmpe8vq48h9 26mwclexl5s19e8npghogowvgjg1mibkx1ts t pfn6axi8u3wnafszvlef99 \
gv462uhtss2tv1uwh2xb8u8 12 -di5kvpo7bcw21srydc 2tyzw8bzetwyej8yxih 1b gq093xda0pwz0cyumgif7tzrcotkoab5gmxyxkxxr \
20rfcvzz2r2dp2qxuz8gaqwwe2ouopygkdaoqbtv38 1k -14t098ixwjiosdyeigw @6,1 13 -54nxl1g4z5u0qeup94al84701fpmqysdukg cwkqt8r36nbm6zoudh8fs8t9b08twdfu4oh 1c \
6v2nnn4ygnx5taauxcfm4bfd57uhtrp46k2lic9djvnwp55kbh3io0 9wcdixpu0npwu72jwxa4jiwnkq8hed3c1cvsqb2oh413qe04ppbs0h 1l ym0jk21z6x80912zd358914teif34f3ls0 @6,1 \
23 -nij5tsrl34pcq66cxuipd4mlo8hscjd5hc rbt3u5tu1de0eszo34qc8zlq24r650xjc1 1d lc0ftnpvj1evvfwl69lcsas6y1hzs1pc6krhy4hshnlphhdqz2fqtgf1gypgvp \
7l9ghq0yvecu8pmif6ij5txi7bthqdv0bs0zltw60z3z5bukbovjuyzam66gy7w 1m -1zp5bn54ni6iljk4m84bzy3ue7eux0cgl9i0q7eo amypmoe6x2pwdjbmv4rjykkdm9tsvacnbnfua4un 24 \
-3b3s3lgwb9k1xqslnaucuoj5p664pxniw05b82yo 0 1n 4zj8kov52xhkkme21csnhcsouas2w8ndswrlorwelo8aaqzqfw4st0dbvta9npc63rrhf13bwxamy1bs2z26l9v33fmrk \
buves77mtx01mnd5ujlu16rh2c9oovomm7wvg2f1t5hp2tgogkn5zo7tpbw2g4klhra51bgj103r8353i9cyjs2sm5gpj 1w \
-r2bozzgcpbb4lwflr0dh5qikzxkkmy8yzkz6d65dur06dcmvyb2ynefzbam6q9lldbn0u6aiq57gi2zygv5t2l2tdfz0g \
zkm8clmwhr04vy3hjmti3kaf70t22n1vunqmc795fgh38ge1dpxhz0nh3zo7cdpsh9uf3ydl30b9o9fais2vnc8duge4l 25 \
-2nj2vel0dgj75vbmt5iedqzqpyjrm48ng3k3wevqgdp27vj3wt0wrjxjo5q839dcwr156a7uqsjukdhjl9yybkcgm4g @6,1 1x \
-msm8nmdfbejh6uih4ohes5bb99xe27sh7n6he3ipwby87gpam59gke72p35kl4pqe1mqg1dld6p1f0t9zilhxm0yjb9e0ib4m8f7v \
r6d8rmvwiv1nyl3s5qil2ntu7cp1gfe68isa4xkpezvligxz4lo18fdyuu0oxito7zchkwcnww5i6h92cnqgladc6db51mp3nzndr 26 \
8mokqq5c2ue5igdvxx0marme033tup9209bg7xqufthi4z14iovs33u5xl9tt6g992qy22eo32m8hmsqfachajstg7ka99u7494ow \
924ex7mmuacjzj19dwu70vxy2g8chh4q2u9fdn6wgzyj65nbpj80et4nma08b69w2ns5uys7yypu25r0s7wtj3gg24fpojkd7zvsl 27 \
-148rklc6jd6tmwex776a8l3ts90klkmf4tj6aksx0yigtggk4h4oypvbqha3o2z75milugydtnwyb4gqqqpccoc1b7xmgamhpxtawmcj761hc \
22bgizqk349k2kfpmciztsa6l74z0omm9qzjs3rnaxvsvoa3llyak9ouav4qdzgk6pvbqm0prd5htfpumd05gc02kc9utr772xn7lb0jhwy7h r8qdh ntc74 4yj4pftxx5z yri8fv79hu68 @18,1 \
e29tkt6o03ozr5fyb5s @11,1 7wq6hyu94cbsoo8i9bbct4azomccrdtm9v5s @u,1 5xf8p84hkytxcya1zixqukk0cgbu7ske9lritqmm8 @n,1 \
okoy13m0el8gwgrt4idrdvovouix3vqa1kmx948q76jsrxvc94hj6ascx34kxt4a2uqq67ysy4y2aatyj8kp0bnlcz0c1s @j,1 \
2i36dq7jmjru3olnw8tfehv2g39pfxp8kcdak3pxchh6zgbvz7ud60g589qqpeky2btsr4hrrfuq1daqa513fexcz1nh6reanipi1jfgg @f,1 \
5qh6hu7fi778x3u5d13bbew58yf4c34w7686h7iv9k6baerun00cnsqz550znstpbtyr6ei4958xvtksjpq921999k5qpvq54amkqolm6e3xrqf40 \
kb04srh4jmknkocwdvn0sf9hsjsfj8wmi23839lqgtt5d6l5s9b13ou51bnfr0ejjycddkcg7t99zd2blphk4jwf6nc62v0dpo2bygr7zy3no8q9o0f \
1b1wnghcimnit8cwsp7m5xq8umvjfg7t3vuh8e7q3xus4n36st1puwzj05sjalxps0atsu5bozpfu1tcgpv7whpgwjaouej2vy6pjjdr5u8h8f83swz7iqkg @9e,6 -gdd15 @6z,1 -24ene5 @4,1 \
-jeej @wl,5 @9e,2 @1da,2 -d9kqj @74,1 26spbb @1uf,3 @9e,2 0 @wl,3 @9e,2 7ga0d tro8w @9e,4 @1l7,8 1wdmj93whjrvmyql 17gag5ropafph14w @1l7,2 67bckl @u,1 \
@94,4 5v 5k @1uf,4 @8,2 @c,2 2v 5k 11 2 aay1gh @9e,5 24hk5 @q,1 2 huw6cb @9,4 @9e,4 40339 @9b,2 qcslt @c,2 3q5ib @p4,2 2ujox @wr,2 123bn3 @9,2 123bjf 0 7 \
apl7 @2k,1 4 16zl3r @f,2 257fn evu4g @9e,c c @1ti,3 3 0 1 89oqgm @vc,2 9 @9,5 @l,5 14 @9z,6 29f2w 8dvob 1 c2sq8c @9,5 @l,5 v @pj,3 fy00u1 0 1 74hd8 \
@2da,3 @9,1 lair3r @28,1 -15j2at @21,1 -4d89f @4,1 17rnpx 0 nrgxj 0 bfodj 0 -e0zpx 0 o 9 -1ger5 fsby7i i -4pqaq0c1 9qtlk6o0 r se302dexjsh 1cycen84ys00 19 \
mce0e6ra0xwl3r4lo5y25jrar3r0j 57qupszajsa24ivnnblmpk3cwty5w00 j 3rb75kyxii4wv ho8bbgu57bog s 65jt7koqdsxp7pkp5 jq8p0xvo985c1w5c 1a \
-c7ea059vlpiiv23u8d9rf1see2aoyfk40od 9ghgu1h45d38qt7zcpamvjwxg8gt9tbzelc t 76r53xmxzvt36cofjvwcgfp 2byzgsq6vmh8clgdih80ufuo 12 -3lmamubzewqikim8z5s \
9ehw1srxel0vbirflcp 1b 2afur0urber731fxul73oyos83ofyi8c24mr4hzvct 515ec434i8werxoed000ivt7vye5jxjh38h26mg3m3 1k -3zrchyta97nwh0ngpvk @6,1 13 \
-cfqr556ygqe4d1hwgpr145m95m74ycyla77k 2stdo8azxrtki8jr7ov3walkayz44q10gmreb 1c zw32r2hzba18t032mqxlufa5tbm1ynzzen3jore1r86nt4qzlg3dam8 \
25bubaor5z4oxkjeo2xtegnb5y7e5zesx7ao5dcbptvcnqtaxud0tmqb 1l 2zfqfxui5qcysmqu5nv7h5rfe2a8mqnn79q8 @6,1 23 -1wy735ipidnvmi5uc0itiyh9y9o7feawp2bk0 0 1d \
-18v25hjf0sahy4btc9zp2ejav8fzxj3bf0611ybklvjl6c2wxc3l7wjn0ntdou2r 1pdaszidugle5uu3ad6gfhvyse71q0yp2l5czjbwctmnfdt9p1ec80hlan346vspy 1m \
-1583e4ye90gz5c50t90i8t7h36bfqebwpf4pm63tvk 4s0g7fugdfj8jt9d74mkiktja6yyfkj87qlliif7bn 24 -r0cfbjycpph2epwpkwx583dzqkvss6cs6jj0v3ls0 0 1n \
2xn80oc65byfe5cjttptydts0en05dg6eydjroybz56yulu7sjowo9hwe3cz7i3vahsbx8q0x6sksrw5dpk4800yorsg74 \
8z58puxlcxfj1t8ga3vwkgx04c9vwtclf5y2tm62e390f9ejspqi6h56v1r0dmgd44qynrxq9wvuihef5uzzqzalvg28jf 1w \
-mtb9elo41yx1k9rksa6yyyf4lcof3d42thczvfz79kqjvwer62ten4o93q1dezbvf7xui013h04l42t2m9yx0q2yxga8zk \
wwv7ytf6bekxun6zp28zf210fx090bm6jlsycla8rnx1jyhclad6nqv15uf1dyc035ev36focckrvrsvlhnz2xew7aw7b7 25 \
-5xctnn24y342cy1ucd1cos1vswt49ciq9vh9j5t67yi6shdgrlkqv4jz0wymuvqn6mkhrd37fskm3a37c3nf9da22pkw 0 1x \
-f9j9w7velg9rq8ibmulvpixh7vovyo5m2pxcyhd8297az1eybd31a1c4xpbezerghva4wia4fv8eg8w0l8ms08pnnuove1o5m4echo \
gn5fwvxfpn2abhe7j2lclrlg9m1ciy17a3z8bdamq6a4k2jf9ujghd7hfdg2hwxoo1ut8dulmfie7h4n4t3wu1qvwf9rq27jhm2qb7 26 \
3lcnga867in54fpismettzlf9cqb8lsrebfuepcwaqnqlm266pg65ir4hkyseizh7ivjud7af82995fa90pjjix5c6uqav6mvrxhxc \
3btvzdl354m22aofwm49pybhnit2i6t1gf71nvgiy19840ia963w3h1hvvhm3kzjc0dd1odbivwh8p0xfd0s60cks31yceub3itcgn 27 \
-4iqfkao2s9kjv5hg8394byenxjuc2kic9vwzpf9jqaw3yglqrd3zlr63vijiqqtl2bndnv5dow6dvkhle8tt7hyakmx4pl94vu2srlakz33v9c \
7cmrpvkq15j6abony1xgxrzlggm68rv8vglq9zbexwdai8mjomgaoba3ngmiuwvtk7ipyiixezxefmrzn28a9uef7hvb1hvfdqao414kzboj4b nohxb9 @2b,1 smozm6e9vb 4u2442kxnnk0 @18,1 \
2i7k6plq9cialk9dsvls @11,1 lvmliqr27v5prjh554v16o8tq46lt908gluyo @u,1 1xgyyjlnw89swtm3rklvad55134le14oi62cykx7ytc \
2qqlnwg9iy7qtjxkz36qy9631br0r0yujmtev1ruqazr4nvg1rv3jz8l3hj945v009g8l9jb111qbnbemsgzx8s8olwolxl \
1do5u3c7m5x14tq7ho3ad7k0ndi6wtjf86u6isikj271yvscvg000pxerkmfhethmzm51gpd7e28pxtrdgqfrdgmodxxfv28 @g,1 \
dn0s82yzyrgnwc3gstgwuko3yu7xuss9mxkxe4xbmiegu3edhtvb0nawnwxz10lqj79ial9h1n2uhw0njqypz4idal9d6amtwaboj5pmo @f,1 \
jbgdsm0pnufh47kng69slt2kzw0y5spjlkrcdd5zw99mfx2v30kflsobm7qdlpkdnx03y1t9fvl1ibj1vzj8hg9fpz28ilvhwk0s3ubgl77pe0ikn4 \
48ubndr2fpxlxft9vt8uiarvsvp1i508kkolpm2d6awr85o0ri5wbxmrlciop7stdp2qakaqpg427q5av24nk5t8k3fsj8z3qlmwbdvoqh2qvgk25fvbb \
9b3bla9crtsufbauipzy4ubk3r21cgjgvxuwmqi8yl5mtu1eqgtd7wagseneu7y56g62i9t8pzyjca1x00fftajq09c3ptynvscnjfrbfunvps67kt5qjydc0 5v 5k 0 @1t6,5 1jfev3 @4,1 \
14pwp @5i,1 @wu,4 @1t6,4 5gehl ntc74 8r6t97 @6,1 @7x,2 @wi,4 @7x,2 @81,2 @7z,e 39r2d8bgdrz5t1yp @1t6,3 @7z,2 @7p,4 @hd,4 @1t6,4 @2lr,4 1h 2 4iai1 @6q,4 4 \
13fox tro8w 2 endyn @1o0,2 @7z,6 84v0t @22,2 5dlgl @7t,2 64pv7 @6,2 epmgj 0 1 90ujp @7q,2 3lxsl @ac,1 b 153ax9 @6,2 153bqz @ha,d 6 @7b,3 2 0 @sx,4 gjdgx0 \
@ga,5 @g7,8 1c @21q,6 @ha,6 d 0 1 dmml3h 0 1 2wqvsr 0",
  "@1nr,4 @2mu,3 @2u2,h q @16e,6 3 0 @so,4 gjdgvp 0 @3oi,4 7 @f,5 @13,b ahwhj3 @3q,1 -jvav5 @50,1 -zaf2j @3i,1 1hak2h @6,1 7dojt @4,1 59p8f 0 -1utbv 0 k 9 \
@c,1 cs33dl i -1fgtvtf 1w5si0g r 2ylh6mfzggt 8gcxjb7g0lc j x1cc3kl fw7807m8 s -lgz195pnzj7 nnom2ajpu1vk t 18f6fy2vh8swhn15fsb 2hwsebx0kqty1wkhhio 12 \
-1g4ty0qc3ib5z4 o5ulk8fazksswf 1k -1engxlycxzp1q8 81y76qt3nuxlmt 13 -bx3sc737rg89t0jgdzwzu3hhrj20w 6cj6ef42gpnhwodnrpi3yf95twb8yp 1l \
261efevnm7if13pe0c1ygx2lfv4buo 0 23 -27vz4o68ebjbugm80ohrzing2augao 0 1d -1fn4hjkg63uqny4t7vuq005ymwt7rh5pqy5 5pjxjkjrn7uti58zcu64xw74lj0msijpl0h 1m \
-1v6k7o7wgqw3rk8dtsqslenotfswrcl2io 153zibb5j1kkatulgyu0zku84b04k3pjilp 24 -1fvdlh2xj6s8iup6gnjdqa4srm7zemxq0w 0 1n \
-23wnkisp5kijkebjawit422k0pt2gmvln0kkh6o 5kmsw1kqc7ihzur3am0fuip298qiy39ofki4pre7 1w -2c024gfcfrpcl4ilty0mzjqa34bex49fo9yjxosz 0 25 \
-2bh9he19l5byuscp78nrap4bjvg5mbgx0js7xqz8 0 1x -18kcok1j2onduf78ajpdz0omah1ynecwzwe7om0uyao3rb5psd 1glnzbx9hmw1ppzibqrqml9c72xva5qobkzcukybll2omt7bp2 26 \
98yqu80mvlbpg7di7eujrxvdet2w23iluwemhj72pwcysgf0g0 9hwtvni7omsb56wt4c0b2u6pa145c1be3adtis73eazg49tm0v 27 \
-2761ps5lemvf2lkk1ssnbgyeiliv37p7w74x4vk1du3o70ls4y8tt3q2w 4321e8xnaf3nvhngspo3z12n5kpjauv9jw43o9flnftsdmu4np2bs5odj 2k0m9x @5k,1 zrg90h5 5vczaes64etc \
@18,1 1mex7t7tkofasxs @14,1 1opx4sn6ac8r96a0h368x15xz39ff9c @u,1 kzwhuims0spw7wfravig89qzm7qo3pfhdkw @q,1 2mfhcbar37km91isfivbfkcossipnozcj2h99iby8 @g,1 \
l65qeoxn28nw8hl77njyoi9p1ogmq033x49wqiqczsw338txgjk @f,1 b3n6r35sqfmlfv965ww39mtscqwuajuzix835sgjs1aq84npkk0koc09w6eps \
4vqj1fiwyt5pmba7th6f2rf2hxxgibqvh0ii3zp3v0yzc408alrf4ly7lo2iwxh9v b7gh4al09kpij17vvlf4996mm33vq9fts99w3ip570fv9ulurun1a13k1vbo8abq6bjls @gy,4 -j8r6zr \
@2j,1 5wstn @6w,1 -1ttayv @2l,1 1xnycx @gy,5 -254h17 @6u,1 gaqvb 0 -djf09 @c,1 ao58c7 @c,1 @gy,4 com1x @8,1 @gy,4 5x20av @c,1 -7ymlar @8,1 -646twr @1mo,9 \
4mkebiobzix69usz3 2sauw3gbav078m9ds @1mo,2 1ngy1d @fe,1 @qc,8 2v @15h,5 1h 2s 2m 2 hc641d @gy,5 agsu3 @15n,2 1bztyd @1dj,8 29j6x @gy,2 1gah4d @l,2 8usx5 0 \
1 aj3ij @8q,2 atanv 0 1 5encx @f,1 7 1dkq7 @1mo,2 2br0th @i,2 46qdp tro8w @15b,e @75,2 4 0 @3pn,4 gjdguq 0 1 1l 0 @33p,4 @48s,6 @11q,t @ha,4 @r9,9 @16b,3 \
@16k,4 @6,2 12 @6,2 2j 0 1 gjdgrb 0 @ro,4 j @23,5 @2vh,3 4 @17z,5 @16,4 @2vn,m @3,i e @2w5,c 3 @so,2 f 0 1 r9phd @1p3,2 zz9nu @3ii,2 5 @f,2 d @r,2 7 @4i,5 \
@2wb,7 @1f,6 @2wh,g @3,c gopkb5 @6q,1 -22olz7 0 181o9t 0 1j946f 0 42ja3 @74,1 1637b @9x,1 -qubp @2ev,3 @c,1 120x698 i -ghttcam9 nh0h70xs r 9p8deuun9y7 \
p5ktje6f5kw 19 253i9fjz1no1lwrlx5x1iivzg29j 8i5klf4wqnfoe2ztmy1rmz97g62gw j iqhx6dzkotqyz 3mmvzoprq4q00 s 6s2tre1hqa3do7hgt 1mbzf2t9tae7fmo00 1a \
-dkiu6eydl4w2nrty3suto9k42f9eaier5 ka8mmfn53v8nt5c9fublysh3ud7r3jc00 t ffepr8oy935p9cs0n28tjt b0ln6p0ew5fkvyigxsk527o 12 -c5ndr6vujdpdy9ngg00 \
2qoqg7cj0tmvxrc8wxwn 1b q4rw1fqittu0371yuvtnlkrm7zg2joppkuzkvl4d 2z9jrj1k6wa2sy7scfbbqsuwguoj9ssh8ej21ybyc 1k -131kjz0q2xjpky2brpc0 @6,1 13 \
-2ig4g706ovpy5nx7nnkulrb1tj2dhr8mz9c 6e1jidsl1zc0j0wym0jdvdxxu302sfeymip 1c 2qnbsasm9ji3h0z0vpahje5wj01nc051qn5g0slrrkzp83pc5egjk \
3svn0802k5j04m96o2lr2feutu7uw7hbd7ec1hhwxcnnxhf53vq6z 1l 530p3jgsnt59idbhw0tk7qek0tfxxpep3i8 1yagym7qflso5ta2kq5x8l9dc6x0uopkkvpn 23 \
-1pi98ycn6ey0o25woie796d84ao44tbkyi2o 0 1d 1nxzuxyez920atvacmhikp3yueu0a0nmyhj3pugovkrazyg1kxhmmpmlgdu7 \
hr8s34wl545j0f6xolcwr5kxdbduunb630bnoqb6esfo7prr61e1tlpa0s8i 1m -i0x9ofmfv7dstxde0zs2lx47iw257otq43nkhds 2q0qgsqyahnfhmivxurofs86arke303hdooppc99 24 \
-aazluczb5jdav23w2e7pxk1algmx52pbft12ygw wo8tlkzfhvt5viana9859eq3l6sp015sk88kg33 1n \
e57mg0e4yx93kvtek2p5vxzekqfn9ck37kmdj7m6c5puzn13mptclowlvyy45z6pmbcjizapikg8brmzjcw7zyregw \
xn653frxb4h8szg08qsu9ak9jixjujea1r8xvfm5lnhmjcc7chbw4v8vmp4u63adbu9pfnkr8u144m7jql94crv85d 1w \
-p8nv59p7jpu83d9kjs4tmm8rvzesoclittsxtr5kv51madvpobz42thbyk2h08rfothklu00nhdxno1vsm8ho3j7k0 0 25 \
-20hp4mjvb966xvmefxyl7lnfjgrlu8nvjui9x4nwhkewlmnwk0u0vshk92d6l6scrnwzvn7dsqf3ft983zet5eyo 0 1x \
-1no6537m1twjdshefv3gdfdv63hsz72j38dey7olqn3f2b0fk6r0mc4b2kistza9dlcqmywgq51htbjt0zgx0rh7y9r7e3cgkb3 \
1zglqju82xrwueko6jb123drod9zfdpmzu0ncg8i87ucykywpcul5sd4srh1q8vdear1hlqbpkdct5zsx8yhv4f0w0bcw2snaue 26 \
wire89k9fof723ulo7pfrspnmw4lxzarpt8r78mbhll4tlw4jxleswg560x6euc9w0wd8zidae5wqfj9o1o9r6uz6zzrde562o \
zqav9x41gvyf7ac39nij1ovu6mzpouthx0bo84943x6hahgcofakw6kedqiv4fop5diqsv5us6oekzwgmh8xk7ig05og1ebnf7 27 \
-2xfpikuw2q0servvj6wsbgacl7ety9eqzsfw5to1kh0bj0fan5ephlt8j1695bdf282glljcad6scmpirbocm8w358rbrbhcv8n6t05c00 \
5fns06halcn5wfm5yzn0jwyjcrnbcz3b8r5tvc4xfhs1essmoyfsuy1opmtp0g3hapwgwfeuovcztah6ja7lcfwgsr65dcuxyf5egadn4b 9i8akb @9h,1 hmw1ebed2fr yxqx0xox1r0g @18,1 \
ccjj9asdb7bi2pjln9c0 @11,1 15bztpfukwgoqx86vne0xiusw38qta46ycoao @u,1 1gu8s4pbc8hzvhgd73tkvb02d4cqkoiujvslnydq8 @q,1 \
jtj1thr6eh6exv32f914ejyju53bploa8cvchedrh25fpsak7mhc10rix3jwtk5x5rtr11apqnzf5hf9xbalb7japs0 @g,1 \
aneuxz98tbo216fysy8fzusirqzo9r1kfcfrehhe6y837z1926g4jpu0hb77ywq959igyk072t0lks68qm5zxfvrl88mpr0hca0kqo @f,1 \
f2xfrb7lfexr5onjcb2ldqef8yzru32aelws0960niovpdg8zo7lz1ln2mrfrrssjpjbh0g2zra1j2rrjaiv09581kdno8xlm7rw0i8g31vk00 \
hhue7yt0xu7tw9s4wu5kyt5k7l6zltjj92gx6zxqsa76rgxhcdfoffdd7z4kk6j5v43yan3ehyefdbyyye2cyisdgfosbv6u8odh7pxe4v3btbii1 \
15ajblk5txplo6uuulw2ih5t9nn3xe8munk0db4ifpzes4wtlfsnr5911698lng0pmoqjdptzlpzu36vo1gv51994i5r7f5lxfa9oqdxltje067ly4nrpc @cq,6 -gaqvb @cg,1 -2chqs3 @q,1 \
-2iax9 @3qz,3 0 @cq,3 -5wstn @8,1 -1sfpmx @g,1 egwu5 tro8w @to,a 23vfod @q,1 @cq,1 0 @cq,2 @1i7,8 2zh34kswwu6g84b @4,1 @1i7,2 ovy7cz @dw,3 @to,6 2v 5k \
@lz,4 @cq,4 2mvjq7 @1q9,5 xi0h @1q,1 2 10pqer @37d,8 45wsn @i,2 e4x1b @ck,2 ewcv @12z,2 95gb @c8,2 126arx @ch,2 3tfj7 @2f,1 7 6ylf bwo3k 4 49olv @f,2 \
lcbhb @2x2,2 @ls,d @29p,6 @16,2 @2by,4 @ee,2 @2b4,3 h @c,2 g1sz3v @6,2 hkhpf 0 1 1f @o,3 @26,2 @3jc,3 @2ev,1e i @2qi,c 3 @6,2 6 0 1 i 0 1 cbsnh5 @c,2 \
23senv @c,2 s 0 @2pu,4 @wr,4 @c,2 @1j1,4 @2r0,9 @3,3 @2r3,a @3,o c @c8,3 5 0 1 p @cq,2 2r88t3 @db,2 @39p,3 @4ou,4 @39d,m @3,6 kjqm01 @4q,1 -9fja9 @7p,1 \
pffod @53,1 1bzfmr @6,1 ok7kd 0 btsqd 0 -3ooh 4rgu8 o 9 pffod mx4a59 i -17etnyhb 2cvzuws0 r 2uvqkj7qund 59iz989f3uo 19 cw7uhavfv55frh9elgtk0azt3d1 \
1d7jcae8smmrz8nckscloa704tq80 j 79pppy1t7498x 1slsolz968568 s i5ri0cp0eezbs349 306iu0ga4tkqxs34 1a -sp1dco4l0ndwbwjsecjed6arew3ry1a43 \
11g8vay46c7eqzijzbgoyhpqyc2tcnh0xs t kbm7g7s0sinpvp8pusump3 6vdi9sa3qftid3uu0fayjhs 12 -3efs0w26kjzh1ouw14w 98e9l81j46gt90nynzz 1b \
2ishq97oo90itb0nztti3vamkavi7u85x4e3kzo9 5cor2jeynms42paj7dv4u9a2t0k4fgtyipeju21s 1k -3wxwco89s1ki72kxcow @6,1 13 -170d9x7z6o879fo05i7rrjdzcvuhr1xf08w \
8wkucw7d9o3lj7wh8aetrwiz3mpvm3pz3ht 1c 8n66jvaptxzmhap1zrmwx7h5xl0zbajnypx2fr1i68ag36mqj8fl hc9q27m9msrds5vuxm0efd8297lpc9m0p8mdlvpd1pc7plksbgf5 1l \
a6m3efi4gv1ui6eqk3mzazk11jgq79faio @6,1 23 -67hc4vvnenjghsauv3a9dnjplsfc0f86h34 0 1d -101uoaq89k5cw0h7evtp0jzreflilhfvfbjkgmhqf3udr73l46ekfqalcb1z \
64c0kae8pxsa9mtmeoxb81wcfaylunvzzhc37mqy7h20yr62rx65yxcrposao 1m -o641a4416wt0jgq2rqftoj4ra3tj6afnj2g8hs 2u42in804gbayf8s5lyeoqkq9ftrxedsl20vibf 24 \
-ug62wcpn6bqk6vs45rxwbs9o7qv4lpfjvvddurk 5a1kop7w8ad1e2dcefv1c1gkvkgez5ro76rmn38x 1n \
97qydw9ecd3bj0v1nwifwm039lftqy1vlvqfydyw4ae7o60h18j7u5cv5wqtrplnll93i6udzwn0gclsezshvg3cw \
saz9s5hwy2mysv6tpmd4hfcftcq14bfqdt09471k9jbj221cwus5pjacdp3byoohxwf5istb1efnyz8g6a2nhih37 1w \
-jbx4k8fklwyqi4bf50hf7hne220x5ip728oq3cgfsqcpgc9pkariv3w4b27dpr6gyku8fyybjxa08jt1i2xusucqo 0 25 \
-1f9esqellrfd1zsvo56osddb9ss7f63ghnypxnrj16c0ysoy4kwxt1m7wfcdm261qn0avqz70l3d0ncklxmjym8 0 1x \
-4cmi5857chxqtmvsublb1hapxq3cblh0t66yomdwi7a9ar52i2h8jeym7a8y36ab5y1ttvqee5a5p1wxqem68kte2np8ioe8 \
4tl6rvkebcc7ck7jxx30q5fkdjhzqwypy8651vumc0mwf8edoai1ksfqori8gk55x958qi0dtj83bhz7vuvuwxs8p0zavgpv 26 \
p1b0lgt5ce2qz1kg2z8vkuq06o6596d6ogio4co7o0f7164yceihk2x4zue748aogx5mw3hzfcoi9z1ai8oo74hy0p351xc \
osqojxrrc1qribd4ufuylcic7xfe4pj4w0vku9imadk26cc8m2ksomtiysbhslb4r0qyn5747w0h2kgjz9ozk96duzwes3p 27 \
-481gs6brjdfuofzmtihleg91dbet0c589e0u20db0ll94oy91ggbrag5h1bzjcw0yvyiymef674tthtfo6nqwaw7amgwitu2z4wudj4 \
6zhxoc1c5fns7m7x6jy7p02kkl7q1u1etvlmfb3bsa8ad06x7vwxt3sc15ug4hbhdyn1cick9piu2hl993qukgrygcohui6j2l342xf @1y,1 @29,1 5tbkxnoy1gb aj1yigiu7pc0 @18,1 \
2afxmmi1chplf8vl09a8 @11,1 20ic1kgci0kmns6f2yyeoco1t9agnb6y4oow @r,1 21mw822flcpr6jtkv6xbs1raslbjqafyshafbxyps @q,1 \
ckr04o56gdn7adiyin76jqfryst6lekcfvvk3443n0k5b1oty5fqga2vnfmk48o5me53yet64okfpl52yq0qi9mqdc @j,1 \
1pxm9gg0emu6avkc8sepagq9hbi2jozkm0nd53v6o2159m2v8l2docpop1pdfn7q6rhlpeibgn39j0yg2xm6ip4frmpdhp7u6sjk @f,1 \
ibf78hcjddd1dhasx1zs4trifzlnpqbppw7bh3xwduis0i5thus48lttdvt88rsvbs3h6phfw3mc6d6iy6cogq5mo8tf3kqsl0h04xibh8g \
3wjdez6qtjr7mhmsm342lxhogyyylwhlo5qsgq2rrybt6jlaiu3vybheb7iv9409yu55xnixldd92obb8bjesu5m2vfi3qxnvw9evrc7rze5pt \
8uglc8d5qgzshrc0jytma1vbgnqqbynh69zx1yrygkeklb1vhqudvuc9zmcrmdefe0nblij6emppj31sekac0yhws95wg2r0q78gaom299a6e2rhmo @yf,4 @1ux,4 17z7lp 0 -4977 bwo3k @yf,4 \
@1ux,4 yf1m9 @4,1 8b7501 @yf,b @cq,e 53wjxqyjiduzmob @1ux,3 @cq,2 @cg,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0245Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0245Rows : Rows :=
  SourceModel.build half0245Geometry HalfCapacityData.lines
def half0245 : Input :=
  mkInput 81 2 .bound
    (13387158421207074973177548688456142585768929536195520559055917048400795737993714627 /
      89004036995214988349365841385871428847900212708933673803750000000000000000000000000)
    half0245Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0246Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0246Rows : Rows :=
  SourceModel.build half0246Geometry HalfCapacityData.lines
def half0246 : Input :=
  mkInput 82 0 .bound
    (361957569426140704748766447668149190405061305379419870757788400896397554833 /
      1766169067784102892978396196865033761528309947089220000000000000000000000000)
    half0246Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0247Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0247Rows : Rows :=
  SourceModel.build half0247Geometry HalfCapacityData.lines
def half0247 : Input :=
  mkInput 82 1 .bound
    (1853826721223604782833884461115576864275247565324751246824353041224981699459 /
      11265033158563352682198112585370342375338668802761687500000000000000000000000)
    half0247Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0248Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0248Rows : Rows :=
  SourceModel.build half0248Geometry HalfCapacityData.lines
def half0248 : Input :=
  mkInput 82 2 .bound
    (550028115480665733674826834108756543929292575893637291357250976910365115623991 /
      4325772724236781942558556647851605405974664787988415000000000000000000000000000)
    half0248Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0249Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0249Rows : Rows :=
  SourceModel.build half0249Geometry HalfCapacityData.lines
def half0249 : Input :=
  mkInput 83 0 .bound
    (36685181391677454888809941841334141761404824555568397406182557696954094683510076017381 /
      196169594047364420749300295863601372189712240969187075984665000000000000000000000000000)
    half0249Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0250Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0250Rows : Rows :=
  SourceModel.build half0250Geometry HalfCapacityData.lines
def half0250 : Input :=
  mkInput 83 1 .bound
    (444303368145838848980468920324556107078771841441612541306027065663524056694936369 /
      2472334358505859767254526785810074023078661985170209744375000000000000000000000000)
    half0250Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0251Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0251Rows : Rows :=
  SourceModel.build half0251Geometry HalfCapacityData.lines
def half0251 : Input :=
  mkInput 83 2 .bound
    (4798268930658389806587527522225791324190767407147336383810393246321168199887614927 /
      28481291724543628974884467548415253789730391445203060957000000000000000000000000000)
    half0251Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0252Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0252Rows : Rows :=
  SourceModel.build half0252Geometry HalfCapacityData.lines
def half0252 : Input :=
  mkInput 84 0 .bound
    (24344332224043507227001368581421071 / 125000000375000000000000000000000000)
    half0252Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0253Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0253Rows : Rows :=
  SourceModel.build half0253Geometry HalfCapacityData.lines
def half0253 : Input :=
  mkInput 84 1 .bound
    (24079416089869417753378726555695793629553497393626223379794410988675173 / 139482594375808241572968432924861906623785683000000000000000000000000000)
    half0253Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0254Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0254Rows : Rows :=
  SourceModel.build half0254Geometry HalfCapacityData.lines
def half0254 : Input :=
  mkInput 84 2 .bound
    (55531259058182244058256421782896779862205007098538247260210265532688559 / 348706486636933578601114188851769357342232103750000000000000000000000000)
    half0254Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0255Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0255Rows : Rows :=
  SourceModel.build half0255Geometry HalfCapacityData.lines
def half0255 : Input :=
  mkInput 85 0 .bound
    (372000972401492267050656080979383871144401264436176727208119595571565642971012936019559 /
      1961695967937387593833968624700859505663571827948521477953995000000000000000000000000000)
    half0255Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0256Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0256Rows : Rows :=
  SourceModel.build half0256Geometry HalfCapacityData.lines
def half0256 : Input :=
  mkInput 85 1 .bound
    (2035396139279023380191750373191933059027377237333041203218675033516880223 / 11125504613276368930394361242839567363147959225468750000000000000000000000)
    half0256Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0257Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0257Rows : Rows :=
  SourceModel.build half0257Geometry HalfCapacityData.lines
def half0257 : Input :=
  mkInput 85 2 .bound
    (126194769472022048052450871339885622724988946502962659141522137782396261423167165693 /
      712032295961719911067120519673872254402239713398015304785000000000000000000000000000)
    half0257Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0258Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0258Rows : Rows :=
  SourceModel.build half0258Geometry HalfCapacityData.lines
def half0258 : Input :=
  mkInput 86 0 .bound
    (491529549417954634125074381572533890711053 / 2499999980000000037500000000000000000000000)
    half0258Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0259Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0259Rows : Rows :=
  SourceModel.build half0259Geometry HalfCapacityData.lines
def half0259 : Input :=
  mkInput 86 1 .bound
    (2045587509113156166865532206675618910820837852594729001755009105664277525878531 /
      11623549519693803933096682612657789474910314698017859750000000000000000000000000)
    half0259Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0260Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0260Rows : Rows :=
  SourceModel.build half0260Geometry HalfCapacityData.lines
def half0260 : Input :=
  mkInput 86 2 .bound
    (591463638320361750360140851199114081386082538927495457465021312525487 / 3487064862882270909180611472014960435396428050000000000000000000000000)
    half0260Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0245, half0245Geometry⟩,
  ⟨half0246, half0246Geometry⟩,
  ⟨half0247, half0247Geometry⟩,
  ⟨half0248, half0248Geometry⟩,
  ⟨half0249, half0249Geometry⟩,
  ⟨half0250, half0250Geometry⟩,
  ⟨half0251, half0251Geometry⟩,
  ⟨half0252, half0252Geometry⟩,
  ⟨half0253, half0253Geometry⟩,
  ⟨half0254, half0254Geometry⟩,
  ⟨half0255, half0255Geometry⟩,
  ⟨half0256, half0256Geometry⟩,
  ⟨half0257, half0257Geometry⟩,
  ⟨half0258, half0258Geometry⟩,
  ⟨half0259, half0259Geometry⟩,
  ⟨half0260, half0260Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0245_accepted : GramData.Row.Accepts ⟨half0245, half0245Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0245_check : half0245.check = true := half0245_accepted.1
theorem half0245_source_check : SourceModel.check half0245Geometry HalfCapacityData.lines half0245Rows = true := half0245_accepted.2.1
theorem half0245_box_check : SourceModel.checkBox half0245Geometry half0245 = true := half0245_accepted.2.2.1
theorem half0245_geometry_check : SourceModel.checkGeometry half0245Geometry = true := half0245_accepted.2.2.2.1
theorem half0245_role_check : RoleBinding.checkInput PartitionData.boxes half0245 = true := half0245_accepted.2.2.2.2
theorem half0245_source_rows : half0245Rows = SourceModel.build half0245Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0245_source_check

private theorem half0246_accepted : GramData.Row.Accepts ⟨half0246, half0246Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0246_check : half0246.check = true := half0246_accepted.1
theorem half0246_source_check : SourceModel.check half0246Geometry HalfCapacityData.lines half0246Rows = true := half0246_accepted.2.1
theorem half0246_box_check : SourceModel.checkBox half0246Geometry half0246 = true := half0246_accepted.2.2.1
theorem half0246_geometry_check : SourceModel.checkGeometry half0246Geometry = true := half0246_accepted.2.2.2.1
theorem half0246_role_check : RoleBinding.checkInput PartitionData.boxes half0246 = true := half0246_accepted.2.2.2.2
theorem half0246_source_rows : half0246Rows = SourceModel.build half0246Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0246_source_check

private theorem half0247_accepted : GramData.Row.Accepts ⟨half0247, half0247Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0247_check : half0247.check = true := half0247_accepted.1
theorem half0247_source_check : SourceModel.check half0247Geometry HalfCapacityData.lines half0247Rows = true := half0247_accepted.2.1
theorem half0247_box_check : SourceModel.checkBox half0247Geometry half0247 = true := half0247_accepted.2.2.1
theorem half0247_geometry_check : SourceModel.checkGeometry half0247Geometry = true := half0247_accepted.2.2.2.1
theorem half0247_role_check : RoleBinding.checkInput PartitionData.boxes half0247 = true := half0247_accepted.2.2.2.2
theorem half0247_source_rows : half0247Rows = SourceModel.build half0247Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0247_source_check

private theorem half0248_accepted : GramData.Row.Accepts ⟨half0248, half0248Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0248_check : half0248.check = true := half0248_accepted.1
theorem half0248_source_check : SourceModel.check half0248Geometry HalfCapacityData.lines half0248Rows = true := half0248_accepted.2.1
theorem half0248_box_check : SourceModel.checkBox half0248Geometry half0248 = true := half0248_accepted.2.2.1
theorem half0248_geometry_check : SourceModel.checkGeometry half0248Geometry = true := half0248_accepted.2.2.2.1
theorem half0248_role_check : RoleBinding.checkInput PartitionData.boxes half0248 = true := half0248_accepted.2.2.2.2
theorem half0248_source_rows : half0248Rows = SourceModel.build half0248Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0248_source_check

private theorem half0249_accepted : GramData.Row.Accepts ⟨half0249, half0249Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0249_check : half0249.check = true := half0249_accepted.1
theorem half0249_source_check : SourceModel.check half0249Geometry HalfCapacityData.lines half0249Rows = true := half0249_accepted.2.1
theorem half0249_box_check : SourceModel.checkBox half0249Geometry half0249 = true := half0249_accepted.2.2.1
theorem half0249_geometry_check : SourceModel.checkGeometry half0249Geometry = true := half0249_accepted.2.2.2.1
theorem half0249_role_check : RoleBinding.checkInput PartitionData.boxes half0249 = true := half0249_accepted.2.2.2.2
theorem half0249_source_rows : half0249Rows = SourceModel.build half0249Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0249_source_check

private theorem half0250_accepted : GramData.Row.Accepts ⟨half0250, half0250Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0250_check : half0250.check = true := half0250_accepted.1
theorem half0250_source_check : SourceModel.check half0250Geometry HalfCapacityData.lines half0250Rows = true := half0250_accepted.2.1
theorem half0250_box_check : SourceModel.checkBox half0250Geometry half0250 = true := half0250_accepted.2.2.1
theorem half0250_geometry_check : SourceModel.checkGeometry half0250Geometry = true := half0250_accepted.2.2.2.1
theorem half0250_role_check : RoleBinding.checkInput PartitionData.boxes half0250 = true := half0250_accepted.2.2.2.2
theorem half0250_source_rows : half0250Rows = SourceModel.build half0250Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0250_source_check

private theorem half0251_accepted : GramData.Row.Accepts ⟨half0251, half0251Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0251_check : half0251.check = true := half0251_accepted.1
theorem half0251_source_check : SourceModel.check half0251Geometry HalfCapacityData.lines half0251Rows = true := half0251_accepted.2.1
theorem half0251_box_check : SourceModel.checkBox half0251Geometry half0251 = true := half0251_accepted.2.2.1
theorem half0251_geometry_check : SourceModel.checkGeometry half0251Geometry = true := half0251_accepted.2.2.2.1
theorem half0251_role_check : RoleBinding.checkInput PartitionData.boxes half0251 = true := half0251_accepted.2.2.2.2
theorem half0251_source_rows : half0251Rows = SourceModel.build half0251Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0251_source_check

private theorem half0252_accepted : GramData.Row.Accepts ⟨half0252, half0252Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0252_check : half0252.check = true := half0252_accepted.1
theorem half0252_source_check : SourceModel.check half0252Geometry HalfCapacityData.lines half0252Rows = true := half0252_accepted.2.1
theorem half0252_box_check : SourceModel.checkBox half0252Geometry half0252 = true := half0252_accepted.2.2.1
theorem half0252_geometry_check : SourceModel.checkGeometry half0252Geometry = true := half0252_accepted.2.2.2.1
theorem half0252_role_check : RoleBinding.checkInput PartitionData.boxes half0252 = true := half0252_accepted.2.2.2.2
theorem half0252_source_rows : half0252Rows = SourceModel.build half0252Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0252_source_check

private theorem half0253_accepted : GramData.Row.Accepts ⟨half0253, half0253Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0253_check : half0253.check = true := half0253_accepted.1
theorem half0253_source_check : SourceModel.check half0253Geometry HalfCapacityData.lines half0253Rows = true := half0253_accepted.2.1
theorem half0253_box_check : SourceModel.checkBox half0253Geometry half0253 = true := half0253_accepted.2.2.1
theorem half0253_geometry_check : SourceModel.checkGeometry half0253Geometry = true := half0253_accepted.2.2.2.1
theorem half0253_role_check : RoleBinding.checkInput PartitionData.boxes half0253 = true := half0253_accepted.2.2.2.2
theorem half0253_source_rows : half0253Rows = SourceModel.build half0253Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0253_source_check

private theorem half0254_accepted : GramData.Row.Accepts ⟨half0254, half0254Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0254_check : half0254.check = true := half0254_accepted.1
theorem half0254_source_check : SourceModel.check half0254Geometry HalfCapacityData.lines half0254Rows = true := half0254_accepted.2.1
theorem half0254_box_check : SourceModel.checkBox half0254Geometry half0254 = true := half0254_accepted.2.2.1
theorem half0254_geometry_check : SourceModel.checkGeometry half0254Geometry = true := half0254_accepted.2.2.2.1
theorem half0254_role_check : RoleBinding.checkInput PartitionData.boxes half0254 = true := half0254_accepted.2.2.2.2
theorem half0254_source_rows : half0254Rows = SourceModel.build half0254Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0254_source_check

private theorem half0255_accepted : GramData.Row.Accepts ⟨half0255, half0255Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0255_check : half0255.check = true := half0255_accepted.1
theorem half0255_source_check : SourceModel.check half0255Geometry HalfCapacityData.lines half0255Rows = true := half0255_accepted.2.1
theorem half0255_box_check : SourceModel.checkBox half0255Geometry half0255 = true := half0255_accepted.2.2.1
theorem half0255_geometry_check : SourceModel.checkGeometry half0255Geometry = true := half0255_accepted.2.2.2.1
theorem half0255_role_check : RoleBinding.checkInput PartitionData.boxes half0255 = true := half0255_accepted.2.2.2.2
theorem half0255_source_rows : half0255Rows = SourceModel.build half0255Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0255_source_check

private theorem half0256_accepted : GramData.Row.Accepts ⟨half0256, half0256Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0256_check : half0256.check = true := half0256_accepted.1
theorem half0256_source_check : SourceModel.check half0256Geometry HalfCapacityData.lines half0256Rows = true := half0256_accepted.2.1
theorem half0256_box_check : SourceModel.checkBox half0256Geometry half0256 = true := half0256_accepted.2.2.1
theorem half0256_geometry_check : SourceModel.checkGeometry half0256Geometry = true := half0256_accepted.2.2.2.1
theorem half0256_role_check : RoleBinding.checkInput PartitionData.boxes half0256 = true := half0256_accepted.2.2.2.2
theorem half0256_source_rows : half0256Rows = SourceModel.build half0256Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0256_source_check

private theorem half0257_accepted : GramData.Row.Accepts ⟨half0257, half0257Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0257_check : half0257.check = true := half0257_accepted.1
theorem half0257_source_check : SourceModel.check half0257Geometry HalfCapacityData.lines half0257Rows = true := half0257_accepted.2.1
theorem half0257_box_check : SourceModel.checkBox half0257Geometry half0257 = true := half0257_accepted.2.2.1
theorem half0257_geometry_check : SourceModel.checkGeometry half0257Geometry = true := half0257_accepted.2.2.2.1
theorem half0257_role_check : RoleBinding.checkInput PartitionData.boxes half0257 = true := half0257_accepted.2.2.2.2
theorem half0257_source_rows : half0257Rows = SourceModel.build half0257Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0257_source_check

private theorem half0258_accepted : GramData.Row.Accepts ⟨half0258, half0258Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0258_check : half0258.check = true := half0258_accepted.1
theorem half0258_source_check : SourceModel.check half0258Geometry HalfCapacityData.lines half0258Rows = true := half0258_accepted.2.1
theorem half0258_box_check : SourceModel.checkBox half0258Geometry half0258 = true := half0258_accepted.2.2.1
theorem half0258_geometry_check : SourceModel.checkGeometry half0258Geometry = true := half0258_accepted.2.2.2.1
theorem half0258_role_check : RoleBinding.checkInput PartitionData.boxes half0258 = true := half0258_accepted.2.2.2.2
theorem half0258_source_rows : half0258Rows = SourceModel.build half0258Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0258_source_check

private theorem half0259_accepted : GramData.Row.Accepts ⟨half0259, half0259Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0259_check : half0259.check = true := half0259_accepted.1
theorem half0259_source_check : SourceModel.check half0259Geometry HalfCapacityData.lines half0259Rows = true := half0259_accepted.2.1
theorem half0259_box_check : SourceModel.checkBox half0259Geometry half0259 = true := half0259_accepted.2.2.1
theorem half0259_geometry_check : SourceModel.checkGeometry half0259Geometry = true := half0259_accepted.2.2.2.1
theorem half0259_role_check : RoleBinding.checkInput PartitionData.boxes half0259 = true := half0259_accepted.2.2.2.2
theorem half0259_source_rows : half0259Rows = SourceModel.build half0259Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0259_source_check

private theorem half0260_accepted : GramData.Row.Accepts ⟨half0260, half0260Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0260_check : half0260.check = true := half0260_accepted.1
theorem half0260_source_check : SourceModel.check half0260Geometry HalfCapacityData.lines half0260Rows = true := half0260_accepted.2.1
theorem half0260_box_check : SourceModel.checkBox half0260Geometry half0260 = true := half0260_accepted.2.2.1
theorem half0260_geometry_check : SourceModel.checkGeometry half0260Geometry = true := half0260_accepted.2.2.2.1
theorem half0260_role_check : RoleBinding.checkInput PartitionData.boxes half0260 = true := half0260_accepted.2.2.2.2
theorem half0260_source_rows : half0260Rows = SourceModel.build half0260Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0260_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0245_check, half0246_check, half0247_check, half0248_check, half0249_check, half0250_check, half0251_check, half0252_check, half0253_check,
    half0254_check, half0255_check, half0256_check, half0257_check, half0258_check, half0259_check, half0260_check]

end DiskCovering.N19.Hexagon.GramData.Block014
