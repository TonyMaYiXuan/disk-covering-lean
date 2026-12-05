module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block002
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4401, String.intercalate " " [
  "2s 1ogrgz3ag8eu 1 7eqrxh52gr5n 1 19t3giwsrxj6 2 19d2r4er7lxik 20 m4leelj4hs6s o t7heoczqxne2 2o ej2zznj7d790 o 3z0idpb8tl6n 7 j2vjwgcq0xnq y \
30wsiyc7ep5s 6 6lxsrpvwpicm v -hjmah7huvzl9 5i 18wcfutinczb 6lxsrpvwpick 1 0 3 1 0 0 0 1 17ziiqamva7m 6nc6ybajryw7 1 1 1yfoysbhir8u 58rxk6wzpt6c 1 0 \
jr2on5sj9mxu3z 3d6tldtgqao8yywcfwu8 1oh1ouc7w94g 1 7eqpm2y3vu57 1 19spyv1r1sxy 3 19dg46d6w1qp6 30 m4miozxji3hi r t7wfcl173x21 3g ej44a1xmdijq r \
3z07d6f9m1yv 8 j31rjnkd9ogv 11 30vt2ofuvy03 7 6lxsuey26xp6 z -hjmakvi9cx65 6i 18wce466tjab 6lxsuey26xp5 @18,8 17wgbg4uwhbb 6ngudjcauutl 1 1 1yek6xq0hylh \
58ui8ixsqyb8 1 0 nku1bv0na5y5vf 12s3pk9ffm4vo5eo53b4 1ohbwfi8clpy 1 7eqnaqmmabw8 1 19sche8w6c26 2 19dth975d9171 20 m4nmyvmqgz88 n t8bg03a4b1zd 2n \
ej58jxmtceag n 3yzwcucdt2y0 8 j37z712za3sv w 30utn0m8pv83 6 6lxsx3gk2lgd w -hjmaj0oort1t 5j 18wccdvjnrls 6lxsx3gk2lgb @18,8 17tdxmh81ql3 6nlhs0ixpseg 1 1 \
1ydfepw9jsyh 58x2wjlfu9oo 1 0 21e65lcnt8bryx dgradj9ux6ozvvldrncw 1ohm3wo7ahen 1 7eqkzet00qsc 1 19ryzwhd9xrh 2 19e6ukux59leg 20 m4or8wlctp1o n \
t8qgvthtuba4 2n ej6ctylfp43w n 3yzlciiqxr5g 8 j3e6tom2h547 w 30tu83ytzs71 6 6lxszyiqpxyg w -hjmaj2arx09h 5j 18wcajcrv7bk 6lxszyiqpxye @18,8 17qbd7x5opym \
6nq55qv0ghn6 1 1 1ycam4te7nv9 58znk8w5hy5a 1 0 4vn3lsc4x6d4z @18,1 1ohwb87r9knw 1 7eqio3ui6e3s 1 19rlifwe0bi0 2 19ek83857g85y 21 m4pviwesjh1p n \
t95hxdujsjqo 2o ej7h3yevew3x n 3yzac8pe0pli 7 j3kefus9lvi3 w 30sutx3mly7f 7 6lxt2y87eiqd u -hjmaj0x7bm46 5l 18wc8lu10u8w 6lxt2y87eiqc @18,8 17n8m71m19kq \
6nusiqd364i3 1 1 1yb5t6gjyysq 59287mu67y27 1 0 1raaaguvwk7h8r @18,1 1oi1etyehccc 1 7eqhigoaz6r0 1 19rerpy88n1g 3 19eqwx0xv7ep6 30 m4qfnw6w0z01 r \
t9d0igwxrq25 3g ej818y6ywe29 r 3yz4u4gunpr2 8 j3ni8qyg4brf 12 30sd53e616ao 7 6lxt4hwturq6 y -hjmaj2gwgmxt 6i 18wc7lw4gyf6 6lxt4hwturq5 @18,8 17k5oif1x6j7 \
6nzfuz1pxawa 1 1 1ya0zusw96xo 594supfqhzbf 1 0 3lnl8i8yn0p1l 5dwijtb562oecr1cpgjk 1oi6ifqxw28z 1 7eqgctdzfbe3 1 19r80ydc09wa 3 19exluf08bfmm 31 \
m4qzt1fwfgi3 r t9kj75xgow2q 3g ej8le3fzavkb r 3yyzbz5rbcil 8 j3qm1b1q0cv3 12 30rvghcjlco3 7 6lxt64ghizpa z -hjmakvg1f449 6j 18wc6k3pqr1y 6lxt64ghizp9 \
@18,8 17im55qwmzlo 6o1ritc634sn 1 1 1y9gl1z8ryb4 596364hf4hgz 1 0 gd7z9vvqy96ys87 qxikr2jpuddzrr6rjaps 1oiblx6a93hl 1 7eqf76zmqz1p 1 19r1ab0399g0 3 \
19f4apljgdrbp 31 m4rjxupdxipb r t9s1syazr3wd 3h ej95iwpgsxrj r 3yyttxjtqg1s 9 j3tpu6j7kxvk 11 30rdrz8zuwqg 7 6lxt7opd8so9 10 -hjmaj18e3h8z 6n \
18wc5jsqfqmg 6lxt7opd8so8 @18,8 17h2k4lgjwmv 6o436gxgs2qa 1 1 1y8w65tkfuz4 597dhgp2tjc3 1 0 cil03nazczgzr @8k,1 1oigpeps6zho 1 7eqe1kgnfc3p 1 \
19qujlx5m4uu 2 19fazogb951z3 21 m4s42tom49lq n t9zkifyobr2k 2o ej9pnvoozony n 3yyobusx7lyt 7 j3wtmplwh85n v 30qw3ouz0c27 6 6lxt9bvv14kl u -hjmaj16qrj3m \
5f 18wc4hll0trf 6lxt9bvv14kk @18,8 17fixes4ruo7 6o6etxtoiat7 1 1 1y8br6bresq3 598nsq2qna9d 1 0 1fzpo75fgt8ua1 @4w,1 1oilsuwd6oh8 1 7eqcvy52wux1 1 \
19qnsx2pzy9z 2 19fhop1o85tpj 20 m4so7sjwwr2c n ta739gnfipga 2n eja9sujzs64k n 3yyitsic5m3l 7 j3zxf43ra7r4 w 30qefkxs3mpf 6 6lxtb09yqoma u -hjmaj2dm9m6o \
5e 18wc3ema9ew1 6lxtb09yqom9 @18,8 17dz904ba0y7 6o8qh80vrxwo 1 1 1y7rc3hpuiws 599y3wmfnv2s 1 0 1ivwn65o9q3s3 @18,1 1oiqw9ncr00o 1 7eqbqc1j6hxm 1 \
19qh28kcmtag 2 19fodra3nk5u6 21 m4t8cr0n7850 n taem1wevoghk 2o ejatxt0q2n78 n 3yydbqqz629l 8 j4317ef2juek w 30pwrnf2brqa 6 6lxtcpsim68d v -hjmaj1ign49z \
5j 18wc2awvksxf 6lxtcpsim68b @18,8 17cfiwfcwn2v 6ob24bj533ms 1 1 1y76wxbbwog8 59b8f0c6xe2z 1 0 16y8kbakwmu31 f5cp686lac14dd1jzls 1oivzlkzbhz2 1 \
7eqakqhauf40 1 19qabm7xbg5x 3 19fv2tc5c1far 30 m4tshjlzfbp7 r tam4tpqene13 3g ejbe2lm2aqrf r 3yy7tr0lop68 9 j464zrw78scx 12 30pf3v4ywq5a 7 6lxteetdeamp \
10 -hjmah9nj0e02 6m 18wc17iw37la 6lxteetdeamo @18,8 17avr3ilcn48 6oddr8cixucw 1 1 1y6mhnshqrte 59ciq181hz1r 1 0 7m7m3nmvr7zb4v 1ch4mybsaio3l6rc6d4w \
1oj12z0odfwl 1 7eq9f4h4ar94 1 19q3kwbqwwhb 3 19g1s0w85vbhe 30 m4ucmnefjxjd r tatnra7u7ta1 3g ejby7peifcll r 3yy2boncr4od 9 j498rllqdtxb 11 30oxgbps96li 7 \
6lxtg8e0au19 10 -hjmaj12a2o4f 6m 18wc0176uo9p 6lxtg8e0au18 @18,8 179bxl7b5fke 6ofpdyh3u77f 1 1 1y622ax3i70x 59dt0za0fp80 1 0 kl5jpr9rhjzx \
4uigp16fg9lyioc0mww 1oj669nbydzs 1 7eq89j06p3vk 1 19pwu8l4gbjl 3 19g8h8acjzo9u 31 m4uwrlcnmu2n r tb16o8qhefvn 3g ejcicncqi94v r 3yxwtoarq8tz 8 \
j4ccjifi11lt 12 30ofsxj9z245 7 6lxti1h9dqg2 y -hjmaj1uejr2w 6i 18wbyv6pj5zr 6lxti1h9dqg0 @18,8 177s2darola6 6oi10hwya61u 1 1 1y5hmup1c7n0 59f3bui4snbe 1 \
0 aulk7ns7l2af 6252vah1bc0g5cf0sn4 1ojb9iwa7ld1 1 7eq73xqur4td 1 19pq3l44gnx8 3 19gf6he1512oj 30 m4vgwj3l6orh q tb8pmp4i690g 3e ejd2hl3o23tp q \
3yxrbofeyfc6 8 j4fgbaswyoh9 10 30ny5psepyjx 6 6lxtjvr1s42i y -hjmaj2twj8kp 68 18wbxoerrxcl 6lxtjvr1s42g @18,8 17685fm75lak 6okcmuo4rpj0 1 1 1y4x7b47dyr0 \
59gdmmwfmviv 1 0 3rvwxfnhuz37ej @9s,1 1ojgcqpk0osv 1 7eq5ycpkox45 1 19pjcxzdpwq3 2 19glvs4oaj00u 21 m4w11gfczdua o tbg8mkgq8fem 2q ejdmmiffuswi o \
3yxltp3fpzio 8 j4ik2z0izcd7 x 30ngioff34ra 6 6lxtlr51co4c w -hjmaj1l695kb 5o 18wbwgwvw77e 6lxtlr51co4b @18,8 174o6ryslija 6omo90qpsr0n 1 1 1y4cro6hsgzb \
59hnxcgy0fia 1 0 1xvzl9esz3ovdx @18,1 1ojlfyo04qln 1 7eq4srjg05iw 1 19pcm93lisnh 2 19gsl6l76yf8w 21 m4wl6jkxsf7b n tbnrq6w2uel4 2o eje6rll0nu9j n \
3yxgbolebsib 7 j4lnuaohy9uj w 30myvurty77t 6 6lxtnphl76jq u -hjmakvradgsj 5f 18wbv7i7t1uk 6lxtnphl76jp @18,8 17346e5purhq 6oozv04rv6o0 1 1 1y3sbxvsomh3 \
59iy7z7ozcei 1 0 ggfz7oagx7l1bc7 @18,1 1ojqj28x2xu2 1 7eq3n79ed0es 1 19p5vogbthiq 2 19gzait6wnfzo 21 m4x5baoawsi6 n tbvaqvm4tp8n 2o ejeqwcods7ke n \
3yxatrt6105k 7 j4orlxsv2deo w 30mh9518h7um 6 6lxtplinvqy7 u -hjmaj1zfudli 5e 18wbtzlfev2f 6lxtplinvqy6 @18,8 171k4a03krr1 6orbgsudgvda 1 1 1y37w48076vy \
59k8ij4plmtl 1 0 86e4ij7xvjzt @4w,1 1ojvm7faxeez 1 7eq2hmimv436 1 19oz504r10yc 2 19h600o1hd2rh 21 m4xpgdcfkl7t n tc2txgvjozfn 2o ejfb1fcig0a1 n \
3yx5bsad3clf 7 j4rvd0o1krkc w 30lzmo7m2m7z 6 6lxtrm7b5va4 u -hjmakvop9rfg 5f 18wbsooh5ts8 6lxtrm7b5va2 @18,8 17000fb17pgj 6otn2evl3ms3 1 1 1y2ng770gtdt \
59lit080xauk 1 0 esolsjrkimp0h9 o8kbh5w59c1sldo36kg 1ok0p6rmwn3l 1 7eq1c2zvyg25 1 19osehzdp72d 2 19hcpecy6hir2 20 m4y9ky632yne n tcacyyifneld 2n \
ejfv6065ydpm n 3ywzty27oksl 7 j4uz4mqjk8ol w 30li0a2v1hqu 6 6lxttiv337h0 u -hjmah9003tuy 5e 18wbrgd17bsm 6lxttiv337gz @18,8 16yfutvl06p4 6ovynu8h99b9 1 1 \
1y2306spm0mm 59mt3eho0c1i 1 0 j71d85478ti8m3 @eo,1 1ok5s96cs7ko 1 7eq06ioergds 1 19olnu7k5y2b 2 19hjezmmgflt8 21 m4ytq0e3f3op n tchw8j65qqka 2o \
ejgfb2e6aiqx n 3ywubzi9ru1y 7 j4y2vgr1t7e7 w 30l0e634lyvp 6 6lxtvlw64s9l u -hjmaj2nlwjbt 5f 18wbq3xktplo 6lxtvlw64s9j @18,8 16wvnhiryyr4 6oya92x4fi4u 1 1 \
1y1ik30zr6s3 59o3dpxnwpfn 1 0 26ujm0z7mkfmgf @4w,1 1okav8pbynwp 1 7epz0ywth01f 1 19oex8p3lyvi 2 19hq4kmkil6kq 21 m4zduwggebix n tcpfhdnckiux 2o \
ejgzfygj9ql5 n 3ywou322mdis 8 j516meaiz7me v 30kis792avp5 6 6lxtxoch1bts v -hjmaj26nc51k 5j 18wborvjb44v 6lxtxoch1btr @18,8 16vbee1lwnat 6p0lu4xl436b 1 1 \
1y0y3vvr0lhh 59pdnyk1odj8 1 0 17mz66nxq3487 1olesowqd5c4hhg67yf4 1okfy5do264q 1 7epxvfov9ewu 1 19o86pelgn6g 2 19hwu5e5merjh 21 m4zxzmhcjkut n \
tcwypjhnmlyd 2o ejhjkohfezx1 n 3ywjc8ogp6np 7 j54adf75rlxg w 30k16dliukc6 6 6lxtzq98yh0c u -hjmah8w34b7k 5f 18wbng63i9zk 6lxtzq98yh0b @18,8 16tr3j91ddhl \
6p2xf09xsp4e 1 1 1y0dnlcvidva 59qny4cudabr 1 0 189kyailsf2our 7r7xwuooq0z4tvqff28 1okl13maxn04 1 7epwpw0gvdzv 1 19o1g2hafgcb 3 19i3jvrckblhd 30 \
m50i4nyjooi3 r td4i3kfdrsyb 3f eji3ppymk3kb r 3ywdubliw4ye 8 j57e3w17r774 11 30jjkstbnie1 7 6lxu1ws2wl22 z -hjmaj1oajqjl 6h 18wbm1hh22cz 6lxu1ws2wl21 \
@18,8 16s6qwxzoixf 6p58zoy8yzf8 1 1 1xzt77g9ckj5 59ry87c31d9m 1 0 s3duxl1zyuvj c4a5qky2mo0waou1la8 1okq40i0ptjm 1 7epvkcjihk9h 1 19nupfspccdw 2 \
19ia9nv7lshih 21 m5129pb56mpx n tdc1j4gqun7o 2p ejinurb821s5 n 3yw8cez2iclt 7 j5ahu8bd1d3t w 30j1zegc7bud 6 6lxu44i29a5d u -hjmakvidpi3x 5f 18wbkm0zw935 \
6lxu44i29a5b @18,8 16qmcixcwel5 6p7kk6yl4ka8 1 1 1xz8qq5sn1jf 59t8i7hsqjah 1 0 8797ip9nhmzu0hz @ic,1 1okv6t1yuxz7 1 7epuety9utlg 1 19nnyxamhfca 2 \
19igzdsf99x65 21 m51meerfmre1 n tdjkvsyoewcc 2o ejj7zgrii6g9 n 3yw2um0qoxso 8 j5dlkvsucp8y v 30ike416ks9v 6 6lxu69ydtdf9 w -hjmaj3aisywn 5k 18wbj8188e6b \
6lxu69ydtdf8 @18,8 16p1wczztxkw 6p9w4ib0r0oa 1 1 1xyoa5hdhkf0 59uis4u0iot5 1 0 soal1tqmrau6x 2oy99wnkl1c76diocq9s 1ol09lnvrrwb 1 7ept9b8xesda 1 \
19nh8d5tih3h 2 19inp7biyfcuv 20 m526j9ono408 n tdr4c413ltv8 2o ejjs4boqjj2g n 3yvxcrzvlibu 7 j5gpb78e1tur w 30i2t17l5suc 7 6lxu8i97vxzk u -hjmaj2hzpk5p \
5l 18wbhs7afbo3 6lxu8i97vxzj @18,8 16nheeyq0bv2 6pc7omzmbwbq 1 1 1xy3thevzs57 59vt1zcrfppf 1 0 dymjur7l0nwcn @2g,1 1ol5ceduymuq 1 7eps3sezzsro 1 \
19nahrbhgsfm 2 19iuf4jdpjwhp 21 m52qoab7grrn n tdynw4v8vqhy 2o ejkc9cbac6tv n 3yvruwu721ik 7 j5jt16ayhvv5 v 30hl8615we0r 6 6lxuatgzl2kk u -hjmakvq2734x \
5f 18wbgahm8nai 6lxuatgzl2kj @18,8 16lwuombostv 6pej8l0gcpq6 1 1 1xxjcpy8975a 59x3br22jhcd 1 0 4452o2edu10yd5p 6qdn6rmxglchxxsovtog 1olaf491pvts 1 \
7epqya4rhb1a 1 19n3r7pg7wtt 2 19j151ikoor0d 20 m53at4v8bgvy n te67fgqo3bq5 2o ejkwe6vb6vy6 n 3yvmd3rda7fh 8 j5mwr8rs6qvf w 30h3ng0k4ocd 6 6lxud44vi3rj v \
-hjmakvtkikey 5j 18wbet4s0tve 6lxud44vi3ri @18,8 16kc95rju7so 6pguscdlay4y 1 1 1xwyvv3ad7ab 59ydlfxyvuk9 1 0 44ddu2nruk039ub @18,1 1olfhsqwp9m1 1 \
7eppss22rtzo 2 19mx0ocs6wwa 2 19j7v07umhc18 21 m53uxz8pblg3 r tedr0b23acnv 2u ejlgj18s70ib r 3yvgvb5jjk9c 8 j5q0h6r4xrs5 11 30gm2webtler 7 6lxuffza8ftu z \
-hjmakwdskjf6 65 18wbdb0ho36t 6lxuffza8ftt @18,8 16irlu744sef 6pj6bx33o1kl 1 1 1xweewtyf1v2 59znv20hino9 1 0 22tt29nllpr05of @c8,1 1olkked10ne4 1 \
7eponajb0yx8 1 19mqa79re8tk 2 19jekyn3ffy8b 21 m54f2nfltf85 n telakevtpd2q 2o ejm0npfoouad n 3yvbdknno9q2 8 j5t4789vdldd w 30g4ihwypj8v 6 6lxuhr8n0ftr w \
-hjmaj2kyv2qh 5j 18wbbt9si6jn 6lxuhr8n0ftp @18,8 16h6wppoxqvj 6plhvb51xetb 1 1 1xvtxv64hvlf 5a0y4l9nhqh4 1 0 5hsj5j6q4pfa9 @64,1 1olpn1jrzog3 1 \
7epnhsk0l1aj 1 19mjjmjfd34t 2 19jlb2ounzm48 21 m54z7n4ee855 n tesuaerd1ma3 2o ejmksp4h9n7d n 3yv5vrg1stub 7 j5w7wpowkby7 w 30fmyca68xx2 6 6lxuk7473iya u \
-hjmakvbjo6fa 5f 18wba8jt94m9 6lxuk7473iy8 @18,8 16fm5s3xb08h 6pnteijikfes 1 1 1xv9gq3ooomh 5a28e1phuw8g 1 0 86j369mgu7anlqv @64,1 1olupixfamyz 1 \
7epmcbsl6k8t 1 19mct7yqpz4y 2 19js12ktr63xm 21 m55jc5066mur n tf0dvbb8d3mp 2o ejn4x70921wz n 3yv0e3ijjb15 8 j5zbmq6kxvpj v 30f5e9c6fjov 5 6lxumizledjo w \
-hjmah898x7me 5e 18wb8qevsu8t 6lxumizledjn @18,8 16e1d16eyuci 6pq4xjak2fo9 1 1 1xuozhmj2ci4 5a3infc1nxp5 1 0 9oafrmj3j4o5xx @dg,1 1olzs4vdtynm 1 \
7epl6tw680hg 1 19m62lro6t0c 2 19jyrc29g6u2r 21 m563ha9h0k2d n tf7xqkbieevf 2o ejnp2c9jvz4l n 3yuuw9mnjqzn 7 j62fbqp8vbba w 30enuhqammr9 6 6lxup2yw4lhm u \
-hjmakw0d3tzh 5f 18wb731jfbgp 6lxup2yw4lhk @18,8 16cgigpqbjwb 6psggde8wqog 1 1 1xu4i5qjpm6s 5a4swq5byn3a 1 0 89p410g0f627rlr @2g,1 1om4ukxwb5sc 1 \
7epk1d85rfsf 1 19lzc5tg5hx9 2 19k5hhap0dwex 21 m56nlxg6730g n tffhgmeec7nt 2o ejo96zg92i2o n 3yupel3gmt25 7 j65j1an2k8lw w 30e6asr3ej7q 6 6lxuriv8bprw u \
-hjmaj10h0fh5 5f 18wb5ib1vlck 6lxuriv8bpru @18,8 16avm2ief48v 6purz0unkm9v 1 1 1xtk0qfmp416 5a635y5dss4a 1 0 1mzcatth6hhk9r @18,1 1om9x162yzae 1 \
7epivwf7n54g 1 19lslo3lz6xr 2 19kc7qa77y9m3 21 m577qqig168t n tfn1agttnzz0 2p ejotbsiiwlb1 n 3yujwvdr64hl 7 j68mqhzwppd8 w 30dorbfhnikd 6 6lxuu1q54wq9 u \
-hjmaj1ypkkd3 5g 18wb3vnrutfh 6lxuu1q54wq7 @18,8 169anucwyv6h 6px3hhnujb2e 1 1 1xszj7po3bs6 5a7df3c883yl 1 0 11vuqpwiga2uul @ic,1 1omezfzxutam 1 \
7ephqfu22x7w 1 19llv6okxalz 2 19kiy0yh10udd 21 m57rvj9ufks5 n tful5s7vuho5 2p ejpdgl9xazud n 3yuef667qvtr 8 j6bqfl0znk5e w 30d780goz39x 6 6lxuwlq74n82 w \
-hjmaj221enpg 5k 18wb289xpwyu 6lxuwlq74n81 @18,8 167pns1qb4jj 6pzezrtwa0fo 1 1 1xsf1lkjymke 5a8no5pwad9y 1 0 1i649rdysxf7x @uk,1 1omk1uxfz1mr 1 \
7epgkz4fhfbe 1 19lf4nkm0oy4 2 19kpofb8wsxe4 21 m58c0hou9d54 o tg254t21q4ac 2q ejpxljox4s7c o 3yu8xfuchvvt 7 j6eu4brztjob x 30cpox3jmcqo 6 6lxuz8meecaf v \
-hjmakvme9xog 5j 18wb0j0vh3k8 6lxuz8meecae @18,8 1664lvd9evrg 6q1qhvcv9wj0 1 1 1xrujw06d8w0 5a9xx5af1a7g 1 0 4miahqgqtlrwq7 7kocl43an60k6oirzsw \
1omml153md8e 1 7epg090i0qb5 1 19lbrf3jvea2 2 19kt1m5l2ubq5 21 m58m2vw0vice n tg5x3s8xm9ui 2o ejq7nxw3qxem n 3yu66lnnm9lq 8 j6gdyre9noua w 30cgxf6uycce 6 \
6lxv0jna9xoy v -hjmakvufjgeo 5j 18wazoo5w4ra 6lxv0jna9xox @18,8 164ji43vvf9f 6q41zs8u049b 1 1 1xra230fdamk 5ab8621tikd8 1 0 114o1tbmctw3h3t @7c,1 \
1omp46zowzwd 1 7epffiympd2c 1 19l8e6puiwg9 2 19kweteh0vds6 21 m58w59yja811 n tg9p33yipiir 2o ejqhqbym5n39 n 3yu3frm1e86e 8 j6hxt607cvpa w 30c85yuwpxa3 6 \
6lxv1uxvfxim v -hjmakv912oqr 5k 18wayu56u7rf 6lxv1uxvfxil @18,8 163qxjfyq7ti 6q57qo77jfxp 1 1 1xqzt5893z7w 5abvahdlzdit 1 0 4369lzrg4c5gmhv @dg,1 \
1omrnb0nrglf 1 7epeutaroygi 1 19l510delvki 2 19kzrz40er3n4 21 m5967i3ellxp n tgdh0lrp9wvo 2o ejqrsk3hh0zx n 3yu0ozahfpr5 7 j6jhnrco446b v 30bzeivxjenl 6 \
6lxv34ss1dgd u -hjmaj17pt6qq 5f 18way0jkpwhq 6lxv34ss1dgc @18,8 162yci1xvzr7 6q6dhihuxrb5 1 1 1xqpk6l70r0l 5aciew04rwuw 1 0 41aygbj9x1bj3 @1bo,1 \
1omu6houzwtp 1 7epea30cimv9 1 19l1nq4a6t8q 2 19l35984kgrrh 21 m59ga225xnji n tgh92xoo6zkm 2o ejr1v428t2lq n 3ytxy3ukxtjs 7 j6l1hvq7lxbx v 30bqn6zt1isi 6 \
6lxv4ifuvndb u -hjmakvihwezq 5f 18wax4i2bgvc 6lxv4ifuvnda @18,8 1625qzwuns1e 6q7j8b4si75b 1 1 1xqfb738lu75 5ad5j9xe0vxd 1 0 43s3t7i6ydzy66r @2g,1 \
1omwpjk15vgx 1 7epdpdscr83j 1 19kyalvazbht 2 19l6idtzudknz 21 m59qc485oqyx o tgl0yze0h314 2q ejrbx688k615 o 3ytv7dd7vl34 8 j6mlcmo55vb2 x 30bhvsz94cs3 6 \
6lxv5r5t5jwt w -hjmah8ac5h9y 5n 18wawbmvsz10 6lxv5r5t5jwr @18,8 161d50zq9ff9 6q8oz240jw4z 1 1 1xq526qddgni 5adsnn5dv094 1 0 uvw3osf4sinhqf @198,1 \
1omz8piddbpa 1 7epd4nlzqezp 1 19kuxbsjl4us 3 19l9vorkyn4bl 31 m5a0enym840y q tgot20rc5jwa 3g ejrlzpyp3j36 q 3ytsgi76fmv8 8 j6o56ozn16jz 10 30b94k8q1sdf 6 \
6lxv75ckxk23 y -hjmaj19w5bnn 69 18wavf8nru7o 6lxv75ckxk21 @18,8 160kil9ltm1d 6q9uprfjdywf 1 1 1xput5ikttz7 5aefrzo4ezbs 1 0 9ktvra8d4se9f @fw,1 \
1on1rs6xa663 1 7epcjy5i1sig 1 19krk5ogup26 2 19ld8w8d42n2y 21 m5aagvzw9fpv n tgsl12bdlq1i 2p ejrw1xzz4us3 n 3ytppqbsfvfy 8 j6pp15qf8l9t w 30b0danqg2vb 6 \
6lxv8geqi14a v -hjmah8nawats 5j 18waukv4m07w 6lxv8geqi149 @18,8 15zrvopidszd 6qb0gf3dbjyu 1 1 1xpkk3fuh5h7 5af2wbhltilz 1 0 upjyjqgfv61y2v @2g,1 \
1on4axgz6sz8 1 7epbz82ub4j6 1 19ko6vpz2y9l 2 19lgm81j7qq9h 21 m5akjfobggn3 n tgwd4vi9mjwg 2o ejs64hoebvpb n 3ytmyvdwlmsu 7 j6r8v5rjqmjc v 30arm541whdq 6 \
6lxv9v70xg2g u -hjmaj29c7dqm 5e 18wato30j4kv 6lxv9v70xg2e @18,8 15yz8bagw9wq 6qc6713inrt0 1 1 1xpab0i5tm63 5afq0mlu7bix 1 0 394scz9gugfpr @4w,1 \
1on6u0wj48zk 1 7epbeiee5t9w 1 19kktnty1c9i 2 19ljzia4rbop2 21 m5aultbhqdzo n th056tfmbs86 2o ejsg6vbklt1w n 3ytk82724smp 7 j6sspcnvdyql w 30aiuzwka8vp 6 \
6lxvb8il564p u -hjmaj1bkktqy 5e 18wass8xokrw 6lxvb8il564n @18,8 15y6kgzi82me 6qdbxlfzpqsk 1 1 1xp01wpiderx 5agd4x0tp3gr 1 0 cww9il3mzuh3 \
3sc6ak1nbl0a3c9dzwg 1on9d41148zt 1 7epatsrjryck 1 19khgfym0ns5 2 19lncszyisgy0 21 m5b4o71y1jdv n th3x96vtzsd2 2o ejsq9920wyg3 n 3ythh9347ats 7 \
j6ucji98qs6r w 30aa3wbdlry0 6 6lxvcm665cww u -hjmaj20yc3co 5f 18warw73gnva 6lxvcm665cwv @18,8 15xdw5rn50nb 6qeho44ssl8s 1 1 1xopss1vmpq7 5ah096qkfjsj 1 0 \
1mn9xq7uv5aov @dg,1 1onbw89kx3ft 1 7epa92uot48q 1 19ke367yfme7 2 19lqq6337p2b0 21 m5beqqj0jjf5 n th7pe47wb1p8 2p ejt0bsj3eyhd n 3yteqeimy4r0 7 \
j6vwdf0ke9l3 v 30a1cviyykou 6 6lxve1tgee5y u -hjmakv8wcm2r 5f 18waqyuz3itc 6lxve1tgee5x @18,8 15wl7dlwbotz 6qfnel5y7fdt 1 1 1xofjmj93p5x 5ahndfr2jdu4 1 0 \
iefw0zc2wm7ndx uapecgd6ko28qq33z7k 1onef97o0zwm 1 7ep9odnuxace 1 19kaq0gylkrb 2 19lu3fodc4omr 21 m5bosy7yqi6x n thbhf0l3b33q 2p ejtae081lx95 n \
3ytbzn9lcaea 7 j6xg7qarah14 v 309sltvjewmp 6 6lxvfebb8sex u -hjmaj1yiorcj 5f 18waq3k2gang 6lxvfebb8sew @18,8 15vsi4hadewx 6qgt50jg9dd9 1 1 1xo5ag5maixn \
5aiaho2c5aw2 1 0 lin1qmd5einr @1bo,1 1ongycs5xrai 1 7ep93nunfdgf 1 19k7cqua5pqw 2 19lxgtnebe2af 21 m5byvhnv599w n thf9kq3cy4y6 2o ejtkgjny0oc4 n \
3yt98sx13d9k 7 j6z01kqjkltm v 309juwa1lfta 6 6lxvgukcm8j7 u -hjmakw2p154c 5f 18wap5twkfok 6lxvgukcm8j6 @18,8 15uzsects93v 6qhyve9b9j9x 1 1 1xnv18wypcla \
5aixlvode07x 1 0 ewr4zzz8w647zn @134,1 1onjheitse6m 1 7ep8iyfi7i5q 1 19k3zj9846ua 2 19m0u62o0y65z 21 m5c8xv50tnxu n thj1ol98h3t5 2o ejtuix53p302 n \
3yt6i0ata19u 8 j70jvly0hhhz w 309b3z19e995 6 6lxvi9df0tlx w -hjmakwf8y2u8 5j 18wao91aburc 6lxvi9df0tlv @18,8 15u7277iyzoe 6qj4lqbjj13t 1 1 1xnks0t9ubea \
5ajkq2l6e720 1 0 4omqx2tdo35fbr @h4,1 1onm0ef0sl84 1 7ep7y9eki7hn 1 19k0mdqnki58 2 19m47gxaj5xp2 21 m5cj02kuj1w7 n thmtql32zfqd 2o eju4l4kxegyf n \
3yt3r9fn4f0x 7 j723pu0ilt2x w 3092d24o3ktq 6 6lxvjmprpckp u -hjmaj27ibqls 5f 18wand6p0bnm 6lxvjmprpcko @18,8",
  "15tebj0e94ip 6qkac0q5cys6 1 1 1xnairuj7kbk 5ak7u8sraklf 1 0 3gcqcdtd5fbz1 @9s,1 1onojfgl0rtl 1 7ep7dk3bfyhz 1 19jx96b00pvl 2 19m7ku70qcakx 21 \
m5ct2fwkakfx n thqlv6t82p3y 2o ejuenhwn5zi5 n 3yt10h2i0q7b 7 j73njt21b64f v 308tm81v8q2t 6 6lxvl23ccifg u -hjmaj24xoujz 5f 18wamg0u805i 6lxvl23ccife @18,8 \
15slkdqfuuqa 6qlg29h52g5j 1 1 1xn09i0qb81g 5akuyeb47u05 1 0 2wpr15uyfth43 @tc,1 1onr2hn3i9no 1 7ep6suhue14s 1 19jtvwysrz6s 2 19may9vc8xv5e 21 m5d34z2kn3rg \
n thue2duux0r8 2o ejuoq12niito n 3ysy9n7ttgcq 7 j757dj4ssfe7 w 308kvgsh8l4j 6 6lxvmjhncnkz u -hjmakvpm9pwe 5f 18walhk1btxy 6lxvmjhncnky @18,8 15rssrcnx26i \
6qmlsgkiykzm 1 1 1xmq07bunexo 5ali2j49aof4 1 0 1nbf0u61fmwrejf @dg,1 1ontlhzjqx7j 1 7ep685ahks6f 1 19jqipok1kgb 3 19mebnzjid476 32 m5dd7c8tnyqz q \
thy67q5rrbwr 3g ejuyse8wjdt7 q 3ysviv3rqs87 8 j76r7g0gm4rw 10 308c4pvl3pqe 7 6lxvnzfp9xff x -hjmakv7ln3n0 6f 18wakk0ylxri 6lxvnzfp9xfe @18,8 15r00nu2hb31 \
6qnrim0bcgzg 1 1 1xmfqvrvq93h 5am56n86nsxu 1 0 435sqg9r155qssd @c8,1 1onw4i04j2up 1 7ep5ng4xby2t 1 19jn5ig49jtn 2 19mhp2jvs4o91 21 m5dn9pf1af8p o \
ti1ydgriq1zk 2q ejv8urf45uax o 3ysss33ipgtp 8 j78b1bpl5j1c w 3083e0k74dsw 6 6lxvpfosahw0 x -hjmakvbvn4n6 5o 18wajmark4n2 6lxvpfosahvz @18,8 15q7835nhtkf \
6qox8psij7r8 1 1 1xm5hjct1ubh 5amsaqmwfwmv 1 0 21pud8zvuk0d9zl @3o,1 1onynepr016h 1 7ep52rpiitoh 1 19jjsf84d6ln 2 19ml2dlgpwif4 21 m5dxbqqqvofe n \
ti5qf5eq996h 2o ejviwsqtr3hm n 3ysq1efbingn 7 j79uvm054v44 v 307unaddy8x1 6 6lxvqsru724d u -hjmah88afmkc 5f 18waiqm68vkf 6lxvqsru724c @18,8 15pef1aeth8f \
6qq2yrx4twug 1 1 1xlv862m4a3q 5anfetcerojh 1 0 ypkauc9vrw8er @1cw,1 1oo16fj3tqnw 1 7ep4i2blbjv9 1 19jgf65c2rm0 2 19mofv0625rl4 21 m5e7e9q1ae2e n \
ti9inv7slvjl 2p ejvszbq45t4m n 3ysnal1o2a2s 7 j7bep7llw6p9 v 307lwpgl8upy 6 6lxvsbcbfl90 u -hjmaj28ydotd 5g 18wahre5ani8 6lxvsbcbfl8z @18,8 15olli7c7sq8 \
6qr8ose6jnpt 1 1 1xlkyrxafnno 5ao2ivcprtnu 1 0 dvz5g94yjq98f @s4,1 1oo3pfzpn1oo 1 7ep3xcznv3cc 1 19jd1x5ij1qj 2 19mrtctvdl9og 22 m5ehgsltiixq n \
tidawy1jirxn 2p ejw31ulwdxzy n 3yskjrsrrdxa 7 j7cyis57vk7d v 307d664imu9z 6 6lxvtu6sigzg u -hjmakvt9lgm5 5g 18wagrzo1zj0 6lxvtu6sigzf @18,8 15nsrhvfcxar \
6qseer7nzjra 1 1 1xlapcwti1w5 5aopmwntl0yz 1 0 229umxsfnq4zeh9 @3o,1 1oo68emo09qz 1 7ep3co1relzo 1 19j9oq75a6uj 2 19mv6t3xm8bx3 21 m5erj5jcdjrw n \
tih346o4f2q5 2p ejwd47jf8yu4 n 3ysht0a2j158 8 j7eicjfk2lya v 3074fn58zl9n 6 6lxvvblh3yht v -hjmakvruokcx 5k 18waftim9zuq 6lxvvblh3yhs @18,8 15mzx09ntmct \
6qtk4odlgoa4 1 1 1xl0fx16tjfe 5apcqx9qbzen 1 0 3arqbzopi9qlu2h @9s,1 1oo8r9xv3jd1 1 7ep2rzu74rxy 1 19j6bnacmlkg 3 19myk5u1p7wsb 31 m5f1l6iyqx76 r \
tikv7c0mbg83 3h ejwn68j1mc9e r 3ysf2c4bzrhl 9 j7g26pfkvn7k 11 306vp39w2lql 7 6lxvwpt67fa9 10 -hjmah7h5cvgq 6m 18waex3sfsvv 6lxvwpt67fa8 @18,8 15m721d13914 \
6qupujvza4ip 1 1 1xkq6gadw6l1 5apzux6g5dvk 1 0 jhr2ukk0qezo13 @2g,1 1ooba9dug521 1 7ep27anvpfj6 1 19j2yehamkjs 2 19n1xoyv386ln 21 m5fbnpalaabj n \
tionhka10lbt 2p ejwx8rao5pdr n 3yscbj7yh09t 7 j7hm06l0oxfq v 306myopahbet 6 6lxvy9jieebf u -hjmaj1nedser 5f 18wadx4qpcy8 6lxvy9jieebe @18,8 15le6l4ijrqc \
6qvvkdqtqzms 1 1 1xkfwyoe81e2 5aqmywdz5x96 1 0 203qryngwnjmf @h4,1 1oodt6zs535f 1 7ep1mlvol4n4 1 19izl7q8rhtq 2 19n5b6jgvu5xd 21 m5flq22av50y n \
tisfpxpfo7vw 2o ejx7b42dqk36 n 3ys9ks28204w 8 j7j5tujaavot w 306e8ah5cgwy 6 6lxvzrtl3osf v -hjmaj1poe9fn 5j 18wacy3feuas 6lxvzrtl3ose @18,8 15klanj3hpp2 \
6qx1a5y56cp9 1 1 1xk5ng77b5kv 5ara2uwbiadr 1 0 3o91dcfgs3i5b @uk,1 1oogc5r3ef91 1 7ep11wt5y3al 1 19iw7z218vye 2 19n8oqjdqmsh2 22 m5fvskq5hd0u n \
tiw80x8jndub 2p ejxhdmq8cs32 n 3ys6tzegyv4a 7 j7kpn9gny8zb w 3065hz2ktk2m 6 6lxw1c4uq52j u -hjmakvzci7fc 5g 18wabxqvbbo2 6lxw1c4uq52i @18,8 15jse8jr46ji \
6qy6zwhxvaqe 1 1 1xjvdwusnkl4 5arx6sphb62m 1 0 58irwaqgi9s9x 8ire5r3ph29mpil4hs 1ooiv1696ni3 1 7ep0h8h2unyg 1 19isuufywx9x 2 19nc26yqcalyy 22 m5g5uredh02l \
n tj007st5jabw 2p ejxrftegcf4t n 3ys43a453ui6 7 j7m9h35tf1kp w 305wrmrkrc67 6 6lxw2t8npmrf u -hjmaj1gusl4e 5g 18waazgu7wzb 6lxw2t8npmre @18,8 15izhc5gitth \
6qzcple84wnk 1 1 1xjl4cn5rbjx 5askaptgp93l 1 0 3yr12admbk5f3 @m0,1 1ooldz8wq929 1 7eozwjicyuhz 1 19iphlwlweoi 3 19nffrtqo58jo 31 m5gfx9yfzqpq r \
tj3sjjm0rzop 3h ejy1ibyiv5ry r 3ys1chp0eoh3 8 j7ntafv3r6iz 10 305o1eizz84j 7 6lxw4e4unwov z -hjmakvtz3nc7 6j 18wa9yqrtnst 6lxw4e4unwot @18,8 15i6jyb6pujy \
6r0if8n0a9bj 1 1 1xjaurka4fbo 5at7em89t87n 1 0 44mj900223fxad3 @dg,1 1oonwvgqqdzc 1 7eozbuxxu2o9 1 19im4fgbemds 2 19nitb3g1v2cs 22 m5gpzmfeeed8 n \
tj7kteczuhof 2p ejybkofh9tfg n 3yrylr1dwulz 7 j7pd3zhc1fy4 w 305fb6m7l53a 6 6lxw5xjv0e1s u -hjmakv3riead 5g 18wa8yz18uxo 6lxw5xjv0e1r @18,8 15hdm2zwlysq \
6r1o4u8amfi7 1 1 1xj0l5m58wg5 5atuihxwrs4c 1 0 gbwmsgbg3yxt4xz @b0,1 1ooqfoee21m0 1 7eoyr73iacuv 1 19iirczlrn0w 2 19nm6qv3nuqul 21 m5h01n4dj5ss n \
tjbcz7zergrk 2p ejylmp4gekv0 n 3yrvv3p335au 7 j7qwxxkvyz0o w 3056kxumssrv 6 6lxw7dtoz6aw u -hjmah7yx6t9y 5f 18wa818ckvlc 6lxw7dtoz6av @18,8 15gknq6l0f60 \
6r2tue63ghws 1 1 1xiqbisqmr6e 5auhmcydpli7 1 0 jbye1zlg1ikusp @8k,1 1oosymwtckgk 1 7eoy6hyhezov 1 19ife2p6kpxi 2 19npkezbm0rwk 21 m5ha4bd2vpbs n \
tjf5eat9w4ce 2p ejyvpdd5r4e0 n 3yrt4a1kw3kv 7 j7sgqz6b5g3r v 304xuvkorigh 6 6lxw91av5j84 u -hjmakvh9i1vs 5g 18wa6yu9jzcs 6lxw91av5j83 @18,8 15frovu6mydu \
6r3zjwgf3j5p 1 1 1xig1v41rzgt 5av4q79ord0m 1 0 21x36tgc5s3zehn @18,1 1oovhgn5g4qw 1 7eoxltvpr01m 1 19ic0ye88ats 3 19nsxxldc2f7n 31 m5hk6huu3niu r \
tjixn3ngne58 3h ejz5rjuwz2l2 r 3yrqdlbyztbj 9 j7u0kn6wp2rw 11 304p4r792u6m 7 6lxwajvwbri2 10 -hjmaj257yjat 6n 18wa5zlvi3gg 6lxwajvwbri1 @18,8 15eypjxo3stj \
6r559d39ulsn 1 1 1xi5s6k26kz3 5avru0vu1r9s 1 0 2ti24gfl89t8f @18,1 1ooy0cz8wssj 1 7eox156pe8su 1 19i8nq88gum0 2 19nwbkkwm4wzr 21 m5hu901poupg n \
tjmq0p9mcei1 2p ejzfu21sk9ro n 3yrnmtjetvat 7 j7vkdugx632s w 304gequobzud 6 6lxwc679y5zt u -hjmakvlhrikm 5f 18wa4xyrlewv 6lxwc679y5zs @18,8 15e5pqfzxo0u \
6r6ays2o0sao 1 1 1xhvih4rcj28 5awextstpguo 1 0 8889qs7zueyohdp @198,1 1op0j7hbobgj 1 7eowggvtcrsk 1 19i5ak4aaewv 2 19nzp604wtp5p 21 m5i4bc8j4pal n \
tjqicfyi6z4l 2o ejzpwe8m04ct n 3yrkw3hijtzh 7 j7x478jmz64q w 3047oquipuxx 6 6lxwdr2dyrn7 u -hjmakuwpt9a4 5f 18wa3x9e7f1o 6lxwdr2dyrn6 @18,8 15dcpfc4jq9j \
6r7go5elx51t 1 1 1xhl8qu4rssk 5ax21m0nv6b4 1 0 42k0ab461r2i887 @7c,1 1op321noax9c 1 7eovvsmou7lg 1 19i1xe1z5w3i 2 19o32rvpjs6zn 22 m5iedofsp1e8 n \
tjuaol6dd6f2 2p ejzzyqfvkggg n 3yri5djaesp9 7 j7yo0lf5owrx w 303yysfrpscc 6 6lxwfc8n06zk u -hjmakuzsn8fe 5g 18wa2wctxyiw 6lxwfc8n06zi @18,8 15cjoml09m23 \
6r8mdh33uqdp 1 1 1xhayzo5ycxm 5axp5djcnk5v 1 0 85icot86zwyqh23 @2g,1 1op5ku0kuw7t 1 7eovb4rk0sd6 1 19hyka0z5wxr 2 19o6gc7oqyyce 21 m5iofup6v5dr o \
tjy2yw9uagpx 2q ek0a0wp9qkfz o 3yrfepb4fsdz 7 j807u50c52k5 x 303q8udwws6j 6 6lxwgvza8yst u -hjmaj1mdldi4 5j 18wa1wdktzcb 6lxwgvza8ysr @18,8 15bqnc5lbdp7 \
6r9s2r464mix 1 1 1xh0p7mue5ya 5ayc94cw7awg 1 0 2nkosu4ewnl4h @15k,1 1op83m0smuob 1 7eouqgyenvs5 1 19hv762x0wpl 2 19o9twyow0qfz 22 m5iyi0v4zyfp o \
tk1v9kf9lhdv 2r ek0k32v7vdhx o 3yrco17onj6n 7 j81rnnjfbqgt w 303hixwnjgia 6 6lxwifzxs7e5 u -hjmah7tm4bew 5k 18wa0w7v52kx 6lxwifzxs7e3 @18,8 15axlk0ttish \
6raxrzht1vni 1 1 1xgqfeq5l60p 5ayzcuhan2z6 1 0 5fzvtf6x3gh1f y31kn0etw92iu2chz4 1opamgnysls3 1 7eou5siqq8xf 1 19hrty865t5m 3 19od7m4xg38pd 32 m5j8kiv5on69 \
q tk5np3ahxmn0 3g ek0u5kv8k28h q 3yr9x9zymstr 8 j83bgp5ohpna z 3038t5h45imz 7 6lxwk3sbd717 x -hjmaj2bs9khw 6e 18w9ztmjkiox 6lxwk3sbd715 @18,8 15a4ja5nsxrl \
6rc3h680xjum 1 1 1xgg5ky31b08 5azmgjwk3ktb 1 0 3myldopinxjgl @3o,1 1opd59fzz52h 1 7eotl4hgefm5 1 19hogsh04usm 3 19ogl9pah2kng 32 m5jimuqii9bf r \
tk9g2phcsq7d 3h ek147wqldodn r 3yr76kk5alsx 9 j84v9xqkwmk9 11 30303dd1d0xf 7 6lxwlq33m6uo 10 -hjmaj19zlvrf 6n 18w9yrztbrum 6lxwlq33m6um @18,8 159bgij16xeu \
6rd96bau2p4t 1 1 1xg5vqam8ihj 5b09k8mopgsu 1 0 nsc4pqwsvy4nt @64,1 1opfo1x8rqo7 1 7eot0ghpyr50 1 19hl3mq8h029 3 19ojyxr94xl0i 31 m5jsp6q12al5 r \
tkd8grly2ymu 3i ek1ea8q3xpnd r 3yr4fv6znttk 9 j86f34zckvi8 11 302rdmv2si0l 7 6lxwncq3mvxv 11 -hjmaj25dk5vy 6o 18w9xq5774wh 6lxwncq3mvxu @18,8 158id93vt6e6 \
6reeveq8sdft 1 1 1xfvlurqopqg 5b0wnwnolfat 1 0 1dvvevpafzamj @ic,1 1opi6sjqa5a5 1 7eosfswa3jda 1 19hhqj2kfsb5 2 19onck7sivh0a 21 m5k2rcmauml1 n \
tkh0sxkmlbev 2p ek1ocemdq1n9 n 3yr1p7lciyca 7 j87ywj4qn3zb v 302inwow59hn 6 6lxwoxvy1d1q t -hjmah7wsvaxf 5f 18w9wp8w96i6 6lxwoxvy1d1o @18,8 157p9hv5dqrp \
6rfkkgi9dmmm 1 1 1xflbydfvtq6 5b1jrjzjw4ms 1 0 6yexa3cttu9vn 17mm69alv2ehmo305q8 1opkplstr8zs 1 7eorv4oeek6d 1 19hedbimply6 2 19oqqb37ws777 22 \
m5kctubewlk0 o tkkt9xuok2wq 2q ek1yewbhs0m8 o 3yqyygvromeu 8 j89ipgf72gsf x 3029yak1ivom 6 6lxwqmt3gw9x w -hjmaj1l4a2vv 5o 18w9vlx94cp2 6lxwqmt3gw9w @18,8 \
156w58rrj1if 6rgq9gmw5ihe 1 1 1xfb213pbr50 5b26v6maq93d 1 0 ymfc6xcmtyjdl @4w,1 1opn8bqkcb9r 1 7eorah6sdwnj 1 19hb0800k12b 3 19ou3yeola0t2 31 m5kmw039xvca \
r tkolmuwboya0 3h ek28h23ctaei r 3yqw7tiwmg1i 9 j8b2isd5srq0 11 30218njey3xf 6 6lxws8jneww8 10 -hjmah79ghurd 6h 18w9uknkwbl8 6lxws8jneww6 @18,8 \
15630hsnru0h 6rhvyf45f2ps 1 1 1xf0s2yiiecj 5b2tysjx8gy0 1 0 2frwahkhv6yejr @134,1 1oppr4ar1nnt 1 7eoqpt2rtzss 1 19h7n0lbqn1w 2 19oxhq4vjl8ko 21 \
m5kwyhnejp0b n tkse4m2nzzg8 2p ek2ijjnhf42j n 3yqth329q48d 7 j8cmbnh35e4m w 301sj4jxpymh 6 6lxwty1bazft u -hjmaj0o45zje 5g 18w9tgyp1weh 6lxwty1bazfr @18,8 \
1559v8wrj7lx 6rj1nby1hcyh 1 1 1xeqi3xuxnfi 5b3h2dsfjgf0 1 0 i8leys0ehb4r7 @eo,1 1ops9tl1efkw 1 7eoq55op2mu4 1 19h49x61eqvg 3 19p0ved06tp7e 32 m5l70ng0du5d \
q tkw6ic5i4bs3 3h ek2slpg3997l q 3yqqqfws62k6 8 j8e64x0s0dew 10 301jtkpvzphw 6 6lxwvke2smf6 y -hjmah7uqiw8x 6a 18w9sfaoovg0 6lxwvke2smf5 @18,8 \
154gpi304l2q 6rk7c74knerk 1 1 1xeg841q3e5y 5b445ybtrvpc 1 0 25bd42sz88hresr @3o,1 1opuslgbvzua 1 7eopkhojkopy 1 19h0wpwl1v3n 2 19p496xzhi7e6 21 \
m5lh34v6v1dn n tkzz0u8zjp09 2p ek32o6v9qgfv n 3yqnzpp2tobo 7 j8fpxpy4d8ti w 301b44vqrmdp 6 6lxwxag99a9s u -hjmaj106ezt5 5g 18w9rb8k26vl 6lxwxag99a9q @18,8 \
153nj9aaro5c 6rld10nr89m9 1 1 1xe5y3a3hi11 5b4r9i642eyz 1 0 39uplkzrgo3ly9 @ks,1 1opxbbiw2gnk 1 7eoozu285fso 1 19gxjknk9ccf 3 19p7my07bamlm 32 \
m5lr5gf3golp q tl3rhj66e7po 3h ek3cqif6c3nx q 3yql916pjaow 8 j8h9qphczy5f 10 3012epezzjiy 7 6lxwyz3miosk y -hjmaj1ijy6gt 6f 18w9q8384m39 6lxwyz3miosj \
@18,8 152ucihkkh0k 6rmipsjliyx7 1 1 1xdvo1mylu74 5b5ed1bajqcp 1 0 11kur19mg9rswf @2g,1 1oq2cqlmgw4g 1 7eonuizml1br 1 19gqtaesx4qt 2 19peehddgqdy4 21 \
m5mba376xy1g o tlbcfzs4bdsy 2q ek3wv579td3o o 3yqfrokj4gm5 8 j8kdclfjw077 w 300kzz6k1yda 6 6lxx2d7vssky w -hjmaj0tykbik 5n 18w9o19i71f9 6lxx2d7vsskx @18,8 \
152159nqj9tx 6rnoeis3uk05 1 1 1xdldz4ay9jr 5b61gjrdchy5 1 0 3o8vb6hht6635z @2g,1 1oq7e2v0u0m8 1 7eomp8ghwzj4 1 19gk32dfjt1p 2 19pl60itt5wpt 21 \
m5mvejz8zswu n tlixdskvq5bg 2p ek4gzlzbv7z2 n 3yqaae0cd8zs 7 j8ngyklx3kom w 3003le1yyf2u 6 6lxx5qswkgwn u -hjmah7ylwu19 5g 18w9lus767x7 6lxx5qswkgwm @18,8 \
150ep9sehapo 6rpzrub5sifr 1 1 1xd0trgdarso 5b7bnik8f20u 1 0 ja6o8iicxt6p1f @64,1 1oqcfgordit7 1 7eoljxgxo2r7 1 19gdcqou3z08 2 19prxpccvw84y 21 \
m5nfjc96y9ar n tlqihixgegn3 2p ek514e99tocz n 3yq4t0qlots6 7 j8qkjzspbwr2 w 2zzm71ngpgg7 6 6lxx98yt8pw3 u -hjmaj1igra8l 5g 18w9jlcgi5tn 6lxx98yt8pw2 @18,8 \
14ys79fkl05w 6rsb4z8zie0x 1 1 1xcg9ga6hprg 5b8luekqbfcs 1 0 itreui2rsgjzx @dg,1 1oqhgro5mbdn 1 7eoken12qjgy 1 19g6mh9082we 2 19pypdwtljygc 22 m5nznyez1rd9 \
n tly3kjyd3n0i 2p ek5l90f1x6fh n 3ypzbpjyyrij 8 j8to5id47086 w 2zz4subrwzv6 6 6lxxcqk8wx5h w -hjmaj1luj2rv 5k 18w9hc9xgh8j 6lxxcqk8wx5f @18,8 14x5n8ch56oa \
6rumhxlngenp 1 1 1xbvp1lmhnm1 5b9w17sw2xl9 1 0 11xnb67zx5zlx @9s,1 1oqmi2rn8f2g 1 7eoj9cgol3yn 1 19fzw63qjibm 2 19q5h679ym906 22 m5ojsq9xeabj n \
tm5orbyyqk3j 2p ek65dsa09pdr n 3yptud8mox5q 7 j8wrqon1dfc7 w 2zyneuiqmmqx 6 6lxxgb1hp2lg u -hjmakvn16fht 5g 18w9f1ce1pz9 6lxxgb1hp2lf @18,8 14vj16aarpig \
6rwxupd82r0f 1 1 1xbb4jel90of 5bb67y8qqvv1 1 0 1nbx7n261rx9anf @180,1 1oqrj9ix9alo 1 7eoi42s9p07z 1 19ft5z7axmp8 2 19qc8w84v3jqh 22 m5p3x614nlno n \
tmd9v5e94o4c 2p ek6pi817j0pw n 3ypod4n31sef 7 j8zvc6872vqj v 2zy60yjv7agm 6 6lxxjt7abu1a u -hjmaj1mq99zg 5g 18w9crwpobmy 6lxxjt7abu18 @18,8 14twd306d27j \
6rz97ajrtkjr 1 1 1xaqjxoyq3gh 5bcgelwbcksb 1 0 43295lzpjsitd @fw,1 1oqwkgep9twa 1 7eogysz8ew7w 1 19fmfqkx4zv7 3 19qj0pzj7r6s5 31 m5po1rj11nil r \
tmkv2qfcvhiy 3i ek79mtj3x2kt r 3ypivuwesgch 9 j92yxbgtolqe 10 2zxona3ryvuo 6 6lxxne9b0ewg 10 -hjmaj21bknlb 6h 18w9aglragfr 6lxxne9b0ewf @18,8 14s9my973vwc \
6s1kjp5d4zil 1 1 1xa5z8gmv1li 5bdql6rmxagy 1 0 1ywlr35794ilv @18,1 1or1llw3ubz2 1 7eoftje2r3du 1 19ffpi9y2j78 2 19qpslfobeeny 22 m5q86co757b7 n \
tmsgbsd75u23 2q ek7treoa0mdf n 3ypdelocn42u 7 j962icftpyfa v 2zx79rx1uqzs 6 6lxxr0ffgtbo t -hjmaj12r29l5 5g 18w984kwusu8 6lxxr0ffgtbn @18,8 14qmursegihi \
6s3vvx62h2y5 1 1 1x9lefphlvw5 5bf0rouqiai8 1 0 6z69doqp5zlxl @18,1 1or6mq1u6oi4 1 7eoeoa06n7fv 1 19f8za6savrh 3 19qwkio74hpay 32 m5qsaxre1km6 r \
tn01mfah6dja 3i ek8dvzrgwzoe r 3yp7xcvz5wv9 8 j99638qxzeul 11 2zwpwg1tebup 7 6lxxunss6ce2 y -hjmaj22nemk5 6j 18w95rs5rgon 6lxxunss6ce1 @18,8 14p00jcs4hno \
6s677yly9wo0 1 1 1x90tjfewia1 5bgay45n4tyy 1 0 2ub24qbfbdx1r @4w,1 1orbnuacj0lr 1 7eodj0i2d2rh 1 19f290fyoykw 3 19r3cjl3cnst9 32 m5rcfoegf9p8 r \
tn7n0rdfg116 3i ek8y0qejaorg r 3yp2g30cddf8 8 j9c9nsyvokpe 11 2zw8jbnko0a5 7 6lxxye09cwxs y -hjmakvdas1gf 6j 18w93d5hfb8j 6lxxye09cwxr @18,8 14nd48pa23pw \
6s8ijth2zha6 1 1 1x8g8jmaonth 5bhl4godu5fi 1 0 tjvonvu1a05tex @10o,1 1orgou7wguop 1 7eocdrvnqp0q 1 19eviuwi6mgr 2 19ra4i9ssbtqz 22 m5rwk3243xfn n \
tnf8c6gx2y18 2p ek9i5526zchv n 3yowywta31e4 8 j9fd8obksf21 v 2zvr6b456ilq 6 6lxy21xls6gk v -hjmaj20341h8 5k 18w90zztj9dl 6lxy21xls6gj @18,8 14lq5vksfwa0 \
6satvhrj1s6y 1 1 1x7vnga0vypd 5bivaqezngxq 1 0 4aje4ukr6kvvr @b0,1 1orlpu8yvrq3 1 7eob8j4v2q57 1 19eosnofl50o 2 19rgwknveptz9 22 m5sgonchl3rl n \
tnmtrbu3gk34 2q eka29pckgitt n 3yorhpi6i4wn 7 j9igt7hb2qur w 2zv9ti23wslb 6 6lxy5spvgxnu u -hjmaj1td6qai 5g 18w8ykzpt5ue 6lxy5spvgxns @18,8 14k35fq5o6ql \
6sd56zhcwrl6 1 1 1x7b29ehfw8n 5bk5gxdhm017 1 0 oy307l8gga1tx @eo,1 1orqqrf8m3l3 1 7eoa3axwi4w4 1 19ei2iq0om1c 2 19rnomrym28zo 22 m5t0t1fyjthw n \
tnuf5qvnetsq 2p ekame3g1f8k4 n 3yom0kavsyq3 7 j9lkdu3gxpqt w 2zusgu1qed8f 6 6lxy9iwvd130 u -hjmah7dekm0z 5f 18w8w6dca721 6lxy9iwvd12z @18,8 14ig2ww6ckn9 \
6sfgiamn0cfw 1 1 1x6qgyzk9sua 5blfn1jwqxqw 1 0 2faoudyw4c4hrf @b0,1 1orvrros4x9k 1 7eo8y1xzwefk 1 19ebc82qnl0d 3 19rugwmxh8hgv 31 m5tkxx5pt26m r \
to20sf6h8oyl 3h ekb6iz5soh8u r 3yogjaq40jec 9 j9onxontxq1k 11 2zub4fzadiqf 6 6lxydfglc6ob 10 -hjmakvdcscnc 6h 18w8tnnbl1pc 6lxydfglc6oa @18,8 14gsyatl9fu5 \
6shrtf7fseiv 1 1 1x65vl15aw0v 5bmpt2ya3glf 1 0 7e1mx7tyca1o4l @2kw,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .ordinaryEdge ((StaircaseData.B12K6.ordinaryEdge.cells.drop 200).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K6.OrdinaryEdge.Block002
