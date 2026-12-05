module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block001
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4401, String.intercalate " " [
  "2s 1j8e7pveuigu 1 7fvjhey3auy0 1 1fzxa6k7a289 2 13yoh1mom7mv1 1l lmcyndb0vgrr n mysex4jvh9ni 21 e0uk8fb3qvtz n 446gt7l4vka9 8 bvx7jgvu1ynw 22 \
4utfgrcrke3o v 6xcbya81wogf 10 -qlaej0cdsn70 b0 10vhoq2oadc3 6xcbya81wogd 1 0 3 1 2x9gpipu55s7 2oskh9isrlr4 1 1 36gnbe46e8i7 1x9twinssg6q 1 1 \
2uiz8ldjslow 2ws6g8bkx17j 1 0 5l0pecw81qtqt7r 6qdn6rmxglchxxsovtog 1j8otg7y68zf 1 7fvhap7bfy47 1 1fzm0mv9p8ot 3 13yx4s710cz96 2c lmdvds1dfika q \
mz2rltt8qir3 2k e0vgyu1gaxmi q 44677cle730l 9 bw1qrb3xge9n 2b 4urkt163gkl3 z 6xc6sm7r2hqs 16 -qlaej0jo6w8q cq 10vloihstk9i 6xc6sm7r2hqr @18,4 \
2x3xkd8evidb 2p8tf92xk7xq 1 1 36f4eyvhwkui 1xegqswjtodv 1 1 2uid69esjfco 2wtyh7t29iy4 1 0 381mzyn8qrjsur 3vlyyfccd0hkexv7pj4 1j8zezfoqn4p 1 7fvf40hr84tr \
1 1fzar65iwd8n 2 13z5sk8212unk 1k lmes3zrf49ru n mzd4awavawap 20 e0wdp1rhzou2 n 445xlkwjd4xf 8 bw69zfviop48 22 4upq6li3njat v 6xc1mzx2k9kp 11 \
-qlaegfma5lvy az 10vpo96kwnvr 6xc1mzx2k9ko @18,4 2wyebjn0hxdk 2pp29vhxhr9n 1 1 36dlilag9ku5 1xj3k6il2ahf 1 1 2uhr3y73svny 2wvqhydlfoh3 1 0 3tm2g5q6hxdz4h \
2oy99wnkl1c76diocq9s 1j9a0e86qcz8 1 7fvcxc9b0fsx 1 1fyzhpjexje9 2 13zegfxf5ddhp 1k lmfou8u23uor m mznh2z904u22 1z e0xafau4z9qz m 445nzu28wuf1 8 \
bwat74p3s1ad 1z 4unvlr4a7b9u u 6xbwhjb2mj9m 10 -qlaegfev5mjq ao 10vtnv299ss4 6xbwhjb2mj9l @18,4 2wsuz0u9hr0d 2q5b14tylfx8 1 1 36c2m9c9jrdw 1xnqcnihizgx 1 \
1 2uh51nqef80f 2wxiig1c68f3 1 0 i9iwzrcbte5y8r dgradj9ux6ozvvldrncw 1j9kllw7en1r 1 7fvaqp21ll2q 1 1fyo8bwfthn2 2 13zn4d3j7tp8e 1l lmglkawi4fix n \
mzxtvfjjc81x 21 e0y75cwkzul5 n 445ee6irpsjl 8 bwfcf41tmya4 21 4um12765fqxv v 6xbrc4enh8q9 11 -qlaedu8fl0et b0 10vxnf7o2z05 6xbrc4enh8q7 @18,4 \
2wnbirqltbg3 2qljp156un2f 1 1 36ajpz05tibh 1xsd47wu7ya8 1 1 2ugize0l8qkk 2wzaiosg7sh8 1 0 5le9ecs9ulf9yf je1us4ppt2fu2pc2jnk 1j9v6p58w0c6 1 7fv8k2bvjsdd \
1 1fycyyd1g650 2 13zvsdy3raagw 1l lmhiaeboo8i0 m n086qwggnnr9 20 e0z3vgbrjnk8 m 4454sjtsjwmd 7 bwjvmngjemba 1z 4uk6k8elqirs u 6xbm6v6t80eu y \
-qlaedtv2tswz aj 10w1muk4cadl 6xbm6v6t80et @18,4 2whryr8athgh 2r1s9khs6uwr 1 1 3690tq9d52ai 1xwzuvq84vtz 1 1 2ufwx51l3qbm 2x12ion3atf1 1 0 z3hms1wpopbuw7 \
3d6tldtgqao8yywcfwu8 1ja0h7yy68f2 1 7fv7gqyuncpw 1 1fy7c8pxmzce 2 14004gganre12 1l lmhynj6q4vzb n n0dd8lstnuw6 21 e0zk8l6t0b1j n 444zzq0tm4fv 8 \
bwm580tgwdzp 22 4uj9bxut4t43 v 6xbjmbyskck5 11 -qlaegf6n5d5t b0 10w3mhgipxvv 6xbjmbyskck4 @18,4 2wc8ay7f743n 2ri0qqxwhqrh 1 1 367hxj33kipb 1y1mkmz88z00 1 \
1 2ufauwtauj1b 2x2uiflf5n36 1 0 ynkohpeyu4w4h3 qxikr2jpuddzrr6rjaps 1ja5rmmvdl9z 1 7fv6dgcta7ow 1 1fy1pmcue49o 2 1404ghdfttvi3 1l lmif0exk3qaj n \
n0ijo2kelkco 21 e100lgxmz5cr n 444v6z7bu5om 8 bwoeu44ptxr7 22 4uic3pe2cyil v 6xbh1po51tfg 11 -qlaedtotftox b0 10w5m6mxm94b 6xbh1po51tff @18,4 \
2w9gfm5hni0c 2rq4y2ugktg6 1 1 366qhg2x7toc 1y3xx6e9ok62 1 1 2ueztsz5fu5f 2x3qi7qinx1u 2 0 3ijnb14kl4315b c4a5qky2mo0waou1la8 1jab217s8d64 1 7fv5a5nh63mc \
1 1fxw2yxm2503 2 1408sk1rvw9dy 1l lmivde60nd06 n n0nq5afix9tu 21 e10gyg63is2e n 444qe7o6csoo 8 bwqofthffh2a 22 4uhevz99dk41 v 6xbeh6ahoo52 11 \
-qlaedtdsl9vh b0 10w7ltgfgr2x 6xbeh6ahoo50 @18,4 2w6ojbjuwjh8 2ry94kjpl33b 1 1 365z1dgl5tlt 1y699hofiwnz 1 1 2ueospbnbha1 2x4mhxnligeu 1 0 \
3x26smpj3qw99q9 @64,1 1jagch36j9uz 1 7fv46ukmix2s 1 1fxqg8zjhcgz 3 140d4plx5px16 2c lmjbql5a0s9x q n0swplx1i92w 2k e10xbn5cw7c5 q 444lle6fys7n 9 \
bwsy0rf0wce8 2b 4ughowx5usvp z 6xbbwruk9a29 15 -qlaej0p8q7q9 cq 10w9lccqb7xv 6xbbwruk9a28 @18,4 2w3wm29hdpoi 2s6da81x8hbh 1 1 3657lb7zwqee 1y8klktse9si 1 \
1 2uedrlus3946 2x5ihlcof09h 1 0 5lyvw3236l1at8n @b0,1 1jalmq2rht3a 1 7fv33kt0bw1v 1 1fxktp7y2apf 3 140hgrcil4jma 2c lmjs3akp0ij7 q n0y350o35rcm 2k \
e11dockrvxlf q 444gsq585oin 9 bwv7n5zkx3f6 2c 4ufkhlszujdv z 6xb9c6bt9s0e 15 -qlaedu0nev76 cq 10wbl0mngs1j 6xb9c6bt9s0c @18,4 2w14nu5b30iy 2sehf1dd8tkv 1 \
1 364g59d1yrmb 1yavxfuewvq0 1 1 2ue2qikjcyek 2x6eh6ts3bed 1 0 26r4lsmbtils23 7kocl43an60k6oirzsw 1jaqx1pedqiy 1 7fv20adutf5h 1 1fxf71htkef4 2 \
140lsx2rg852u 1k lmk8gbx5bsu9 n n139oumyhhv4 21 e11u1dx877wh n 444bzyxd3zy8 8 bwxh8fxp2jff 22 4uenb3udzfz3 v 6xb6rrq3tnsf 11 -qlaegflhm4l9 b0 \
10wdkjg6kbf6 6xb6rrq3tnse @18,4 2vycon29kvq6 2smlj0ibbt5p 1 1 363op7vnu4hb 1yd792qdoxib 1 1 2udrpfgwqdxp 2x7agq2x94az 1 0 122t7ozdjiv3by9 @64,1 \
1jaw7aizfxtf 1 7fv0x0fndimm 1 1fx9kflz0f4t 2 140q52bsc6axn 1k lmkot8bqnbog m n18g7rmws1lh 20 e12aeabtiqqo m 444779gusb2w 7 bwzqu2ly1sv5 1y 4udq4tbx7iim t \
6xb47c179tjz y -qlaegf6h8g48 ad 10wfk30fktt4 6xb47c179tjy @18,4 2vvkogva03uh 2supm5h17165 1 1 362x96rq0zuh 1yfikhhrcl2x 1 1 2udgocjvtcjy 2x86g744m55i 1 0 \
4buhpm9puz15t9 @8k,1 1jb1hgk24kq6 1 7fuztqya5svh 1 1fx3xvjv4xhm 2 140uh73zhb1gn 1k lml55zu0kca7 n n1dmps59vo3x 20 e12qr1u3frcf n 4442elr8kio9 7 \
bx20g1v9xa4l 22 4ucsyqbm5lcy v 6xb1mv9urfmd z -qlaedtr9b858 at 10whjnate0vw 6xb1mv9urfmc @18,4 2vssnbf91rc2 2t2tog9sjykg 1 1 3625t6151k87 1yhtvo4mhz8y 1 \
1 2ud5n9tg7n5a 2x92flxew3th 1 0 z308i5hqujcaat @18,1 1jb6rp8es7s0 1 7fuyqgtbx7sl 1 1fwyb7iy22bv 2 140ytfw4v599y 1k lmllj3a65r26 n n1itc87l0jnc 21 \
e13745a9164e n 443xluuqvq78 8 bx4a0wg7chhw 22 4ubvtggeq29u w 6xaz2lfth39b 11 -qlaej0ztmkx6 b6 10wjj24mvt7c 6xaz2lfth39a @18,4 2vq0l6l2z3jq 2taxpwwv3y4t 1 \
1 361ed5ntdzs1 1yk56mn1r7p6 1 1 2ucum79lj2nj 2x9yeyisspv7 1 0 14j3h9nucz1me93 1ch4mybsaio3l6rc6d4w 1jbc1sdrbj7a 1 7fuxn7pk91dg 1 1fwsoo8qfdl6 3 \
14135lyjalo7d 2d lmm1vtcwajta q n1nzv34vebx3 2k e13ngvcz5yvi q 443st86m27z1 9 bx6jmuf9pbfs 2b 4uayo36vz044 z 6xawi6ihzj0s 16 -qlaegf6cmnx1 cq \
10wliksoqpvg 6xawi6ihzj0r @18,4 2vn8i27nlhqv 2tj1qjeik8hv 1 1 360mx5nnkgan 1ymghd13qczw 1 1 2ucjl4wbdg2a 2xaue8wb1ojv 1 0 hazybhhp5phkkn @8k,1 \
1jbhbu3rl8k9 1 7fuwjyshn1gy 1 1fwn25by62du 2 1417hsofmrhwu 1k lmmi8ircrf7e m n1t6edqvxm4u 20 e143tkrfmu9m m 443o0m0rtb4x 8 bx8t8rmd9m1w 1y 4ua1j2uhvzwb t \
6xatxsiwtnnm z -qlaedu3y8fjq ak 10wni2n0ptob 6xatxsiwtnnl @18,4 2vkgdy5uac36 2tr5qbr0ly47 1 1 35zvh60k337p 1yorrvav1gl3 1 1 2uc8k2plckev 2xbqdh1ycotr 1 0 \
yx9wdsq015doov @3o,1 1jbmlx3ljedz 1 7fuvgpi1ppu5 1 1fwhfjx1cujm 2 141bu29pof6jd 1l lmmylfuk87fv n n1yd0rg185qu 22 e14k6hun3mi3 n 443j7xwyv8bn 8 \
bxb2txlspzsi 22 4u94eq5bdumj v 6xardjfva76x 10 -qlaegf9d0g3g b1 10wphgl4j7x2 6xardjfva76v @18,4 2vho8uahyyle 2tz9p9ymy3aw 1 1 35z416qfg1lq 1yr325geaish 1 \
1 2ubxj0pf28sc 2xcmcmzrffc4 1 0 13pz6jiy2duajj uapecgd6ko28qq33z7k 1jbrvxb86zpe 1 7fuudgoe8vu3 1 1fwbt0bn3wlc 2 141g6bec35scn 1k lmney8236exh n \
n23jm8vgn50j 21 e150ja261tzp n 443efbjuq9bq 8 bxdcfg46onm2 22 4u87akya7pem v 6xaot9ao6u94 11 -qlaegfueemtc b0 10wrgv95hf3v 6xaot9ao6u93 @18,4 \
2vew2qgh4k3v 2u7dne1n9k74 1 1 35ycl7t65g62 1ytec7hs3itg 1 1 2ubmhyvs4abh 2xdibqpqzkfb 1 0 5n8lq7n0q4ysv 3sc6ak1nbl0a3c9dzwg 1jbx5upjaepm 1 7futa8brq44u 1 \
1fw66ikzsqyo 2 141kik1c0eowd 1l lmnvavac7wbn n n28q6svvt5bq 22 e15gvxaf3bdv n 4439mqyh0vym 8 bxfm1bgq5smx 22 4u7a6n4tik1g v 6xam8y1mwmth 11 -qlaedtoprs4i \
b1 10wtgaoedle1 6xam8y1mwmtf @18,4 2vc3vmils384 2ufhko0b94ss 1 1 35xl598opf8q 1yvpm1f32er1 1 1 2ubbgx8o4i6w 2xeeas7xqs4h 1 0 7sk4t1qk98cjv49 @9s,1 \
1jc2fs1pno0l 1 7fus6zvomx5m 1 1fw0jzrcx5f9 2 141ouugalhcnm 1l lmobnm2org3q n n2dwt4wp6xe5 21 e15x8o2rmv5y n 4434u5mpnmnq 8 bxhvmsnt6614 22 4u6d37mwwzkt v \
6xajopqk7pb1 11 -qlaedu4pmg1b b0 10wvfnq203im 6xajopqk7pb0 @18,4 2v9bnibpi788 2unlh3uwlgxz 1 1 35wtpb0vm2sb 1yy0vn8dt3k5 1 1 2ub0fvs2opmw 2xfa9riceq5s 1 \
0 hfzsfvezkf9a1l 1olesowqd5c4hhg67yf4 1jc7ppav24ch 1 7fur3rcbn6fi 1 1fvuxfvoizvs 2 141t76miepf10 1k lmos0gce1y9b n n2j3h83c23uu 21 e16dlicgxdbj n \
44301jldqt3c 7 bxk57vyavrtt 21 4u5g0aclb4vo u 6xah4kc3xex9 z -qlaegfge2s8p ao 10wxeyf5zzp6 6xah4kc3xex8 @18,4 2v6jedqlf4zb 2uvpcploz4bh 1 1 35w29d5ndidz \
1z0c50xqxh36 1 1 2uapeuhzepxi 2xg68okzp1yk 1 0 45l25duuwu69b 312jfn8ino082o7iebk 1jcczl4h49n2 1 7fuq0izpl02t 1 1fvpawdp8hwy 2 141xjjg2a0uts 1l \
lmp8d9x1cjgm n n2oa5qrq6i7q 22 e16tybx47yiu n 442v8y2km0e7 8 bxmesyjn2g70 21 4u4ixpws3gjq v 6xaekfuxc8pw 10 -qlaej10ke1k7 b1 10wze8ay1cyx 6xaekfuxc8pv \
@18,4 2v3r48m26nth 2v3t7h8y2igp 1 1 35vatfmwht97 1z2ne6j91e2j 1 1 2uaedtedwcej 2xh27jfwbemy 1 0 mj9ijaja4n4er5t @3o,1 1jci9bfdky43 1 7fuoxbo9ca83 1 \
1fvjohmgdiyw 2 1421vtjp0uv60 1l lmpopq42xw8s n n2tgqo6jbp4v 21 e17aas45tbb0 n 442qggs3j1aj 8 bxoof4i70x9z 22 4u3lv22uocep v 6xac06akan0w 11 -qlaedtqmg67f \
b0 10x1dm0ui174 6xac06akan0u @18,4 2v0yt2svzyfd 2vbx1esxjyrk 1 1 35ujdigjh27s 1z4yn40yqo4b 1 1 2ua3csh9refi 2xhy6c32zf05 1 0 z0rxtor1uk1odd @8k,1 \
1jcnj4dq24zq 1 7funu3p6wykl 1 1fve1yw57uzi 2 142687noyejdl 1l lmq52i9stc1o n n2yng1la0ywo 22 e17qnk9vor3w n 442lnwak4k61 8 bxqy05ro27u5 22 4u2ot7amdgw6 v \
6xa9g3njaze0 10 -qlaegfb80th2 b1 10x3cua9fl7u 6xa9g3njazdz @18,4 2uy6gw5uljot 2vk0ui9x3ogp 1 1 35trxlmgtbpr 1z79vteyn3qa 1 1 2u9sbrqmlpfm 2xiu52ikepkl 1 \
0 hvkx6qy079yznx @b0,1 1jcsst6u5wqz 1 7fumqwh2j5s3 1 1fv8fjfudxq2 2 142akk6go32vj 1l lmqlf1b6o1an n n33u36bsvswy 21 e18703b9jgcv n 442gvesf2jdf 8 \
bxt7lwxxb3um 21 4u1rrekdamek u 6xa6vxy0hegq 10 -qlaedugk43k1 av 10x5c4tkf65b 6xa6vxy0hego @18,4 2uve3ojp97iy 2vs4mro6dqnr 1 1 35t0hp4l0nt7 1z9l4apbcga6 1 \
1 2u9har6g12vw 2xjq3qqdawjd 1 0 yq3w2y6m5zitxf @2g,1 1jcy2j9nyf9f 1 7fulnovlxxkm 1 1fv2t1hj15fd 2 142ewzkoci1pd 1l lmr1rs10zjcj m n390te74jp72 20 \
e18ncu13uyer m 442c2vcf79gn 8 bxvh6wyn476a 1y 4u0uq9dkp2w9 u 6xa4bx4ndmmk 10 -qlaegfgj9imt ap 10x7bbh0iri1 6xa4bx4ndmmj @18,4 2uslpft6rvpy 2w08e6zz24az 1 \
1 35s91sysl469 1zbwcjw3gg1e 1 1 2u969qspncb0 2xkm2cqidlsx 1 0 1h94ad56wqt559 12s3pk9ffm4vo5eo53b4 1jd3c575y4ai 1 7fukki14e0ck 1 1fux6mtdyvnz 2 \
142j9ddig92qq 1k lmri49m1cxs5 m n3e7hd8bfznb 20 e193pbm48cud m 4427aevygytr 8 bxxqsmxhzm0n 1z 4tzxp680ugxi u 6xa1rt8kr0dh 10 -qlaedts3bw4p aq \
10x9akeik8xu 6xa1rt8kr0dg @18,4 2upta5t1hkps 2w8c4s9kso7m 1 1 35rhlx500q2w 1ze7kkzdks5d 1 1 2u8v8qlf2b9e 2xli0wj0ceyh 1 0 g48rwroz2bttr \
1judzdc4y070yry330g 1jd8lsf8eo9a 1 7fujhat4bvk8 1 1furk5mbgwkd 2 142nlu2j56ssd 1k lmrygyy65h1s m n3je8g9uyrwz 20 e19k20y90w40 m 4422hwguzj4f 8 \
by00dlio1ul9 1z 4tz0oqol6alm t 6x9z7u9vbsgm 10 -qlaegfjurryc ak 10xb9pf8mr87 6x9z7u9vbsgl @18,4 2un0tudz9aek 2wgfujh9951w 1 1 35qq61n3tiex 1zgisdz8b4na 1 \
1 2u8k7qkjvtd8 2xmdze3vwxac 1 0 1vy8boft5uj2fp @h4,1 1jddvcuidc79 1 7fuie422dfwa 1 1fulxq9nl1u7 2 142ryaa6161ap 1k lmsetjbz7usx n n3okym83ilnp 21 \
e1a0elc239v5 n 441xpft6kc37 7 by29ywumt8m6 22 4ty3oiigxn6k u 6x9wnu7rs286 z -qlaegfab6c9a ap 10xd8v6utkf7 6x9wnu7rs284 @18,4 2uk8chepgww9 2wojjgna35d0 1 \
1 35pyq6h0hhnw 1zitzyvq94g2 1 1 2u896qq3poac 2xn9xth5spry 1 0 3k0b723xvz9yz9 @x0,1 1jdj4vul7oby 1 7fuhaxhpkmzy 1 1fugbbagtz8x 3 142war5bkba0o 2d \
lmsv631cm55e r n3trp7wmf8y6 2m e1agr51fhk7m r 441swzntnnwn 9 by4jk7fh3k4i 2e 4tx6on648p1i z 6x9u3v36trqz 16 -qlaegfolkkc8 cw 10xf804z02t7 6x9u3v36trqy \
@18,4 2uhfu2px159o 2wwn7jrwy7j8 1 1 35p7abmminwv 1zl57boy0dcu 1 1 2u7y5r225pqa 2xo5w6mupd3u 1 0 2fen89i9bx26c9 @c8,1 1jdoeerry57x 1 7fug7qu2gfun 1 \
1fuaov96295y 2 1430n9rvsybid 1l lmtbiq8aap9s n n3yyhkx91eb7 22 e1ax3s8d64c0 n 441o4isu3763 8 by6t543sqh7e 21 4tw9p9yomf8w u 6x9rjyv5ficm 11 -qlaej0zzmuhe \
aw 10xh72qnrlj7 6x9rjyv5ficl @18,4 2uenam6adeau 2x4qusvfhpu4 1 1 35ofuh3uf0ui 1zngegey6g2c 1 1 2u7n4rketrge 2xp1uhkzcfnb 1 0 2tgjffszcpq0t83 @7c,1 \
1jdtns6kd37q 1 7fuf4l7kd221 1 1fu52jymq7y8 2 1434zpocl6tv7 1k lmtrv01fsd8r n n4456cjotgix 21 e1bdg21insaz n 441jc665oc43 8 by92r44e2hb6 21 4tvcptd6xqf1 v \
6x9ozxk19cw6 11 -qlaedtpi1lk5 b1 10xj696d43cy 6x9ozxk19cw5 @18,4 2ubuq3mhfp6r 2xcuh7y3cyed 1 1 35noemwkojqt 1zprld1tcw5f 1 1 2u7c3s95bn9m 2xpxsqbkfhh2 1 \
0 26oq0wsutbb1fn @qw,1 1jdyx6vyqs0l 1 7fue1f7jnvsc 1 1ftzg654sm1q 2 1439c8h3dn4w5 1k lmu87hltj82r n n49by8a5mllm 21 e1btsjlwen4z n 441ejrktobny 7 \
bybcccricbhj 22 4tufr0c8qwya v 6x9mg167u7wz z -qlaedtuon2zl au 10xl5bpdmjs1 6x9mg167u7wy @18,4 2u924ix5om8l 2xky2t06737r 1 1 35mwyt0pt7h5 1zs2s1lm582p 1 \
1 2u712t49970p 2xqtqwumo2ci 1 0 1xtf6axyg211hif @tc,1 1je46k5yqjy7 1 7fucy9e9yvrf 1 1ftttspdzs0t 2 143dorx5jemmn 1l lmuojygy7xi9 n n4eiqjih4jqs 22 \
e1ca50h13ckh n 4419rdi1ir51 8 bydlxkq4ujws 21 4ttisk363d3d v 6x9jw5phwov5 10 -qlaedu5zy43m b2 10xn4df8b1cd 6x9jw5phwov4 @18,4 2u69hvwy35jx 2xt1nk1xn65p 1 \
1 35m5izg6ayi1 1zudyi2f4x6w 1 1 2u6q1u5q88m0 2xrpp166rpqe 1 0 1xk2g0d1evyd98l @18,1 1je9fw07pz6b 1 7fubv3rtz5kb 1 1fto7fnsdlvn 2 143i1c08b6w8d 1l \
lmv4welowkq6 n n4jpj9vvfifa 21 e1cqhglrrzse n 4414yzy54ute 8 byfvis3v83ua 21 4tslugkb7mqg v 6x9hcb5bsgmu 11 -qlaedtyd9ghs b1 10xp3ecchp6e 6x9hcb5bsgmt \
@18,4 2u3gu6gh4noo 2y157h3nc4yw 1 1 35le366unqv4 1zwp4qgaxfqn 1 1 2u6f0vdjulzn 2xsln3a9fysf 1 0 3vf3kywdnme4gav @dg,1 1jeep6f5n9o2 1 7fuaryc4h25c 1 \
1ftil2zvgkat 2 143mdwqok8ee8 1k lmvl8u1dg8m6 n n4owcftrhdgy 21 e1d6tw1gbnoe n 44106mwqfc4z 8 byi53ysixxj8 22 4trowpt5hr1r v 6x9eshibul96 10 -qlaedu1bdrm0 \
b1 10xr2eg90e62 6x9eshibul95 @18,4 2u0o5eecsqa7 2y98qk5kwt9e 1 1 35kmnd8ndi72 1zz0aqrc46uk 1 1 2u63zwrpq55g 2xthl36vecd9 1 0 3v9hy4zboysqxt9 @18,1 \
1jejygrjz5zp 1 7fu9ost2f4e2 1 1ftcyp9iqzvz 2 143qqj8urjs6k 1k lmw1lczkoelq n n4u37dh0ip4y 21 e1dn6eznjtny n 440ve95f1b1r 7 bykeori3clfz 21 4tqrzh6dlzym v \
6x9c8qs7walz z -qlaegfkkvhib au 10xt1c7hp6ft 6x9c8qs7walx @18,4 2txvfjl6l4po 2yhc8t7zzwiv 1 1 35jv7klgy5pe 201bgizlakje 1 1 2u5syyc7go4v 2xudj0w1cd0w 1 0 \
1imy1jwic3bszr @dg,1 1jep7obhwhkl 1 7fu8lnqwzzal 1 1ft7cddfg86q 2 143v359q08v5t 1l lmwhxqztn32h n n4za1e5pglt5 21 e1e3iszwii4p n 440qlx5deon7 7 \
bymo9wwukdof 22 4tpv2fw8acqq v 6x99oyywoqkl z -qlaegffgy6yq au 10xv0aphlit2 6x99oyywoqkk @18,4 2tv2olvjhonx 2ypfq8b6804i 1 1 35j3rs97vm6j 203mm3551xpm 1 \
1 2u5hy030o113 2xv9gwdrzj07 1 0 idumypeg6iliur @2g,1 1jeugug5qa1b 1 7fu7iivi4mzl 1 1ft1q1v1hz10 2 143zfrxykfb71 1l lmwya4ayc9od n n54gvuevvd0b 21 \
e1ejv6b17oql n 440ltlntva5a 8 byoxv1mr9gs1 21 4toy5rd2myak u 6x97582premt 11 -qlaegfjwypph av 10xwz8ebnt6z 6x97582prems @18,4 2ts9wl4006qg 2yxj6tfd7lb9 1 \
1 35icc07snrzk 205xrf81zm60 1 1 2u56x204y1z0 2xw5epo41c94 1 0 11smswkeupg0sd9 @ks,1 1jezq0i9fxiv 1 7fu6fdwqznte 1 1fsw3pa93txj 2 1443sgdx3t89a 1k \
lmxeml4hvee1 n n59ns2ddh1vj 21 e1f07n4kqtg9 n 440h19geszlz 8 byr7fse4q14n 22 4to19kxagaol v 6x94lk3b2q44 10 -qlaej11cbqbt b0 10xyy3qle297 6x94lk3b2q43 \
@18,4 2tph3h544azw 2z5mmkkul17p 1 1 35hkw8h3sj25 2088wj8eowla 1 1 2u4vw43jwl56 2xx1cgr27aes 1 0 mkj2b93v4wvyy7r @18,1 1jf4z2f84qo5 1 7fu5c9ozh6oo 1 \
1fsqhfzvvgl4 2 14485385zfc5h 1l lmxuyssdlrcj n n5eum16n84k1 22 e1fgjusgh6er n 440c908oegrr 8 byth194r74qi 22 4tn4dgh06x3g u 6x921t0ycf27 11 -qlaegfp2drrb \
ax 10y0x1d373w2 6x921t0ycf26 @18,4 2tmo99tfbhjr 2zdq1hrvyku4 1 1 35gtgh11rqwi 20ak1f69r2kb 1 1 2u4kv6d95gru 2xxxa5mn6utb 1 0 12zisvnr4rn66fx @18,1 \
1jfa82wnzjhi 1 7fu495o0mw6x 1 1fskv73jlpb5 2 144chqpj1fo62 1l lmybazq6uk48 n n5k1gf9uvz55 22 e1fww1q9pz6g n 4407grjpqmdi 7 byvqmp9g3rkn 21 4tm7hoq17oho v \
6x8zi2v9iux4 z -qlaedu2fujr9 av 10y2vy6s1g3z 6x8zi2v9iux2 @18,4 2tjvdyzgkv1d 2zltfl0qyd2m 1 1 35g20pvj3al8 20cv631prck0 1 1 2u49u8t8aj4v 2xyt7savpii5 1 0 \
rt606gisx4ant9 @fw,1 1jffh3bgacsk 1 7fu361jqgxbl 1 1fsf8x4xyiny 2 144gufyiq855x 1k lmyrna601vf7 n n5p8ckyhlgg3 21 e1gd8c62xahf n 4402oi4zrx5c 7 \
byy07rh07dp5 22 4tlamf178ojo u 6x8wyfm4on42 z -qlaedtjj78ci ao 10y4uso3diad 6x8wyfm4on41 @18,4 2th2hkhqd567 2ztwsubp6epd 1 1 35fakz0g90r9 20f6aiutaxxc 1 \
1 2u3ytbfgxmjx 2xzp5crsgq7h 1 0 8qnf5xfkqw2501 @vs,1 1jfkq51bz4y2 1 7fu22x1ubhu1 1 1fs9mkmtj4qi 2 144l784fntnv5 1l lmz7zseq3kx4 n n5ufbvh8m7c0 22 \
e1gtkuesyzzc n 43zxw6r5skod 8 bz09s27i6dal 22 4tkdrsumd93e v 6x8uexaqxo6d 11 -qlaej17n9zlr b2 10y6tj8glw7q 6x8uexaqxo6c @18,4 2te9k26qmj7j 302059p08meb 1 \
1 35ej58fpqrlr 20hheqlmz0xc 1 1 2u3nse7yole8 2y0l2v1e5ycx 1 0 pfzzzrbw7254sr @18,1 1jfpz18kl4us 1 7fu0ztl75n52 1 1fs40cw850pi 2 144pjxjg782wb 1l \
lmzobx7aqppf n n5zm7jrcrlgo 22 e1h9wz7dm4rn n 43zt3zm81iyn 7 bz2jdgfnyoli 21 4tjgx378l4vk u 6x8rv9vf6jhu z -qlaegfaaexvt aq 10y8sdnhaa9s 6x8rv9vf6jht \
@18,4 2tbglfwysmfd 30a3gv4xqspc 1 1 35drpi582cvx 20jsiqa9cqpg 1 1 2u3crh6p5a2r 2y1h0b3pin2z 1 0 8wcw4pgdvru0pl @dg,1 1jfv7xdru0xq 1 7ftzwq1492kj 1 \
1frye42qeqkj 2 144twoqm8pn6h 1l ln04o5jq7sjk n n64t509b5277 22 e1hq97jt37ls n 43zobrqzfsuf 8 bz4sygl261wz 21 4tik2vnh9zna u 6x8pbpdh3hq4 11 -qlaegfkqrd4t \
aw 10yar5pi3r8b 6x8pbpdh3hq3 @18,4 2t8nlpivsakh 30i6rmnram2p 1 1 35d09s4vplx1 20m3mhwr17b1 1 1 2u31qkbnxj23 2y2cxoyr887e 1 0 rd3sdyjq3zfdf @1fc,1 \
1jg0gs3ioy3c 1 7ftytmntvzbi 1 1frsrvn98ayr 2 144y9gkxtwmmt 1l ln0l0d647l6h n n6a02w2yxgxq 21 e1i6lf67308p n 43zjjkei372t 8 bz72jg4ma9jy 22 4thn90ruzu4v v \
6x8ms5s58lms 10 -qlaegfl3yv6x b1 10ycpwys0se6 6x8ms5s58lmr @18,4 2t5ukuuxzma3 30qa1k9qhmuf 1 1",
  "35c8u2el6bk9 20oeq1h6lhnn 1 1 2u2qpnmun6ui 2y38v0mk0590 1 0 1iuqja7qlu2khp @c8,1 1jg5pldx7i4b 1 7ftxqjhbbc08 1 1frn5nlotyrp 2 1452m92i02jpv 1l \
ln11ck2rm2tb n n6f717c0n3j4 22 e1imxm2uhhvj n 43zerdkoqepd 8 bz9c4f1eguj2 21 4tgqfikk0xaa u 6x8k8n3kgmth 10 -qlaegfi65yb5 aw 10yeonf7engt 6x8k8n3kgmtg \
@18,4 2t31ivrl9rif 30ydanz4xb8x 1 1 35bhecy8ya8l 20qptczmmnl1 1 1 2u2for48w3zz 2y44sa34jtfo 1 0 11f2ql9utyjdc13 @8k,1 1jgayd91ernh 1 7ftwnghk73iu 1 \
1frhjfxzlkq1 2 1456z27c4cqn4 1l ln1hoq9t1j7j n n6kdzy252xnc 22 e1j39s9vwy9r n 43z9z79hy83q 8 bzblpdb0mnxr 22 4tftmd1ip1sq v 6x8hp5bsnmrg 10 -qlaegfeuufp0 \
b1 10ygnd2qx48c 6x8hp5bsnmrf @18,4 2t08fs38yvwq 316gixs86zey 1 1 35apynrrj9wp 20t0wgg5ppt9 1 1 2u24nurua542 2y50phchknoj 1 0 95x7fvnhuttrq3 @4w,1 \
1jgg72c6hyxw 1 7ftvkdynk175 1 1frbxa4c404x 2 145bbuuz5pgb3 1l ln1y0rjg2oex n n6pkxs0az4il 22 e1jjltjiy3h5 n 43z572pd5c00 8 bzdvao7e5mqr 21 4tewteuf7j2t v \
6x8f5mh4c1bz 11 -qlaedu6cy13q b2 10yim3gtpv84 6x8f5mh4c1bx @18,4 2sxfbjobw16p 31ejqdp9vvdd 1 1 359yiyv1f22x 20vbzbuufnye 1 1 2u1tmylmf4u1 2y5wmmens2lr 1 \
0 ynyogzj3iiep5n @n8,1 1jglfspnq336 1 7ftuhb2au93m 1 1fr6b1rzdkhw 2 145foqf0a4g57 1l ln2ed0jmrctw m n6uryq53tzhs 21 e1jzy2jpmrw4 m 43z0ew6tqlpg 8 \
bzg4v7uzblg2 1y 4te014055mqg u 6x8cm8iwlnxi 10 -qlaegfk88sm9 as 10ykkpz04uqe 6x8cm8iwlnxg @18,4 2sum66d8b1gt 31mmwzqjl31i 1 1 35973a7z3dt1 20xn1z7rdgj0 1 \
1 2u1im2lkwxus 2y6sjp9nvgiq 1 0 11wfx1d6pp8wjah @3o,1 1jgqoho2wunk 1 7ftte8co2gto 1 1fr0otta0ryw 2 145k1mmi813jt 1l ln2up8uu3gge n n6zz03z6je06 22 \
e1kgaauwyvim n 43yvmq6q89rg 8 bziefqtkzf86 22 4td395u503ea v 6x8a2vhqy7mx 11 -qlaej1b1w05p b2 10ymjbo45mt4 6x8a2vhqy7mv @18,4 2srszo0byfm7 31uq2rwavm96 1 \
1 358fnluh1zoa 20zy4eiz40xq 1 1 2u17l6rpdewv 2y7ogpxik7fx 1 0 29jreaf3eizp46l @c8,1 1jgvx2ha3cvi 1 7ftsb6e38kvu 1 1fqv2p5gtja1 2 145oeh7std35n 1l \
ln3b17ywpoac n n755z85stm8g 22 e1kwm9yzl3ck n 43yqun6o3ubn 7 bzko0zurof9z 21 4tc6h9l70wuh u 6x87jfd335kz z -qlaegfmuurwx aq 10yohznvg0w9 6x87jfd335ky \
@18,4 2sozs0g01bjo 322t7q6tccqi 1 1 357o7xqfslt8 21296lsk89hf 1 1 2u0wkb3zeesj 2y8kdoe8jp2u 1 0 7paef3c9mplqgj 5dwijtb562oecr1cpgjk 1jh15lv57qop 1 \
7ftr84mapkpc 1 1fqpgkvo1d5z 2 145srcg9cr5ge 1l ln3rd6cxgtry n n7acyrp7g36m 22 e1lcy8d0c8u6 n 43ym2kpcozrm 8 bzmxm8a4azm1 22 4tb9ppz2ua5j u 6x85004zxfb3 \
11 -qlaedtpukkpr aw 10yqgmuxp8i3 6x85004zxfb1 @18,4 2sm6j7il7ahv 32awbumck24f 1 1 356ws9vrsxvl 214k8l0lb1dg 1 1 2u0ljfmelsbl 2y9gaknujaue 1 0 \
26c76zmjs6h52l @qw,1 1jh6e5705nqi 1 7ftq52r2pt11 1 1fqjufizzqs7 2 145x49gxsse89 1k ln47p8aq67x2 n n7fk03j2fhkd 21 e1ltaaat1mza n 43yhahhrd5kh 8 \
bzp772nma9tq 21 4tacyodvif8n u 6x82gnu3ae44 10 -qlaedtvyg7jy av 10ysf7p7eu7q 6x82gnu3ae43 @18,4 2sjd992fkbax 32izf5763dy8 1 1 3565cmadkp28 216vac74x6pa 1 \
1 2u0aikayledk 2yac7eqd8due 1 0 7pycryvb6shtkm3 @4w,1 1jhbmptm9hrp 1 7ftp20ibmqxm 1 1fqe87n5u1lt 3 1461h9egxg9gg 2d ln4o1i0gh0uz r n7kr4k2lhstd 2m \
e1m9mk0jcfx7 r 43ycicbdf8u0 9 bzrgr5or47la 2e 4t9g8a58gk77 10 6x7zxgg56hmx 17 -qlaej1ejbt5f d2 10yudon8ekmy 6x7zxgg56hmw @18,4 2sgjy4xuommy 32r2hlxjivo6 \
1 1 355dwyy5lk31 2196bvc9nigs 1 1 2tzzhp5mz3vl 2yb846ltcavy 1 0 bc9lkkmcf3ezych @m0,1 1jhgv3l1aiul 1 7ftnyzkxpb2c 1 1fq8m5zf14ab 2 1465u5g2nn90x 1l \
ln54da0zjeld n n7py41l48chh 21 e1mpyc12etnl n 43y7qcmk6kgi 8 bztqcpizcm3p 22 4t8jhn31ocxj v 6x7xe1y9xi1k 11 -qlaedty0dc1i b1 10ywcazhgo1x 6x7xe1y9xi1i \
@18,4 2sdqluz5kn88 32z5j8tqeyn1 1 1 354mhbv0d76r 21bhd6g22sk6 1 1 2tzogu6fcrse 2yc40wa7kehe 1 0 7po0rxabyj1e869 @2g,1 1jhm3inbwsnd 1 7ftmvy9zxqn4 1 \
1fq301sehdc2 2 146a74em44nbw 1l ln5kp9tqluf9 n n7v56nx24hug 22 e1n6abtth9hh n 43y2yayv54fv 8 bzvzxhzylodm 22 4t7mrnddcdu0 v 6x7uusdhjhfu 10 -qlaedu0iybjb \
b2 10yyatfep5hv 6x7uusdhjhft @18,4 2sax8f0mou28 3378k1w0by4d 1 1 353v1p0uda51 21dse9ikrrrw 1 1 2tzdfzdbc94f 2yczxjrkm0u3 1 0 hc4zazqsa3ip7d @y8,1 \
1jhrbwa78kkq 1 7ftlsx5vilqq 1 1fpxdxzk0ojy 2 146ek40866keo 1l ln6118vz542e n n80c9phxdrsa 22 e1nmmaw20j4m n 43xy69u1hx3o 7 bzy9i9wqts0p 22 4t6q208qkltt v \
6x7sbjozu6ak z -qlaedtjnm2c4 av 10z09b2vea7h 6x7sbjozu6ai @18,4 2s83tswjxmjw 33fbk14mu1au 1 1 3533m2fk3g85 21g3f4jwb5sv 1 1 2tz2f4qajexp 2ydvu51x6hul 1 0 \
7qsu4xeeqoooyvh @2g,1 1jhwk8iad63a 1 7ftkpw8fqqcy 1 1fprruk7f698 2 146ix49fr5ibg 1l ln6hd79nivlw m n85jd6yc56u4 20 e1o2y99qeao4 m 43xte97il4e1 7 \
c00j31374mp4 1y 4t5tcpren974 t 6x7psbxpqhzz y -qlaedtqmpj0n ae 10z27rx68ybu 6x7psbxpqhzy @18,4 2s5ae0h6napf 33nej6jvhb9q 1 1 352c6g321c8z 21iefrk39n8h 1 \
1 2tyrea9ck4bx 2yerqo59z54l 1 0 3v2kbvjmj4ej4d1 @4w,1 1ji1sjbcin0v 1 7ftjmvhqinns 2 1fpm5rimnrbb 2 146na5618ei5s 1k ln6xp4xyo5ob r n8aqh4199w5w 25 \
e1oja6y1jkqj r 43xom93iujwy 9 c02snrlvg4z1 2d 4t4wnrw5e63b z 6x7n95397vke 16 -qlaedu3prx0j ce 10z467ym7c5c 6x7n95397vkc @18,4 2s2gx1krlv8v 33vhhi5ztr1h 1 \
1 351kqtz8okiy 21kpg6j87vkd 1 1 2tygdfyh08gc 2yfnn51np9z6 1 0 1je2trmxew4uye3 @9s,1 1ji70sove6h8 1 7ftijuxvpziw 1 1fpgjovdxlqc 2 146rn6pl0w52n 1l \
ln7e11v9qh79 n n8fxlg86gj4g 21 e1ozm3vclw9h n 43xju9ijff61 8 c0528hlx92al 21 4t3zz6kp85qq u 6x7kpz4u8o8b 11 -qlaedtmy6hbe av 10z64n7t1ok9 6x7kpz4u8o8a \
@18,4 2rznew1j0zq5 343kezz9f7jh 1 1 350tb840iqvw 21n0gdhdqh6n 1 1 2ty5cltnhmhw 2ygjjjr327ed 1 0 heahswt07ay4w5 @4w,1 1jic90nn14gf 1 7fthgukpmmg6 1 \
1fpaxmlnpdbu 2 146w08wq724co 1l ln7ucy3yknxq n n8l4q8and9hq 22 e1pfy041g2zy n 43xf2afv4zwf 8 c07bt6vv1yeg 21 4t33axvuuccw u 6x7i6u3l06qo 11 -qlaedtt15oba \
ax 10z831nvua9w 6x7i6u3l06qn @18,4 2rwtvjpojum5 34bnbnzxtfmf 1 1 3501vmha1gnz 21pbgceme1dq 1 1 2txubruvm5p3 2yhffw9kr83j 1 0 rrz3ro4tytg8i1 @dg,1 \
1jihh8kcqc7k 1 7ftgdu44wb7x 1 1fp5bj95ubsm 2 1470dcw46uq1p 1l ln8aoxw59jwi n n8qbwso8g75v 22 e1pw9zw84yyq n 43xaaan051g8 8 c09ldi5m39en 21 4t26n74tdaup u \
6x7fnrz71y71 11 -qlaegfsalwg4 ax 10za1drgp9z3 6x7fnrz71y70 @18,4 2ru0b0ff91d6 34jq7i8ak21u 1 1 34zag12xqapi 21rmg3b0r4cp 1 1 2txjay24zpc4 2yibc6l5hmh4 1 \
0 4z37knoirbsdyj @h4,1 1jimpcbq5pdq 1 7ftfaueoooji 1 1fozpj82id7d 2 1474qf8s07pq3 1l ln8r0ofm9wsv n n8vj12us0oyl 21 e1qclqfp5bv3 n 43x5idukf50u 8 \
c0buyjlmearx 21 4t19zi8a67qa u 6x7d4mqowft5 11 -qlaedtorvxnd av 10zbzs65etii 6x7d4mqowft4 @18,4 2rr6pa0xmgg9 34rt2iol6lis 1 1 34yj0fww2tcx 21txfm6ne96z 1 \
1 2tx8a4ff84qp 2yj78eptyomx 1 0 5k6jba0tj7tkxx @n8,1 1jirxhe65lva 1 7fte7ubndhdz 1 1fou3gnh20fj 2 14793kipelrmm 1l ln97cms0xt95 n n90q8i7raj4r 22 \
e1qsxos3t8bd n 43x0qf32a4dz 7 c0e4itnbxl16 22 4t0dcgm1x0w9 v 6x7almfd3g2r z -qlaegfd9on20 av 10zdy2ohy8du 6x7almfd3g2q @18,4 2rod2ccdl7dz 34zvwpd38gnf 1 \
1 34xrkuz1kkgo 21w8ex1kvxwi 1 1 2twx9aypxba9 2yk34knmvodr 1 0 29rd6ct38455lt @4w,1 1jix5jor1giy 1 7ftd4uphkw9g 1 1foohfx6xtoa 3 147dgpb6j0eof 2d \
ln9nog66d83t r n95xf0k63xu9 2m e1r99i698n61 r 43wvyi2sr2nz 9 c0ge3gdt1yds 2e 4szgpm8cpz7y 10 6x782l0qgxbz 17 -qlaegfli3qir d2 10zfwdxpq0zz 6x782l0qgxbx \
@18,4 2rlje77whgq8 357yq2a28xz9 1 1 34x05a9ap3d4 21yjdzvvsndo 1 1 2twm8ho0p4dq 2ykz0oekxv7t 1 0 1j2cliavac7s0l @og,1 1jj2dj74kn1r 1 7ftc1vka0bur 1 \
1foivh1mr49o 2 147httlve908y 1l lna404kvpb4o n n9b4kli2jzth 21 e1rpl6kykq6w n 43wr6mu420n4 8 c0inofwmbrv3 21 4syk2z1py7zp u 6x75jii9kxvt 11 -qlaedtokp1gh \
av 10zhupy7msoe 6x75jii9kxvs @18,4 2ripouhn2e14 35g1ilfrr7zd 1 1 34w8pprjxwwf 220ucupmotfe 1 1 2twb7ojb5fhr 2yluwpyouicb 1 0 rsdoy0e239t931 @64,1 \
1jj7lk0ihnv0 1 7ftayw1hvq3g 1 1fod9fmmoge1 2 147m70ttxlmfn 1l lnakc0sclc85 n n9gbtbm5r5r5 22 e1s5x2sfgrad n 43wmepmezuox 8 c0kx8o22fh47 21 4sxngz42sqv1 u \
6x730kwt75nb 11 -qlaegfdpl0mi aw 10zjsy2ipdzq 6x730kwt75na @18,4 2rfvy9zphzta 35o4aauhad20 1 1 34vha5hpsjef 2235bhiw4ur8 1 1 2tw06vkkw44h 2ymqspbzaunx 1 \
0 3n7moq6ufwj97d @18,1 1jjcti1ysjar 1 7ft9vwzm4lj7 1 1fo7ng236nu2 2 147qk7k7psp98 1l lnb0ns14fsha n n9lj14ksjub2 22 e1sm8u17b7ji n 43whmu62pu79 7 \
c0n6t8xiljtu 21 4swqv6e17ljn u 6x70hm7upx06 z -qlaegfefmdws aq 10zlr6xur9pe 6x70hm7upx04 @18,4 2rd26hk7d1gw 35w716igdbja 1 1 34upulfoqgol 225g9wbqp4z3 1 \
1 2tvp62rtj1tq 2ynmomih04sc 1 0 1twsvfyju5q0qx @1fc,1 1jji1g1j9n1j 1 7ft8sxuavev3 1 1fo21fenayow 2 147uxg30jm32y 1l lnbgzmts5o5j n n9qqaq1r787l 22 \
e1t2kotv137r n 43wcuxzfp8n3 8 c0pgdfs2czle 21 4svu9vk9vtef u 6x6xyqftnkzs 10 -qlaej1eo0t9e ax 10znpdgoltjc 6x6xyqftnkzr @18,4 2ra8dh17mx69 3649r8fyixor 1 \
1 34tyf1ld961w 227r8348y0lj 1 1 2tve5a50o46w 2yoikhi6nl0i 1 0 1f3as10edxcnlv9 @64,1 1jjn98ivzxac 1 7ft7pzqa1od4 1 1fnwfjjdo95u 2 147zaltxjiul2 1l \
lnbxb443ysgh n n9vxgocufuzj 22 e1tiw646u7ip n 43w83623b6mf 7 c0rpyq6fxkm1 21 4suxoh81qozx u 6x6vfpjeofdv z -qlaedtiixel9 aq 10zpnnuf14pw 6x6vfpjeofdt \
@18,4 2r7ej88spjrc 36ccggn99xpf 1 1 34t6zhynu4ap 22a261whft1q 1 1 2tv34ho5x6uy 2ypegab4yfcq 1 0 2s5b7gm30l8k3h 9p0xe2cuwj7x1co19ts 1jjsh3ongu9k 1 \
7ft6n0yfyvom 1 1fnqtjnkbplw 2 1483nvnisx15y 1l lncdmxhr6in4 n na14r54vuwic 22 e1tz7zhu1xpc n 43w3bawk1h61 8 c0tzivqnu0rr 21 4su13vh94gor u 6x6swvkp0etn \
11 -qlaegfqkhoqv aw 10zrlsrv0akq 6x6swvkp0etm @18,4 2r4knr10d8k9 36kf4v4m4xqa 1 1 34sfjyjgyron 22cd3soiqsng 1 1 2tus3pd8w5ih 2yqac0xclvie 1 0 \
9utybi1t71x5st @tc,1 1jjxow2bwr2d 1 7ft5k2nju76u 1 1fnl7lmgs01s 2 148814zbliyzp 1l lnctylvxrywt n na6c0oivlf0h 21 e1ufjnw0ndz1 n 43vyjhil0icz 8 \
c0w93e33gr3l 21 4st4jgwld1ma u 6x6qe0i4hstd 11 -qlaegfvcwvht av 10ztjyglzeu7 6x6qe0i4hstb @18,4 2r1qr17vsl95 36shsfwamftz 1 1 34ro4fbp4jyl 22eo1bgff8n1 1 \
1 2tuh2x896vvn 2yr67pcub4w7 1 0 52eibpm6eisbzf @c8,1 1jk2wlno74sz 1 7ft4h4tnpuc3 1 1fnflpgeak4w 2 148cedt2itszq 1l lndaa59qkvyo n nabj9a7yanzr 21 \
e1uvv79tgb0w n 43vtrpwfm6lq 8 c0yio9agu46u 21 4ss7z9gy6b30 u 6x6nv4ba9pzo 11 -qlaedtdxyi79 aw 10zvi4wzbfnw 6x6nv4ba9pzm @18,4 2qywt2nfkdn1 370kf6yk8u10 1 \
1 34qwowb8swci 22gyym8a1d5e 1 1 2tu62596f9q6 2ys23blmrem6 1 0 rub4ucqeyy3icv @7c,1 1jk84b7lxlc8 1 7ft3e6w8uqd7 1 1fn9zs6yq3ll 2 148grofmt4sa5 1l \
lndqls8rrtqk n nagqjowfrqwn 22 e1vc6u8un8ss n 43vozxjl6pkb 8 c10s8qcyaewx 21 4srbfjy0cbhz u 6x6lcb1xsy5q 10 -qlaedtoxqlhj ax 10zxg90fkd8n 6x6lcb1xsy5o \
@18,4 2qw2tv5nnffs 378n14boie9p 1 1 34q59di0h7jb 22j9vp055d89 1 1 2ttv1dg076vf 2ysxyvnqnvhe 1 0 rqp3gdfyskapsv @18,1 1jkdc0ph4dbg 1 7ft2b8vg84hz 1 \
1fn4dtuvjlv7 2 148l50uhh2419 1l lne6xiqzgv91 n nalxvvxiw98u 22 e1vsikr2cab9 n 43vk84gnhv16 8 c131sth6pohv 21 4sqewc8r9zke u 6x6itkp2z3m2 11 -qlaegfhzq6e8 \
ax 10zzearqyrju 6x6itkp2z3m1 @18,4 2qt8tekjei14 37gpm7zwxagg 1 1 34pdtuvwmvou 22lksjs3betw 1 1 2ttk0lsq4j6c 2yttudj6pq08 1 0 47pba5hruhuvr @1wg,1 \
1jkijnfmqdor 1 7ft18bbj7dsr 1 1fmyrxd73jqc 2 148picrrr75st 1l lnen94am0be0 n nar575us6x4g 22 e1w8u6aovqg8 n 43vfgd508xi3 8 c15bd9ap5zh7 22 4spidbq8fxg1 v \
6x6gat8schkq 11 -qlaegft2mwop b2 1101cda1wuit 6x6gat8schkp @18,4 2qqeroq1k66v 37os6hzizkfg 1 1 34omecgtrafr 22nvp6k73mt6 1 1 2tt8zubbt6jc 2yuppt7zm4ek 1 \
0 a05xmjmubzru1x @64,1 1jknr7dko1df 1 7ft05e8lpqx0 1 1fmt62qib2dp 2 148tvo70pxpv7 1l lnf3kkty3x55 m nawchi4dl4jx 21 e1wp5mu0zc7d m 43vaonl51la3 7 \
c17ky1yntx7z 1y 4soluiccf9dc t 6x6ds0o9u59x x -qlaedtm1i3yg ag 1103agjxz2zp 6x6ds0o9u59w @18,4 2qnkopg48ps3 37wupyas75z4 1 1 34nuyu8obsvd 22q6llcj24xs 1 \
1 2tsxz2zsv0wk 2yvll6q628l4 1 0 130urpcty9mk25 @22k,1 1jksysmv48dg 1 7fsz2gs1h7bv 1 1fmnk5k05gpz 2 148y92k0jsxdl 1l lnfjw976gdhu n nb1jv03che0r 22 \
e1x5hb79bsk2 n 43v5ww1ykrpc 8 c19ui376g96g 21 4snpcc4u60m8 u 6x6b9d104gsm 11 -qlaegfhv29kk aw 11058fxjsita 6x6b9d104gsl @18,4 2qkqkgkoxzfe 384x8kxy1wtz 1 \
1 34n3jc7ctrjl 22shhs55qzw2 1 1 2tsmybu4vy9l 2ywhgi1qr86a 1 0 2c8b34y2ligb23 @b0,1 1jky6cpkiw0l 1 7fsxzjgicuy6 1 1fmhy8ih42ld 2 1492mhrbzvuzd 1l \
lng07xkm0e9o n nb6r95z3t3vm 22 e1xlszkovtbw n 43v154tt1ak0 8 c1c421k3ocks 21 4smsujb2fwcj u 6x68qqmegnip 10 -qlaejh7g35po ax 11076e9828gh 6x68qqmegnio \
@18,4 2qhwexxoja6b 38czqdxa1ios 1 1 34mc3ucrqigt 22usdqy5q994 1 1 2tsbxkubhuno 2yxdbr6qe8he 1 0 3aoai7hkw4hjt4n @8k,1 1jl3dqtv0oca 1 7fswwn9odo7s 1 \
1fmccgqyn2hg 3 1496ztsohpdwf 2d lnggj6zo7bo6 q nbbyj80l7aue 2l e1y248zr2qqe q 43uwdia2j6b5 9 c1edn7yddoaf 2b 4slwcl65pw4w y 6x667yf574z7 15 -qlaedtkvyta8 \
cm 11094gyi7e8e 6x667yf574z6 @18,4 2qf285cz993q 38l27d91nl6i 1 1 34lkocotjd3u 22x39hrljxip 2 1 2ts0wu0cam5j 2yy96y55oejd 1 0 7znbnh34616xh \
rx6zoo2h03ihdz1ji8 1jl8l7usk0jw 1 7fsvtqdbo5t0 1 1fm6qkpy2862 2 149bda3x76zgi 1l lngwut86ivc0 n nbh5y12eat6r 22 e1yifv89eae8 n 43urlsajxk1a 8 \
c1gn77agxask 21 4skzvgevkvjs u 6x63pdhidttj 11 -qlaegfq0dw2x aw 110b2dye4oz6 6x63pdhidtti @18,4 2qc802ogpqxe 38t4nixidlw8 1 1 34kt8v7epmdp 22ze50ljs03j 1 \
1 2trpw3c6w4vk 2yz522x1av22 1 0 3xkm8i4h1qvsif @8k,1 1jldskqkctt7 1 7fsuqu84skip 1 1fm14s0qt8ql 3 149fqorwx85ic 2d lnhd666mj95r r nbmdajfa1f7u 2m \
e1yyr86peo7z r 43umu5bqfgee 9 c1iwrwuzr26d 2e 4sk3edfk2f2c z 6x616pfc9qlq 16 -qlaedtg6wmjq cy 110d0d9owdyn 6x616pfc9qlp @18,4 2q9dqppzvpka 39172uyxoydp 1 \
1 34k1tdwfqknp 231p0bg2yfat 1 1 2trevctuwazm 2z00x5idyqgw 1 0 1xflr6w4gacc2uz @7c,1 1jlizyxu6nt9 1 7fstnxpa653s 1 1flviwrk1xo3 2 149k46dvcwttl 1m \
lnhthqzhciag n nbrkq7qae9n1 22 e1zf2szk7xco n 43ui2gdgp172 7 c1l6buz4dbtp 21 4sj6xxlfw2j1 u 6x5yo6aiqn8b z -qlaegfgvukiy aq 110ey8onuwdw 6x5yo6aiqn8a \
@18,4 2q6jg2bf31ob 3999hddl2w4w 1 1 34jadwrt3hr5 233zveb9n4cp 1 1 2tr3umhbx0p5 2z0ws5x8d4wi 1 0 9b0h8cswglm787 @18,1 1jlo7908rmmw 1 7fssl1xjhash 1 \
1flpx4txm8lx 2 149ohmcr2f1pe 1l lni9t2izhb03 n nbws3lkajp2c 22 e1zve4j2cq2b n 43udaufo3ugk 7 c1nfwj98235y 21 4siahjk34u44 u 6x5w5k1is7x2 z -qlaedtk50qu9 \
aq 110gw6ernle3 6x5w5k1is7x1 @18,4 2q3p44ak0i6r 39hbv25q0kmf 1 1 34iiyftf9mxc 236aq976dze8 1 1 2tqstwalk697 2z1sn45l766n 1 0 3un4itz0csn2b1r @vs,1 \
1jltej0y9z8r 2 7fsri62cutj0 1 1flkbbtc83gl 3 149sv44947t87 2d lniq4hml70vo q nc1zis511nfe 30 e20bpjmo2fxw q 43u8j7rij3su 8 c1ppgtisr3a6 2b 4she1navwlod y \
6x5tn0pacnlf 14 -qlaedtnaujvq cx 110iu1skrjfv 6x5tn0pacnle @18,4 2q0uqvh7pjrz 39pe7xblz19d 1 1 34hriz16q8vi 238lkw3vqvh0 1 1 2tqht69nfnya 2z2oi07h5xun 1 \
0 1je3iwucifibdwl @vs,1 1jlylrmqidq7 1 7fsqfadyb3v1 1 1flepj6tntq3 2 149x8mizk3ucs 1l lnj6fvzvjg9j n nc76ye7c9f7m 22 e20s0xzyevbr n 43u3rlm47hi7 8 \
c1rz137wiqwo 21 4sghm3h0w8sk v 6x5r4i97mglf 11 -qlaedte89pie b2 110krwe4mha3 6x5r4i97mgle @18,4 2py0cbp6k8bz 39xgjyvif7fc 1 1 34h03iezyjql 23awfb1g9mjr 1 \
1 2tq6sgeh5e4j 2z3kcu2wyj4x 1 0 hcsgf31fepow63 @9s,1 1jm3t06xw2wq 1 7fspcem30bfu 1 1fl93ph7if5a 2 14a1m6qh6e9pm 1m lnjmrdxn7nng n ncceft5wjyo3 23 \
e218cfxq32po n 43tyzyq929nk 8 c1u8kyvjsu96 21 4sfl71f2el78 u 6x5om2q0wq4y 10 -qlaegfbzsfr0 ay 110mponavf3w 6x5om2q0wq4x @18,4 2pv5wgs8b2dz 3a5iv6totwgp 1 \
1 34g8o1yrfr39 23d79hzyi1ht 1 1 2tpvrqp2b95l 2z4g7lrxa0zb 1 0 90xxdub9cu7xr7 @4w,1 1jm904mepgeg 1 7fso9jlb87xn 1 1fl3hz357yet 2 14a5zpauw6pxr 1l \
lnk32mm2dtbf n nchluxn0aqri 22 e21onom598dn n 43tu8euu34c1 8 c1wi5kopvy8k 21 4seos15p6nyo u 6x5m3k2phsba 11 -qlaedtg3uvv0 ax 110onj7khkpm 6x5m3k2phsb9 \
@18,4 2psbfak40wj1 3adl5l6entok 1 1 34fh8lodn1xo 23fi3gzgzw3n 1 1 2tpkr15ej5gp 2z5c2baiti0s 1 0 3upgairt16sp2fl @4w,1 1jme7ad9q87v 1 7fsn6o6wo5h2 1 \
1fkxw657aalf 2 14aadat7zabc5 1l lnkje34lwx98 n ncmtd82bczpo 22 e224z54oscbg n 43tpgt02h5rj 7 c1yrpf37amnm 21 4sdsdnyzsq85 u 6x5jl6cftv7k z -qlaegfjxxp2u \
aq 110ql9vs9y5k 6x5jl6cftv7j @18,4 2ppgwsuk4srn 3alnf5xxdkcs 1 1 34ept5jr1mpk 23hsx802ax2c 1 1 2tp9qbrhezij 2z67wymqa0lw 1 0 2ddofmarquahft @3o,1 \
1jmjedc98bvf 1 7fsm3t9givaz 1 1fksaf26df63 2 14aeqvtkj1jeg 1l lnkzpen0gktd n ncs0ukwmysh4 22 e22lagn3bzvl n 43tkp8wzihzh 8 c2119mb5cvp8 21 4scvzhvcbsuw u \
6x5h2ri0yqrp 11 -qlaegfes79yv ax 110sj1bjsrf4 6x5h2ri0yqro @18,4 2pmmczhadvwc 3atpnx4iflq2 1 1 34dydpks4na0 23k3qr1sytzx 1 1 2toypmjaknte 2z73rjskcmsd 1 \
0 al3joy1cr3jyv 7r7xwuooq0z4tvqff28 1jmolg9vfdh5 1 7fsl0y8ia8l6 1 1fkmomvuqziz 2 14aj4imv9w2wa 1l lnlg0tqh6ivj n ncx8dqvg129e 22 e231lvqk1xxr n \
43tfxo39ojw2 8 c23atfg4444z 21 4sbzltj6j6m2 u 6x5ekfkpcqh6 11 -qlaej1rwei2q ax 110ugqeswdr5 6x5ekfkpcqh5 @18,4 2pjrru9zv8t7 3b1rvuqfaazz 1 1 34d6y9rdd8x9 \
23mek24rjbfm 1 1 2tonoxgtm2x3 2z7zm2s1qeb7 1 0 2a6mzab0mkjx9n9 @c8,1 1jmtsf2fmgp9 1 7fsjy3yqhvpk 1 1fkh2y1jwd3o 2 14ani3snd6kky 1m lnlwbzj6zs7g m \
nd2fulw6qheg 21 e23hx1j9v79o m 43tb66adtf8b 7 c25kdyujtwup 1y 4sb386xozq8w t 6x5c20in0dn5 y -qlaegfk9oafv ag 110wehtm85hy 6x5c20in0dn4 @18,4 2pgx5d2czrsc \
3b9u2yrxdxd4 1 1 34cfiu3f8kct 23opd590k0tb 1 1 2toco8k255f0 2z8vgjl74cmp 1 0 9i9tttw6uxix0n @64,1 1jmyzf6qht6k 1 7fsiv9b9ghkd 1 1fkbh6mzs6u7 2 \
14arvrwrx4f4s 1l lnmcnd75cv7n m nd7nena8ioau 21 e23y8f788a9v m 43t6emhtxzjc 8 c27txqrc6g1d 1y 4sa6v7et3472 t 6x59jqe1cjk8 10 -qlaej1xygwgo am \
110yc5c3a9pd 6x59jqe1cjk7 @18,4 2pe2hjo1i1rf 3bhw999a6lz5 1 1 34bo3eku7pp9 23r060emkkhs 1 1 2to1njszrrxx 2z9ray817iwt 1 0 pqa8ypfwvduml1 @1qc,1 \
1jn46b5uagqv 1",
  "7fshsff07dlf 1 1fk5viko7lik 2 14aw9ed6yylkr 1l lnmsyhjplmz3 n ndcuwdijpgrs 22 e24ejjjsh21b n 43t1n5qacpw7 8 c2a3i8ze9f0n 21 4s9ai9lpi0pi u 6x571d4evu9m \
11 -qlaegfekpn18 ax 11109v6c9nao 6x571d4evu9l @18,4 2pb7sdwog7k3 3bpyeq6r4dym 1 1 34awnz7irsi2 23taynlo4jr1 1 1 2tnqmv7m3v6b 2zan5aokoy0c 1 0 \
96h87mefxva529 @2g,1 1jn9d5qkjsop 1 7fsgplpfqp9c 1 1fk09uvzqiln 2 14b0n1h783987 1l lnn99l77cibo n ndi2ejoduvgl 22 e24uun7a7xdw n 43swvph446d4 8 \
c2cd2qj2dsrn 21 4s8e5o7tvtrs u 6x54j0rhbdx9 10 -qlaedtc0dws7 ax 11127k7y3h2f 6x54j0rhbdx8 @18,4 2p8d1vlw7t37 3by0jdkln6fi 1 1 34a58jzddvpl 23vlr2u7rirv 1 \
1 2tnfm6rwrbu2 2zbizkyu9mht 1 0 3uoxh4r7zz46ott @8k,1 1jnek09poni1 1 7fsfmrwf5arq 1 1fjuo64auhyb 2 14b50qdyy5rd5 1l lnnpksex7zwj n ndn9yiqqgqc3 22 \
e25b5uf03eyr n 43ss48hjoctz 8 c2emmu2lz0lg 21 4s7htkj5iqsm u 6x520rb6eogf 11 -qlaedt8lvoha ax 111456xf4avt 6x520rb6eoge @18,4 2p5ia0lahoj9 3c62n7f36sgs 1 \
1 349dt4waj1oz 23xwja4c10o2 1 1 2tn4lihvc2on 2zcett2umkmu 1 0 7pmfau2o1kqy2q7 @1bo,1 1jnjqure9sev 1 7fsejxzxgz9u 1 1fjp2g9g9f43 2 14b9eh3n4x3dj 1m \
lno5w37aubuh n ndshkavbvs4r 23 e25rh57dpqwp n 43sncqrgn9h6 8 c2gw6jkv4d9c 21 4s6lhyjrx9v2 u 6x4zikro5jfi 10 -qlaegfcqyb7a ay 11162ran22ar 6x4zikro5jfh \
@18,4 2p2ngsog9thj 3ce4q7qh6x4p 1 1 348mdpy6oc7z 2407b9g3gjgk 1 1 2tmtkudhg0iz 2zdanz0mgsen 1 0 4jdhzlo1v3xgij @m0,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k7 .ordinaryEdge ((StaircaseData.B12K7.ordinaryEdge.cells.drop 100).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block001
