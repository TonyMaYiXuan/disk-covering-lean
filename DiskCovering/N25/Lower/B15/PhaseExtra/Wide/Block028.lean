module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.B15.PhaseExtra.Wide.Block028

abbrev Row := PhaseExtra.Priced
abbrev accept : Row → Bool := PhaseExtra.ok
abbrev blockSize : Nat := 32

private def shapesPayload : CompactData.Payload := ⟨3218,
    "w 0 2 2 2 3 1 1 1 3 l f 0 g 2 @3,3 h 2 1 h 4 i 2 2 i 6 j 2 3 j 9 k 2 4 9 a k 3 5 k a l 2 5 a b l 3 6 l b m 2 6 b c m 3 7 m c n 2 7 n 0 f 2 8 f g \
      o 5 0 1 9 f l m 5 0 6 7 f l @e,3 6 9 f m n 5 0 7 8 g h o 5 1 2 9 h i o 5 2 3 9 i j o 5 3 4 9 j k l 5 4 5 6 j l o 5 4 6 9 0 @3q,9 i @3q,1w @3c,t \
      o 5 4 5 @35,b h @35,1v @2y,l l m n 5 6 7 8 @2y,4 3 0 3 0 2 3 d @2y,g 7 @2y,4 7 k 2 4 @2t,5 l a m 2 6 @2j,a l m o 5 6 7 9 f o o 5 0 9 9 h @7,3 2 \
      9 9 j @7,3 4 9 @5a,5 @2c,4 3 2 @2c,11 d @4v,9 n o 5 0 8 @25,f l @7,3 6 @2c,9 1 1 @4o,w @7h,r h 5 0 1 2 f h o 5 0 2 @28,b e @28,1l @9p,c @c9,b \
      @2f,24 @9z,7 @2f,7 2 0 3 c @9e,v c @bq,d @dv,g @25,1p @6b,7 k l m 5 5 6 7 k m o 5 5 @25,7 1 1 1 2 3 f @25,k 7 8 j 3 4 j 8 k 2 4 8 9 @j3,4 9 l 2 \
      5 9 a @6z,4 @gf,e @lw,7 f m o @7,3 @iy,8 @2k,8 3 2 @2k,1g @gn,a @2k,r 2 @o2,j @2k,o @by,k @ty,s @a7,c 1 1 3 0 3 g @2y,15 @cm,s @av,7 @oq,7 m \
      @7,3 7 @m7,7 1 2 1 1 3 j @2t,u @10o,13 @10h,5 @10a,13 @3c,1w @sa,7 @6h,k k l o 5 5 @9a,4 @xc,5 l n o 5 6 8 @3c,6 2 @10h,l @jo,5 @10h,1v @r6,c \
      @2y,1u @fd,u @13f,8 @13c,4 0 3 2 @pk,c 5 @2y,4 5 @113,z @81,h @25,1h @15k,e i @7,3 3 @gu,5 @17o,6 2 b @25,l @dd,5 8 @25,i @cb,9 @ll,8 @10b,5 2 3 \
      k @1y,p @ti,v @in,7 @6p,6 g h i 5 1 2 3 g i o 5 1 @fp,i @x1,c m n o 5 7 @7o,7 @cs,4 @cr,d @5j,f @iw,10 @30,13 @107,4 2 @30,h 5 6 i 3 3 @1jb,5 6 \
      7 @m6,4 @ay,4 7 8 @6v,4 @8y,a @1bp,n @y2,e @9j,b @2y,2a @gk,8 @2r,5 @5w,h @1vx,c @2y,1f i 5 0 1 3 f i o 5 0 3 @ct,f i j k 5 3 4 5 i k o 5 3 \
      @sb,b @3q,2d @1vx,c @9f,7 @sp,9 j 5 2 3 4 h j o 5 2 @15i,q @3q,7 @15i,c @3q,1l @a7,u @2r,1q @6a,d @pf,i @1j1,5 @1gi,d @2r,14 @w2,a @fw,d @2k,d 2 \
      2 @17f,e @2k,o @1gi,p @17f,9 @b7,e @17f,e @8n,i @ru,4 @5w,10 @1gw,15 @1gp,8"⟩

private def pricesPayload : CompactData.Payload := ⟨5978,
    "1u5i88t3y 12yrnlxz2 1a2n89j8d wxptvv3c 194frcl0w x12kvi23 199cbmtns k2dzrd9s jsf13jag 1o3aflry4 sr02ih61 1n56jje1d trus90fs jz4mjx3e kim151sw \
      12oktprgx 1dgsq4xjv wxhiua68 1dby40fah x4iz1q49 1inpmz8k8 jpe3jw84 k71yi1fy 14juo1636 1qwu2yzxs rs56corw 18qeagp6e jp4pm9bs l0dmjdmm 1e7p1g0jm \
      -8f0mqq07 -4dy7em1j -4hct86kc -4j8if795 -4hjlxv61 -6zfoezdj -3tu61m9k -i6fmaup -1rxl8qm9 -bevz5zgs -4hu2wx4f -7tmcsuh0 -ybog1f6 -3k178nk \
      -5bp20jma wkncr9tf 1beikbfzo yu09xj31 dg5zs3xn edrammdk 9vs66mcb vjumft96 1fn5mdcwi 12esqfplo dedc3b62 gb8rn2go 9yrxy2s1 10a3xqecb 1ir7zr3hr \
      167gif84x ewqnpc48 hceykqpf bhqaybe2 11zqqrsy4 1wsqj4q6r 1sjlpks2v f97d4q29 px0rsl06 eb8x8biy 1pyl2l8ba 1prtdar7r yhgq8h3 up1jbgnq h30zq6v \
      h4we3rl 10pal9o9 15iyio1w 1440dpai cvnh7c0 e2ppp6k cfumqcg 13vtdznj 8c6onrre 826juwbm izveiet 3u7n3c4q id2yka3 1gdighzzf 1d8z0cxhq 1whjbpfpt \
      f5vkh1ou jtst892l l33xfl50 8w817ih0 ak46xm8c 5cekenoh 3scge6gk 29x81b3b 1x0iyucy 3eq9bguj 2qnk0obm 3cbrptf4 zfkzqd6 yqm2n60 177t0pjt 7ytuiv79 \
      10kudq222 10ga9mbg2 3lj5591h ggmk8pld 3l2zzrih z42so1qc 1ef78q29e ulxe66oq f8s0neoo dadt1pa0 994zvn7a 5zwjjrmt 8jl99y3g 95wvkd4t 25tfesv9 \
      3awqjs9r 2bgqhwbu p9fb91ke n6z09o1l 8i27hm4h aaburxfn 3gmr1l56 3rqtqzky 11vtfh8bu 132w2sxtg o7dluydv emtpcbud 9cloadqk 92aof8lq s92vdi3 u3a4nke \
      g1vmzyw bfdsxf1 6hqjxoc 63gbm6j k8ai4wkg j72jzbpn q96h2z17 5wuq7lea 7o8puamn 834c3rdu h5ie2o7n evs3s2lp inyaud5n 519hncsj 5h8stn4k 6bbzhejz \
      gjrrt0hv ggzllx4p etew5zaa 5p50qo02 53o1u0t3 54j2shi8 bb3niek8 1d4ldx2v b4icl1q1 nce59ze mys9tzo 5ab8ziqm 140kovm2i 13y9rm9ao soxjkl73 epnzo7lc \
      ajs9vv1a ake65vrl ifcjx57 hstzi6t b614qhy br6b9a7 4zhzze4 52mfci0 2qpbkvq5 a1u7l4t 60qe32p 68tw5zx 9edh43x s0t5yiw 1nd5zvkt 4ulzyjv 4r5ifuc \
      1iap4jic 1o62jnht 7fllnnl 73cw3qy ds7beps a2qvzk0 n56n95j 820ns5q 73gx67t bcidvbe 1180tx7d 9mhqaww 9qq79ns 7bi93mw 81vnbnx 2mt1y5nx 1n8ju7ba \
      7y9q4s3q 562tij5v 8pcoe3yl 68f08g9o 1j6cs2i6 1n83pf5y 9ybigfrj apmk7lyn 3afwpzko 7n0rbjvk 1bc7kt97 2wso408r 89801j6v 28zu5wwt 9gzjcko 5jaz7a0 \
      6nrflu9 4rrlwef 652x1ef 46apzt1 5hxj964 2wgh0cr 2uy1eu2 bnc5b59 9avv0ut 6ezrda2 3qw6j1f 2oluz15 308noxx 5ja6s6t 8fb7zei 4rshq95 7lbzuie 46brmtm \
      725bm4d 2wbzmy6 2v1h18f 4tc5i8u 7i8yrv5 8ewgrr9 7ekqi48 2ok3ky0 30epscu 6co0vrg -zj123o 1mtj6l -2jx3q1 -8fp3m5 s5ij8 -h9yvnn -1q6dky w3afcj \
      67b9n6 -10ij6jc -btyac -421rqg oyqy6i 13cal8f 3etocj 2f6tr1p 70jduoi 681db5s 132186t 2scvgw1 yncs5s 5xoa9iu 96ch098 79em48o 2fmzv3f 2z7rq5n \
      1xckpko 7brgctp 979f3v9 942lhea 2mnj4lt 39qcamj 2lqpzz6 84eclpm 9q446nr azhstcw 2qmhc19 3pec0nb 33eoe7q cd6b3hj cdupf34 66dkhg 6581clt 32i8za \
      32c7a7 13eatwt 3sh15bi 3rn89w3 h9ckb9 1nfba5p h5kvmh 15cm0zp 14ddo27 6nqvyh ivz9z6 31ihgv 346227 4j3n1n 4hfc5c uc4ch 226zf6 dssu5 dxyf8 6pujug \
      sbyqq7 u257qj 2x8mgy d2w39k 33nl74 2v4bavs 10oifmk 2km23m8 g9we22 em78pa 153aje9 5c48jy 6d0vzkh 6ds5q6f 2mspps 35drukg 2n402r 6drx9xt 778posv \
      2jn63s4 2ul2zuf 14wy3ko 109iyqy 3giyh0k 32ie502 4ykwxwy x9rd3p 1bpokl6 1hrj2pq 3ccpll8 3ceu4gu eqsr5 1o37g9p 7d0hn 7cvt8 2e94m4p 24x24oi 34ltfqw \
      o22aep venzkg z7w24o qxip7m kzwxr7 pxmzhs 7nm21p 7deune 9geu4p 223typv 2i8fnuo 28rrokb ra4e3i tqg8ic of4jc2 3cbrh8n 4vza594 66y3hy0 14s2pna \
      23k4bc5 1fnvyzw 1tjkf9 21pc45 1gfme0 1c51sd twrd0 1b6mow 93lp0y 1o1t1d x4r5a 6jiogx 20orob 4kaf1t cpn337 16gkmg w7qfu 6dw2oo 4btdp8 sf6mc mxfci \
      202vm2 2o1i14 6skbi6 1dyl8c pat60 a8u8o0 pzfsgr 21344h 1j2agc okage 17gv50 oo048 1r62d0 aa2mxv dmtf29 cu1wsw 2bnp7s r8y4z o0ssw 3ih7bh 1b63158 \
      4woz5a a4zh2e 1isydj wj8kf 2v8xu4 lllvu8 ilpcs38 9elq3ep 8dkaw92 6nj4s5b 864o4pu 5p043tf 6qw1zg5 32t85c6 30t9yzi klwohqh 6l8xhty 7k28sut 462u3z5 \
      2rc4sok 2zqgaj3 9ei14c3 c5bgwdl 6nlc715 aqiok9n 5p2hea9 arj344h 32mb4jh 30zjs97 6cdpjp8 ezbztwv 5bqy3jc 8wdlix1 2r99g7f 2zyoa7o 759jbqv -2i3d7sm \
      8o4lhy 3ipr48 -lep4qc -161s07 -14ly6ss -1plxdp 108ahpe f3yc73 -36bidq2 ejq7w8 -cena82 ohn61e 14e5w21 25fx9o 113370 6ca5cjs 6bz74l1 iihg1 35t316y \
      ihlh2 5jxsio5 aqsvse7 9xm2odg 29w6clb 42h5f56 23pp644 9yvr3vg cnyklft elavdnp 3e3psua 4yq36pn 3wo7jp2 bpjzfsd e845kq0 gn4q93s 3wucwx9 5k678kc \
      4krvy2g mpdt764 lwcitdn 1os4p3j aqny695 sr3lyk tt82mq 37qxay 3vel4t 24urmp 1clmph w9q3r qsktu 1ok868d 3fx7jwr 40iti7e mt71dq 1ifo88l qlpgca \
      8oozexn 3v2j3c9 81y6zun 1mmo17i 1id58yw 3e8kbaa 2jk4lp 4r3m9o 3ekala 14o07d 1ifren t4pdw 619jau 4tom8j 2cclzk 27e5a4 utmzq 12k2kd 2z8fdj 8at2s9q \
      8cfjr1k 1h7gkn 452fvqp 1hhve7 igfnsj2 j58fl4l 3cfx692 8mnurxg 1kbas5r 1iacstr 3cynenk 30weu3t 54xytmb vr8lvn 1cjxood 1hxjjom 20ghj4c 1dmiipj \
      29mugam hnf8zb jvwcil t1a5y1 ena831 bdxmlu acktui 4l0yvh 38lvv5 45zldq 4nx35qu 8ud9ph8 7ei9w12 1z0k589 34pkbwz 1ng3tq0 bt00tr9 210h89 bu3pb47 \
      10df0f 10gt9j 5w9pije 6gw0gf 6brybl 2v2f0y 2x9i5j 1nro3h 2362i2 gedih6 2xxkdm 1n4upu 5tympn 31s3cu 51pslj dvmatt 1zp9yg 1msavn jpxdwb eldp0c \
      1rt0su 1f1ptd 3odtyj 48wxeg 597krq 2e6l59 1dtz5o 7tup45 mn5gz4 31pani 2b2mju 1ewtvt 2ign5z 26xk44 3izwnd vikybt lct9eo q2ckxt 6p5rwy 1sy2l1 \
      1vl6cq zin791 2lv3lqf 5vujmm jspgsm 3mc6qq 23roht hcpf4l 27v1tma cd3xjqt 835pcd9 6o4ensi 4vn0g2l 5geccrh 2y0btyj 2y6479w cbu8ma5 3ucjx3h 3to29zd \
      8yobfvh 5lj7h01 4vrlvuy 2v9wkmd 2ux0xqy 834wtbr b1bm1fc 4voooym 8i2nu2u 2xvpceo 2ybbyrt 5tser72 3u4yvo4 3tugye3 9yciy1g 5lj0qrl 8pnmtic 2v5r9xz \
      2v17sdx 4xxpd99 -zt03jw -nc7gue 41hxjs -g580l7 25j08c y4e2xx -4fa5dd 5pff6r xoy9io ml7o9h -gm8jmq -fdxvcj 889qi5 yc2fec aljajp 9fhv87 3lbonvm \
      3lj941t 4jncek 1qfubo2 4jwx5x 3l96obx ajtdgl7 btuopeo 1gidf96 4t057wn 1mvhzrr bbp0e7f arzqiyi dizos7s 3fbldr6 43b3eml 4asds87 dj2w23l dim1jt7 \
      fjsg6x 6nlhesx 7nd2ku 7nmlse hk0rut 6qg27au 6r9gxdt 8gh270 396vl7j 8hhzs9 6r7zft8 719p2v1 1uvyq0v 31cadzr u2idc5 svkcxu og5zx 91nvrjq 91h5wi7 \
      c7r0z 4im5l56 c7hye 96deig0 9w6mcoa ckgluel 2vb7crx 3xhmv6o 3n8iilr ckjdine ckhj8ef 8z0s0t 6819j68 4fwzed 4fxmtp 1v3b727 5e34l4s 6644foa qxyxc4 \
      2h76inu uu1hpb daza04 @1,1 0 6nhn02 0 0 62lhqpi @1,1 0 31aqvcr 0 0 njdimo @1,1 0 brorbc 0 0 2ly0gw 2onxct 1961rp 1iac2e cgk0jh 17lmou 13fhjj \
      2m6yjcl 1rexip 1oqvhj 1g964n 20lnaf atqpwf 21cpo5 1gngbe 187n2w 1gbf1n 4694rz 1fbwjd 1iu78d 19ebih 13yrfq 79dpme 10z5bj 13vlat 53e9kp 27uj2q \
      63n4qi 19u7s0 19e3z1 19eaxj9 2bwzug 7gvc43 fdjv04 6d1v3o u52ls uyqj1 6a5jij 2d18rw r5phfg cfkt7a gq43q0 20eci0 otpfj 2wiulr 90q004 7tkv7tw \
      5jetoe2 4yphrar 3raa2eq 4vi9543 2xx9ngp 2ykylkh 9hsg1t1 3ok816t 3o8x5yn 5kjh3rc 2ze0lml 2y2ggyy 6av85ua 4ghbpq6 5jel906 7dxwnbb 3raydy2 5u1uj8d \
      2xuskzg 2yni65x 5mtzy80 3ogiodw 3ocbxha 8tkn7yp 2zbgrev 2y4ksyr 4jacu7c 4ghdk8j 6ey2j0h -asdx0k -5gn333 anq4vg -4nq3tp 29s71i w74lsj -5fmaq0 \
      -xh1px x1ua1h 19xrqz -1ud4g1 wo55tm 8yykxm -4y7t6g 2bpfc0 g6dtak 4a4fiya 481wycv 7qg4u4 20p6ei8 7mpic6 47xkfz6 705roah 8npbbdl 1hitepn 31t1f9g \
      1u5sr67 8rns63t 7nchdn3 a0ogbrk 2jbtr3l 2wcq6ct 3bmr5v5 a0py18w a558zfr 13hj3v6 4s3irbq iu7cr1 ilzgxj 19l7yiq 5ecpk8j 5c1i3sa kiebts 2eefrz9 \
      k9m7ay 5c1no9i 5cmibl2 12a5uq1 2fgofsb hfnkt9 hdrmvs wafi0v 9b50c6g 991lgpy fg5sui 4fcdt24 fconj6 990cq3v 71n1wsr 6wgg5ik 2t54jlg 23gminf \
      2r2pr18 6pyaovt 6q0twdn eeyk5 3cw6if1 77awx 77877 g9a632 30grop0 34eua77 7fphbr 1ff0t4j 7pg4tl 2rq4nyp @1,1 0 1dv2bzc 0 0 1t97ltw @1,1 0 wmlswy \
      0 0 1gypt8x @1,1 0 qhcwmg 0 0 1vvj61 1rbgsi uo4re 17b5dt 7jszub v31zg or9em 1njoxwf q7vsn y2vxw 8ozo2p 1okd7i 12h8yt 1d46da 1g0xvw sxc6g un6t3 \
      2210zi 14y232 120ena v0xu2 i5f9z vizx1 126w5a 1asnm9 3s1ql3 ywws8 svd82 1km3cc 1q9psg ecnmrs 1jwhfu 59fm6b 49es4o in3j9 i64ky 3igtii e6r6g2 \
      1n7ji6 c9i77v 2saps7 qdog0 mishv od6x6 35buw6 4woihp 8frg5kj 5c7zkro 4l8fuvq 3ou00xz 5hvzsad 2yktz2d 2yvq5af 8t27529 30pi8ox 2xemzgj 8p7pswf \
      7f13jp5 42dcogd 2walo1d 2xgiyzr 5c7b4ld 6ms2au1 3ov4252 6ufxeok 2yj3cs1 2yxpo72 60qr2uo 30mkh98 2xfakyr 3s90n8k 7clcatt aimzgd6 2w9nmkb 2xi72hj \
      58eb1de -kb68t2 -1dr605 duony5 -a1ayuq -654zam w3qoug -evdx7f -6qv2i5 yicn9j nm117m -8j2z8f -bjnmz9 ed5jua vylm6a 2abxw0 l4t1s 106xmel zzux5t \
      aid1f hwgao7 agb2r zt97ra 5jyarnv 5t2kucn g3il04 2lz66nh gty0x9 bbec87l 9uqfsxz bm2vsue 3eg8gh4 3hnte84 40bf7xu bm4lerc blo2a7l s8pdz 5sr3wja \
      e3lhj e45kt s90fi 7qffc5q 7qvymq4 e3dep 3v4sh2n e47ji 7qvthxj 70x193z 1487us7 3fb0g5h hsbdqv jm1zqu 2qrb94 39q6ly vafhu 1ax9bu ev7hz cgz1w \
      13w9xxq rd2wsj 12ojxx6 aayxo3 9zoe4q ekf4m7 2mnewi 25bg8y tyoxe 108o3s bh0sm e1lwv 12yb48q 9vv4xxx ajpifyl hwb17d 4uglz3c j3h5i4 ajo42cp 9x8szor \
      7xu2924 3om8x72 2ruatst 2y3xaia 3ybx8fe 50ren 3ydm5bf 2ibkm 2icna 1z54oag 403hqhz 40b0317 2x8czz 1zdkthw 1g4j43 1g1tgj 21itfp 239c8s jn4s8 ml09g \
      6lcg94 he1zb hnrrl 9a0u9f 3cy6kb 1wp2u7 104j5t 1ympff 5owdk4 vn6ck lwmc0 obp9o qoz2b 1jg93m l1lyv h37tr g5v9c lniho 12yerp3 qvmfc q16ed 4ikzby \
      1ca39f 1u8vk6 jrzj7 mn5pj kslrwf mfxjg w8i0d aey5u6 3e68px eft9b f48i1 73avqo nylr8 16qg6e 3l4ohs cklw0v tqs4i c0znq 1p79al 3azytk aau1vuj \
      67xzqx0 6kawqje 4jp9u4f 5eofyxl 314vyak 32ewr2c b8oec6a 38n0ssk 35qtlpq cqkb83v 87y0a29 3shttl8 2qsbdbs 2v17phw 67wyu2e 8uvuvgx 4jqdy0z 7qtpa5r \
      310njl1 32lqbry 7ki34qp 38efvno 35uf11i 593b7q3 8by21gp a1z7t6t 2qq7byt 2v89uxc 74kzx36 -wxmv4n -jkcr2t 4dx55y -9b8j0d 49kkbh y5jzy2 -jxn96a \
      -kq6am6 yntlhr hfha4n -s6ipze -bn0fdr ql8gqh 115jb8g b20oir hnl7l 7m6rm1g 7m2lp9b 8tksi 3sxxkcl 8tfyw 5efdurc 9iyc5ji 8h1dbow 275hny7 3g6kw32 \
      1yegljx 9rnewsw 9poiv9l bcfqaqn 32swilc 3kp1yv4 3lf57t9 bcj4t8a be5fkzh f65mff 5ky23qy 7gn1kf 7fkux0 q4n9m arto5li arqdtd5 d1xsl 5dphjpp d1tt7 \
      cx8cda4 cnfnzbp h9iiky 69wk9ks 8dshj5 8ka6pq 44ky8y 4xiqvo 1it9ms 1x8t3f pjm5g ldpb8 gvn30l dvlqzb ijb10r 4r2o7g 57vefm 6chydf 6wzccb 5qeur8 \
      1rohic 2r0bgz pbm9z ujmhs ja3oa5 8pfyhcn 92j21mo 960fu1 4b8yr0a 9jsfwb 92hg6di 9buo9e0 2c2fvts 42wkvdc 11tryux 10rsmjr 2cc8a84 1u2qjl2 3aj851e \
      kpy22c t4dnem 1165lia 4hxoai9 40anjvo 5o7k90c 19rzd44 1lq7ajv 1ss937l f9q6pw 8a414d4 8ccv2uf 7f0p2y 41w4xu0 7h13ja 24sgtz 283hqf 1efik0 1o1xd2 \
      g1vtr3 wkmmw zezrk opikbn 2npi89 1x952z 35z72c 5xp6mk c7bwvw 1nruys 1a1jvn 1az6bq 1zlpe7 86wieh 15nkss xt542 x6b5h 1f0nii dyc45h 1eavv2 1jkb0q \
      p2vpf9 2vlbsq 579q52 12xppe 13o82q ra7ihp 1hoojk 333v6d j793sr 3sbs96 u1b6s zxt0k rp5snl 1eqwm3 6yeigz hf6jrb av7geh 1irzp9 pqi1g 4ai6yr dc0bik \
      awknpoz 6wyubgi 75zqwg8 5121w3a 65ztmwf 32kjn5t 33face9 but85xl 3ig6cfk 3ed7m6x aeidz49 8dt2ks8 4hhr27p 2vz7znv 2xtd9dj 6wy02o1 9wj2o2e 514lh3r \
      9mvpxos 32eiqez 33mtcmn 7cjmcsj 3i5vytt 3ei0b7v 60i2r1a 89subyc a1p1vd1 2vvh8lj 2xzuamv 62mivol -tzflth -n411rq 2kmuo3 -ild5ua kpljm zqgh23 \
      -fnqso9 -gay2rp 10ugnvh n5pgrb -y8qeqo -tlvh2w ktsp6g 11m0vhp b8zym0 kw3zk 6l6sa88 6l55gxu afmqs 3afrn0k afk5n 4lktfx2 ajn9rvd 9q4inoq 1y7i81j \
      44gkgjf 1sqywyj cjk74j5 ciwp0qv dxq0y32 4104cig 4h400u5 4hcec88 dxvb3zt dwqz8vj 257sbr 6y4apz2 12hdk7 12kh4y 259ojb a4ir6xr a5n3nyd 12gmvx \
      5206ryj 12kw55 a5j2png a32519u 5qrr4wt 3xvop65 289ad61 28sy4ng pi1r3f 19sp17l 1auuzf3 9vu2ir i5tr3y a42lvb 2fnpo3j 3tc18pg 2c5o7q8 12xv65d \
      11dvhq2 nv1yic ql1ato ck5ap8 pnx3cy 55gxgv 4z1vtq aiznx2 42c31fu 9iyjcd7 9z6h8r8 1n5e8m6 416l5dp 1py3v6s 9z95jzm 9zq1sf9 7023tu 4y0e38g 3gw88x \
      3gqd2j 7d1xbb 8on8l6 axjvbd 2dbjl9 3iomuw 2zeeck 4i6h6nt 7g6i9f6 8i5q95o 1n1wdzz 33h7wei 1veyijf 6h4eq2b 48frxej 8ojbjh9 1ewl469 1w8v5hg 2wd9hb3 \
      3av4ke 3fc7e2 1ukxzs 1ytfsn i7nn5t 1g00sy 1i1lhx 12jga8y 418fg8 2oy25y 2l3quz 4gmiyz eve0dw 2k3gq5 233fh0 21yrou 2a3fse 5kp0qs 1r4nx6 1oll4c \
      1lprlh 2564q9 i1xf4e 1xgyvv 1vsrfg 9797er 3nm6no 71u99t 1rghbk 1vxcfp yr7zet 2rmnih 4ji3ia lafxwe 95nsfo 1gxohm 1k8p5z hrrasd 2lyn80 az3jg5 \
      me77qv qch5n9 2r2ru0 14ogab 4u6dvp jxbcky bb1v6cx 7zbnhcg 7fp4wmx 5bebemc 6688ams 350t8md 37cf7jz dssooij 3gi70lm 3d5tm0z 9s90dwn 6emlgso \
      7mw2ubr 38vxza8 35k3elc 7zc2vle buna7hz 5bgudk3 9yw5pz7 34v2ol9 37l49jf 8rfpwnv 3g6w7p3 3daqv3w 60rz38b 6eoqnws ck7iygy 38oaytq 35p0146 5mzlodp \
      -l7v6ba -qmtaug 1qtg9a -ixckpk 3cwhmh zso9ph -os4b2x -oplzbe 10gcw9c gswhl2 -f2m48v -t88p2d 2g3tc7 1177mhe jwx1j1 242bqe 4dgsiuh 4ejtjol 11nej3 \
      26h8aaf 11wqgy 4e6t7aw bv32dnj dhmlcwc 1r352sr 5do7nqi 1zqgf9y 87u4pd7 ck8dr1n clhagtl 33cfrc0 4qof8os 33nhtcq g2nlm5e g2nvnd7 iwgkh 8175a0h \
      9g2t8 9g2nc 60n0y3 arkab5w ari9kui 2zhr08 5c9w8hu 2zh6u0 ardfntf ak63v41 831lu58 3v47nk2 2witb98 2yi42eh 7hkezv8 7hwv1fp 119k73 3qm0otj ilxao \
      il2em 4a38g4s bnexqcg b00nak4 1unqaag 4rbezm2 1qxv10a b040gy3 az12acv 23smgh 5h9cv6g 11qtvm 11ujuv 8bhio9u 6p21wge 8s0afge 2ca7osv 2gxljh9 \
      32hmpwa 83akow 6c6vo1 9apb0v 25tfas 2hewdf 36519b 6fmfowg 4ahwm8o 8ueyku7 1esj4sq 1xtpg75 2wok7ib 3lciw5 3tr1k1 1ytcje 24lea8 l93ze2 1dg81u \
      1fakyp w5bhpp 34vk8z 2v8688 1xs9km 204jlz o37fbw 395bko 2we2n1 273wc8 2mrfjs 980org 1yqr8d 1l5qjz 1i3qrq 21n10q 14ayhpu 1wu9o4 1il4lx 3zy5tz \
      2rif85 rrtbrm 2pvem2 2nphkr 1bwpjhp 2vkalt 51ya5u jfakrt 7m7sdf 21ernf 2edjsj araxvi 2fgx9t 9c59p7 hlaexo t6h6ay 59z2uh 1dd9pc 7w4kcz j4npka \
      ls80rh9 cerk4ga 9sjdjkq 7awibou 7tbioqk 3sgt6xs 3zq3hrq n85fzbf 3ph9ybr 3kwn4cb ckb2ds5 8qy8m90 9f0xsky 3q2inwq 3m91kze cenmf9b fw1mk5q 7azlqg4 \
      cj1q1ck 3s889hi 407d9in gp53upl 3oxgnnm 3l3cr4g 654f2an 8r3hkvy jhss2s8 3pqc9sv 3mjunzf 8rk20m0 -21ke10v -1ay6gzz 9uvvj9 -jhe06w kc2gcc 126eslz \
      -1i0p2m3 -134mmhp 1292knf nko0ca -n425ez -18pz2tr -1btxfq 11es2sh kjrjiu 2y270a 8g8twpg 8hrgtmd 1gn6zx 47rni60 1gwnc6 8hci3p6 dpzn1bd hv1r7bb \
      2wkq37p 648cr4q 3s4pjso huv7ecm ekfkrn0 nfhhqpw 4nnz5jc 63zmbyc 7ho4pgo nfljakj nfggspd 84py05 bnqo63i 41n9eu 41o4xb 3oenl q83ig38 q83k2jy 1u773 \
      d40uj27 1u777 cvwx3bo cdanna8 1hiq52h 5ykqzg7 or6dj3 psfs4h 1ihpzz0 1jo9neg 2z7ef7 qtaggg 1gr2fc 1fmr62 i7s63ay ms2zma9 nngefql 6f2uyz2 8c11u98 \
      6nx3my7 nnnbn63 nm4rzv6 2xr1se bspmcn9 1gqjwi 1gtxpt 8sunu9 5fzg24 8lsrjr 23hitd 21t18e 3bbo8s 8z3c7ss u55au 8yr8jb0 f25ii f1l7f 4h94722 9b5hwaq \
      9bxrcdm frmbyk 4jx5pgc 7pmawn 7oyy34 8ui4qp 8rwntt 3f2ubn 3fyas1 1gjo9q0 1qxzls 1wdl58 xddm1c 4zp8od 4jzdj9 2m1ot4 2pzhbs 17w0fzc 312yat 2t4nx3 \
      6by0jq 6mige7 qu4o7v 2fmb7p 23ug89 26b5zm 32kfj6 2kdd0db 2q6441 26dcxg 66oyek 41si0d hpdmfy 3f3xva 3k2fbf 3lbsu4f 425ggw 6cxymr j2fkaj fpz9qo \
      4q5w94 4k2lzp m4icio 3lan8f fb318s yji8lp 1jt83yn fgngny 2e9z68 15yfg7n k2z7vi 44msrtn9 2ijs4y2f 2o5e912c 1ug7bg16 2726hbf9 54shy88 50ipro7 \
      523iiitd 1y2dtsc 2x27gfo 2exy50xj 1nes65cp 1yl9pj7k 6bhg5y5 66vcfx6 2i4ua3ur 3dhobiom 1ugklnng 2znek3sa 5285ye0 5301bze 1twmir0s 2z0haqm 1y6l1fw \
      4msnu7zq 1n9rya69 2nqgsn0l 691dchi 6azzcgw 2m9uurwb -j74yjrn -cy17ddl -9c16qi7 -f5yb5po bo9pcg6 t96vb8 9i60ecc 16ymcrmz 14hz30p 17b0k9so \
      -9s4h4q1 -78jwi9u adm1u6m o0yrtu ay9ijuk 1t9bi71j 26rdg8zb 1s4etpaw ooz6c1l o9hx0kw k3rarzn 1rgkyalg 3frgs1w4 3h5k8jt6 p554fuz 1dl337x2 pfbi284 \
      29692z1e 3pn3eorc 3hn3xmhq vv35w7t 1dbhbk6h tyfaju7 5195a6h2 52iuixa1 comler 2iusgzbl 6cvzzb 6baot1 550acy 7x52w3 3zdyf6 2dzd8g 1un0no 178jy0 \
      b7iesm 7elfz4 8wkesd 30l4ud 2e9l3g 3mkivl 1dpbru8 1dsik1j 1f6eim oiug0n p9173 p7ezj 8vp5hg 6rmb6o aiztgh 2ani4i 2pzdwx 3kkxsa a7v4ml 8ff26b \
      3786t9 3xwwm0 18ga2c 1hw6hv b9v7t3 4crnyxuc 4bc3y2sb 5nnrv4 25y2hjft 5lssoa 2i1v0yok 361q5v06 2t1l7xib xnnfc37 11rjymyj tthwwxr 2us8joqu \
      3j9v2kk6 1978fzzw 1biwrgl8 kwec32n gvmha45 en71ah hgbmhd 5s3lsh 6qx35a 2nvybb 28gd85 2sm7a4kn 3yypbefu 37y1rop9 140cn52m 1a3sgea2 wg5861j \
      2a3715zy 31nqzv5t 382gjhmt t8sdi6o 15ckqhbf uybaw8z 70h3aj 7411b0 1r2afj 1n74la 10x3j4gv 20l9mk 25yne7 3fh5z0o5 2t3gbw 2yrq74 252b83 1xucri \
      14o7mugd 1gresw 1k19sa 5e3e48 2xlp56 4wfnkr 2cdvwo 38gda7 34dfzg 22furh 7g1b6w 1yatc1 2g1toq 51icy7 1wqd6e 3o5gut 2swjhz 56257l unervb8 2vr9fs \
      72zd9ti 1uekbul aykyh7c 5n5mwv 7sxu6j dmdxk3a 2ql37m qa4quj2 e5jhot9 fj5za09 9l498nm 48e1g6 9hwom1o 1k6fe76 2mdr90ca 1sqrswsg 23a51r8s 1gjv878z \
      1vvypy0z 6g5yhtr 6es88ln 41d34t80 1gzhjvh 2gbnpdn 1sdzaocn c5vjz4s bmncia2 2cs4qqks 1lxi1qft 1sgjrpyf 2gwf6wms 1glkx3sf 2dzy1nx8 6cv6qy3 6im0whb \
      1rdos18c 2g4143t 1hcyhy9 43idzvik bxt471k brwgeis 1o9v1bnd 1m7oh47j 2gg3bk6l -adosxq8 -8oitk4j -6lbmesh -aqd3xuu 9j6mbb3 rqh8ur c0uzj2p 10nqe1v8 \
      14ob970 z7vlxc0 8fos9vg o33y10 7sbeeva -azx1nms -7s09m8x 1m5c4b75 21b25rbv 1metl83e mg8cezf mjw6oeq hw06cfz 1llf8gds 2nn3f8mc 2pv5th77 lxqmitu \
      119xbye5 mg3rah8 1tk6bnjh 2y7kf73t 2plk9oql pulilb5 12hd9wdc nr5b0v1 3ypu4d7f 3zy2wulm dhbqn6 1zkkdotk 6rdvko 6pb2h8 5pxvxk 89fjro 3yi8x2 2mu54i \
      1tmife 19fsr9 cc30ck 7wgy86 a1g1c8 37wbuc 2mbwvp 439bbh 1cc3nwq 1cdc7iv 1ytptq np08sh ypvua yozv9 a0j0vd 7x0170 ccxmlz 2m85zy 38abu7 433qmh \
      882muf 5prwaj 3wduek 2mv334 18za2q 1spupr ddsbqf 4368n8kq 41p3aqbl 6pstvb 214fa7mj 6ndiay 2rvol1kf 2nxheqvd xfnlbv2 15sni3hw dzokucy ekf75y0 \
      105dqqpf 1jbz7q9a to11fq8 gidp04z djsu7x5 8uooz88 7wn4fki 9pm3llx 3fskat9 3n9zpov 1l3dim1 1ahepaj 23jo8p9w 34dzcu3u 2nm57mjd txz352g 11wc1s78 \
      ph3dgih 1rsvtb4k 2in2azqe 2nmfensd n4jlply ynrle6b oeb2wk7 4fpvxc 4lysc7 1unreh 1pddrl yz6kcrs 1s80f4 1zqdzb 2xki3dqu 1ej1o8 1g71si rg5cas1 \
      2dugvw 2o58a9 31geze 2y3stb 4uggx7 2i80zp 4pix8m 2adrjb 2y9bzs 2o51bx 19yhqy 1y7dea 1vh5on 2dxr0l a4kk9q 2u29kp 5886hp 2s72zbk 42myncc js412gh \
      1s7r80 8jx30uc 9dldwi5 4cjcgw 4505f4 9sc6638 c0pheum 1v8sqg khqahg2 6ww93ir 1vtrrr5 c7jtic7 kbw1py 638auy3 28019gp jgh9gvp d4rwgiy akszrdl \
      7as4k3q 6xbmjwv 2yraw2o 2yc29zq machv5d b38oikc 8gqe4n4 6tkacrb e59p6c8 5ma0hpf 2yp43ab 2xsazac d4s43ej jwin59t 7avpayz g5w3pxc 2yjzhmy 2yhywcs \
      5t46ghe aday8dh c96gqec 6tlqdxe 9xov43h hsi6mk0 2yjfje1 2xxhg3s 5c6u22g -1lccuro -1tz8h97 -jr6i3g -1cernyf -4kk6q7 ztmhl0 -1ow4b8 -264bv8z \
      -kzknue 71v79k -a3yj0g -2j0aoe6 9ushgo 1136a0a f1yshp 231nsm 3rg1iqs 3shzkkh 113cwi 1vguok4 11dr0e 3s2kq28 k3ah1m2 lfe5o03 1oco5c3 9i4xg91 \
      1sd5wd1 b83eyp9 jzynddm k6dt97y 4d81w0y 7um9nx1 4emj7au ou31pfz oj8m4dj 68403p6 ayk8n13 2qwfm3f 2s45hot hr2wrm 26op6vo 26hccs0 7zhfmu zayb7l \
      7yqk1f 1kvzwc8 1lbaq32 2024aw s23sjz zjgmf z9z1w 7yu8j5 6u17ya 43meb0 2vpgk4 1hdfas 1q83pw 1zh9h8 9mcq2s5 9ms1oo3 zm62m 4ssddlt znqsm cdrlb3h \
      e9gzygs 5ntrh4w 5gspwlo 2hzhlji 264c15u 7t01u3 4od9e8 91hxx2 1p22wu 1yq5el 3a1fyi b495bdl irwuynv jlvvth0 47t8a3n 7fqg1we 4ejky2j jlzpzme \
      jkxw2km 22mcq3 9s7rnpu 1187gt 11a7e2 f8ozcfd 9t04a5t fi64g2w 3oodcng 3qyuzf3 5tsexna 7h2x0f 5u0d3v 70qed3 257u0y 20iy50 2kxche injwdg 41nd0k \
      jmw5we 1s6cm7 1vjxlp 8nh2i2 6vspqpc 86qti0h 4ykszgn 2ta6ik2 20znold 1pd4d6h 5caxz50 afnnrbl cbfm1c6 1zfcq6y 4kpa6cs 2cba2hy 3dk2u3 3ck1r0 1l5zqo \
      1qggm3 dg4lrk 1tjlt2 1nn1t7 7l4f6y 9gekca 3ypmi1 1gvk4i 2geetc enzg02 2uh4fu 2gp4ct 1rmu8l 1uuyz4 4biv6p 22hv17 2zxc3p 1os538 2m72p5 1khg4jw \
      23qdaq 1rpvjb 2nhwf7 2w9xlu f6e5qc 2cy1n8 26m4g8 312iew2 1kgbf9l 9493s5 9d1j75 ldf2qa 1isoia 1k92xb fgyw5g cnlomx prtiwj sjn8qe 2tvm3t7 3te5gt \
      14dxf2 3su4le 1ckq3wd b024rei 7a5kh9p 6abf2gd 4knjgs1 5d9arrn 2ue4yt2 2u1r1ab dwqqxzq 881tcrp 4wj28dk 33zulz5 35mbieb 95oclnl 3fd9hr4 3djwn0i \
      7a5jtug b021xou 4kp5un5 7s4eozm 2u9768k 2u5r3nc 4qk3mk1 8tv63t5 a2bd2b3 33waae3 35tli9n 8mo33y7 3f5xqc4 3dp512a 6qqcplv -nq2e4b -fe63vj -xb77p \
      -fp5xum 2flkkd xbed4p 8hgkco -189ps1z -orl5y0 jzhdob zcmxme -26govc -cjspw4 yk47ac f9bh24 1jhgjwi 4gen825 44wrplo oeauji 1th6gme mncotv 44oxevu \
      avcga03 c3rjt6z 1nmsh51 4urhmj9 1uegl4i 7m4qmya a6futjo b4o4c7t 2oh2h31 3x085xi 2xhhp1h eqb1d0u elfgbtl 1hu214x 6z4f97a phr3hs pq9s9m 56xpom \
      ch350e bo9drj 27h6rv 4yodc3 22dj3n 1acjsqy 2cx90mx 1mmxd2h kq5559 q7yqrh eb6p65 145zzhh iogxs4 119vpv1 7t0cig 78rxaa fkqnuo 3aom8op 9f97odt \
      9sy0vcf 1dnkeml 43nww57 1fnp2en 9sy69t6 9xdpcbb 2is2oz7 4dgb9fy 14hwsl5 13zu042 2siqmm0 9bmgfg7 9903pb4 17v2f42 41b3wr3 17iqhy5 98zv4uh 9vq02fo \
      2mhards 478s9l0 16wu9ky 14658jy 6ij5qe9 5uq5jih 6f482dm 212hh9t 2006nie 2850twe b2uwzj ctkx61 ex114x 3nqpzr 4xdnuq 499xvs 1dj23v4 3ntl5ng \
      4aak25b jga6ml 1olidy4 mrnpfx 3i5xufk @1,1 0 1r2yx7s 0 0 42xywws @1,1 0 21gzgge 0 0 2j43aa 2cupca 16oogn 1q41wx aeirz3 23r2nn 1cbajh 256tss \
      3b8tbr kzw2hz 16cp18 113h6f 11jqxxs 1zmb7f 1sqtx8 11xcx7 13i2ky 43rg94 2oh0rc 4is8ow 11q9pu 16e1m3 y7tfpa 1uyezp 1acfrh 16l32w 18r6wy k6q8bz \
      2gbi0y 1whwmi 11aum8y vsx1w1 3kpfif 1dovlx 4jt23d vhph1 172z3p hyv64q bokt48 4ap1sv 1a5cuw hxj5bh 48f2lf q4muq 2lgoqs k5nf6p 3cxit52e 21pnj8ok \
      2dmx6qez 1m5jetzi 21h2npvk 51ski38 4v6344g 3980zf35 1nvytmcr 1bxsm2ws 1jcq0z0g 2ytuso6n 1aekzzbu dvt51v4 e1ewqlh 21721k8s 2rv5zhsy 1m6lkd48 \
      2m9ifmw2 4yserx0 4z0fmpu 21p7ju9o 1q6h1zvq 1c0ao24r 2v9ytiie 1esf9l1k 2dq938l0 dq6q62j ee6w57d 2dkcxd8l -grntrw8 -bsinofs -885g2qu -9m20xiy \
      ca02m60 u8ed38 8hqhg3k -1jsomjt -5kfxonu pl2ynx -a03b3pj -d82t232 8abzhj3 94l5oh 5wjmtxe 1j1b8zqz 28h7f8cb 1l2s0bbd mzxer6c numkkcx gb6ta40 \
      1j9mgc60 2yhgotdx 2hbjc0jc nfu894r 11vrvkty jnth8nw 1qo1p1xd 33blrke2 2pdfzl04 ppi66he 13y1qwot mhjcaf9 3ia1kyb6 3nlgblvj 1nm05vbw 1gcazpnv \
      opi66mo npkd5tp 5wmc6fd 8im5v2z 9qzjjjc 22wxtbg 3fo0u48 2dr83jt 12icpdxq 1dvq5mlu rpqeo9g gjlpzb4 bwn84n3 96xcpva r2x7dje 13d2nj1w wu319qt \
      aqjk4fw d0ohi25 8yfzapu 24togaai 2hf4k6s4 38f4dz8h oawxtz9 10tuleip vn38sfc ctwl24w ca4oe3u 5xk3nxp 52qezpb 2chhc5k 2g9insy 69d9fd 4xq3qd 4bjgt2 \
      1zp656 1dhfcq 1qqz8b 60817u3 1x282m8k 1z1v3p4n 2u715eo xkxzstw 2x51igx 1xnw8l3o 2kxggfu0 1lbjm6m7 tfrkf8s o7zuhk4 i5onehx csohsfo jl0fpd1 \
      l3kudfp 4op1sam 7q5d4ym 51r3egc 2px18a9i 2tw9z6nl 19yyyj8n 14le314k j23y7gl ibbfsxm muu41rf i7ceqgu q9fig57 66hthpz 73n7ajz 8wzc85k 1p0vdgzi \
      1sg5imac 1uvvoop3 kg1t8d1 meqwztw l7vps1h blp902 ax3bix c9v421 3n2scg 3unr7q 43c9d2 bogg14w 330r009 c647h08 1c55p4j 1e5yd2t 59zhn5y 1tv14nig \
      1vrtmer0 1hq6w4iq ntnfybg jfmxqol ivws8uj 5gtxr4 5ikp2b 23h9dw 1wjxfd 15tpswv0 1nggir 1pu04s no8e0e6 2fqpm8 1o1isj 3jo5su agvhyo qnhvxbx 179xu2 \
      1750j1 5lw8ei 3fttgv 7o33gz 1xycx5 3etyqg 3a9luf 2skm14 3qi7xl 43b4br 2y1z6t e0t596 28mney 28sra1 1t69wt 1zjj80 jd01vhd 5zlet9j 8n4cn1y 2ff34fb \
      9t1u1yg 8cidql 1gczjo4 ij6dxy4 5i4ooag efihqxd bouh9s9 krvcahm 5sfkzt4 4k9zdo 69qeuv7 225iu26 98ig70yz 5x6o9qr7 5plz9lld 44usyvex 5aifvb0g \
      822jnko 7sx63ni 831lhbzh 4qpsex6u 3t37um7b 3x0r2y9v 68q6upxc 3z7jbqqf da24j81 d22t5jr 5vfjyq8o 7jiebztm 456vucqd 6q51johu 7wu93pb 7ysmhhi \
      4vfxjl6d 565kcv5z 3t69ub2w 7bf5hy6q 3aefp0am 6s0c4g4g d2nrzdh ddyn42v 53o6exfx -17hdnpc2 -v5ypnl8 -ks0ycdt -ruoerki y397iy0 rhjuqg ps2ftth \
      -g7sndyr -h1fjt3f -2t0lvss -lwtzccq -wc3jogr oiz0iyt hosaoa ttcyil0 sucu5hy 25gycgni 23uxejsu c9kk6yn w9cpys0 c0dtkxg 21rtwcbx 72bmsfu5 7b8mlmv0 \
      vq84s8a 357qaxv7 wu9soss 49f7gria 873e53wk 78ko8ihv 1ruj2rqo 30fui2bc 1kdnd180 8olfnn8j 8s7z530i 1q8ymtjo 3z1elp4e shfirda s5o7gai e1w9hfb \
      kxbv0ai m7e0u6n 554le0m 84j0zj4 5gg2wh7 22kvjzav 459sm2mo 3bd7umcp wfp7kdd 1fwxp87f pxrjqnf 2zyyzr3z 3htlxhw3 27micc6l 17cfg8k1 vyrhd4i rfhyvml \
      52pgbdbj 53zhnqvy 6go2j9vr 1k32uk8e 1zf77gpn 1yxbu3pb rskqqz tkshjb 4wormk d76vog 2bwu81 26unqw 5ihm8h 44bd6o 4f6r30 1m6iey 1ansdz 1qg1k7 40b894 \
      6zg6batp 70ac3po5 200pyp 3hwm2zfc 209cye 9px14xp0 9prmny6u 4jbdupg 4tslk99z 2944mqf 295dqc2 ue6883s p8xha0z 14swyrpy 7yfuujx aojk4hs cuwx8k6 \
      60oq1ujd 4n8vtk2c 6xe03lzi 1l8032zg 1tuw9nbz 2dbrc937 1vultxyq 1l3engi0 28sibo4p itusfzq mf5djvz qn78c5w 19qzs122 1el8ybtw 1xs58gem dxkj7b5 \
      l91h1rj j7uc77v 1b3ypn2t 11cuej6p 1ft0l7x5 cwx27lk e79e9he hwqs5gh n48pim 57o67w ovqs68 29j5xo 2fr4hy at5cs9 78mtqcko 8kjr93eu 7obt1zn0 2n41ayad \
      2su7neoj 2d6h2qu3 52dah4 5789dg 20agtg 1xihqh 2wz6b0hv 2mslng 2nqqge 1frxw8fg 3953vi 2jb9mk 2cnfhr 2lwnc5 2k1jzmv0 2ujkzf 37v0u8 3094vz 2qvkyx \
      4gkexo 2jamp5 5o85p0 6q8ra1 4c99ry 9q501e 3tg5nt 2te2p5 4sx8ry 30b3m4 autpio 43i5cb 5av6w8 1jubamtg h7ajeve j9oim53 9cxtghx xpr9x27 qnxy0j \
      1pxcz6d t6itlgk ifqwp1x 14myga17 s4kbsnd 1bzrlm9g hyxtfs2 6rdz3h oartlav kv6jrq bqlbi7j 6w5sq7q 7cbdwa8 58bt0nu 5o8s8vr 2u40s5z 2t1xq00 azwam7e \
      519teyq aate9d3 ai8g1u8 8wun057 3rudp5w 2rgctbk 2wlmhjb 6w55r41 amopbx2 58dzciy a7zugme 2tzgxca 2t6q3od 59a8be1 516n83l 6ucxukn 7h86qmr 8x4hi1o \
      bkxz0gs 2re663g 2wt2fy6 7j2vqha -1cgaebd -gvu5l4 -6pd19f -upaubc -46r13j wd7bkw -3267oz -mvs85y -yc5ra -oirwv5 -2jf81c -g9ogf5 n1o2zp 109ccox \
      60jpfx m7vkw 7fmd0d2 7ff3s9q b3mm9 3pltfo8 b3bs6 64ja0bq b8mxrs2 9wokajr 2ivw8ms 42zsee4 2844s1h 9ko73dz d3zmrqy ewqr05s 3c79jq7 576nvw7 3soxjlh \
      eploc6o ddoezlj 875umr7 5f9epxu 30tox4e 3bnh6nq 9drubgp 9evqmve 4ydtwd 4nxlv96 2goski 2geco6 2iio794 5s7a5zq 5sylv7z 114e59u 2dp1pwk 1199jdk \
      oj5rc3 mya3og 5ieo6n amhqj1 2dxgjp 2juen2 672vdc 69kyur mhmnt 2yt3eg arn3u anca7 5kf1ts 4z6mdz 715z9t 1kr4bk 1zoujz 286ow1 53thoa 46xql0 19p86k \
      20xbvb i4pcm m2wax 7mc5j2 adod9x0 ajgnm4p 3qr222 56dynqz 3su616 ajea757 b3yc65j 43018f1 4jszitr 1rguepm 1o7en81 43bbp7w 3ev9cny 643eabv 10x2d2m \
      1j5oj9j 1u4rbdm 35kk4yy 2e13p29 3sni75p t22144 yynj5z 1a5ku73 1ffk8o2 19qjjcu 1bpny71 g8iekd f28pit gxrbzs 1spsmdn 26hd5dn 23wadlp n6k1b2 r6qeza \
      mf2a9m 3uh3ldv 6go9e57 86goixu 1celypo 2uxm3et 1p9dqzb 1l1lnb 1lnkyc rfes3 yqlpu 8yri1e yw9v5 soqdl 1tsfuz 1f17ma car7ka 24hxza 3q93ll ax0dnr \
      1494i0 ud3rk r3nin pnmff 27guzq 167rpm 2dj7mq roui5 prs6f 78om0i 118y8a 3jazzf afirhg 1hvpm8 21q4a4 roypn t3d0h f7wkf8 5svmni 9ku69o jr57w4 \
      841g6c kdrks njbmw 19ih98g bj34iq 17tvbsu 802jdu ljy3oy 1c5051 hvjlp 1fr1o3 d4eaw4 2chj67yl 1lojadoo 1khy977r 165rmm8a 1eyo0v55 5sxtiba 5thzwio \
      1w5nwzca 112mpwns 1trflagc qqpmqbx 1y2re49b xqddht1 cxkg5v3 cqqewfx 1lgtdkqz 22j9ncij 16afd0jg 1uqh1u04 5pgfj13 5xdd94g 1jurn9i7 1114tkvz \
      1b7gfast 22rcocyy pclbutm 1nlvfjkh crg2i8s czivvcv 1bos7flm -bfyqsp3 -7r8my6q -5joiaa5 -5y7e2ih 86aclzd rqzqgd 5mtdg7h -5ytrbns -40kg5ve \
      -9la65tj -3zd28yc -9dgnw6z 3clbjgi eg14w8 3uel7vq 2djsrm ubk8xik upez4g2 16gjan f8mnmf5 16zxo9 tk1y6n3 1vqaowa5 2331ncv3 bm3mci8 ti41jkq cvhwzyq \
      17hczmx6 24syx77u 20tttb7r hakd5ow syqjp1u gec2yna 2cb6bfm6 2fk3uonn 1txlosvj v1jpwws o9ygtmy ndjbqk7 1hbuorl9 1hihtncy 5icaen qo7idfp 2r770i \
      2quvpz 5jo22h 5lyenz 4jnjs7 1zc28t 1mgv0q 1lt0qj 5pguwj nx3hk2 nevm4b 2knqqj ak3zex 2ip5zu 1xbqon60 1srrfln2 2e8tda04 kdn2rir pcokz9r r4v6zr1 \
      8zppfr 9ivbxo 3s2bpn 3ua5jc 1m4fn1 1ivj2d 3zadeh 37vdlz 3160qs 192rm8 ycca9 16gvfr 3y1so2 1hpy5rdw 1hnd3wvm 1yzzyd qtcbpoz 1ywkz1 2h5f6meu \
      2h3a9zcf 29yup8 18jlvgw3 14yety 14ze6q 1idd50qh si4pd0y 1d1p4lwh bqwzr90 ali5bmx k7q5wwf 1y0by0a 1w2z6uv t0wsyp sirqaz btow6l c5qjar 4ua3384 \
      5guj0y 4vag1it 2omm3z 2p6ruk 2e1ni6m 1inqh88m 22w4768z 1dl470t3 muneh6w kqaw872 f4ojvm3 1tpagb5k 3160xy 1txdf96w 1igend 1in3t9 wvwkjrv 4s9pk2 \
      4wkt3f 2lc851 2abb99 s0883av 19lgy1 1dfpga 2enrrlp 2f3y8u 1wc8ln 2860bw 3lq1i2 doifds5 1m5m9g 1nfvwu 6au3ym 3y171s ele6k5 1u0re3 2mir8v 2f7of5 \
      2kav6n 7sc3ru 34u1vw 2jjb9e 4sui7w 2dgkn1 3e4324 241am4 29m6xc 7yb6k8g 2e09l51 7c6nqn1 2rf2li0 5hj53h3 cqvzy2 1jgi63n 800k1iy 6f6rqpp cfi75i1 \
      3nompsf dzq6vmx 3zeeim0 4utn3b 5jhf9rj 6e7rl6d rcnqtjn eeyv45d 6rakpx0 3du6beo 3fodrej vmiwsee gpgbc5n 9ggwhmh 3xw7vpa 40tpxhk j5nm4l2 3xoyipg \
      3t9phun g14ehy4 a8yytag eewgsvb l5hd0yf 3dnxpig 3fwvlcd 8b6ub67 gpeqhk7 qmbbnck 3xoaer3 4198ih8 scl639i 3xb926q 3tgbgan 81g6hqn a929urf n424vhc \
      -3i6edl9 -1fub0vh jlaild 10vdd82 c5ae86 -2v31cwg -2cwmgzo 14pl323 zl4yc0 -u84051 -1ajssvo zs8rls nc9tvh -v5ycn0 -lml68e 6d03ak grhd6aj gr7tuwg \
      35xbw0 8c3civq 35vj2t gqxgvip lv8cu5n wlnea4x 554s3ik a0din0k 7o089aw wlp26ur wkewuvg 2d5g5s g9xpy0m 16icdy 16k0mh 2db3in 9w3cbjw 9xdjvwu 16fpmz \
      4xry2mx 16l7w0 9wzboom rpegpt6 wvi066p 3wan1em cx4e1eo 4mh05es wvdugn7 x136b4m p6nd3l3 bx4g8hl 94rtdk4 9371lei 28nzrx hnqbmbe hmuy9yf 14afni \
      8t36k6c 148g2v hmcgjse gxxly1l bjxop7d 6h1piof 48t2d8x 4ex8tot vh3ytmo vh3zo0z jehm fqjursj 9p8q 9p8p 6wfrnz 3dfepj 6s9wpb 1d4d14 1caqc7 2qte3v \
      ckaz443 zw28k ckovke4 hx1m3 hxlft 69zzyfy cok9w64 cnphb6u 8gtlwd 69yxdc2 46v8yr 475fz5 2q2i7m 327wos kqptb2 2hrowp 2e9xjk 2runv8 2zx6f7 29v20w6 \
      1jghub 1drpfq 1k3tyj8 35pbs6 303fd6 2a8f2m 27c1zz 1ihnq2d 3tohaw 86ktu5 1l9za9 27wnnd 342v2uy 2v4iy5 1rjnww 1pnd62 1yaq7h 2ypb0tb 3c1cxd 2fpfvc \
      1wcmre 21iftf 1x8ebv6 2wy6zw qkft01 3ub4q8 44mrrt utnzra di9v3i 6mgvy0 4n465h 4hw5wld do7shf 1jhcwl 5yw1nc 2syy84c 4kxt6ri c0i0b4 6co7wm6 \
      4b9uxmc 4aapjkc 30cht5h 30xaa1y 8z8u36i 4xq7fmb 44v0nrr 30qn0eg 31b75fh 6pndmz7 316scpi 30keh19 6gryo24 4rpxuqo 4b9q29i 5n4lv9d 30c362k 30xy3up \
      5dk8s2a 4xptjar 6bs606x 30qa31b 31c5buy 74ukcm8 315wdq9 30ktc86 4bv19p2 4rq38fq 7dh1e9a -23yhy3 sbvb8 9oevw8 u5vr3y -k0qm0 -f9aajm j4d31 cz7y5r \
      vc4bcs -9xzw6p -bxhtuw v5ec1p 95lcmk -10bnh1 -1pkodo jcndk1 6b4wvht 6b545x9 9a374r 30xgl3u 9a3hur 6b49id3 5u7vouz 95q7kqv 1q8r5rb 2id3p29 \
      2pmmc3j 95qcpn6 9979vh8 1h7p8ap 49ex0pg orbfvv oi19y1 14sjth2 4pejinm 4odjc7p i95aw8 23cf1ni i55r54 4ocmv5y 5vrrlqw 827ugf4 1h6nhna 2jon5nh \
      20vwd6s 8283f5u 80xdpto hlgrk4 3winafb 8ipd8b 8k2yeo 3inu5 8u4t9h3 8u4z14g 1rbjw 4f1kev4 1rbl1 94n6ea8 6mvziwd 57uqqdz 2vxkltm 1nep1uw 29q8wyb \
      57vtodr 57y0m6a ee9yxn 2iho5xe 6xm9md 6xjcs2 hlo9zm 1wn6p69 1y2a91g 7qa43v uro7sc 7w19lf on8217 @1,1 0 cbm10l 0 0 1zpxc9k @1,1 0 zuyo4s 0 0 \
      be51h qd4bf 41ziss 9412w 6mftz eei47 pvbg8 4dnm4j 5qyb8 5r94x 478ms1 i2mb1 bi5mc b9yqx b2cru dblqh8 k1ey7 fhbfh 4w0lg 6w37s vk2epz 88mbi 4mdzb \
      4nnxa 8a5lb new0s5 eir8s 7hku3 6geg6 a4itl bbt1t 6d7xx bhdqi 4tdjw 518x5 efilh 2atpro c5oar 68gwh 3ejvrl begl5 410tc 9i65d dg9511 7vnoxk 2aakt9 \
      7c5jba2 4pbet03 47gnf0f 30daa4s 30oh58y 84u2a7q 388wkir 385jsr2 7eoe55s 518w5ue 4i1xpap 30qjt1p 30q0i39 72e5ghr 51romme 4pbat9b 661cu7k 30d2iq8 \
      30ovgsu 5mrkhbs 388c8u9 38610d4 6wq41m4 518uyvy 71o0f30 30qam1z 30q9q0p 4inch2m 51rphtg 7bxcxr8 -2mt2k7 -ajh3r 9m3ahe ul1bon -5lvgmn 1yjfdk \
      vq6mpy gpi12w -afiz8z -ae65s5 4au93f snpsh4 3sh5ze -7ed6hj -c8yk5q 587ir 6tt38w2 6tvvvst 2m283 3evxqnd 2m3am 6tvcj4k 66py2aj a46hxix 1tr8yob \
      2pec5bl 2zisk8f a46nvbl a42vpp5 67peg 520tz7d 33t5y 33ubs 67ptt 70fkkyv 70jcpr2 33sp7 3i76enm 33udi 70jcmbs 70b1ymb 1iki1x 3htzyfe r6v2t r7r9i \
      -5uc 6worppj 6worp8j -2x7 3gcdw73 -2x7 6jam0er 7p056xb b62vl6a 1za3ua8 3dt1wok 2vgs7n0 bjctadb 7s245ou 6swqa3f 3fpfh94 20xwmrx 306hlza 6sxcw1i \
      6suk96k 587in 3eeo8s9 2m27u 2m3ah 1jhlx1 14gvgs 1ov6n8 ebhia fpfst ljb2t hmk1im hc8scp cb69qt 6gqnin 4ijncb 4l8bh0 7w0ic dqxlq 2ebz5j 4lkvv \
      418zq 1h7op80 7knul 6q3e4 5n5b5 au6ew 2hqg07 apf3m 5rw6t 6or4e 6oh8v darnm2 6ie3t 4if62 3xye7 471fa 1ln9wa 3smic 40kov n018n d899z 1ifqb8 4ntlv \
      3mjb9 4m8ws 8iqjk 27vouz 1t2ose 9yopn 2rs4k 2renp c7a2u 7o1sb ay261x hculk0 8vpw2j 52jla 2krm3 81p54 hugip1 7sym6 d5dd5u 28o3wjl6 1697zxln \
      1cfuc0p5 7djgu67 76bal2i 1za51szv 4pt8f8i 4jo0fgz 1g1h4wa5 1o04pcoh 1944gtbj wx1su85 1dl6zmzw 4zth0h3 4vkgj93 15sf37a6 1jzgdbg0 79ss4pf 7cwj9g9 \
      1ysdv6gg 4m1l4v6 4mq7bpd 1gwivce2 167buksr 1tamrwzn wzek8xd 1fhhw8on 4x1hlsi 501sh2r 1uy55moq -8ily4kw -5zmc0h9 9g44giq ip4i5r 7a5om8k 8pvfs22 \
      to0vgl ctucyut -7dfhl1x -92ttxsh -4hoskwp -5jxrovi bnvs3yj rk8pqf 7lrjuoi 1fg6cie 1n5h6qx7 1nr5wkct pagbvb tdf91g8 pjq4gb 197212k5 1p6aps0o \
      16vkm8hs iiwsaq7 hkowjlb czfkc5p 184forsi 1i5qr0m2 oqwd2ga jf92mo1 aw6pks6 8vidao8 ycx3ll8 1y2cqt1w 1nokam17 eo3pyrm phbw4yt chucrdk 1ia32ab5 \
      1jtsemud johtb7b ncjbwpe 8gr5qzh 88b2uz0 kvwhz8d q5t9poa s5f1brj 79l56m3 9skgs2q 7th45jn jrbt94x kc0t0ez 2kmsn0h 9f084jo 185axwm 16wdh5p 61ziq4 \
      5bq1wt 447xz5 22wo3n 1exlw4 1lws5l 2aqjhjs 1pihy2ls 1pvxsgd2 14hm8u0 uaajygf 14qgpvz 18rh2x0c 1sww75x0 1g0initj hyyca69 kvr5nez eee74rg 21ww6t0t \
      20t449il e1iut9 10kxcb2z 6y6ybl 71znct 7m3h1u c0kl3v f35q4j 2mv6n9 57znb6 3b4a0m 1mwccd9 2nu3q2q 3ah6n2r knrk0e 15k4ha4 pjh8gj abgrnv 5ewech \
      8w7uqo 29nros 1ye739 3q604g 1y3ggosp 1jm7t2la 1pnorfr4 kt18pbz iav7mr9 n2e2nq3 4s0wjgo 7ylny4o 8bv923m 1t00wor 35b1s1m 1w0c9px o6chdyk kg2t1jg \
      qvdiacs 6wwqm67 7onpe5s 934gs23 2kfwwzb jyp02v 2ol0vkz 8twct1 9854o9 16pzhac 12cd8lcf zr7nro3 w5qfqjv cwhp8li atkqd02 blrp114 10zm8j1f 195uzxwe \
      17vsgt4p d95xlkf fq3dlpa cvn6hlh 385djt 2s8edh ta6gn96 1d8tw7 1dax2f z6fsil5 2kl952 3527pc 4eb11v 41xqg5 2fv5fa 27kak2 w8sl25b 1ckxe6 1f33gn \
      7k1vf07 282vqm 24hl6w 25ibun 2394kf 25u4t5w 3xyh0c 5x6y1o 421ctr 2ywehv 8rvi5j 1xx1tz 2nrxz6 1tdf77 20x10l t7qo7p kgd7r5 3brvjh3 bepa6h 9xdjldj \
      d99f1tr 3lh7bb dmwvueh ddp3g80 bgqjss6 6uvfb0c 8emj6l m57kqs 8wuskl 7u42xm 2n6xs5x 1hxa8udo kskjgiz dy1b1mj 4s61cgd 4wcuzit lv693em 42y2bu8 \
      403zz18 10vxlye8 fjakdo3 wqpvdgl oniwfm7 f2cywwl 3yt2jfq 40cmhxi ksf18ph sv4qefg 4rwoi5l 4wtuy8p 1mam1v6f 42ka5k9 40gr72k iv26cqn fj4x6ya \
      jqyhqqc qw443as 15bdel49 3yhooyo 40nemrk dlxefsx -3yygdpb -2pvs3d3 2l1e8p2 zebhgp -1byifju -1d2n0xs z2o8s6 dyyyzc -3wg0m4t -stfhl9 -4peekpo \
      -52zo12c rjeyyp z9gkwu -1a7xs0 5smfpc3 e42uc0k dchjsoq 2gjdkbv 5nwyjpn 2bqa94o dc90o0o qu3f30u wein76q 4xkjfx1 bzbc6z7 5yepriv weikjqw x6opa1t \
      7auzuyd er3bynd 3bobmcs 38uqf6g nhwer 1neth9gg 1neofbsp bqwdq tp7lpbh bqvdr 1dspq88c 1bk67xbp x497thm i5gvpwg c2ld9a7 cn1c6bk s6u3qy6 s63t105 \
      2sktmp e2jd5bt 1e79rd 1e8kmj 6o9jy4 8acfwr 4l16jo 2tvf2j 1xz2e1 1kco2y 2s092d 2azsab3 2aa0om4 1de1a8 14mu2ja 1cyp9l 799id8u 205w5iz 7bd05dr \
      vlbaj3 vufxcq 37amfqh h1o6ud5 1awi5kk3 1baiiw1a 76qrkqz jxu0ui1 78w1z0o 1hbvja7u 1hc3oire on031 qntn8hn cbg4y cbe98 5su5mp7 dj6adxg gdsmlkx \
      274iwtx 67gqy5s 2nsjtru 7b64co5 8tswm4t clmhznl 28u7rw6 3vcbqsf 37dz8jv g5q00dn 9e03n3e f2y08tz 3qfeofj 3hgt9hs 5zxozlz 28506pg 4jf9o0 26x7f1f \
      281vws 26u4uh 12nqypp i01imse hskomxn 5lncrro 7qjxwsj 2eocspq 2foqbzw 3h76j41 alg858f afyt13g 1i3x4n3 4ihhq5m 1hbwzdh 4f5igz 4d8oow 5pcqtky \
      1h7qp1 1f99j1 4gondwv 1swu5o 1wlsjg ah7aph 7731uk 2403s8 24gl2u 2pk1gs2 1v2g1e 1vb8s9 6q4ldp9 23w65a 1t1w62 211hvv 22p489 8nav3i 44bpdf 4knnli \
      44k2sy 30tz64 fd46jx 2iybdv 3uzeyn 1t50nt 26gzoi 28w3eyl me5i2a 6s8thr 7vfke0 9t53kt1 1gzm527 26ti7i 17bfivz 7c9mcrx 3osh8o6 2wlda89 40wrf0 \
      2crmh0w 40u0fj 3z8caj 2q2qt15 3q1sg49g 21prlx4y 23k4y7ew ktizmg8 judcj4z 4i2b7hrd 1zupm3u 2mabov8 1vqsr7fr 1iev7uqe 2ev80ovj 1mh56560 2c8zghdy \
      6fak720 6iy1gji 215c2qng 2pjxiqwn khi7glv k6w8lkq 266oqgjt 32mb9nc 1mwqdrs 39xd6ev8 1imc33qv 300t3utt 1mfs43v6 2jc2ra0n 6c7r7j5 6ogkw1i 2vjfstvn \
      -fbm7rxk -btmds5c 6nqqync msunf 765omsz w5vsyac 1btjqot 14x7awuq -62tjxtm -2jc6a6c -a1sdq3s -aufazyf gyi2nhq p2sxw5 dasdxus 15peg0li 1ljnkg20 \
      y5ig9ar hznescw eqd821q aodj6x2 w6gc0ki 317fc8mf 2xtcl0m2 e7rsbzf 1aqv1chp drvp8y9 4ifij23s 4kg0jgvm ivngpv 29l242kz 9hddza 9d6vuf 79mkyz aj9hcs \
      557qzt 3c41sx 2d15d3 1mno7q hueztb bnr6r4 dzst10 4s74zc 3r1j2i 5qocpp 1kj4m99 1kn2qkr 2q2dn6 rmlyea 1bxdbu 1bu12n e1uhyl 9mnry9 g92nmd 3dzb0h \
      3x32uo 5pve9e g0s9rr dnmxey 4wwx04 6bpd8p 1xuc3c 29xswt h4w4ob 2qn9nb3q 2poeyidz 8l7tyh 1cylrau4 8i6l01 1m8bi255 3brdhrm1 35taddhb nwcsorb \
      1apksrqo mpmsxqu 2b5nfhsh 39n8tzuf 2hthxwdf xnukqbc 10cxvraa pp7qqch 2lsq2me7 3sfd7y04 2arxkftn 14vsz5ha 102utm4f ot07g3e 12nznbiq 79yqvaz \
      13uprtbb 3a27m9y 3doo10o hylbdnq 28dcm1hp 373t5m0h 1xpvtcsa yvtzolv u9e539k l4ngay9 1d1tq32c 1ftk7zma cvvycea mcejync 5vbhwwz 5k0sder 1cuurkz5 \
      1es3zkl7 99ldhvp ms4sqyv 4bjtwoh 45noq0a 1zav12nl 10nj0rqf 1x1qv2wy erjg6s6 eaqqx8d rtbmpc3 40qawo 3eu7lf s1f4822 2m4st0 2n2reh 2nq4kot7 aq9kwm \
      8pp0pc 3cixtu 3s0xyh 2thdcn 2jrmyn 1hq4vh0v 2anpux 2kngzk 58ic7jm 4fy4xi 3b4wz3 3b8ast 2ybbkz iy9jcbh 4fjq8v 7ulm7k 3845ho 2v3tol bx6s1b 4laadb \
      bazbwf 3ya6cr 4nl2ku bj6vnoa cd4y0o 2pg8gvf 6ornzx dmmtey7 id0hfs5 38qvam krk75nz efagsm3 izvr0ws fhdq19p 3dou3c6 y5nak5 p5srhu 6at7n1 1yl6d2w \
      2i4ds7la 1cr3bge3 14wzlqtr 7h63ez2 72xsphu 2scwkbfp 27rtgy6 2wnj5wr 17o5nz5f xgl8xra 1dix7x9b ypyfyfm 1gfsyc9c 4h8h220 4hgorvt 1cgyb4yz 1vlc4y87 \
      7e04itq 76hg1ks 15rv9by5 37w31bt 1zvluxr 25k7sopy xhnq46i 1ovnwmt2 ysd14em 1nxnxyb5 4fg1abg 4k8co61 1ic6mu0x -9ru7vpb -83e766r 5q4e8uw lmdmpd \
      6jiuj62 gyv8rkk 1776vxj nurywfs -3qpno2m -27r1jjk -52pro4d -7hxth4c 81grmw2 r4nf36 6r70vck 7c3r3kb ecu0q6v appj7hj 3900b4r 4qvedwg 2fbe21r \
      a6l2329 20revf7q 21thl3k7 4q5dza3 y9gukj5 4smfc32 2v8pa32b 2w4ujnco cbhk1h 1fra0ufq 66bxzq 64fb6m 5049fr 7bzs3o 3g19oy 2boyjr 1lmtim 13bm2k \
      b9b9v1 7hea53 8t5r5r 32328e 2e549j 3llp6p 1cs20o3 1cuorjb 1b1v9r o32szn n8de3 n74bz 8u7v63 6hvenp aaecor 28obra 2lwke0 3jrrmj bt5v2b a94jax \
      31gkbz 4tni7f 18ph8n 1fht9v ayxgwq 1w31g0ef 1vmawijc 5hp3vk xul26uu 5gci9r 128l4vd3 1vylwvy8 1olbecnb fkwmt0o ooswlo2 dw33e6c 1jkcracy 29ni32w3 \
      21697ndf lkc1rq8 secmv6j jbpubul 2e5v01g7 2tqoqgcj 1dhj2m10 10xecz5n l7j2rcr hymagwl 2kc6q3i qcsapn 2sqge3a b39fn5 c3ketq 16e27zh 1h7nv3mr \
      2hidemv4 1vz2f04t mltuvny svl2nkj h60rquu 3twe6s 7mtbhq 7i4utu 1jhxlm 30pskq 1ijwus 1hg8o1n3 q226n6l 1ja4k2qc abzn0hh aoq61el lx6sx3o qg2js4j \
      rwy5dgs r7ko7n5 91tagla 9b84jo8 8tl4scc 2uinve 2fiux4 iun3b88 1mf9r0 1howxn 1ll8unbe 67nida 564df2 30q5in 3ejlrc 1jb9kv 1h390k rymwlh5 1smcrx \
      22si9y 1oxo75s 2u74g2 1y5zqy 1ysqdv 1plw55 7lmvqc2 4b1xn7 cknf8v 275d6b 1st68g 4dpot8 31b1pk d122gr 2jk7pd 334nyg amuw23d 9ns20o mhs89g 459w3c \
      9ikx6bj bgwykrg 21h4f5 9eut1dd 8matgq0 bvbpxbs 8x9t841 ngfmth fevc3q 88vail 4amlal 1hzpbcn v7t3fwv2 fm0c53uv fa7jt12n 9h8tc8h9 9docft34 ia5ui56k \
      v0zlnjtp fcbeyiy1 ja2j513s e7eegx1a hc6w0qby dd24tkhz jx98pw07 btcbmlxi cjmzruv2 fdf3gh0h iuvmlcf7 9c335o8d 9m9x8ufv ib1k7zoz iiyl05oh lbf22o2w \
      fpfg2q3d e42e8zcg jarjy2mo detf8tjh ln2qza4y boavit2w cwqtm4ta wosafgnd -4i9zs45t -1xlc9wla -wi3vbim -be8obu -17lx1t5k -3pc0eubn -3cqibd58 \
      -1nwnr6z5 -1lp2836b -1f3j1h2o -1eu4xs25 -25rl3180 -1pzqp2br -fqe981p -31h7ri6b 6qkpz212 jysmada6 gbk6opp7 34khtjqn 7knurzyx 2k0lxke1 b7nwwjpw \
      ja71x6d0 f80q8k59 4q98mffs 6f552nrz 3qem60lq fubyc0ca iupyonsw aqr1qtqb 6kn1602x 4ggw5fax 3qucfsqt 8g7aevb3 b0egdta2 dtq45xtc 2smmsea1 4kn83uv1 \
      3icm0mrs mvrhipzr mtjfctph 1bmge9qk b3r58kb3 n3zj35c n68lwid rh90w4l xbpyod0 llp2ms7 b41wvre 8qi0rid 77brlpc 1gtuetn2 55uwf8tg 4s49tfq0 nwftib3 \
      25vc8jzw m4tx1i1 ae9vmyr4 9hm8tpj3 b0dsajwp 36yagsr8 3dqqoi5q 3pdpbbz5 6brtmj35 dorc724c cuoasrum 2muwkbw2 5cop1dza 2h2exbzs bl8rci0j jjzriefx \
      gts0pt4l 4q3026vd 6uxqdz5g 42crtx9y ec7ntod0 qcb7u6vt moccmtkv 5ymho836 9feqfpli 54r9dgj9 qk298zjg yqyjjsdp kkv549qf b9pnuhoc 8qe41ly5 6oa0py3f \
      cd218uia 8o51ihga hpkf8ut7 2rlmz71m 3yomaa1x 5nfwrrej gkrwsqen h0edssll 8uwq6mdk 6n5ygft3 3jt1u2qe 3gjnw8q8 2jbs019c 3wqufcle 44k6cmhg xrpn2uz \
      1ixkvnvh zn7ok16 8i5nmj47 2fhc0enp 8brhf4gk 12mispsu 11thdy33 3ocr43q9 2mpxtjhx rid5ybj 2g5f7e1g cdw7w8x biytiqr 13os0s4j c4o4e53y cvpwzoel \
      asdmlfpf 4d4ctcdz 3vqtfbqy 3nlcwbr3 5549y458 4p9ga0vq 5xv2dozh 1j530g0p 1rpbdc1f 1xo5e25k 5iiszofy 59ecpqu7 5q0bkbuo 1rb1ro8j 1tozttju 1wux5wrs \
      a09i6dgw c764bngh c6z29uq6 3jrb0q5o 4bo5lssi 3jp944qo 88wl533 7v7pphr kk7mqw5 68tcbw3 4d1kqce 9x5w0j6 hlpogpi d99cm5u 9x4621v a860b0w 5q8j8cl \
      5p43iw6 zzek9or 4ffjt0k 4etn3md qcsynzy 90ff4v7 6nuqin0 77b0kfv 772p5n2 mn77bgd vhq049m ln7e62m 84vaeyv 8fahmy4 nlmx8bp 7tutsms dcrn41a 6iu1701 \
      5tepl0k 2yd0dxxp 19ce0rie 1klzzys2 u595oik 31nbz53b 342ivs9p 17tv5itd 1yfu06cb 2zip117u 2halxw15 1u1wyyzu 16oyq2p3 1880sqb2 1dna9lc5 7ktxcnk6 \
      10b6e6pf 1cn83n9qu tci9kukq whhdor9h f71fhc6i en4sghyq 14p1vapcy h8kh7sq7 13v15249h qz4re7n1 lgpdxf48 yvzn6e2q m05fmxv7 vcwzncmy hnrlo8nx \
      hyefk6d2 t7u0s285 16cnk92pi evm6muhu ew7taas1 qdec9swa 11f5isx81 gddrqa90 zcu3r5w2 liqdf5h4 12hrh36th lxgk480h wt4sfm8k hewac9cx iegwu8rg \
      15jjrv0vr -6b1c0a5i -5jujfxku -2bjrjwgp -b1zmbx5 -1g1uhuim -72g6cs1x -1pqkb020 -4smty5iw -2aatbvpa -2vl2hbj8 -4csso3xf -3pmozzrd -26h4fdg3 \
      -h6q0j0j -3pcrynwe j9aw1tnj 112qo3sex t9qybn7n 8c9twesp codu0l35 6l24hygg lxbuencu 1dsjxohmq 19lnhd1ft 9b09cfaj jcr0laf4 8iszxdnm 16cfnrh8f \
      1694uct2a bw31ze9 l2fhlggd 5wz8o3e 5xfvk9e m7uwcq9 s2h964h ntqv29w 8exg4mn 90upd4t 7553jsa dueed0x 1dsudypu 19gqt3wx 6bhevwo kr20qjj 5rodkzv \
      vy7kwxtr yvw0aukz 169q9urzb a7rpmbvn dik5hu64 cdm8c5f0 2af63d3f 2bqlne42 ibff1c1 11evbplh 8bbwbo9 86mcjq1 syzcneo suzmjxj m7l4mon ag29m14 \
      80awxfk 81esnpl hfqwkhq tnc3q7k1 tnhy83e4 8nb1wn8 epduj4pn 8ncrav6 ul290rtw 1b5kixra2 12wqjcrg3 cd3ixnwe fq8mk0ac a79ovj6h x6ew9tyi 14o8optpj \
      t1tmc6uh d43uox6i bhdhfjr4 9d75j2hb ui99rl0v 11bwdpbnw ehgtb9p4 du0rip06 6kgt8kru 5d8tcevx 30nvl4uo 4f8o0hym 55hkc098 125xlns7 1t5attpe 18ge7cxa \
      2t2wnclh 3mhy2mhp 1rukorpn 18neeqqv s7c9a0k lugfcga tpkhl7o4 w3vekhh4 qzgw3f6k aqpnf9ak 9r8rp4ff 910nb5z3 hi9bq71i fqg4oawb iy0sa2an 5a0yuhmi \
      5pmt8pv0 6csqwfho 6dpvnrte plrbfw6 68es89gl c9dpmq2 bz6jirs 2zghvn0r ryim54yp qf6h18p4 j9760csy a15i50e1 6wq9w3jf 7b77n06f 2r567z6a nx9w3ay \
      2s8uiaj5 amdk3nf aqmkpez 18i7dxdh o13qn93e qizcib2v kqv5cwmv 8xue7e6m 7pute3qn 6zpei20t 7uewoz2g 7tqo7oic 8npqxkn4 2iudwfg5 2s9p28n0 2sibkk1e \
      7j3il36 794jjla 15hpvfv2 6ix46c8 4vp86v5 9h4lovy fsb7x52 zqh4ijg 7e7pk3v 7hshwls 6i49ow2 6ii0a39 1i0pnugo 5lxo0z2 5m6y8xr 109d38rk b49hnpe \
      ad2s79c 7dvyyt8 7z5dvxw 1fs88uel f0o8leo no48jq6 6szwhd1 6ynnors tx18bjn 97q9acj nu288ci 73zbwzq 76ua73c 6ypjkhes 2qzyufat 44pay4wz 17lzx6s8 \
      4em1fvfl 5q83un9v ueu26vx 5fbtwq1e 3bzrvzdd 5kbvmozx 4nxre9xw 1pfjkkmy 1ttyp8nu 2ynnby1i 4zzp2v03 1yd6z9kq 9e5tug9 4y4eepz 4pv5r36 31pnesw \
      30vcwst a470yp6 3dyg9p3 3f0pl7o 53yn21t 3xwnz9u 4zuwdk5 3hudils 56gpt9v 338eabw 33em1rp 4y47ypn 71cnati 31pd2og 30vjt5u 42o4tig 3f2ow3n 3dqe6og \
      aess93y 3xwtdg9 6gzeff4 3huf33x 5czk9nr 3382a3a 33ezymw 5od5t4s -m5rqmp -aj18zd 1wcjyb st5yn8 ck86qv 1l946ln w88pcz 1txfe5l 65kbkb 3egi0e 14bylz \
      -5uz1ol -3d049u t70iha -aq44hc bbjlc 63do575 63b68k3 5nnp8 31lds1g 5nldr 7mmzihz 83l8ur8 96vm8gj 2h9lt12 2zjogls 2taljtr 96vypz1 96a0v6v viigi \
      4l2mgms fpzfe fr10x k64vw nqvvt 57bow 9r1hv 2ik5m 24x5s te2qo htxvn myqli 7gt8g 5u1ep 9m71w 1wcv94 1wglbj 10oei xy9gg i7te i6tq mwwdw h5qs0 \
      pkz8x 5zlaf 6opa2 8xf46 l9ewy iwwfz 4au2c 91hxk 1tueu 220mk qncpa 96ibljv 96xuxb8 datsj 4l6dywt dbgav 55xhn5z 7a05o65 7868dgh 1wsmtg4 2o9kcxe \
      1wbbnih 8j69d1n 7m287jx 8scmrmu 2lsfuct 2olba2n 309fuo2 948skzz 94cl9kf h8iiy 4k11fvr 8m2x0 8lzbx hfr6m 5r11k1r 5r4w6wd 8pfh6 2vf4o7v 8plb2 \
      aeg2e qog8a tg60k 465ob bt51u 4lqwm 60n0t60 32n9hn2 5q6hkvh 18xlg5t 16rhyh4 2bq9axx e7cs3z ikij3t er6kej 5jsdrg 5rj9ek 4equw8 57s5k 98ovd 3maf6q \
      s0ix3 7imqs 4doob46 b5oxi dlyyj 85say 7j3w2 4oqye 7i4fm 5tcgcc 4ycl9 3wyjc jijpu idm93 gfofl d6kgs 4vxqe h9xpzv bduw2 hd0nq 43bgg 41yop mtkov \
      aqpzb eakc1 36moi 3k4mb 190t3o0 24mecl 15nghq 3fuor 8zl84 8ty9g 3gpca r5cta 1fmdx9 bqb0r4 d39z0 3jqjs 40tph 40lpj cweox 9mh89u a83l5td 4tcbg7a \
      4iublkq 324v2hk 31yp49j bcws947 6z011mh 5n91ypz 4ogxxdh 3ty5k1a 5hq8093 3ljov25 51hazqj 34ksel8 34o3t5u 4tc8jmt 6jv4m6y 324sebi 31yr5wk 446vnq8 \
      6z5n9vn 7ac36w6 7o5wlci 3ty9a21 88p0kel 3ljoo8f 5cc2mys 34kp4ta 34o8vnb 6oymxfo -zt7wku -3tiqva 31y6wu s8b0ko bgqmtk 4592k ae7q0h af9fir bf4dyb \
      88vplv -42zjwj -4ovc4x -11k7q0 tfebi2 -h7gnuf 7okx37g 94uj3e0 7zb2ssl 2tvq3zt 2xtyxr3 2h0ey8v 7zb2gy5 7bc7fi3 ag69ruo 29msjdi 2yvscg3 38m032n \
      ag6cf99 afw6tfv erm2g 57wxy15 7dk8a 7drek 68s9s 7k474 1wl5v 3061j x069 r9i7 dybxz 996qa bthap 3oq7z 34f7e 4phss emtj0 eisxl utvg 72wxg ex1e f15x \
      br2pw 13uzcg 17eikg 4xhik i7hyi 5d9ds 2pd2fbb 16rqcjj 2etplut icj2cs gd1ftf 118wczh 4izpr 5yfri6h 5yfucec 29gzd 2z6rq58 29h0g 62uagd8 9gtdli1 \
      bg5bdyk 24qy5n1 40jia26 2kt82xy 6zdod7j 75srqqe 6toh73k 2dun4ie 2bwk9f9 29tclkc 6tpgex0 76yxor4 p7iams 3c30y4j cbiwjq bot5do 1rsahh 1sodo8 1txke \
      vnv0h wq7x w9zd 81rqv2w 7008yh5 2k98s94 3769e6n 10o2wa6 165wb8o 2fxmnsx 14z5kdt 2of0iny fzog4k hj7pop 11mka6w 954n2 6z4p8 52uvo 30b7m 1o6bt \
      26v5y 1vz53 3gvmt 1eotow 75z9k 2eoip p7gyoa 4bonr 5g1lx 201pb 1zq8r 1qb0p 2rxj0 5cuhwt 1clsd 13s8w 2fka1n 6fquf 8qr7f 2ovad 1ovva 1jxm8sb 2jjwn \
      2rmkv 17phg 1m6pu 352ab1 31tbw 295ss wu1o 19edw 106xhxy 8nv4f c2s0t 117v8 21gx4 26915 1doa4 baan0 23ghx3 hkzvbo 2vunw 10k5v 16bd2 1jqxu 8ztze7 \
      15tp0vd 3r3a5pse 2e2cvjk6 2f7yfto8 bnn0xwr bgeeb3s 5movo71l 1m3joq6 2ixcqdo 2pzohl6a 221skrkn 2m66bqec 8esymdm 8ae8mg7 3s6rr9tg 2kpahw93 \
      2diqvb2r 3ae1tsne bhisaq4 bo20jvq 2dreaz2x 2oaq2e4 1jikmnp 4v4ueddo 2250ia88 3fesvi2p 8a23a47 8fxsylv 2xw3cie0 2l20squk 3rm5rteo -ehbrgg8 \
      -fcnze90 fdlmxux abnhwr b49zqmm 1ei92qkx 19f7o01 1hfyvzfv -a5e9cz5 -9764f7m cbq2rwm l3n52p fd46c7x -g7hj4je -gbmsx6j 14alccb7 24i925xs 1f86gw6j \
      ichia3h nbp0n11 ca8u79d 1ak28w7c 3pjkhmmy 3t2vb7ap jloes2h 1lpqssi6 k4d3kek 5i6echzm 5kgkzx8q gavbc2 2rjk1y99 86s3jc 83f8sn 682plx 9adx3h 4oa78f \
      2v3m84 25fgye 1fvwok f553uj 9oh3rg c3q0y2 3ywjyg 367yhk 4yolj3 1hjaz1p 1hk458i 2g6xnc q6asmj 174aiv 173n1d c58vll 8ia9o1 e6ngaz 2ys3dr 3gpftq \
      4y116w d2npll avwx1e 48kepp 51pg3a 1mwg7u 1yqhum f1tbhs 48qdezre 479pxud3 7ju4dv 23w7am6y 7h8erx 27btte01 440glpy5 3w338tpz vyfguqp 1kfjbv9p \
      u8tf656 4w8x1mfz 4jbcnddj 2jzc3zdf 1up6zb9c yt5jwgu 11kdy3gw 2lycwlgu 35g7c6sl 2bzlmvty 10kviyb8 wp751jk r2wjm9p gkyxbgp 6t4qqe0 jydou6q 2lry5o2 \
      34ujfnz 7mtim5s 2uq7gjse 45rbgs07 3lvkrlr1 148glc5f 1ev9gxty yw5yyv3 3aanbk64 2kcmq45i 3lv3jqkk w300sfo z7y3wvz 1945upd3 3gd5cq 31zue5 182sec24 \
      2ns6ry 2t3pj3 3xte67oy 7tsvg2 6yvnfm 2dkkel 28v7kk 1g3olzsw 2mt7sq 2yktpw 4gbaeh 4f38up f1uedz 3kx09l 3puiqc 3zz4b9 33vvnt 41f6efr 2s3u8f 3cyljl \
      4t6xjz 2wr0ui bs0zum 4edinx 6ovpme 6trzg3 50m5fz awj1cxk nfdllh bla28ye gsbgap b9zgvl cpuubbh 3g56b2 qq5yy04 idbe89s jk8vvjn brilryz d2ougn \
      cuixkgh u6fh0zv 3qwy0d 1oitbiq 342c60y3 1zwdx1fd 1romdsvl 6331oz4 5wwiytf 2h7hpfru 1boadev8 2ge3g3od 1enwpmxl 1ooc38hb 18gf7u1v 28onx2ej \
      1j281mg6 5abt9jh 583i18u 1zovicju 2zoxmn5j 5z6x9c5 60c5ec2 1i6yxy7m 24kzpqop 1mkfgj45 1ed8acbm 1t5fpmlx 18jwgglt 1sj202uj 2mp64np0 57jyrko \
      5bstmvx 1tlxn5w4 -f22nrsu -d0o2y28 9je7h9i ojbkvj co61ruz -ghvxzml -8zr90wc -5cm92lv -6e9n943 -4prkw0a -4ojiedj -hpjof8z d0j6krz qvi5ut ah5gsq4 \
      d321cap xzmlkry w8jo342 5lvh6x9 dtcy72g 5bgthel v9g27kp 39gt9s8x 3gb0rmr9 dg72f8u 1hh9r7lx e8dxjjh 2ngl9oaz 2n4ryqpj 1ul0pj 1bmvhf6v x84gg xc8zw \
      3ggh2o 4k1id0 39oh32 1e9icz 1biyt3 1023lq 28pjqn t120bi s2n0yf 13hal9 dqdbne 126hjw 1jlozg59 1bn1ghkb 1u8nd55d fmnni4a imaven2 lqc4o09 11a01qcq \
      1v6ej7mm 1nvlu6eg f8lgkbj oh6tiu7 dkzdhqc 16g8uknf 1t6j41pq 1bnmzij6 htgvcmg k04i8ja d102xfw 1vvgqzog 29ozftg1 16ju5u7q sv0vyk8 i3dkpdk f16o1em \
      7j48xb 5rgrhm 8sfoln 1yr03d 2akqir 2zwsrt mxed7tu 2t6mnde6 2pc23h6q ah56bvv 18h31lup a2sohpu 36he2g8t 36burzh4 27ia5ff 1knmg5aw 13ci8pu 13eetvd \
      e23o394 mxfe9te tbyigdl 4uz3h56 a52s1m2 67ucmi7 cui07x 3em5k8 bklbur 1km2dm 1ezrna 5ccfua 307sszhn 2eo6yo05 2tn13g2g vmp77ry tpht9hq 113cgi2j \
      a2kg6c aj4fu6 ch5rej 37ff4o 3yzuvs 3sr2bx 19btghra 1ey7j4iy 1sg35reo edaf2di kfgzudo i6bgn1m 1eb98di 16tgzbm 1serksn doabff hi82et kkivnk \
      12d64p2z 1u3ewxvr 242dqfyc e1od4if rukxtcr g5yqpri 1xl6gx 1tl01b vnudrey 22zbl2 1u34ey 21pmq7 2e7sd3 bipjul b5uuuh 3m47v9 1d26t0 1zsmnt x92uelm \
      23a0to 29ndz7 5qkkmx 2pnffq 4t5u16 1u76tj 23edy4 6o0kqh 9mq9s2 5xd3sdt 28paro 257n6j 2e1r71 2t3c64 84pel1 1w9xdp 1wj5g4 i92051x 9c8f4fk iz0vti \
      6zjfj5 gu4rhqn gy1baoz 57jzfz 3w0ppgj 3lfimy0 d2lo4k3 eowpu2j 94j5gm 6ql88t 7tml49 e3dyez3 2udu9q3 7feyu57 5457936 4m5bhc2 2wvhofk 2wb8ewx \
      a5a9xsa 7v4z9wd 53vemzr 42bn4w3 4rrtehc 2xxvex5 2z39omi atcmcke 3dmpirr 3cu6tur 545b5fn 7qs1lo9 2wu5qdq 2wcdvmp 4cocgqi 7umk1uh 94ogg6t 42c7wb8 \
      69mhcx4 2xwiroe 2z5anvx 62na3en 3djme9v 3cw94tu 71gsr32 -9xz0we -atrxuy 612kgq v9gmxh a4u6pw -tgges6 -nhq7w1 e74p0b -3b0j83 404nfj wduis7 \
      -du21rw -5fbu3j wx5v74 l6lyaz nb0lf 5ymofct 5yy9hva bmk9x 2z8eypn bn6v9 5yv20mf 8omknvv bscy5ub 1ykijjb 3vdl564 2nshqvc a95wxry a81gdww swk0tz \
      4xci4d2 dvvvhk dxetts 4ji20s a5eo56 9camtj 1x1wah 3y12os 1rjueu 1v0z1u0 2lmsnay 1kg4r65 swniaa ocem1s hfdeo9 9d3f7w 5ntmj9 7zbz2p 2aydyk 1ypj6p \
      38xylb v07791 7fn8d4w 7gid9yz emqleb 3ipld6w eofvem 88dv30m 7rebzsd ahzmwz8 2etmlvo 32q7vi8 39gkode ai06iqp axsy7x1 2aqbi1c 4u75qso 124irfl \
      10lgfpq 37esk4f 6zh4sl1 6s1cf8i 1bi8ud5 2sgbtzj 1a3nntf 6s2ip8s 6rqxnxm navni 3dsjkwv bmlvb bn5ri 512qcfe 1unp82l 57xly5n rpdt1a sr5mtf 263z8lw \
      1p2c4e 1z1ewg 2hwce8 jjga2 srlv2 oq792 1fh6l8f 2wae9f8 345955t k1dnm4 17nk80l ljq7yg 4gjtvxo @1,1 0 289wxyu 0 0 pdzgk 16fsy7 55lcil 1g8caw rnvfl \
      1nx90g 20i184 pubk7 y4ok0 6v43go htvpl h79dh 1kmevvn 13mfjo yy8tt 2ja4j0 1h9aqk 4wolyc q10n7 ndhtl q2nrc 1bdhri 41t3gw nwscu j9o0o gzfee k4tat \
      bn0wlq irm8i j0fbn 796maw 91jza0 rh4qb ch2hr 1j11r2 17dixsk 12ehss 2474im 6b68rm 1kw6y3 e62fa ecz5z 1q9iyp 10plbn f6jnh7 kcvpd6"⟩

@[no_expose] def shapes : List PhaseExtra.Signature :=
  (PhaseExtra.decodeSignatures shapesPayload).getD []

private theorem checked :
    PhaseExtra.checkBlock blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : PhaseExtra.Book // b.shapes = shapes} :=
  PhaseExtra.publishBlock blockSize shapesPayload pricesPayload checked

def signatures : {ls : List PhaseExtra.Signature // PhaseExtra.Certified ls} :=
  PhaseExtra.bucket shapes publication.val publication.property

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.B15.PhaseExtra.Wide.Block028
