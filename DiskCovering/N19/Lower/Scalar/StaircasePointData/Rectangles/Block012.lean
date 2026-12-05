module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block012
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨5901, String.intercalate " " [
  "2s 19783p4vagf7 1 7hr0elki8s4z 1 1ox5sbhqhaag 2 y3yc3u99p4du 15 kwxzu8a1ee1t n finerud1phv6 1d @4,2 2rcrb2qis4ha 4 csmvc87q902y 6t 4ieho5zgnyv5 2f \
7hncq6q8aign p -hjmaj7cml005 d8 encidm0tcv8 7hncq6q8aigm 1 1 1aa2irx3zy1c 6jroq6rycc1p 1 3 1 1h1mpijhy3bg 68alpvuk0y2k 1 1 274y6yp8womg 4o32dq72ge55 1 1 \
2ecgve8afkub 45nw4ln6s687 @d,3 5eyy4g8ojf3y -4pk78ihnoz6n 1 1 4duba3zilhrp -1tlkqmp4ru0z 1 1 3kaqtrktt189 qiyxatcet4n 1 gn82mhpoto6e9x \
dgradj9ux6ozvvldrncw 19a9zohehfbc 1 7hqhz2qjfldt 1 1ouw4vzhxae4 2 y583lo0ih8lx 16 kx4bs4qiuraa m fkepgj9mvj68 1d @4,2 2rbx8ityboss 4 ctyitv14utb4 6h \
4hxql5na15um 2b 7hmrrhzondfg o -hjmaj75rb2d9 cq eogbdua3wup 7hmrrhzondff 1 1 1a7rgibqmc3x 6jvcx24bh1us @1n,g 5efjt2eoa41e -4o89nr2rhxmt 1 1 4dl32jc213m3 \
-1stf5ym2cnlh 1 1 3k65q6vlap7n qxb48eaclwg 1 g15k2cng4ttivp @1n,1 19783p52465e 1 7hr0elkh3lwk 1 1ox5sbhlez5x 2 y3yc3uc3rtpe 15 kwxzu8afj9gt m \
finerugyzpjc 1d @4,2 2rcrb2qgwz5e 4 csmvc83kfw8o 6i 4ieho60xhdft 2c 7hncq6qayuzl o -hjmaj7ne5ysq ct encidlvq7yl 7hncq6qayuzk 1 1 1ac90inbjeok \
6jo7no69le6w 1 3 1 1g047grzdaqf 6a5gvlj7wa3k 1 1 26oqywzaqhqr 4p74w4rm1osy 1 1 2e462dl37ah9 469p5ztmquzo @3a,e hniy3d2hgv6i6r @1n,1 19a9zohkxugc 1 \
7hqhz2qickn1 1 1ouw4vzd4c9t 2 y583lo37ih1v 15 kx4bs4qw9n04 m fkepgjdczmzm 1c @4,2 2rbx8itwk00e 4 ctyitux72yt2 6h 4hxql5onqadg 2b 7hmrrhzr6pa8 o \
-hjmaj7fxlkqx cq eogbdu5aobc 7hmrrhzr6pa7 1 1 1a9yby1br11x 6jrvedbnwfiy @1n,g @3a,b xz1yo38zw7afb1 qxikr2jpuddzrr6rjaps 19dbgnu4462l 1 7hpzksphw7w3 1 \
1osmk36gxlou 2 y6hx16d57vuh 15 kxanl1aeofri m fm5zk838awnp 1d @4,2 2rb374uck1sb 4 cva4m8poogje 6h 4hh3jk7qui18 2a 7hm6thg0yjij o -hjmahfgic7nt cn \
epk05kz36on 7hm6thg0yjii 1 1 1a5g9zkr2n84 6jz14q1ik21g @4x,g 5dw9u9lq4mzd -4mwek2lwgtsi 1 1 4dbvjvo9yva3 -1s1az6f0kyln 1 1 3k1ksi9n7cw7 rbmq26gbjr8 1 \
re8023isnhmcfp 2oy99wnkl1c76diocq9s 19gciswf63f0 1 7hph7r1a1sgy 1 1oqd1vcmj92a 2 y7rsfe3o0u27 16 kxgz92ja9g2z n fnx94z1q9s45 1e @4,2 2ra96w48etbd 4 \
cwlookgz56rj 6r 4h0ki8dxp0ag 2d 7hllw5y7eeq3 p -hjmahf3dxe7s d3 eqnko5r9nnq 7hllw5y7eeq2 1 1 1a34z72aov05 6k2pd6htbmcn @1n,g 5dd44r85n8l5 -4lklx56hw0r0 1 \
1 4d2opx7cnwe1 -1r9863fzdwxm 1 1 3jx00ohe0l04 rpxquzdqocv 1 yd0lycy3m1aeif 3d6tldtgqao8yywcfwu8 19dbgoyolkcw 1 7hpzksio8621 1 1osmk2c70dnb 2 y6hx1ndxbcqi \
16 kxanl3myokv1 n fm5zkvkystyg 1e @4,2 2rb374j79fac 4 cva4ljyd9v6u 6s 4hh3jsueshdf 2e 7hm6thw02iwo p -hjmaj7c86fni d7 epk04qqg07c 7hm6thw02iwn 1 1 \
1a7nj5kgzbm7 6jvj5vbt0r4i @4x,g @3a,b go4upvcdsg9gfd @6k,1 19gciu139izs 1 7hph7qufayek 1 1oqd1ui6r7zy 2 y7rsfv90lht3 15 kxgz94wbhtlu m fnx95mokcy92 1c \
@4,2 2ra96vt1172z 4 cwlonvn0hohp 6g 4h0kigzr4zgm 2a 7hllw6e95cwm o -hjmaj72tw1v9 cn eqnknbfvhg3 7hllw6e95cwl 1 1 1a5cm4n8wdib 6jz6y64y3164 @1n,g @3a,b \
fte6ns88fncgzl @1n,1 18uwc35q3y44 1 7ht2h4ntrq98 1 1p69463bvi38 2 xyvtjwjrdnyb 15 kw8mp9lbo8ov m fbm1x8v4e2qh 1c @4,2 2rg3wvhy05ce 4 cnbrvfbx3mga 6k \
4kandwe6o7r1 2f 7hporrzcwx5n o -hjmahgz6set2 d2 eiw3829jshc 7hporrzcwx5m 1 1 1aniscqkivqj 6j66qugja9ps 1 3 1 1exze29ld8tm 6c08rwdiz57s 1 1 268i3tclrymc \
4qb5ksazwymw 1 1 2dvv17llp9mw 46vhfkkcr00r @d,3 5h5stp8au4e5 -4uwmh1ryjgrj 1 1 4evf5ze49uny -1wqkzwfkeyrj 1 1 3kt4vousb3bq oxg8xl9ttjj 1 1p1ocd4xamzxm9 \
6252vah1bc0g5cf0sn4 18xzwyktms56 1 7hsjwmgxtbik 1 1p3z69r7grwg 2 y05dafaw0m5i 15 kwez6y1jkqx3 m fddf3u3mu7dt 1c @4,2 2rf9poh9shzd 4 conmdxpvn4x9 6k \
4jtfnqyoy2z2 2e 7hp3qcxvl4ml o -hjmaj81yp9go cy ek0diwelga3 7hp3qcxvl4mk 1 1 1al8xy7ho4rf 6j9ty5wh4dw4 @1n,g 5glw4qrddenh -4tkewmccgbqo 1 1 4em44j4fc2e7 \
-1vy9ttgf0j6q 1 1 3koj46zqrg7j pbut2uv6j9c 1 amwxq945qbu9j 7kocl43an60k6oirzsw 18uwc49owxyp 1 7ht2h4h6jxxm 1 1p6945a0t3ga 2 xyvtkctmjezr 15 kw8mpbv19ime \
n fbm1xvirth1n 1c @4,2 2rg3wv754c32 4 cnbrur0g2o98 6w 4kane562z0ik 2j 7hporsew8x9q p -hjmaj88y6d2t dj eiw378heken 7hporsew8x9p 1 1 1apm81zvsgws \
6j2to8ykra0m 1 3 1 1dv6si9gmuv8 6duxfe123ngl 1 1 25s7k815og6r 4rf4g0xsdbc7 1 1 2dnjrq1gcy6x 47h8xh02023x @3a,e 7t49628yhti67f 5dwijtb562oecr1cpgjk \
18xzwxgzvvc1 1 7hsjwmnknrcy 1 1p3z6akhxjbf 1 y05d9z058i64 l kwez6vrute4g j fddf37fyoegb 10 @4,2 2rf9pos2dsqz 4 conmelypk0dg 5o 4jtfni9kvb4o 22 \
7hp3qcid0asv m -hjmahh2b13of b2 ek0djq311b5 7hp3qcid0asu 1 1 1ancr0pqi0lm 6j6gfg35lx64 @1n,g @3a,b 1i16x1hd0vrcrxd @1n,1 19132fr3v8nw 1 7hs1ddd3t5hl 1 \
1p1pb0bgdp8m 2 y1eyyb1okmjn 15 kwlbjmvvcn91 m ff4rmaawpagj 1d @4,2 2refjnirace9 4 cpzf4uhdn7bk 6k 4jcc5rt1gxlb 2e 7hoipm6ndrkv o -hjmaj828zvaa d1 \
el4jh5op4ok 7hoipm6ndrku 1 1 1aiyzferzod5 6jdh6ao5ftva @4x,g 5g246phd0n54 -4s89um2imx5a 1 1 4ectsvvgopjq -1v602ddb1mqc 1 1 3kjxiqcpzj4x pq8rswfxg48 1 \
iz0bvl1i1i3l1z @87,1 1945smaspimv 1 7hrivd9u59bf 1 1ozfidqjb88f 2 y2omjmhhwdrd 15 kwrnrc0vbdqg n fgw3hdymzmjm 1d @4,2 2rdlesl6y5vt 5 crb64ra6d255 6t \
4ivcu8mqliv5 2g 7hnxpjopkd41 r -hjmahgq3k4kx dh em8l3vp7j2y 7hnxpjopkd40 1 1 1agowrrul7t0 6jh4f8ps7307 @1n,g 5figvtolh3co -4qw7aotaigbw 1 1 4e3k6tierh30 \
-1udrpddewj9u 1 1 3kfc39n6lp7r q4m56lkwipg 1 1vkheef7seuw6ir 6qdn6rmxglchxxsovtog 19132fr8ha50 1 7hs1ddd31fra 1 1p1pb0bcz83b 2 y1eyyb3kv4bn 15 \
kwlbjmw4ubae m ff4rmadji07q 1c @4,2 2refjniq17tx 4 cpzf4uekig3t 6k 4jcc5ru1jfi5 2d 7hoipm6p6led o -hjmaj89jdem5 cv el4jh5l9e0k 7hoipm6p6lec 1 1 \
1al35wdyz96x 6ja37gtf7ksa @4x,g @3a,b b1yojm38hqbtr @87,1 1945smav3ura 1 7hrivd9tqtig 1 1ozfidqhjcvd 2 y2omjmihl4yb 15 kwrnrc109m0s n fgw3he00gg1z 1d \
@4,2 2rdlesl6amtw 4 crb64r8pr0wn 6u 4ivcu8n995ae 2g 7hnxpjoqi58w p -hjmahgtvv4p5 db em8l3vnf6nf 7hnxpjoqi58v 1 1 1aitgogbrdhe 6jdq0b3kwztz @1n,g @3a,b \
1vg1r1h5nmo7u7v @3a,1 18uwc35ucpz3 1 7ht2h4nt2bui 1 1p694638rh2s 2 xyvtjwlhl5ap 15 kw8mp9lkckz3 n fbm1x8xizwz5 1d @4,2 2rg3wvhwuutv 4 cnbrvf9c541v 6w \
4kandwf47qkg 2i 7hporrzekb7w p -hjmahh5wn6xy dg eiw3826dy6q 7hporrzekb7v 1 1 1arowa0hclqm 6izhoxc3k657 1 3 1 1crosfc15ui9 6fpiuo02q5i8 1 1 25bvao2l0b5k \
4sj1i6pkjl1s 1 1 2df89qmubcb6 482znu86d5pb @9u,e 6re55jqie2au0z o8kbh5w59c1sldo36kg 18xzwyl09w5w 1 7hsjwmgwphiq 1 1p3z69r2kx1c 2 y05dafdlvcdp 15 \
kwez6y1x76tw n fddf3u7evdpj 1c @4,2 2rf9poh7zoxk 4 conmdxlu2s4x 6v 4jtfnr055yya 2i 7hp3qcxy6a96 o -hjmaj8cgvynu dg ek0diw9n9k4 7hp3qcxy6a95 1 1 \
1apfsiq9nphm 6j3401mm9xw4 @1n,g @9u,b 4yzm14d3wt5kld @jo,1 18uwc49roktv 1 7ht2h4h63dkw 1 1p69459ys186 2 xyvtkcur3y4m 15 kw8mpbv6x7uo m fbm1xvkcauie 1c \
@4,2 2rg3wv74dem9 4 cnbruqyrg5zq 6l 4kane56ouj21 2e 7hporsexbnno o -hjmaj8dbwp6l cx eiw378fcblw 7hporsexbnnn 1 1 1atqt8loxy78 6iw6sodnvv8z 1 3 1 \
1bnfl09hov05 6hk12bnkjvb5 1 1 24vh9naiad5z 4tmwrlkzb6b1 1 1 2d6wj32i654x 48opmtawqyy5 @3a,e 3zhomdxkxh4swd @my,1 18xzwxh4v7cl 1 7hsjwmnjtvv3 1 \
1p3z6ake9n62 2 y05d9z26mju8 15 kwez6vs51824 m fddf37ispa78 1c @4,2 2rf9pos116ym 4 conmelvodqr2 6k 4jtfniao1845 2e 7hp3qciey60t n -hjmahha6o4mc cy \
ek0djpzbe9o 7hp3qciey60s 1 1 1ari2o3yyl3o 6izsnrb5j9mg @1n,g @3a,b 8ery7ylcfg17r3 uapecgd6ko28qq33z7k 19132gvdrvoo 1 7hs1dd6dsqxs 1 1p1pazhqw1n3 2 \
y1eyyrm0orp4 15 kwlbjp6qvbhe n ff4rmxapahp5 1d @4,2 2refjn7t8a99 4 cpzf45y9r0zn 6u 4jcc60k08ohc 2h 7hoipmmdh7dm o -hjmakzpdj60b df el4jgbo5z4u \
7hoipmmdh7dl 1 1 1an6kplrvdds 6j6qbzsrig8u @4x,g @9u,b 6gqy717gg8uursf @d4,1 1945snf4r39k 1 7hrivd33azuo 1 1ozficwp3oov 2 y2omk35pe9zg 15 kwrnrec4uxnr m \
fgw3i12lhfq2 1c @4,2 2rdlesa7835s 4 crb642pbrtvj 6j 4ivcuhci7grd 2c 7hnxpk4hpqxx o -hjmaj8ejedpe cs em8l31n0zdf 7hnxpk4hpqxw 1 1 1akx8u31qbml \
6jacorsq0qvm @1n,g @9u,b 19croe4ehp4p9x @3a,1 19132frfb0sv 1 7hs1ddd1wf47 1 1p1pb0b7xyjy 1 y1eyyb6dxovu l kwlbjmwivzch j ff4rmahfstot 11 @4,2 \
2refjnio6fh5 3 cpzf4uaeu4mr 5n 4jcc5rvix7gl 21 7hoipm6rujge j -hjmaj8kbost2 av el4jh5g693p 7hoipm6rujgd 1 1 1ap982yn10m8 6j3ejoe6z9iy @4x,g @3a,b \
44qsxy93k0m023 @6k,1 1945smb5zouo 1 7hrivd9rxaeg 1 1ozfidq9hhax 2 y2omjmmzjy6t 15 kwrnrc1mqi3n m fgw3he68ymky 1c @4,2 2rdlesl3bui9 4 crb64r22z0rj 6i \
4ivcu8plxa5x 2c 7hnxpjourgmb o -hjmahhb2hdmn cs em8l3vfb5mw 7hnxpjourgma 1 1 1an09gm1vrc0 6j70gfkyd8eu @1n,g @3a,b 251xc8c6jdrfbr 7r7xwuooq0z4tvqff28 \
19783p587bkz 1 7hr0elkg2vwu 1 1ox5sbhgwdkd 2 y3yc3uemt9ha 15 kwxzu8as54en m finerukh027x 1d @4,2 2rcrb2qf935i 4 csmvc7zuttrv 6i 4ieho628l7yc 2c \
7hncq6qdcsjh n -hjmaj7wzui6k ct encidlr6vsp 7hncq6qdcsjg 1 1 1aeepypzb3l9 6jkrozzlht15 @i1,g @102,b 8ck1iarvri2hr @q8,1 19a9zoht8o7c 1 7hqhz2qgyeji 1 \
1ouw4vz6xz9g 2 y583lo6o9rw0 15 kx4bs4rdihhy m fkepgji5f7bf 1c @4,2 2rbx8itua451 4 ctyitus4svks 6h 4hxql5qfmlc4 2b 7hmrrhzug4ix o -hjmaj7t0jntj cq \
eogbdtz3xws 7hmrrhzug4iw 1 1 1ac4ezoaois5 6joezkftktir @1n,g @102,b i7pye9m22hiaev @87,1 19783p5dd9na 1 7hr0elkf7q7z 1 1ox5sbhd2evj 2 y3yc3ugs24bg 16 \
kwxzu8b2u7qy m finerunfx35q 1d @4,2 2rcrb2qdu9tm 4 csmvc7wpgk20 6i 4ieho63ck4dx 2c 7hncq6qfdpdg o -hjmaj8555i8w cu encidlncakf 7hncq6qfdpdf 1 1 \
1agjncce7ylq 6jhctyvu85et @i1,g @3a,b av5cujtydvtul @jo,1 19a9zoi02dgq 1 7hqhz2qft5iz 1 1ouw4vz1v5d6 1 y583lo9iumek l kx4bs4rroykj j fkepgjm37787 11 @4,2 \
2rbx8itsesc2 3 ctyitunyxdro 5m 4hxql5rw5ycb 20 7hmrrhzx4o9a j -hjmaj83rronh as eogbdtu0t00 7hmrrhzx4o99 1 1 1ae9pvhmj8zd 6jkzog4es87o @1n,g @3a,b \
12g46fjsh3sg6gr @13c,1 19dbgoyv8m3s 1 7hpzksin3yhe 1 1osmk2c21ze0 2 y6hx1ngpm3l6 15 kxanl3ncitcf m fm5zkvot88tb 1d @4,2 2rb374j5fqp2 4 cva4ljubdvfe 6h \
4hh3jsvtn1mk 2a 7hm6thw2onor o -hjmaj7molabh cn epk04qlhthd 7hm6thw2onoq 1 1 1a9tzu1rvphx 6js2ay0ou3de @4x,g @102,b 727jlqdydlkiqr @rv,1 19gciu1d82xq 1 \
7hph7qudmj0l 1 1oqd1uhzav98 2 y7rsfvd7s8x0 16 kxgz94wwbifn n fnx95mucq749 1e @4,2 2ra96vsyaero 4 cwlonvgxk7oq 6r 4h0kih1v0fvh 2d 7hllw6ed2uj1 o \
-hjmaj7ihzyoi d3 eqnknb8g7cx 7hllw6ed2uj0 1 1 1a7jgh98o2la 6jvpn4ofsqal @1n,g @102,b 7s4yxe8sdvoff @87,1 19dbgoz3656x 1 7hpzksilrxfp 1 1osmk2bw4wcw 2 \
y6hx1nk1exnp 15 kxanl3nt1xh0 m fm5zkvteknk9 1d @4,2 2rb374j39abp 3 cva4ljph4nr8 6h 4hh3jsxidjsr 2b 7hm6thw5t3ec l -hjmaj7z670vv cl epk04qfkzg9 \
7hm6thw5t3eb 1 1 1abzo9bbmcin 6jomjqridm07 @4x,g @3a,b itslcm8nihln8x @87,1 19gciwacoslu 1 7hph7qgqa2j7 1 1oqd1std9pb8 2 y7rsgtijr15t 15 kxgz99m86c24 n \
fnx96xwmnpe5 1e @4,2 2ra96v6n1eg5 4 cwlomi0rzq4b 6r 4h0kiy6sycxq 2d 7hllw7abjyfp o -hjmamqxd5b8u d4 eqnklmv5dkc 7hllw7abjyfo 1 1 1a9pih8n3fyu \
6js9furcxv3r @1n,g @3a,b chcbp40sknrei49 @1n,1 19783p5k6zdh 1 7hr0elke2jzk 1 1ox5sbh803r0 2 y3yc3ujm4tn0 15 kwxzu8bgz35x n finerurd7atw 1d @4,2 \
2rcrb2qbz4hr 4 csmvc7sjng7f 6t 4ieho64tdiyi 2f 7hncq6qi21wg o -hjmaj8fwqh22 d8 encidli95no 7hncq6qi21wf 1 1 1ainsvlzxcg3 6jdz2dkop5c7 @i1,g @9u,b \
kboeb8lo7jhzkl @1n,1 19a9zpmf9ylb 1 7hqhz2jnhwdy 1 1ouw4v4z0q3l 1 y583m552dmzj m kx4bs73r2clw j fkeph6xsiaes 12 @4,2 2rbx8iipndqd 3 ctyit60b65ny 5m \
4hxqlef22wjh 20 7hmrrifsyajf k -hjmakzt5zbiz at eogbczpd5un 7hmrrifsyaje 1 1 1age8tme1kmw 6jhlgt2ul8iz @1n,g @9u,b 1mlxdll18uhap99 @q8,1 19783p5nbvml 1 \
7hr0elkdjmym 1 1ox5sbh5oc9d 2 y3yc3ukx177p 15 kwxzu8bngw6z m finerut647jg 1c @4,2 2rcrb2qb49tt 4 csmvc7qmtjb6 6i 4ieho65hn580 2c 7hncq6qjabjr o \
-hjmaj8kutanm ct encidlfx0hg 7hncq6qjabjq 1 1 1akr6sifay7t 6jame0tlzvd9 @i1,g @3a,b ae6fcvv73eea2t @v5,1 19a9zoic20fr 1 7hqhz2qdsopv 1 1ouw4vysxykm 2 \
y583loej2228 15 kx4bs4sglqm9 m fkepgjt09olm 1c @4,2 2rbx8itp4iaq 4 ctyitugnmt37 6i 4hxql5uggm69 2b 7hmrri01ua9r n -hjmaj8mo0x4s cq eogbdtl32v5 \
7hmrri01ua9q 1 1 1aii023u2oqa 6je8cg2cb6kr @1n,g @3a,b 1b8rd71gv6ljmj @my,1 19dbgnuxfyse 1 7hpzkspcymfu 1 1osmk35v1ops 2 y6hx16pg7cel 16 kxanl1c3sz7q m \
fm5zk8k7oz96 1d @4,2 2rb374u4hy6h 4 cva4m87sc5r8 6h 4hh3jkdzfheb 2a 7hm6thgciamm o -hjmahgqotspc cn epk05kd86zt 7hm6thgciaml 1 1 1ae4knjuird8 \
6jl7w29evu5r @4x,g @9u,b 1c8koiwt8dbkr1 4uigp16fg9lyioc0mww 19gciv66uplc 1 7hph7qnhy4ea 1 1oqd1tnfdr2w 1 y7rsgckwcovf l kxgz97a94dus j fnx96akekrb4 11 \
@4,2 2ra96vhpdwsl 3 cwlon6jla18d 5k 4h0kipouly38 1y 7hllw6uh0eir k -hjmakzqnd524 am eqnkmgsxjgf 7hllw6uh0eiq 1 1 1abusctulj89 6jouc52kx08n @1n,g @9u,b \
7cgr6bjgoj6err f5cp686lac14dd1jzls 19dbgozfwbjh 1 7hpzksijmux4 1 1osmk2bmmz12 2 y6hx1npdnj4e 15 kxanl3ojkvq7 m fm5zkw0rw71i 1d @4,2 2rb374izre6y 4 \
cva4ljhpic8g 6h 4hh3jt07u4ls 2a 7hm6thwatik6 o -hjmaj8j7nhn1 co epk04q63gkf 7hm6thwatik5 1 1 1ag8p8u7xc7i 6jhubp9bwgs6 @4x,g @3a,b 8a8z5u7a95eog3 @ge,1 \
19gcisxl7zmb 1 7hph7r12ynhy 1 1oqd1vbr279j 1 y7rsfeledcha l kxgz92lq6swo j fnx94zq61pig 11 @4,2 2ra96w3wtprk 4 cwloojrarvz1 5l 4h0ki8mu1tiz 1z \
7hllw5ynzt4e n -hjmahgxjpw8j ax eqnko4vx532 7hllw5ynzt4d 1 1 1adzac5dhuib 6jlgbscriaqy @1n,g @3a,b xaoxxqvalppm6r @9u,1 188v3b01w6rw 1 7hwpfpryz5gm 1 \
1pm8ql2s7q0h 1 xq2hlgcuqvzp l kv03g7rfke7b i ez9xkgclqk09 10 @4,2 2rm07qr2fi7v 3 cdzep0z3pqtx 5h 4nqka8m7o3l0 23 7htsl2iwhbnc j -hjmaj75wy7pw as \
eaym0g9uidq 7htsl2iwhbnb 1 1 1bbbj27ytu9m 6i3rpi1vahfo 1 3 1 1aid5yhazbbs 6jeg2y7b4x8t 1 1 24f1fm8u9veh 4uqq8lfq6jye 1 1 2cykjkzoq46d 49aeuj97hgo4 @d,3 \
5lq76j1j2cwx -55oukoingi5p 1 1 4gym2jnbrif7 -232hmfobqv36 1 1 3lu5594qlv18 lpm2te3kdrw 1 7u5izgrz7sedd3 @9u,1 188v3c3dfeei 2 7hwpfplixdxy 1 1pm8qkajr7in \
3 xq2hlvt68nfc 1o kv03g9xzsnig q ez9xl23d8724 1y @4,2 2rm07qgnatvx 4 cdzeod4tdfyz 7x 4nqkahl0rx4w 30 7htsl2xyamoh r -hjmakxu69ol1 g2 eaylzmzfsbi \
7htsl2xyamog 1 1 1bd9fwz66iqo 6i0m2pt6zttb 1 3 1 19cfa8asuksf 6l8rx4pvhrz0 1 1 23yjr05zb2z6 4vuhxi2m7f63 1 1 2cq8b203ookw 49w3b52spia7 @1n,e \
5k904m63eo2hbl c4a5qky2mo0waou1la8 18f7xvto8kz1 1 7hvnue7q2kkd 1 1phnwqr7o9mk 2 xskvyz7cw41e 14 kvcu7ioxtprb n f2sxjqinxq7w 1c @4,2 2rkbe80zqd9b 4 \
cgnrs43z8bsq 6z 4mqjbh0uydzg 2m 7hsm99zmel8j o -hjmamblmjw34 dq ed8sx7cy556 7hsm99zmel8i 1 1 1b6w780vwtxe 6iay8m0aiye8 @3a,g 5kk71p7d2iy5 -52zd5kigyodh 1 \
1 4gfotl1nerga -21h9ug4j5xiu 1 1 3lkv1ey650fk mio9ndavdm3 1 1cj8htuf9opm1e7 1olesowqd5c4hhg67yf4 18f7xtv7h6uv 1 7hvnuejbmm35 1 1phnws64b5m9 2 \
xskvy786kl0e 14 kvcu7er7oo5b m f2sxin9vs9ss 1b @4,2 2rkbe8jrtx6s 4 cgnrtavnq3xj 6o 4mqjb14nvplt 2i 7hsm998j20od o -hjmaj7ices1y d7 ed8synuqtv4 \
7hsm998j20oc 1 1 1b8utp8l4iyl 6i7rptakv07n @3a,g @1n,b 47xuufn68bgelf @6k,1 188v39wpmeaf 1 7hwpfpyf59u0 1 1pm8qlv17bkm 2 xq2hl0w8t3jj 14 kv03g5ktv16l m \
ez9xjulfjtfg 1b @4,2 2rm07r1hr846 4 cdzepotu65be 6q 4nqk9zn8i4gi 2k 7htsl23ududr o -hjmahggh9x5f dd eaym19kt146 7htsl23ududq 1 1 1bf6mq8x1j7h \
6hxhi4qs8inl 1 3 1 185jego7n618 6n30lg4po3av 1 1 23i066wxk4pd 4wy7un7kujog 1 1 2chvtbnwcpid 4ahr0rq6qcr3 @4x,e k3gjfqwajel99 1xszh7o66i8s7gxlurk \
188v3b03jzp7 1 7hwpfprypcj4 1 1pm8ql2r0s1v 2 xq2hlgdi90db 14 kv03g7rivvqf m ez9xkgdit2zi 1b @4,2 2rm07qr1zno8 4 cdzep0y3gco6 6q 4nqka8mlb2fs 2k \
7htsl2ix47ph o -hjmaj78k9tlw dd eaym0g8lypb 7htsl2ix47pg 1 1 1bh33p6mooix 6hudzjw06ckt 1 3 1 16xmn1cs6ro9 6ox64h86b0am 1 1 231enixbzhpx 4y1w0chovaeg 1 1 \
2c9j27hmagrr 4b3dzk4oeymb @1n,e ebqnpgsopvcnx @6k,1 @4x,s 1baspz0vdoc4 6i4m9anrdiyb @3a,g @4x,d 18f7xtv8eesq 1 7hvnuejbh58e 1 1phnws63n5ms 2 xskvy78jres5 \
15 kvcu7er9jhit n f2sxinaeabii 1c @4,2 2rkbe8jrl2g1 4 cgnrtav3k8h4 6z 4mqjb14vdgx6 2m 7hsm998jeshz o -hjmaj7jt96ts dq ed8synu22xj 7hsm998jeshy 1 1 \
1bcpw8lwvs6l 6i1huv4o5tes @3a,g @1n,b 24ktbxdgys4gbp @87,1 18idp1oyfiqn 1 7hv53my6ecgk 1 1pfdltdebs4b 2 xtu60hk3aq76 14 kvj7dmsu6cb3 m f4keaj1skp7v 1b \
@4,2 2rjh18g966q9 4 chzvj2sqwcm9 6n 4m8pnjpltxc0 2h 7hs14dvd9i1i o -hjmaj7qkzkpt d5 eedplcqewhd 7hs14dvd9i1h 1 1 1b4odgo590vs 6iejjg4dk9jv @9u,g \
5jetazdzy60d -50a61s4p9pmf 1 1 4fwumgf02f32 -1zw7ueg0b8p2 1 1 3lblmqme1j2v nbo0i8ytvwp 1 zcnbh1s35v6fyr @yf,1 18lj0dms71kx 1 7hume4mdovmt 1 1pd3dgxu0mr9 \
1 xv3i05twf5ng l kvpkexsj8geb j f6buaqywji05 10 @4,2 2rimpeb0hc82 3 cjbxdh72p91y 5q 4lr0hkylv6ta 25 7hrg07bsr0ib j -hjmaj7vrbbki b5 efihp9fbkgz \
7hrg07bsr0ia 1 1 1b2gfsgkb9mn 6ii4v4x7opgg @1n,g 5iuchurhchtl -4yxoc9e7caa8 1 1 4fngngyxwecw -1z3qzv7vst3q 1 1 3l6z6qt1j6qn nq4z5gthzh8 1 3mykpshad74289 \
@189,1 18lj0eqflsdg 1 7hume4fts8bk 1 1pd3dg50lpef 1 xv3i0lqeh02b k kvpkf00t41d6 j f6bubd7iylj2 10 @4,2 2rimpe0dw9f3 3 cjbxct3u922z 5r 4lr0htt3i5y3 25 \
7hrg07r40i7n k -hjmakytx5w9o b5 efihofvu62y 7hrg07r40i7m 1 1 1b4fs0jfcp5q 6iexgcugbwzq @bh,g @3a,b 5otuv9ij7zu5rh @87,1 18onvwf32fd3 1 7hu3pvnws9xj 1 \
1pat7rmceh6b 1 xwcvwv3mm3av l kvvxb9flluw5 j f839jj9i1stt 10 @4,2 2rhseqdbyr4j 4 cknxdt4ay2hq 5q 4l9fr0d3sc3i 24 7hquwp5ooylv m -hjmahh22ddce b9 \
egn5cb4yqcy 7hquwp5ooylu 1 1 1b08e6vg95ph 6ilq7ocxoxbk @3a,g 5ia0w4ykw0io -4xl96j07q1l0 1 1 4fe3f7yn7rm1 -1ybbkqfei2tu 1 1 3l2cwxgajkdw o4lc1t4nlex 1 \
7kfox8es49yuwlr @4x,1 18rsbt5jbxvy 1 7htl2vgg411f 1 1p8j4my24akr 1 xxmbs0gir092 l kw2a2sdzfzju j f9uo3l87eemx 11 @4,2 2rgy57psw3sn 4 clzvior5grzu 5p \
4krzepro8dyk 23 7hq9twmdpy80 m -hjmaj8b00089 b6 ehroh49cr7t 7hq9twmdpy7z 1 1 1ay08ndzl7t1 6ipbl2doj0h0 @1n,g 5hpudhffvf0y -4w8wk8kq5knf 1 1 4f4qxgwhhcyv \
-1xixkt4swtjk 1 1",
  "3kxqt98mngd4 oj13a7ke9ur 1 13cjyyridr6mfen @1n,1 18rsbs1qq1hl 1 7htl2vn1tqx7 1 1p8j4nr5j8gy 2 xxmbrkc3szr2 15 kw2a2q4w0yyc m f9uo2yqxz2h7 1c @4,2 \
2rgy580j0wm2 4 clzvjcyf222g 6m 4krzegzg5435 2f 7hq9tw6y0dp0 o -hjmahh8xb2py d0 ehrohxwtoxw 7hq9tw6y0doz 1 1 1b00aqsx2h8z 6im3ac1qarw4 @4x,g @3a,b \
3re46y6umexqrdn @yf,1 18lj0cj55l43 1 7hume4sxjbw0 1 1pd3dhqn5wg1 2 xv3hzpxjp6oa 14 kvpkevka3rx2 m f6bua4qhkpv0 1b @4,2 2rimpelmyuta 4 cjbxe5a32rco 6n \
4lr0hc476zqp 2h 7hrg06whmnjs o -hjmahgy6kh16 d5 efihq2yj2et 7hrg06whmnjr 1 1 1b6edv6iz2lw 6ibr3xr5tm7d @d4,g @6k,b h3tu23047kc2jb @bh,1 @1n,s 1b8c9jotww4g \
6i8ltonn6z12 @d4,g @1n,d 18rsbs1p2996 1 7htl2vn23o1m 1 1p8j4nr6qy0s 2 xxmbrkbfl0w3 15 kw2a2q4sn525 m f9uo2yq07aso 1c @4,2 2rgy580jh0ph 4 clzvjczfez6a 6l \
4krzegz2y1k3 2f 7hq9tw6xd6u8 o -hjmahh6akp7s d0 ehrohxy28mh 7hq9tw6xd6u7 1 1 1b1zmapb6i4c 6iiw21lrm6ov @3a,g @4x,b 6s0mlob1veta2d @1tk,1 18rsbu9aa21v 1 \
7htl2v9uo89x 1 1p8j4m4zx27a 2 xxmbsgk9h2we 15 kw2a2umzh6ch m f9uo47oj203x 1c @4,2 2rgy57f37f2a 4 clzvi0kw8cac 6l 4krzeyjj4n7p 2f 7hq9tx1ssbwy o \
-hjmakzafywd1 d1 ehrogan4d39 7hq9tx1ssbwx 1 1 1b3y7igytdxd 6ifpw01kgmum @3a,g @1n,b 6e0kyztosve9x8t @6k,1 18uwc5dp72t2 1 7ht2h4aj3bjv 1 1p6944gonpzy 2 \
xyvtkt43c59f 15 kw8mpe4tvfp8 n fbm1yi79dd52 1d @4,2 2rg3wuwbu5rl 4 cnbru2o2pn88 6v 4kanedyaxvha 2i 7hporsug5l2p o -hjmakzl1p3hk dg eiw36eo5qr9 \
7hporsug5l2o 1 1 1avrz5h85crv 6iswzaxlaht5 @9u,g @1tk,b bkly580xeauevl @3a,1 18xzwxh5sewp 1 7hsjwmnjocp3 1 1p3z6akdl7vq 2 y05d9z2k7thl 15 kwez6vs6xc9m n \
fddf37jblg31 1d @4,2 2rf9pos0s6xd 4 conmelv45wzi 6v 4jtfniavabjs 2i 7hp3qcifb3sw p -hjmahhbn723t dh ek0djpymnc5 7hp3qcifb3sv 1 1 1atjlom31bz9 6iwiedyt8b94 \
@1n,g @1tk,b 1v8hqti4viotuj9 @v5,1 18xzwxh8k1l0 1 7hsjwmnj7r76 1 1p3z6akbjy0s 1 y05d9z3ozmf6 l kwez6vsclowe i fddf37kw9xq3 10 @4,2 2rf9pos016tm 4 \
conmeltfifoa 5d 4jtfnibh1lvs 1y 7hp3qcigdx5d m -hjmahhg0ruk6 al ek0djpwkej8 7hp3qcigdx5c 1 1 1avkdrw9n12t 6it97qhe3qyy @bh,g @3a,b df2fld0sn8qqkl \
1ch4mybsaio3l6rc6d4w 19132fri9adw 1 7hs1ddd1eoki 1 1p1pb0b5rkp6 2 y1eyyb7ln4ku 16 kwlbjmwoyndf m ff4rmaj4gyng 1c @4,2 2refjnindjr5 4 cpzf4u8m41kg 6j \
4jcc5rw608uo 2d 7hoipm6t013k o -hjmaj8ozly2c cv el4jh5dz249 7hoipm6t013j 1 1 1arb489cl701 6j03ubfhqt73 @3a,g @1rx,b ajp18sn0ljri35 @3a,1 1945snfdf8bo 1 \
7hrivd31usk6 1 1ozficwiorm0 1 y2omk39af5u1 l kwrnrecmrb0i j fgw3i17kbs9k 11 @4,2 2rdlesa4v0qf 3 crb642k1k5y0 5n 4ivcuhednn3q 21 7hnxpk4l3vqd k \
-hjmaj8s8737h av em8l31gkcle 7hnxpk4l3vqc 1 1 1ap2irvobon1 6j3pb39sdpyf @1n,g @1rx,b 8kp45a2izclazr @13c,1 19132enihxt3 1 7hs1ddjpq43v 1 1p1pb14nrs56 1 \
y1eyxurfrp6l l kwlbjkmebnbb j ff4rlnp4frhd 11 @4,2 2refjntiobua 4 cpzf5iljihd9 5o 4jcc5j7el8uc 22 7hoiplr6v7q2 n -hjmahhhwb5ta b4 el4jhz6xzba 7hoiplr6v7q1 \
1 1 1atc9d72swfp 6iwu7ps6widn @4x,g @3a,b 3pp0zuxwmhpgv4n @9u,1 1945snffga9v 1 7hrivd31ikq4 1 1ozficwh6pzv 2 y2omk3a4m9ga 15 kwrnrecqy46g m fgw3i18q6mrp \
1c @4,2 2rdlesa4b3zu 4 crb642it1iq6 6j 4ivcuhetfxrp 2c 7hnxpk4lwgrl o -hjmaj8vfj64g cs em8l31f1wjl 7hnxpk4lwgrk 1 1 1ar40zmm9a6j 6j0f8jqhigt9 @1n,g @3a,b \
c865mizb0qlxr @1qa,1 @87,s 1axkf5inwcqt 6iq13lsf9dba @er,g @87,d 18xzwyl6qd2m 1 7hsjwmgvmrcw 1 1p3z69qxty12 2 y05dafg907wa 15 kwez6y2ag0ay m fddf3ub34ivk \
1c @4,2 2rf9poh68oot 4 conmdxhwjzo8 6k 4jtfnr1jxn26 2e 7hp3qcy0ouq8 n -hjmaj8mokh8g cy ek0diw4u10o 7hp3qcy0ouq7 1 1 1azjq0xyix26 6imu1sv5n56y @er,g @1n,b \
nfz0g6hi0sbjb @1bj,1 1945snfw8n4q 1 7hrivd2ypi3g 1 1ozficw4rmgj 2 y2omk3h2fjrv 15 kwrnredplq73 n fgw3i1icgdbk 1d @4,2 2rdles9zqem7 4 crb6428kr9yg 6u \
4ivcuhig1asb 2g 7hnxpk4sgxp5 o -hjmaj9lxo76z db em8l312jhju 7hnxpk4sgxp4 1 1 1at4sbi09ufm 6ix68lw1pjnu @3a,g @6k,b 1cfg443cxuafqnr @ol,1 1945smbeajqk 1 \
7hrivd9qjb2u 1 1ozfidq3cdyz 2 y2omjmqf36gm 15 kwrnrc23vgbw m fgw3heb0703z 1c @4,2 2rdlesl12eea 4 crb64qx0uqwa 6j 4ivcu8rei4q5 2d 7hnxpjoy0eb8 o \
-hjmahho6b5sy cv em8l3v94f8d 7hnxpjoy0eb7 1 1 1av4sz1glsiu 6ityb2p6vv5x @3a,g @1n,b ql10v3h1d37j39 @v5,1 19783p5rr9ea 1 7hr0elkcsxig 1 1ox5sbh2e33i 2 \
y3yc3umr8si8 15 kwxzu8bwmz24 m fineruvprdho 1c @4,2 2rcrb2q9wptw 4 csmvc7nxnaz3 6i 4ieho66fwhlg 2b 7hncq6ql0tel o -hjmaj8ru7vai cp encidlcm802 \
7hncq6ql0tek 1 1 1amttaxkwn8g 6j7aspfuu58g @bh,g @1ld,b apy9zw43aqkd71 @d4,1 19a9zoifk6lj 1 7hqhz2qd7i56 1 1ouw4vyqc2oh 2 y583lofzqdtv 15 kx4bs4snvvhp n \
fkepgjv12nkj 1d @4,2 2rbx8ito5xn3 4 ctyitueio5cb 6s 4hxql5v7fusl 2f 7hmrri037v3s o -hjmaj8s6vb6x d9 eogbdtih1bh 7hmrri037v3r 1 1 1akkzsvg3eae 6jawb5vuyjki \
@1n,g @1ld,b 8ltk9kqf2kxjyv @d4,1 19783p5uw5ne 1 7hr0elkca0hi 1 1ox5sbh02blv 2 y3yc3uo2562x 15 kwxzu8c34s35 m fineruxioa77 1d @4,2 2rcrb2q91v5y 4 \
csmvc7m0te2t 6i 4ieho67463uv 2b 7hncq6qm931v o -hjmaj8wsaow3 cq encidlaa2tv 7hncq6qm931u 1 1 1aovomnpc9fc 6j40a8af15nk @bh,g @3a,b 17t60smwv6yemdl @6k,1 \
19a9zma1xawi 1 7hqhz33v0k2q 1 1ouw4xmjj97j 1 y583kqvwyunt l kx4bs05o0ld9 j fkepf9hb5n4c 11 @4,2 2rbx8jfp35kb 3 ctyiv7flkda0 5m 4hxqkoogtu5p 20 \
7hmrrh4i630q k -hjmafq3utz10 as eogbfhf9wdg 7hmrrh4i630p 1 1 1amn89r0kty8 6j7lcre4pivd @1n,g @3a,b 8rbfaijhsnizd9 @9u,1 19dbgq3xfh1s 1 7hpzksbqgog3 1 \
1osmk1hex1ai 2 y6hx24ox697l 16 kxanl60xfl5p m fm5zljgsvauf 1d @4,2 2rb3747v9ylz 4 cva4kus6xvx1 6h 4hh3k1m96kvr 2a 7hm6tic8rnuh n -hjmal0aa7gjy cn \
epk03vzngzp 7hm6tic8rnug 1 1 1aic295ip3dl 6jehugjyqpsr @4x,g @1ld,b 9gjhlcisrjld13 je1us4ppt2fu2pc2jnk 19gciv6jkv2p 1 7hph7qnfswqf 1 1oqd1tn5uusq 2 \
y7rsgcq9jbig 16 kxgz97azqbku m fnx96arston0 1d @4,2 2ra96vhlvom3 4 cwlon6btj9ql 6g 4h0kiprjk52l 29 7hllw6um1718 n -hjmal0ao6533 cl eqnkmgjg0kp \
7hllw6um1717 1 1 1ag30n7wj2c6 6ji3elecbsit @1n,g @1ld,b 2msbch2ntislf73 @6k,1 19gcisxvd6lj 1 7hph7r1193tp 1 1oqd1vbjgvmc 2 y7rsfepocw25 15 kxgz92mbedis n \
fnx94zw29v6j 1d @4,2 2ra96w3u13le 4 cwloojl3sgx1 6q 4h0ki8ozbuvi 2d 7hllw5yrzx2g p -hjmahhdi9vhv d3 eqnko4ocwte 7hllw5yrzx2f 1 1 1ai5zhydbmzr 6jerkd1i9zx1 \
@4x,g @3a,b d7s1uimtpndmc1 @ge,1 19a9zoinhq85 1 7hqhz2qbvkbd 1 1ouw4vykflg4 2 y583lojay2le 15 kx4bs4t4d4mo n fkepgjzlubsu 1d @4,2 2rbx8itlzosb 4 \
ctyitu9ohph4 6s 4hxql5wwhx9h 2e 7hmrri06c2gu o -hjmaj94ovvp7 d5 eogbdtck7ah 7hmrri06c2gt 1 1 1aoopogpd571 6j4bh1hmcu6k @er,g @87,b mos65yvhx6grcx @lb,1 \
19gciu2ehc7c 1 7hph7qu7chgb 1 1oqd1uh7f0xb 2 y7rsfvsxc6as 16 kxgz94z27wn0 m fnx95ng06exh 1d @4,2 2ra96vso0vin 4 cwlonuu6lowh 6g 4h0kih9qu3x7 29 \
7hllw6ers4fw o -hjmaj9546l9d cl eqnknagodn2 7hllw6ers4fv 1 1 1ak87460sbit 6jbgsw670mh4 @1n,g @3a,b mtak2g7nmz3g1p @1n,1 19a9znegkyuk 1 7hqhz2x2snco 1 \
1ouw4wsh3no7 2 y583l7r86dxv 15 kx4bs2hm8l6j m fkepfwsoyu0m 1d @4,2 2rbx8j4mh7i9 4 ctyiuis9yrne 6i 4hxqkxbihbvn 2b 7hmrrhkdrvg1 o -hjmahhsdmnw7 cr \
eogbenb13ye 7hmrrhkdrvg0 1 1 1aqpg8n3y9b6 6j12nt4isop1 @ge,g @3a,b wzayu4fp7er7ij @1gg,1 19gciv6vxqhh 1 7hph7qndpxn3 1 1oqd1tmwlwbl 2 y7rsgcvh4d55 15 \
kxgz97bpkhps m fnx96ayzcsb2 1d @4,2 2ra96vhih45e 4 cwlon649wew6 6h 4h0kipu5p640 29 7hllw6uqwqwb o -hjmal0u42zue ck eqnkmga8e27 7hllw6uqwqwa 1 1 \
1am9npkhgol9 6j873zq2fio1 @1n,g @3a,b 5yx1k1hku892ml @1bj,1 188v3c3ej9oq 1 7hwpfpliqunm 1 1pm8qkaiykvm 1 xq2hlvtlwqcy l kv03g9y20b7b j ez9xl23z9vq6 10 \
@4,2 2rm07qgn09iu 4 cdzeod4576kq 5t 4nqkahl9v8dy 27 7htsl2xypw20 m -hjmakxvxtf35 bg eaylzmym371 7htsl2xypw1z 1 1 1biyv0ujapoc 6hrbisbws1u3 1 3 1 \
15olpn9itis5 6qr8isnk6uus 1 1 22kr5b5dst4i 4z5iexh76sk5 1 1 2c161iy5yque 4bp07n6dj764 @d,3 @1ld,b 66ntup961es7bor @4x,1 188v3c3d23z4 1 7hwpfplizkdd 1 \
1pm8qkak0r2d 1 xq2hlvt10mgo l kv03g9xz23m6 j ez9xl235vmuk 10 @4,2 2rm07qgnecob 3 cdzeod51fj6h 5s 4nqkahkxqtdx 27 7htsl2xy5jk2 k -hjmakxtl33ll ba \
eaylzmzpoot 7htsl2xy5jk1 1 1 1bktww7px6rz 6hoa3n78avmx 1 3 1 14ecu74mtkde 6sl7syx5sb1b 1 1 2241lszo8bz9 50932pnjqvgv 1 1 2bssr3grd3fp 4calp5q74wt2 @1n,e \
66g28l9gmsku5lb @1n,1 18f7xtv814f6 1 7hvnuejbjbz3 1 1phnws63wr87 1 xskvy78ehh9u l kvcu7er8srde j f2sxina6vwf9 11 @4,2 2rkbe8jrolxy 3 cgnrtavbml3c 5s \
4mqjb14sdke5 27 7hsm998j9okk k -hjmaj7j8481n bc ed8synubzax 7hsm998j9okj 1 1 1bemcp4n0qnu 6hyeibru8qk7 @3a,g @1ld,b xxcyo7l3m8v259 @i1,1 @1v7,s \
1bgi3jmsc4ac 6hvc7hph29h4 @3a,g @1v7,d 18lj0dmtawk2 1 7hume4mdiah5 1 1pd3dgxt7nuc 2 xv3i05uceoy6 14 kvpkexslh5lc n f6buaqziwd7c 1c @4,2 2rimpeb06nly 4 \
cjbxdh6ehf34 6x 4lr0hkyurd84 2k 7hrg07bt6eox o -hjmaj7xilhww dk efihp9ehvcs 7hrg07bt6eow 1 1 1ba9f9a0b5as 6i5hlelwjc13 @3a,g @1bj,b 2akx8ms9tmi7f9 @1bj,t \
1b5w2lecgf63 6icks0em0bcw @1n,g @1bj,d 18lj0cj4yxy8 1 7hume4sxkfex 1 1pd3dhqnaq9j 2 xv3hzpxh19g4 15 kvpkevk9qbpp n f6bua4qdukng 1c @4,2 2rimpeln0mwz 4 \
cjbxe5a742e1 6x 4lr0hc45pmni 2k 7hrg06whk36m o -hjmahgxw0rwd dk efihq2yo0ln 7hrg06whk36l 1 1 1bc5v72hq25c 6i2eewpmhqxe @4x,g @3a,b 1iqxiojtugp1u1r @jo,1 \
@1jq,s 1b7t7qom8cew 6i9gpvs23pbp @1n,g @1jq,d 18f7xtv7ajo3 1 7hvnuejbnpgi 1 1phnws64fyey 2 xskvy783xm98 15 kvcu7er7bb2n m f2sxin9s3297 1b @4,2 \
2rkbe8jrvoxq 4 cgnrtavrra7l 6o 4mqjb14mdrch 2i 7hsm998izgpn o -hjmaj7i1uapt d7 ed8synuvs1u 7hsm998izgpm 1 1 1bid4z2ygvk7 6hsay63fz7xu 1 3 1 132rmu3k9m7b \
6uf3zkeaqybv 1 1 21n9z88wcokr 51cm00fecl2t 1 1 2bkf6qewl5ne 4cw6g8lvwuny @bh,e xpktgiqpsd7idf @9u,1 18f7xtv7uh8e 1 7hvnuejbkfcg 1 1phnws641k0w 1 \
xskvy78buiip l kvcu7er8feaq j f2sxina36ovo 11 @4,2 2rkbe8jrqdow 3 cgnrtavfnrdf 5r 4mqjb14qvm4t 26 7hsm998j74lu k -hjmaj7ixjqpe b8 ed8synugxhm 7hsm998j74lt \
1 1 1bk7h6co1jhu 6hpaq659r7od 1 3 1 11poyqadw7ck 6w8x35bdfd4x 1 1 216g7r1gpzrt 52g3754nihgg 1 1 2bc1c94cf2tv 4dhqh0m0jhjh @1n,e 8guqcb3zbhhiy3 @ws,1 \
18lj0dmt49e7 1 7hume4mdje03 1 1pd3dgxtchnu 2 xv3i05u9qrq0 15 kvpkexsl3pe4 m f6buaqzf67zw 1b @4,2 2rimpeb08fpn 4 cjbxdh6iiq3k 6n 4lr0hkyta05g 2g \
7hrg07bt3ubt o -hjmaj7x81stm d1 efihp9emtji 7hrg07bt3ubs 1 1 1be1lk3j47y8 6hzca045qntr @3a,g @6k,b d6yrz8cp3iyqp 9p0xe2cuwj7x1co19ts @9u,s 1b9pn5fpxxpl \
6i6dpfaqr7tq @1n,g @9u,d @87,s 1bbld0of0zzt 6i3bqg55n2e5 @4x,g @3a,b @87,2 18xzwxh9h953 1 7hsjwmnj2817 1 1p3z6akaviqg 2 y05d9z42kw1z 15 kwez6vseht3w n \
fddf37lf63lb 1d @4,2 2rf9porzs6sd 4 conmelsvalvj 6v 4jtfniboapbf 2h 7hp3qcigquxh p -hjmahhhhas38 dd ek0djpvvnlo 7hp3qcigquxg 1 1 1b1ialjfytfd 6ijo24qjigsm \
@d4,g @189,b 7g6h82l5h0jtfqj @87,1 1945snfk2bfk 1 7hrivd30qt3o 1 1ozficwdrw59 2 y2omk3c18y1a 15 kwrnred0gv6y n fgw3i1bdba9t 1d @4,2 2rdlesa31v1n 4 \
crb642fzv597 6u 4ivcuhftbiqt 2g 7hnxpk4npfhf o -hjmaj92pnpro db em8l31bm5vi 7hnxpk4npfhe 1 1 1ax435p5bujt 6iqrfr6cedgg @1n,g @16m,b b7ik4ldjphi45j @87,1 \
18xzwyl7gxio 1 7hsjwmgvic0x 1 1p3z69qxaeln 1 y05dafgjvmsy l kwez6y2byi2k j fddf3ubi8nkf 11 @4,2 2rf9poh61hgm 4 conmdxhgdqad 5o 4jtfnr1pqily 23 \
7hp3qcy0z7cq m -hjmaj8nul7ye b8 ek0diw4a89t 7hp3qcy0z7cp 1 1 1b3g52l2if6i 6igj4eh7xlbk @d4,g @3a,b ky3zyrgevvvvox @4x,1 1945sop1idu8 1 7hrivcvewarl 1 \
1ozfibyqem5p 2 y2omkm4voc9v 15 kwrnrgywqzoz m fgw3irdk06tw 1c @4,2 2rdlerxossi7 4 crb63aq5yd2l 6j 4ivcur9n75n5 2c 7hnxpkmgeds3 o -hjmal8vuzjms cs \
em8l23f98es 7hnxpkmgeds2 1 1 1az2n2tuifa0 6inlmgdmjghc @1n,g @3a,b 3o1m2j9nroxa37r @3a,1 19a9zpn0o9oj 1 7hqhz2jjwko0 1 1ouw4v4j3iyl 2 y583m5dzz7r4 15 \
kx4bs74zir7u m fkeph7a500fu 1c @4,2 2rbx8iijsarw 3 ctyit5n9ajp1 6i 4hxqlejmsktk 2b 7hmrrig1czfd m -hjmal0qvz6ul cj eogbcz9f06u 7hmrrig1czfc 1 1 \
1aspg5tbqq2h 6ixuwvaqhx72 @4x,g @v5,b 3astcegcsdvkt1r @1n,1 19gcisy8gm5h 1 7hph7r0z1nlc 1 1oqd1vb9o1j8 2 y7rsfev753oo 15 kxgz92n2s2ty n fnx9503o8m5j 1e \
@4,2 2ra96w3qf7p6 4 cwloojd3xsur 6r 4h0ki8rr37rs 2e 7hllw5yx5y8i o -hjmahhy3z0i5 d7 eqnko4elhk3 7hllw5yx5y8h 1 1 1aoadhrttp6v 6j4yhgoi3skv @1n,g @v5,b \
1tf0zncwsh6cxr9 @1n,1 19a9zoiui2jr 1 7hqhz2qap75z 1 1ouw4vyf7tns 2 y583lom8aq5t 16 kx4bs4tixeds n fkepgk3ng9s1 1e @4,2 2rbx8itk2jh1 4 ctyitu5ekdxk 6s \
4hxql5yegeiy 2e 7hmrri093851 o -hjmaj9fqknxo d6 eogbdt7c46w 7hmrri093850 1 1 1auopnf08q21 6iuo811uzeze @4x,g @3a,b 2yrggzxeyedskh @ol,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkRectangles StaircaseData.rectangleRowsPart12.toList actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.Rectangles.Block012
