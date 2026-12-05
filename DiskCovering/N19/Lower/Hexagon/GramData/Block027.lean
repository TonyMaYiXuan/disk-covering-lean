module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block027
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6285, String.intercalate " " [
  "g 18d 18g kx m8 2j 5k 5v 0 @8,2 1b 2s 1s 2 5dsqnx gjdgxs 1 1 5yc1s 4 yzzbh @6,1 2 257da9 89oqgw @9,3 7 1 0 4 azu5v @i,2 62zd3 44ud8g 1 z0hp 3b2ozk 1 \
7a67h @i,2 l70zv @c,2 48lqt @9,1 b 4um67 117lb4 1 12t7aj @c,1 4 @u,2 1 1 0 @3,6 a 1 gjdgxp @9,4 2 0 1 3 0 1 c 0 1 4xa1f0 0 1 bm3fhf 0 1 e 0 1 5 @l,5 @3,3 \
@16,8 @3,3 10 1 gjdgxq @c,8 89oqgv 1 3 @c,2 3 @6,2 r @6,2 7qlgf2 @6,2 126k15 @6,2 r 0 1 4 @9,2 @1c,a @16,9 @3,4 k 1 gjdgxm @9,4 3 0 1 h 0 1 89oqfz 89oqgt \
1 r @f,2 5 @o,3 @9,2 @o,6 @3,5 3kh0qf @48,1 -ejk6r @4g,1 -k979n @4u,1 1c6inl @4n,1 bjq8r @8,1 1na5f 1njchs -37r5r @4,1 k 9 @c,1 4n9y3z i -2q8timh9 \
4l7lot8g r xez2je3ntir 24ug02caeq68 j fov9mxrl 6gn4cx1fk s -5r2i2xstcx6t 307kjzill4j5s t 74tryw4x5v5le2f4vl5x a4wzl9s90f2v5sjbteg2 12 -43es73db8bflssg0 \
lsjbmygivnsv42xd 1k -4bamdm9iltehr2tc 0 13 -35ve908bz7x886fwloqzvpq4a18dmo us04p8fqggjgj4f0nwq0wubp7xfsgsp 1l 736c62qipagu7vro4s3nexqiiym8sg0 0 23 \
-bfntvzrzznuxhfi4898hzjxnz3s60hs 0 1d -9ef1s2xd8b3fd2jgcvrzptwmzyr2xz0e2a6j 13iicnr3hqgv690ah5jjlsq9wj5g3kcplwgjn 1m \
-3v7cewz2945w84wovkn1mzribw9q12vl4ao0 0 24 -2fdt3v63yw52yi9y52v4a3fakdm8j2xfhmo 0 1n -16im7zw9yd5scxj6nvxdv8mn8tf80fogjdlr06io0 \
15e1ryt54tegnmlmhhyxb6o4feb9kbyzkuwde433bd 1w -fzj1owkl2a4iex93zsqw8nj0o69obgue9hqcoexhq 0 25 -g857i8pgmloxue2p0fkktagnmfonqg95ax1mttw9z 0 1x \
-2sdb5ir4i40rmz3ta5u4esi3ovl290gjeqc0sqlqg615sv361fth 2wacbef9cxbh5nv0id6jcdmbbpb66qnc7j5etuou34kvmeaflpcu 26 \
isuhthxj7azrgmsmkk16nlpgd8dbezdc9vgdo3iesi0jyd0qeio hdq1wejk5jwuxz63273829pvy7v14fw196wgz450irh9qdqlm85 27 \
-2riuzrka4rv8km8um5le0q4620ouzdq8aqco9zpa67lzhgkeg5w7ecb205o 4i0ov0yp60dgkh8ca1pt25i12db8vkqhscskyvz8vginel3o97inewt5u2z @1m,1 @1r,1 2m7x9jv fdaeev9a58g \
@18,1 2xjz77l76i0mz3d34 @14,1 6ufvs1ceo40r9b3ap54z531j26aielts @x,1 e50cr2fjqhy2e9mylqzyvgas0cp1sxqgebh8g 8a0csk885voxix4hwe6nu4toognigslikkvh80m9h \
3mp548ege0cht80b1pjp33bwfn7zf057c291zvhm9s 1g565p7mognqktxi96l9o6t5nunl3dbo3rkpexcf1kaft757suof 4d8cjab1v75pjztp91987l0s3z3wxduki6mevdppiloxk6ctubg8w \
@f,1 b05v5xcxr96ki91aue246bthlu1ezumaockkxkftutk7shh65rn48l4zya94r9c f2kuczffl8pl6r11jwdpruwxt1zm98xo05u1cnieb5iab5i110kscnj1skjoyr9c8n \
y6y1qwd26nx3gmve7y01z98aav3hcu3lgipz3oee0k9n6u4m18jgt2d1atkoo2mflh7i0w @82,2 0 1 -g7qck7 @2j,1 2x0a0l 0 noln 22f6m8 590i1 @2l,1 5v 5k 0 1 -ey57in @c,1 \
4lsja7 0 1x5pj1 0 1sw5pv @33,1 1inwp 1ivb4 c5i9 dpts 0 1 ycp uv4 @8,2 luiuz @3h,1 -h3u4yz @k,1 -7gkfwv @1k,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 \
123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds vkn6tsiqwzmbbp45 n179aj50cannuwxs pw5sillrohzracxp @7,1 fb25 apsw 5v 5k @1k,2 \
@9w,4 1h 2s @a,4 31 5k 1u 2 s45l3b @9w,5 3w8u1 @1k,1 2 6emqxd @9w,8 9qx6d @9,2 3lscx @2b,1 1 a1dvl @o,2 u05kd 0 1 w78jl 0 1 20gfd @9t,1 7 880ub @9t,2 \
y6ep @9t,2 2n9v1z @i,1 @9z,c 6 1 gjdgxo 1 1 89oqgu 1 1 44ud8f 1 1 1dm4et 1 gjdghv @c,2 3m @9,2 7 @f,2 5 @l,3 5ighn8 @o,5 @9,3 @a2,d u @8w,7 @9e,5 d @c,2 \
1aa0ab @9,2 6zeq5q 0 1 9 0 1 7 @c,2 2 @c,2 @9w,k @3,3 q @2u,7 2r88tm 1 2yuc2b @6,2 2nf772 @2r,2 5 @36,6 @2o,g 11vz7r5 @4b,1 -iztl 4ng5w 3u29cr @4,1 erop1 \
@5h,1 kgqj1 @4p,1 2vhdd @56,1 -w95n @6v,1 o 9 1a0r49 r0m0dq i -4r19zb3x 6o5fndz4 r x9vf44tp335 33paxgtmhlvk 19 24sh1q2krjvwx1xjwxwqnww0axnrkih9 \
8ps365228wgypevc7aax3tdw486ha8uls j t60udg5qa1my7 92gtq0vtdx4cg s fvq5868jskcgtca4x 47unvjoavdthrh9q8 1a -56l59in3enwlfrkzq9bi9rbqkmfki9a718389r \
buk6wjod8atzqzp4a8urcw2v6t40p1o6lxpm14 t 2ageehi3tgfi44fevm322j5 gnwxvl33gdhuenurx101icx 12 -2jnbl67ijtzlg287w9og 5yykohdxpmuu6k3kz7qr 1b \
2zwan8qxmdjh1ew55dht2tfcnabp5teks5j7onn2mtvoo 6xnq0y1197l607qzr64dgbtrbb5qa1egn10fce2pq5sk7 1k -qwpmt089z2kqdpobvgg 1zniw5sn8jma26p6zqkx 13 \
-vgqqf6a9otdl0l6k8aw84x0buy57270vsw 1u2y3o6r7wlu9gsp7r8esnzkncr9aiizd1l 1c 3l1a6nvu7d37d4torzm538s8qcgts8ujyanu81ba8pny5s7w01rxn280 \
5i0463uf9zl17i0ug05bgfy7v6esdlr0hseaz17wnksb1z1ojnem22b7 1l 28xd4g4ukw35sso42dplv28zkduq0o60hs m0zd8292mva35lkel2sxjzuvs933i6bscj 23 \
-gn367b0i0iwsujx3fxyvylx1wtmivwx7gg 0 1d 3j7l0i7uhqv6yz6qskpcdbbgx3j4zb9lws16v5upchmslh0rfnbjnuxywrdq88rx3 \
g6g0ty1fd65dukdqagl3eaiahhlp88vyadjxtu9w0p4l1f91fx2j5prtce37oy8th 1m -bxwm07noz6vqub4fs15lny224zi414z054i79xc 1jpz8312jwnaa17tujojg3afriv2qxom8ls47tdd 24 \
-g13ydhz5a77an7d8kojn3c3kljbp1ebh7wmw9vk 0 1n cj5i3f7cz2kfs0st0w746xuymf5l53fl74aohcwag9r2h75uzt4pyr66lfmnj81g5k383dqrmfbi1dnvz086byzvkpp4g10veo \
11gjk8ss22m4oihujbap5rfmgcxnq1dx7a411rfwjs7w798qx55ibqe8p760e6x5bixia0h0xk8ts2a9v8hh23p2ie8l85xvt0b 1w \
-oqxx6qh3amtaejmzazw6bxrib6fxowqhwax1msluezjn7wdn5oi8nalijze0v3snr2qf1lyz4oyf3whlm2tmtw9qu6fw6fc2rk 0 25 \
-11l3suqnj7g1adrnw90gkknge2hea9oyxzd8r6cbnqn9ot9hteu3ukupepy9p8ur9a49ta5qmtrnvx56ol220xweoqreakg0 0 1x \
-dejgkgrviodc72rodakuto4t54zff64ddpkxkq6na7nbwuxtx76asxnrniz9gnjvhun3tcx1y3k8kx1gbzczfv6lrbm3j85q1j8ah6np90 \
ezcd8f9cbxx8p0vfhz19p5ukh61vbbqykl7o12fvhba01l9rv9051d70p6isi5nr8mrb3q0aqrai3vt13m0yhsnhr2dhmdzha33o400e4n 26 \
e27r900xesxzmelq56gxhynwwpykc36qud14v70pj73p9buwe16vmzdzgk5jhcx7fuog538f535i8vuhgzdonsvuyvgp5wd9xegs1m5atc 0 27 \
-57ovmj6zwe8j23ub19cggjlzrwx6si9lr7g7p1d8u54098h7f6lcjn5klbinl0pwg7d55rt0huwtchixdfnfoqa1ntbdg7wajv98bh7ix79s15340 \
8mx59zsrcz5xu3pz8t3fwr29xg4zi7bgg5pcgbaw81lraxcymx39uogve7co6ynabfy0e740eukzsh87vkgi9qestupn398aa4bt4vy5b5av4ajkp 14ix0kl @2b,1 10q6xz76gez5 otmffqkzwv0g \
@1e,1 1114njf5eeomohn68vim8 @11,1 7i3gnnv5mcs9n7yjcuacts4ijmiknpz4yrk @u,1 f6fpw5oah9fqhkfoeeqv7fn8a9v1s20wph7bdgqo @q,1 \
dn2xq5m1mink09b9myvyjz1a93nnifdrw7q8xa8zhf9zbv4x3pvo2zsr2q1uc4s8nsnb9jshxcv93zel2nfyjdefgzkl69nigow @j,1 \
7wllm8ctw3l7lwpmtsw17hg9mz3e4wslcvjdu8heyxzkr2brgnb9md49eu4gc8o63nclgguamwwgqdbiykqb956synmk54fpzmkuzkrz6gz11c @f,1 \
mrjahyoyva7z7079p9vyhp3c0uhokzwtjuixkg4bk47o7ynas1dza51d6y8aq53p1afs2dirzkdgtt0vli835lnwffvzqlgbpw4tktpwidhe3ekh6ff28 \
2qtgi96p8uzw3fz854p5f0a4n63h8l8h3x4fpz1ybbrynpp6ygyzun23v6pieunlwmabqkaymg6cu6yg7d2j4avd5ujgm0nxeikora43i3vggj9j1fq2nuub \
6k810am7yklbehle87m87so2hav6y7einf12o2785eo6snry1tdni9kgqtahzxuxufoc3zg5nq4oepnkelm0xah399evsrvsjiq61n024pdqj4p2t97vfk9uzsao @ae,6 -4lsja7 0 -4q67v @2z,1 \
-1hpt @98,3 @ae,4 -2x0a0l 0 8zwrp @35,1 3g6881 @6,1 @ae,a t4ak1 @3n,1 @ae,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 \
5sq2xubv5f51rm45l abvq6efmx4v3oezr4 2f5r04ljl3waxp103 @4,1 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg aushr5 @e,1 @a4,4 kx m8 @4,2 1h 2s @4,2 @c,2 31 0 1j 2 \
p1bqt9 @ae,5 32jnb @ae,2 32qryb 0 @ae,7 ht3wr @i,2 i0lt 7fx28 1 n4ld @jy,2 tg4qh @9,2 7ff05 @kj,2 tpo2j @6,1 7 7uusx @ae,2 2jntzz @c,2 mx4jd @c,1 @ae,e \
gjdgxn @jp,5 3b2ozj 1 gjdgwf @9,2 4 @6,2 @kp,4 @9,2 @7e,b 11 @7t,7 @at,2 b @9,2 44ud3m @8b,2 61 @9,2 d @i,3 @8k,6 @o,3 @8n,a t @mg,6 5 0 1 75gr0d 0 1 \
9dwpwq 0 1 7 0 @jy,4 @m7,b 883obp @3e,1 -vc50x @3m,1 45x9ih @3l,1 1pr7n9 0 y2bz evu4g 2r217 @9h,1 -1pjnz @a,1 o 9 @c,1 1yw52li i -6ns59ccr 9q35xpq8 r \
cooox8bkifz 10mzpn4np6g0 19 m7c1v21e6ypg7jonv6h2jqmm9xebxrt7 29bicfcp6tcng8qsmrbbezimhdmpi7tczk j b3s9fgq1zdfaor 3bmjmz0blumvnk s 4wopfxodyoozzlwrz \
1e2tegv42o6o3b2gg 1a -bx76wf820y9qwz3fu3se8e3ei1rggsg3po1fq8r rsc8z5u1ca93n5pwtriirn412l4899xzfc54vsw t 170d7z735p2plxe5mvskrzw9 a3fs5csuyndrqxxs1z3q739n \
12 -25mydawe99uk19y5pxn28 611lc4hcwshky0ckphhlj 1b jysqt30u3afj4pgezw79hy90jvk6ca41g9ebnxexorj6k9 1eeyx967cbcwrfaz67y8hh8ttmhd0zxpl39yej8wnlvnezg 1k \
-2a4hunrsd6mmmf8pvnif4 @6,1 13 -88rvks9x0cbu53y6g781shlbiibo44ynk3y8 fcqjq49sbmw3klnok1xuf9scmlzykedrrrm1 1c \
2l2jdqfq3k4em6hdia1de7he041t7t5us7w33w66ov5qnxl0nty0oiu2jo 3u0jyt73io3sqp48phrogyvttdy23qh8lszqv1ben5b2qlyxudtnrhkcwp 1l \
4p1987ekr1kr97j6n0l1jshqhycw9fwwlc0 16ino5v7ptgbcntii5or9hd9a1ox4c6lir1p 23 -buu4ea55yypcdg73jryrjto0r8dxrwm7fev4 @9,1 1d \
29mqjlbg5c16bj6umpgs6gqvclv4e2setfxx88a4rnldnck9emae0b3qye0l241i43 a7mkni3hdhu98qdfnrikxjk9du4f3m0kyhliplm6qa17w9njv0c3r1csukg6pk1t7t 1m \
-50twc7mjd82s7y5svjfkj3p9qltsst5nz3hf5wwzk of9a56ql589asehrwym4vxm6dzttnfcturoewgcpp 24 -7l4sxrw9k8azwv7ww5ezat6d1j35s3ab5xcf1l69s 0 1n \
5itt4qqwplldzdmh7a0025hm36s4tm358cjawsow0dhw5u4qkfke6uzonvlcu483wd559ybdhjxep8kw720i1g8ca8lb5zdb2juo \
ftnl408jcir8v8i1x6tnz0bkhzydd533qtpwv71ettryzpciob8xxv1hjsk3gjy95v4xj25qll1299wywqe748orvh5m9ohr4w05 1w \
-an9zp95fvk0j7tsugubeovq7h39y2qxfwmtzzkvfe7c646wvgidtl0mnngz3qix4b9myaekbprepd8ppe315x6f70rza2k7l7a4g 0 25 \
-fqsq058723k4kf0nw8ue569j3t2n5slg4ssn49p18j7sgcms8kzlo8qs16hrox8k415n6ocscn1go4gcxgztp3yz1bulp21a8 0 1x \
-51d4mdi4oeb66gqjkkij003n6wdmj5bp81sjn2458nepal2ml99fdgrp646g66kdwoql2b2eih6qw2t07rkyf29nkio0qkhw9hivklpu6ly \
5q2yvyceioi4znl560giqlw2e17dgzgqoy5ois8qtnejco0wci4jbp1kr1i6hgf06248bgnojhof2dqwnw3pb6iotny2pe6vrj6peym9euf 26 \
5afgd9312nhilusif0sucyy4fcjotplgolmu86pxfem5onohxzlapruv88aji79qbco808ly6m29v75nxwhkcan8fpp2dg1aclf5gnsdngg 0 27 \
-389xz53gw75rlnexnl0xyixkkj33qjorskbn4h4vz6e7l360x6hc6psw174wgkwnmeysxkk3l1rbv6mb0lezupe3yytt7vk5g42t018yfr1le92jgg \
5g0l80qrvurfukuy3yvugeiv5rb3a2tg77mlu08lpy936b0sr39htxd7koewv2i6pjwplsfhcpprgm877yqk5ohieta1pbs0eeej0vsihrim982tk3 zg2jar @2b,1 2owav7h6is1z \
1t4vhl4a4rgg0 @18,1 xx8fr4u2mchl2wugi97gg @y,1 5x23g41mmjbuqivcszni3b2qlwpabb58i3i0w @u,1 71x9lo81mu4fji37mpprxetc3ypyymdiiy4jjt241s @q,1 \
5z90ao3vwmybot5puctn46ydo4uaktlofi2qc14vvlndmzsjx7e7tcon5pj6zekv0nbzel674hnnee17hqmeengbjdqnk8521rs3k @j,1 \
3076bnx4n9dvh2mlxl3ne7252qdjy7ozuvzrbakc53vw93mqtt32b8adew5r4m2n72pvlladqwrw1favm2w7ckxbo23mxaikwik43wlffqgm9j4 \
1tc72o8xam95a6ybdbmm5guadx3p3cxteejja02v8nf123o9l135xz4eiw4yycu28imwj9h5s8kl5jeqenkupw5u4xrckfxc4ssucali5x67f2oxup \
4tyve8oziq302xfvyct3ev2u7amhoewbl2emst3btz9jsh8pjawwjbdl8g40ow6mt21gkiacev9i1n8hdw8vdoodhzzz5j1b2ktmwj16crxzswgal685j4 \
1fx27dzbdq548y0dut0b6ho6zhkxrxkvkgvc5myugj2ekolvwnvuotlakavtcw2tnbmf3p7y0lfl16umj0reitc7dimfbbca2dknc6uzrfsdn247n1qzdqeqf5 \
3g3pz5h8a78k42u9m2kvhvd1d13866l9v4hqbgiujoc13n4kz3vyquhfx9ivn1pq74s9f400nut277943oldbis7qle2j5wrzwdyfntinfgvjdmrfphcdcopb8nls0 kx m8 0 1 -cc8hh bwo3k \
-2fmbep @2r,1 -1hui8j @q,1 @4,1 @s9,3 0 1 -7xbx0n @a,1 -1jocmj 0 bsq2l @c,1 2f22d bwo3k @9f,2 @9b,2 0 1 @4,2 @9j,2 @9h,e 9zma840amih9lv3l7 \
89i6jiqwqiahcbzsw @9h,4 @97,4 @9h,4 11 28 @a,4 1b 2s 1z 2 2g0iy7 @jm,4 4 t6xn evu4g 2 6rlxbn @9q,4 @9h,4 optd @9b,2 6vm0n @98,2 57ovl @f,2 eyxvj 0 1 \
9x2en @u,2 4yj6f @c,1 b 7sz6v @ka,2 3whw3 tro8w @9e,c 8 @7n,7 @gp,5 @8b,3 71 @9,2 5ighi1 @8k,2 3 @hd,2 @92,6 @h7,h 10 @8n,6 @ah,4 0 1 4 0 1 8 0 1 u 0 1 \
92c0xm 0 1 7h1fwz 0 1 x 0 1 b 0 1 6 @o,5 @vf,h @3,9 i @bn,9 2 @36,2 h @6,2 gjdgut @f,2 b @2u,2 7 @my,m 90ggr9 @58,1 -1x1ruh 0 -1o7azl @56,1 1f27c5 @6,1 \
o2bph 0 ht7lp 0 -4yi2f 0 k 9 @c,1 b6i8nv i -5uqddddd dsx6p0hs r pu9tgyccw 16jswu5l3p j cd7obrcp 5nb42h69s s -9flwgyknhzx1 2xwwqs6mcqubk t \
7gxzvb9vopefwdrv5yb7 b6pagvy8wtb3grd2qrqw 12 -nyvqwoch8u9y8e8 4aloqn1u0dyu0ve5 1k -reicmhztiwcnabk 0 13 -pr8gpire7f5xgh18i2uoqihjzknhz7y8 \
s6i11vd8soknqsd1gl5gjysb8uiunw6lv 1l mnzqvu6lx9tujrirgeuc20pgfu4fiehvk 2cji35m3qe1pz8d34drgdnwcxqjkjzojtl 23 -a71wv82591pnwxjvm1gtxsja2elcizda8 @6,1 1d \
-4asc52sk01tcymwscek1quqwr4m7mjgglqc6xk j7n3eq90w61b7t24fnjs1v87j2hwhsnwet9by9 1m -huc2c2ztr1qw0d7uhe0tz0efs0w5usl6ldczk \
6ejp4wr0aq0fqloph7ulcmeqictytxjysxr3zf 24 -2yfuqr2iwwqlou8xxu98n8d0hrh2vb42s7j0g 0 1n -860fvkf0zr8g4idid8jjf9cmc9zk1vuli550svhatc \
a8na74wkxtfx4b6lk81os23q0l96xdvcgb3t7yzgr3h 1w -7zm9yu5xf068b09s0d67zw2zpxfm88h3xcsd56a41tr khake9t5vmvu8md74g3dk47g16idurqowm7mfxyxi6y 25 \
-80k52xfa8vk7xh6uct8w1hlv0ee9rtswsk9moj8sld3 0 1x -q349f10uxpeoblfvcowy343peqgxf609jbb92rj1ply2oytnpi4r0 \
rweukzhvvksdg3cb80kny63w7m51xot0bdks1eewiozn8k29g2ljd 26 8hmymn3g976l8mr8l84kixjdoyx69j78y5idt51pq36doghlyz9c \
819qy9namcbmlc702b3xoj1eqylm5o4wchqfk9wsy6md10vr77y5 27 -2s1b57d4g6asqx9di1taw7vxqidqr7ctodddiapol5dkmibvqdarkgwqb5k4x \
4n0lz8jp6fakvgq5ekvc28ozglzgg9c4rxrj7ozot1mnu0k22kzjb83488hzh @1m,1 @1x,1 201pl1d bk1mp2umc4g @18,1 gh0a2x2acxtaicxs @11,1 \
kegifphropn2ma7uxm205l31dlz70y4tfk @x,1 6h0zsm3l0tnz7z60r8nmd5uhed5cfim3lvmzz7k @q,1 4ev8r1xwmx98hv3zofhp1iruxwt5rzgzhtmrucfvccg0 @g,1 \
memqy7iq7jbxashia43lcmgqij875lh44dxpbdzpqvsb4ozz8yp6o @f,1 bry3z06vxvkpfks0p2v4wvrtve8p6eem7h89o2hoyjyegxftuwoaxei39xejzjs3k \
fij9tpwm32xv5u710a0ccu5amibzjb2o4fwcogtra9dcjvdw5nn2iw93me9q02qrhzgh z8wzujf7mfu2suocovnxl9bak6ajw2ae0gu3brlgjc7ow6nprpy56ndapkrhxufbw81tophc @ah,6 \
1jocmj @2n,1 -14r0t ntc74 @4,1 @s,1 @ah,4 -80x3bn @a,1 7bxqb tro8w sqhmn @a,1 3dfp3p @6,1 @ah,a 2kgivp @e,1 @ah,1 0 -7jy10h @g,1 -18tjpqy6x 2cp5i2aah \
1zv8jkgm8 0 866xp7zh0jkwaz 9q6upso4wv91fk oikt3nyf1mqowx 1cmy9kzcokc975s 24u0nmmzmepnlx 1k13h35av6fugw l3tx8ubk7r1uyz worqsvxw26bl7w x770z ntc74 @ah,8 \
@jy,6 17 28 1u 2 plhe0z @jy,5 e0j0f @14,1 2 gxbxd ilsnk @ah,7 14k4x @ah,2 hzp9 @jy,2 7ddz bwo3k 1 gj0d 9awbs 1 7djnp @aq,2 ti6tv @jy,2 f7y91 0 4 2loey9 0 \
1 bpibl @xa,1 @ak,c 5 @jy,3 @9,3 @148,6 gjdgv9 0 1 1b 0 @sx,4 @8t,n x @8n,9 @su,3 9 @6,2 44ud7q @8t,2 3 @vu,2 3 @9,2 @vo,q @3,3 q @mp,6 7 0 1 65ex0i 0 1 \
adyjw6 @2x,5 @2o,n 1068pkh @4k,1 -2gl4j ntc74 58lnul @4,1 1pk2hn 0 7w7v7 @r3,1 5tpgx 0 -35rtz @8,1 o 9 @c,1 25ju91g i -1paapw1st 2nqpshs74 r 8rzrgw1szk \
mjm6dnr0s5 19 anzbg5z98hs5bx4wc2ezro0ifeoxyngf3 18h8cnnaqct7hi0spyw50ra7nslijz0eznk j dgsar3u2f3t6eh 3t4doopjki9nls s 11xn3hottm2x193l abysdhwjhq206sm 1a \
-p9gbwt83ex1i0wcbludew3ebyb7laksupbn8cpv 1rpa4db1bjag05dx9o7s0e71vfmhd6pbj0bk14ow t 2wihs4a9smsmn4gup36gtofw ncg0oru2yk8wos7l1li1v5tb 12 \
-55mj3h0ccwr9rdy0rf1fk dxwspxzf8n8jund3p1tfv 1b 2jyoldplc06qj8wh5qu4oxxcb0419z849xf5syrc3i5zi2v 6h669ce8wmi8uekaed6ciukuly8ipbur3a2td3auf5ubmxk 1k \
-580biw7wnqbzm40bqsxs0 @6,1 13 -2i6kib2oz5elii5xhx817qgjur98qqwgwd8g 4exnlvn0ew4xm5i0fjmvl0ageqtfogo3x4mx 1c \
qo0qj9r34oc00t9ad93g61ok4j6jg4cs8x2re24r4b6v4kggtz06vyj6d 13onxv14ujgi1ju5e5yqcbtlg56fqzwukjmm1mfnjr6zzm2sln0azxw22x 1l \
666gw02pjzh5qn4t679ww3xgdar5dovhatc 1gz7vajo4ypn7du056jmj03hgwxt85k1b1jn 23 -14jq65ql05t6trgywm5it21vodk8ddcq9tz4 0 1d \
5o0qbgq72n4fw3j2ypo6nsazmm46jqtc41y0kxpuyr8ih5eqxm38s9fxcmlj78uuwv nwqc5cxc5un7vaz6rkaq1jrck23jt83hafdhh1b563yvbw4pyv1gur957hgaxtwcow 1m \
-6lpuigszcguf1fpzjkrps5a3s3f4ih3yo1mkhz40 w5z368r11rnkn1b996f6z5yi001hqjv01lwj87bd 24 -a88ens60rclq7rj6mbgdasx9r1579ly6yp1qgbeo 0 1n \
1m555yfwdkwtvvtzxiylbhmsvcf8kg18inzw9ty7f0l9tmq6b190ns69h7ac5x7iokg9djo596xi8i0i5j2y8u4k55xv37bv4lc \
4mvau757k6vx622ibyzccbf8to5d5hrbs7wwqr0tw0b7fk6511duskl1gevw72ki6bpnfvyvavh31jphvm74xrvx4wq8zgmmmv1 1w \
-rzbky2nxu9jvg3g1z8lms0vm4y3or2jds9ac06ily4pholmzojnn4n2j5sf93y6y7o9slahsrwjcrk3ib020g0n8u46e98lgav4 \
15ptpjsaw1pzaiimkzqu32ut7f1cadfty1z86or7h02suw1j99cgp559d3pz1rn4jkxeuyzptpv9rdxdgwjs8fyza86k8v5nnpr9 25 \
-19mfyvxxqrli04o4ahoawajkpzpunnrn6a3yzea81j4d7rpthbrne7nisistc0khrq406kdc23s4bc206d485og4n033ir4zk 0 1x \
-wc7x15hg4fs6whtq40zd9smpkgyvr8aq1l5tp1585iuwbe14dpdpbjn9l0618sq5xuutr8qtt9gop0yhsctjz7xd3vux4xzmwtrtmr3l6p \
10mcz1wlqxbwchd9zw26mn6rcu9526s5gxaigvwhc2ynu576i2gugy60rrmh3sq8gq6q1jjycdugjhjjwhpjjoetpt6rodw3kqutvwv706g 26 \
4a8f90ajvgewwr5nxylyfnqdatl4f8023p6ufi5jqk109p35m1lxbuo47qxr9pxmz97fpur9utz8akyjpvz65l7xurir9h7290628jo7pc \
4ksmdqkpv5zjk65qzi9ttwcf3s54ruiom5tb3zk60dbz9neb9b3t49r3gyb4z3a239u96xzsjqb2foxzk7oxyjupq5cgjqig3cuqhlwdit 27 \
-2c6twwzjhgc59hjw1v75tlx6ozcvlrgyoynpzszrr2x0eje8gxq53eslwicv40r83dpbvt2di23vs02iguy45qk83mfeiol5jrryhkxqftcbqodfk \
3wzx2gt3jdcy3ifrq2zkb61qo9d3mx6dlcj1sbpdu9656trmwgxmyiqkd7kbsridkpc4plb6bwxr4kw651k81jnoilx7t079xkg7rhv8brjjchufn jdyk9d @7q,1 332gufp0ddcv 1z93v9u6agxkw \
@18,1 25rois57e104vb7zocqvwg @17,1 1pl4c3zjwm52aydttmj9l4coucrvetxbtd7gg @u,1 94k7riz1btfdpbanbf52blyhzqghme0pbdfb9rj9c @n,1 \
fqyqy9arasj9u4cdgxh9yboxcvrqwnqjt33zpo60vqz72rjpo5hkflhrvy5swzzw71gt7o341mohqejuxmryonqpth8qphy5awhs @g,1 \
278jh81dd26ghy218ul984spdwosznou7nwnd4j8rqg4g4c4igao68ofqjcvk9vlefnon6xgel2pagxf8spail8s7pkl883ihujgp2trvtpizk @f,1 \
aflzelqhk7k5oea44jan6ks17rkf4asu27sfmqk0qf07y5ftnrbe8r6pysq0dmz6osvsa9l6pnm7smd8townkeijws8qoxumgwqpnbq8k3vswwfohl340 \
cigbzi2hyyzzcivuntfjll079a6bv7gcfyx3619vbgcsfph8y2endc75j9p4rem8adtn31kssp5vdalj0fqt4heeyq4a9q3z9jvj89rm3jm3n2vi027b59cd \
tr8g6hommqi41jkg0u5v8j5m9onulaps5g7ej1yh17g1r6de6ifo1i8o586e4nlfd307baqzog1jn7uvhghww8v5o42cjn0otbpphty1ae82zb83kns5rbzuun0g @ae,6 -7bxqb tro8w -1ctpf7 \
@2t,1 @4,1 @i5,1 @ae,6 @kv,2 87jrl @c,1 1kxu4x @ae,b pqpgf @kv,3 @ae,2 @kv,8 9vcjyqt6b6n5316ob @kv,3 leg977 @bk,3 @ue,6 @14q,6 17 28 1q 2 7eqazp @9k,2 \
@ae,3 6giyr @4v,1 2 rocs7 tro8w @ae,7 k2egb @aw,2 zz7f1 0 1 20ho5 @1em,2 f4k2r @ks,2 g4x81 0 1 82ggr @x,1 7 37owx @c,1 4 2osa85 @l,2 c34ev @ae,d 6 @jm,6 \
4 0 @1ed,4 gjdguy 0 1 1k 0 1 a @7q,p w @15z,c 48p5mt @c,2 43k3r5",
  "@a2,2 4 @c,3 @m7,3 @ab,m r @cz,6 1 @wr,2 67618d @9,2 ac7fol 0 @cw,4 @uu,e @3,3 15razeb @42,1 -gkb8l @4a,1 y2dtd @49,1 1niee7 @6,1 1708z7 0 ujs65 0 \
-258b5 @ux,3 33hmb 1m6nww i -3r7u2lf9 5hjiirr4 r hcqlsklfaj 1gxazv1ohkw 19 27dre5x0dmzyyye6q3pkj9m2yluiqjl79 a733yzknprgqli8x6hzlbcflgl15m3p1q8 j \
hki52edfovbj 562slby1s7rk s r4y35be8lffoveb 6x9nf3uf9stlni8 1a -3v85295962yepox8adi68vzafk6z7pdjcd7c33 9ls5xp869sq7oc4kgy0ilnp3gpq6tck7nsfgn4 t \
11pcepoz3xy9q7hc6wcclh 78c0drkkmzhhwd0z7fof9c 12 -58ocp7jwzklk4kniyps bt449j3pndk6olype9f 1b 367znm13no5rre2w8lk4hwjti5l531st7d9t4ur6atbpp \
7bbq45ii5tf1y109novp2yww6wjyehjrwbupzw5y4x15s 1k -4du7zfsimfkketo0on4 @6,1 13 -hydboxsmrb7k2r0dxaipdv47nfs4wto8w zxnnslx52lwl16dcr4q5cgdwa28aiotnz 1c \
t5sfgkcqm9cam7qhi80719ug332z8oa7w8fwl2e2ybhckuh3rfg8lno 18v3ed0d374z0u5mqp232xjv6t42a3n2iyi52ug5oa7nr5yw6yhewn6j 1l 3uhdz7xqddcc2k0x0xzw6utpyfru92sxs \
@6,1 23 -qzqt6rjg4ckl7uzdpotelaze6r4quai2o 0 1d 56xggxbreexqg92o7d2akdj0lwdwb0e71byk63j4vxji21jf0dltqne9mu8v5aj11 \
mi0jnzk8cu1nj8k4u5ysckn66b2sopv5sqp2mpb3qekd7xcl88bv6aevrjvs6a4tc 1m -2ldqxaq10wreux25ncgp7rcso87faoqts07yby8 c3wb9m1y95heidqppwefxctzwa8d3owo8ox0b6f 24 \
-3jnfith5wjkai96l5mkzd0ndqmtxdublw9mkr28 0 1n 13hwsolwpavva38v1v559uv4zxc1t8axvpi3olx5vyri48509svy1smrf76nmxym2ssbweol6w5w4yuiv7pcqwrx30wuo3mk1s \
3aovsxqawl8up5aznz6dpouhmasusb1tc1ulqs2xxchkfjynxx915vwbfrnawyajran6frb53ua3q7vdskoz134yssh0g1gojz 1w \
-262zdxm9nw9zh3dl6q4sflgz8elkwnsxua2fjbgsargga3wzxd8puhdi7d4hcirim9zib4gt63sbcnfcujev31vkoncdehjpc0 0 25 \
-3jnpdbrlrnjpxh4rxnjo6mqjayb6okw8tzhrenqv95o1pfxdom61d0umnfw9caxn39gy2k1ccz8l8uifp51km9oy5zu19fk 0 1x \
-19r1urlbzr21hy3g284fe3yy1unt1yetng4w56v03o9oejti1kbzcrhhvcnwkzf3wf5sbu3r2lngm1lj4hnw8cvhwmxn6vrkwhlu8xgz1n \
1f0fojyvtjm1losysmjbm21cfar2q2zymxb4wtfndflj4m8phedwn8fud5vjj8srzhipisqb1zs9wz9y18asa2amos3fj56gqa33etd659 26 \
1cib0z8bevd7zb7p8evyunu4c0hcqcqock5xzivzkznb1s8l48ls19v589ea6pb399dvw8l6ehu1n0dqc3pgwc6jdxaz5fi4dqk3e3zhts 0 27 \
-ewd9dgzaht6ecz2bxunivcydihdhbodayhvpgw4u0bs8oloizt7rnoq9q51r4yxkj1fj267sgp6pidgoybdwolew30cemhajjzuv3rc5c9iwc5q8 \
ohyx9i0s70mujrj1vziwd9s01nm2qkgj7frhl0anrv8vjzha1zlc37005586bsnjh790vhb68a6804umdmupz7opvg6sycmmtdz0q33heu2r55vv 1402xv evu4g 2bqggsrx7ap 1hgju1jijxts \
@18,1 20jz5y4emz7g5g66apz4 @11,1 c7j556l4jnv196web5e7u338mith4s0q2o @u,1 37k32vg9i4y4oa8gu560g4twelowa37rbpv8k83k @q,1 \
16onbiih1mneui400qxmvmiv92uwpo4irsuajkhgeeeu4gw2x04u1f7otkj0vc5fmxci0xp7x7ch8zb3b50gwn212hbggsvx3pc @j,1 \
p1rd55ulz9gb1uaiq5d6ru81vg4ia0ulc2t1aqccofd8xm3svs9ixpje0otey616bnjrchwfw3btnz64ioooc7mm14osw3nmle38gr1kagyrk @f,1 \
1sle9dxadapw88vntex11r7cd63b59i64k45ddb4vdwlfzss8gxyx2dzh5y83odbcf9owwncy3866e2g3qt6piqbfkvsx9vnup2iu0bb3nf7l4l55zpc0 \
6jamcwy2lhy6tdmpmz5dg1s3e8ykrvnlgoeoko46npkxkcetogdwy8dhbcbrulfqss7d3e6bt0m5oj6m9zm1y2fpaqbrif0dvmg564zi1ii7f5geqfazlq7n \
fiedwhgq98bma6exhauosjd49z641q1eyfr12grwpvce2tp17vgefrgx0vwh1yeuf406qvkmnau21en2t9exj7hu4lh2v3ujwetc5w2bkk6pszzq15ltze4b6lmo @14e,6 -1xd2xf @2r,1 -2txe1 \
@31,1 @4,1 @6,1 @14e,4 -f4wu5v @14e,3 15lqiv 0 1gplx 7fx28 @14e,a @a2,e 1ww4ficrbqohg49w1 1ni1b3qzci23gv75s @a2,4 @14e,8 2j @8,3 @c,2 11 28 1d 2 rie2p \
@9e,2 @a2,3 xeja3 @1oo,2 68za43 0 @a2,7 j3pv @ab,2 dxngr @9w,2 526i7 @9n,2 ehhir 0 1 sm29 ntc74 1 3z2dj @1oo,2 1302b1 @f,2 25z2y1 @1ep,d b @7w,6 5 0 1 \
2r88st @8e,2 4d @c,3 @8k,3 @8h,7 17 @1e4,c h @c,2 89oqg0 @9,2 c @88,5 @1oi,3 @jg,d @142,8 gjdgw2 0 1 18 @bn,8 @r,5 45opv 9awbs -1tfhhr @31,1 -3nehi1 0 \
6d7bb @d4,1 4plwv @3d,1 8qekn @3c,1 -5zvn ilsnk k 9 @c,1 j4856c i -1tva768v 4pxke0ao r 1wd3596ysojd 2xe01fmw2pz4 j 1w7qabvzt rach4aj0g s -621x8j5i91vxx \
1erp69doobd88w t u4ms8cx2pjfa6zudmnhf 1bsvgbc79ahruxp1omtkg 12 -27cwgnhom0p8w3y8 cugqsn1qc7vy651v 1k -2lvy07sp3ntqxa80 0 13 \
-kgbt7xu10xyxj996n2y2tivuszlc3y8 etesxd1x9qjtym0ourjhv8q8a2rze8jd 1l 3t5h6nqxmz2qji85qf877hakr8q756o0 0 23 -5grksw59gf5pljxbzr84muu3ux935beo 0 1d \
-4d925oi3m9rptrzspez31go52esukdrdx9lzw jjpsrskpxlkrkdp55c8qplzb1mh0dgswu8ifl 1m -kakbhy90onocbh43x9885mim3mq0wcl4nklc \
6ikll9iwn76x6skdps2wwjbrojho4hlmy2u57 24 -4rtb36aq629uwktgezldlikqc7xa0f2ae1a8 0 1n -4m57yk5zq2hddg2n7wyjaugzfw02t1vh2aeal8g0 \
57bnjbn8bokhveaet8lzccl2ogwgu4olq9w9cp9jd 1w -7v5uv3ieu8amyqj87ik4ttt46puzvwfhdf5kj5vj6r k8hbj5acdfjpi3khlphhg0xyf5q9h67oi6hgde93ak 25 \
-157ea2xtbkrg7hiazcklcodr0wux3nzud7lwc8w1tr 2w2h2qgwmhndxfxs88s7muzphle1cqlo2lhx721ar8 1x -4bef3oetwqtm5drr5izoh67qisw5c29tjgklngvnvp4ot0ffc98 \
4jg5unh8fwd6locfkoztfcu0iaq7jsdmg5kqlzeacdy3f8x80gl 26 1loiqmhc5pf95y7yhxnhhwe3nwghecfnmmq5wjwp30aox8xpd6o \
1ihdy7tqtase78456wbxt4a063kqilgjhduwvbsrg4nd52z2o5j 27 -g14st9a7usojyda3oxg9swol6vjbem32izzuevf52rjigazpc4hxycka1a9 \
qvga6727zvzdkxkezb78l4o5e7byf2hq4uzuwqz8569dzislx58yl8r3yit 4s21al @1t,1 32ii4j6n hkc08ltcgbuo @18,1 1jppeivwnpyf2oxz4 @14,1 \
3l4o7ngs0h0zg1tjfzdijvim17fja9mgw @x,1 6t1n9ex3dgq1oylkmuv464ns3qi1z0wsm875z4 10f9kr9im9rzh3s0voo9veg3irab9uws83x9tgwurj \
g5wqhxaz8dvholhp6329zyjpgs2h7wn2nysdynsuio @j,1 d6edfs00d7fh2kykc63bhf1yys2l2y545xjg1tgubat4l8omlvcw @f,1 \
1v2mlkzgh155ju4dl278brsd0zxtutdr44d11ar69n8qdou7ovzvuswyd30qwtmo 18u4z36iexm8rf9o3ri3dc8bc6nd2uj54iz32gvrn9s0wjof69d6pee5cfpwgzvtywx \
2u34hbhrttilc3amg3f0953lrl8nxrzmncac8pkwsy0ug2b8e02z5skxb4ksijo8vijv4sg @ip,4 -gyrj4r @2n,1 yojgp @bo,1 -clbhv @q,1 yojgp @13k,7 2fmbep 0 11cgqz @g,1 \
1ttpkx @g,1 @ip,a @1nf,2 -8gt5hj @k,1 @13k,1 0 @1nf,8 3l6soyscpbjn6i2v7 2k4t164k1d6mnfnr4 @1nf,4 @t3,8 17 @13k,5 31 0 34 1 1 @7z,2 ddaied @13n,4 @9,3 3 \
wbvdp 0 2 e2dcex @8t,4 6 @l,3 @98,3 it0wd @6,2 l2lzh @r,2 28nsv @9k,2 19u6b @8t,2 3y2l9 @5i,1 1 fsagz @c,1 7 4yfz5 @1d4,2 ip7a7 @f,2 1as9fz @1xn,d 4 1 \
gjdgxr 1 1 5ighn9 1 7 @6,2 p 0 1 353xtm @9,2 35sqe 7clzj 1 4 1u5hvr 1 d @f,2 7 @7q,5 4 0 @u,4 2 @f,2 @12k,q @3,i i 1 gjdgxt @9,4 @1zz,6 1 2d1x9z 1 i @f,2 \
8 1i4hwj 1 gjdgpm @6,2 2k @l,3 19sq85 @r,4 8 @c,2 @2l,6 @b5,4 @16,5 @2o,18 @3,6 c @6f,3 3 0 @4o,4 1 @69,2 44ud3d @q1,2 h1 @f,2 x 0 1 d @i,6 @6f,2 3 @u,5 \
1 @7x,3 @1c,6 @7o,3 @2c,y i19pnx @1b,1 -4xwmr @ts,1 2zn535 @4,1 10hjt 9awbs 144yth @1a,1 t4ds5 0 -3di7 ilsnk q 9 @c,1 12o1fqt i -w0cozwgr 1bqkfvrcw r \
7tnnqv726k3 loee6yqufi8 10 2s499 2jctsyhuuj28 19 5i4w8spl1bh7o3i7b2f9kzg6ovbg14r9 h6y3s408yo4d4upre4w6s5k0xazfzkwhs j 3upxd9bewks49n 1bicqhdbtq1fb4 s \
31dj69gl3mi26elast zcvirl7h6srsfi2gw 11 -nbfe37388oh 0 1a -69yic46jrtywzinryf7yygu31e9ihcitleq7kl h3zlt3dyarmewwdixvtgunxkg9p8j0c7eemsu8 t \
81p911jqw3q6w1skq5w9wnvb 1wu6elvm52opopqqh20444tmo 12 -1co2vmljh9lu8hipxnql6uq2z 3toct7r8a5dfdfhgy40889n9c 1b \
a9qevrqe47zaj6uupj4se1696riakuujh3saikm205ut ozgha7qeu1owo5a16w48fk7qa631vjflcyd20n7sckc2 1k -258z6bj7p8e0s3ka0hkw 5s4ap4ob28tb7b8obxf3 13 \
-alicx4y9mnqs19fi4qm5n2pv8wmqfc6g5d4cp j8h1phqqytbkecyb4nda2yv5t1mqpeyzvmcje 1c 115rwr2agoppgccacpk1lez9fd8ec0c6n57ux84nr632uu2bpkhg6i4dmo \
1hm8v1g3kh6xedx9viwlrsdq5td8tv831d2nbmutwoca6d4isithj8uq8t 1l 7ozh7n399hpkd2hb0ksx9bzw49ffrw33hh4w 1x8wkjrvhvqcu8htwv4xep346i5vgxwasd195 23 \
-1hzmwymw70i34g3uaaosqd2exw2etsjq3h8g0 0 1d 8dl9f230qv67fip92jsfevbq013j7yrq2c1w1t9r6i4s1qmjayz3zn6n6sw3yjd5w7nr99s \
ylzlhisjtztfabjda0hnysbt2kqu1dyttax04a985jbf5a89hmrri1saywvsv3u3bpqph13 1m -90ieri5oohrsm6scjvuakwopczqpdpc8p41pejsehppy5p2ots \
18p6t9qm3990dcdoxi2w931ivoamaji76pj249ung7ob3zelzu3 24 -4p3m6nf1ve369lq895f9el602oh0330rz1yebhyxsb8h9mo0zk \
ewe9r8vd3304g4kb60yr10iak3jfii2e8icpfa7tek3pbsvby1 1n \
nu5212l7r4jupqxsdshkg8fdsv95vlkl6u48vgt625xyzolv12tqk7mghor4r4o78s1ysvw25ttwj921m0bai206i4s67v3w52uvb9k1k0e8 \
1vqfgzkjyadh0q40l6frnd4leebfhdvatq0te7x8d024hpyk74bld7w6dfhzi5bscsho8msgtk4b1vdw2tkjaejfxublwlazaaj5nky8h7qdv 1w \
-190awjfjndvv2uppzl6eou9ki57tguv0ylkoht140wmfagvykjkr8uxginy8wn6zdwqsdcdt0270xvq5r6yo8j8wd82cakjtwc7o87ie782yo 0 25 \
-1eq1fpp5vx7vq9ybwq1waub93zik01co426htldwr3qqinyug8v5rtw6931xtlqjbxmfxrwvem50dujg16q986l21nvea8bhpz7p6720w0 0 1x \
-jjeep4e94l6yfk06xcok8t8z5gms4c7s0ku97urkyjruqbrbh8xw9qw6r8699v2y8ezyd3of3a7uq03wfw7v27810ve9ylhxj7gwe7mmb0dzqbvojaxr \
mh9vum0dz9o1gdgp73dlr2m80lsidumxh1gb6mq1irwb2mrwx0ahwknxq0otjkopr0mv2k9xq3o6o5rgzjb4werlw9co4sj9ajgb2e7ymk6kcwo1qeh7 26 \
k4fehlwqfrcmtnyjod7io96kmjqq1fvvqij7hsgo76se1e7fbsoffc6zdbwv4np6f83i77vf68rehtsex1765sfu5viy6h4pvcbvqg9965qigye36500 0 27 \
-ilnl10e2jj2vfvxnvpht412sylmwv0brixk23e4nvvnc78s19ua6cxrt5v7cpiakdzqaqren045zrnddqhpbiwj46dojyh9jzwe87ug5w7zdxrg3g3wn6qfiqa0 \
vq3l6ko9tofa1h1a5wvgzr3f0iw0jh5nuzw14ugh9fgess6drc22r969egu3llrkrr8nkqz313gzo34rhbvoe5zshkm2mp7hy83mc1bzj8zq9tmulyfj601zx51 @24,1 @2d,1 12hdwyy72467 \
hrhsmpgzxpfk @18,1 ubaa7nik4aqothkc7hfk @11,1 pts26qkt95hewu1wpd8eqm076gpm7t0ney0ao @u,1 c8hcq5h86g8amwr2zimv8a2lv2panqyydpjylid9kpbfq59oy68 @q,1 \
ndth8nldkajnjwy2uivryrzr34zrmyl2zvxgozeubtw58d1v17itub3blqlwobbuxbe7fxi525t6l35hp0b2e9jn3846wx81rzke8yfbgeolc @j,1 \
eam1nxmz142qm8evapx8thbmpnrto6ovgy857keqwg0d7c1cdi03783vh8clg2vsgtk2ehzhldl54ix2uiqtub1b6g3jxxi3cdq29tqzgt39q8e3bz0isg00 @f,1 \
2de8srkis1plszqjgzhrdny5jbp8vd2qrpxsac5sxbo94fkf72qygrnt93wsg8wrss8fzc34uoyhvv1x5ca0q027e85zhukf86em8yqexo34b3qcz04kwnjgzeaek0sg \
2rp2j3e8tnbuwo0l21gc0xq1y9cwye9xb4y9hy4p2llsmumso338v4llhkmu78fwng5kka950qcfmk4aj8buyx9ctbxfsvzqj3i2fgtjylionmkvmqwxoq0o5miaw4kwgw7 \
6p14yqya23pqrgspbg92ilx5t1qxmewipkeih8nmv6s6nbmfwt0sneakpn34dhc05vcs6e580wrwkwfjkpmgin6d6tc3wn7h9iu73qp2fc6xlwbrgv3x6wzbpfaoqlgt03d7xts @ee,6 @1hy,2 \
-1eqdo3 @1hy,9 -yojgp @5k,1 @1hy,2 6n7qz 117lb4 @1hy,c @ee,1 0 @ee,2 -dkdafdgcfbl j1ap4j7nbf5 dcr9psor08w 0 891cqh0m0a613kru9 8qtk8kr5pdpni4zcw \
or427f1u0ui3aqbir 17q3t6vrsiwk9iowsg addloj99pxmt9godf @4,1 yrqv2p3163i7rux8 2r0g8to7c3e0d6xa3 @1hy,6 @n3,4 17 28 @21t,7 @65,4 mlxw3 @16w,2 @dw,3 i3w3h \
@17k,2 gp5m5 @17k,8 lcya9 @l,2 12dbu9 0 1 1kbr 2bq2y 1 x59u1 @9,2 mjl apsw 1 ysfkr @17k,2 ajwmd @e2,2 1cuc7h 0 1 9rldd @6a,1 @17k,e @1ql,b c6frdh 0 1 \
q5m95 @n7,2 @vx,t v @mp,3 @1hy,6 d 0 1 5v4msm 0 1 ao8u3g 0 1 i @ab,5 @1hs,q @xc,4 @o,3 8 0 1 gjdgu8 0 1 2l @9,5 @o7,b @3,9 16wnzw3 @4h,1 -1j20vt 0 p4m2d \
@iw,1 cnwkb @ca,1 4gk8d @4g,1 67zs7 @4,1 -22szh @xf,3 2sig9g 19mcob1 i -1lb45kmn 293qj7ls r ednjxpaph7v 1b5ldkcpgnj4 19 8a98cps3i5cun02bucilyo3hkszbg8dxf \
taspoylpt8v43tbg7y2i7ezfozh2p1rf28 j 1ltzzrtu59ggj kj7ehe3vefv4 s ba3l7nnnlel25x47 3esoq7zp3lvwijjk 1a -36qj5r3oq95g9w29sh70v3906d6oth72xb8gld \
8m4d2ve34r7pem5eub7pwb03f84uetwft1m9a8 t mh1kqcdetv1iya355k01y6 4ju4mkuexpajbz8v6t71dzt 12 -50we3l18q4lqolgl81s bqoiux6xn2gnfwxzvn3 1b \
dad19yot5aworhm9k97yo2z7wpujzn4tjqc68xfv66lj tea6iimgr8qi5u3w6slrj53gvortq21pldt7qx1l3ico 1k -1fvk072z25bjolen2tc 3ww6ab2b7otjtazbyjp 13 \
-q4jabqcmkt1py1ptinkh2dmkkzogfaigw 1hbvhx54mxq1wwfrkhjr718o3b61w8t29f 1c 754w4q1rs2nsm0owq2n20wd3xc9pg7l2har5epkm2czz8v3n7b0q3g5 \
anfoxb9iwghdco6huj8ti8vsmodn6b1wpnnwiyqi9eufizo5pm5oull 1l 9fjrd95intx54myd5ogpi3smz5q1qps0 2jf7pktd3biy4z1b9enkwmp5atfiof3jb 23 \
-14pmtrtowsldtad6fnobts7t7ew540ztog @9,1 1d 9zr322x8vah0h9jsyknrpfu5zpzhj108skw5jhd4601puaifewbnrecxgwtirm1b \
167udg3o53cc7sw4klpk2h6zwpcs326ilbeejpdnhwk1xr1e1hmiznuprh5fbbxu0 1m -150ixjkam8ee79a3rj4c2n66db4ws2c2hx169s 5erolfl0pbw8z7ywxw14eacvwnxof1op7fd91r 24 \
-e4qvrlr6xcg98mvusf2g6amzrj7tedc90pdbb4 1cox5cw96bz28szq8h0a3kl7z5zf3rf6auub9fr 1n \
1l7mq1zz3mfp391ezhgtzn58ha1ge0xvuawrrd52tfder35u5ubcc0ldp5aqdnp52lpzutxd7wwgz5urt4rnb5tcp61szroeadc \
4qg6vtckuixyobpyrrc19khcuvq9fiie2z6pwek48xd1t1n1rjgptinyqfp97i1rxdj01aefcqvuqqp40goc9f2hy7mk9plte8p 1w \
-32yf9eaty7v367g1640alye6smvmv22aodd2s5e32v5847a5itufx50da90fp2djutn0ngfte36mrdl8jz29akbo1qqlw3mwao0 0 25 \
-aeasneudyj1k08t03ow6vlxsqjae2muq29y4866qzhb6gg09wtsvl9q879zlfr0tbwfrrkrolx5n7ocywryb1b3fcmntymm8 \
e7ckng1qjktw0z5wba03spg2kn6sajj68xk5p7ocqs35f4x5ame5gjzw7b3rmi5bs4l03v7a28nk883c1e10s97humvot4tg6q3 1x \
-ge6bavcjfb8sn4fv6su85gztvy2nd443j7gqcgymrtxyfsorrf04t5hq6l7hw2h9y5gj7w0dyezs5vse6ac4zy4kwc7uzf4ckn2ysts9hc \
ilqrxv3y4xvwyq884oxlbwp50n3ff54t6fowgvy3dcry8lplyokvx3n3vq95g97h8wy7cwj77obdr529bsvd2fxnd412gfl9cqvlap3p7n 26 \
3dpkeofxbzqiq83vn71lb835q30ddx7652ivr4eajlirimrwcx9yyjo93dvi5ex5ttzvqpmg7azyyeib4xq7fmestovtnrujmeh69jr4sg \
3py5l67zml6dsjn8tql49kxtsxf3310ymvxs3dl7vgye1pxx6xprzf4mdjnfhnfw8ze1gzb1fxnvjtt92cz2m36q9tltahingy6bgjf51j 27 \
-1bnplt4t1z8hfeqkau49x65h0yum4dx2wfws15xoptve5vfp6neobdshqqj3f8g9s8kdkjvjai1v2pb0zuocnmsemtxb154qjht2f2sh5hsi8w6hvk \
27qv0lr65o4p9nj7tyc3m2wmro5tuihnbvg4133298obhkl0qyyfc1mr592do8v0183h10cr6bvnfk4v7h4jx10y0kkr0z3dg9cx07p591h6zrco83 94gxnt @25,1 1a77nl4qpnhp kyhi11nbeghs \
@1e,1 1v2u40p7ffht0jyjml8g @y,1 hadlvmsvbtm55mw7auw9hjog6o8o91ieps g8b1sar23zoqxnwqto3d6v2npzt19523ma3r59 42zvbt9muw779yttkhe8xtbcwt8e7ippsx4vocg @q,1 \
1jczi0jhrseny8b67p4yx9w8pt63ii15bvy2twv4u6vhr9mjpb2txz1pxa2n2bsky7tog00gkncwp1lwlnxv64hlek13qywkoao0 @g,1 \
2ebzrp8x5o6jj95stc8d674210an7kk7ajyn2patsj0jyv9cbe5lsgu62d40g9rh1w44cnu2xwtxbtb45xqfx64owyssycretfsvuc1qbk5hj4 \
qkyc7921w1kf7uelzg17cyvl81xy65vryhdcd10r2w3tuv08znh40jl1r0sk2yc0ep5oc4923yjt6pmehpin0cbc6ux0bp4hf4b02kdr0hqbx482p \
1yo76pqzniuj3arpsaldpq0c301o3189paijzyxlr2s1arinlk4oox74ijfoxuviav56eqw1r51cqlf6pwbdg38ineklorf54ef4r1ro0mrg1mqbrwcxz4 \
1etdrhqfeyyfqzu6t70m6wnwmkvp7cslkr8pe5wproc8ypcq1lu56jrxqt4m4sha3x487c13ppp9fhdpsvtmd7p0f9qdinvjleyify814enmg6ud4p5fppht \
3ejb1bbs1bw8dvf6rl6k2ykloxvpge88fu73tztjpc6574qvqwoha8mulo2dzbt9hodanqqxysf8oo3rtf6v06ejqev87yns9vvzb6ser2qkmllnemq9fuqmacqo @a2,4 -2089tx @2x,1 @21t,1 \
@33,1 -3znh9 @21t,9 -3mtl3j @21t,3 32en57 @21t,d @ae,c 2ig4jagfeyxxdan71 26pe256sfcfevj8u8 @ae,4 @ac,6 kx 0 @1sc,4 18d 0 1b 2s 3o 0 @ae,2 2 6ezkid 0 \
@ae,4 13gwe5 @9,2 5fs4nd @9,4 @op,7 2xh1 4ng5w 1 13wgj @ia,2 b1f yakg 1 f55a9 @f,2 lf31h 0 1 apjfj @1n,1 b 12kp3n 0 1 25568f @2ca,f gjdgxw @9,5 89oqgy 1 \
3 @9,3 44ud8h @7h,4 j @9,2 a @9,2 44ucv3 0 1 19p @9,2 2r 0 1 z 0 @2k6,4 5 @x,3 @6,3 @10,5 @16,3 @k1,4 @i,2 @1x,7 @1u,6 @3,17 2 1 gjdgxu 8 @i,d 89oqgx 1 1 \
5ighna 1 2 @6,2 5 @o,1 1 3 @9,2 5 0 1 5 2r88tn 1 1d @f,2 1nyoza @6,2 6jlap7 @i,2 22 @9,2 1d @6,2 d @6,2 8 0 1 b @9,2 4 @19,3 @o,2 @16,3 @1c,3 @1i,3 @1r,7 \
@26,c @r,2 @36,h 4 1 gjdgxv @9,4 @sp,6 5 0 @136,4 18 0 1 8f 0 1 gjdgk7 0 1 19 0 1 m @i,5 @vd,9 @sp,c @ss,1b 4eo76v @9w,1 -91thx @cx,1 -8nbmt @fs,1 1d3ms9 \
@9w,1 k7shv 0 e0e7r 0 -321c3 @c,1 m 9 @c,1 26wcx0 i -54cmmxsp 90opw8w0 r 3ercl0yq07p 78yv9aqj9c0 10 -r6h1 61h21qy41s0 j vhjhn4tl f6s9a8a68 s -14dz67j1vz \
j6duztqark 11 -445lle91c3 xal2b745ou8 t 1mtagribt55xo9kbslel 2cp7w4rjgq4vp5ct5zig 12 -3x25mfe0qb9eluhdewbz ter8nnk9b2p08cy4ktwk 1k -40buwdbliuhy5kqgw \
lycvhf57uk9tuh575 13 pp0mefj83baycqjxtfsrw1to8xvq1ne 1kziprn4cfptkal6t1fhqoul17abpyf8qx 1l 4r5wklejwcksyc2bf3artcj6rash4abcw \
izu8l7pg58lurj29oh5wwa70effwnh2wz 23 -kerrhzvs359ac25y415uil2xcq6e6smps @6,1 1d -1ukvtop1cma2lf8rvnch33yzjnx196h7hmx21tsigvpc \
7g4l76b0aably926g0dieptiwqs2140fxbvyzybw87vv 1m -nmzjv388dux9bef5n34z2uhldu01nemgf13sh0gvxxu 0 24 27cd2jncbnn9czei3qpz5znw3dajayo57kxcyjo414 0 1n \
-1pk7ajlgstvj3rmeiodis807tctw5xdk1omwvvpi6cxf1feo 1z9xf8qnbyu5wgczv9ixxq1p1r8bwpk0rbgm0otjftkc7jjez 1w -34s8twvhteej4ddx8y58no7f97zla9lh2jx4wx0fl2sfrz4kr \
7x3poyylbvcnltfzh23rqw6s70xbmu8319ug2ra5ra9cu65nw 25 -35za11fbfelau2aorqh98tmgvr59i2yqnci6a02lndze8n379 0 1x \
-1ajxrsw8gglrghx2i3p88z7mv5akzt1yursxmdfvcmo6higov4dry9se1gx 1e6cidlw1d78g9j2xj0q9e3qzbrlm11uuuzmak4qwf5pxopemof5hxscrsq 26 \
qpf7nze9d82iuywbow92wz6q4cihz4dxtlqnfgsdv05fnbnez5gkuushhk p3696sy0olm84rjgrid4p1vhnvst0ixffht5a2dg7kuyucpbc7kqyw6dwd 27 \
-hz145k42wrpcfo8wg18yo8oy882siepjjj612wo736bf5txenwpicr47e603gstnr u2sz08cc1j744dc21it745c7rwf3fusl59g64724b7cw4u6hoz9bn6gfnf7lf34yv 3y0n9 5yc1s 8uvuxj \
1g6z1uy3uo0 @15,1 2e53sjthp1qk7qvhfk @y,1 c9d9agbqmjn7adst7z8ku7qdl3qybdsb28 @x,1 2xpaloevprw4f047of6pknl8xsz64u8syew3xt0bpijuo @q,1 \
usl1jpqun3d025vwy7q1hx8b4b8t2wahfua4az4hcjsyzqs1s @g,1 1vou8uu72hh070k9osz23qslbqpcccya49dqj4bd9eizpzc9nvj1adxfjlkw @f,1 \
248r86vk5r5s8xlbhdrpa2z53817xoht6n62qenceeddwfdkpqu3xfxpf3v0q76waj2vpc pdka5gf6vo74p8h73q4aj1wu8jbpq9ut0w8sa6fvv7jtxaf5jvo5aawiy3clw87esc4crddl \
1l4nse1ko2u2u531i30u42l8tzyjg6ejgsxfxs1ryvfw9it3w7wt15zty6a3gapfmzy568nlzppj4 @q4,4 @2rx,4 -1fp47 @fq,1 36uvef @1xl,5 @1d5,2 1xd2xf @2x,1 6dp3t @39,1 \
85ahhj @6,1 @fo,2 c5i9 0 nvz91 @fw,3 1inwp 0 1vk4y7 @g,1 -20tv9f @g,1 -e8wcjt @a,1 @1xl,8 ducrdk9azfxmtj @4,1 @1xl,2 of05yn @16,3 18d 0 @fq,4 @1xl,4 @a,2 \
17 28 2g 2 b2sgu9 @282,5 6d55p @2hj,2 fuw0rr @fh,4 6 @x3,3 @f,3 g452l @6,2 141dmp 0 1 22glp @xi,2 76c4f @y0,2 vhjo7 @c,2 vhjqj 0 7 eg78j 0 4 2jcv91 0 1 \
2jcetz 0 @14c,e @288,8 @1w0,3 @27z,3 1c0lzm @1m7,2 j6501 @9,2 d @f,2 @1wi,d @x,3 @1wl,j @3,6 q @1ee,c 9 @c,2 t 0 1 5je3f0",
  "@c,2 5gla07 @9,2 11 0 @116,7 5 @aw,5 @x,3 @1f,7 @2su,g @3,c i @ss,9 f 0 1 gjdfrd 0 1 14f 0 1 k 0 @rj,7 @ct,9 @1o,n 39u4nt @by,1 -1p0nff @6g,1 183k37 \
@6l,1 1pc7l7 @4,1 5w0zr @6s,1 jclnd @4,1 -50fx5 0 q 9 2g746e z9q5v3 i -az3jcmx i0nao8w r 444e7m91p9 9nkhe464u8 10 jafrx asvb0ijz2xa8 19 \
3hfxtzp1daikbpm1i6c56bag4guc94tuh dhhqiu82lntdxl3vh3txz2z31hj0ilroxs j 1f1crax072h2il emvrvowvqwdts s gk9bk67qcz3ck6gdf 4cugm7uv78lgyzw8w 11 -75x472qlmg9 \
bj6ikp18h1ku3p4w 1a -5n1exbs7pw53l8kkymu86nbpdbvo0vrqaq7w9m9 dljm96lldxnxkg8hbnpsd1lerbpxnzzvmms67ls t nlz0xrxfqnm2yiezbn0g8p3 7lh3ntdahbn34b6yt7cj0ye8 12 \
-2qzxcogcuudaydahqc1s21c9 9hudkrpm3njuwdzpii6ns6zs 1b 9gehytr1b4knlc63uiqs6g4zg36drg7t772a4f6bj0wkor npkbqrwdaiv5br4uk6summew6l9nmbe2ymhgut9hkmxfkg 1k \
-a1pwhk7ikalze01jso3k pinzazugt4j8g1efyp6p 13 -ma4f3yvmpvutppufiw6kei8tq325gkj1q2lq 1oi1k0ichr67fg4x2vb73chrwjepgjft7mqq1 1c \
qhdwqk2s2r815i8uxf15y7eircui7j4xx69ums5c0mse5znn1g5d8qreg0 139zw9t127rlku7fvkzqdpqoyz8tgqc8rhd9je4o2g3dt0do5a3q8k93hdt 1l \
wzr7z6ipbqbkl7pbsn6v464m8gs3f276i2o c3lwswgwcmuaafdtdgn0o3jzb2xw3vyn4jqt 23 -3hsy5cjma86jma3x2emzilvvcd6w5tab37aio 4dawufq3ok8xprjzlv0b8pa7r028lejicn4oh \
1d 9phg04rd7fqotemq6yiuyszrdmxvknry9v1c6c6qxk8yd9s7zllzl6az0d6c2f8xhka61v 1xzx7ff15em5jdwchlbidlkic22xeip3bfrv2vm9up1gikqt7tu5gh7ft4j8f61k3os5m6v 1m \
-bj278a2du1ufsfnpeeesv4kva07imtyu88pge72wu9tdn1dk 1k2elvdcmpuriaj523gwlna60ja4ldnlnvv3xw3i3330kydtn 24 -f0ilzi92gvde7hace2zjjbve5e680myr51efj35to8ovyyv4 0 \
1n 915bmc3iyu3bkmjqld6xb7kjp5kstd8lsrzutdizkms9l1ua7j231fhybyfus9l2b39wfhcrbx6fgupd3tkj5w2kstnccd9u1k9y74tavytc \
p2ig8980kywi1iy9x4qczanqdznlfxu8rzlckjn0q1wufjrrxca7ol292fy1446r4dzh6aqmhi6ae6zihh0z7rydv0a82tinx0zg46und385 1w \
-h7dz0db16iopezf144c39lxp6bk45gqrxbw2cfrnt0e0yftdy633znjm9d7hlt4ut81i8ritqy6awyr5h43t72efdsti41g1ebcq1aokeadc 0 25 \
-qi0afa30rm7lhpwtimvujvo2lynr87i5yyov0vg6fu1kdtst1oamyh9qgicau8mz8hh57e87zhq0ulhpa8gfocy51lrl9slq8bghybwn4 0 1x \
-2bjgqkn231ee39ilr7z591f2qrw1w4vcxnpk70lg8wt086d1nlvkykxre7x6diewp46gm0j40lj4fe4do4ujngxglpvdas1fpmhzz4xpbjosimokwi7f \
2o79rt8um9g0alquqfcypfi1618l9g362968u12x9yylr4mnvq0sqxcaijimnakt5d357vq0zlmps8ylv5uwj7us8zez436vjkhjm2910dtlgeovqzfb 26 \
2gx2gmnqhptcoarhalc4nt6jo0vwwyo76yw2otvcvhsb7h4t6iviuep7qtgrt4338wvyyfshw5s7aod4antvqea91grex3rhjapc43du5l8eyp7g3qo0 0 27 \
-4bq2ur18e4uy7z2ypzlyz8kbqrqdg9xtjtva3waabfz51yhlfj2y87n91sh3q2be8v65m1ks0oeptpxomnodfh8p83fwmj2zkvx7c7qhcer9nfrw6jdx1mga45c \
7ha3kifmod1wm7oe53xccjvk1iooeazupi0k0qi4yd234y1h458kichz3mq3iwav1869cnrsyjg1c5j9d8tul5dogl4eme6nkiknqjt58o6h4so695va0c8yw8b @24,1 @2b,1 qo8rojr60p \
i87tu4b7g6o @18,1 45et88d2a56jzileuk5q8 @y,1 1l03124sy0rfmqq7325z0z3sgqzwtsjnf3ehog 4o77tm41w5kaivlf6aepsxui1luds4ysznlbtoai9991qv5gx \
1jf1u525fzujp4gea4riq72n3zkb6jmml74co3d7w6v7lmstts @q,1 \
9wv7yruflg43q51zcxpzye1stt1z7brjwq10i50g7h63qa4vxx8jft2msmuruto77poua1npmtesvnzqswsx0h1c0q1q1a2kdrjk4hhvflmgw @j,1 \
1bm7swtg884o6uq93xvawtiurir4nnbqs9j52m0lybc71axx776bei20ho4uhic95sgyvz5h7w6jned27ggavnlb3djcrty4s0cir3gkdu9e4gat8h1ohqtc @f,1 \
kawb9hpmchupkfk0p1popq7gmj7oudbfuzrfg4c5ftso6jas1iyg96sjel59vn826ss69nxzughb77u4huglqoowpdw5xenqr7b9nd96yx2gcva4x36ff0pl4ovpr0g \
16z4kx0ofng4lathzbntcgitfnakfprcu2kg51nyfarlupyk1s8jdx3nada5w35d8ndknpnw8ksrkmacy48rbili5y0wr6l9lhqz255q3s94dp8ak5133iny3933nv27td \
2uak7361oge6j23sugbyazebdc223eiv514cfnvooyc8ba7hyurttrtckhd64x2ck01u639egahojvfflj4cjmbschq18pf3tk6y5rtgdw3m8y25sucesg4zgpayigq6obvgcg @ce,6 @1pj,2 \
-121ejl @4,1 -70cjb @12i,5 @1pj,4 4oqox @3j,1 4rf9jt @ce,5 0 @12i,3 @ce,2 zntzp @ce,5 @1pj,8 ac8wh52rlweteb4vd @1zl,3 b4pzal @12i,3 @ce,ck @21x,4 @a,2 11 \
28 18 2 5bw9lj @bz,5 9v7ih @ce,2 4mn8h @1et,8 4rvtl @cw,2 ppgcf @l,2 4tsu5 0 1 3fl8b @cb,2 k2get @9,2 a18hp @14c,2 23bmix @6,2 11mse1 @1sy,d c @92,4 @9e,2 \
@a8,3 89oqgj @6,2 @1sg,4 @9k,7 18 @x,7 @l,2 @3fj,3 42n5p9 0 1 68d5lw @u,5 @21r,b r @6,3 3 0 1 3zz58r 0 1 69p5ud @3qx,5 @l,5 6lcihx @2n,1 -1yhhx7 0 -fgoz7 \
@8m,1 97az7 0 xayb tro8w 1lc0z @4x,1 -rivr 0 k 9 -25bgvz hdca1o i -crge7akp lg0xqi2o r khzn2x5hdd 1a63uhksh1c j 1qoccixit o00w3wv5s s -5hd7t8dg211 \
2n6msta8jjf4 t 35vbagio9901rwuytwkg 4ss2n3bjh6efx6ijh3a9 12 -f88ezzp7n8pyyk1s 2v6lvuuxcywd903r9 1k -71wjr79bcm3gcr28 ye7amab4bmsf0193 13 \
-23dm4qh0j0obr4hjc31gb60dgoa5vcw 7jmwh9z3xd1avt0p5d8lah7hercnk36p 1l 1sunqeiowmab7fv5q3grxeq4xzrtdwqo 0 23 -4cvw32y6kfsfq6kyhcn1tzuqqkf88w0 \
bt63vqkio1mdwkdm59rj8ko8guaeykn 1d -100xw7xs7zyaks3r9zn67bqx8460pfusgss1l 3zkw6wb4c4vlfei84piecgoe5vrds0jfboaid 1m -dtkdndtnwqmigbvzw988k58lesgjrsmalreo 0 \
24 -rewajodsvdzv39n3nnzg9nd80ties351fy8 0 1n -3nzb8izd7s4gd692aboe005v45cd1fywxoaxysxs0 3uxwxf93iw7raqp8j6ar33kv0ulb02sm9hs2ywdbt5 1w \
-1iro97fsudcf9qjutd953fc8wji6vm6ghh8lfbjhzw 0 25 -1jugg6clvs5qxqo0vc26nek4tdimbf7stsbmny9cxt 0 1x -97a5wkp1b2shgcyc3nplgw6deh9t90b1imoegiq54mbe7nisd392 \
9rvx28yjdh389g1v2ff2b8rmk4f9w6d8iphodfcflscs9ni9r2ix 26 3gqil1pno0qeayy8jzkygvm80dhatrphjqeix9cmn7r3jwuim2gw \
39an0qzighp2r5cmct50rqx7iph3aq4eu8hw4h4579g9f7u390ub 27 -ho4l2g5yoos4i3a27yw2cqr7y59h3fu0m3fgecyxp7osegb7z50wy05cu20 \
tqiayc18qf62ger7f3jtlm1ihlonh2wkdhfjdyr3t8b4kyl2ryqsppqeac1 4cc2if @4n,1 jfuynbv 36wsrvqy2eio @18,1 dm1804c54c5hjuosg @14,1 \
1razr39fmvp5280b0i5b2e5ls0heqeww0 @x,1 1qe6ky5wkk03he1n2pq2dohwvmqookumkvrv28 @q,1 1tyk25mmaf28z89lj74y0qe86w5om4uymxeqtoids74 @j,1 \
tbm7ap1hiw6u2z7j5miu2i6zodhfbbr33qa4j5y4cabmtt4w61fr4 @f,1 229gwkto6km4w7h58l97fmsb8va1oj5upzdgqh8rwnsjs3xpx69mxbhkinem5p1c \
jwohq9br6vrnbfml4qc45odni8fo2aak6h3ecq8ezlsjg1ekl0w75brzglnbc4lh93 196n6yx3a26431q3xtdjjw016f902iwl9j8i9eyiozchqlvo5ty8slun0epfrt4c2mhk4cg @88,4 @1cq,2 \
3mtl3j @2r,1 e8z 0 3uqjyl @88,5 @3ox,4 1obyid 0 4bjboj @2k7,3 @88,2 z22ot @x0,5 12bhbb @6f,1 -g0r6i1 @8,1 -1eni49 @cd,1 @21i,8 7f4ugg8fwt8iod5ql \
549m2c942qd9avbi8 @21i,2 cgqanb @88,9 @21i,4 @a,2 31 5k 1h 2 avdx8b @km,5 31zsp @22,1 2 3t1wh9 @2kg,4 @1cn,7 3xhgj @c,2 13mqcr @9,2 f8jv @1cq,2 t67h7 @6,2 \
fp2lb @x,2 1kiad tro8w 7 8nzdn @88,2 19587r 0 1 mkrzj @3em,f @jv,5 @3oo,3 gjdgwn @9,2 b @i,3 @1mv,d 11 @3zt,9 8 0 1 1wyj5 0 1 ghgido 0 @2l4,a @gv,b v \
@1c,7 @md,2 44ud85 @1os,2 n @3fg,9 @1x,7 e7tdz 7fx28 -32m1x 117lb4 5sm15l @3o,1 c7lxj @91,1 2thzb @5k,1 i7tbt @6,1 -kp93 @4k,1 q 9 @c,1 1w7biyk i \
-q13d3aw5 163mo5bwg r 3a0knqbnth0r 7tzmk6yohbsw 10 au3sr fnz94dxcynls 19 760plkydke4eipbh3nbsemwqzf8y4pi6l lwgnb9c576s1qjlqw5hg6egexd4yd85fy8 j \
668shoqcx06qe5 23ih1ep7ku9om8 s 95dxf3aaakah8a1pt 2t5n7pt1c9tyc6c8w 11 -42v22fnp9jix s3kg562deqbjdregw 1a -eiqp584d268ehjvegfvzekwkq6wqvnoq2f6v7id \
13a7g697edpnzdmbz9fuw69thfe3kdvztpj09zb4 t 1zp3kt6plmspt8h6krj6o891 ohgoewjyvr6jv5zb42ojxtsg 12 -1ic4uveirz3wdy1nq54sziclb 5fvpfb8fr21gexbugwlgfimbk 1b \
1i9lfcz7z0ub9mjwzypq720726egmay19vcbouey3lzpb 3n93d2lcchjsrblh3f2jp5qlrcmfc1jv7vztnytfp9dd4 1k -ctu31owxcilyvqf5dmo0 wweyyn9e6pzr3dnichet 13 \
-654onoai7n29vipo05e5xcl8czdb0xo5mz573 h4o1lex953mhmmnfj62696mxuaywv5bvx2ow8 1c exn6pknwfyevw103po1dp090sgdbzwfm99y7hfuugtue7nnefvn4ay2p0o \
ljws801e1bkh7u2679xaflzkmzhc5zb2z3ljas8r3oymz3mkc60jrqczyp 1l 5lfy3nr11p17iob93mmfhbquxjzluwpf11c0 253076d5n4yb7btxfw99s5bv8add3w5zhmu41 23 \
-1qh9g7scvz2tzntjdb6b9r8ebg76wqmop8gsg 0 1d 1a85bdxa5ikgxrkee0snjhmer4xvgkoezjcvw33qbp3700ouvpnqyg2j5pq0czzzikswt8kc \
8ybc5dxgistsl5io7inq16pa1vkykh7ovs4rupo2vulxetbuer0kgyddgnqwx1ijat7hxk7j 1m -1ao19ncpcmp39th45jomr4hd68t63zbippkbdf0li5qtplf4o0 \
6ejr10w2yztqqhrix2i7phy2lk6fjruo7pi0fqj5z8v6nplxcz 24 -1p85wfpqwaqycd197uu4t0sa98g00e1wtvapk5lc2xh6qnfthc 0 1n \
3karfqk6j09bq3rc94somaiy7kw3wnqkgpxx8s4ac9z9ohdb1gf2qxddnh9ica1s01d8e391gs8q0zv0gzcwm2bwk406ygb4jfd7kdt4tmo0 \
9tq0jtpw4sqxi4vlvdio2oaxh3ec3dgbo7619sfiif70mignlgeo0a8wvxpz8nzo8k9ys9i4qtq41mvnp7m0w5inne13vmg30hwo7w91n1oz 1w \
-49nda91l1oeoyx7vn7lgrhtgga3v9xoruajktf4jndc2muib1s87kcxlko4kimphq4fuqpj752w8gq0oj9f1xacoahta58evncqrwqgmyz5ds \
69zmcnzjj2d7el46z1mxdpizdx65q5lfggkut95wtrphedsn2phdc6jp0ejlijbshgyd822l14zol1m853v2kjix3xyph7c9xbfvh1ls1q2yd 25 \
-50h60t8dwgmyfuwxh2btbr3hgax5xs3fjcstxmenqusywfshh1dhc9vyym27uljghoyzj3fvk06rm3w1k8h12y9uxkjqvw26uobhubpcsg 0 1x \
-i6yuotiz1ron5fre5hndqiqm2iy0zdaibgc7h05qbagv8puvrv1un1rrl2nqvhksrihirlm7sbyh5aqsp7ldwdgvxb5ohzrf3niq6ejvrgrzepux5p06 \
l9ofiy1gvx15l1uv170aigq6imxr6xi6z059s6qdrpxm4r6kiml9vmfmr80fpvhxmcof98l4gixs9ec7x3qkswbftpg174xh28o4id6o2ohdeno5z5cj 26 \
iwi5pkrx80azv0oi0meqrz797ioub7kzm4rtx794lw6571y9e7vvsutvdts38tgdug5m6xdwjfhelz5dphknd1af4pquc4lg81azngp31pokxzbowu00 0 27 \
-5e885o34pvnl21jzgv76humh0hwlzjdt8t1w2pn0g6juwbnlp15s5ogve4vlaagxsrleafxfotysenbsd377djt19lppcdlxs1mjqheqej09swltoqbbaebiledk \
9gdil78vs7himd5v49bkuvmqecy2s9z9dxlnx8bowoqqsy7363sgav2gapuikc2sg0zg5xobsn8bzxvv3hn2byt1eug2xvbyoetcfhr98ln11m807cjjwxqsca0l h1tvqn @5w,1 3ebxd2xn2svj \
1qnx0hjpfumf4 @18,1 5cq1vnue74ovc3ipgmjgg @11,1 sph8yeucvccrrl62bsxu3zjjmdryubpmvmm0w @u,1 26gac8i1cs5bylg8knp7n25n6gg8fvhb6wnduvykji1zilo98n4 @n,1 \
2f3sk3wk0xnxlmvuh3ls3w78g2a6rl39l1njd43ta553o8whoc57b9yb4g57j6kr7bfjkdx7ql0nyjbhqblzz4k5sb5s05c9mrp8jlvttlosn4 @j,1 \
dh8808yyjmnfpww3fyjkrit5su5g5daifh3tdlvzn1islebabk6wrc43ovlyyhcgsjl09dm2hne5eaa6nqvhfzejjt8olck0jllse06knqcnfygp512jgdmo @f,1 \
pt5acj2vrtk3ttr4zmuwh6060orieu821d6pxrgt5tt9pga7i9d7phu633j3an505fx4r2iie0u0sgpudoqs7b21556w3i3coft6sky10v66skwvkw2e6m7njxs8hvnk \
4zivx1aiwb24gmcew6ws9uvgi6bsbsadsa94l443ajgwe8ci764kscrgx26kfsrxvqu6okdp4rq9dhr05nbr4v8qp1qroixel6pfe2srol1itiaunqlku9oelbto0e0194p \
bz02u0uo11keyub45pgluli1tu343re6lkt15x26zl1xnh1iu1bbefatpx6zfpjoyy261qy8uoqft78024bvijpqxc0yzblj0kb1hdhd4fpkkanfve2n8u1xz40d02gyqfi0k5c @9h,6 @1m7,2 \
-21slh tro8w -yg81 @2to,5 @1m7,4 9nu5z @12,1 4irl67 @hp,b 5v5 1c84 @9h,4 @1m7,8 jj61r97xbj6pbu1h fqoetu5oo32z3ukg @1m7,2 mb02h5 @16h,9 @9h,9d @1vq,4 b p \
5v @4ht,3 2j 0 2r 2 gmv9b @2jd,2 @92,3 wm5ir @1vl,2 194m5r @47v,8 8xqm3 @95,2 m4kup 0 1 hr3l @o,2 2ynex @9n,2 3mcyn @13n,2 i3srx @f,1 b 25hkcn 0 1 25hoc9 \
@13e,d 9 @4gi,f @1ru,4 @9,2 t @9,2 6131sx @6,2 28lom0 0 1 19 @9,2 7 @r9,5 @11q,12 c @1r9,2 d @i,c @1ri,6 4 0 @13k,4 d 0 1 v 0 1 46 0 1 gjdgn8 0 1 2i 0 \
@4j3,4 e @bq,5 @3pc,6 @2ka,15 7 @35e,6 @2i,6 7 0 1 o 0 1 1fs93b 0 1 f3l7ro 0 1 s @l,3 @42q,5 3 @438,6 @1u,p hab7l @7k,1 -107gzp @81,1 -1u6thf @7f,1 15wn0v \
0 2h0e3 @8,1 790e9 @8,1 -rey7 @4,1 k 9 @c,1 bzk42m i -8flcgtr dbiciwg r 7tutuc8hd49 jtpw28y1qf4 j mfdk295 6w2u3ezs s -10osy31m1jrz9 fo4piac0plukg t \
2o2m0rmxm4r2ankk59 4dkwd8j7eh35n2zykb 12 -47g9u876jw46io itkfee7zxslamz 1k -4pf7k5032i7b5s 0 13 -zjy1itj8nq3asuwt0utpojwhdlbsw \
p8yntexbqazkwl5xo4hdfs017zfwdf 1l 5gh7xdl0mjhmndyx0atmvyn4n4xczk 0 23 -7cbhv9a10qogipuhuhc3i35pg4a5h4w ixpzv26zsq8oofvg93d12u00wzkxa29 1d \
-237v0bsxaqvn303zydxtkdgkrg56g5k6krf 91pzxluux9taegs6qbrs189hfu8vp66n6ah 1m -116ohwhm81391c7hhv2zxtw5wudpoj4qp6o 0 24 -nwbw5m8ab6v4ebxjondvc76k3tx51drk74 \
r55zstkkrtfv7eck6zbc3osgbiqn3ijxivf 1n -32s0ou1uepiuf6jdnu4ipcecofaxeedqqs4562o 2kp7myy8ie9786h68f9cp9555cmv9qshjjn1qqwv 1w \
-zqlv64ug3ome7i2i5jwyo5z6c27hq2cha3xwxm4 0 25 -32o6oy3ifehx37etavpude6jx28zjakibi6pse0b 7q3mwwupj6rlojfip9s23rffg1wlt8dgmmx588ql 1x \
-54r7e4vplyfkkt043v1x4cpwz5yy87skkcmhvcyssuo31c4jdc 54s8k2z34lfuqhs82huqkoj6m6oac2t3x7uv8z5x4lk6xh7qrv 26 \
3cifr9u57rqvqj0w9v7w9o58eqcpu67glf3a8i1uf31fgwtvcw 32vcc1s92r9ifw9qfwb8qt4b640678vv5j44cl3jvk4wyhj1nx 27 \
-a9q51wilneml8qe1k5yh60qm4r6vbfupt1fb3u5q920mee39j0x6kb918 grow40jcswdtcxnatu7dto4yx40q2mfbteiuofntr3d765awaiaykj0bd 5zs21b @1z,1 1w7z9xtn b0idt8ywyoe8 \
@18,1 3immrxyey40k3r4 @y,1 50nflw4z8pyhcr6boznenhk8qyx4m2v4 @x,1 3v6uzy07ooghstu0cq37zk2mi6sc39qfh1q8 @k,1 45mukjlj0pz8reqpo8py5z23l9ui3nh26wjjyl1q8 \
10yg40lf0x365ar8tarqwxpfq1c22eymduddg716mipmzhucjz 3wuwxg3hk97vtlaegqyiaypu22yvgt1cp4ib3xjhhhnr0mjxbls @f,1 \
12zwl0ghmjw78wn315jzt9s1a921lisdewpuivnf4cxrb4jndlui0ipo0ax0cg 3gfxqciyvv38qpsvy3a3mu5tuyguiicm8y8awn2x9k8oyd3v34qoeft4u4amaiyaqh \
7ynrq8d5vc0ze2h4fb9enka7vb6dc4a4ejfadtncbny4cd60a28k10k8vo0fqk0bux2800 @ch,4 -gr6gjz @m,1 2667vh @2h,1 -8125 tro8w @4,1 @35w,5 -3m9dx9 @ai,1 1lt1bn 0 \
198unl @e,1 jivtj @gg,1 @28h,8 ycp 0 24n19z @e,1 -3z6gx 3pyj4 -7816s3 @4,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 \
1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 349eu9fu04hy8nf9 24ih1gopguv0ujy8 494szcu1gd207yxy 5nyd7j8tbbfl51y5 68d6mn @10,1 @cj,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0456Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0456Rows : Rows :=
  SourceModel.build half0456Geometry HalfCapacityData.lines
def half0456 : Input :=
  mkInput 152 0 .bound
    (6476259247972800577489796141038641858761060407984937 / 31249999656250001124999998875000000000000000000000000)
    half0456Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0457Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0457Rows : Rows :=
  SourceModel.build half0457Geometry HalfCapacityData.lines
def half0457 : Input :=
  mkInput 152 1 .bound
    (55215420410078063688173852274263620034687530873809394362113146498168030211627 /
      337950994756900580465943377561110271260160064082850625000000000000000000000000)
    half0457Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0458Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0458Rows : Rows :=
  SourceModel.build half0458Geometry HalfCapacityData.lines
def half0458 : Input :=
  mkInput 152 2 .bound
    (22345918436109851341083203150973732386659501752405748348303895994839841744359584735273 /
      135180397091677845175357152425543087955257598877804870251448125000000000000000000000000)
    half0458Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0459Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0459Rows : Rows :=
  SourceModel.build half0459Geometry HalfCapacityData.lines
def half0459 : Input :=
  mkInput 153 0 .bound
    (2548510477479777959426192285914247487870409 / 12499999912500000150000000000000000000000000)
    half0459Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0460Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0460Rows : Rows :=
  SourceModel.build half0460Geometry HalfCapacityData.lines
def half0460 : Input :=
  mkInput 153 1 .bound
    (44513887550889223343674675516965250420316325588213010346082359769864402926299 /
      270360794994438075334028530853171768470030503165701250000000000000000000000000)
    half0460Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0461Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0461Rows : Rows :=
  SourceModel.build half0461Geometry HalfCapacityData.lines
def half0461 : Input :=
  mkInput 153 2 .bound
    (440138272954328495702548867249388379682953562816158548532969262760667989176203704003 /
      2703607941833556903507143048510861759105151977556097405028962500000000000000000000000)
    half0461Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0462Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0462Rows : Rows :=
  SourceModel.build half0462Geometry HalfCapacityData.lines
def half0462 : Input :=
  mkInput 154 0 .bound
    (12995564376876076648743944972783048891737233985732121 / 62499999437500001624999998500000000000000000000000000)
    half0462Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0463Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0463Rows : Rows :=
  SourceModel.build half0463Geometry HalfCapacityData.lines
def half0463 : Input :=
  mkInput 154 1 .bound
    (22852218255749893270066801706262894601784687528233113200793816384986918811571 /
      143313196918105315841275174211139684015411628870755000000000000000000000000000)
    half0463Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0464Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0464Rows : Rows :=
  SourceModel.build half0464Geometry HalfCapacityData.lines
def half0464 : Input :=
  mkInput 154 2 .bound
    (23832552753304878654893498608025099213840867929043309385476217795841602442210868886217 /
      151374562428253976186341097321324352911804173724168448434098125000000000000000000000000)
    half0464Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0465Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0465Rows : Rows :=
  SourceModel.build half0465Geometry HalfCapacityData.lines
def half0465 : Input :=
  mkInput 155 0 .bound
    (84751538872051580628821371317786848174635529508239 / 416666670416666677500000010000000000000000000000000)
    half0465Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0466Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0466Rows : Rows :=
  SourceModel.build half0466Geometry HalfCapacityData.lines
def half0466 : Input :=
  mkInput 155 1 .bound
    (56259744949151507642018593703303746066738790965903921904988394311307705121965839268837 /
      337950993743047596195241636163280138576829250302370432751448125000000000000000000000000)
    half0466Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0467Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0467Rows : Rows :=
  SourceModel.build half0467Geometry HalfCapacityData.lines
def half0467 : Input :=
  mkInput 155 2 .bound
    (56259744949151507642018593703303746066738790965903921904988394311307705121965839268837 /
      337950993743047596195241636163280138576829250302370432751448125000000000000000000000000)
    half0467Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0468Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0468Rows : Rows :=
  SourceModel.build half0468Geometry HalfCapacityData.lines
def half0468 : Input :=
  mkInput 156 0 .bound
    (809549372608634834772118545607291 / 3906249992187500000000000000000000)
    half0468Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0469Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0469Rows : Rows :=
  SourceModel.build half0469Geometry HalfCapacityData.lines
def half0469 : Input :=
  mkInput 156 1 .bound
    (97668282292788806235951045601423485926031696261019032561330453911439614964007 /
      605498252740507168447900231524798569271209541252721500000000000000000000000000)
    half0469Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0470Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0470Rows : Rows :=
  SourceModel.build half0470Geometry HalfCapacityData.lines
def half0470 : Input :=
  mkInput 156 2 .bound
    (97668282292788806235951045601423485926031696261019032561330453911439614964007 /
      605498252740507168447900231524798569271209541252721500000000000000000000000000)
    half0470Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0471Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0471Rows : Rows :=
  SourceModel.build half0471Geometry HalfCapacityData.lines
def half0471 : Input :=
  mkInput 157 0 .bound
    (2707507762490446098942447752236868769474271025148099 / 12499999949999999862500000375000000000000000000000000)
    half0471Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0456, half0456Geometry⟩,
  ⟨half0457, half0457Geometry⟩,
  ⟨half0458, half0458Geometry⟩,
  ⟨half0459, half0459Geometry⟩,
  ⟨half0460, half0460Geometry⟩,
  ⟨half0461, half0461Geometry⟩,
  ⟨half0462, half0462Geometry⟩,
  ⟨half0463, half0463Geometry⟩,
  ⟨half0464, half0464Geometry⟩,
  ⟨half0465, half0465Geometry⟩,
  ⟨half0466, half0466Geometry⟩,
  ⟨half0467, half0467Geometry⟩,
  ⟨half0468, half0468Geometry⟩,
  ⟨half0469, half0469Geometry⟩,
  ⟨half0470, half0470Geometry⟩,
  ⟨half0471, half0471Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0456_accepted : GramData.Row.Accepts ⟨half0456, half0456Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0456_check : half0456.check = true := half0456_accepted.1
theorem half0456_source_check : SourceModel.check half0456Geometry HalfCapacityData.lines half0456Rows = true := half0456_accepted.2.1
theorem half0456_box_check : SourceModel.checkBox half0456Geometry half0456 = true := half0456_accepted.2.2.1
theorem half0456_geometry_check : SourceModel.checkGeometry half0456Geometry = true := half0456_accepted.2.2.2.1
theorem half0456_role_check : RoleBinding.checkInput PartitionData.boxes half0456 = true := half0456_accepted.2.2.2.2
theorem half0456_source_rows : half0456Rows = SourceModel.build half0456Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0456_source_check

private theorem half0457_accepted : GramData.Row.Accepts ⟨half0457, half0457Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0457_check : half0457.check = true := half0457_accepted.1
theorem half0457_source_check : SourceModel.check half0457Geometry HalfCapacityData.lines half0457Rows = true := half0457_accepted.2.1
theorem half0457_box_check : SourceModel.checkBox half0457Geometry half0457 = true := half0457_accepted.2.2.1
theorem half0457_geometry_check : SourceModel.checkGeometry half0457Geometry = true := half0457_accepted.2.2.2.1
theorem half0457_role_check : RoleBinding.checkInput PartitionData.boxes half0457 = true := half0457_accepted.2.2.2.2
theorem half0457_source_rows : half0457Rows = SourceModel.build half0457Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0457_source_check

private theorem half0458_accepted : GramData.Row.Accepts ⟨half0458, half0458Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0458_check : half0458.check = true := half0458_accepted.1
theorem half0458_source_check : SourceModel.check half0458Geometry HalfCapacityData.lines half0458Rows = true := half0458_accepted.2.1
theorem half0458_box_check : SourceModel.checkBox half0458Geometry half0458 = true := half0458_accepted.2.2.1
theorem half0458_geometry_check : SourceModel.checkGeometry half0458Geometry = true := half0458_accepted.2.2.2.1
theorem half0458_role_check : RoleBinding.checkInput PartitionData.boxes half0458 = true := half0458_accepted.2.2.2.2
theorem half0458_source_rows : half0458Rows = SourceModel.build half0458Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0458_source_check

private theorem half0459_accepted : GramData.Row.Accepts ⟨half0459, half0459Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0459_check : half0459.check = true := half0459_accepted.1
theorem half0459_source_check : SourceModel.check half0459Geometry HalfCapacityData.lines half0459Rows = true := half0459_accepted.2.1
theorem half0459_box_check : SourceModel.checkBox half0459Geometry half0459 = true := half0459_accepted.2.2.1
theorem half0459_geometry_check : SourceModel.checkGeometry half0459Geometry = true := half0459_accepted.2.2.2.1
theorem half0459_role_check : RoleBinding.checkInput PartitionData.boxes half0459 = true := half0459_accepted.2.2.2.2
theorem half0459_source_rows : half0459Rows = SourceModel.build half0459Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0459_source_check

private theorem half0460_accepted : GramData.Row.Accepts ⟨half0460, half0460Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0460_check : half0460.check = true := half0460_accepted.1
theorem half0460_source_check : SourceModel.check half0460Geometry HalfCapacityData.lines half0460Rows = true := half0460_accepted.2.1
theorem half0460_box_check : SourceModel.checkBox half0460Geometry half0460 = true := half0460_accepted.2.2.1
theorem half0460_geometry_check : SourceModel.checkGeometry half0460Geometry = true := half0460_accepted.2.2.2.1
theorem half0460_role_check : RoleBinding.checkInput PartitionData.boxes half0460 = true := half0460_accepted.2.2.2.2
theorem half0460_source_rows : half0460Rows = SourceModel.build half0460Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0460_source_check

private theorem half0461_accepted : GramData.Row.Accepts ⟨half0461, half0461Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0461_check : half0461.check = true := half0461_accepted.1
theorem half0461_source_check : SourceModel.check half0461Geometry HalfCapacityData.lines half0461Rows = true := half0461_accepted.2.1
theorem half0461_box_check : SourceModel.checkBox half0461Geometry half0461 = true := half0461_accepted.2.2.1
theorem half0461_geometry_check : SourceModel.checkGeometry half0461Geometry = true := half0461_accepted.2.2.2.1
theorem half0461_role_check : RoleBinding.checkInput PartitionData.boxes half0461 = true := half0461_accepted.2.2.2.2
theorem half0461_source_rows : half0461Rows = SourceModel.build half0461Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0461_source_check

private theorem half0462_accepted : GramData.Row.Accepts ⟨half0462, half0462Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0462_check : half0462.check = true := half0462_accepted.1
theorem half0462_source_check : SourceModel.check half0462Geometry HalfCapacityData.lines half0462Rows = true := half0462_accepted.2.1
theorem half0462_box_check : SourceModel.checkBox half0462Geometry half0462 = true := half0462_accepted.2.2.1
theorem half0462_geometry_check : SourceModel.checkGeometry half0462Geometry = true := half0462_accepted.2.2.2.1
theorem half0462_role_check : RoleBinding.checkInput PartitionData.boxes half0462 = true := half0462_accepted.2.2.2.2
theorem half0462_source_rows : half0462Rows = SourceModel.build half0462Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0462_source_check

private theorem half0463_accepted : GramData.Row.Accepts ⟨half0463, half0463Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0463_check : half0463.check = true := half0463_accepted.1
theorem half0463_source_check : SourceModel.check half0463Geometry HalfCapacityData.lines half0463Rows = true := half0463_accepted.2.1
theorem half0463_box_check : SourceModel.checkBox half0463Geometry half0463 = true := half0463_accepted.2.2.1
theorem half0463_geometry_check : SourceModel.checkGeometry half0463Geometry = true := half0463_accepted.2.2.2.1
theorem half0463_role_check : RoleBinding.checkInput PartitionData.boxes half0463 = true := half0463_accepted.2.2.2.2
theorem half0463_source_rows : half0463Rows = SourceModel.build half0463Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0463_source_check

private theorem half0464_accepted : GramData.Row.Accepts ⟨half0464, half0464Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0464_check : half0464.check = true := half0464_accepted.1
theorem half0464_source_check : SourceModel.check half0464Geometry HalfCapacityData.lines half0464Rows = true := half0464_accepted.2.1
theorem half0464_box_check : SourceModel.checkBox half0464Geometry half0464 = true := half0464_accepted.2.2.1
theorem half0464_geometry_check : SourceModel.checkGeometry half0464Geometry = true := half0464_accepted.2.2.2.1
theorem half0464_role_check : RoleBinding.checkInput PartitionData.boxes half0464 = true := half0464_accepted.2.2.2.2
theorem half0464_source_rows : half0464Rows = SourceModel.build half0464Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0464_source_check

private theorem half0465_accepted : GramData.Row.Accepts ⟨half0465, half0465Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0465_check : half0465.check = true := half0465_accepted.1
theorem half0465_source_check : SourceModel.check half0465Geometry HalfCapacityData.lines half0465Rows = true := half0465_accepted.2.1
theorem half0465_box_check : SourceModel.checkBox half0465Geometry half0465 = true := half0465_accepted.2.2.1
theorem half0465_geometry_check : SourceModel.checkGeometry half0465Geometry = true := half0465_accepted.2.2.2.1
theorem half0465_role_check : RoleBinding.checkInput PartitionData.boxes half0465 = true := half0465_accepted.2.2.2.2
theorem half0465_source_rows : half0465Rows = SourceModel.build half0465Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0465_source_check

private theorem half0466_accepted : GramData.Row.Accepts ⟨half0466, half0466Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0466_check : half0466.check = true := half0466_accepted.1
theorem half0466_source_check : SourceModel.check half0466Geometry HalfCapacityData.lines half0466Rows = true := half0466_accepted.2.1
theorem half0466_box_check : SourceModel.checkBox half0466Geometry half0466 = true := half0466_accepted.2.2.1
theorem half0466_geometry_check : SourceModel.checkGeometry half0466Geometry = true := half0466_accepted.2.2.2.1
theorem half0466_role_check : RoleBinding.checkInput PartitionData.boxes half0466 = true := half0466_accepted.2.2.2.2
theorem half0466_source_rows : half0466Rows = SourceModel.build half0466Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0466_source_check

private theorem half0467_accepted : GramData.Row.Accepts ⟨half0467, half0467Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0467_check : half0467.check = true := half0467_accepted.1
theorem half0467_source_check : SourceModel.check half0467Geometry HalfCapacityData.lines half0467Rows = true := half0467_accepted.2.1
theorem half0467_box_check : SourceModel.checkBox half0467Geometry half0467 = true := half0467_accepted.2.2.1
theorem half0467_geometry_check : SourceModel.checkGeometry half0467Geometry = true := half0467_accepted.2.2.2.1
theorem half0467_role_check : RoleBinding.checkInput PartitionData.boxes half0467 = true := half0467_accepted.2.2.2.2
theorem half0467_source_rows : half0467Rows = SourceModel.build half0467Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0467_source_check

private theorem half0468_accepted : GramData.Row.Accepts ⟨half0468, half0468Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0468_check : half0468.check = true := half0468_accepted.1
theorem half0468_source_check : SourceModel.check half0468Geometry HalfCapacityData.lines half0468Rows = true := half0468_accepted.2.1
theorem half0468_box_check : SourceModel.checkBox half0468Geometry half0468 = true := half0468_accepted.2.2.1
theorem half0468_geometry_check : SourceModel.checkGeometry half0468Geometry = true := half0468_accepted.2.2.2.1
theorem half0468_role_check : RoleBinding.checkInput PartitionData.boxes half0468 = true := half0468_accepted.2.2.2.2
theorem half0468_source_rows : half0468Rows = SourceModel.build half0468Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0468_source_check

private theorem half0469_accepted : GramData.Row.Accepts ⟨half0469, half0469Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0469_check : half0469.check = true := half0469_accepted.1
theorem half0469_source_check : SourceModel.check half0469Geometry HalfCapacityData.lines half0469Rows = true := half0469_accepted.2.1
theorem half0469_box_check : SourceModel.checkBox half0469Geometry half0469 = true := half0469_accepted.2.2.1
theorem half0469_geometry_check : SourceModel.checkGeometry half0469Geometry = true := half0469_accepted.2.2.2.1
theorem half0469_role_check : RoleBinding.checkInput PartitionData.boxes half0469 = true := half0469_accepted.2.2.2.2
theorem half0469_source_rows : half0469Rows = SourceModel.build half0469Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0469_source_check

private theorem half0470_accepted : GramData.Row.Accepts ⟨half0470, half0470Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0470_check : half0470.check = true := half0470_accepted.1
theorem half0470_source_check : SourceModel.check half0470Geometry HalfCapacityData.lines half0470Rows = true := half0470_accepted.2.1
theorem half0470_box_check : SourceModel.checkBox half0470Geometry half0470 = true := half0470_accepted.2.2.1
theorem half0470_geometry_check : SourceModel.checkGeometry half0470Geometry = true := half0470_accepted.2.2.2.1
theorem half0470_role_check : RoleBinding.checkInput PartitionData.boxes half0470 = true := half0470_accepted.2.2.2.2
theorem half0470_source_rows : half0470Rows = SourceModel.build half0470Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0470_source_check

private theorem half0471_accepted : GramData.Row.Accepts ⟨half0471, half0471Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0471_check : half0471.check = true := half0471_accepted.1
theorem half0471_source_check : SourceModel.check half0471Geometry HalfCapacityData.lines half0471Rows = true := half0471_accepted.2.1
theorem half0471_box_check : SourceModel.checkBox half0471Geometry half0471 = true := half0471_accepted.2.2.1
theorem half0471_geometry_check : SourceModel.checkGeometry half0471Geometry = true := half0471_accepted.2.2.2.1
theorem half0471_role_check : RoleBinding.checkInput PartitionData.boxes half0471 = true := half0471_accepted.2.2.2.2
theorem half0471_source_rows : half0471Rows = SourceModel.build half0471Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0471_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0456_check, half0457_check, half0458_check, half0459_check, half0460_check, half0461_check, half0462_check, half0463_check, half0464_check,
    half0465_check, half0466_check, half0467_check, half0468_check, half0469_check, half0470_check, half0471_check]

end DiskCovering.N19.Hexagon.GramData.Block027
