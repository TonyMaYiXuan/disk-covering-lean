module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block023
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6891, String.intercalate " " [
  "g 7v 8w 18d 18g 2v 5k kx m8 5v 5k 5t b4 25 2 alote9 89oqgw 1 1 5yc1s 4 a2sz3 @6,1 2 1hp36h 1njchs @9,3 6 1 44ud8g @f,4 ogtx tro8w 1 a44dv @9,2 50m9 \
9awbs 1 nv481 gjdgxs 1 q5mi3 0 1 q5moz 0 7 xs6v 22f6m8 4 191z33 @16,2 1922fn 0 4 @u,2 1 1 0 @3,6 5 1 gjdgxo @9,5 5ighn8 1 1 1dm4et 1 4s5y7l @6,2 13ft4n \
89oqgu 1 7 @6,2 7 @l,3 44ud8f 1 1 @c,2 @r,4 @x,6 @3,a w 1 gjdgxr @9,4 2 0 1 4 0 1 8 @i,3 m1tyl 1 22l0z7 5ighn9 1 15ahjp 1u5hvr @9,4 b @r,2 2 @c,2 4 @x,3 \
@6,2 2 @c,3 @1l,d @3,9 l 1 gjdgxn @1u,7 1 3b2ozj 1 m @c,2 3b2oyx @6,2 1d @6,2 c @f,5 3 @9,2 @o,3 @1l,k uryz55 @5k,1 -jng0b @5s,1 2dhcj evu4g 71805 @5h,1 \
qfdtf @8,1 3q8a7 3b2ozk -41ted @4,1 q 9 9hxe4 6nm6nv i -nw9ul589 153420mgw r ckkgpimjj91 ripbyv5sghs 10 29qzzb 7n71bonlwkxs 19 \
n9d9gy6pxdek8g1vfgoc2cbs5eh 4ngt0c1uqd6mvf41rn7k8up6iwk4w j 36jioljg4sltn js08fld7u0o0 s wq4skwjkq86coxsp 5vydv9j4u1vfv9c0 11 -cqsyyj2hlj 5archc6f5g33hc0 \
1a -19fposnd9okqrkwahja8rjqu1wokbhl5n 28m3zpbxcujs90ali75wrfcj8bz3vte60 t 24bpbkyomo5uvu3ncmz079h prf60hwa5ut35xugoz19418 12 -xckqknq4fq7alycitux61j1 \
3kt3u2hheta1ftp8bgv69k64 1b 2wsg5nwiq4rhdy2gavnmt5oo43ws0m4etz455eaes 8pjf0xj5sdvwavo8asgv0rtnq3njyr5f2f1mkdgoz 1k -7mepvj5w0kstdicrzeo0 \
j8bdx3qtu6l7ah14wteb 13 -qqga65s1z7gyoriy3lalef3hb0rloizy5zv4 1p53r8ko6thur8d651jt8oyiya1shw60fes0d 1c \
fyk6khfodxg61ywrox8f2wue8bc85sz5hsm6f9la051p6kehuek8w nt91m7eps0znnpx2x6q8yzrrd86jjppj7x7t8s5he8ilo0c3kuzrt 1l 12x2pn71h15osqium4vj38z1ruph4i62ax34 \
c87y8wxmyp65g2mtt3ync6wl97k3ku032yeh 23 -9t2sjfas6eytxjneciq608bu22cfb1djrytc 0 1d 569m2j1g4k1zzpglcphvs1g6i899n3ei6uxkqpum2xtyami00655tsutdyg8dmkxc \
10s3s8hsasddacy2l19zx2kjz1ppbayifurray59ixcfllq7utr1yke1swz5qdt3x1 1m -rhjsovmo8z9bnm9s98erlu94wlq5b62doqiux35teioqguo \
3rzqa5iudchs0o4expe9p3korumvrpquvucgf5g9vnssvuch 24 -14972yptcno3xscr07zshv9qd3s1jf3zp8roqlptws7djklc 0 1n \
16po0dk8m6nempivv8wxgmr1ecma7s0llbv6jhpe0u614z3hf969ig2b7w0rk5ip0jtut7igbtld58p1mud37h72bpx4stwrgg \
36ar2h4900os05o0jzfi5xcn74hjj8ij2wu0oadtx0puf3czt74bgfzzaizwv6rkx1hmva0le67tciw0q4yce3sye21xxtiyhj 1w \
-295vp0xar0ftteywkg05c5hqti7cw33ovp6c0p4gi4xbne4mkiimde1sxttb3invq5eyrmv3inh1da2gyz2wg5b18xpyo1ca9s 0 25 \
-8vfg3yjj37gmcaifzhld1cxb81gtongufityf0d2rv9mdzg1a8p3o9v5vky9bu9j9em7a2psz3k8jmgymcbf5viu6spv7cw 0 1x \
-6jz20cw3u07nyrvrw97bvbrpeup1wpugj59wywp24rsr9zbs9ibbagh1yce7yhl152zrxkvcyyrnggy9cg1c1hgojf6ao0awsf3slselxc \
7hxgkdrs2b2bt0kdqv4h9hkf5u9uqo5awx19zkcbhl07onf7jb6boa6g6ufy66nyioq1gd9weha5yudcm92werl0tvr3pdmsmg9vu8h1a7 26 \
7bh3f54f9bgdpylwzjfj5yowldvq2iueg72u95bjkbh3cvg64gkzac18rdkxvwlg6ku62k94kchtsfokqcmvh8cj94fp5mrp9q60dp6c5c 0 27 \
-i7z69osxsiyb4cxrtbylac32wgybzck21zcjuhh0xjtxu7g3w6i2o9m566wsylw8lc2eylj5v5mdopxtvoeleh58rddu47dudye8ltf3p39j9xc0 \
vh8ecr0rwfm5y34gd8ruva9jmcb7b23ezcp09j0fmqsx9xeyu385uxffx2e1v2sdyohlk2fqvj5fdevtkytxrs7u763u0iwfjjkvobff5os951x7 @24,1 @2b,1 w1g7wgm4rr 1j1enxqbkwzk \
@18,1 3465wdph1fu56clqw8ao0 @11,1 5db4fqzavcc04ofhy1wdfsz9nadil1kg3mzgg @u,1 1eek23ouuxt0xar4p1m6yqi3znd3f3ssc1pkpc27v1t5jgq9s @q,1 \
1k8vsklgcc060z8dbmlzuytx4mlmui7fs9jb62796iqc3yn734en9x0k2zouldbk96b8rlnwc90vx1r7vate0wz65eq6x77zw1s @j,1 \
1oayw0xnv74fuej7zadag5lwpwx074rx7b8mryjhgnhkmkjcfh7izmyzw7i64abd82z8sr3j8a347bu6znm2qfuhgczusrnqhmra4f5cqdx9mo @f,1 \
2dg725qbvfpuckjqhqy7cih5s83qu7s82c6iygg0v0tzwbssuzhzyxe8zp25gk9p3mefylfdakq1erx51w30tojyhtuapnx3igbl050gzehmf6wyuh2o0 \
pmv2r5xhktxyqp6921ewsczklg0x5re4vu4bzmomu4odbm1ffhauvp3g37s88flugqwefupu3nvza611j68r3zxsriup67h2ia66jbb0uuaev70fv0ahmpp \
1nsfz6w0c4rg7zywmtqqm10lg2t6c8p1ccxabxsynijsk32nbla0quqy3aoyhdop89vd3robojzl6iy14rae1euf7cxqnv9s5ygzr9fka0banxt2cfx180zvrerk 7v 8w 0 1 -8onz89 @8f,1 \
-7yqz 1hl0g -wt5px @4,1 -a4el @3b,1 kx m8 0 1 -865xep @8,1 -1jxaab @39,1 -384wp @12,1 9gugv tro8w 1psp 270g 1inwp 1ivb4 0 1 c5i9 dpts ycp uv4 1z8s7r @g,1 \
-gcldo3 0 -egaxnz 0 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts 2isryh3eb38fr8t @4,1 1izrb9ovcd1r0bx \
3j2yaab8l7r1lua m9bsn5 @i,1 @b7,4 @bf,2 7v 8w 1b 2s @8,2 @c,2 5b b4 2p 2 7xah8n @an,2 @b2,3 59ilf @53,1 2 pqfp 1hl0g @9,3 7 1 0 4 31ryn @bb,2 pp7xx @l,2 \
5opj5 0 1 11loz 117lb4 1 1r9j 15v1h 1 1k8hl @6,1 b 9t1lx @u,1 1 9rucn @bb,d 7 @ae,a @at,2 5 @c,3 @bh,2 15 @6,2 qmz3f 2r88tm 1 c3jm9b @6,2 v 0 1 7 @l,2 2 \
@bk,2 @o,4 @c8,3 @bq,6 @bt,j @3,9 n 1 gjdgxt @c,7 @9n,6 4 @c,3 2d1x9z @9,4 5 0 1 a 19sq85 1 gjdgo5 @u,2 21 @o,3 @9,2 2 @l,2 8 @c,2 6 @x,5 3 @19,8 @ck,n \
@3,c 9 @3f,7 @3u,3 @4i,2 h @c,2 7mt571 @9,2 f925l @49,2 17 @53,5 @i,3 @4l,a @4i,m sc92r @75,1 -22b81r @7j,1 -2iszej 0 chzel @7q,1 mqa3b @6,1 ev7bf 0 \
-3sxsr @9y,1 k 9 @c,1 tjss6o i -1c7iqvjx 2fjzy6f4 r dxlaoh611 ssel7w2yo j 1qu5mpoer 156nbzjmps s -anx7zp9m0en 6w9n8kxbp74w t deplmafgd774muffgal \
gbch8kss0pblbrvp5m7 12 -6f54xtrrnvvbpf5s 1cpt2puv1baz08d87 1k -79cm9z1lqst3z2tc 0 13 19qj5fzg0yh7jnddu1zgjuq3c4wzk0 ur83dfebfni6nunx7vczfd7cko894h 1l \
71aqty4iaqdmbkvfpqw0o7nbcz9q80 0 23 -auyl5yk16oe1y3o410htxfqk78ac5c 0 1d -57kn1ag3gynpk0taffv0zasilqsvftbfltq jx91am1aqw3t55jkd0fdu1nwm2b3tcmmtrl 1m \
-y6dmsrhm4ariais22qymuwtcme9ekp69s ae7uexeriq548y72sp9lazawo17cy3gi65 24 6wijgub79lar0ew5sswhangpzdzwxpukg0 6n30fjcfkyp9ppuisc54m0jyvcrp9s7jlx7 1n \
-b3i4mrvcg030ge5t16s2jk8zk80tnimhsum9beo bxes64pwiv6hiz2c4iyc4bjfcy8evdeag4bwrmgp 1w -4mhg143w6hkw5seowdh090zc6a1tf4bj8y7homjc 0 25 \
-4pony3vx40cwir11cbu8jj7ecy853t917553m0gl 0 1x -8dqgvlaf9xxf11pn6e8m2qn074x1ukkl0q5i6khk60n43lzjd3 929v8vyqk2ossncdwcmfq770m7zwcydsg9bm71021k4pftuieb 26 \
9s67e5vsd97qarerf7s3ko4iiulliiej251pbkmohm3wyp0cg0 0 27 -g8e4l1wt74vh95ajcqyo3djmhr5nb5na2s88whzksqi5jgklf9ja4stao \
qqr8gcri1bst4ytuwjo7u6ujacvo9969kn3xslhso6zo25c4x74vfdmp7 1uhjrf @95,1 xcy0pjv 5fhbiawyca2o @18,1 4o6e4mn7di2vn1h4w @14,1 5ibtc8jluqao89ur2u0x2rjytl5bd34 \
@x,1 72bqjbb7ryvnt6po5o6uqlpethrran30ydj4 @q,1 4kr0d2fdob6q6nvg683j1kyyuuheucchwyu6efvuo @j,1 mnm58hsimd20ffccw8i4k7qe0mmv6rxx38balxnrgpvsh2r0a2o \
5cjuho5i09k5tskddpj8rmywno6c1umupq7zk4arc1ec0fgts8mkoobqn drrx3vtp7y1ohfjmxmfylahx5tns68ozuz3q0ls7k8m1vten7havkvr5ojda8 \
ucii2866fsosutnoxtoi5qfbvm7d0f7n2u9nnu3i0zthz305ne7n4gro57c2c8pr 1vq6vedn0czbx1oshzbjn6g4e6tyhsobparqxym5opsmlhzzeykqr1m41n9wcfewn7qbk @b1,2 0 1 -feszll \
@2h,1 113env @2f,1 blmhr 0 18ktcn 0 5v 5k 0 1 -76lqkn @a,1 2x0a0n @e,1 r075 5yc1s 7kuacf @4,1 @cl,2 @cp,2 gzpbp @6,1 @cl,2 @cp,2 u3nn5 @3d,1 -215xrj \
@1i,1 -764a5z @m,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 3skne7n0g1rww4tvd \
2sauw3gbav078m9ds 2wtc3xf2nakudswof @7,1 nz491z @o,1 @cd,4 @cn,4 5t b4 @a,4 1h 2s 2m 1 1 @c2,2 13o4mn @nm,2 @cq,3 33xuh @cq,2 3is26t @ef,1 @9,3 @o7,7 \
c9s9 bwo3k 1 gl7zh @np,2 93ltl @u,2 2ocxn @os,2 36p2x 0 1 vuypv @9,1 7 b3sd7 0 4 1a91h9 @i,2 98vn3 @f,1 @o7,e gjdgxp @9,4 3 @ab,5 f 0 1 2s 0 1 gjdgrk 0 1 \
1c @c,5 8 @l,5 @r,3 @ab,9 @a5,t m @3u,3 @9,4 @2r,2 3 @9,3 @3u,2 b @6,2 9 @3u,2 k61mr @4c,2 5c0k6b @9,2 1b @o,3 @gk,2 9 @9,2 3 @sy,3 @l,2 @x,4 @9,3 @1l,6 \
@1i,6 @3,p f @pg,3 3 0 @p1,4 4wui8v 0 1 bmiyn0 0 1 l @49,5 @eh,c @1l,n yx9s7f @2h,1 -217q0f 0 1tqkl5 @2u,1 rmljx 0 f8s35 0 2ef39 @7u,1 -6gzgb @pj,3 @c,1 \
11hrv5x i -40so3fn 6nyjxuo r kz1ufjlcqk7 1dltndl9f85c 10 -bqed 1xrbbhzivjc 19 4rtkqsmccgfjvm6fj090h6dxh2jscaz qn6xatidzbsc2j9pajojtcdvz5df083k j \
1qasxr7a9qytz eux0ur484u9s s 1j585w2c6zfex3eft b23f299pjymu1e68 11 -l4cjod14bz fjtk21sa272uzpk 1a -2ep92psn6ta1e73lzqjf88emu6cjwmyqgex5r \
539yhgh2ezqw2ivb74sfbr0m4m10sanq7qark t 8mhw5q5va3n0myb8tck4p 2a0pv7mczws8dbrwxn5bt4 12 -2lnecdo1e2h4jfvdrwn8cw 74b8u1bdm7y85naqf4u5eh 1b \
vktx9op271gqi8oqgx48qqisgp6nh92kgt47w49z4bt 21f8xqiw4uxzkcojlkfjdsdrzy0z47c2sze5k26prvog 1k -c680iyfahypid8vpq8 um3gs9rw04wb7ct3p5 13 \
-4rgqh7qbx8n3ntfq5l7gy84asspfx32ps ewqtgouzt8c099t80cqvstjk3202qnqmt 1c ezot3sov5howa0e4zea2d3q8np51271vkcdvyepmre4bk3qigkhisg \
o0vpubrieynja5kxepvr8iz5ga9v7ywofz0i8yapk9yupykuszt71d 1l 11e6h0l7nrlxry30g6v5x36qzqdzbskxs @6,1 23 -betw8b1n6g6ayh5r6pobhc8dqqakn99mo 0 1d \
hh23f5apjh8poqgk6zoz6mmi53rmtjyyhy78j5uipqnlf7g32qei3ow2cncvosu1pf1 41s9mb0h9ypwbqu3bmgfq5mww8d341ftar8bbclto5opq9ky1bq70ujhgskmfrpuh2dc 1m \
-1jhe6q02n7x2zem6pq68bo2vifrnhpbfp6ynr7vumj4dcg 72gio2uf6h7vyiht3pq2bdlevilv181epjuhmpa4zmoy5l 24 -kkm9nmqsv9y2jkx4xtp2tgck7s7hxh1m09g3c9znqmqww \
2cti80y525qmni5xp8korsj4yi7aceogwim5vkfdnvkbdv 1n 9p077d8jkozp15l9j12b3cots06y8idy75h0s8gwrlceq1cghrm6ow089vpq04heaf0hok9bp4t6kb0849c8jiweh8z46qutuxq0w \
simw66xrcys3cz9k0c6z03gchkoci1sc0c0cjawrn3su00c1pgpkv5yfdx69e8w8gpcwlx15ks6k0ehfpw50sf7pvfpxijjfioq3v 1w \
-jci3sx5i3pe5wgs9cc0iot9cwo3wxmy24kxsnikjxqn0qg8ut0dc7cx9dxzpi7it7qxyohwpw3cv80j4a1woq74wo1gwp7x2n44qo 0 25 \
-1bfydfzryydowyewm42zywve2bp40bidd4dafnrs7gc28llwcr1u6v8vfbp0q1jmv3srkas7rpwpn2jp25679q5n4hyk9mi1340 0 1x \
-23r5le59x6wa379c5atqwayarj5h5awfguzuf6rslksv1hm6xciojnphpl2tvyerxqj5yxu8um6y62bzgn4j4k073oofkuwt3cuc94armn6ixv \
2cwwn1z0hv6lsp98sdp9s1wdigxv2rwrw2niajeii9g17ru50yu2tftz6t49rp57rrnlbzoguqn6h91yt26zkp6o40duen9h2v6c5y0fy9yfzu 26 \
15mfecc0soiq4cxfqa08vueri823b02yunky1pp2ycmm4surqnyyxydnwbpi0gx873aqbm0k2eta4itmjklrexf1m9zrnxm1z5wvqm1y34hla8 \
16ggbizi8xlawcmme6umw0y6r8gxjdydy1br59p994q0lvx2ihf1epwzlek4vuklvvtsnzu8fdbl8mizej3hsclc206x7bmqjfl62z07z4z7zx 27 \
-20g3gpeh9eeirrt7uog15o844aajf11xuhlbvmwua3rta2sq33oubicdfg2dg5rzdfgkd59mzi6etx1ro5luxre0q4i2u7ercsvi2p74efwlwoqu88lq8 \
3cuyxixu822xw1g4npnfmzfu7h1c6fju557uk1427lu3l2x1tpttxjvzq26tdfo3a7ta0fvry1vmyj1on5oz6m2eh2gy77q87nkdrwf6w5wsdcymm5nc5 7hydfl @68,1 8cw2qar4kq1 \
8m1eb3xvw5xc 1830o65fohh4rnjvtt 8qjl8g7o6vt5ifn4zk @11,1 4x91px8w4xj96qf9rouuqhw9a5n0m51f5s @u,1 2bcsfckapb0ddfmdtjgsopl13s62vfqs01vc2k8t4vi3iww @q,1 \
bycigfnlxzspmkic5ji4p8u2kg2hywc6lqcy7ljxbgxqu773in9ef5f07nuv1ygpml0b022q0g0p6te7m7t8rpebdtvfrx68sfexhc @g,1 \
f1nqv6le57m11e98h4ylicdufkdgi27yl8dsidx0jstxaxx95miwa8tcnz2h5y4ql4vp8lntm0q7wf15j517o9uhj1uvdhur3gmywrvrl2f1otzwg @f,1 \
8ykgzll10z79xvf6kbzfhcams1eco92kqn2ee4us21sges6cjxca65gzowdxayxkhtxb7w0u2zg2nhcr0h2n0l2yfbpkj6u5m4ec6il0lqj5pqzbpdlcuch6o \
5h7zdetx7dpdyyld04e0iim9y9sl7kvcggiazrw6bykp80qpns40h8jog6zx3325ze2adzjnk9jpqeeyl3iwi3az3hloxvluay75x3uc3re0cwr59m9ijke9mw93 \
cr4bduq1ev97swarlfo61jbbztdsc3wqffdyt4eu2w9wx63zex4vx3ybueqg30ibie1nhcjqpgz568fvb3ltsdmaapejrtryaxbk2xwmid3ary2y5zun275ctj552ry8 @cw,6 -2x0a0n 0 60hp 0 \
-fwyx @cw,7 -113env 0 1fzbc3 @g,1 10ncj9 @14,1 @cw,4 0 1 @cw,4 20763p @e,1 @cw,4 -gnah56n30x oiv82j94b5 i0b4xiudj4 0 2lz9e81t5y7r9yl7 2te93rii4f2z7728 \
7txs6o5fhun9tvrl e2z9itkim3evzzb4 dt66c0wbw74k59gz b9l0f220hobwss8w 489g3j9lafw1el53 afx1kw78nsv13ucs b5cnyx @e,1 @cm,4 @110,4 5t b4 @pt,4 1h 2s 1g 2 \
agqvrt @110,5 mc3zt @18,1 2 dp6c4j 0 @ct,5 @py,5 3efqp @8k,2 14n2ht @9,2 99jdt 0 1 oyee5 0 1 1mw4r @95,2 q6add @ct,2 204nz @2h,1 4 18hq5r @16,2 18htwh \
@pp,d 6 @js,4 @k1,3 @kd,2 44ud87 @p1,3 @9,3 @kg,6 @kd,4 15 @lj,7 @o,2 @pv,3 89oqfj 0 1 e @9,2 @8q,4 @x,a @3,6 t @9,6 5 0 1 7gkuj @o,2 5dhfqp @12o,6 @x,a \
ai0cb 5yc1s -1xxoul @3d,1 3ltb8h 0 1lt0g9 0 cztp1 @3d,1 1tt2l @g5,1 -3q4ut @9e,3 @c,1 1ra0t04 i -nl4t7z41 1326pwigw r cqrps54vef7z t2ibph2kpfr4 10 8sn \
302ifjek1s 19 1cf15daki21oif68frxf24xn33ktklf 6qtpjvsrp79uoxzjkuoyoitt0bb8wu0w j 43rvini6qbpwkh xbmrgf8y4nhsw s ld2t3r5t62duebnbd 4yk2ju44kr4lwc9a8 11 \
-uzyagtpiuav 2ha19x22adkay64n4 1a -7gds0x6sb56qme7284do86hsn1pw7ejy1s4v fxnxlcuenbudfm49dobqz41bvh4ac8x7zny8 t 6zdfhorwwjqtn9pq5hqu10nv \
2ffpdjvtmmgoy4aegs6isc3q8 12 -4f5bx7eql3svawoeycisic0t hhjh3z5xboxsf9a3cu3r9mcg 1b 3ip1pe6vnz2jmmkicvyj30fwsdrivxnb77ejmme0sxjj \
a56pxa1dn6twidjfal617bv22sb1yrnl67tr7sg6wmew 1k -n7z2y60wf2pu3ab5si68 1mqrvddc5tz6odvh5uf1n 13 -mbkevw5cl98dnbk6iryw7hwq5yur3sovuffjd \
1ev8lr3fazp2w377o31eoz6ixh2eqfn69p2srd 1c g6wg1oyt467zph6zy3iiascmogge3gw1qhy93mjq8vmjxbz35qhg3b39c \
nltg4ubxyyzpex66knrt89yu2w6j6nj2ptzhk0lipakh09z35k9argpq1 1l 4gy19au9fuff6f2jh44lf01gtkzg2qzq8pgjk @6,1 23 -156rhqiw2akbwuotlswjbynm9ta492abagod1c 0 1d \
5otpbz37ttm242vkewf6v87jodo5w966mpny85cbavvu8ncr2phn0ou7b087g72e85wpm 12iq9wourbvnxg5ztuym30qqy5h9yupqnm0tpv4mwgnwbj29qxz9jqy08ekljaikwbrps7 1m \
-3bog841u9x36ujv579whmcrcg10htpqwb0gyaddc0c5ehfwq8 gln3rz01bjjswe11dr7cdk615zpyiaima4wfhhq25lgc53gcb 24 \
-4xfou6ipr9uy2dffljsi3n3d9p197nbe3xt6n245yzm8vuqrk 0 1n \
4h3yvzvtq9pihqmmc63k3hwub8pd9xywtqb0zror9arhfz4irfemfdj7luiokvw2flj4cm4tyenagj7xnw8fdiq2fkqkh7fpvr9xjq4g \
c1zxncv7y4jb0zxvfzj038m7d2wuhsqok4syhnjqn7u69s16lr87tkvgk8wuz1ydg2cdz0w2mc150b1u5myjp99jjciobw2urotgkfct 1w \
-8h1bupotpfh6iyua7dgsdtwgb6d1mgmm88qiigemavf3d4nt5sci4bryy7hdentzf3kt3f09knlcd23b4p96gsai2wye01ne2fod83cw 0 25 \
-kbui5me1iigvsxjgc51vb1sdrps7t703e1ktqy5b126v4qsje4unp7lytpucxglo23e7p4ywg6127cuc1ilrso2wthsf09zlrd69s 0 1x \
-69tbphbskv9s9t179qvfeyhnbnkx2gi4b7zk1jcigw6zc3si7v40g16f3kgjj9gtjg7z2kgznizsxsidcup4tmr0elvio7yhh5jtjiybzjpl8tcc \
78cim1kjho5jok4hobs2vz1hn7brai3rwmb0pt46igt05wbi27r1qz5mq8ym2w8g4kfg8utowk253lbuy1ip876ttce6kiq1abtusy9uaqcwdadb 26 \
1d9oerlr5n0w5x4jf42bwpiw0oghgt3evyvirprfnk1inz47mc99cb8y11ngxqsrzfsdy0t60vlxblnaes37txbcu4apyxqodumg9nij7ol59h1c \
1g2i4epphxmpjb83j9k0kslwbu9juwf5kx9ejk81aw5stz9i0fy7jsmq58zq0kuhmihhndd4zb7mmbgrsepc8u8kd2h8ii57ggrkk6urnqvdo99v 27 \
-5tef5v4qxs1w60imms5diwa5f64swel0qzuea95on0x96ry54l7v9ogwhqiffyksegxpu7mnxx45q56y13mjz8xc5qivf30sxr6t3ed7q8mq4k3ltwe2cqo \
a3rye7baqsdxwgczomy448fztpos0c7rqfb9bs69q60fpn9en0twslmz5t92g8lntxc8mt3e65st3qbzqqfsy1q7hnttzl1tuj2ffvh8b4oozbu2zxt00yd fti791 @2d,1 1hzejzys6buv \
1m50ney55evi8 @18,1 9g6qrwku13iwihjqu01z4 @11,1 ms4fduurqi1xrylnbza608vaj3ynch5sjxe5fk 1dsxbbx03ymnep63459m14oi3hz5vivjuuepagh66gsd0fad0x \
imybyss2d32kijbgjsoznwsi8fzddvh89i2yioa0z7020bl0cg @q,1 \
5m5dt2kd0q7i1ofvtdj9cblx4xs1dwtl6vtqvhm12j8hq6v7lz5y7uah02geyvbhq6pzu8khndwg9ek6t4uj2cpj24vi9rh5d99v49khs @g,1 \
ibgnzalrle1e9kl15q0rgtzn0xfxrxba7ti0np0w1g0pwzfnc9rymg3ln9rwopfto7dvyyydlbkp7xp2evawlrzve0pgt7lpq4dnn4ybrhi9ax4yi2o @f,1 \
rgzztit3ojdxukzhxan123efly9nzd3m15crpqotdi1vbmntmxfonnasevddl3k49on2362ogsaiqjmhffdcjyix2o2nto25cth8c5asuj8sn7uoufhed16rvuo \
1mw4hk50oqczw3pt11c0tdgxsx3i4nmxtqbwxvmp2cdj92dwcsezwbfp4jqvnavb0rh58uide4lq45z4romjtwqwpxnp06v1dyyepzqo6m32ajqyvhee709hpqaizn \
3u6uh0hm99wjucly92haersnb0qeuwm23mzro4bvbx5d44pu54mgbfptg14ob7a9sgq2tno2e8e8hq4lkqv47z7jnx1n7lwmx93o8a1i214iqrg7s9cru3l6vnqw0zjrpc @yx,4 -7ru0x 7fx28 \
-epn27 @8k,1 -6yhwz @31,1 -6ud0x @xr,3 0 1 -g7qck5 @6,1 -2bqc8h 0 -s28f tro8w 18l413 @7f,1 @yx,a @9e,e 1gp3zqqg05v55nqb 14k3n3t01rmsha0w @9e,4 @yx,6 97 \
b4 @yx,4 7v 8w 2p 5k 33 2 w7823 @xx,2 @85,2 3 @95,3 7k3f3 @1n,1 2 1w55eb @ig,2 2vvtd @9,1 6 @hp,4 @9h,2 5mruf @6,2 p7mcb @l,2 6gyb ilsnk 1 gp5gr @6,2 \
rh1a7 0 1 6v9eb @u,1 b 13gy81 @i,2 26ze7p @ah,2 2vvql 0 2 @z6,d @k7,e 3 @az,2 x @9,2 33 @6,2 22f6k3 @2f,2 1f @9,2 j @r,3 @o1,2 7 @r,6 @kg,3 @16,5 @ka,12 \
a 1 0 9 @f,a @1i,5 @2r,6 @mg,3 h 0 1 h @i,2 7hvpz9 0 1 6y93f @2u,2 35 @f,2 v @x,3 @dz,2 @2x,9 @n7,6 @30,18 @3,3 4 @1g2,9 @d2,3 7 @e8,2 gjdgrv @6,2 3b 0 \
@5c,4 3 @i,2 @14i,d @14f,p @3,3 32xv3t @3e,1 -11b071 @37,1 -2nlt2r @30,1 30twd @3w,1 8wm1n @6,1 a0xfl @6,1 -zk4d @3z,1 m 9 @c,1 t1epqk i -gbnu20r w9kcli8 \
r d92hdd1altl o0ggvmpi41s 10 -1vuv17 3c2ace5jik8w j agwqi7zz 50g5287o8 s -58qa3b4yb3a9 3qajjps62a1ds 11 -5gqcrnjidw5d ingpqkwube6ww t xlt06ajrf0a337j76p9 \
12f1f9s8a7ut84ckx8v4 12 -a94vhavap48mh7s5kx3 2o1lk6gkpjn12avgb45s 1k -3wew9n1w8ux0aps pt6ufnt49d6jshp 13 aw5m01y9vs4n1xe8nxv78s389fl13c \
5tu6br1w12c48dtd9suv9on9pz6l8wh 1l 1q9xjy72g64nj3gxbeutg9ysbm3gg0 8e60gx71hdg0c2m4pmu1tsagvnaxh5 23 -2xh044t7hl3xkt3xmhoxl07xlwdhxc 0 1d \
-51u9cndzavz7pxqe24zxwftr5q8n1uxp7w9mdtfqmdxc gju9a8rqtf1tryeeh92a4yu9qer50st9ac8a0coqboa1 1m -1pxebsryu1ahx0al5pauqj2ofot1jg64yftlacpzvouo 0 24 \
var06cg2datksp3bryrp68o20uu4luq51swrhr17nk0 0 1n -2meyuquefor6huiaqh4q04w0afjpm5c0t6kr457a7rlei40 2mcp2xpu17pehui6enzhea0ae8dxme2bhrdhump78lpkonn5 1w \
-7odqlfmnx4r2s3xryz7xvj5jzwu05z6pkiiogg4iat26pmsyr jd5tbp4vwyxp3vebcd86jhy4t5yyffx4x89pwbq7hkeyu6oyy 25 \
-7tfnze0hqn4fd2sgi2ra0eys939e54f0uo28n4vh846lkk78l 0 1x -qxyyj7davzn74dpd85ssv01d2ukwv62wy4np9ibdwneovox0wzn33hh4w \
tonrztl6jjrgza4z99fdngelynqzw9zo6ae6ooaidc2lswjafcwrhbiip 26 w6w82jknbgfx8c0kna775l0vzb9qlhk95wsem9m3g7kzhmuggw3lc4qo0 0 27 \
-5ak3m34a5cq6zljso6609e32u9ie9qfx9e55q8ul76dfoy459o782vtvmds9puxmo0 8vhykjjlw0e82ruuvscq4b6h07tph0r0we5qjh9f46hnm7bmfbcmc4haxp8k754ic1 1g9qhj @1x,1 \
4ieiyelb qoiar58c4hz4 @15,1 2k3vfjphqlln12ww @11,1 1ap89t7ajwyocteosp55581kd3bskxs @x,1 7eyewqczh1xe7iiacjrcx2p1fstlch917uqo4ttoah8n4 \
9okwnukfyhgujxp5o6m39qz2ekzh7pykgm4uy5v3qs7hf3chh",
  "3sv20v2z5vm9xnn4ssipk8r52v4s1kl1ir541s6ojvod122rcw @j,1 1zonflan7idpskj8tq3guofjn5cutbuzw8kea4tuf955qihkvfea8bp4jcw @f,1 \
n57v4jzw6mkmzroc55livn2szjozwliyusn6affqc2w9w516j48q3fkwfcet5x1ilzo3r4 fcbcwmldr15ketzzep6qh7fcx5jdumihqfkzedjks3vi3r1i34xnmrvn0rvz9o2zeba393ug7 \
xpp91460wye66g9wiw0bp3fp12j2o8mk6grjb4ek14kl8w0zwbob68ngygd982rnlfx68l5200glc @nd,4 -ek73nl @2l,1 1ad4g5 0 14z8n7 0 4hil8t @nd,5 -dfy1fv @c,1 2qnus7 0 \
2mqhf7 0 8puoeb 0 @dx,2 2cjd 3fgg 1i7ycv @109,3 @e7,2 k0k61 @7o,1 -1jawfz @1i,1 -df1dgb @a,1 @109,8 7teokpckqr3cn5y7p @4,1 @109,2 6a184p @47,1 @dp,4 \
@dz,4 2v 5k 5v 0 @a,2 1h 2s 14 2 918ja5 @dh,4 6 k7dlt1 @n4,4 6 rjgp9 @na,5 hv0v @dn,2 vlmwh @9,2 8jy1p 0 1 op95v 0 1 yc5pz 0 1 4aipv @1z,1 7 c0gt @5l,1 4 \
19hwmd @13,2 bdi2f @1og,2 @dt,b 9 1 gjdgxq @9n,4 2s2n0w 89oqgv 1 5hm3fu 0 @md,5 @f,2 1 @n4,3 @10o,5 4 0 1 9rsyvt 0 1 6rki1h 0 @ma,4 @vu,8 w 1 @16,2 \
gjdgxh @10,2 @i,3 @f,5 7v0msf @3v,1 -26qpat @2s,1 1cv5od @2c,1 1gbt5l @4,1 b2dul @4,1 b041l @4,1 -xot7 @4n,1 q 9 @c,1 xz2cee i -4kvkrw19 8dzou7wg r \
3xgd7ltm9b8v 7sxmp4g9bj0g 10 -u18zojug3r flv9e8win20w 19 1tf12l2lucqvo52bc1x7uafq07kz izu3q5qo9hqoum8e6k00qxudme8ow j cba42g3bnq5ix 2egf94ms87ha8 s \
dvbzic5qmsm8rlsfz 28fefunikdpchjgu8 11 -3a455ukniuxex12m9 4gusvpb14reoz2xog 1a -20hq0v5vmq6fiu52etza7aky0tbbxfz6tz 5frud47swzdv0vmaymjgj6kmoxk7640j0g t \
28xbt7efzlirfc8bwt5z7af iy53jr1dyktk7mbk7ibvzbe 12 owom1k0jq63nqzmr29d6ux 3154vykdr4rrpp6642xkyg8 1b snmklyyxhdp45kvkx277e4po4ni3qza3jf2ujmlx \
2k8vdcjpljfcpoymmz8ulat3zw3q6z32momdb4szt 1k -iqld15fouzqca4izw8w 14qjiiqz3krnjwnpma91 13 f26snx54ffec9f0wq35k5mgncvj3l5ako5l \
vpmnag09hhbt4xd3pgmiymrbrw3cufkurq5 1c 2c1zybrn2b52a0ja49xslrej2qb2xbq2e60ficqfhcsyeqaju2kg 8tl6f9yjj3hdejlcy0tqivsrj9fbl9ekvjhiyehbw7xsol5boxxn 1l \
2dxh92902cxsq95cwdz8gsto6vggs5gqo 1aywytpe970a32z6j2gbb9adqd92dodp07 23 -5equ6tazpkfba20itr71p4ph7f1isxjklc 94serrxrsd1ylku9ph676t0o4krgnqnv1d 1d \
-r2cxda90cniwk8u54gb3giu28r3crzlbng0z87jsyejk8weed63l8pya3bqs6x89g8 15vjbf0btwnnghl5ml15va0myuzb3o0uv8fh73uc650qnk3js2mvjvola0pcwtbk19l 1m \
rlp7lf7wbi1shrz2vgq4daybywy04yc6ogoj1mmo9zel6r88 761wu79liau3bgm1wl3tzmhr6j1a0mcq9sqrntnfw8jf81f4j 24 2xgsnqyimvybz1mk46miz3nqhl749vulue1fafxbmcas7z2io 0 \
1n 3bep10nql415bnql80wqm36zcrcssj56kdfn0njoszcq4p3k18ueu6y9tx77fqei1y6usbjddovnw416zt1vclfyh2zhy4ydlhc \
9kv7p7z3oh1x0b2nyhrw2fkfxaxi8fegya3cxxxlsp1nynywcb20mmmxnmjq8mbihva8ykkmukphomsa6dub7cab9xvtrpxgn05 1w \
-6n4dp7opikotdr41jojrz7vijeaj741gw9l7d0z371ru1ob0mi898t64fb0rlh9fxj9mt0215ewujpv4slyl5uevnaduhgrn11c 0 25 \
-p3tt7somqelneq4acvouikhspshwax2tp2jfq28fscwjl6h21kg9ycvgr8zr6l25mcl59tpr9if61hky72gb2vbczaxb8lxc 0 1x \
-c2np877s24anoms0yb86rdrksrkb1xdvz7142dbztxfzgf2ponbponabmpk0xi077kr4ffq5dha87fww3tky92nnk5movp3bupxvkjyi71 \
dm7ntesz58zlexib9rqrqnc2a06pw5k8s0cfoseln9kuw3sl79dh7c283bgbmptrdvxmb7kik9ewvbdoi05rfmb9l7ego5vn9021i72sl2 26 \
23tna9jxmwc3vs2ahl7pkidbponrjsdi21go09b2ek8t4907dct6favgnphfqjfbdpwj2ihgzg9szivhoh7uv39ma2bey4mha39wm67pu8o \
22w64zrfdavfrs4apzql8kkccj10yeulca1weac8b1yopwkv8lxk4mcc8i8zryy1omdmwpnmu3fs0s8l8r0vovwpyqmpjowc1vib8a2xd7t 27 \
-mpkzj0cg1om9hois98bb07lpzi3wueqc72169sq6ssdhid7bkf8ahhyj99m4lpyr8jwq62mf4h6qy0nk5gwpy2z16z8khprlxoyk0ng45g609v6uo \
12372kw0ok0i2cc8sihenmie46daz8tlx36k86l8f02pd4v3na9ezwx8svrss6djhk3dmt5z0r2huy9dp0aw833sdvh1nnejjnoja52nwk8c4mpcw1 4w4db 2dqf4 9q5bdkk9x8p @1y,1 @18,1 \
9t1kv9daqcnczijhy2v4 @y,1 21phjh5uigh01d9k0qan8x3zl2w4wl4wcn4 li5qilssiwi9ydu5prbhyvh9jl3u1v26te8azgybopm9o49dl \
705dc4mybkjynnj58p99ivzcd73hbode2saxvh09s9lv9rlv5s @q,1 \
4g3hk3fkm96m4s0thrdmbkkazp90kmc7wg9688labptd0i5mmf2golejyec4y0n9ngv5ezyl77zn017qlbu94l761bjkitew28lc @g,1 \
i718rsiyjlqny45whcphpyse11dcg87rvuaeb8dl3izfvsl9a8igz5zi5591hf5jbz8rlaw86u2g6uj590bw0re8b36llv8cjhl74x96qkgtts @f,1 \
2vgenpwedwripw801nrxnb0bg1m7u4v3gmkkl8gurz1mwgirb0tbdvb8tt6s1vl8g7clm35zytb5i9adu6kfix4jipvirafvyi67tfqvnlo40qx8ztxdkw \
1y1oxxgw5mxwtigs8lao1yacjjmw3cdntj7w44jypz3nehd2w9m2weae1dflwdnwamwxbwb9ydhnmp1pp95in3f4uvn18g6gohcojp8rf5iv4x0xv3caqmofr \
4f5qm0s4czq89ikvx79rjzk7kuekmw62cpvtkhxcv8hhcgm0lxtbwdb6vr20pd4rjbigp7eyjgiyv3qasahnpqo6qwyhuhwde6ae7kt5fveqihiyshzki3q8ncge8 @8e,6 -2qnus7 0 2h5cf @eu,1 \
2h03mn @17h,3 @8e,4 -1ad4g5 0 1u4zi3 0 6pc6s5 @8e,5 0 @vr,3 @8e,2 2sglmp @i,1 @8e,4 @1la,8 zqf81h2gw6yxft rozkmnftnkjri8 @1la,2 4nzk73 @18,1 @8e,4 97 b4 \
@1wr,4 @8,2 @vr,4 3s 0 @g1,2 2 qbse1b 0 1 2t 0 3 @5h,4 @18q,2 ns9x5 @18z,4 6 j70yr @8n,5 85un @18q,2 19xuyz @9,2 2au05 @hg,2 n1gst @6,2 3a4ir @i7,2 d4ict \
@61,1 7 abb yakg 4 6mh1 16v7k 1 19zhtv @9t,3 @i,1 3 @8q,b 3 @1vl,6 @1ur,3 8 @9,2 a @6,2 g9j4yn @6,2 9ubuv 0 1 1a 0 @jy,4 1 @1vr,2 @1vl,9 1 0 @1vo,7 \
@1j7,z @3,f b 1 gjdgxw 4 @f,a 89oqgy 1 3 @f,1 1 1 44ud8h @20,4 7 @c,2 h 0 1 3p @f,2 44ud3t @f,2 8h @6,2 1p 0 1 r 0 @1c5,4 5 @o,2 7 @f,2 3 @6,2 5 @16,5 \
@1c,3 @mv,4 @f,2 @2f,d @r,3 @3i,11 4 1 gjdgxv @9,4 3 0 @1os,4 d 0 1 19 0 1 ddk26p 0 1 35tel8 0 1 1q 0 1 m 0 @1b8,4 @1f8,6 @1b2,6 @1pm,c @6i,1e @3,6 \
fhzt1v @9w,1 -28xukz @9v,1 h5yj7 @bz,1 5w0td @ch,1 hsavz @6,1 fx29 ntc74 -29wzx @c,1 q 9 2dtsnz 1v3zh78 i -1jn2wzw3h 2aup4sgzk r 4frmei151dv b3k5jdr18u8 \
10 h3cwlt0mr 7nk3ti68b28 19 1nk77vh5y0q84wu485iwcosf9wr hagg6c19xkaju820t1qaz0o2iakg j 1hn19m0bxa1ojr 8r2tokk41xtj4 s 4gxzx7xbcdyeoi6ln tb6w16faeaxri5j4 \
11 -8udapplkdvdd50kw9 ga7tsnkhry2ra32m8 1a -pz6mqy52hesw384lk3lmxnwapz8bhca9 1tr4i5c1wq57xti3pbypxx60ll82x29kw t cv006hy22fycvs3pjvwcg1 \
8tak3g837p9odujafwhxaxg 12 3eogpqhvir1obcu1f6chol8z ohdbtl2gxe6vqgtl069sicwg 1b 7vuk7i056s5ioe0ckicb30xvepwhc7vv0by49wp9 \
ybqrptsm2hw5az4ujg3trcx715x41y9zy1vn33c8 1k -1wxz4hry19dbmaj8dm874 4khgcm8getkmjqhhkeb91 13 320i1bytnyfo6l9fvohuhpf0c9hon8r3mwq0j \
790px93l95facmqgcyhfx5amnr2tj4tgdq4lw 1c cdtd60dfxrn1h880ez5mnzhthqj6wf7aebr8ncsciaq0z6bjfa7s0 pex65jzukhgufrbck7u7vdbtjfvedtcupvt68d5dgsh0lpxve4dpd 1l \
n9r18mnnexkol0ejenvt8iqljqynmg0wu0w d1u3gnkv22kbfjbm8x9snnxj6r52r8o7vwmp 23 -aox3kl1wkgnxw6i3jggk3kao6q7xqvuqxp8g 0 1d \
-1qck16otd1o7eyuqj6c5ov2yc7ic3r0qnezb3k3r50zalvn0b379lvtp480tyojt5 3d0ku5yap4ofb9c5ba0wfpcyziwcno6b5ln42jstlitbbv29p03wy8q9ej6cxyg9k 1m \
wuf1mszm6jwjllrkb26gtelpxcvujdddl5pjdkxd3ss6f3 7rnh4l5l3vpxls93rwmthmz2hxg0uufeftnwu7v9jjt4t2j 24 240dqc8pdg3kdmzehw6vt178wu7hbcpznbcn647z920fzfw 0 1n \
14ebvafkz56fmptliim5zbkq0rkxzxo4isqyzamsl0op17xb2a84jj13sdbiklpq4zmfq64tnwoss9jmtekt6ehcj4mubf9c \
2t5d8avm8qukj0epzh5bimaw1eyheb78q77htpov4ykzxvbw5wy0ato0dzgz6a2dobnqtlijf4f6cbs6o3jbdll9gxd519kt 1w \
-2295ntrbyqkjl6wuz8rgmynoen8217ewt2z9f5obwm7g12xqlzmkn3fnama2xtep4a0mm3dydn3p2dymmp6d9v3s4psiv5kw 0 25 \
-8aaqevhqhja96ah1fnxymveqww7atvqf21ynlxmse5o3mjqhtkl5diescbfoo3mnszyjtjtawvqdt9zzalgnj1jaqsp34 0 1x \
-4b5rpd50wnm1n5tvuyoap23hjemvshmxeamm2knv01m2h42r65a7m43aiu1k0utxo75du37edfvpvaz9fyatlxqy9213pgqq1d283xs \
53u8bhwpxkwma5dt5aoqkw0ageaxxs8pxeszhshd2nlqi58ntvl7mnr1n5xshqd6pgs3hu9nr6362ih8dq4fpn1v8dsuyappifj2lvf 26 \
4vrsozru80ul027p07tjjkzug3soy5mxwpn3zupioh92pjv18coj70lfmo2xiz5q3vd66lfi4dwl7i0vaxkn227xw6jwwr7gj63bc24 0 27 \
-k27wofk7l4pdfyuybkoqsyq0okwa7bq0ah228esds1zaadwydmlzajehs3rlldqlm864zu6qut7vd1rzjd36mddw8yiykr4tmjk09hptiuds \
100l4i3njf48yms4l3byvljo8qtklqtsee8tztdku28p10haybslr6eatwk72awilxco4t79lnyv7kyt4vj0lldqufifwb9xs3278lmhh3hkj grzvat @29,1 zg2ftb9gf1z 1pnryroe6x3wg \
@18,1 othkd603p3vzt8xon9yww @11,1 5qo9ih8zs5eaw0rg36qfnq9ecw8kp2r5oak1s @u,1 2otxj127jkt7v67f8xiu742iehr172j8g0kkylhfcakh01ds @q,1 \
1haqjtnrrqhuo3m0gkznlxjx2tamzqcxi84msk5bfktyf2z63wvfilbn7vmvwtda3p14zotsl4jwln0qitocwnb7h12oo07wg @j,1 \
11y6xt3b1ez8io1695g5nzehg8224d4smxiefws2g812ugtqyidhknic8l2i1io67n3jgzzz4whr5ggem5rt6gcy2eah0eefjsi4ma14zy8 @f,1 \
2skbi9jkdvruz64d0jiet97nzr3095qdx3jkqzq6f44felblnaq5n66kw3z9vm46yz4ns1uagcfwneuieu3ycsp4h57egig6noyr6na382jfa97uo \
btch4lkhk8rmpy1qr7mu4aq99vjntdnxj3eh9fesu4cdruk1sfuyov6bkoow5l7e2cpcvr1xg9hj6um70n5sf626ypaa8tzb4ldgi5452y7gkqi3lnz \
rd33aja7oiqfbqxmukose7epla8bh6av8nmnn0ftbg7kipgfm9edapuxoam3jdp5akiuvv7hkdkzwhwzkfolnyot5mptaxpldbr61wodidkw48kcwz49vr4 97 b4 0 @21o,3 @12r,2 -2lcjaj \
@33,1 jtae9 @dr,1 @133,4 @12r,2 @21o,1 0 -hvxm3 @g,1 6kgdqh @6,1 @gc,2 @12r,4 @gc,2 @gg,2 @ge,e 5e2veov6knb0j03 3ugxv59749uqtj4 @ge,4 @g4,4 @1c7,4 5b \
@gi,3 @8,2 2p 5k 39 0 @ge,3 9euqgd 0 1 @12u,6 11bh4t 0 2 ayxv91 0 @gq,3 6 fsrb @1pa,4 4 b14hl @i,2 erdv3 @ft,2 34l0b 0 1 8o30h 0 1 pgqub @c,2 cqdg1 @c,1 \
b 14fb79 0 1 28v8an @1c,2 1 @12u,d 6 @2bw,9 @2b5,4 0 1 e @f,2 g @9,2 1u5hta @g5,2 ha @9,2 @gh,i @ge,1b a @dt,2 8 @f,a @ek,6 @ez,3 @f8,3 0 1 b 0 1 x 0 1 \
9tk703 @eq,2 1ogbf7 @i,2 1j @i,2 8 @6,2 4 0 @g5,7 @rm,4 @g2,i @fw,11 4 @ud,5 1 @tm,3 2 0 @fw,4 1n @f,2 89oqeg @c,2 15 @6,2 9 @6,2 9 @u4,5 2 @9,2 3 @10,3 \
@6,2 @13,4 @19,6 @3,p 7yfwwh @8k,1 -fh879 @97,1 -2mv2eh @8i,1 ab53p @4,1 969xh @8,1 b93th @6,1 -7litx 0 m 9 @c,1 10bgwew i -mjbb6703 18u5r4lq8 r \
94vc5pph5s43 gon5k02312ww 10 -oht1fru9 30461fum58g j 4te6diete8f6d 2zs3pvrhpwhs s 1ux7lrp0iddzyz6uj 143tjsl5wnai0xz4 11 -czbr837jbt91vlz i1pwb2bnovq40w t \
5haz85pwfay1lptbfjm18t 9f4nfzj8gesidcvufki7f5 12 hf2kw3q26daxmn6l00vi2f 1oafd8pti489nz39ern8iow 1k -1ik3fz9qfwf8rgek45c 5miytt1tclq8ftl9911 13 \
1gzzc7n4p116zpq30av4h3vdu6bbaevzd3qv 5nighewn809m44ov3r5hz3gxdypa4d7v0ag4 1l a720kvinj1pruaelmvy5zjfv8ogk3cx651c 1evm4cq5t02ej167rxsdhrv8chobj3ayr2m1 23 \
-jml4rzelymle6fi6u4hlutjtdl6ciiuojr4 0 1d -1dqim081wjbizd0nwu66mf8i6a8x6alxf9r3zuqxpti8wutc opsl79m8fuvkk5thvcglsn1p6ztmfsqwvse3ihnkfizn115 1m \
iae4b7wneshl9j4g1juxa9b37vj8uz75mpkpfvz7fp5fadc 0 24 12tkxvs5c4mwivv705p1l3kak6sk4jx998fyje509sio1erk 0 1n \
5lqvsoxpr2qwsje9205cbs0jl3vmcc30mkze76qi5a85d8akmog0 gi5er7xbnykr4cvfsh0kc8sxaho3eg20ggmblrle561fryupypxh 1w \
-bwj8hlux0vcucm21npt2s5txw17p8hewhdmu59werj807rnklt2q 0 25 -dd5g25crcfqk0g9cqs1968e91inr6pmz9cxv3dtoq3zdlp83nxa 0 1x \
-1e59sr0yegqi4amt9hsk8pzvqp90uig9okin5n1151zi4zv7oc1bmlr2prjak9 1kd6fox4ilrdcuam9byfi56c4kgrrj8i9c00wos5q7o5pq1t7fp2chjs32h46v 26 \
1nten59oawlmwfedi661sbmk9vg9j24lcfyq66x95yllbc9xuozsd2f123bgi0 0 27 -itrwl38coazxt5jnwglwy6jtyfx4cu0yugs74yuoydyjicskmj11s5z8vj96rsfnwqq8 \
w5f0gzc73so4vmpyuld3haugw4b18xd99kohttmdqdli07k75e8tylmcyln4gm4fxn7n 4jfm1v @dp,1 3hpr38d47 1c1uon1lubr4 @15,1 ukazvouiclpwv83uz28 @11,1 \
9tfody1ycto0mprgrxlff2ndax2tg9x2ibcw @x,1 22kd50kgah77v7eaj4e6stv0i6j3jv21gql2l1uya3tv9uscg @q,1 bcrkgec9uyho11bjz2ns7eev1gva2hnttwvdghw1aq1vv1ovc62gw \
@j,1 1qp1cr61f2uuvi4f8d7yx3w69nhb8ljjt24eyrcuvhddtryqdrolis8i79ok8g00 @f,1 2dncld416vylvm2xp6ysx7jx8vlvx1oesyhkq8kr7ebu0hhs784jklsnp259pvboo2j5h77r4 \
riryxb4k7xlqa92xw12nx5h5epwxntufiv3l3xx15c45dp12g2kuq02lbfp8b5shcp8j919fv2l \
1p2dlvmi1bmcry7pm4wlvfi3og96v2s6tsnfxpk9tq85yd9794h2hiag7darexb7ic762588y33jhkhs @1gw,4 -5kuhz 5yc1s 1djue7 @2n,1 7lnw1 0 4jkm35 0 @v7,4 -eha4dn @a,1 \
fsik1 @33,1 1iex5z @4,1 239h3f @14,1 @1h2,2 @ed,2 1ehb21 @23o,3 @8,2 1y925p @3h,1 -fgv27d @8,1 -dmnm15 0 -77imoultqsh cog1e0d4mw1 afhnsau40lc 0 \
109i6w6xgegngxcqz 15xr6aw30ot758irk 30sikoksd7dyes28x 5torvigf3g1zq6lts 87e1k44y0s9mmmghb 0 2xbhlz2kudbdyp8sg 51biygyna0b9cmrqv 2ggk9n @ex,1 @e7,4 @eh,4 \
2v @1he,3 @8,2 5t b4 r 2 wgtz7 @23f,5 596b 0 2 5bcnin @239,4 6 1nt2n @f,5 e870t @dz,2 3exhj @1cb,2 8hbhj @6,2 4o0a9 @eq,2 favor @ek,2 7nfg7 @r,1 7 11fhz \
0 4 951ux @i,2 kkyz 3pyj4 @13c,c a 32z1wn @d2,2 dgef14 0 1c 2 0 @1ay,2 @tv,3 @c,1 11 dpo8ra 0 1 2tp86h 0 wckreh @1h,1 -jsmd7 @1a,1 1jph1b @1f,1 1gyeq1 \
@6,1 kf41h 0 ay83n 0 -7bb5d 0 q 9 @c,1 yvz9zn i -25qivwkd 4b24see8 r 4fc8m1ucslft 80ht0edtvbwg 10 -mc9gwq253 1lp5svod69kw 19 1foxzi7bory7yev4fv1hnjgv4565 \
ji8mat7emomyry70nxl1tafozs6gw j 6ic68fz9nfjo3 16brfdupbudwg s d5wnmkk5pkyeq4arx 26r0ybquapm268e0w 11 -3r1pgpskoktffv9z 3xr1pscbc2wib7wg 1a \
-1n1mwoattzb1yymqyqcjjt75wl2f87011v 5bovrp1q0k1np4nzywl00dy2oqdfmvq5ds t cdl2zsgq249uj0sixrj47j 1gvro3qntnvyiey8odjysjq 12 1ops64qywqab4ielymu9z7d \
4p8254rpu4fv8j1kkekoxr4 1b 2yrln4uqtd4aufl7mdszyixzu3lw5kjm8bykpkup eaw8o0gknt95tkxmgetiybp67mbgi7vtpex7nola 1k -18lxon8z81en5xdtrls 35oxf0mr3f63i5xnof7 \
13 6do5zcrly5bih1vuhqdcv0aw17i680oafuz bqulnqxix6y7gxg58c146jclwxgvwvm8g84 1c 10pto8n7qoj2by4zav6ce6i5bmicyu9h2ua3uwqk72k4tg4vll2o \
5putlh84uipphgdjglkmr9dnez4mt6k42j6oe90ldmpi3x5xpsop 1l bzh5na4x7iaevmpr325piwr1in4c61qq68 2xpnexqdqaqjv8d1b30a1mu5h8d7z7wk421 23 \
-1kv0thx0lwjadekp82x0p3wwxe0sz1o5dkw 0 1d -7fklwc4a9hy63c7smen7cmgzofnbtv44bwbuppklnma60049z0eb9liycdmbiu5r4g \
99h0xmrt5wx72pt3pv2is38rbn2cg42esfa9qht2qdtm9ov4h375usxzygylnam717 1m 1fgowtai8gxg010puhd6hqs5aykye367bbmwfotvxkpgfolc \
6ulg3jymws1s69mr739i17xkcwqvmiubdl7ze5vjlcsuer5v 24 3pzb6sdbt28ji8o6oeppl638te5h1f6gxumo7er7rp2hoqv4 0 1n \
441hofm3p9b9xuwn1f0nsdthgpfqgim1lkfni6n3te961qkcgpuxxr0d0ynhmjdx16vd93r021guyjvfqhxq815hyp2p0d6osg \
bbdxjzb8utaq5ch8gzrr25ea4o9kppzalb01pvmdl59waupf1r8yzpfjiq4rkhe9jiji5f44qxyrj86q38byisxk4sl5rvayzp 1w \
-7zt7foxkq5x4kh6arwumk06p4c6asbrszlw3kkgh03gpn1epnf87dgy2ty87y1drb6ren88elzj1qnl5owbry0ewixef63ev40 0 25 \
-108crur1ao598v5amvdnouw59b4ozgl0qdq405vji9ozh8wffg1mptj3qbpstmigxyhtsxe5sxeonvoa954nl3b4y03r3aps 0 1x \
-aa3qmt0qjk7jui406o1atg00uyq1tk8xqc5m9y0n0izdgtfi4u9iz7eb6wp7h08tis1k2ec7isagvntfegqrq9m1992q7w9gqdzwi57ct9 \
bqprwkh7nmx16hjp2c7mcub2gysgdhaf693gjbrb8lvhuymfpiexd66bxx2fgm7tav7w2l1z08zuoy7nlxicxgtxsldzahjptcu6kqeo64 26 \
l511790jxf0ux4lp6lxg9chp208qts5qma8fnw07wu6p8rtkdyagu31gkex9kevtf90whs6hd27l9boqt8sgxkgn5bdbnausyy9fl7l90 \
l4vzttns6jngivl1x0dpubcq1qmf2nx5pnkmkdyrfhrw5bx6objo23wzw94dfie2cczsxgar0g6xnb6kw9x1o8p389p5x9zho1ibu4c0b 27 \
-p7p8tpjrswnt1gz8och966qjg5svyatdz03qpkv21v3u49kw98yn6k2he776u7pdpjkstpm0pqmg8on7rl0soyz25z0bcqzmcy86iay8tcorg2c0 \
177j2tcujlbmqp2td3rz7d3n6ehljmrlk09qzm0ch2mcswt678oxm4cx1ijsrcca2ieo4ui2nhi19f4v9fvyzft5shr2e3wb0x2wia6cl8qvm8oht @24,1 @2f,1 9iugym7hyqj g0zm0srnqnsw \
@18,1 lls9f0w7ogiroo6yk1s @11,1 osu3aydy2yi8wnphal0ghxvc3t2hk8m25ts @u,1 2zl8h57v9ybn5ojed3smq18tv6ydvdjley1eq305d24s2nyf4 @q,1 \
5nzgh6g5mwihsxtyc2s0bisj5raqueg4qru0j5btghku429zoqvh7vlln4oelq9tq9zjquhqqo282d34skhgivsckix1kaf0xds @g,1 \
4ar8rzfsjupgq6yrwkxrn6rsy3vh9xkeobhesohvrkjy9tuei6e1pgs4czl3e41zqe1gt49miox7zwae2mjt5pj2rjzrw83y68owyrsz6mw00 @f,1 \
3ay4p0donym5osle8ur90y6te0z1i9cx941iswwma5qbcg68klef4oyisboz25rlwi3rrm50l6tt60nin08zp9l7bcu1hxi9lkpajeyzkkw3wv3erm8lc \
1bw9d6po9wl9pxeo2d6gvd41go3823dicgnhv5gidkwgfd83u0zb3379xmy6rhunsc4a0c6g4xom6cj0j87xgtodlmbakcjepkgvhg78umtz3h5ysfm3j9h1 \
31fe8wvlie19lk8hbx14id5tcgi7jqaussnx14lu6qthee6rffrqvat96oxblmclr1ix4ceusyllxx3ynioccdxu7z0didd4w03x78ifmwam94sdbh2bm9oukqo0 @7b,6 -fsik1 @4n,1 -8cabr \
@37,1 2rbehz @s,1 @7b,6 -1djue7 0 60xq3 @e,1 3aece9 @e,1 @7b,4 ojbx @3t,1 @7b,4 2kqyl1 @i,1 @7b,1 0 @7b,2 @ls,8 2j69d4n3zm6ff5b @2ng,3 n2d3zp @16,3 @79,4 \
@4,2 @2yx,4 @1y3,4 1c 2 aamji7 @1o1,5 24t31 @120,2 cteab @11o,2 @7b,3 1j2h9 @7b,5 d0bfz @75,2 7u74x @75,2 1rfbh 0 1 5t095 @7w,2 1rg2n @1jy,2 5n13h @c,1 7 \
4aupp @i,1 4 2j0nhp 0 1 2j0cfz @2nm,f @268,2 4 0 1 8xaqly 0 1 7m2qbb @f,3 @2vc,2 2 @2w3,5 1 0 16 @1jj,9 5 0 1 2r88td @2j1,2 j @f,2 7 @f,5 @1wx,b u @1o,6 \
dgpkpd 0 1 32nw7v @hj,5 @ma,8 7wo61b @35,1 -jqzwl 0 2vypgn @30,1 b80od @35,1 9up0f @47,1 2b6ld @4,1 -ps51 @45,1 q 9 @c,1 1wben9u i -n7c70n9z 1665hh6io r \
5o2mm1u4ys5 baqo8ohndhc 10 sb7ybppir itwgegteygw 19 c446wj5hucjs1dyjdacc6gavavhb 48sdrivyinbgtfje7mxozclymp68lc j 3oqqewcmsq5lmp mzlrl3nj2skf4 s \
z33r19ccnk2hiv1t 65qapqiwm45z66ww 11 -mkpipcwroxvgs6r ps69ounvvglo5ts 1a -r1q8fvvinynk0m36fpt3zw60asw4kit4u1 2bah3ig05uw5axt8zz6oihjgmy0n5b99k3k t \
fw1pdzv6dm32qssqldgess 2npe5brx4fsx5uwn7mtwyix 12 asy203uduyysw9pbk0dq5j5 zg2kn109n6pm6439hsevgc8 1b sem8j7p1ux6f2kcyo665f7e3fvy2kyjdhsrvbm00j \
3zsx1dmftm94jeohlqnvsvs3olnqer7of5uqzv8n8o 1k -55ecav5lcqv9227o3v28 d8ahavmf8sa5rhh0rmhj 13 9itmwvozb1tggl021424pqx05dnkj75scjr \
gr3uddn2zqgz0cemjwfe931aogv81gr8stm 1c sipz961mwhzln1fdfxv1rye95erisgwm4c211v8h5tjukvg4fvs 39fzq6sseec7soc9qy6lisi4mtwspfvsk7x85jqjlaurrybz98o1 1l \
72bl6q9enwmx62ood0lwnvjtnt8g959yio 1ob6mxriaruhwfn296uc83wj2g34ejobohd 23 -10ty35i4zjg45d4ii318iffdv3tnluxfr40 0 1d \
-2o1x3icbtb1z7q6d67zt8og09egwhtli59iarjrjvmzxu6ommgap2q790t9lwx1r 3m745tkxac0p1cbuu9mzll8fm5dp8b5av1k6s3nvpudl36r1pc2dnnh53ii2ehrd 1m \
ju2l0zjlrzjlwgvfena5utrbbgkop1nsftjp00tmx1dko 2oa0lq91y2bkc7b1ie115f4qp5ox3qtkn0j518xydgorc1 24 1adsjt45eu4ukus4ecrlmvuzm7piofuhodw7iimigr6go0 0 1n \
6jw963i2q91b91fjebxwheiq8uwf8o34k1evykocccw369o6pfld3yeposywrjrdofvl9pjgnzmiixn6nmlhmbc4ilgbz56o \
h9zmc0uw5h2axia5zxurda8ubype9g74oc2ik4pj318w7lxvqo7pyy67nsds3nkqtke5au5kcnto8tm08y5mjjaytnl1o6sd 1w",
  "-cfc0fhe3fu0esa7zgawuak66r4epilg2tjxo5zperbqj1yezey4aty7zxfbu8ingn2twb7msgekfqvzrnehx576i6k8yf37k 0 25 \
-1iq7fzpck1uhenibz682ncxafsxyfq6fu97nl32k7g69q3g2ytqfoqx8p0ut4c6eb6owoat5yh31blnj306p34ymjqieio 0 1x \
-35kyfuq7syrnv78873d5v6fenmip1f1dep1r0097bpr40vdqm4rardpi6qyxh87t3ivsy12s9tde68qiwv4gkz9nxke5tmj2ibch2uxv \
3nrq7l569m4sn6a5ipltocqzebuvn0uegzxi63vj8pwsxz4kw5gz70evrccveok3fq7vokek5gqnidj8bqvri8vb8p7uqzxl7ygx04cd 26 \
3l7n1d4g6fqvuwsw9qf317gvhg5rb8h551jq6x56u1ovqx3hn08hilup6z9l2o6qlj9emj71hw5rfo7noxxdx2bjtywwxamvolg0wjl0 0 27 \
-2uvqsy9slnn2zn0utoldi9icbacat9w8sl39571mlnsw8oui1lkahyfc3rjguguz7z4902m2npx9qgtqa0tehjuzer2rlx92hi83zzl8wj0d4y0 \
50c7glglbpjytwaj7reiyh67z48izyzcc8eb0ktpqjpb4pbweof4ubqb03fkrm3lr2z646de9dg0wkpqa462zjcuz1gapz5wgjqliur1zcwdlmp 6txv4l @2b,1 118pwg6mzy1n 1qro6o821uwao \
13ovfwmv9qcuhagf2avgl 6iot1tlnd5jzcvlu61bsw @11,1 hybzduf2oo7bd44o9gdlr085iw0e00eoutc @u,1 13rwvls4jyvyymr7b416p72ufj6k5hio9y5z04lz4duob28 @q,1 \
8ukepb45fd7wb4usgclrp5beuh9dzpjn23tr8vi7j141m8gqwn9o51lotjkjb6gahfeyyxo40ktxxslbwvx4vxhm6y3awoz5s @j,1 \
q947fuybs17wzax9qbx263146a7n6ac4opqacnoxxkvdt2771bzp3fyodzhm3uwurmyzz8dus28u85smgv5llcvmezktglahdd11w3gwuf4 @f,1 \
dwkb6ywus9v97frf5ghywxygk548rk8wfp3hyue8p0ppti2pxbq2l31g4mczfipdfl80gz3fm37o5b6lubylfu1pbxvxdsv7e6cluc9xlg4cnso5zpc \
3c5tys1i9776eedcbhmstlwfgqglf275awmsncknu4goz6if0hkt1ltco4cjaukq0a0q9fd3nftdhly6spqgzg2fhnrkn9vqrui0x8q1j9zbafbvgrgrj \
7p3shrt31r6ohladdjkrxj8u80y2fvhcsmdi3vyjp3vjk4zx8yy39306318fx5pinznbai0kp5g9fdmbptlacugo1kk3vgxcu1voqco1g4snxw4c0onghczcw @ui,4 -gfmc6v @33,1 -2bqc8j 0 \
-37zr9 @6d,1 jdlbh @s,1 @9e,4 -feszlj @c,1 -1gqkc9 0 -slhl @a,1 1msiwf @1xl,3 @8w,2 @92,2 @4,2 @94,2 @92,e bpplckiznlh6hp 8nk472tp0m66cg @92,4 @8s,4 \
@94,4 1b 2s @8,4 5b b4 3p 0 @uu,3 7igghp 0 @8q,3 @uu,4 13258x 0 2 2bb19 4rgu8 1 1f @5d,1 @2jy,6 @i,4 a14y3 0 1 re4hf 0 1 5lzzn 0 1 1yeqt @1b8,2 2wu5x 0 1 \
kyuj evu4g b 26bd0f @l,2 26bi5z 0 2 @1t0,2 @ux,c 5 1 gjdgxx @c,7 @7h,4 5ighnb @6,4 b @i,2 9 @9,2 6 13owbv 1 gjdglt @9,2 4z 0 1 8 3b2ozl 1 6 @f,2 @l,3 \
@9b,4 @c,2 4 @1c,3 @f,2 @1c,4 @9,2 @158,1k @4f,3 7 @i,d @1x3,6 @56,3 @103,3 @4u,2 3 @6,2 v @4r,2 3d 0 1 lmq7z @i,2 e4ujpr @9,2 1l @u,2 l 0 @w9,4 7 0 \
@1zf,4 @3r,4 @1yr,5 1 0 @1yu,h @3,3 @1yx,p @1ew,8 @2nm,5 @2od,3 15 0 1 140ly7 0 1 7pofff @f,2 1d @21r,5 9 0 @2od,a @216,1b @3,6 1ohgp 2dqf4 -2233xj @17,1 \
-4lckf tro8w o65ld @1k,1 gyo4n @6,1 aklgv 0 -1svoj @1z,1 m 9 -19xho6 ducmy1 i -hzjwlfxf y6hvbkow r ds54sl3l5b qdgge1ircw 10 -235ttt 36gwo4y3o8ow j \
oda6fjib 9jfoeqtq8 s -7bsegva5r1r a81tr27e1fr4 11 -2ogk8426sbf1 4fqsjdbygvgn4 t 9ly5fmjij51j7wlagfn ceatk9qo2gbkke678w0 12 -9ajc8xicumdn93l0y57 \
2ouq1gm3lj60efbpy470 1k -3u9ikjxh2iiocn4 oseapmz2nuiqr8f 13 k4p4mqz25em81xji0jpufyc5tbwqlv68 j3p4yga74l1a5pqtv37mzt6v37sx4pal1 1l \
1brun129o73fmyoprgmp7ckc2zgs696o 5i2204otp82o8k34a3szf7jjly7r3y2h 23 -1wmzw6did3j83cg2zy8kvfx20ur4mww0 0 1d -h6zlrmsx2md54ste6vd281e3yxu3icufugdoi8epkto \
1pgxxpwmccun0wwv969qpinrs0otzp2vjhjdg5wvzpob 1m -5kirb02ojf3nwjtyaau3o9r72zdhb51xundegzj1fa6 0 24 1j3nphqxzvid0gdin0u6dfmv77b7e19ambv00cs15a8 0 1n \
-2xvcm92i4h1vuaysz7o1840y67y4rwt5nfu5811snftinri 3i1rxja2nw9ulhanztqxu908oo1nb6scomia8yyf5lrr1h5b 1w -qpsys55k15nzdpbchyhh4qrebvlcciiaji7se8u2b7ah846w \
1uixqp6bem175c4mnwp7uyr4l0ovawkyozvneqg5zyhn9s1st 25 -r1lzm7io6gksbzroobubvz4g0znjjwku41dnxt4l7i7mfqes 0 1x \
-728uht4tghfd301xjtn3gzqu7olmmxo2wbz0jahxwko6qqmj23cfutdgx 7ulfauno1h8pr3txquinrrp0519ti8rjk85y163v1okppeieumzb6bwyj 26 \
1mhgdy2kpycuypi5ne0g1zr8wo0g2vrwby7sieslh5qqctfbiytcoflqi0 1iy5z3yloacp09qtk7xmmedv0z8wqjpcsxl5m86r1bs0zxtkvygv68bepp 27 \
-fujgw1k3ebxreo95kxnpjtffv10gi3aes365qusa8hu9x7550hj2edegun5f1bsw r0qzjalnp3030tdesqryq98u8qoes0z6eu5fnvumskbukorspo8u904mxopzq58t @1s,1 @21,1 1xjn7nz \
bg39m3ermgw egkc8yegjwsxlvwr 1cp0u42p8tpt3hvcw @11,1 117kgpo4fjce4prt9it2ivxku1nvjyf40 @x,1 scgxsgkeh6eo6qbgtiopimqndo0iynzr6rnc6t65gni8 @n,1 \
s8m0xrrrvrue1fmgtekkgmb15n639a19ji2cguyajf7rm34zk aon5trq7q0gv1w7qxjjecsp16uqd5txhmj43blb99ag6zkr27pa27m7uzv \
qlnw6ilv840attoi7wmv3uicswnj9u9v8tyhzwkt3ninzj2lfx4z6780r9c @f,1 1ytlc2p0tntazw3bwdwmxyig5jhvtyxpstfvvo5psb6z6t2238iqvn7f0ugyttbozjk74 \
ijz7r6u6jpa1t7aygcus81bbxozk5epj8apa74hmal9x43qhr3jj0emm15bh687q7l6f6sh 1523khvln0ocpx1rngpzxbvbeqkiewi3vnq76hf1w2g6rw3mumz7j8xr86hlbes4ot47c5gug934 \
@fh,4 @2zo,4 ciyuz @4,1 2h80yd @4,1 @ov,4 @2zo,4 vbfhf @4,1 4e5y19 0 @ov,4 typvt @8,1 @ov,4 4cojpn @g,1 -3ufvut @3f,1 -ditkyd @1zf,9 gwjnm5zla7kfh3hp \
bst1np7okl77d7gg @1zf,2 p0srjz @ov,5 @ft,4 5t @1an,5 1h 2s 3f 2 4norsf @f8,8 8ppgh @ek,2 k2sk93 @6,2 2t 0 6 quqmt 0 @i,3 4 vkxp @om,2 ic9lj @6w,2 4l5xz 0 \
1 pbclp @l,2 347y5 @w0,2 fl3gv @1qy,2 78h83 @oy,2 2jfvqt 0 1 5pqql @o,1 2 @h8,3 @fq,b 4 @3ah,6 @3a2,6 1 1i4hwj 1 10 @f,2 fhvqes 0 1 5cthh @39z,2 7 0 1 i \
@c,2 a 0 @3a5,a @3a8,18 @3,c e @18q,a @1qv,5 5 0 @bn,4 l 0 1 11 @f,2 44ud3i @19z,2 6b @6,2 1l @l,2 n 0 @1o7,4 2 @1bh,6 @1qp,8 @1qm,d @1qj,14 @3,c @1x4,4 \
@63,6 2 @1g5,2 f8 @12l,2 1u5hqd @6,2 v @i,2 4 @9,2 7 @6,3 @x,3 @1gh,1d 36cxpp @98,1 -hqnhj @aa,1 12nahv 0 seqln @9b,1 56v39 @6,1 blkn9 @93,1 -1dw25 @jg,1 \
q 9 b1ife 4wflu9 i -3ptxefgb 724ekgio r h2ye9jkea57 wf5l1qd5340 10 -2lwd4q6nt eqiwh5fshs0 19 12yadsjut0i2ww1ti8do1a1ktc44zkn \
84juwr9vlp0ggp2f34x2nqj34wdjd3wg j 2wjocfzmwl6xx nnszvn80pmrk s 9lno6vawj27w8adoh 1yfpqi72lky2btkhs 11 -fzzqh6cffycch7ib z7uv93jash15ws8w 1a \
-rb3fftbwy8eoyhsuop20xdoi80g8fzu4c3wr 29pusngsscvl5t2bsc1ckdmmdwkdkhv7c9fr4 t evrt766poidahw82llmrybt 9fbsfquof7l4lk6cvszs78ao 12 mal6s26696ihbn6r71yrvkj \
4pnw7vfc7lskas36fwhw3m5c 1b n3863g8azk37j67hos34rahb9j3il5h2iyns2d7znl 20ofqw6258o90x0ncikrwjw9y3vzm4ualagltc1bf34 1k -af14uueh6qfg9137v28 \
mspomnnu4e8egvouaaf 13 6suitlwpfbhusu9nre6w4u2b67ing4r3dqp14 fobjf2alv14fc3991gtrxh45y6dkvhmka62wp 1c \
1mzna0899kgcztehlv577fhr21ujc8m6p57mel588214fmxz5sia8y00 3wpo57nl3pfg6796ei1q3xs4a04r5mkhpm9rvcuhwc7zh7d4zfj8irsj 1l h78f69msfg9ll45whbrh2wusew1pwm4rwf7k \
@6,1 23 -bbd7nxbtzx4kd4qqtbdxm70au9i7pohpj5kw0 0 1d -wv0hsxj50mn9mzcq4w7i4p9ut9vmdcvrsi459se616kcl1ig4hoy19m7zy7fk6bjcfwm97 \
1tp45qs13wihp5k5ezv5yghjfo6sy05gi20ybrpszdo32iu90kyze2n8mlt48k0lelvcvud 1m 1zkoqzx2robdifrr2s7edwxcheysu1xvf941s1sz1q97j3ikf4 \
sbar31dcz89tguo5jkf69ltuyng8iw4n9682e042hmtkik56j5 24 7z1xlza1yi8eit8xc8x8uc7mkjsa5wy180f7l7julb7skstp1c 0 1n \
11rbf4nmfhgioucm0p8x0jtm1qwr3esegy81gbioggt5uv7e1uk68rjpgw4aa7kz93ctlerpu9kfxjaua0llrzztgx05rp2sy1lb1r3fgg \
2w6lrruw70ixz9bc77aeyokx9becmf8982sddjent5ietg3qs0bqi3ru6e15nm8moxbc1q07397ngvioj49wmse29f95vv1bw302u8npu3 1w \
-21ar1yvaxgn9ib7pbhiyjh20ep2d4puoaaugrz8j32w3sfffhhf6x3vrwcb54qbedyp88zlgpp4ra619e3ed64jx3r13ea7ax7r644jqbk 0 25 \
-560p6hls40ac697z0t9k5i0zxbj5jzgwlzy6ps93b47rldiv070l7a1fxl7kdh7hyulpq7ms7brlc5ck8o3qnb2eh2ssdncl3kszny8 0 1x \
-42p04pdqdbuid7u6dhtxmpxfvlzbw48wdf0es2v7a4arx11e20lgkr3o0t62brbenohhdnma2jswgd9deiy8sy9qemm3zppqfujjit28haidvduhn \
4oxfmh5ztj05dfpf6ptudlizx4asti42pgdzyfpia61piiif2ktqnlew5dyn6ayf024ljtk916cyvylubr9lr4kco7lg98bfugkb2sp32r1qwjdq7 26 \
4fnu6qikcdbepdusihcfyfdlwn16b28uzs1uqap0flfkjzif21tufffvmmp4hr7dt2eq1gh1bsq2yvixxwni9opulwvoslnm04jwpn03jtcn53ls \
4kd2jx8r2gjlro1dswwxg5dmathbi03yqpobmswlohk5d5d20k9h6ezw94ttcy0elgnxm7cw51bn8pvyddvq13gvsf69z92dgzkqcg8u8ij7ouj7 27 \
-4vhqsdhrl4yovcr41i3be1b1ghm0ymkujw1dffeewwc4hci65vqkmro6z59ilg4fzcbbdx4d3zneywrli85cwqiewxbhz19c5ay4wn97ri22kt0a2inee0w \
8dogw9j834ytchuay904zps0prpsrp3iy25ybrac1lqk48oa5cy9obupykx96fqrq1piy179vbrx87p9kuju3iujgzj7nc0l8l8kseh9pjspoc2pjkg71rr yb18vr @2b,1 9kzbnfpdyv \
a4qhtshlu80 @18,1 4p33usdf6fbi2ztlakn4 @11,1 4wtk3zvr76l06xqm68j4vjr1zwlzmyhyrnw45c @u,1 7z65v1n91lfo6kh3ittdfdqxjqa3yijjfl5ja2ntfsihjvr588w @q,1 \
1bvv5300lcduzzjzrhnu60zqzrpsm9f84ax0ecf8blcnyqylw3tol7qc1wpiu7nwuxdtlzevr6uuzlp4e43cqhrj0o6wilsdg6ib6ryxzi8 @j,1 \
1kjdq0x618aj6u55mhsbq7vm1jpavsq8dqpjaxb8pu524n6cunx802v4gxgj58plbdr2yxxy72wkob275w0shgylpu3gxh3e8ntct1r2wpdmjio6iu8lc \
1mnra9uqklyrpfgw4nr0yy0g50e0ldvoomf5oab0cb85wtopz1invqaz1q2gs927e2byom8ex3afglhwv1xuuonxsawqhjc44o4o1itcvyukzqciysz5dce9 \
4gfhhbtxodebtowfz93tjls89p0re0tfak8u89qii1576mmv3hhbnvuukro798p9atijrhm4riz2qoklf7398hxds5bmz2fscwmm3gcysuk1uwm8rew43ed1jchs \
id28oqpapaz7kcdusk837kcl85hhyj76y9db3fk461zbrife7pj681pgylin3i20msrb0uelfx95hmeditf18b2afkapdzs98nwfqixtfkgwnwv6ij2pglpt2ib4h \
16g0i3udokd2dghekvoft8iw0rsf5z3ozkyf6f94yhig2ljz0nepuv54epwwaydike52278dw698v3pulo475xk9aa6gf6z7cnpiyo6kzzyn31d25j7uga8ot9bw2x6800 @fb,6 @323,2 -49gqh \
@2z,1 m7mk5 @35,1 @fb,6 @323,2 eea7r 0 bc47x tro8w @fb,4 0 1 @fb,4 i1och @q,1 @fb,4 @2sp,8 2xrsh6kxs03qfki1 2947a7m03j9kyk1s @2sp,2 mz5kpv @146,9 @323,4 \
@c,2 1h 2s 2z 2 1blv35 @2n7,3 @fb,5 hzg8p 0 2 1pthj7 @436,5 6bt5v @3ez,5 6e1ff @f8,2 a7539 @9,2 9dh49 @o,2 32ys1 @q4,2 7694x @9,2 sp0hj @r1,2 1r1zt @6,1 \
4 19dth3 @l,2 mow5b @6,2 @f8,d @1j4,5 @1ja,3 9 0 1 13 0 1 gjdgr1 0 1 1s @f,2 b 0 @1k1,1f @3,3 m @28c,7 @ae,6 @1s4,5 d @i,2 y 0 1 5tqvh 7clzj 1 3ffzyh \
@9,2 28 0 @ek,4 @bn,6 @229,6 @bq,c @hn,18 9 @2je,3 @3uj,6 c 0 1 29 0 1 gjdgsn 0 1 10 0 1 e 0 @kb,4 @3jz,6 @2c,15 foskjv @7n,1 -2jrn lfls 229rrz @4,1 2n51 \
qsi8 4wp9j @7s,1 2x46v 0 -2qk5j @23x,3 @c,1 xwcs1w i -2zaszdop 58bqzuhs r r5rrchbyb6p 1k28s8szpdkw 10 ogr3878dv hip8tr25ohs 19 \
6nou1ddrlllqh0ntf4yxmtiy9wzq9l 1e15lmo3l0lmoztnnugmffteiaw4jegw j aezd9sxtx9luf 28r8n66djai7s s 33u1mz1p9uu3jn7k3 o1g4eqrl7ie4ooow 11 -cz7f9p86ieqtm7nx \
u1t5ifghidznuuv4 1a -10ubq2hul8p911umd2d0slcwis0vtqnc3hep 32c4i43gs7diw57rc91i7tpvppsit9agmjnk t ao14g3dtvhqyly03baukt 84q559lcjoolzxcji7dbls 12 \
18sebgo3fyfsdip8i2p9k8j 9lkv2ptpb8n1ywvb0zp877k 1b lxsfeyfp5j147qtef5mn1vxx29yiw98dg1gyo66pox 253o6cwhvb68wgn0ec1pui7ikxaus5b83hih37nxaow 1k \
-3j3hba885wt0unpu7k0 827xpmyh2n1w1u09dvj 13 1gmhqkfknmy26b3sgjqcs0tncg6lugywmtq 3h4tn4hln8q9l8sthj2l9fa7lehpncab62t 1c \
16q7gpyjlmk67pdjc7s4q5ysg7qm72dnn48zasq9ju4y2v0d61reo 2h2bjn3zmy7i0dc4h7uz19zx7jx3x53g5h08hr1w46tpxxnywo1fd 1l uumhpamrlthogmfh3tlxnitw7wyvtwcg0 \
p0yq83iq8y1x1rd3i7puonn4a3jj2ggmtd 23 -jp4emhbz2yq8ij4s0mcr52ftrv5ae1ygao 0 1d -36f8pr2v8qq8jkfybglttomxgx1zrl5ac8hcsw7lk44b8035ssge7ujlrqsomd06oxf \
6ox7p1b5hk62g5tpz2o6a6cbnt2l2xf0zt4fy6analfj9rqpsf7ct166mga6w6cqzdm 1m azgzaiczjtra4lw6lewtx8yjztxid0w1j1uo6g0j25gkc0 \
3qzab8dac61l9f695d01wbljfln613fsbjf8h3h2ohxvgdt 24 xv1sr0kze3jl6aoccumm9e9zl5q5p5mohvgofmuqykeiyo 0 1n \
9mvy7u8rdrvvgm63dkhc0skzges7qbv3lmwxisynszjxoik9r9kht2sbp6z24x16qg0tjbq7ze3uhr3015zyzttn57q1eqr28000 \
pckujt054cadvys8rl2deyhojfvrm0oadp101apjs5b9dfuey9vnx4kk36npc3wku2itkqzmqn0gncoj2ndz0t4bql6ikp8dbnq1 1w \
-i4k5h70srmgolyfosthv2x2udoar3xzfohsjs75at43xqq4nufpdxepxey24b1grx2g6d973litn1cyv3h6fnm271d3b55k6myv4 0 25 \
-1ar7hbpoa60e73os1ph122kcknlh8f63zb8j9fhmd0ut0kq08vj7o0b5gnuc0tseh0bt5x5iv9lr18x36r67vdnz7dferi50jk 0 1x \
-eb25bxx6tr7n96cyaixumsu8igw7hzywgli2d99l791swemw7xnv0ylnk4kuz44mf7ek0e79yvw3jfee3j8jyt4gko7bim5sv23bttpvx2bi \
gpuz33bhpwvhthesc77zsuowcr1up26uvbn86gysv3jbgvkno9nir5egxh6rwwk49p895r0tammapa0dccl55j0pqt6y2c5inzblmj2zkjh1 26 \
fwu4x7ase8xtutxgpm9yri9307v9nci42mfceuqhrf6lhry2lcr2s0s41a5yasjm5iphorrv6vhrut02isvk1r2kyh3xdnho5wgkvtxrlao0 0 27 \
-q0dlecwwib6oze46i70bqw55381uj0gkebulvnvylc3ab5nzmu2eesnkgitzntrz4c0yqz57xrt48eleh6iehjkexm3kly4p99b8mg8aknsnz8tes00 \
19r86p5j6rawb1bs7t4k7sqwgbsfcm1c9dg7xkn8113xzwl8u52fes0otu008liltquxvcnw2ok1w2mrpjw4fhb481qvgwq0zlzkxfw0x1m7pnkp5007 8h370h @2d,1 ejawyy9mwun \
fkmfug1x1rsw @18,1 1fiydsoq70gvmafvv3sw @11,1 9j7j9y6us47rxal7vbb5st3eqviu67lwwzk @u,1 12yyfm454c6ulw52dbjc67ihebjcv4qgeowmxuyc04cgyeww @q,1 \
c5nijl16zbcyuo5cwr4kyg06ycf2s9pz37phm4izq96zh5tna4xs1ox82d91nkf6d7l99h2qliu2c9urz6n0ahljudsth613em2gw @j,1 \
5clcjhrdd4toih0g6ec5f5mly0f070ijfce4l596jh8bvb5yv8a7an977c3tvdn9br0rbw4ryxls73quwibu9bmq2ihgmlr4gxtw8h2ffxczwcu8 @f,1 \
3j0nijo431x2egm5drjv97fiqwhvaom3e61cv9mura8rhtcws7sga3x6r7a26bpu694xu8p2ax5nslwx32dkvjfhmb3jm544xckdut45x6jr516wpakan400 \
44vow67cx36gm8b17mlpcvfyhy9xuxd5riehme33ys0cpuuvsupyi0jieb8d2nn8e1sctrtvgesuq69gzu1s3p3syc41iuycm1v6yoa06nuwizjube3uxmw0dtt \
9nmv0fbvk9rwj980e0yodemj11erg3gnwv5yjs2cn23vcum6c7d45vykbk3x857jkx3123a6s9kryjg62xf64wtkaxwjvkmmdm5lox4dtom2j3titupespqwb5v96v4 @193,4 -432ypd @m,1 \
-dx35n @b8,1 -1kgpv9 @b4,1 2dlgnn 0 @eb,4 -7n8gfd @37,1 -26yks3 @a,1 -5e717 0 1r2px 4ng5w @193,4 0 @36o,3 @e1,2 @dz,e f3vqhciysnhh82th @3g2,3 @dz,2 \
@193,6 @36o,4 @3t4,4 2p 5k 1t 2 53dsl1 @1i5,5 gttz9 @t7,2 6f80r evu4g 1 1knu3 @1c,1 @3g2,7 4ckih @l,2 rc43h @9,2 5s5sx 0 1 fir99 0 1 6nigb @dw,2 db0ez \
@23r,2 fvt0x @139,2 13ou7x @10,2 sbwp @1j8,2 @2ss,d @40x,b 9 @1h8,2 gjdgvh @f,2 p @8q,5 @3fe,h @3,3 10 @9,7 @3h5,6 @1c,2 b @9,2 1wdw1 @3hn,2 3z57js \
@32i,2 @9,3 @46u,3 @r,4 @1i,j @3,3 j @bn,6 6 0 1 52ahp 8dvob 1 6jus0o @c,2 @14r,4 @b5,d 1a9s9f @j1,1 -fea2p @4d,1 -i0ti1 @4l,1 1bajfh @4w,1 revr @jl,1 \
5xv6b @4,1 -975n evu4g m 9 -101n02 f24vqr i -c72lysh7 ilawysw0 r pp0su1r73 1s1iws4xb4 10 -102lsh 4m1aczm3ot1c j 1dnu3s7st pw4yjulb4 s -6l7bdpdm4n9 \
8o65oo9cqjj4 11 -3b7wduz60f2x j9pomtwsazegw t 2cv6y612mh4ub0ghu1si 2uvklq3n99nkqzy7tbt7 12 -g3p6an2ao3n1nwizq119 6cm5sa03olge3zw1d68vk 1k \
-9nlvihwxlqb02kg 1p3ji917y5isxwg7 13 2ebwe5an2vpkjgqdo78f4rc775t7461 1qlqan9yxlfo58ne9pl790qiectempns 1l bub3rskxmronue23pa9x5ul1hvpxc0 \
1kccv6jru8hpbwzgfxtvq49gk4c2d8p 23 -1hk7pl2r5jvfp5shg3v53eajcw9vk0 4c0zmnoamt1y5b19j7u4s0q733p3sd 1d -auvkgpijmwaxhsj1khborzy4gs8oc1slzc2394fbwg \
w7p7k2oxe765c478j9r8apqyox25ftw7wjdxuw5wqv 1m -3hcbxmwsbod7onl5jglav21d3u9l07d290rv87zl80 0 24 1regegvqm04ndz5iqpvus2er661pgbg4c27yvk6280 0 1n \
-ua9prhiil3g0ofzge8xqs75eh4ywla3fkpbiwjx181q1k0 xpsnr33mtmovdn43st9fnt4p1uwv6iyd7az9ypan7stzh2p 1w -dvzqt11zb01dko52osymcak102fj1f9553sxq8knwrfb5gr 0 25 \
-e8pvv845lqhsjg5sxv1uozfhjqzsy0y5q7kvu92lyrlohpo 0 1x -2nk6q5zhd6wdozbky5mztkkqw65ac4dwz7h50p2vxqaohw8g4ddeg41g70 \
319onl6a8dgnolbmh4v3kdycbc8lhlt0kfhasi5y4x6uwiokcgnhaxipkn 26 3847dt5vhtf4et7skm9d07obw1d0binxuqanrtfgvn23mqaaobp215bd00 0 27 \
-ayfyuy3lmtkx3nqpzw69jpfaf7s3owikjvs8s0qfyc4t05jipbu1uewum34rc9or jdv7ebjo7oh5uv5q13ricwu3lt85ubfj5f4qq4l1530v9oroibyiwloh3so71ais 30fdjr @27,1 15y29w5n \
6x1xjhf5j7k0 8j6t2rf4yprjig5f7 tdbu6dwnd6uotwbnk @11,1 8on7aewatdu3n5r6hsy3vuw9tkvgc1s @x,1 kn6cs96omw8ezrdpjwtkj6vuf7cewv3usziike4qcxs @q,1 \
esrblnu7fewfilje6t2wlm4ohuakc78x0aoh683nwax1qvb4 @j,1 745uqfkrtby6ivn3q5sgxr26pfgafwrxyf04brghjpbp5nz1t1d7ws5n6yo \
4ugsukvx1x4agpsfi9xvl87iwgb1gkuvscs6oj59a9r7tf6x4kzmq5f49y61rbmp cyz1fukbejhql3llwy2yupshlifccw2eoy9gnpxalr10ad9ynqhoeqm6qyrinc4lf99c \
gtvq3k4n2tbmhl6f30m6zorjoa7mxhut0h0bt2btu2o0kq78q2eihj6mawz7kywghz1nmzr 10til13imve4ilz2xq6deg2viklnwww6xpwbuz7dy3i8gx67r88sz2zq6p43jaik9kwtksne7uv4 \
@9t,4 @32u,4 qhwid 0 2y6667 @13f,5 @32u,4 14uyfj @a,1 4v8aqz @13f,3 @2e4,2 2fyvrn @439,5 5cvyzz @6,1 -ej7put 0 -19jukz @3t,1 @13f,8 86e9m34g7gvmbr1tf \
@32u,3 argd 6uww @9v,4 @a5,4 @1zl,4 @32u,4 1s 2 ix04tr @9q,4 3 @19w,2 3 kqo54r 0 1 d @98,1 6 iwelt @ak,5 7htt @4r1,2 yasjz @o,2 4b9cd @c,2 ndn0x @6,2 \
23v2j @p1,2 47q1l @32x,2 3iq1d @13c,2 2j3wmf 0 1 43kl qsi8 2 @1b5,2 @2dz,e @433,8 a 0 1 3opwju 0 1 cunkcq 0 @ja,4 @iv,9 @8k,b z @9,6 @l,3 @r,3 9 0 @1dq,4 \
gjdgu9 0 1 14 0 @pd,4 @1c,k @3,6 o @ak,3 @u,3 67b3sp @at,2 44r9bn @9,2 @b8,4 @b5,g uvgz4d @48,1 -251drt 0 qfj77 @43,1 qghqh @4q,1 46nq5 @4,1 74f9n @a,1 \
-9vse9 0 q 9 qfj77 gpafve i -19aiqk0a9 2ahc05o8w r 417fnoa5m04x 7o88k0c0oc8w 10 -k3rdb41o5l fcgh40o1cohs 19 9y0w6mrc4678u4n67dg9ps2vb5zj \
45f27fbmvd4yk06wjugysv9kfkz2m8 j 1rkakqeq7teseb dftemq3t07jeo s 28refw1z8a1882t51 f03ii0ki0mfn96gw 11 -2tcobog7z2wznd2e7 2i0l303f03qlvj2tc 1a \
-5fpqohfvh70bbb2kehxtosiyeqvwf1v70d ocgarbkq55wcx1sdy6bdmr1an63c18xiio t 8b3wwp50hx0xqtvmqia6zs1l ickv7zx1ez8cbgv5m1mlikne 12 33am2aerl830hbvta745tw2j \
7c8chlkeyshqizjnuf1u7fgk 1b 19gffomna7mafjt8bnqntff6vwmg1rzqp3vhzspl15 9xblrpuo3a8behupz9jw60sr68dl7p4usvgql2opb8 1k -1r8drbyn68to0vhuxwlxc \
5h8xfvqp4ohtvrvgbh0l5 13 54227oca9nk9w7yt29zcxeavz6a0owfwjkuhb bxjuloarfanhw447ozzhvkkpnofvmvvmqrbsa 1c \
5hkjjdj09iki6hcvj1a6eijcwiwqk7l9cgx6aooivir6dcory7olc 2bnb2pw1bryrxsacd81iz181v1afbr43jw3vtm5amrqsbq9s1voiqp 1l 6gqtt34cu0cql3qc94qirf4qu59s8scbbfuo \
16yduytvjj2cl7m0rp75dyggyrn6rhl5vh4s1 23 -i5dn17gc9jndoo6g87rl02vbzvvud570xn9c 0 1d -ciqe72bvje2ccoq3z1fzk1cr7yhzl2ayq4n798a4cclxv4gq5jqd1celp8y7pd7rk2 \
b5iszvz36w8gdfao2vuf0scung5pr3t5krdatvck6fmj05dtzw07wg684m9pn0u4v7 1m 20f136194pnys6w6jhf1srgfdpg6s9slcmxfvtl2tpnukwlc4 \
5q6x3qawu0o61dzf7gidii6gequbfsk6lhnkyyd6byg1k78wj 24 39xfmcuxl27zcgzyroucir61p6f3oogd46sforx4l707e5y6",
  "3w1ze2x81dd0pe947s71ph3perqpfhd131sx9h89qglrju1z 1n 1z9e1lrwfpim38hb4mmb94qaiddiy3mkd93u9tw9137lp03vg96gxxeeqzq9mdgogsdenl1k9xwvsu1b4jksakqn5j9xxlexyps \
5d6di3rjbr2jrjrvyrpdtbb53i5jgictm9hyd1miqlvsmzvifgdz9rnz2pdmypfcsce7krjcfzik7wiagcag9hvppyxhewzby05 1w \
-qsgamet4hjp2e3abj8t5bw6g856av86okvtlc8vniyrwwnpjmgu10yk8vl44a3t4gu0i7k7lpft2iif5zo93r1fe49791hhxuyo \
11k8miqcra9hucuf7rdxop75zoj2s7khrbuhojbdn696kgz4l06puwdntixngqxzhierh1crf3wlxjbk16e15uh601sidwevbm0z 25 \
-2whnil1qxepczyqt7n8j29onl0nc0va2jh80ugbk6qwtl7wzc3kh72wmdnxoymvabsijmvc3atqjnw7zmlfth0lsie4kz90xs 0 1x \
-24b382wgvj8trydogqc5cq4t21rvz05awf0bq67m96awi7p92mk6ymxdd8pxa79a83fzgsqckyyljh6i2h6prfuqjsk1n8grs6d2rxenb4t \
2gqz4nt2pbelvy23bgkug4ch01sp6o4szz8ztjgr4bk5nta9k1fvrdqnd1cdwt47vbx9bfu0r0wogi6nmyc47u34nexf3s9kqrp8q3w9lfa 26 \
2gdmtc1wo5ytky3adh26iz6tifvlx4tj1d058fcdcbrc69jptf73iaguam4hj2vnww7lsxzfpq7yhzc1s0eqpf5xicc8dz0zlovgxfjyykn 0 27 \
-detvgfsccqtlvdt0w2r0f44ywzvzg2sld3j1lbfuqvqlg5407deeu29qfo19t4d1nyu6q2vyqxpt82ak9dhnyern5mbfn1bxh0mjszrdnqg8yk31tj \
neism3zeaiz1imruuejffenmb1bmhhwisr2rtn9l1gvui0xpv5721zhp2ofy0fp2m3w0l8szw91b4kan1nna9cs15nnee2hloqoyc7ook9lqhxk05n 8cn7xp @2d,1 1czig2jwy9l 1x2250306328 \
@18,1 uhlbapvqh1an1f9q1wveo @11,1 6vu9kdi6873u1yo3z5tlimptyatr8fxmj5tkw @u,1 49p22h38lam8o0nj9ijbc159b1d910uk789spt594qqiq29zwg @n,1 \
iy92fxy921gzd641gbjeo92e1m8eqrbs1vjldtwrxenyamp0anlebsvfi4c86fcacrxb27oyyei9z5s0sgroxuwyc4mo15wqanls \
18dhkbwjcnpaxz11nqaf8268i0wclc2ehzmhwrqdk5s2twn4s0pxvovboio6yek3xnymnpx0digc893bth623x1kbpgpjw4sddumd1y4spn \
a6x0qdlc71g1k31t0ywk7om14gnhqvbnqa6b5hpj02uwp4vdby9h4boozkfr7xxd329idxb1jirkklqmfwf4kts3uf3gvqlmt7bzswlix20znk @f,1 \
1tjyqz11etm89klesj2croyd979rd2nlv7xv3dwbm1btawnd6lc0d54o74dc8aw5cmy3hk2n2hicj9wx8g9ztqn9xg3vxiek04h3568x0j43nhh85fm63nk \
26epgy9f7nuaiynuqatog4oiffj53h357toxzc8y53ev4p2agzo15t8q56nqqkzic12r9lgj9boxd9hmrzxdceukdl44r0y55imp8vv6kto52vkgx0gtgnkbhn \
4xt35puctx9g1b1fvam4rhfmxsuqzaroo4dlyvhj6c26asluy6ytgdtm9ih1v39qt2npv0dja92suy688xxnf89xpt3647xonxlgxqdau4qrhpwb6o2z1luiyic0lc @ae,6 @34u,2 -1237v @7m,1 \
8qm65 @7r,1 @ae,6 @34u,2 1aralt 0 7py3vt @ae,5 j4r71 @ae,5 1q0x7p @3v,1 @ae,1 @8,1 @ae,2 @1tm,8 nj6kv48rxd3z1v hb48e5ne18ccow @1tm,2 60s9if @zo,3 @34u,4 \
@22o,4 @3dg,4 1h 2s 1l 2 da0kwl @3d8,5 1ssb87 @3rd,4 6 qnw57 @kg,5 9jmsx @6,2 170pgf 0 1 8o4z1 0 1 lbf57 0 1 d7hv9 @u,2 qf0fp @yc,2 uv0v @y6,2 2jtf8d @l,2 \
2jsly3 @51i,k 5 0 1 6c1ko1 0 1 a7bw8z 0 @3l7,4 @jm,7 @7n,7 14 @k4,a @8e,3 @jy,2 @40o,3 gjdgup @r,2 @410,3 @3zu,4 @jy,j q @19,6 @u,3 48cgn @u,2 g6ofiz \
@a5,3 @42u,d @3,3 674zq1 @hm,1 -282cox @3p,1 lvnzl @3u,1 b2qfx @6,1 cxxxr @6,1 ugm3 @4u,1 -qc0n 0 q 9 7ajzv 5l92b3 i -34908q47 4ln0kdq8 r j13zllphibp \
1a8621xq356o 10 2c4wkitsbd yo4jjgakcw0 19 2ilq453tdbocx5axoczxru0hbvnz 11ia1hfjvqw450df2fv5kms1d10sg0 j 3nx9c5caaf57r nc340cdaqzgg s 2uvbz72z5kqq4cqf \
jjcw424tnwji2v4 11 -1h9antm9wld3ojs7 1mm2oc6egzpmi8lc 1a -ggvbwk0cfdioa1sjgor277xxstvutv6k5 1rerty7ca4rduy5f3ko98b3ye88pephuyo t 1au2ahnfuv6ggc4wyz5mfvu \
4ykq7hf8svoldovzwuny8fz 12 1ij6e6t7zk18jdspjel2oxa 0 1b bwfpy9h0n50sbng95vnnnu0ellcyd7ruejnnib51 2olfyf3ekkzdj1s7gzr7fsslj69xsblji0tu3yu52 1k \
-yfdjvqhoicsgw9v9gqo 2yn7rnsobhgvyhbmypp7 13 a6hw5olv1wiole1kzvg15v9h34v83onywcw l18c3ddx5u36cb52kgkibxc3u8vplicofir 1c \
14vyw8to6o248bv3ckocm3rvc45whcmbvxtpkesrr9ld9pps8t5s 86wx953dggjhjps9epe1w4bslmn7s7dmz3yea9snxptkrp82tg3r 1l 1gnmme5kjfhpvy5ghnmezwiz4oyazzrb4 \
82ryvtmc5p38hecw38yddi9tzio9tuy8t 23 -11ndue72ftd31s6m40fhwj2ajgve44gkjk 20ozpyel1f9t4cl80t8lcdkghvo2ggqk79 1d \
-7szd7h9161mib3fpx52avcezzz06n0ey3k36m0j4tlys8ikxkwfa7n6eoxdd0r2qp 7kripsma1syc87d03rzi6r441mej9whunu4bgfvn2coip8op8emfpx4o0q6ny7qie 1m \
q778g8497itsskfkacmrp1pylh0m0zju81g0nhz43vy7l7i 1y1afjcog56rwjs6meqoo1zx933sfq22e09jzek9cjmkp1yj 24 1hb0aivulof2plqbx5q83ajtp8y0sgecaz249ezfdk14729c 0 1n \
14sd0nmg8zphdibjzlgk9sug4qsw1c36nudu0e1d4mqgac4mgrz25bj0o6h6r6gpxh8pbwxj12ovzgf2bm6tq97wf6ywi1vk00 \
2saq4il0y62ecooj8xox3jz67ypc93ufym7poa3rilrpx9dkkyqi5hcjnjsmeb8lsbihd4g3iz604roicay2rbcbpwgbyqnibp 1w \
-22ob11k39i6fp0jb8sryorpv44lijm0wgejd9dxotgkdpi1oy5d8g587mbjhbk959653kut6b5lfy3901hjsumulj3hsnjdfr4 0 25 \
-95lt6358yuy2wrjo5hgibm6s6ankdmr7qy0741snk9u64uhehm4nn0mkg9e6e1fv1cyar47oqleiodtkqeubtt1crgowyrk 0 1x \
-2h6ozdv958k93rwmwbvfxpopci9dcpu810dubz7r254valukaby3idax7x94tnnxw6nj3f3xg0ea3l1q9t1kv6d4t3a62pp3p06htjyc1o \
2zjn3pmzn5lexcd9d7v3p0j4sku6vqvazi7cfrbljbfcu086cp95tpclo3uul47atwwow56gkojvqr4v2goklcadm5for1ms5jnjhie6lz 26 \
2v8fz68gjne3c76eignfphjd4p3xsxjnrb3o2q6h59n334bxr9rfm4elr79woj8z6fds271mo2t8l262066t9ztdgv05myt3v58uqbzhc0 0 27 \
-4cdo5kfd9qnnujgjn2vmnayaaakpttn5dza5s9czppqsfyy1rep0bx1373ghvyat0xwjab79s415kaw8us9ponpl9pkqnk9hazb7byyw4t2en9kao \
7yvjqz1nhfwcaev1spbt2vcsfcpusjwtk5su3ekl1awgdd5cddsvwcjzbile3dy61wcsnq817wi48w6jvy7x6awvpzh01qjrzlp6dx2bi04p16277 grr6x9 @6h,1 16j22jcgod 1xc932wl4ps \
@18,1 d8gglpb241ry0716sav4 @y,1 janc8zgq0jgafmkkcytjja58pcon06ults @u,1 1kg2brf13uf5m9zsyf947z0ftqvactvwp4yugsyorrn4kv400 @q,1 \
1lxmc0beimdxwu4gu7dhe18z24xje86uxt00j3bd2oqjscbf5txz0m6ic5aslfdbdji1bxgzn3y685165shhb76batz9c03wgsg @j,1 \
l60lmz49dx3ixxssu7gr879vfr9ucnzc3uqve18jcqpth2njih2y8riuokqorqk9vrbwo544mo4vlpwvzisrx59w9c23tdj1f4u5pl8db4iyo @f,1 \
mp2x2tza0doigse6pfgg964ee8963hu01bky8ysd24ddtuns1gelw7lu4959u0hms05y76kalr9g2zup271ym1bvq6oll6wu7riwpmeac9m521gyw7dhc \
2mepy0yk6hl9vkyt1ckmz1kpinqlo4lm0e55o9k1v3va8r3ng1rox00l69my9pzz4rbl35hik9fga1o88ro0798kb02pdy2v0ufk0qwsjh9ubfmz4xgcvrt7 \
61ydxu5bm5kofxn7hqxz8km9rgsv675giaiu7mubg84e854vuwyz9tea1l20zb8x8rs8n8w65n2s710ztmnm7g4shdz4vgnrs4fijiejxegaptxi373z6yvp2gao @2y9,4 @23f,2 @uc,2 -jv39f \
@37,1 45xb5 ilsnk @uo,4 @uc,2 @23f,1 @e,1 -5dok5 @c,1 1pswn 3pyj4 @9r,2 @9v,2 @9t,2 @416,4 @9t,e 1dni4lmu3hb4ux7 ym8gsbas2gopds @9t,4 @9j,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0392Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0392Rows : Rows :=
  SourceModel.build half0392Geometry HalfCapacityData.lines
def half0392 : Input :=
  mkInput 130 2 .bound
    (12633645199109134102130561284684901002418323525692256189657707045300078105451 /
      71750305533621634715850477895541411536138847716233125000000000000000000000000)
    half0392Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0393Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0393Rows : Rows :=
  SourceModel.build half0393Geometry HalfCapacityData.lines
def half0393 : Input :=
  mkInput 131 0 .bound
    (7072759102238072374227627881703619926037 / 35714285607142857000000000000000000000000)
    half0393Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0394Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0394Rows : Rows :=
  SourceModel.build half0394Geometry HalfCapacityData.lines
def half0394 : Input :=
  mkInput 131 1 .bound
    (262051954369110864043114969179980878577170498548625507269940862506590057497 /
      1550854013179450040134464547499187833826679043003750000000000000000000000000)
    half0394Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0395Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0395Rows : Rows :=
  SourceModel.build half0395Geometry HalfCapacityData.lines
def half0395 : Input :=
  mkInput 131 2 .bound
    (66551523609657747655213989095568129968427439999008693876668599507 / 387713504845716529804195762488150563799750000000000000000000000000)
    half0395Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0396Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0396Rows : Rows :=
  SourceModel.build half0396Geometry HalfCapacityData.lines
def half0396 : Input :=
  mkInput 132 0 .bound
    (8158530698441697936440168815117227 / 41666666500000000000000000000000000)
    half0396Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0397Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0397Rows : Rows :=
  SourceModel.build half0397Geometry HalfCapacityData.lines
def half0397 : Input :=
  mkInput 132 1 .bound
    (34627816194356818792016586585808155585120049571091055897023768384951 / 201856142771017990507157272851964895711856500000000000000000000000000)
    half0397Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0398Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0398Rows : Rows :=
  SourceModel.build half0398Geometry HalfCapacityData.lines
def half0398 : Input :=
  mkInput 132 2 .bound
    (3051777792241604956838685731551074451792328025080029221760882315630266142093421 /
      17435324523635247521876694940504216762021726609526789625000000000000000000000000)
    half0398Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0399Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0399Rows : Rows :=
  SourceModel.build half0399Geometry HalfCapacityData.lines
def half0399 : Input :=
  mkInput 133 0 .bound
    (14964170612651485391987669756718114934077160593611 / 77160493904320986882716050000000000000000000000000)
    half0399Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0400Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0400Rows : Rows :=
  SourceModel.build half0400Geometry HalfCapacityData.lines
def half0400 : Input :=
  mkInput 133 1 .bound
    (13501792649376713057230833200231490310288350771208365640031107 / 77490330673724340006830962714176588750000000000000000000000000)
    half0400Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0401Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0401Rows : Rows :=
  SourceModel.build half0401Geometry HalfCapacityData.lines
def half0401 : Input :=
  mkInput 133 2 .bound
    (1529045373760015769230053223179288390655488269434280544876186989692127 / 8717662131052690749028523813336805314977675312500000000000000000000000)
    half0401Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0402Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0402Rows : Rows :=
  SourceModel.build half0402Geometry HalfCapacityData.lines
def half0402 : Input :=
  mkInput 134 0 .bound
    (1649424451061447401478544380575301 / 8333333375000000000000000000000000)
    half0402Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0403Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0403Rows : Rows :=
  SourceModel.build half0403Geometry HalfCapacityData.lines
def half0403 : Input :=
  mkInput 134 1 .bound
    (675903204420756178989289586309609385163450245077767117147605609854995444260258893 /
      3976548799460764929118427668354357489471690198851544244100000000000000000000000000)
    half0403Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0404Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0404Rows : Rows :=
  SourceModel.build half0404Geometry HalfCapacityData.lines
def half0404 : Input :=
  mkInput 134 2 .bound
    (51051048828186489986382314725170485775578165376226436081825460428572650607632942581 /
      298241156977145785596848630571684358934968840159861227461250000000000000000000000000)
    half0404Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0405Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0405Rows : Rows :=
  SourceModel.build half0405Geometry HalfCapacityData.lines
def half0405 : Input :=
  mkInput 135 0 .bound
    (8121644690763849818563349937134380961856439 / 41666666375000000500000000000000000000000000)
    half0405Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0406Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0406Rows : Rows :=
  SourceModel.build half0406Geometry HalfCapacityData.lines
def half0406 : Input :=
  mkInput 135 1 .bound
    (19894274188464994346959412389476548568298293370379838359326906542669303 / 116235495313173534644140360770718255519821402500000000000000000000000000)
    half0406Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0407Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0407Rows : Rows :=
  SourceModel.build half0407Geometry HalfCapacityData.lines
def half0407 : Input :=
  mkInput 135 2 .bound
    (235934763252454703843569031524600875441906142250749438389919 / 1362134714787656503473989363203822646484375000000000000000000)
    half0407Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0392, half0392Geometry⟩,
  ⟨half0393, half0393Geometry⟩,
  ⟨half0394, half0394Geometry⟩,
  ⟨half0395, half0395Geometry⟩,
  ⟨half0396, half0396Geometry⟩,
  ⟨half0397, half0397Geometry⟩,
  ⟨half0398, half0398Geometry⟩,
  ⟨half0399, half0399Geometry⟩,
  ⟨half0400, half0400Geometry⟩,
  ⟨half0401, half0401Geometry⟩,
  ⟨half0402, half0402Geometry⟩,
  ⟨half0403, half0403Geometry⟩,
  ⟨half0404, half0404Geometry⟩,
  ⟨half0405, half0405Geometry⟩,
  ⟨half0406, half0406Geometry⟩,
  ⟨half0407, half0407Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0392_accepted : GramData.Row.Accepts ⟨half0392, half0392Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0392_check : half0392.check = true := half0392_accepted.1
theorem half0392_source_check : SourceModel.check half0392Geometry HalfCapacityData.lines half0392Rows = true := half0392_accepted.2.1
theorem half0392_box_check : SourceModel.checkBox half0392Geometry half0392 = true := half0392_accepted.2.2.1
theorem half0392_geometry_check : SourceModel.checkGeometry half0392Geometry = true := half0392_accepted.2.2.2.1
theorem half0392_role_check : RoleBinding.checkInput PartitionData.boxes half0392 = true := half0392_accepted.2.2.2.2
theorem half0392_source_rows : half0392Rows = SourceModel.build half0392Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0392_source_check

private theorem half0393_accepted : GramData.Row.Accepts ⟨half0393, half0393Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0393_check : half0393.check = true := half0393_accepted.1
theorem half0393_source_check : SourceModel.check half0393Geometry HalfCapacityData.lines half0393Rows = true := half0393_accepted.2.1
theorem half0393_box_check : SourceModel.checkBox half0393Geometry half0393 = true := half0393_accepted.2.2.1
theorem half0393_geometry_check : SourceModel.checkGeometry half0393Geometry = true := half0393_accepted.2.2.2.1
theorem half0393_role_check : RoleBinding.checkInput PartitionData.boxes half0393 = true := half0393_accepted.2.2.2.2
theorem half0393_source_rows : half0393Rows = SourceModel.build half0393Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0393_source_check

private theorem half0394_accepted : GramData.Row.Accepts ⟨half0394, half0394Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0394_check : half0394.check = true := half0394_accepted.1
theorem half0394_source_check : SourceModel.check half0394Geometry HalfCapacityData.lines half0394Rows = true := half0394_accepted.2.1
theorem half0394_box_check : SourceModel.checkBox half0394Geometry half0394 = true := half0394_accepted.2.2.1
theorem half0394_geometry_check : SourceModel.checkGeometry half0394Geometry = true := half0394_accepted.2.2.2.1
theorem half0394_role_check : RoleBinding.checkInput PartitionData.boxes half0394 = true := half0394_accepted.2.2.2.2
theorem half0394_source_rows : half0394Rows = SourceModel.build half0394Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0394_source_check

private theorem half0395_accepted : GramData.Row.Accepts ⟨half0395, half0395Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0395_check : half0395.check = true := half0395_accepted.1
theorem half0395_source_check : SourceModel.check half0395Geometry HalfCapacityData.lines half0395Rows = true := half0395_accepted.2.1
theorem half0395_box_check : SourceModel.checkBox half0395Geometry half0395 = true := half0395_accepted.2.2.1
theorem half0395_geometry_check : SourceModel.checkGeometry half0395Geometry = true := half0395_accepted.2.2.2.1
theorem half0395_role_check : RoleBinding.checkInput PartitionData.boxes half0395 = true := half0395_accepted.2.2.2.2
theorem half0395_source_rows : half0395Rows = SourceModel.build half0395Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0395_source_check

private theorem half0396_accepted : GramData.Row.Accepts ⟨half0396, half0396Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0396_check : half0396.check = true := half0396_accepted.1
theorem half0396_source_check : SourceModel.check half0396Geometry HalfCapacityData.lines half0396Rows = true := half0396_accepted.2.1
theorem half0396_box_check : SourceModel.checkBox half0396Geometry half0396 = true := half0396_accepted.2.2.1
theorem half0396_geometry_check : SourceModel.checkGeometry half0396Geometry = true := half0396_accepted.2.2.2.1
theorem half0396_role_check : RoleBinding.checkInput PartitionData.boxes half0396 = true := half0396_accepted.2.2.2.2
theorem half0396_source_rows : half0396Rows = SourceModel.build half0396Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0396_source_check

private theorem half0397_accepted : GramData.Row.Accepts ⟨half0397, half0397Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0397_check : half0397.check = true := half0397_accepted.1
theorem half0397_source_check : SourceModel.check half0397Geometry HalfCapacityData.lines half0397Rows = true := half0397_accepted.2.1
theorem half0397_box_check : SourceModel.checkBox half0397Geometry half0397 = true := half0397_accepted.2.2.1
theorem half0397_geometry_check : SourceModel.checkGeometry half0397Geometry = true := half0397_accepted.2.2.2.1
theorem half0397_role_check : RoleBinding.checkInput PartitionData.boxes half0397 = true := half0397_accepted.2.2.2.2
theorem half0397_source_rows : half0397Rows = SourceModel.build half0397Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0397_source_check

private theorem half0398_accepted : GramData.Row.Accepts ⟨half0398, half0398Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0398_check : half0398.check = true := half0398_accepted.1
theorem half0398_source_check : SourceModel.check half0398Geometry HalfCapacityData.lines half0398Rows = true := half0398_accepted.2.1
theorem half0398_box_check : SourceModel.checkBox half0398Geometry half0398 = true := half0398_accepted.2.2.1
theorem half0398_geometry_check : SourceModel.checkGeometry half0398Geometry = true := half0398_accepted.2.2.2.1
theorem half0398_role_check : RoleBinding.checkInput PartitionData.boxes half0398 = true := half0398_accepted.2.2.2.2
theorem half0398_source_rows : half0398Rows = SourceModel.build half0398Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0398_source_check

private theorem half0399_accepted : GramData.Row.Accepts ⟨half0399, half0399Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0399_check : half0399.check = true := half0399_accepted.1
theorem half0399_source_check : SourceModel.check half0399Geometry HalfCapacityData.lines half0399Rows = true := half0399_accepted.2.1
theorem half0399_box_check : SourceModel.checkBox half0399Geometry half0399 = true := half0399_accepted.2.2.1
theorem half0399_geometry_check : SourceModel.checkGeometry half0399Geometry = true := half0399_accepted.2.2.2.1
theorem half0399_role_check : RoleBinding.checkInput PartitionData.boxes half0399 = true := half0399_accepted.2.2.2.2
theorem half0399_source_rows : half0399Rows = SourceModel.build half0399Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0399_source_check

private theorem half0400_accepted : GramData.Row.Accepts ⟨half0400, half0400Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0400_check : half0400.check = true := half0400_accepted.1
theorem half0400_source_check : SourceModel.check half0400Geometry HalfCapacityData.lines half0400Rows = true := half0400_accepted.2.1
theorem half0400_box_check : SourceModel.checkBox half0400Geometry half0400 = true := half0400_accepted.2.2.1
theorem half0400_geometry_check : SourceModel.checkGeometry half0400Geometry = true := half0400_accepted.2.2.2.1
theorem half0400_role_check : RoleBinding.checkInput PartitionData.boxes half0400 = true := half0400_accepted.2.2.2.2
theorem half0400_source_rows : half0400Rows = SourceModel.build half0400Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0400_source_check

private theorem half0401_accepted : GramData.Row.Accepts ⟨half0401, half0401Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0401_check : half0401.check = true := half0401_accepted.1
theorem half0401_source_check : SourceModel.check half0401Geometry HalfCapacityData.lines half0401Rows = true := half0401_accepted.2.1
theorem half0401_box_check : SourceModel.checkBox half0401Geometry half0401 = true := half0401_accepted.2.2.1
theorem half0401_geometry_check : SourceModel.checkGeometry half0401Geometry = true := half0401_accepted.2.2.2.1
theorem half0401_role_check : RoleBinding.checkInput PartitionData.boxes half0401 = true := half0401_accepted.2.2.2.2
theorem half0401_source_rows : half0401Rows = SourceModel.build half0401Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0401_source_check

private theorem half0402_accepted : GramData.Row.Accepts ⟨half0402, half0402Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0402_check : half0402.check = true := half0402_accepted.1
theorem half0402_source_check : SourceModel.check half0402Geometry HalfCapacityData.lines half0402Rows = true := half0402_accepted.2.1
theorem half0402_box_check : SourceModel.checkBox half0402Geometry half0402 = true := half0402_accepted.2.2.1
theorem half0402_geometry_check : SourceModel.checkGeometry half0402Geometry = true := half0402_accepted.2.2.2.1
theorem half0402_role_check : RoleBinding.checkInput PartitionData.boxes half0402 = true := half0402_accepted.2.2.2.2
theorem half0402_source_rows : half0402Rows = SourceModel.build half0402Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0402_source_check

private theorem half0403_accepted : GramData.Row.Accepts ⟨half0403, half0403Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0403_check : half0403.check = true := half0403_accepted.1
theorem half0403_source_check : SourceModel.check half0403Geometry HalfCapacityData.lines half0403Rows = true := half0403_accepted.2.1
theorem half0403_box_check : SourceModel.checkBox half0403Geometry half0403 = true := half0403_accepted.2.2.1
theorem half0403_geometry_check : SourceModel.checkGeometry half0403Geometry = true := half0403_accepted.2.2.2.1
theorem half0403_role_check : RoleBinding.checkInput PartitionData.boxes half0403 = true := half0403_accepted.2.2.2.2
theorem half0403_source_rows : half0403Rows = SourceModel.build half0403Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0403_source_check

private theorem half0404_accepted : GramData.Row.Accepts ⟨half0404, half0404Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0404_check : half0404.check = true := half0404_accepted.1
theorem half0404_source_check : SourceModel.check half0404Geometry HalfCapacityData.lines half0404Rows = true := half0404_accepted.2.1
theorem half0404_box_check : SourceModel.checkBox half0404Geometry half0404 = true := half0404_accepted.2.2.1
theorem half0404_geometry_check : SourceModel.checkGeometry half0404Geometry = true := half0404_accepted.2.2.2.1
theorem half0404_role_check : RoleBinding.checkInput PartitionData.boxes half0404 = true := half0404_accepted.2.2.2.2
theorem half0404_source_rows : half0404Rows = SourceModel.build half0404Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0404_source_check

private theorem half0405_accepted : GramData.Row.Accepts ⟨half0405, half0405Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0405_check : half0405.check = true := half0405_accepted.1
theorem half0405_source_check : SourceModel.check half0405Geometry HalfCapacityData.lines half0405Rows = true := half0405_accepted.2.1
theorem half0405_box_check : SourceModel.checkBox half0405Geometry half0405 = true := half0405_accepted.2.2.1
theorem half0405_geometry_check : SourceModel.checkGeometry half0405Geometry = true := half0405_accepted.2.2.2.1
theorem half0405_role_check : RoleBinding.checkInput PartitionData.boxes half0405 = true := half0405_accepted.2.2.2.2
theorem half0405_source_rows : half0405Rows = SourceModel.build half0405Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0405_source_check

private theorem half0406_accepted : GramData.Row.Accepts ⟨half0406, half0406Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0406_check : half0406.check = true := half0406_accepted.1
theorem half0406_source_check : SourceModel.check half0406Geometry HalfCapacityData.lines half0406Rows = true := half0406_accepted.2.1
theorem half0406_box_check : SourceModel.checkBox half0406Geometry half0406 = true := half0406_accepted.2.2.1
theorem half0406_geometry_check : SourceModel.checkGeometry half0406Geometry = true := half0406_accepted.2.2.2.1
theorem half0406_role_check : RoleBinding.checkInput PartitionData.boxes half0406 = true := half0406_accepted.2.2.2.2
theorem half0406_source_rows : half0406Rows = SourceModel.build half0406Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0406_source_check

private theorem half0407_accepted : GramData.Row.Accepts ⟨half0407, half0407Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0407_check : half0407.check = true := half0407_accepted.1
theorem half0407_source_check : SourceModel.check half0407Geometry HalfCapacityData.lines half0407Rows = true := half0407_accepted.2.1
theorem half0407_box_check : SourceModel.checkBox half0407Geometry half0407 = true := half0407_accepted.2.2.1
theorem half0407_geometry_check : SourceModel.checkGeometry half0407Geometry = true := half0407_accepted.2.2.2.1
theorem half0407_role_check : RoleBinding.checkInput PartitionData.boxes half0407 = true := half0407_accepted.2.2.2.2
theorem half0407_source_rows : half0407Rows = SourceModel.build half0407Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0407_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0392_check, half0393_check, half0394_check, half0395_check, half0396_check, half0397_check, half0398_check, half0399_check, half0400_check,
    half0401_check, half0402_check, half0403_check, half0404_check, half0405_check, half0406_check, half0407_check]

end DiskCovering.N19.Hexagon.GramData.Block023
