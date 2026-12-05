module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block008
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨5970, String.intercalate " " [
  "g fv m8 57 4g e p 97 b4 e9 0 1n 2s 2l 2 56eq25 44ud8g 1 1 5yc1s 4 4ikw3 @6,1 2 1xsxbp 89oqgw @9,3 1 1 gjdgxs 6 @f,3 60nep @c,2 8gdvz 22f6m8 1 6y899 \
@6,2 gvebv 0 1 rjbuz @i,1 1 rjc2t 0 7 xjf5 ilsnk 4 2df8q7 @9,2 2dfcwf 0 4 @10,4 0 @3,6 3 1 5ighn8 1 2t gjdgxo 1 89oqez 89oqgu 1 b @6,2 5 @i,3 @f,2 1 @c,2 \
1 @c,2 @x,8 @3,f v 1 gjdgxp @9,4 2 0 1 4 0 1 9 0 1 13 0 1 gjdgoz 0 1 53 0 1 t 0 1 c 0 1 7 0 @1x,4 3 @3,5 2 @3,5 @20,n @3,c i 1 gjdgxr @2c,a 8 0 1 a \
5ighn9 1 f0u4yt @i,2 1ijbuz 0 1 17 0 1 g @i,5 5 @r,5 1 @o,2 2 @o,2 @2f,15 maxkh ntc74 -xplcv @6m,1 1cqn59 @73,1 itzbv @7q,1 30s1b @7a,1 47hx 3pyj4 -ifax \
@a,1 o 9 5eykl 1zg27s i -jpe1651 m1ugmf4 r yxvva6cv8qb 43p5douvwu80 19 l4b006sb4fcnzcixmluj7hv6d6ud g8n544duwzhcpr95lyxndxdw1b7hc j 1dr0flzj48hv5 \
texh1h9on2i8 s yf2uvxqnqbo4osn9 lw2ocdkyai84bw1s 1a -38xbrnp7k942jje0zw4qf7l0h77jz2xf57 77yf96pjj40uocsg94l5ydthzyd44xh9ek t 339cp5xke2m300ekoy6dw6h \
1y1kx6quog51iu6dmm6kyxhc 12 -dps3fs4zulbx16au0w 2xvrc01ivwmd1jqioll 1b vx4i70oagzi308df6mzhx7z24p4e95ipojw8chl8 2vyzl02c0ifv4n1yjst82de0qelck1bhmks4pzs9l \
1k -12dp8bstnvkvdkojczk @6,1 13 -l0oms22ge3in9ap6al2bhq7osbigkoht1xc 11aq7ee0e6x0l1jz3ev4lr690n4lxrsw116z 1c \
3miljufl4314g8vu685zynfxqnt7d2ixy7q755picyv8jn7ifvi0w0 4dhbjevl5jbj23zm8ynq2rndicm5f69tj37cplbcgtu5u537ndeexn 1l 3k1pnismya51001vqshhvncz2z2vsjanxmo @6,1 \
23 -xfeeq468cvirom5r51nvvc0emblidxet4w0 0 1d f9hu55my7wvcqtq1g5ipspxm8dmlpilttp25gxqmbq131p2i6dw5qipx2z8fzz \
1ruphj1gkt4ovos3mi98yr7lfqfrxkx0ockmtq9g81t5f31fjohzfiok76qdhov 1m -2784khyw0uhm17mo9fngplo3cxc2qw61i110h9ts d06sceshffz5grv5nv3wx8heaeg2m5yoe6yc4b0z 24 \
-4wv8z7giaa525hsexk5xnfgqyfb85eet2j60lq80 0 1n 1wr9n91f6pmdrc4d17dxv4d4dz2d6stosdjide38kv2mpg8dd2t6ohpjk9iezl4dc4020b1u5vfb7x0t7n49a1p0ufwg \
4mwh14ivpwqh30tsd7g24jzwryqfssfoclzpiv24u5a7ks7pagv2oxpw2yxu8dc4t1hena76ity91srud01h5qwazb0r 1w \
-383d3cxx9v0psx6gbmtixfqkg0a56vnum0iradsw9n01qwwcwdus50rjqe2kf1kyu0cl5figw7on8i8td4knlj13bhfk 0 25 \
-1fqi3bw3mve2rovgsv7tlk8i8kjy1905ua7yn8v9any0yfcwsefz9o1t5kohnfrxen2zwjnjjx2o4j3hpl0e3oum8 0 1x \
-10z3zxo8n9x5u4uf3jhripxtl8wbjb9ywenkdd97ghsx77srruur1nv6n57h8vb14jdyzxobs6em63jbqvlq55mpwgr8yryxzs8 \
1be7d4vnxxzl0t8z2dulbnf9o161g92y8i2jcgp0aswlvq6x5egvg0r713ht6l56sbir01zsljs952fel97xlhm89ckookn0m01 26 \
1jomowkz3jv2o9mgx1ul8qqoivp1kg0i5rvixpizom2widydjp1p7jmw65dypb4lsi9m3f5xz7o3cq8666yj8dmycmcycojsow \
251yi3r3e2rnq67mek7027w0upl78jes96dvoocscx25dq3csailuxa2lra56aooyw79aji0ib9gy921w04jbh9fiomhd8pcdh 27 \
-2ulo90clomsxyep239cj0pcf89t1tu9u3zq2bmre2en91hexgw4jz25rm2cuzre34axbmigh6o4fxbk4cw2okzx6h4w10wkqpku3irmnls \
5cypsps8fkeo9vvvlwvhw1t6ktvmjbgw424gr5j6or9qmw9issrizmlx3z1ca8g3y0js35au87j3pkpmykq1wnm53sgx83off1ql7jei5n 28dkhr @27,1 2naxkniif1b wtl71iv3aps @18,1 \
9dtn2sc9kb0tb9pp7nk @11,1 jpjpzrj6d8pooekkf1z4a13i68w1td53gn40 @u,1 551vnuw852aq3bgkwmibiefnyy0a8nlo1vbzihnuo @q,1 \
1kwbcghll5thv6uphpx4z817d4tajum0cri9effbp2m4bxvags04cwevuvt1f7ljyiwfftaptkfg14iixibvcnjgh064g \
1ucopl8bx4dtfjckaje11wskqg198cpqbwhya8z0f4gumtgw0d20tmno8qhqgf79i1q902sifrp5lhsrmk3wmvv4d37cyehtnln \
2cjay45c9fd1llw8q9o2luw5jbqvfgbjdn3qly4sms6d7fx56ddswd19waulx9gpn3si8rb4n3shyph8tn0o3fsvwav55fkibq8k5c0 @f,1 \
f04ew5usoi12fskedz0k7b5pypryixec0h1a4pjh6qz8sv8wqurq5onl2yrhgm2swd4hja6oz7hjovzchqhvrjr42dztwf68ql5yh3a0oekx6o \
rw5ngkcyjqux4go8g96sj4vbe8ekqz1o118a7pnlr2r8g9x2inch18kjog1n7x3j0om8nxxbl9xve25nd2tecgfxgovjbmxai19b57xgj5jj7nut \
1xt8e5hgzwonsq1jbregdyu1qjv7xicxjlmfal7kj1vc64k55zo9th9bk2e93a10z62hox7crw19sinb4jtpi8yvrnpdjti7gsgmzmmun6cun29ooy2o0 fv m8 0 1 -2gqrex @m,1 -29tt1x \
3b2ozk -1ni47t @2z,1 -5okimt @2v,1 97 b4 0 1 -85rd2b @39,1 -pm5yl 1njchs -1bf9ir @a,1 j30zt @i,1 6zkp dpts qzd jr4 0 1 2cjd 3fgg 5n29 0 4w151f @e,1 \
-1mqxk1 @i,1 -bncbwd @4,1 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg chr4fmbhlnvpw6p @4,1 \
8yteys382copkef ws0qnhxv8lgsll8 pj3y7t @16,3 e9 0 57 4g 3 5 15 2s e9 b4 fv m8 b p 1m 2 wkx67 @ce,4 4 k16i1 @6,1 2 2pbj23 @bq,2 qgp9n 0 7 @c,3 1denv @2c,1 \
1 2gun5 0 1 cxan @cn,2 4xpjh @r,2 i1mkf 0 1 1038il @o,1 b 1l64b bwo3k 1 mc05 4ng5w 2 qgp6v @9,1 2 @ck,b j @bz,a @cb,2 5 @c,2 h 0 1 4zltjh @9,2 johhf \
1dm4et 1 5 44ud8f 1 1 2r88tm @cz,i w 1 gjdgxq @9,5 89oqgv 1 3 @9,2 5 0 1 5 @9,2 27 @9,2 89oqer @6,2 h 0 1 7 @9,2 3 @r,5 @10,7 @3,7 c @bk,4 @l,2 gjdgxf \
@l,2 @6,3 @r,5 qsjad @42,1 -23uaiv @3p,1 -17k00n 0 q5n9b 0 15ws5 @4d,1 du99 @63,1 -p1zxh @a,1 k 9 @c,1 7dz540 i -1darmyfb 2a3agsg0 r 8pwura5kxch \
kd4k1ussruo j 193khop3z d01thpu28 s -on2pufkkr8nf 9obxmnl7ua0hs t 5o8y6p4qxocgh2qb4hw7 6g2gx70pdhdjhs7zlqao 12 -11df99de2hir36rk 4bwx550pl9y7izyf 1k \
-1dip8bfzruc3fbi8 0 13 3z7pkpwand1zwsiu77v1l3r50kqcc074 42xp32ebnb9dzwq8sycy167qytoh9sxa1 1l 9xdo0r3rq60y204jyxr6x5w7qbmffocg 0 23 \
-1jvypg71i9xfc7nmqc5wg2nua21k23bpc 0 1d -s0ak6xhxzduev2p83x9b7g13hy7nwahek59db 204cmfjn5jjbvn8kpoz5mk106d5rexdmbknczx 1m \
-d9uhh2ibk8wgsx151egbf63x9tihe9gp3dtz4 0 24 6r8w08tpwwix03h8p3zrmrvmkjldp5lotw268 0 1n -708fiu997td7jnkqvxry4llmreutwx945824ug2rk \
3v9xlwfn2jfloxbfhnhqo441jjflaus0rv8i8oxl9t 1w -js146tgck2sxij980f92sbetktdthdbxqpjoze60r6 1eal4wpnbx0mu014ldhemphgk20mox44a2a2l504ojh 25 \
-kth866gdcy6eyt630c4e4j482gck7hqhljr2unc51h 0 1x -5zjq6qvr2ykj7cwjh4u92b9ws9zk8yeod60vgk95eatteokt3leo \
5qdymnpgjtnjwk44ivu382ohb9c1khg12u31c7s3e95xcxqloui7 26 6yd0bwxtheod35hf79fhd5dm8psha0pzsbfjc1srhb6nnuue0hs0 0 27 \
-4w0n44bptxvqnrf5ixp4i76c2jm1mwlcuc2y7ycnmtcuvqpss10x7e44sfwk 7c4ptfrinymxprdthgeygn44q46xgi0pi7907dhsbvl3fg7hv9x8d1ag8wpd 8b819 117lb4 164hewxb \
6sdiom9lla80 @18,1 1ud3s1b83eqb6tkow @14,1 f46jeqasxb9spowo09fxk77s55aa7liio @x,1 1vi1wwl262gpf66hocbrptfv3td1jefsp12tips @n,1 \
x4qw4wq72eai34p40v85gcbd8mdr06reoltremmyp6o @j,1 te5ild9k1wa22xownsmobc7b5dqpdqg46a5p7ojrrn99l4jnqgydc @f,1 \
fq8hrxbeydbzp7y4a0isrial6lts5hi19w2myhn9ct0o97xas62tdxpmxi97sem8 q7ycp1667dm53lm92p1jyzocno66g85r001l5tpblirgmu8ln01cex2pmftal7udqpn \
1jqqrwfu8pb43sil9tpkmf3tngfjdb1ohk79v1hmqhhwvk8w9ks2ubbvvikrq3i421kzozcw 57 4g 0 1 -az3um7 @2d,1 3ni417 0 kdqql @2l,1 4hz0pb @6,1 e9 @9e,3 -1obmif @7c,1 \
1tks3 4rgu8 8cnc2p @a,1 t9v27 @14,1 @9c,2 9 p 4qcs9 ntc74 5n29 3fgg @9m,2 bpkj4r @e,1 -3ioisl @a6,1 -9sifod @4,1 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 \
yanqxw8ilmahq7 1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs 11lt33mwghov6zf n6n8p6ejg1u4hs v7gc7v6kn0i3kh @7,1 ugd5el @16,3 @lz,4 3 5 e p @a,4 1n 2s \
13 2 5u7shv @m1,4 3 1aagmf @4r,1 3 9cd18p 0 1 2t @w,1 @9e,4 161qmd @9n,2 2cx5v @1z,1 1 fd0xz @6,2 52hwx @52,1 1 hlwq5 @9q,2 180l53 @r,1 7 1n3lin @c,1 4 \
1dkr0n @9q,2 2r341z @9e,3 0 @9h,c 6 @8h,4 @8q,2 l 0 1 2r88t9 @8z,3 @9n,5 @8z,8 10 @c,3 2qmjwh 0 1 b24d4h @f,3 @9t,3 @l,8 15tteq @7t,2 e7pu49 @7t,4 \
129vsc5 @22,1 -1w5qp @2p,1 3mf8er @4,1 24gdyd 0 1brpsf 0 8b1zh 0 -f09wz @2h,1 o 9 17h2sx rcouwy i -8u2yf8xn cnvib92o r 27s38pclfz75 9f9qhfgog0lc 19 \
3m2qkilnfkuiail8x84xtq39aego5f 3omxru22gfjrfv40v0bofrbni7ecv0g j jmufqldj22s9n fggg5adnnc614 s wqncjevwujptevcn5 bi4i49c62dsqrh08w 1a \
-7ebgu1z7e3f6gil9ufzdytko7o1938o3xiux dhpcw7qcvo6z62xejkusswwm95fcc29a9erk t 172sdylvo2btor2boxp1wkwh tv5sw3iuze6i6joynaq3bj4w 12 -9hufi3ycbffatt6v8wg0 \
k2ccqwtwzp67xs02fwvt 1b cu4a1xbsn8bvtzkj7txj1g2ly4h7adrnq289qq4eaq9 hihy2qc2xriqzuzwxdrf9fqs38e9o9g2kgznv0xo55s 1k -7i38win22gxzmvb7smio @6,1 13 \
-6rnf7s3du4t1jqjpe3zji46mm5s2ojqwnshs 5e28a9io1o30eu8x2unkcw52decr6kod3c3qh 1c b88rftxm5ea1pubnpx4nog8ggexbxego10qzdzmbebcb52wzkr8t9sc \
mrdjmpx1xr9qip9675uigvyc7p0ndlcg4slld1vudqsieleypq207h5 1l 1lmr276kjzramq2wrd51y3velj4zn87cpla8 @6,1 23 -3gyyhjmcq43ifaq5c1l1ptlf2w52pm4d889vk 0 1d \
-i9i6c0ypi79kwomu297mqujjzllgefz3w4is2yqdud7teuux6liwl0r49udwaqyd 9ua3w7gkoesk6ry4qu6no28f25hz9q3qcckqz1zy2g3f7wpzwwi3mh2tm2dxr3stc 1m \
-2o00krnhzzie45532xi1q6pgylim1hqw1qmsw1k9vk b9vzx63m8oa32de1fi7q2x6t6cx1wosmwnasz6h9fx 24 -m6yg9nysal308lfzbbxt6lp1ij3fpx3w38tv4fd34 0 1n \
1wxfdli3sigco60o10kh8z86qc2xlzq4iuchhrwif7r902aaprnmml7kppabbjz22op4iwf80b480o2chczfnldzwygkrgg \
6bgrg58rcbanz2q5uggckt6e8zo23f331zzk1phuy0tygwk5rpqoecaijmums30hzpul4hmq1sfcc7847kaogsqt86p8t57 1w \
-3qecsxtvaimkyipzyh95rrz2jvtb37xqafa122jyavy3191rvxwzaf3hu4mn1rtzuet1dn65qhklq9jgz6xkbcve80ekn40 0 25 \
-14d5p9b8nufqfcrydmrpku7k9ds40e2hqe6uqez7o13gcbj7nuif6jr4ph3kpqxndf8zao8fgb1r0n5ltjpb6tc2zt34 0 1x \
-p5p9zzp1spvphupf4iqblq79duireck6qw6wz4ua25q3yc3pcsozz5jx00504pj7h9pt9qgjcc00u6n0jkzekqv31keq1ogw7dg6oc \
x0ezddnfys789e5bfonx6bom9g2nzjzpv3b7i6rzlrl9loh91ey0vrnre0rvfus1rrdgyxk0ax5dqxth2udj83saiproorx0rgz6xt 26 \
mhf5y3v8lciss578spzehvlaudkfh3pt9aofj9ehb30ra3yssrqc26xjbt82mdvrmsp3qikikcyg4onbwo4c5aw9csk92dlccs7b40 0 27 \
-mih5da4zk0q9jaxtix9rar7lrrmcm520h9rh706petkfh6wzdc2x6aptdagkqa0lfs2kp86jhu5u49lmh37kmmbmkq54qstkxsfkugwhfvuo \
16hi6jy6epeoqri5i7jyp4yw3jk5vosxrmqvxbmy82wbxnsynzub8gaxm45sjdwvaglqrpp1v377n468hgwr69gjr4q5n6drp0ojohhsw0e17 1511adf @2b,1 2s5u9lb3jbjt p4pymh8h6pkw \
@18,1 3acjnvtjuuqp71lmu46io @11,1 hiah277escyfnv61f77mrfu1m3kybpaa269kw @u,1 2h5fh1pov99uru4ynbb32y8d1z1s2dq1wjrhjhvqq68 @q,1 \
17ug60toux1a6icebbn622hk7wu1du05zehdfxlhyf8gvo2s274yqjkxeev407l2bkma5bngc0z25dr8taecil69znxkpeyo @j,1 \
1c06dls8ccnq44zxfuhdf2hvbc9nqv8y1rt7xdapju9btx5d3r1h0b918yk9l2e8g90ys2qr8c35o9ro9oln7j8j9xemk1pof5bxagym5mo @f,1 \
3cdxmcarz0r6z0nrbpcx3y8jidnznqtglce5zpgchlh345r5mt38s6jp0u921ipj5r06gunppcmnm1o47tomus1df1sbjtioxjo5vkra5l95dmy9s \
6ar0lsgxacdjg75i94sbeoa1x503dp65mh6b4q9ld7ybojyl1yczj2wrpm31ani6dv4u3bwnu67diojlob4712j2ync3izu8hdb6ioe4knxxb15kvop \
g50tyknq2nof2rex0hfy9uv5dwxb5fvwo2602c0hsbzd2w56borsx7ps0ogx5hvwyphckmqxnombjpgqejqada3wf4tkh7bbj1tdfc8b4xrokujqnztghds @85,6 -1tks3 4rgu8 14cjbj @2t,1 \
-8tb19 0 @85,6 -3ni417 @e,1 62agt3 0 1lr8fv @6,1 @85,4 0 1 @85,4 49idz bwo3k @85,4 @hj,8 klc2r1kvm9g5gqx gzoug7115z9hv5s @hj,2 d7tvhv @18,1 @7v,4 3 5 \
@u6,4 @8,2 @c,2 1n 2s 2b 0 @tr,2 2 1dgczhf @7z,3 0 4 2n7wz @hm,2 553f19 @7t,2 @78,2 7 1 0 4 o5qb @hg,2 4tfaz ntc74 1 h8777 @f,2 iie3b @7w,2 fh347 0 1 \
7qjkp @20,1 7 c9fxh @9,1 4 k64u9 @8h,2 2suv91 @x,3 0 3 @88,b 2 1 gjdgxn 1 3b2oz6 3b2ozj 1 1b @6,2 6 0 @s6,7 @p6,h 10 @tx,3 @ri,6 b 0 1 1i 0 1 gjdgt0 0 1 \
1f 0 1 f 0 @tr,a @r9,6 @rc,w m @9,6 3 @1l,5 o 0 1 6gefh5 0 1 a2z1dg 0 1 x 0 @vu,7 4 @23,17 @3,3 r0wn0t @5n,1 -14zqtv 0 3w7xph 0 l1emb @5w,1 4ilvr @61,1 \
a8vd ntc74 -29mn @c3,1 o 9 @c,1 1nnimg4 i -143sn3wup 10tmluu0w r 2knhas82qzgr dpa06kt4u03k 19 5j7qaiwovka38cwhof4juhgtj5zyb9 \
819ouy61he07qz9f7a42i2gmt8lxvr4 j 7bt7hv92ydojzp 353n9u9h8pxzog s 1ypnwpvfnncv4ju9cn 1633g2z8kl4gk2zaps 1a -8fhoaj62sfjlp3hwfode7npkjn2npq1df9k9 \
oohht0umxaatdil1y956nrdjnux20g6gq77k t cf1pna8yqj5sg1z0tphnk6t 12prga0jw7g4ohxkytrprqksg 12 -1r2igx0061lqtmek6ps0 1t0zhpzmgvvqy7bcmpwb7 1b \
2t6vyw38hj6bbay663b0sykg7wyh5y11x7x797ourk9 e6u044u6co8kfto0vevg59c9uqly2c0llftuwr2x89k 1k -nctgcwf0jfra3n5rlfr4 @6,1 13 \
-4ah2bg2sehnjv67hzpce397keffyk8pxu3ev4 ieouu36iv7gjkk7fi2a2rru2hc182aassigp5 1c 1y96ubk8kzq1obp0m6ip9vr1sfjhfvg9kixacp839udue35s67wil000 \
25q1e2mbvjkqpq5wlrzxdlxtrflbrahpucj8b8kjda68tow49jbxr3zt 1l nk7dhtt2bl19mvv6mwq4h4igqdm1ndhrs6ps @6,1 23 -jhpatng4uqni36nytdpbwe5jvm581okgiscg0 0 1d \
5kzy2enc9m8c520t2xi1qq9s43p2xt33o032rdbxjy9drzs7482u3dhksjruynid 13fo8xjxjtj3lwojwvsdocuuwvx2ce6ynfq92kyqkvwaynk108yilxjrs657887yk 1m \
-b0w5cb1vtpi77wrrgajid3uu8qhvshde6nukrz8cg 20ad38waenbox9gf12qcfezn9qidi5135o976ifjpj 24 -rfb2a63o9pbvw0vbgne75jqzvjmdqy7kb5iubzsw0 0 1n \
5i4d0re6fhq0296dl2vusgdxa99ee2m4nta3890oih16l1aslvcw87n0dwducldvq2yfcelm55y5qg3phqpfhxqidm68sg \
btrcwjh8jlpn2o1ywsv842ppnpymme2u86xqzpmiu87okni884dojojy07cvcdve5nodhs8orsxdmagkxqn0hr1pebudor 1w \
-8qnezw621o2kr5yx6mnpmz01g6s7u0t15fb5t0jsu5zypvzbqv3yk8ffwc9w14p5pyy3el8b1k9e3myzonp1c8amxw1k3k 0 25 \
-18ioe5pt3a257o5cise198921q7maoeztj4rudqam0syjax3e6o2nspxveyvzq34jjfmenil2rtbfv8cbk3mylizlz4 \
3xx4auhquj8jow0nmxmepcwkjwnjjgoy2qb8zwjia2qk6vu2qpgk6k6nc2gag4mgpvw4hxew99n4jfhiz8vo5x0kgry4k9 1x \
-1rfmmak0mljv8v291lrr4wnulhcj27x5rgwh5r8nw8j5fvetn6t5dq3vvwrvslvm4bqhu7pn4z3m5fmqatgutunpcqrl0a531sbtvv \
2ec4fz5bwhd9vi5f9kjwg8stlkualq1qyhga84h2k91kgilyg3wnmkz6pj2sba89lfu6c9oyky8yy618uiovjr0ljaa07okv57mkrn 26 \
1si4bt5d5aexlqd1pzev14jvnzovby5ybh8fbm6pk42weir94d3ktasz0b4kbyfmnu2dhwxikg90yfkpfym996287r8fniwvam2c5c 0 27 \
-1lbjhn9ul0yxsn3ysymzpdu9u18ov126virjwd7hhzism7i4d6m7clcc2hwlhwr1k0015v3hztun944g6p799fg8i9ufzjv3o4e4uawdq4dmo \
340oque8oiqq5d56dbhx8zmqhh6kccc74p106nn91g9wnuarr98duwm8p2yk1o7d28de3wyuv7s6g4vuoewodldlovrmls7kybm3nqt2mqt7p ewvnm1 @27,1 5382f7ziklvb 1it40qb8jc0e8 \
@18,1 37gn3333f1pf5kdhatibk @11,1 a35138fdcaz0ecb0v7mgnr6gen3m0hugmmsw74 @u,1 1ovxra92l8d2veo7lzlboexgqyz3dz5fbcc181uj1ts @q,1 \
3wk4lb5ownmaa9kw3jtledcd8nvhs3m44dljoadkncuomnkxm66jaawocmwkh3lp7jp7al90bmxwx8nw6f58i1uzb7af5kw @j,1 \
2huq2zuk2ef3a248pkcj9os96xv895rwjvtrqz43x460najmrigtgg2d1gtnjyt94p1qbglsgrx55ktv5mjykbpof9u13kkvjadgsiao00 @f,1 \
93z15x3ls0uoz1grlafzifyi228xpkvk49q34vso93kbu264jj78b1kcia2mbc7onp7efwqz4hcgoyro3smknzhyiwodlsprmtuq7rb4uuopoz2f4 \
2fmyc39zo8hzbyh51vdhhl2qlwb5wr6a9r57jfff5291y4tx3yiahkpzz1dnxyxbbzwv0nkckxaoehlcqaanhs0byzj547d8a6f332100m8r5e8edyjj \
5wrm7nbtguc31ltd8ei0bb2uimflhyhp80qny1pturxdtga45br0owr52y9c7j2eril6ybnapyesvr1txp233h1286nxxel13z2xmiigl0dvos13jpp5d01s 3 5 0 @tc,5 -8djtyx @35,1 \
-35fm7t 0 @to,4 @tc,4 -uiyz 4rgu8 6ukrv ilsnk 9 p @tc,4 @br,2 @bv,2 @bt,e 1j71knt7ia3w7ccx xzdowe22byizqbk @bt,4 @bj,4 5v 5k @6,2 15 2s 57 4g 97 b4 b p \
1s 2 3hkfd @b5,2 @jm,3 yjjvl @bz,2 9raz 2dqf4 1 9wkhl @jy,5 676kx @b2,2 ev24n 0 1 2xbo7 0 1 4mw 8dep 1 4rq73 @bh,2 2dv49 @2f,1 b jra7l @ky,2 35ss9 ntc74 \
2 9wket @tc,d h @sc,a @k1,2 7 @c,2 15 0 1 gjdgtn 0 1 n @c,2 @16b,3 @jm,4 @168,g y @13k,6 @3,3 @92,4 @12t,3 @6,3 m1tyl 1 4arlky @l,2 c8lva2 0 1 4 1u5hvr \
@o,4 4 @13b,m d @tx,6 @tf,3 89oqbd 0 1 aj @ui,3 @to,3 @o,3 @ui,7 czpnj @4h,1 -16sjt 9awbs -88tub @4,1 rrbxx @4b,1 2n3t 4ng5w 4vbrv @4,1 -cj2n evu4g k 9 \
-15857j 7zze7y i -4sd4f3f 73zgn28 r 65fel28m5l j1tx0rvg1s j j9e54nx 5q4hsv4w s -3u5k17ldp3 26w4gu9brwg t hf6vp7y4f8he9d7r pp3xz6ai7shvx7rk 12 \
-6tv13pqsachz4 xkj7fksix71jb 1k -at0y7dsr9m48w 0 13 4izbujbvhu0kjcxmm1m9o45on4 7w1n94by53u2u62xdooxgir566n 1l ugabko14llqvu9ab332ip1b7k0 0 23 \
-365mjdcnfywbgpbzy4u0mvasrgg 0 1d -gazdg7xdez6d4uy63ihkw4sddhax2ad 1cqa18m14uoj8jy2bw26dqme0trk1nrk 1m -1kj2erqza2g7tfdvdmj2lsugi5y8rnk \
94xdqd4pnr3luqmxq9ep2qp4nkx0b7f 24 aorr05wgqay0mq8cg3d628ykuzn7cw 0 1n -1fx3p2zkvy9095u813p7wejzwe2kfvyuhfr4 vf3a9r55nxy4t566ym7oal2aa5aty6w154kb 1w \
-ce86dli7mxgjs6o7k009sucy3ly6a4d7hl34 0 25 -d60xliq8jovgg6h25xt4j6ikvn2ywo73g6gg 0 1x -9e2gvkexi8ujl9y9v5rw8cpofe2s4rg46u1lxdnn61sqmfo \
92j7kx8se9gzrtemvqxftrurdj8g69q2olnvumv93c36j45 26 5l83haywyje9n4inazeroyby10ykyt6binnmu8awse835s 4vg8de3nbfaqqrmddaphmzduahuv9a26tc6dw1jh8rzk5z 27 \
-9y2g70rplnuvybt5lq5uw3znavnlraimbq4l8ksxi0yvy4flds0000 fvo3tzm2jpfu57smgy6qhnxf29sjej325uc1lq1br9sy4i2n19dxhp 3zzp3z @1t,1 1938e6t7 7clfimr4qwow @18,1 \
c0vo62yvpxks1s @14,1 1dzb3rde9v5v29qvees1l59kbda8 @u,1 85llciuqb6zecudzyh2xj3d6arf4t4rk @q,1 mdwk9i8fh98ws4nqhfyh7zqb8rpu5upk6jmrk @j,1 \
1aeyi9s81782s61m4vmeaqynp0hap4kl4ynhsr0jru5k40glc @f,1 ygfaf6ldtd6l3t37k9ihuw40ta4x1s510jngunxfdoznuxevjjyglils00 \
6qszobnyij7xcvuddicog8a5cjecapxf1eokdvfpidixjxks2fmx4iv7ifprf f2wr02ry52gyvcx7socjfrfudrk18xkbn6fqgpdcgqdkt9cnmrv1pamuek4m6nssg 5v 5k 0 1 -cq2p5n @m,1 \
267t69 @8m,1 2si6g1 @4,1 hl7ut @79,1 @m1,4 -mfagd @cx,1 7bzj29 @a,1 3h262v @e,1 dkntsf @4,1 ycp uv4 @9s,2 1ac0er @8,1 @a0,2 @13a,2 5nsdol @6,1 -3pudjd \
@7w,1 -2mmrk3 0 @tu,8 8q50w7fmtf2b6kn 55h5xlf8bkeozy8 @tu,2 7jztkb @g,1 @9m,4 @9w,4 e p @a,4 1n 2s 1t 2 ed8qdn @ld,4 3 1ie73 @4n,1 3 c55vx5 @9,2 2t \
@138,5 m1d2f @9,2 129npv 0 1 bqvl evu4g 1 jfdo1 @lm,2 1cvl53 @c,2 oft5n @tu,2 11b1uz @tu,2 8jw31 @u6,2 16rn1z @mm,2 @my,3 @9z,b 5 @km,9 d 0 1 e2s0fp 0 1 \
2glgg5 0 1 n 0 @1by,4 @ig,9 @hy,k s @ak,4 @14n,5 @14e,3 1dm4ek @14k,2 p @b2,3 @6,2 @f,3 @14n,7 0 @bh,f @3,3 r 2 @2x,2 5qcq3o 0 1 at0qtj 0 @l1,4 @2i,h \
ca6nr 9awbs -rbmyt @47,1 3pduuf 0 wlxxh @4e,1 2y8tj @4j,1 5s7jp @4,1 -lxkr tro8w o 9 @c,1 1cf9i4k i -jq0ejjzl tw376t8g r 7k2o5juocflf m8ued8pu95vk 19 \
ecpsvq4arkuufpeisxozkmwzumfhyx d1msf99b4u652zbnukwdqt625f4tzb4 j 3j86955h2m7wmv 2g70sif92xphwg s wju6tjoujs95leuwr d4kxnvye6if94a4n4 1a \
-hysvlwb6xuf6re2kaf8i04rzxwyo9xts19wv 12hntofovxk4j6h598fp0ar9uiblcnlkda9z4 t 16rcq73y4w67okaya1abxhl kvd6ehh0fddeji4c9ayfi3k 12 -18mp9dnejv9tczauqhurk \
3zq85fdx68na7n5wd867r 1b z7b571x3vxyxnvf37piloghyrq7kpa0mzp297ik1oxd 1qq5zkzvyscu61yioyoh602wjv5ik5fz1kmjus6ykzg0 1k",
  "-1lvdnykymhcb1w7bwmfi8 @6,1 13 -391irbzie011m5h2ylan5bbl905qtx6zruv4 r2k6o2hzo7etao1mpjtv6brjs21wdnkxikkp 1c \
1wkai27jb9ourzu60c4yux19cez7dvyihprr0zyyx1rk479adxw1idc 36atvi76xn3aaa2qeu8eawvjnjzza7rmmrl30ndk88mqdxvk4nsol21 1l ps22xtel0rpvssm8lg8ykpc0lba5fkcxn9c \
@6,1 23 -k2tekucr20da29zghvjcvmgl3t2dmrx5g6ww 0 1d 5itcrk5x1tb7wsr6la2hojia9q9glabwr740xozcpyzi0pqbhutsvvc89u395ych \
hqzncn3u5f9evax84lybedw5cl20e2kvf0aea12xw2vrabbw09ysp80bcn3satzg8 1m -csobwqysndbujxk67ky8nfoo0flwh3k1r3iup7m29s \
1m3mtlm7dxx9d3nfnq9l79iohie0w5w0poko5p3waqt 24 -82p7c7xpdvbtf10h6ek1ib1eusfvxyemarifkzqbk0 0 1n \
1hul73cgjrggir4wwpxj222y37nvk7yhjusffzdjig3n05niuf71iwb94tqh38tvb2to4z1fn97hce3dnwrdnauotf6kf3ls \
4gb5z1uqehk4lxg293hi1hotdt74xzodqb1ml0o2ylw0pnyr1ghue2oko9th6d422vu4vjquey1ctj8lvd4vighdzn88i8m1 1w \
-2v7uga0undq8gwxli1z50paa1dfjhy5umk0pdy4ipqks9132dg4mq3kf11fw30kikaszxo539ldzf3az7pyp9mw7svx3bzls 0 25 \
-14l6lq3ecac22hms5entowesdvwbwuu8p09vps016bn7g2b3kifepl11tleual727np69jyi8yn0h5bunomcg6e40fw1s 0 1x \
-jd6r70dos3gkyz16v2rmg5dfrv2g47esgh1z3n8p4kpg0o4oheyxx9qjjo60rm66zic8ytmi34tg3x25rq3t7zsx2owr89mag81y9qg \
owm61bikc91plj5jpbhcrfd0lmeh9ynw0cfmyxgrfl8d8o28zdm1kstamb8bta0v68geznpjbe48b7coo2i9w6xom32kfu52oel59xl 26 \
5vl6ueke13u049fsbdqi5hcqiiav8wr9ynrm7ptx4op296xiy50oe3szc42qglvzc3mghkj4p5orb1wm6y1tcs69gdayi5hybg68we8 \
8ave0fu6s30kj6dukfts954c77gtrbjyo457nn5l572sew0qzsjcixlrjfqrxrcae2tgzvwifsperqg880u3aqb87d0uta1ow4v1rb7 27 \
-2zmbpx6mricg2rijagq95mz3t5gkb35yfmb2c1ayk9hd3tix6ydbbn7mvx33jyfm9wfka6d18pu95mq6mcvsmjvbj511cp76nfymz9nxww5j40 \
5nvs7rlhtck095ogu4o3qwknxrqh0u20yvzw5o94o0bwven5g2tq65ckdcdkjuoxpy6timz5jr5st5qx4463wx68fo72efhty2aub27sxal9sd c3tdj5 @25,1 3yvja6t115nb 18hosqhfoibr4 \
@18,1 p0czz5n6msqvyh79ak0zk @11,1 5frkb7nmfdto8mepw8gl6ccgnfty7m8ll7i0w bapfr7bfplgtjpk1m3v4eumrekq69584zs0p3vra37n \
3jgzvuyd0takwei188m9mih1aj4bux20fj015viflvk0 @q,1 17xmnkx65cqjt8s10ro9jbdvg1bzh2wwvd36fj9yt8x6tklsowz8fvy2iq6f2z9w2yi6z66v41vqn59d0vbwwi4qhs7fvsqgw @j,1 \
xtym2ii72ps4s4lt1tx1az48ik56z7r1lq6v780a8a0ssmam38v6db48k8e5ui5r10kqdxcp4eqcqetmkx2bpk36j44r93g3bkelmzjqfwg @f,1 \
fro75jqt9eav5yxo6iq3b05aer5vp86slqzb0jrngdm88r7bvj4np9uld9p11ehw9w0oer8jgpokueqkyw67dbwyhcaa99r5y55utcsqh40s69fzeo \
gvdvbp5aih9epfljf4l6ybb3tokii9430jng5sdlzjwd0vd8bm9d18fdarhxrgbm0i385z04xexicoxp0mbwb4udb3oo0v2d321ru43fb5jjn528b21un \
17108hs8dfdr5hc2klgj6i336j3phhhy5x8p27iy8mvddetiqykn138x1igixz7jacpcknyp2q12uxgk1nay04d9ic8p8vezqc0wtkzlxjfpod1icoz74o9o1s @ab,6 -7bzj29 0 3fbv9 0 -12ltf \
ilsnk @ab,6 -267t69 @10,1 fay5p @39,1 7qg931 @ab,5 0 1 @ab,4 2k36c5 @ab,5 @k7,8 16ynm7lbmmbr1iv x2bdiv6vgi0yrk @k7,2 pqiirt @u,1 @a1,4 fv m8 5v 5k @1q6,4 \
@c,2 1n 2s 18 2 bhuliv @1dj,5 fvi9 @ab,1 2 1ay1dr @14e,4 @vx,4 400ef @i,2 x5bvh 0 1 db6yp @a5,2 1jtzh tro8w 1 roifr @6,2 du9f7 @ab,2 5rw11 @r,1 4 atvxn \
@wi,2 2enl29 @ah,2 @a8,b 4 @gp,3 d4jutj 0 1 3etm41 @78,5 @i,5 17 @8b,7 @8q,2 @98,3 5ighmv @6,2 2 @kd,3 @92,3 @14n,9 @6,3 @i,2 c @9q,2 5ighlr @x,3 @ae,5 \
@r,8 13ybol @57,1 -10zvyl @2j,1 sw46v @2r,1 2bmyn ilsnk d1bnv @6,1 4hisf @30,1 -2bhi5 @1m3,3 sw46v a2y578 i -axqcz6zr cg31j4zk r 16n9soz20ekr \
4mqi51yqf7y8 19 199ldcnsvq6oak371bd2h96bxa4fa3 1cw01gvv4y0l57i9brqwejauaavgr28 j f7bxx5ah7nw4h 7sezitawex5fk s 7k2gmakpg55cggzr 4699jgh95q1pgagw 1a \
-bu3vp5imphrjlj6kmou045fame4wghf4wi5 ulff6mmzgirzs156cxiqrixglzhmaektou8 t 2bp3j1pg76ttu1j3u6elz9l 2wb2cflhtyx13p4gvb5iqonk 12 -vcb5vsx3o8iux4yat4w \
bogymroqsg8p29vuzl23 1b d879gkx4pbv3aqxc5g1o95qxfk7jnihd7qhsonfqyp 19vjgi8gdixmpel43c81y0qb57b98ihx9t76v0yfewc 1k -4fdt711lp91z66syh2bk @6,1 13 \
-74txaa1k18inysczk57jniwajpejctn1nzeo pudsinrrrgq3pgut0l87t3099diewdtfdkqz 1c 2h16fh8gu1gt92omrjum46q2izal328937c94e5wlx1atgj9kdnaayo \
314aup99nu82jfnxgmiau2iyvgo5hucubtqieqas0bf9waqatub055n 1l 17pi9ccmwu2elr9cqz1hosa409ilcclgpm2o @6,1 23 -1apcpypfm1s6gg8rfxi9tvffy5i8ocih8gsg \
1cytx6xo74o3zg1mdal9vuh2dr8jqc3fytih 1d o1r5s27b6xe35ipi0uf2tebdpml1nnhvs6irwoumcyoxqzsx37cs511pa2hn9x5 \
69dfcdv56hlrl1bu8r81v789mtoyzgorrstttmjyexbatcdwuowk6g8nklnnatd8 1m -9riiqz4t02nithabje62bkqby3j9gdvee3hnvn474 1ldmgraxjh59x5e9y5ysa3l4r7qt2fqubimc635gkb \
24 -hu30ntok2er5vg1zmswzkx1c0eq0snuzmwhtmdq80 0 1n 1q1kcc7iwoudtwbo5h5r7aun964bfina9c5atszxxgmcj3jh8fpsl8strwfoyzl4beyou04fs63m1xo8ebzwqr854zr2f4 \
40kxw3ld43tijhe5p8w7uhef5jaa6g0n3nwj6jqlwlqn99kbd75ahx29cucb5m2hw15fgmh5ilxd7hzm4b5vwqr30xxxfz 1w \
-2wmk8rqx58cbf8d9tzw6pe7wgmyucf99jnp8mswatj9t23w2kylvsmvrqdt60bnh2yv04dtsc8cmlyzj8jbdwxkg4a9ou8 0 25 \
-1fk028h56yz5xpeo823lnvcqaqmt54xfdaqxyj7lmcylv3mt11du0bi0kdhxsmvypzcojuqg7d5sj01bc3lq5lamxa8 0 1x \
-a6b8ut82a7evfl9eeflvx652ol6yjjcrmjd03s7uk8caz7vvmw7cvgfem4vep55gqbhobfw8z8xxqbbhk4c73s98v1e5aghp49qpd \
da97ley50r17fw47h699lmd28w2c21o48n1jh33f3nj9f2345z51fkx6pa3uwuy0gxnip8xk4pu9d7bwiyro7jxnspffyc0sjn0vi 26 \
4vg48idmdemlhb40qod7qa5uvyh1tu6ix60k2kp0nsd80d4743fnj9bpf6u7imi7smofpzf3luvoak6bds12hmm1lp29yvl1d5e68 \
6n4lsph2idilpy23ql4mst6j4g1610u24birqjjpjtrmpj1k2zkipsglcn1xgfh08gtrcmgs2cx4olny9hdu3rytwcppz60e9tifr 27 \
-30oax8m08imqvmwr5t1pi4gvl40n276oy41i1aeyejg082iuzafryhr4c45koa72zfkc1hskl6toofkminp1x1bmj1qp01cc0delhb06w6ps \
5wp37ocnidhxib13atx1ego1u1uk29nfzjz5tszfrm0f08fyagri2bvr44hfpf5z8rvqc60k50n1f5kypuqasevmrib626sfhnsdvmbxn3x7 2iqjat @4z,1 6b4xta1zm5z 2bd92izd7lz4 @18,1 \
13rcl5jv8glgz9t47p8u8 @11,1 dl6mro18p3qplzaj7w8g0ao7cmqxx17o2nfgg @u,1 zm8i98dq87sw5pp3s9ixvo85fnd684f86km6wim96o @q,1 \
1js8hzkrtts1b8quh0vjd16qgksbii0mrl1zmspm0m3ig9mahumol9swuhg4myjhy1fqde3azhl9x9h34dubkcxh65zh2ww @g,1 \
7mm6ccv9t8hdjnktbvvnxwvlvzo6zor7w3n46a4qep7he5cot1qr1sxerlgdgrgy8nj73fcriu2cy3zbyzdgijmzajzbfminucvixk64g @f,1 \
gtlds3t2qb4nzxltusteztsmtxqys8dbyylg37dydg8nwkvyz7olgb7s2dzccxf03dqdf6sjt0racfg9ziknpe58eu86ajarvkbz5y8b265pq800 \
90m4joyagoibnn99p94ciszo87u3iuo9yf07947f7xdzy8ezf2c4pyao9pt73wq159cd5xop0zcxf28m3n2pxn7aslelcet485nbsxbhbxq3rpni3bt \
mfzhja9dbufl56ixn49twdnodrzas5wqwrv6uzjz6lfgpki3o8o7c0uxzfq2ntan69l6uzb0vgygalg6gn9q81s7ciy1xsistuqvhnnh00wk0yxvkfrp05c @sf,4 -hyz8rx @2p,1 -acunpr 0 \
-354pah @2v,1 -2jvnc9 @1m3,5 -d9azh evu4g -37m2n9 @a,1 -57qdn @12,1 9grox ntc74 @8i,2 @8m,2 0 @1m3,3 @8m,2 @8k,e qactk3fe16p6081 @14k,3 @8k,2 @8a,4 5v 5k \
@1m3,4 @8,2 @1m3,4 @14k,5 3m6i8j 0 @8n,4 9oeo5 @1yt,2 jdibp 0 1 5yx63 @8t,1 @iy,4 4vq0f @8b,2 1uon3 @85,2 6xgl @1cv,2 9awnz @9,2 926lv @98,2 108q4f \
@1m6,2 jvewl @6,2 27hwkx @16,2 5yx5j @9n,2 @8n,b e @1ju,a @1kx,5 @q6,3 4 0 1 j @9,2 1k @9,2 gjdgqt @6,2 1f 0 @1l3,4 4 @c,2 5 @1l6,5 @1l9,7 @6,3 @1lc,d \
@3,6 8 @tl,2 h @i,c @tr,6 @t9,3 7 0 1 e 0 1 d @c,2 78p1y5 @c,2 9aoeuz 0 1 18 0 @1xk,19 4 @18z,3 8 0 1 gjdgwq 0 1 3 @195,2 4 @c,2 @13,b 1lzvaj @7y,1 \
-9qtb9 @6a,1 -hcc21 @4,1 pokm5 @5w,1 5oyj9 0 rpuf @6,1 -q1upj @1o6,3 @c,1 5fhe7e i -4yp3j6sp 6pc53ce8 r 57hksny9o7h mg8ercl80e8 j 19nsjbt8v itbx3sugw s \
-1b45mx7t5fl9 1r0d94dgn8igw t 109z7ovw3poz0j012wf4 1b0m2cizx2q545qgrpaz 12 -iw46inxvgjemf40 40einu7posmhjco1 1k -9k7mh5o2y3f34npc s2tmmvhztkdergo7 13 \
coge7dljq07q1snoexq0uy432th1wjk kbkktaertxq0pbodhip0gf0b45eu868j 1l 1etcm0j1074ehi1mye9cl5cyd43wsq9s 0 23 -n2k41dwbpd5pxq9inicvntujthanehog \
1oypqfv8bht623z14gk31d90xcg8ioipl 1d -2r6xmi8c05ypfonw7propkx8j3gfodtejxbjx 6e1huhwshzvc9ep22a1jkz6wriczd217rynky 1m \
-lpn680087ghdcokpagtnxu63wcen789rt5hc 370qx8ye8zxo4pcj150rshlgdr6hoj0lvzbsh 24 ayx6kptyfkviuodiapyr9mthkcdqa86apssg 0 1n \
-1ynka0pn4xgeidfwms9b9fuyyz2t6k1ori5ujbytc 1bfq1cwsbz6tfcc581ior55hhycjqmpernkggf12i1 1w -1ng2m3f4znnvv130gy9vpos5tzzg73pot83j0ltj32 \
3yb642qczxkga10fo4k29fgghv1n7w48aypdd937i3 25 -kpricg17g4rkkomjdm5vlq2446r77wjyumlkmkg1a @6,1 1x -23i312zwv27xpsiccuxxxmf2suz5vqu74l7rp484a2ht2iv3aag0 \
24q5b791umj4sf8qrkfhrga4hek8dghrohww2ydoi4ixngr0cvrh 26 2hysadl396jp07597uxwzjwyqnzrsccuhqz2zhiuoadvkxknrm68 0 27 \
-1howc0ifj1y8jbm1s8353xqhickv05gexr3ogoqdao3xm9swmjtlp4rchgi 2eclu9qd0c630g3ud0vzax4lj7vjd2m53yn86i7yhn2rtwifgzydz40rqoh 2pqp3p @1t,1 f8mz3ft \
2hsxn1ecw1kw @15,1 ao5eku0vn5fxoj2m8 @y,1 64i2nkrhr0aztowaptpwerwub5vidv1ts @u,1 4o1ffbkvihv39js9lttv4potug4x8we51fv20w @n,1 \
2xogsr09iog0kkqd8uc4jdg5e45nu0k85cj0rri5ngg @j,1 a0ehb3ewkja8zqt28pvu29e0njksxseleua7daj9gvng3bk5c9728 @f,1 \
5eb60v3nklocjpq8pioyje3tuo6cnc5tva9oninkycums5y77sulbthhr1r9mo0 pmi4wtnocsyf3d3rwrb62t8omcizwonrxd1rc2nq29g16w451socvpir40ksg5to1t \
1io57i7489tuj777gtxsmdt5n4gl54y6lx5ydt4sj60unubu2mq2kpiu7oo8fl22bh0tslc @k1,4 @1o6,4 3zeh4f 0 6ebcd evu4g @k1,4 @1o6,4 1yu22x @8y,1 7bhhxr @14,1 @bf,2 9 \
p bw9rr @1oc,3 @bp,2 6nd02x @c,1 -cts4ib @w,1 -13rwyf @3l,1 @uc,8 8w1v4xnr20yg2ih @uc,3 69ukil @10,1 @b7,4 @bh,4 @uc,4 @1o6,4 1d 2 128wl 15v1h @be,3 3 \
2lxdwf @16,1 3 342tt9 @13n,2 1ghn5 @1e,1 6 19cy1 @bt,5 bfxeb @k4,2 k8jv5 0 1 78wzv 0 1 l27hv 0 1 119twf 0 1 119vpz 0 7 ls32d 0 4 2g3jwz @bt,2 181lg7 \
@uf,2 1ghlr @1o9,d 5 @sx,6 @148,3 3v9i7d @6,2 277m4j @j4,2 5 @iv,3 @145,g y @vf,6 7 0 1 djmrv8 0 1 2zqp1n 0 1 a @9k,5 @9b,e v @6,3 gjdgxl @l,7 lumv49 \
@2w,1 -1gda9 tro8w 2ydl4f @4,1 ytmfn @2z,1 n3mat @4,1 jvv5 0 -7nii5 @5u,1 q 9 @c,1 1clgu2g i -2x044bi 47v33yn r pt7kx9syu0l 28dasbf6jvgg 10 -70mlc8fwwz \
b5uhxl3wrda8 19 8k89y0xhyydw3kwj2uctmx7wprw9zl 6jnh6q1hlgqd71qkfx0jc312fhuf4sg j 3q8kw4p8okxr4 2wjjz3z1yvtev s 3rpdnzvtqor9rxws9 1dsku0napd7foxyww 11 \
-jfvj0le7eh1trmer ykugug6fm65wbl8u8 1a -aknxnnr3ow39cfxoctnkd8t2zlodslfuzfkv ka07crbbgde8kcae0jors7xiyaks7ptwqfwg t -ly9efix7kqgiu2j7sy4a9 \
1utzp1q1e1vn43sazi1u1a8 12 -le9vtn7kgc2geywlopx4s7 2lkdz2euqvfhyjp86i2kg74 1b n77ehcmil9atfjnbps950ygx56lmeb3e0unn8w9t45 \
123qg7fe0i565cxdcz6ygfgwrnftiojeniv45ug8bnk 1k -29mgwilk9gu9aujy5xa 5gfzxu0mvg0yp738t85 13 11ea2qa3lh6wnqgp9np6n0h0zqme1qt69t \
2r8cqr559sz7hsybze7pz8f2460gs7onxzc 1c blkr0jl2yw8d6b1iqf714fr0dgkzt528dq805tc9i75tn63b2olf rxk0fpy7tq6bnzkvnsiwqmdxhlshm66jb0k4ivn1b0wx40iy3e48 1l \
-2d19w4oagzzhf03q1o3t4hmm185mwayo trpf8556jhrg533lf2be64imulqmv3ss7 23 -ionldbdskcz34d0hoa446h7vixunxji80 0 1d \
-56z54jhgui5suq9v1xao4sximzizkjbhnbmybwcs9jhp4sp5em87vhslwvm0sl64fwel lr4naw1dwhzgins7fyoi110xbrvfjmgf14p3l2488i3yjgk7qyfnjq4fn5dkpr7bjgzz 1m \
-gjkb259fknzbx5mtbdtfikzjj1pa8ehxoekouaysnigk5nuo 26jzb0iee27g2z15ffxff5qpoumhijaip2sw86xwm00cfnznn 24 xgpmdy4ohulhmpxfxoo40g5yxdqekvi6o3r1a7tfmx1xuyo0 \
113fo78osn1ilejjkaisa5pm4qgm9r3ytubn7va0ee05vebu5v 1n \
2qimbs3o1w2qulzlxw0zrx3ejycmf8hkms87d4r8nfwkwvs4pf5hmouxm51ysf4nj2p5ypyi2mykol1pbpikqe9kw1nv6ivbiwa1vk \
7yadybdsq6rh2ga30bqhznsrn5w11epqhc0db7enockmd67857lz1cex5p5mz9zz8q7wrjylwn5n5tfcj4sa6t7rzlru38qq3a1yzr 1w \
-53ppe495l1x2qdc2ckur5k6z6upt7yjkluvy0gnjablcqtl3gi8r0oqvym2or3hiz9uhbshmathp6rzthmbmbi33whsr5hl2vb8kcg 0 25 \
-1g1tytwverndl3iug742esn2lxcy7p3os80bnonmqiuhkgxg7bkwpllusliifvhosi9mz3wrpogi31emeudhcya3ufg2g9y8kjk 0 1x \
-9d5dqnx0ycr3l9xqc6l4lcs54wi5zptvv5eiw5w77ih24wh9r1ccvqs0c2wgbya91d96zqfsuqx8q1030dxtlmde05c8dsno0vy9akbm4nvyg \
cyt4knfcqrqbil8dq20wj9pajo9ucrrvfyaa48tzw9eps5rdharkb2hzgpxmut99kgp2520ru6qs1uf1n9uwcn6q7j2ki628b2v47gpuog7lt 26 \
8avxqn80g4fawsheiyfpq7bxq3o2634ck1e5wkh4c4gt30wlqhj5jjfbwmq0i2reskrenbe9ix883vgjyjhbaqc1osxcxrhijoo09dhnebz0g 0 27 \
-10ndblwlibgdyqzsm8bz5vpo64pcyrxgkxd546a0v54fi3s0l38bw294r4r3nk3a7l35ijvl8bkzl626pbz73jwv5pvjvgif1oax3ghlfcv069p8tji8 \
241c0kwce91lpd2u2b8brao6kgtw4qr178xk2l1pmcksox4khzx9uig6vho9zd2u5nij99sh9dcu9r7tj0a4k9h7ij3zv0n4on77zed0z1xe82nqi4ah 62olrb @29,1 46jion02u2m7 \
18ndzqcfn1h4w @18,1 xcntwx9re7u0safoxds 2hb49offjmhacf9as96y6idjwjt7wlbecl 8tcqwmj77y4glhk2puxi33jpo843opovsw @r,1 \
dyq6mbx75uv16iemmolue9xgve0rjzojwmwlknmqhyc43gcb9c @q,1 \
204o15bgs68sbo9a7f0fuk3ruzixnmj2qv6utpofrbasfcju0xomvt0q1x8p7cwjiu85z64ld69zfytsaocz8ckcoup8lp7rtqxiark @j,1 \
k5117k8ed5yt2p6pckafd4j6h7e9dn4kx3opifyy117x0w5sxgv1blsxs4xy9ybaefanotclr7ohxnr2gn7bou5hfj6eh58glibaocbkwqg255og0 @f,1 \
65nubldmosm5tb2lx9mhkf46cono9y6138uw4336f598i6r00as3rmok2slutsfsu2xledtm9fp847jls7ptgcfpp4l3xcpa82ar5zyaxm0kjb9c3rwhjjfk \
65jj92b9klaidc9t5j438217b3te1f49ranc35lmhteprwrffo1ebt2o2hf1l8lzdozcwxsbn8wd2kyc67if06ryh1szcbn6qrmtu309n9g1s6imd76xweqtgcd \
g1oz8eux9lnckhcmc6h7v4m2s12mvcv6dcu078reibfmuxau6rkz3q68zbwdwl307arkeep6bsyr9t4vfri5x0ojdhafoucjxr58614ohf44lt12nqfgokbx23p9wjk @95,6 @1p6,2 ua4bv @4,1 \
24ayyn @25f,3 @95,4 @1p6,2 5bhuz ilsnk 9ndd3p @t6,3 @1p6,4 @95,4 327koz @95,5 @km,8 19jmp2fiq0sjte31 @1dd,3 2nrhhn @14n,3 @1p6,4 @t6,4 @1xj,4 1n 2s 1i 0 \
@km,3 nu9pv 7fx28 @1x5,3 6 39mu1j @tf,4 @t6,4 @i,2 1 c2agx @12z,2 hb4ib @6,2 3iz0p @6,2 3a4ph 0 @3,3 7 5cpbv @t6,2 2ulm9r @f,2 2ulmp7 @6e,4 @1p3,c 3 \
gjdgvi @fs,2 20 @7n,d 16 @2ii,6 3 0 @2if,4 6krm88 0 1 9yluoa 0 @is,4 @1of,9 @hv,e v @hv,3 @l,3 6 0 1 2f 0 1 gjdgu9 0 @15e,4 1 @i4,2 2 @i4,d @3,3 t6bbp5 \
@3e,1 -1503aj 0 4bqskx 0 2xkfsj 0 @d,3 0 -fgqv @5r,1 o 9 @c,1 1s1tvxs i -9j8qhr 8rv7ts r 2yv0z3ikvweb epn3vsahtmgw 19 2h8uhjzf2g2qxdij68z6kbk8jn3kkx \
4baospksveu02q6pfosrkz5vd3n12ww j 3rte4p7jqrmtj 1joqlzoq8p92u s s8jjdk5rbap4t0u2n fcktyzr07uye8a8e8 1a -42c8yun55p7ae098dnl2745cdu0v1atuf9r5 \
di2egeo3gmkla2dhsshaf2k96ex0ulegbyio t 8p50hls2jv8g3hjshcbl 6jh5hwfox8ffton9h5my6o74 12 -7qfp1yfn7i9e6 1z6wkxd4dyx5ycfvcat 1b \
1nlyqm6iyoybxaxcelqb7ot4v6gyalfe8v5bq0n0d 8xvix8qy6g9woicctquaosoex3jsixidri1sxx94w 1k -px1i0fjy2cov9xtqj0 @6,1 13 -u1rgyhl7qnb2m1hw193oay7x5gltds \
sbc5jtnfjul7zddfsh398x9jat9n3aoolg9 1c waln94gxfj6ppf8ix421p1o7i9kfr18cjunw0knaujeuf4k1s6i3g 13umnyaq50flc9y7lixt4kp173dbzevtt4pdwnj59fjazqnllmbzpf 1l \
evm9qsfw8j9cwkjnp72jj1zhnjlvqbk 359cm7alq7ecvxhhr5wd0zp25792kd6qqdt 23 -u9atc534tilzx5gof42rg9d3c42fp93qqkg @9,1 1d \
-13bt60q6b5kzr8iovabdy75tef7wa2af7erzz66qnxx039k0p6pcvsnzyl jn46kaidcq5wu5lzm8thu6osqum24jv7m3ky8sbcoeup72lvn0bj91g7wrls 1m \
-ab3d1a02rxoep0089z9whftqk35scdx5fs0 290frvowwznil95qeqc2w9grua5arwq47yf9b 24 -u9as7wituqithxmpr9pt35ap8m0vpj0j474 0 1n \
la2g6a92blkdsaoanioucnw6qmw2qk08d0hqh1xmg4gh1jdfw0emwcvv92q9twbkjvfg2dje94y758p0useum45c \
17d0ryp1429hixgdb6db07myvqu70hyra5d6tb817tybh5j3vqm2t9v0kp2spaybv1jqg7y850lyhas4vgaep9e5j 1w \
-1gkykexkcmsak95iks8wtlm6nldaynmgfxe6nx3wthuye1pjv1tdg7h36aup8jqm8j9uqy639i08knjk6dqfhvcw \
1vvc67ckivpszw0ku0ktqxv97fee3wtcyo1v0hkefe0hyob4idhc896aahc7czxdvddo6lu3cjqjj91rz55c1z1t 25 \
-lsra9iqvocf88iqxj7wcvoh2sq88f3mmzsey99fj2eg3hafj95s467slwb17w0y7gzpf10nueu2bspsg5pfk 0 1x \
-1b1rfwbsywp5ukgsl8fo5ttdpust015n1v8erheoln409gr0jg6ucb47dv0bh3l228i9bthziugdm42jxc08g4bze6pqtgez \
1t3s6nunsftpj9gikwknxmsjzxgtwvjlf6jos47v5k5k7bjijo5ntlfvtg7mx88kidajjpg54nivq7tuekzfk471bp46nu42 26 \
ns2n0nk6jhpw0j6ufru5z6wzqfj3di7d4f8om18b93w5g6lt5z24kl0njx56yokdd7zc839daqhjm30wr4bt39kzq50fwqo \
wjw3bxbw7wurmq9agabyte9zyqeyfrspl9ue23xks2s3nrr9u2twspxwq3tgm4a96n9ruq2kbrfv3wx7ahps23inuk3bx21 27 \
-28sks1s0e840oc5mdyh4ns7u0ylgunfelcpbpqnb8rni6jkqs3kjkc6pfbxb39l2x1hk8dple3dd3tag0bx19467xmn701l0dsj1ybk \
4lxp4j7i4okb5a38xxydsvvz3krbu7sc9n9wfx7gb9ofsm3vod581dhgzpdv450u69azoaljiuvgncmp0ib0bgwmnxhxzakq0h6v42r 40448v @23,1 5kh2762mgxb3 1mukfj55zahvk @18,1 \
3jwtlrlx1thyml19yio @y,1 dsyebj73y8hp8r4bw6qo6q5u5r11r5w1nlz4 @u,1 d09zaqgnc5p73helhf2hl03ellctu2cny5r6w9kw0 @q,1 \
fr2yy2soqk27pbw2qb887taxun73wrhlh28yupdpngxz6k3oqxprieo33poo8wbl0c4m2835g7atz2kfpl99ctbls @g,1 \
wxzocd3eblo9xnlxmsz3ezzty0g6qihlls8ptxhnhthcrw1x0shasal2kpvrcaujhhytmsykyty36gm6bwhh9ulvjk556kmnaww @f,1 \
dqmyp1movdd1xnsvzqh1pyhcv5s275tf19x1lo6ul7lg06vp6yk5enqjhd3haajtjh1oog3mfv02jilmmf8u17vls0z1jo7w71sr718m60w \
72wfifngoyhljdoaehyk0ubg9oaul1g96sfcj4neq0ds15xy8zf21vcay3ldwgjdlvs3stzgsrqg6wi8zyosusu74umy6z7grm43yvbo90f0gp \
hicoetgoa65cxcnkrdd5aygtmr9a9o5ryffsqaduxvezeui53yosd9u18pge6vg7pu09ogbeva8mkzino2uf5p8tl0mosfn4yr639g2spwot1sym80 @1mr,4 @u0,4 -7y2hr7 0 -4wa4v @1mr,5 \
@u0,4 -jzwmf @9i,1 10adjx @14,1 9 p @u0,4 @2g9,4 @9e,e 1l5rrjn6wr8csv1n @9e,5 @94,4 @26p,4 j 1e e9 b4 97 0 15 2s 3a 2 1eddcz @1cv,4 4 vjhp7 @9k,2 18bva7 \
0 1 e23n tro8w @tx,4 goy3 @95,2 4ru5x @9q,2 iiz 4rgu8 1 67ent @r,2 aaa6r @9,2 4mml 3pyj4 b 22l9r @1d7,2 8ad85 @l,1 2 711r evu4g @id,c 1 1 @r,1 b @ak,3 \
@85,d @b8,3 @9,5 3 @o,3 @vc,2 3 @f,2 9 @9,2 7 @6,2 n @6,2 1b 0 1 21 @9,2 3q5 @9,2 1njc2j @2l,2 9 @1px,2 1p @9,2 3 @9,2 j @6,2 @92,4 @9,2 7 @f,3 @1o,3 \
@m4,2 @1i,3 @1r,6 @v9,4 @26,8 @u6,2 e @az,e @3,4 @to,7 @u0,2 @x,5 1 2 @9,2 8 @6,2 b 0 @x6,4 @2st,3 1q @c,2 65 0 1 3wuqlt @9,2 4st8iz @9,2 5s 0 1 1t 0 1 z \
0 @1h7,4 g 0 1 4 @1f,3 @1pu,2 7 @1f,5 5 @6,2 4 0 5 @y0,6 3 0 @e2,4 6 @yi,2 13 @f,2 9pvdnn 0 1 6ti351 0 1 1j 0 1 j @l,3 @i,2 @r,4 @zf,f @3,3 @zi,j @3,l \
4hda7 @5k,1 -k5za7 @5y,1 -e9i6v @4,1 j6cid @5w,1 7v82x 0 2ayw1 @6,1 -dvjjz @wx,3 @c,1 2judee i -225oo3j 32bm9a8 r 8rmafkwu87 vz6pi24tfk j vtta5v83 \
8yphlrq9s s -wy5rxlaelmd",
  "ltzt2uuka874 t 3vembe9y1tyvvdq66j4d 60i050t6dzvxjwkaefq8 12 -17j70oxty2n5y6tc 41gdfzgnhch4nj65 1k -1gtp2n5kdbbthuyo 0 13 \
343cvksgtyjeuk8f8gafse86rpnl3uv4 fdxwx46zo20fwv2qpqhrbg0biooygz561 1l 15xl53kufqi38ej6vedvqangz78nptwqo 0 23 -6izija7zonutm36rim95dvcqriiuvrm68 0 1d \
-1zclcwkl8c80apzuzw9wvgs9027dmdjqbapwgu 6b29xej58vkxdzy8uu94u4slecxdn0wsjbilxh 1m -18huuq89kcej1nrwy4kirm6eygtb5q5rs36ayo 0 24 \
2z9bvj2l5usb4wa1dcbcb7x32kyp0z2z5ua68 0 1n -2v5upzurh1zosyd28e4pwqieuzk69c4pw69t2oa9s0 1epobp6yfpi4bje8a9l6nmz7qdxi6jgt5c9g1ctxemj 1w \
-1353kj56l4yutaibyfbn6oqv50ed7ao76ngi301bntp 2tfcnedwvf08n2sgkj6db9yfgrv0d2xmaoiw2pnut92 25 -15ue1ytof4tb4ndlab2lodahiybuce6dkqyo3psxymb 0 1x \
-cg7deqj93neg0teeo50iiwepasgli35m7rw895c6v4r4nn8vku4g b1jfj1zx9gu306xxarz0s83n8s9qduqadb7yujan4y7p3b3a4qvn 26 \
d843q6lxpaz2qd7ux9q95fnwbqhwh7huguo5hxh076u755wdhxc0 0 27 -j17oia39wiyvo4rlgwn1oapvds4re4isfvhj94iyp4jwpeetci8l84wq6lr \
t5jq467vn946qhnefgt519omy6os9lb2mqdxjc1sga4s435xrrb840zju6n 19x6p7 @1t,1 1ga171z 8fs9q9k9rls @18,1 2jig0mee5ubx1cpa8 @14,1 \
34tec82w70j6gco7j0nkwtnbhignuy6yv4 @x,1 72h6sz1ubv6guunj2u9q527r0cpqitadnhf3zls @q,1 1g5lsdd677pogtsf1rhq6fa34ranaio1iayvzlhwsnb4 @j,1 \
2obnnhb4h1v79m1v6zzbj650fnayz3ia8k9lv87s2gqwf69gxhi58g @f,1 1jxjp3t3565p860t76drfakozja54il257qyye4ycbxs9a9b9ulz97vtvg60idc0 \
2phug02nhrq7k28kaexl1t26vc6d5vo4y3gb4cy0ukezcc40km8hq6kiihhtx1gqauf 65hz15bgmo1aiwt7nq9uao3covqsi5bfrwbn1k6kolxjo4im179f4f8dtmbez4sqfkumrr4 @ng,4 -bjz5zj \
@2d,1 1buozn @2p,1 1qyx5 7fx28 @4,1 @2bs,3 0 1 -wjton @ds,1 9d99fv @e,1 bf1uv ilsnk fqmt1b @4,1 @2cy,4 1pvtid @6,1 @213,2 2cjd 0 83gipd @o,1 -ethnff @8,1 \
-8gck5d 0 -2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 6sq0oubyy5hwy68 en84al3oa29jsx3 xzm3g7nuqrhkqv4 3z1wjziwom2jw4n 24h4prh8o67ujog \
4qb06mazm3kcuow @7,1 wwhjg1 @2l3,3 97 @2uh,5 1n @2uh,3 97 0 v 1e r 2 8ce5pf @1gp,4 6 byhgm1 @2cs,8 1f0flj @9,2 lvw0x @an,2 4jojl @l,2 1p4pyj @9,2 232lrn \
0 1 232lq5 0 7 2bsw2v 0 4 qs72t @f,2 qrvsf @36y,d 6 @1zq,3 64r8q g3a6r 1 3ettnn @14t,5 1 0 14 9vr1c9 @7n,2 3bt7sq @2rw,4 15 1 1 1f3xo8f @1k,1 -ioyhv 0 \
2w6d33 0 2bsivn 0 hhmfn @1g,1 qb10t @a,1 -1sn8b @lj,3 @c,1 3064x3a i -cmj38ti3 goy3bu7k r 18xmhq4zvtwj 9xsdol0hn8jk 19 7qu28n7qt29ducwsi1sztfraitzwtkch \
6m5utzlebb3crt2v355qyp5d4zwlwpxz4 j 23e293x5or4ut1 28oyf9i706sec8 s e5l2vxohob8mussag9 6o7ogtz9f6drir22v4 1a -rtrl9esnan1ucd8rs79cjttsj0mydwttvpvz1ol \
1gesx3efe4zys7mtoham1kcln3lret1k4pgf2w68 t pqg5abu4gxupq1eemz97ohif 76f6y6y96dx7gssvhe5te0zgg 12 -o75xhj8sxivvnpdw29kw 17ekumohxbngjy218hg47 1b \
kgguozg8yxbdagbk4jvlg0xy73l5hy6emqi57vtsfnbg6l s6ww16bddz3kz2hcbp9vmopd5x30eyk67666xqefzbwe3g 1k -f52n21ypbex31xc9y9hc @6,1 13 \
-jomkz3dhcv6d0hu0ddxqy38wj6wg1n95wjgu8 3gvu9xgs069xi73234v7esadpzu9nqbho64yeh 1c 1ljqopv2y7s95yrhv3ijdki2ldneiyb7uxji94g0omada3l1p4f5ydywpuv4 \
2f6z4jvonn90qijo1qjm42areisxt939lv1kg0tps51zoe7w9wsxoy4lmi6h 1l 4fptgu7vttvek0hxa5tivaq447cn4lk52ozk0 @6,1 23 -2j141eu0oqgxsd7bl7p6rguhff1fvlkec7gwlc 0 \
1d 16aypvfh3tl0knt09j0wabjw959mrtzho74owaaffq6sc22fu2fozv9u1ejw9af7mgf9 9vmvfjtpo4xm4x1r22kr04axtxhafig3p9xss8cj382o5bkv8o43vhfmghtr31wpqwta 1m \
-6utfdsy1rdgxanhs2ln3pvsz1h966vobmm3al3brb4 uf32dpd910mwecnisyit17beru31jfaqf3czgh3ehb 24 -42pihystndhqmfqbszv5zd3yrp3w90cs9dzbbke4u8 0 1n \
679a5mkru4jyb853pqyv4djhjwd6mtl877ydv33ozyt71t50qurv5odic2pejzern4f22omcg0b4ypcbyipw2mogpclxtxsunbdhc0 \
kufs9cor8qukuee3z5favacez0jc36wf7f6wmg35llo2maxx7nq7l56r8xigz30al2zhtdddaq6skvkgf6trdbq5z1b6w6skyin0sh 1w \
-byfwkp8zwfw6zca2o4hr21a03l6tlsunt8ve3iclr3l4em9sumbrtrn8ywg20iaxal2trlgcw8f6xl87nvhf9j1nq0q1nffq4skni8 0 25 \
-2k71nzrjy9p8cxglkmkyl4htppi5ab5noyfcnvoowca8z8ntwyiwqj5jc7b2crjrky1n4aw9hkhdor9igbuinu1ilqdsu258cu8 0 1x \
-1x664onzbqau1dwx9sk757zlm3mxnt20mcuc7rl8btkcrpxdrmemllgvo5wjmqi4s04ekvq0jfpyqyys7vzfc60pya6wvtyaz2wfhk6yimg3r0 \
2kj3n4powv4k7l7swwmy8kal4pc0q1i1zx9kb5iimm8p8m85cp3mhibt05rl0g0yn2csjcg2u8ss9vfxwf10tiqf6p5bpxu9fealf84dmw1uqn 26 \
ba2k6gc46zmtov55xy2l5w57ed6iwvptjoixt7euzk4bhcxwhc350e3e12idmeux5tugtnvsskw36eak63y2azk28jqu9nfwd2mr8objdhc00 \
ii7xfcc6kmifx1k6kxe1pnptqo057i0edupntwi4iujg4g12jf4hwgrefjx037e4m2k3vaeyuk5nkosdolsypchfqmnxzkgaa24a8tobs0dcj 27 \
-3o3mue9xkmpqxsp9vuo8g4rk66jqlguvxqdwir3tcdxvoa4566jx23x3p309tlh5yvsl1rir5g0olz2ymi4nnxgrauofok9fofyq6uj3pjrvjsamtyh34 \
6yyor9udjawp8l2z9ud513kavupio9yaunk9fmommggsi848p9jq7gzour0inomw1rnuwheuijod19hwk8cgftgzk11o7vis6l6wzl66ccbjxhvrzudxr 1i32gjn @25,1 eiw46r19e6jv \
2rdvstu4wgdfk @18,1 5pxzoy72jofnhur46mfwg @11,1 gtz7rqn13e8vstq5wa8f1ne0rs1vspd9e0o6ps 2j997543r31wp71ykevkf3ly8bi94m9w79a2ydfa7fx \
ecc8wudbuynsrsdwme7aupe3uwucr24can090278n7k @q,1 38g76g5xc6xvjwfp052l6cs02v9oe7qel2o0cjllpvzh6pwgiptv3129ykbojlcix3lh2j37l028s5su4fv850ngiieymyq6avif0u8 \
@g,1 voanjaffw61elfoc14op92hdck1nyxspdcoas8lonx5jcxsgav0m8ep77hyex00eh2oggyetnmhu42wwl0zwm6rtbixuwvoo07mgkfw8i1uhbds00 @f,1 \
jj05806f2vyxxdtpchub1ljn49szjhbummxmyd93gl5ztkkh4ykvksatx1fhfb2bhtkc93pyukkub6utd1tgj11oph1bibmvmchwkc28lhk5v5sxbjmmng074 \
lnh5a87kzm5c4uktwvuihu25w0jbd02smaxz2rir2r2wy8b134mgmt2qu1ppxxbz7k3gm71grgga8unn5wa9bblye9jkecq8f0kadycls8vpg8s16cekg7 \
1ln8lwarp5tw0ia44gvm2x5lkv9mw34f4ywrbmlbss49ocrt5x40082ccq8a9jjr4khm53oti4ot9cxxekw9bw5illdev6lgwtpy61v4kvk0r5fceo1tthokw00 @75,6 -9d99fv 0 6j7s9 @2x,1 \
-2cbbcz @75,7 -1buozn @a,1 1qw88d 0 23kp31 0 @2k3,8 @75,2 830wsf @u,1 @75,1 0 @75,2 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b \
3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 4c7qs7eodabxvf487 @4,1 ldsbl5m67wowt1s4 @7,1 s3mojp @75,5 @2k3,4 1n 2s @31w,4 v 1e 1k 2 fl1l6r \
@lj,5 g33f @27d,2 25erw7 @ux,8 163br @1fd,2 2bbaw1 @l,2 h5ngn 0 1 13yqej 0 1 tq5nz 0 1 tq5iv 0 7 b4pgf @ux,2 2bwb0r @i,2 o5td 4rgu8 @3e6,e @13e,2 5ighn3 \
@1n6,3 @2s2,3 @13k,a 15 @6,4 @1nx,5 z7k3x @1nf,2 177owe @6,2 d @3ex,p w @uu,3 @hp,6 b 0 1 7a3wh2 0 1 999kfc 0 @ux,7 3 @ux,g @3,6 bl2asb @3k,1 9pffh 0 \
dvb3v @mp,1 jql8p @3t,1 863w5 @4m,1 64lwb 0 bz @mo,1 o 9 1xcjjb dwylt2 i -6v6s7229 8l8h0log r 8lmly9h6uyf srmfbtboxog 19 \
g808njnggaqkgdiux8a9yjr8g0uqzeuo3 5kuo78o3p6zcyl4t1k7a7oq2hhz22bmccg j 4j1z43tyri8p7 40b6zupyvgbts s 8zrgsxdeeir8d2zr1 7ghw0i5bs4nsnb8jk 1a \
-11zbkn5ybv9hhtg7uff6wet1m0pvwncmaya55bl 2lqc8lfrxc04egz1w8v3loa1birhq5zhkb6oghs t 1cl7goyntzi9p4km0amun0cj 1noq3612qwqe0pafiml4togrk 12 \
-2t2sznxowt24hpyc4irk 143m2cxruiaf79si3vouz 1b gqfm97rs1zm7613kscac2id6qn5cqm1x8kwu5gwuxkiof 1j5ljbyuqq4avjx14joapsk6kubhw92f8nu730cljhr44s 1k \
-ebe6xhdqwfq9xin7iw3k @6,1 13 -5l6sh5oq2uqacpwcfq958cz3t1yvarfzbahvk dzrd2g3wik33y5zybvzs1beioqmmxeoysk0e1 1c \
ouwrrhx9kbcyoq3n94szp82glawj62reuvyym3twb1d9qwzc8nik9np6o0 r202scud0hzk1bw41y4yb8vpa5vevots5ayt7wzgi1ksws8ognpnjhhg1p 1l \
vvyjejbb5fneqdw4ekxexiwvutvzmf47tzi8 @6,1 23 -dz4dqf83af2sf2ll64sq64ob3vluj0l5x81s0 0 1d \
tngeoj82i9ixoq8322yheiegx1zdhg3x7ecuchvflyat6rycnzm4rt1doz1d44t301l 41oo4y1ygycg7szmaf4xc31rkz76wwtlaipd3vltkewwvxyyml34dbsdgrallm3l6yew 1m \
-3jzapjtbzcr9kkparroihvzcgjk95uk7v76duz4lc mfh8mcl343wc6ddmpek3t2d0hc79cwddgm0m4zz1n 24 -8b0o5rck05wim9zivrptsl8qgnlz8rxdktd72kn40 0 1n \
vwlz8sgpg65jjx4rt9lht79iygcih8tf8tj9ha84xikqv5l1lu3u4v7o8mwkp6dg1qg3k0g6z5m3ncfkr1kkuxkw7fqa0aeaclxc \
22bjuhqb9772hhwgxi4lhb2skum19gyn6deh6urgwi2qd4tgfvt99rxykdhyuqm9zqatlx66puzk49naiwm7ak6290btmke7u6mz1 1w \
-1fvh7t46d5krfr6nruv5vn2nebr85iyyacduqp9p1woyy6w6cdseqny3onivj2iv887b5hkk7xk2zk8k2jqd7mhsi65yduuabbqww 0 25 \
-dzk7duioi5wdmx4igwc5zq7fc185kdeafpelk979ub0a5fa2nmoty9pbw8k9gov38vgt8f0tgsswnil518h50mn3hr6dt1nuo 0 1x \
-281i4tfvcf5su9qo682y3m304lombzbuzdthl8nejzelbrs0n0pwngl7t1b8rdclmjyx5mtyuwaij98kd7y8812b12wd40xa4mpcq5be7mjg \
31ikybozalb3tjgntcxezf8k2grlq6c3o3ep078zjclez1c2jowr0z72kx1ensg7ej9p706asuea29h5yp1cae3kxq1gecd25ch27sfqiobd 26 \
1z1jdy722cjbrf2xg4qzllgje3faaagmktif1nohz93bglksnznjum3mou03drh3fk8f85nc6fbc0iz4yx1ooat6a3ct6qbefjib12mlts00 0 27 \
-1dmp1zt3n30f5xuaen9r7iho72ucj7ohmipor1h3d1nsyjj6i6dijaky8v3fcn9hxhyeuuyd0xjhfnokytbccni3esdfdnr0d8ymamcjx21rxxyez9c \
2oewmzujelfocw9ua6u3z9kztvairlfokjppbdq318m6ecwaxnrh7hh2btxcupczdzpii17peaw3vomlbjy9jwphawui835oxjwzvi0po3rse3epps7 6yhawj @27,1 wgx2o0fy2rv 6e4zemiljhfk \
@18,1 2ub32nltyquni3ty6fabk @11,1 7rx5u4taicl47au4lujpvn81vir4zlr1s6g4cg @u,1 bkkacee30oymximvpzwbwm95rbtrb3vmcpca7ez4ow @q,1 \
lgsof1ve9pfn3gpjt7ptvxc0tg86apppo3blo48ipi2f1p3l6dx7l89cnk5x3l7k2zaki3i3dlznwvpx64lwxsulq7pqapx7s0u0w @j,1 \
587v0grpumwljboivibx7udd0t4ronivnayrq1iyzhta49h6tdlwvrkfq7n7sctx6swpzwudeyq25i3xim2x58f630hqpqjjc2bd2psp6lfs2a68 @f,1 \
7pcmofom3jq3e5diy7jajhw8cnsm8wfvr8mp2prg2nufpxur0ptk4q6npmwxbn0j9gq3qghzkur9s0ub4q41mrpghycbxo3n7y05o8sgb5v66bwj9csg1kw \
42wq2di0niksstef8xfdr82kwto5fi6tlrtl7vqkdwecle6in86dp7i3lx8ksqx1ffg9y6qxkmj8zcdoswf8wi3r85fnfpsxewmyii6y3c99zcabgq0txg7whz \
a695s6d9xul78eoyoofs217atslep12lmvn6rfwmhox6gqbs8nw1xsuys6wrivmk655h0zwe5k39ecllz2ppz3sh7eere63pvxx2rb5cr5sbrg95c1pghi7nskavb4 @v3,4 -8ycmf7 @m,1 -wo2ix \
117lb4 -4g1y9r @4,2 @7c,1 @1p3,4 -71mgsh @8,1 -22kj55 @33,1 -7ad8x @3h,1 5hcl65 0 @2hu,6 @3b6,4 @9k,e b9khp0bulg4sx2vin 6wqp6de87oe6p660w @9k,4 @9a,4 \
@1dm,4 j 1e @1xx,4 15 2s 2u 0 @qu,2 2 3tu8kd @27s,4 4 rdmx3 0 2 x85u3 0 1 10moh @58,1 @v6,4 1hdml @9w,2 c9otj @l,2 yhxt @6,2 5mmv9 @6,2 3x7bj @s6,2 4wi7d \
@5r,1 b 2c86dx @9,2 2c882j @6b,5 10mo7 @vc,2 @v9,d gjdgxu d @75,d 89oqgx @6,5 5ighna 1 5 @o,1 1 4 @c,2 5 @9,2 11 @9,2 t 2r88tn 1 2r88rg 0 1 1s @f,2 z \
@c,2 h 0 1 5 @9,2 7 @9,2 5 0 1 2 @19,3 @x,2 @1f,7 @23,4 @9b,i @ak,5 @3f,1 j @l,g @vu,5 @xx,c 1 @1tu,2 1 ilsnk @19z,3 1 fmyxqb 0 1 weiwn 0 1 b @xf,2 11 \
@c,2 j 0 1 3 @mv,3 @fb,2 @xo,9 @xl,5 @36v,5 0 1 @dn,4 @et,2 3 0 1 3m @e8,2 gjdggv @i,2 9 @21t,3 @2c4,5 @2bp,q @3,6 l4u6z @22,1 -2bmjx5 @1y,1 -24z5p @2o,1 \
h990v @4,1 1yehr @2d,1 f769 @29,1 -dmiqj @tr,3 -aovsh 59wdcs i -597l98xz 6ifypjwg r 3guskp339pl yw8fi8a30n4 j 5e5aj21h 3nnqtoczk s -4a79v9t17433 \
dlx0f4tms13i8 t h27eqyxe9z7i96fu7ud xyxzl16cpo4f0fov8o0 12 -4wlgiv9cvp4lwjk 121du3zndfowie7r 1k -3uhnhlyte36k7m68 9icgizwucx84ljxr 13 \
hp3jcmkq9qnadbn477y2mf4xkjz4npc 3ww12t44xml05qrvxabs5yotdnzytj94h 1l wz7efxugpleemnau1iyd8an0nfe2tm9s bqo38fcesvr0h8bnruzchw2g4zzwglrdf 23 \
-1nak7yvyn537w87p0ofdnocw93jvur5s0 @6,1 1d -5swhja7y6sti8iubs701g6b4w4p3w19qvg6zx frsvutvnrf26yy9gxfhjlctgb3mwsq4dg8tps 1m \
-726y9laa0zwe4qfjsgc8e4pik1oj351ue58g zhjzod88govxon3b37uh31u9oz6jsmru9juv 24 idqd1ccr39dzcrcaeggbbmg09s14mb5cglc 0 1n \
-4nifaocqp8ldscyh6nbxhpgsqgv0qvsph9zf4vv9c 2ydm69na0cddlqcqvx13w21gqdrci9oblem6ne4r3j 1w -18e0dn52pk1tj50kyibmyoe46xwspgxjpwu28qbva0 0 25 \
-1avbjzr2qposefyvn14ie6ifyitb1oehjtx2w2ikjk 0 1x -8t2y6h2qqbvgspj5hb180nqrrtcldy7wvunezrb0f0t12rie1h10 \
8dac5yyntvns3hgia7v67yi44bpg21okk057kpw9z1yery2e2tbb 26 9lgra54ysigksba6cenebotlaxci4aupm5tnvwn7j4fxof6c7ytc 0 27 \
-6my085xgs0e0gkz9e5e82q550we7dv5bqgo6jntgig7f1weu00ucnav7y8 b0ulnn3eesgpw08km6j68ezlj0nbhcvv02k9d83v06kwyzx6qrsju5xumt 1bh3c7 @1t,1 et7yu6v 2f8l2rkp7jls \
@15,1 56oebe9kgk9bp7ym8 @y,1 ti417b7wnwdbmjt982d8il5iz1z6e1a80 @u,1 20tbd4rpx2ka4etst93oznztlqy63z8zqwx5cg @q,1 \
3mf7fjtm7qlbn5nd9g7y5fip9cenvwvr6oain10c3cw @j,1 1vcmvog5bdahooxpzzvtl871mwqvn0uda6xx3bkjq5v2sl4xmsm4g0 \
fm7cohpteyboocc57f95tx8fhxx19l94x3mp9qhgx9bmpkw0jxdg3qeyeb3 vsip1878pcl1cvpvqjaniittip1cvvz40a77dc30rbst5mnmiifcp6qsdtks4xs \
hrmvw9uy4b61qqo5uh5cy9362tslkk07h4pksu23udq9m98j393bkkyqtsn06shv 1478lblze1dpl8v7u66ak64uk0xcxy4synxw8179a0vf93wuhcqir6o84fmaoht9tjshs @1hj,4 @tr,4 qtka1 \
@2t,1 1kgkl3 @2ju,3 0 @tr,5 9vp4mx 0 hbhwqj 0 @1hj,4 1636qv @i,1 @2ap,4 hv678j @g,1 -di684f 0 -dqicx tro8w @tr,8 1uta2xty1cyw4fif 0 @tr,2 xq6p57 @2ap,5 \
@d2,4 1n @2uw,5 v 1e 2g 2 fy13wd @2l0,5 42qjz @1q,1 3 9hh8b @7q,2 @mm,6 5qlev @72,2 16e2op @l,2 fde93 0 1 mb6uf @7h,2 dt69p @c,2 1j8pi1 @2vh,2 1k3e4z 0 4 \
atrfb @7w,2 5evm5 @8q,1 @mm,e @2rz,8 5 0 1 r 0 1 89oqed 0 1 s 0 @2kx,7 @12b,3 @o,3 @22n,3 @12b,18 @cb,5 @23e,5 j 0 1 6ckoqb 0 1 a6ss4l 0 1 g @f,2 @394,9 \
@26,1d @b8,2 1v @c5,2 5ighj9 @bn,2 @162,4 @1ur,6 @9,3 @457,p 46xehj @93,1 -k05sf @6g,1 caj7b @4,1 1ymo9x @4,1 6mzax @6p,1 30vcn @6u,1 -1uawl @yu,3 1pgo0j \
1aqi7o6 i -7ank9825 9m708tog r w9ttwcpewp 4twr4q329uo 19 i8djj1642c5xtc0jslz3wwp9739vyos1h 9daayzq2avyn4noiqsyiub3d0n8ibj0uio j isl4bpy3g9cbl \
kzoubxwracee8 s 4t6ptne2lqkeiif5j 2fvhl0y46pxbok7hs 1a -3i03k4imn2lapgqopsvewn7bl273jkkxpex2of7 6texl53vqwqhnp520kx99p3c0v0eagmow5ijav4 t \
6ywiepyyejuyarwiui4bt5 7456yjhyipoxoqqd1p4ez5b 12 -fxg6jehyvp0wvnd2hyps 1rqj098xddevtn39siplx 1b 4717e0rp1hgu49mvwkpxhc2s2pr7axsv85jm1tfp9969wr \
6wdxrf9gxpyatrk1actvdy1qgj138kpric9o4i4trg8fla 1k -24afoyfv90tb651kjtzi8 5b7l0rqs448ngx9tdk4tr 13 -3cw3g38kn2slrwotq4h6btd59gkmk6smhvk \
1omkrp3bdpvbcqpi6zcj1dljkoitoso7zccx 1c 3ixq7i7ikcg6q8789p4dhoae36bc50e7ohdmk19jerogg48qiyetkcayw \
61p0rt4f4zmgizydy7mlb4ttzdpobouh77f4c7ujk4t78ryv435adrvyf 1l q6jef0outnrrkrx8w0quass8ktry55n8jk @6,1 23 -184dht359an4q9jsy7z31uk4tof5i283b0u8 0 1d \
-i89ks4iqrtz8qjg2csya4sfg9enhok2blbkc0kv8w1w6ondyk5t29bhr3th8m6pwh 6nciewb0g4ct11vst9w5vbcnurgkq80ol9zcgnycmgzupjwl649y4kv86s1efvns55 1m \
-1rucwirqbu1p9l3er2dixg23muapqvo3fs3y07i8 86swpfgushn0wio9qp0kgi9ijavewzatilsxp9id 24 -nhy68mwxdjwaadpegzos7hyem1k9g2170vig54w 0 1n \
3u6zxfcu09qwtbo9qdtg138h1pwcyr7xqybu801fpwrcnwlm126nqjh5tzkihkt99o72sasctdkok14kczbpjh937p7qigoxxcsg \
b55e6ozps8ece9koa4id12x6arjrf8xveewq3894ho4uhh3mpw94oj0on725k1eldj64m6ri417j09rcb3n17grz7t9rnxuj6vkl 1w \
-2ckz8ydco7l5jzg8y33ttgk5se95z546bov0zb2cp7v6j8ndoq8y5uh6ci189cmpp99lx7ivsr34ub9a4f51j0rgi21tj60g1udc \
3ppsq8bwless4r6w3di4ccz23l6l52zagsywp2r1hw1m5tp7kmr1k6c87qcpuogv4ie1je961ceic3943p7oehlbqlr97za6eaiv 25 \
-ifhkfgxve3i6zc4doah2qb8nf7q4g5du4n9tv598gyb1vxbobzbdwo6q82x67pnsnkqnsj8ss3llh69uwrv0tq92s62e7s3k 0 1x \
-2nv524wmxuoxcg87qp9hgswi6fg2105h1138q0fssz7funasre95tlbmcmmj9hb6afkahjuwst1crnygeo4hu6r6o6sndpfyxdfhdap7vcni \
3t0nzqtj4t8gfsk8rxizq6y7fyjbh78i5idtgwwkxheago6wkbetnmr89od2206e4yblm39hybh2r8e1koevqpq2bjoxnxxc3clvongxz49t 26 \
23oioitv23kbbm0jhjco2cx7roooepn4543570ttfnpuvv7u3uged67iljmyqc1egaa4n6p9l0n9rs5imf7r8wqi27170i2pk61h6js4i3uo 0 27 \
-2d1r5zmu8d3njezkp2wfq4xuqnv6e6j3p916zyfnxfme7p479s08gj514o6r94vxwhyn92zoz16adish7zjhvgbh0b505csd5vbzasb8ls9qwgraio0 \
4zwqexsiuuy9e6xa298817pbwvau1z5nzi9iyrlbwv9o7f35zxpkhds02jt7tvlerpqluxqx89q3ztfgzfop8ewchor7kcfs5npk5xf0ghzeyovfsf5 nd93u3 @29,1 4q13834o50zn \
16xv55zv87klc @18,1 trh8wj6y9pyn3pvk6r08w @11,1 afebzyisdhvw1m31gsztwm4qqv7m3qsj3ugw @u,1 2s9kzth9zzii376v12hy1lrofwdor8xr81b2x1pmo @n,1 \
vcka58ap446wao8v1c8gqbweno51recb8qcajish19s434a6iog137jkc4pq3ye7g694ac8kj56s54vjvmw5utith4asl0lpna4g @j,1 \
71z8tol9al292dru9bjgweqw68n51lh196iuexdsa4n9xzjnmehyg4qch4i7zy2blnon5irnpq0i3tg7egfc6szu1dlr7f0zfifaa2gugzw91q80 @f,1 \
egi1kjvif9sz6v5goxr78jduo989tk6yvl4u23nj2s3v8oyyvnbs7aaze157mj4pr96ub3lzijb1i7xxzf7yhxh9pdkf1t0sob36ru8ryoxsz0ebm7gw0e8 \
6ytsrqfme273h9dcl3842h45kkn4ihvhz5eyas2fr3enpduggyt7sibnxir2n00azx4ry2kcflac1u9c8kozqyxhwnlt40th3u5w1je036hm8bo5otujujufc1 \
izflctq3nt6j66reuy53wflclqx70blssibgv31xfr8ldu45pzel1k5tpdql9w3ez55j7qmtxka7t3k9qwtz79d84as78t3f0s6n71xdqj1ox4hv95uwzmpt3nwyyo @c8,6 @yu,2 -7z615 @2x,1 \
-12hqcv @b2,3 0 @yu,5 npkw1 @4,1 mg493 @9o,1 @1tr,8 @c8,2 79hrld @c8,5 @pa,8 4syr14405ztkmf27t @yu,3 rhy1ax @c8,5 @1tr,4 @yu,4 @c,2 v 1e 1a 2 u0qdh \
@2m6,2 @15z,3 1fto17 @2mu,8 33cp @3zv,2 1nf5n 0 1 h1mxl @c8,2 5c0l 2bq2y 1 fm25f @c8,2 68tnh @2es,2 11t5sp @2mo,2 2bu0hd 0 1 15wke9 @3ix,2 @c5,d @75,2 \
3ssz5k @7h,2 g1urr @jd,3 @3q5,7 16 @r,7 @f,2 n8va7 0 1 dydzsd @i,3 @zi,6 @8b,a z @x,9 4 @zl,2 89oqfv @r,2 @2nr,7 @zi,a 1ag89z @ki,1 3km5t @3p,1 22tvd \
7fx28 14hb5b @2w,1 674jd @34,1 1zjc5 @4,1 -2g5l ilsnk o 9 2b56ug f8cb93 i -d85mbon gx9oi3c r 2sbska5u96x 8eaaewl60hs 19 27w3u3xb83ojz5wguo2737x38wcswgbkd \
yhhwsq7zqznbgmnjybabiy2a2eq0lwni8 j mb5znvtdsg4 i33nxi1wsh1 s 5jadl6jl6mpexg6e9 45k0llfxvzy1frlkw 1a -25zco72chkrhjgny0dkjcpp1rhsdb0qtthbnn3 \
654fs9i7edw5wxvgqwlfnn881j9enjt26lnuv4 t 1kl2vo3zq6gs1qlkay8253 5qwxfqft39mms6bpochhpnk 12 -3ue39w3dzcvcs7zups 3v0janrf6othe9fxzjh 1b \
6tkocenriwstkpsyp5auwy2tggtj920hbkeqaxbmudnyr nlszmduukb6rrwy0poix16o58domf69c5yks8x7mca4cg 1k -2ozjom4p58j5ybx474 7bea190srtz0r0u7jz 13 \
-eeh2naivdmk5aoruuwizxe4ep81rbdozr4 3b0eq0ymw6gcx3fdvjn12q2rhwdb4rqft1d 1c 47o6plj17n0e3zwlq6pcwhqmkvl6jfihh59ysrw0lb7vu06923znxei9 \
4vymtfaq2b1pw72lij434qsundl6bp44ub5yfn6llwy10brnl7izr1n5 1l 2arni3w2q437bnc25akojr5zf3c8x64dmo @6,1 23 -3ehsp331gkkfksptmii8uw3ixybv2va7oxs 0 1d \
hsbhnh85hjnez5xmwfi5saawlpb2a338uuri74owohfuammsaplhl2p89hbaycliz",
  "7rbkm1t59ckre73ih5dwhrljwl72fl7hdrpd5kw4qsp0d7ziuqr5d3e2s75rjqo9z4 1m -7akta3itbqovoul516xequvgx0e72x4g2y8vubk 19oxnkxf2sy1xyclffsh6t8n2nbrex45p4lq0jft \
24 -dd26425gbla68rgycaaaen0t9zi1jdhq8x0zwn4 0 1n uw7ljvfjtzeu3sf4j4aqk7pqjfbgkoyll29yhpn60e4jpbta5xgqw1zsr6lkmj2iau6iy963joa43g5z5lb8358l9sq8zoi68 \
1wqvtsmifba3d7obl02wt58ddmrumdhteuiawqhozy11v9pieb0xcas0za8bcat7npbasfd9k9r6oriolzr437jv8mjrcn6a6v 1w \
-1dz08hsk03yoxftzpogs821x08nbyqtqjd3pzcgvpe64qukadrcvo70z0i9zj5dk5yu9e34wpzjfcq99t42x5ak57xc8i34buo 0 25 \
-d0bsf1tw2qlnc2niyd3zoxn14otnsi5eh98g0b74o9350uebkyx956jrhiycl5xwievy3ggkmg7c0gnnroubw991sksoow 0 1x \
-1186937m8n0aeg024nyiis8qx6yw0zk4s5sx9sficyzi6rvbdgatpr5byru537cqohba957omkj6nn7yoa21yu7n4u9g0z6xbzlsbgj86 \
1g2sehv3vgfp7qfgwrkzrajmzn8m5povf29blun6xxukdrrvhau36giorxhiluq61xwkuc6z6vyupdd3o6wc07zswwrwd9grileim83vn 26 \
6kpcbkw1ug0kg9dc75brrukjwfn5te7sqjrfmeojnu2fuul2swtbgb671dh0cke8f903ezrrgintmjtlawttcf9671q6exvzv6c8pybk \
aeyhartkovxuchhs5iljuwq74nbmqqkom1v4dbu6sdb9ycrw9d7u3axr6p3pyy17l6ikgu71dldc9vf4u6gsueczdr6h1w5i4a3q1mdj 27 \
-ate05feic7eodj5g4bvu3uo9f7y651u2n2r9cxlpwt7rzze5z7ayo8585dplddov7mtcwqi1mv4d48z6eg5g6ptdb9qa94ko3lkzrtomplvve2o \
mi35294y5n0fx3qy54fnklg4akupw47jh3ifnq5e6878xi259ccehnkosytcnw8bv75krb2vtkd9igmjp09nkmgv8fl5dkvyw7xodphqey0llch @1y,1 @27,1 @1o,1 3hyac7kti7eo @1e,1 \
a99v9bm10cb5rtha8sg @11,1 1one1g2wz0w500pn1typyku25olhuxo82ups @u,1 1io8ahbs6mmyxlvcst3xfj6u7e0hyzdfo5itb7lz4 @q,1 \
lsf1decxbkvbxabg1sptux3ywbz4612pj5oget19ezutnfab49h4mm3nhhd7em0rztzufv0z6uzm4j239gzy65dzfpb6f55se8 @g,1 \
herlzpgol646me7j5vbg7ijx857g3bwaafw18549n7mtb7l5d4z34dwmfsergs2yezn04lfenh2tdiqczu0v4vp52k98481hjzqu3jplmbcw @f,1 \
1txylsk80pptroz4p3wrbo22jdk04aj9doku595a1kuh6dizekpku2pq5clc0vvtbkuan7mflomlmy5u928te5j9ir810ig9xmhknse0b5ahhbi8ogzk \
1w0c5iwz5kri4mjy12p9tjd99i2hupreax7k50qbsgkcd4er38iuxx86q0lqynrfhdpuw0v209x8tfrwpw6dxfzk6rqxncjbxocmwlj2aos9izh44508heb \
4qynvazaim6ezgobg9ss4wins988clf43xp6u4io8pyqkpfmn336ge0nz3mok9jwdimnni0esggfrzm3gvlu27buhck10ev0u1ur5ezcawj6bd035v9y3j7045c @y0,4 -21fu9l @8a,1 -d8c5nz \
@o,1 -8m0zm7 0 -1ne5hl @2x,1 @y0,4 -cpvnyl @a,1 -9cka5v 0 -7z2w7 @3f,1 3stnj1 @c,1 @1t3,6 @2n3,4 @8q,e ncwkxtb6ln25juen3 dthecqsgfcsdecc1s @8q,4 @8g,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0140Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0140Rows : Rows :=
  SourceModel.build half0140Geometry HalfCapacityData.lines
def half0140 : Input :=
  mkInput 46 2 .bound
    (18006824581507808715761217965285939395145758353042950061203003448499430513463859 /
      122606936725258910686592011251253393473494463990794283750000000000000000000000000)
    half0140Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0141Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0141Rows : Rows :=
  SourceModel.build half0141Geometry HalfCapacityData.lines
def half0141 : Input :=
  mkInput 47 0 .bound
    (856330844456008937089892954975875680515771 / 4166666641666666700000000000000000000000000)
    half0141Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0142Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0142Rows : Rows :=
  SourceModel.build half0142Geometry HalfCapacityData.lines
def half0142 : Input :=
  mkInput 47 1 .bound
    (251099825415746784288967342301603988981831045168405440354710666219909899 / 2268228333953746517877673582393738138905203833750000000000000000000000000)
    half0142Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0143Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0143Rows : Rows :=
  SourceModel.build half0143Geometry HalfCapacityData.lines
def half0143 : Input :=
  mkInput 47 2 .bound
    (2880848539027737151072365905825089454774105944010446944910217794586205297 / 21774991962405982450838772913098831451918669007500000000000000000000000000)
    half0143Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0144Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0144Rows : Rows :=
  SourceModel.build half0144Geometry HalfCapacityData.lines
def half0144 : Input :=
  mkInput 48 0 .bound
    (30524334384654631453055275037364686212515808747687 / 138888887916666668611111110000000000000000000000000)
    half0144Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0145Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0145Rows : Rows :=
  SourceModel.build half0145Geometry HalfCapacityData.lines
def half0145 : Input :=
  mkInput 48 1 .bound
    (103297776592582242342635843729838559632875988193420010172641413881939707 / 735641621087195085206747152714267513555234297500000000000000000000000000)
    half0145Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0146Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0146Rows : Rows :=
  SourceModel.build half0146Geometry HalfCapacityData.lines
def half0146 : Input :=
  mkInput 48 2 .bound
    (127828745331641349110383803529210181916064218877683571376763262046225309 / 850585625232654944204127593397651802089451437656250000000000000000000000)
    half0146Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0147Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0147Rows : Rows :=
  SourceModel.build half0147Geometry HalfCapacityData.lines
def half0147 : Input :=
  mkInput 49 0 .bound
    (63803362417028212113094199675024163222688086289147 / 312499997500000005312499996875000000000000000000000)
    half0147Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0148Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0148Rows : Rows :=
  SourceModel.build half0148Geometry HalfCapacityData.lines
def half0148 : Input :=
  mkInput 49 1 .bound
    (276108725723787553030829122473211748155860462908993925183981824546393883 / 2268228331685518179387470387535658166795305750625000000000000000000000000)
    half0148Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0149Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0149Rows : Rows :=
  SourceModel.build half0149Geometry HalfCapacityData.lines
def half0149 : Input :=
  mkInput 49 2 .bound
    (1431787077550080768821370954669404638563748322683709159138451529065309077 / 10887495981202991225419386456549415725959334503750000000000000000000000000)
    half0149Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0150Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0150Rows : Rows :=
  SourceModel.build half0150Geometry HalfCapacityData.lines
def half0150 : Input :=
  mkInput 50 0 .bound
    (5760905534850312986353800633015372164395009 / 24999999925000000050000000000000000000000000)
    half0150Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0151Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0151Rows : Rows :=
  SourceModel.build half0151Geometry HalfCapacityData.lines
def half0151 : Input :=
  mkInput 50 1 .bound
    (265130345260296723869949107243306508961379173891458451504238599781803285257013 /
      2519943442439169855239075046657134366982610202828733750000000000000000000000000)
    half0151Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0152Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0152Rows : Rows :=
  SourceModel.build half0152Geometry HalfCapacityData.lines
def half0152 : Input :=
  mkInput 50 2 .bound
    (4209052164980872749817333176613753543120031626262089788821090139086671299957 /
      31499292841493865007550699318275068587847580041091718750000000000000000000000)
    half0152Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0153Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0153Rows : Rows :=
  SourceModel.build half0153Geometry HalfCapacityData.lines
def half0153 : Input :=
  mkInput 51 0 .bound
    (158900636605252594504044964950926743874667 / 694444443055555550000000000000000000000000)
    half0153Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0154Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0154Rows : Rows :=
  SourceModel.build half0154Geometry HalfCapacityData.lines
def half0154 : Input :=
  mkInput 51 1 .bound
    (115999882121804548204698908260546883634999680456779534804437477402149690593831 /
      944978788079752320135650679773463497406240772993100625000000000000000000000000)
    half0154Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0155Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0155Rows : Rows :=
  SourceModel.build half0155Geometry HalfCapacityData.lines
def half0155 : Input :=
  mkInput 51 2 .bound
    (31990157170413900930394527956071642138358466751520915310242353149329 / 236244697492427475018767619980901114313362421875000000000000000000000)
    half0155Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0140, half0140Geometry⟩,
  ⟨half0141, half0141Geometry⟩,
  ⟨half0142, half0142Geometry⟩,
  ⟨half0143, half0143Geometry⟩,
  ⟨half0144, half0144Geometry⟩,
  ⟨half0145, half0145Geometry⟩,
  ⟨half0146, half0146Geometry⟩,
  ⟨half0147, half0147Geometry⟩,
  ⟨half0148, half0148Geometry⟩,
  ⟨half0149, half0149Geometry⟩,
  ⟨half0150, half0150Geometry⟩,
  ⟨half0151, half0151Geometry⟩,
  ⟨half0152, half0152Geometry⟩,
  ⟨half0153, half0153Geometry⟩,
  ⟨half0154, half0154Geometry⟩,
  ⟨half0155, half0155Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0140_accepted : GramData.Row.Accepts ⟨half0140, half0140Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0140_check : half0140.check = true := half0140_accepted.1
theorem half0140_source_check : SourceModel.check half0140Geometry HalfCapacityData.lines half0140Rows = true := half0140_accepted.2.1
theorem half0140_box_check : SourceModel.checkBox half0140Geometry half0140 = true := half0140_accepted.2.2.1
theorem half0140_geometry_check : SourceModel.checkGeometry half0140Geometry = true := half0140_accepted.2.2.2.1
theorem half0140_role_check : RoleBinding.checkInput PartitionData.boxes half0140 = true := half0140_accepted.2.2.2.2
theorem half0140_source_rows : half0140Rows = SourceModel.build half0140Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0140_source_check

private theorem half0141_accepted : GramData.Row.Accepts ⟨half0141, half0141Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0141_check : half0141.check = true := half0141_accepted.1
theorem half0141_source_check : SourceModel.check half0141Geometry HalfCapacityData.lines half0141Rows = true := half0141_accepted.2.1
theorem half0141_box_check : SourceModel.checkBox half0141Geometry half0141 = true := half0141_accepted.2.2.1
theorem half0141_geometry_check : SourceModel.checkGeometry half0141Geometry = true := half0141_accepted.2.2.2.1
theorem half0141_role_check : RoleBinding.checkInput PartitionData.boxes half0141 = true := half0141_accepted.2.2.2.2
theorem half0141_source_rows : half0141Rows = SourceModel.build half0141Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0141_source_check

private theorem half0142_accepted : GramData.Row.Accepts ⟨half0142, half0142Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0142_check : half0142.check = true := half0142_accepted.1
theorem half0142_source_check : SourceModel.check half0142Geometry HalfCapacityData.lines half0142Rows = true := half0142_accepted.2.1
theorem half0142_box_check : SourceModel.checkBox half0142Geometry half0142 = true := half0142_accepted.2.2.1
theorem half0142_geometry_check : SourceModel.checkGeometry half0142Geometry = true := half0142_accepted.2.2.2.1
theorem half0142_role_check : RoleBinding.checkInput PartitionData.boxes half0142 = true := half0142_accepted.2.2.2.2
theorem half0142_source_rows : half0142Rows = SourceModel.build half0142Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0142_source_check

private theorem half0143_accepted : GramData.Row.Accepts ⟨half0143, half0143Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0143_check : half0143.check = true := half0143_accepted.1
theorem half0143_source_check : SourceModel.check half0143Geometry HalfCapacityData.lines half0143Rows = true := half0143_accepted.2.1
theorem half0143_box_check : SourceModel.checkBox half0143Geometry half0143 = true := half0143_accepted.2.2.1
theorem half0143_geometry_check : SourceModel.checkGeometry half0143Geometry = true := half0143_accepted.2.2.2.1
theorem half0143_role_check : RoleBinding.checkInput PartitionData.boxes half0143 = true := half0143_accepted.2.2.2.2
theorem half0143_source_rows : half0143Rows = SourceModel.build half0143Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0143_source_check

private theorem half0144_accepted : GramData.Row.Accepts ⟨half0144, half0144Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0144_check : half0144.check = true := half0144_accepted.1
theorem half0144_source_check : SourceModel.check half0144Geometry HalfCapacityData.lines half0144Rows = true := half0144_accepted.2.1
theorem half0144_box_check : SourceModel.checkBox half0144Geometry half0144 = true := half0144_accepted.2.2.1
theorem half0144_geometry_check : SourceModel.checkGeometry half0144Geometry = true := half0144_accepted.2.2.2.1
theorem half0144_role_check : RoleBinding.checkInput PartitionData.boxes half0144 = true := half0144_accepted.2.2.2.2
theorem half0144_source_rows : half0144Rows = SourceModel.build half0144Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0144_source_check

private theorem half0145_accepted : GramData.Row.Accepts ⟨half0145, half0145Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0145_check : half0145.check = true := half0145_accepted.1
theorem half0145_source_check : SourceModel.check half0145Geometry HalfCapacityData.lines half0145Rows = true := half0145_accepted.2.1
theorem half0145_box_check : SourceModel.checkBox half0145Geometry half0145 = true := half0145_accepted.2.2.1
theorem half0145_geometry_check : SourceModel.checkGeometry half0145Geometry = true := half0145_accepted.2.2.2.1
theorem half0145_role_check : RoleBinding.checkInput PartitionData.boxes half0145 = true := half0145_accepted.2.2.2.2
theorem half0145_source_rows : half0145Rows = SourceModel.build half0145Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0145_source_check

private theorem half0146_accepted : GramData.Row.Accepts ⟨half0146, half0146Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0146_check : half0146.check = true := half0146_accepted.1
theorem half0146_source_check : SourceModel.check half0146Geometry HalfCapacityData.lines half0146Rows = true := half0146_accepted.2.1
theorem half0146_box_check : SourceModel.checkBox half0146Geometry half0146 = true := half0146_accepted.2.2.1
theorem half0146_geometry_check : SourceModel.checkGeometry half0146Geometry = true := half0146_accepted.2.2.2.1
theorem half0146_role_check : RoleBinding.checkInput PartitionData.boxes half0146 = true := half0146_accepted.2.2.2.2
theorem half0146_source_rows : half0146Rows = SourceModel.build half0146Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0146_source_check

private theorem half0147_accepted : GramData.Row.Accepts ⟨half0147, half0147Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0147_check : half0147.check = true := half0147_accepted.1
theorem half0147_source_check : SourceModel.check half0147Geometry HalfCapacityData.lines half0147Rows = true := half0147_accepted.2.1
theorem half0147_box_check : SourceModel.checkBox half0147Geometry half0147 = true := half0147_accepted.2.2.1
theorem half0147_geometry_check : SourceModel.checkGeometry half0147Geometry = true := half0147_accepted.2.2.2.1
theorem half0147_role_check : RoleBinding.checkInput PartitionData.boxes half0147 = true := half0147_accepted.2.2.2.2
theorem half0147_source_rows : half0147Rows = SourceModel.build half0147Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0147_source_check

private theorem half0148_accepted : GramData.Row.Accepts ⟨half0148, half0148Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0148_check : half0148.check = true := half0148_accepted.1
theorem half0148_source_check : SourceModel.check half0148Geometry HalfCapacityData.lines half0148Rows = true := half0148_accepted.2.1
theorem half0148_box_check : SourceModel.checkBox half0148Geometry half0148 = true := half0148_accepted.2.2.1
theorem half0148_geometry_check : SourceModel.checkGeometry half0148Geometry = true := half0148_accepted.2.2.2.1
theorem half0148_role_check : RoleBinding.checkInput PartitionData.boxes half0148 = true := half0148_accepted.2.2.2.2
theorem half0148_source_rows : half0148Rows = SourceModel.build half0148Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0148_source_check

private theorem half0149_accepted : GramData.Row.Accepts ⟨half0149, half0149Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0149_check : half0149.check = true := half0149_accepted.1
theorem half0149_source_check : SourceModel.check half0149Geometry HalfCapacityData.lines half0149Rows = true := half0149_accepted.2.1
theorem half0149_box_check : SourceModel.checkBox half0149Geometry half0149 = true := half0149_accepted.2.2.1
theorem half0149_geometry_check : SourceModel.checkGeometry half0149Geometry = true := half0149_accepted.2.2.2.1
theorem half0149_role_check : RoleBinding.checkInput PartitionData.boxes half0149 = true := half0149_accepted.2.2.2.2
theorem half0149_source_rows : half0149Rows = SourceModel.build half0149Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0149_source_check

private theorem half0150_accepted : GramData.Row.Accepts ⟨half0150, half0150Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0150_check : half0150.check = true := half0150_accepted.1
theorem half0150_source_check : SourceModel.check half0150Geometry HalfCapacityData.lines half0150Rows = true := half0150_accepted.2.1
theorem half0150_box_check : SourceModel.checkBox half0150Geometry half0150 = true := half0150_accepted.2.2.1
theorem half0150_geometry_check : SourceModel.checkGeometry half0150Geometry = true := half0150_accepted.2.2.2.1
theorem half0150_role_check : RoleBinding.checkInput PartitionData.boxes half0150 = true := half0150_accepted.2.2.2.2
theorem half0150_source_rows : half0150Rows = SourceModel.build half0150Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0150_source_check

private theorem half0151_accepted : GramData.Row.Accepts ⟨half0151, half0151Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0151_check : half0151.check = true := half0151_accepted.1
theorem half0151_source_check : SourceModel.check half0151Geometry HalfCapacityData.lines half0151Rows = true := half0151_accepted.2.1
theorem half0151_box_check : SourceModel.checkBox half0151Geometry half0151 = true := half0151_accepted.2.2.1
theorem half0151_geometry_check : SourceModel.checkGeometry half0151Geometry = true := half0151_accepted.2.2.2.1
theorem half0151_role_check : RoleBinding.checkInput PartitionData.boxes half0151 = true := half0151_accepted.2.2.2.2
theorem half0151_source_rows : half0151Rows = SourceModel.build half0151Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0151_source_check

private theorem half0152_accepted : GramData.Row.Accepts ⟨half0152, half0152Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0152_check : half0152.check = true := half0152_accepted.1
theorem half0152_source_check : SourceModel.check half0152Geometry HalfCapacityData.lines half0152Rows = true := half0152_accepted.2.1
theorem half0152_box_check : SourceModel.checkBox half0152Geometry half0152 = true := half0152_accepted.2.2.1
theorem half0152_geometry_check : SourceModel.checkGeometry half0152Geometry = true := half0152_accepted.2.2.2.1
theorem half0152_role_check : RoleBinding.checkInput PartitionData.boxes half0152 = true := half0152_accepted.2.2.2.2
theorem half0152_source_rows : half0152Rows = SourceModel.build half0152Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0152_source_check

private theorem half0153_accepted : GramData.Row.Accepts ⟨half0153, half0153Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0153_check : half0153.check = true := half0153_accepted.1
theorem half0153_source_check : SourceModel.check half0153Geometry HalfCapacityData.lines half0153Rows = true := half0153_accepted.2.1
theorem half0153_box_check : SourceModel.checkBox half0153Geometry half0153 = true := half0153_accepted.2.2.1
theorem half0153_geometry_check : SourceModel.checkGeometry half0153Geometry = true := half0153_accepted.2.2.2.1
theorem half0153_role_check : RoleBinding.checkInput PartitionData.boxes half0153 = true := half0153_accepted.2.2.2.2
theorem half0153_source_rows : half0153Rows = SourceModel.build half0153Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0153_source_check

private theorem half0154_accepted : GramData.Row.Accepts ⟨half0154, half0154Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0154_check : half0154.check = true := half0154_accepted.1
theorem half0154_source_check : SourceModel.check half0154Geometry HalfCapacityData.lines half0154Rows = true := half0154_accepted.2.1
theorem half0154_box_check : SourceModel.checkBox half0154Geometry half0154 = true := half0154_accepted.2.2.1
theorem half0154_geometry_check : SourceModel.checkGeometry half0154Geometry = true := half0154_accepted.2.2.2.1
theorem half0154_role_check : RoleBinding.checkInput PartitionData.boxes half0154 = true := half0154_accepted.2.2.2.2
theorem half0154_source_rows : half0154Rows = SourceModel.build half0154Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0154_source_check

private theorem half0155_accepted : GramData.Row.Accepts ⟨half0155, half0155Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0155_check : half0155.check = true := half0155_accepted.1
theorem half0155_source_check : SourceModel.check half0155Geometry HalfCapacityData.lines half0155Rows = true := half0155_accepted.2.1
theorem half0155_box_check : SourceModel.checkBox half0155Geometry half0155 = true := half0155_accepted.2.2.1
theorem half0155_geometry_check : SourceModel.checkGeometry half0155Geometry = true := half0155_accepted.2.2.2.1
theorem half0155_role_check : RoleBinding.checkInput PartitionData.boxes half0155 = true := half0155_accepted.2.2.2.2
theorem half0155_source_rows : half0155Rows = SourceModel.build half0155Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0155_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0140_check, half0141_check, half0142_check, half0143_check, half0144_check, half0145_check, half0146_check, half0147_check, half0148_check,
    half0149_check, half0150_check, half0151_check, half0152_check, half0153_check, half0154_check, half0155_check]

end DiskCovering.N19.Hexagon.GramData.Block008
