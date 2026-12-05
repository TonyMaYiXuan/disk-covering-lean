module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block034
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6639, String.intercalate " " [
  "g fv m8 97 b4 1 2 @4,2 kx m8 1h 2s 3h 0 1 gjdgxs 2 jty5ed 0 1 2t 0 3 1 3b2ozk 1 @c,3 8osrm5 0 1 17xr 117lb4 6 925lz @9,1 1 1 5yc1s 3 @f,2 1 2uil 9awbs \
1 1dao59 @6,2 42o6v 89oqgw 1 9343f 0 1 qf0hf @9,2 tpvv ilsnk 7 1zhtz @6,1 4 layc5 44ud8g 1 24onv evu4g @19,3 1 4vqb @9,1 2 @13,2 1 1 0 @3,6 3 1 gjdgxr 1 \
2 0 1 5 0 1 k 0 1 6ivk78 0 1 a0hwnj 0 1 b 5ighn9 1 4 0 1 7 @o,2 @6,3 1 @c,2 1 0 1 2 @10,5 @1f,8 @3,x g 1 gjdgxv 6 @f,9 2 @3,5 3 @2r,5 8 0 1 e 0 1 u 0 1 \
2n 0 1 dmncwv 0 1 2wq3pl 0 1 3d 0 1 14 0 1 l 0 1 d 0 1 9 0 1 7 @13,5 4 @1c,5 @3,6 @1r,6 @3,6 @3c,w 4 @5o,6 4 @2x,5 1 m1tyl 1 e7 @f,2 gjdgf8 0 1 1e 0 1 2 \
1u5hvr @3u,5 @60,3 @i,2 @5u,c @5x,18 @3,3 hauywj @8t,1 -28wznb 0 d29p ntc74 1cpkip @6,1 5izwd 0 ctm5 @af,1 -1q7cb 0 q 9 1tbch 7v8bau i -iv8qmw91 oa63rnpc \
r 2iqov3cu1gz 6i7f3ofmgao 10 qzp0cl3hk7 i2kly7ved9mo 19 226zictyix8gz8b3r91f5saom6dg t8lg92f9qgqubbx96on64mzrbhvad j 1i5po912pyp81 89xhvdr5ov34 s \
nc4hy7dn393wtnj1 3uktcp78fdx2qhfk 11 -yju7s6hzmy9af0et usmitllvf3clvvgg 1a -oetbsodooqi90hlp2f3gkpblhy1ywbwoo 1nsg155nvgvx76qhzlhjvcsm6s2645pnqb t \
4nubpzdl0w075w0gn5ms0b1 grtdxngrvva1vm5ongfa0c0 12 3vbuiod858jh6h91hm5z6umj namtcqlaq9fylwrw8kt7wgo0 1b 2v84fdapycfbvwfrmcwrm6qiaxt9vffq3zjfhv4e8 \
10jr3sta0xqh75conkjg1h3ygyzu2zvp5uzwtojb2l 1k -6h6fmd0fwnr37ak0kjk kv8sclv9tlcjh87aww5 13 3l49znwz19b32bo06ehqji2q50b685jelf67p \
dvap5tfwub9l3xdwtc3iqiu04ocs2oqx025yq 1c gkvkjm1gh9a4fmi08o50rqcdyee7fa2ldvwut0w7oh2rxbyp8u4hkw0 5bhkaq0f7a83oztk41g8o78imcfin3q6pra166upixqdunssbtkbvbnd \
1l 199dy9sv6s6gooxgvv93220361j52zpl7l6o0 6xnckwpyf5msjyoyeo1rd9f02c6e1cdgi12zd 23 -37shqbl68xb08bbwuqcfjde02e30a73czy800 0 1d \
-4erhloh6b736xuwqfmb7egl4so21mdsphnmis5c45kgrncvy4ufoyikvy6l97n5tj7oqo 2pnc6s87wf4asunpoen48jlafuuhr4ie7eliw5mgkga6uxmqab4qba7i34pphvbw210ip 1m \
hugpowarq44jnucpqlajxcnhpsm1jw1hh3ielm9l1arz1lsc0 pglzmqfuaxz0xig11dnlc5bvqatz6jyza7r91jowlq75mxz65 24 yti78ld42cm24cvtqjr6alxpeg7ui3phvwyqmr7h1ivydi4qo \
0 1n 20t1477226exrhjvy4uofc7ue2elsn3p6s0rb50tab1ecux0in1bh9n50el8k88cac5hk63z8qoiwsxzudlwh0ih4nfzzfgf7a60w00 \
4if4jsnxeoowfvcjbfpre5g9xeli5fzr5uofug0jskq4wto5i9g6rwfcfkbsunh0wf9ecdr84hlvdc5hre40gv724il1an9c246s8n7 1w \
-3l9l8rmrnk8g602713vhojitj0t4yzxjl11l754u0gpalkosxcsgwsumkkkwqgbxxhhx66gu66ypjgnxveal7u0th85zi05ssllmlmo 0 25 \
-p9le8g3qojgpmwlvcxmx6mrgjtnwe2k4ddnbd4lokljsvhdrv2nfbisyl8x1vqnvt9wpvo1zcraubepw6hbvydxt4opldpqzq0hs 0 1x \
-bydtskosf11oh3xxut0yvxfy5nkwignx7rtcz0oc6gypd4ecu7f46uzugrc3rwi7ti7ftv98gucgo76x096tmna1m5sxmhohwhps8t4kqnx5mr \
f1bqcikzcmb2ijbvz9ondelm6c5jc5pi4b0r97fgu35vuj94l2outrh9k1rgndgd88zzze4rnn4bt0amqg986wil7p50v4czdus0qadp49418j 26 \
ebxj8qi21ngu3hpc8967l6vjl1hhymxju8m5suqd4u4ba403wkkkd7z3lwqzieilys065dqa9sxauaw40x0nl1k7xy547hb0tcl8mlzulp3fr0 0 27 \
-4v87li7f0filgzrhn2qvql0w9kjb1dlpui0ylp13efsbce3jyap1g5bxou2ukuengn0i41lfydl2jqeg2kiwmfcpvpnie7b67opx4bui062dgt776i77u \
9sochwwz62pmcuw32e0vzviba6lmeyhrqpuskbklf7lajpw4bgri8thybkawmiz2ued5zynvzx0nb3pz0zn0y4crvbjuf6j2xeekxwdbhx3496ucge4rp 3xm5nf @2b,1 1v18ire7kw7 \
7888s35cy3uo fnfl9gegd70elx5h6o3r 1mo5f8u6xth2dhcnen4e8 @11,1 1imiyglegpohupk4egsipy5py6o28onqjs16o0 @u,1 \
1riqm21wok6lmmuqnn43mb71tjbepjx93yys9928643bgu4rev4 @q,1 \
39mykedmvs3cmo7qryxcgeioiv7ijk5zxgo3kl6opmrm32nlwq2ds7cxpv9jg14iur3ip3bgmmo5zsmdfk3pv258xaau8oratwhxbdvk @j,1 \
1wjzg7ah4ppadgl2taj22n8sgb212rlo385regvwgpl5ulntl411xueylrvnd2b6cxa9r013cut6467uejp8jii1mzy0fxqobugs30hglkslfdrnk0 @f,1 \
sk6nuzhczprukkirlcvf8t6ped5pqgvi149xpusep6nw5elazfntgtosyqi408ajehrz5n6155o3p58qwu6g1mgxl8nkn21icxxuwj1v39ovuu8u8ozgsh01s \
axh72iu2l5cy7bzbamz1f793tossx8sojix60op7wyksx862kljvmvhq5e41xhfiinmr7fweopaz34z514bcnrw99yamvyv6pldardge1b7v23jjv72rctji6r45 \
ot5mpy5inw8a1h1j98ay5y4nn1f121n08qw8t5zrcl1k780jzsljfqm569m7tuz6wrgnbqbhlq5nnsjm60fxca1peojmm7mvfnvs6tdyd3q5w2yk0v88uhwzgw43xxc0 fv m8 0 1 -fke95d @31,1 \
-2x0a0n 0 -rwjhv @c1,1 iqh8r 1njchs 97 b4 0 1 -dfy1fv @cc,2 0 4d2tn 0 c863d9 0 6zkp dpts 2cjd 3fgg 1n070l @c,1 @4,2 c5i9 dpts 1qhmel @q,1 -1lyrvn 22f6m8 \
-2ecqtv @4,1 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 10t3yah4isj5ayo3 @4,1 9k3gry4x423jqh5 \
@7,1 r956z7 @o,1 @f7,4 @4,2 fv m8 1 2 @8,4 1h 2s 1s 2 34xnb 3pyj4 1 @ew,5 3 2ym3ub @eb,2 4whep @6,1 6 2ubrl @fn,3 5yc1s 4 7ottj @25,2 7ko17 @9,2 3yovf \
@f8,2 4wb9l @l,2 ydicl @c,2 ydhx9 0 7 7xnf @23,1 4 8b7al @2w,1 1 krzer @f2,2 4whbx @gh,2 @f5,b 6 1 gjdgxn @9,4 3 0 @bk,4 gjdglg 0 1 b6 0 1 c @9w,5 @8t,h \
11 1 gjdgxo @9,5 89oqgu 1 1 5ighn8 1 1 2r88tm 1 7 @6,2 1jsmbz @6,2 3mavft @f,2 n @o,2 2 44ud8f @r,5 @o,3 @u,3 @13,6 @3,a k 1 gjdgxq 1 1 89oqgv 1 b @6,2 \
gjdgwr 0 1 6 @9,2 @2i,7 @l,3 @9,4 gk6v7v @3z,1 -12w971 @4m,1 5uwh9 0 5ms3z @4e,1 7w5nf @8,1 1fujj 0 -74zm5 @a,1 q 9 5uwh9 ivaw5p i -onsi7h 11qlsbe r \
2zt5fjfzat3 68os8ofr08w 10 -2liixiw0xl 3gtrotkr04xs 19 9f9f2xecm0s4r0rxelzgx0b2y1ef3 45lpk15gvebpgo5xb3ijc3ov3jcytds j rms1nwmcnup 5irhye33kqq s \
3n4aldl94pju8wxuv mtspswi3zsdtijnk 11 -2duuiegi8bl4tkkx 1nrm611yzbvro9a8 1a -67hu9jafrgq9rgyls3uk4tth4vnvw2iun2r lvxg0npjq6ua5cgra0cbvz9ma358z7b0h8g t \
3wl0i7bzfphiw030oqqqj 7yyawp59kivhitheomuo0 12 50w5xwy3z9fbj74o0cru5 l97h3721iqbyq6mf5oxs0 1b 1o7qo627ltcfovyb0d5ejj3g1xebq32sye3o60md \
ph37cxeiykn4p3k4fe4317hmlmra1rt8frcahvs0 1k -5t3aay509tn5njla ja1cuej01d44squr 13 e26sgz9z66utazrakj004vuevyy94bgf 1s3es9mwif8ebce7zoghmtlecrl7t0put 1c \
7qjunyj6i50jzeoxfo5jit8a0iw48t5nbnfde0z70ynlmov9l2o 6tt9g7qoup6r6m5imnuw19ue4zqlz97awj4vz6egehi61eg4wxy1 1l 9fp049sttrhzt9ril26jgmmuw4iifd34 @6,1 23 \
-oqro0wz77ds4knhfr1lcxjqusqg9clc0 0 1d -1tnoe90hobfmq1coqrsttvs3k8wc437mx92e9n3s9i3n0d2ghele3klyu54ibytgqjf4 \
11qy9w42ve3grlomjc7udvf2ol4hc5pflg6y24hsrp0ryon6ogv71npwpsz1qreby3g3 1m 1bjt1cw3s9ae6umxmijfijyy95jt6n2xdppoykqiuz4c68zk \
1yv9azuamg9pldi1x4k9wtg8gcflvq4zsof5fgdcp252jc23 24 yndc1csbdozcfpupn86iroakdmmistm5adkylkdisqq598g nmf3ny3jhf8j4i0n1iraxtetg57akpnxk51t5gg8cpoug0p 1n \
pq2r92dvzxhwxcphnvu22uteunbagc8l8z64k9nlzy8l4ow3lbw9zm7ptysv4nrae41eisneut8x9zs8zzbt2g3o90nyll7sx534 \
1rl496rxrx0wduw25dbathjyq10y0bci7jb8nc1za60e44wizrsyym6jks9yrfxwltw2t7qb47qhkapgir3qucdalmwhj136dr1k1 1w \
-1chco7dq6uc1c787x7tkm5cwc3lq9mw0obf10jfijl9lllw0crpzmgrnvnemvd9yci51p2qwvdr8gwj1hqjvm9u9htnoekurkkjk0 0 25 \
-88cetlkpn23xv7wno1fxuwud6ccbh09tmictzsirlq0qwqgmd10jw49ij50kav9jw98i5etpnbe4tnt1brr5abbc12to9adnuo 0 1x \
-3yweihetlxoil3zythol9e2jzp98cw5q5umsw9h5u7u06n8y91zkuvo87ktu6bbogecikrul6815dckvaldtwxlkaz5n167vsc40f7351ls10 \
4t29zuxzxuuxxqfymaetiphc92e7cog1e6y6aq7nxg82l5c9vupuyodxzmqt8cbhjaqyykpllvuwud831nhqho8djsg1shyxvjho7yh0yvia5 26 \
4tfie4eet2dbkk2p5ml2fep3t8wb40g9e60q4tk636x89aawscg88mt67xzyj6vxie4hn3e75wt9ovrsdhqox2ttao86cu3z6w2ghxzk8ik1s 0 27 \
-3dkumbneh7bdi85xzv4c6j7wce0c3b1pcsqaxp6bgzioiui12q60jxwu4fkkm856w0laza1nrc9qzzo2rcu8edoemcdi63l6bqw8vephq5bxg8w96o00 \
6d61vkbmo21ehih7qehofduwv7pdxptl4l0l01qq8b6fh4yg4mwfcp05x38zb7cq2mw9vo3i9q0a5pr5zfeeajhlhktfzdicnhmah2j2stib8dvodc4h @24,1 @2d,1 2rdqz71jsdd 8o2f81xviccg \
@18,1 2jb6v7m0fz5ja26m8 @11,1 8esnzve34izkd27gx0jl8wk21qcj239c0 @u,1 4h2hmkpx47vb7ffop0s0ogzjvlcfeshi37omldlkxpjcb45j4 @q,1 \
14xfe9rvt11n3qxdybx5xex3r995tgtm3zj60wymdl6tm0gq99wkb2ox7ir5b3afqmkljfof64vqi3r9woarvsz9v6p1q3wspo8mio @j,1 \
qu7aklogfwt6d9jklebqb9rq8hwdd12sm9nekrcrax94rg1c8a4fxu5fyaal64ybw5it5dxd5es6jjn53n8kkvjbuekq5dzqj8bldxzmicjm641s @f,1 \
i9fd47hfs1aoqpb78doeuy98etc217dtmostudxoexs6441zeef781zkw6cecoym8s4pvb4w2klae4gngphnir502t88s73utn95jtaga7qa9tz2grwkkoao \
25x5fntc4nzsqcvzst4k7o2r02cf1sv2wtub5dxn2lqz42ualf4qdvw8280jnnoebyhe65q4x9y52e9lsrki2lqashoqqixehfax59emhfl8osz84sh77sq3ie9 \
4u403nusu0dk6xnfyozuuqggelyi0zg16m2f4gho8bf5ml2g5tkveqf8rapramy64812us24oqaavey0aker4642aujzw5j7m5krd9iur13zz5vc3pgq1ss0m72gohs @a2,4 -doo735 @m,1 \
-2kbfjr 0 -jakr3 @2z,1 5e0lxv @6,1 kx @aq,3 -2wcsi9 @80,2 @8,1 1zhjk7 @ae,3 @a8,2 @ag,2 @ae,2 @ac,2 @8,2 @ae,e 1ya91rip6x2rx59b 17gag5ropafph14w @ae,4 \
@a4,4 3 5 @4,2 1b 2s fv m8 5v 5k 1 2 2u 0 @pm,2 2 ghhigr @9q,2 d @9h,2 hl5wn @9b,2 1w4mbr @9,2 @9e,2 6 @os,3 @ah,3 75c5 @i,1 1 2272qf @9,2 7cjvd 0 1 \
74ds9 @l,2 l0jx1 @9,2 ai9wx @6,1 b 9c1jl @ae,2 1ao1ah @x,3 @2a,1 3 @pj,d @ae,2 9 0 1 gjdgw0 0 1 s 0 @ly,4 @lm,9 @ig,k t @og,2 9 @i,c @og,6 4 0 1 6 0 1 a \
0 @ny,4 1s 0 1 a08n0d 0 1 6j4tpb 0 1 2g @29,5 f @o,5 @od,f @o7,15 6 1 gjdgxt @2u,a 5 @i,3 1i4hwj 1 10 @i,2 8kyxqn 0 1 14wxkz 2d1x9z 1 4 @c,2 g @c,2 9 \
@2i,b @2f,15 gfjo3p @7h,1 -ihczl @8j,1 -1ebaqf @4,1 bgei5 @4,1 gpg5 @7d,1 1ww9 @y4,1 -6qr0p @8,1 m 9 @c,1 121s732 i -ddaia1gp bqrtapy8 r 1mgj5u57v1sr \
8qmusdwrr3ls 10 2yorbj hh9pkrtji77k j 419cs4ir5 1tkkot420g s cn0ya18r0rj5 1css4v8kodt43k 11 -24owgo9yx0j7 8vexm1k4flnnk t 313gt8b8duyrz26wv397 \
7upnxv8ssm5ezch87f70 12 -7geo7dp6bieq5hv9uxd 15vsvommxkm4vwijvrl1c 1k -dwj6rp0xhdq7vs3k 1ycj190lcjo13nf3l 13 -5z81urnou8jzw24vhm94ri987hih7myx \
2xk1wqkxn6o50dsemtrz6wecp6u1n08zok 1l 8ut54bkcy2ufy883wjtsb6g43iitzl4ao qe0h6n8eso193g3npfzsq3l6apier28x5 23 -8l31eb87khoexibnt7y3t0mwielvfchs0 0 1d \
-euxhocctizkx1eju1ldppustmaor0ngy9umpnydfzeubk 143c4x1y0wrri35xkmteo0ezz9pxv5wk6clc6reou4xi7x 1m -104kfh2i3uegptm3xca19mo7mo5kd54o49ccepa73zi9s \
dd41n0ncax9611z6vlsw04zzr8nadyuq474294wa1n62n 24 -4wh3cjkedo96sqe6zcpsidrd8t96vt7akhk34d7lcb28 0 1n -2e2xgmy8hlxz4n43i4rsd6qww90n74lyhd5lzxpf82xlxw8ao \
gfohw0zrv0mkszv3d6uprnyi8uijkg6a03g9nso0c435mmbgxt 1w -7xj2yz3mljbhbcd9v9astme5lklekg2dm8o9r85nxjxp162mn9 0 25 \
-7yfjrrqrn20pvef6f3x2730x5d5tme5i8y8du70v1vwuwmijou 0 1x -1jx49dmst30j4otdd2qnpy687t3acfoyvzzszxulwrx7a5aeq489xjh9dhg1v \
231v0k0cbhrzfk6wm6i5gejppfi00c7991fr9g4l3eh7292kjp2j2f1zmresq 26 yxpv3rxkb43uiz1s857vqcy6wbmv833561r75kk4sc3ffp06645j96xfujgo \
11ixia065qvzps3gb392q79uupr0063mmipvmq2ajp8lj4ja9uj9j7iztdped 27 -2d4lryvg4hsrqx42lp2sv0rzfv0lylmxz89ks1rjmam0xh7yfhrz34vlhfh5fdzwf5co \
5idslxija4il2i64x1sl8z082s4t79p4aki8558ttwu1r2k6wcasjxzu0f5r3kmm0gf5 j0w3jj @1x,1 5wg9fkvv yyjf5jn30ef4 5v1l3r1s1n03ay9ar 9ap97usoomew5tgxs @11,1 \
545dstp8dcl0pm710ob9iw56s7x4l3e9s0 @x,1 4ap97dbj7wj6k2e6y1hryujcl3ri8b3hizds2un4f6bha0w @q,1 97j2tvuzunsepzi0pdox3le0ubqad346doexmk3qbzlkomyljpc @g,1 \
1qfnlegiz2adiw7w8em0x8hzja9iprj39hjtfiwd96ibac445rld7l6j90v08w @f,1 fu7h6ojwjpgfqrw4n584c00t6rhf2ayee7tx1z10ylnwd8lopu3utxyzz1fys9lzpmikugow \
4pox046fg84mvrr8kv4yx8pe4a7mlnqbfn5vyda5ji2gm0y6fz79h0jt1ap2jmk3a55igsfzmbl \
agt02lmfa6cc8my0fqq972310q8ypp3qsrf069q0000598llpiv9wkw7yyyqxe6ltwdyqqu14o7ttog 3 5 0 1 -8q25lt @a3,1 -1 0 -1vq229 0 65ziq1 @s,1 @ny,4 @nm,2 epn27 @b2,1 \
5r2k7 @35,1 821su9 @i,1 9 p @d2,2 10rhed @3b,1 @dc,2 ycp uv4 fiyrz ntc74 -cgbjcb @k,1 -82d82b 0 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 5eif4yof8o9um8te1 2sauw3gbav078m9ds 2wtc3xf2nakudswof @7,1 7h0zmr @o,1 @cy,4 @d8,4 1 2 @a,4 1h 2s \
1h 2 11077sj @cq,5 @12x,3 5mbftb 0 @d5,4 wt2b @f,5 11zoz @6,2 534jh @55,1 1 9ah83 @6,2 i3pyj 0 1 c7521 @cw,2 oeapz @9,1 7 2l54r 0 4 dmbx 2dqf4 1 2mlb9j \
@130,2 @d5,d gjdgxp 1 83tl3v 0 1 8fjvtp @7n,a 1d @kp,7 @l4,2 3 @9,2 4 @6,2 l 0 1 89oqff 0 1 r @c,5 @8n,a @lp,7 @3,3 q @ez,3 @o,3 7 0 1 1a8egj 3b2ozj 1 \
a47gm8 @c,3 @6,2 3 @i,5 @x,8 jzfbnz @35,1 -2jv6d7 0 -189z 7fx28 fu11 4ng5w 89v9 @62,1 7xw1 @3r,1 -1tbbj @5a,1 q 9 -1d72w mm0ef5 i -u0cuohup rwy9swu8 r \
4tlqk7tivuv7 krwieyq04mps 10 14ojth9kix 45kwhe5784jk 19 3gfllkx7m06j6c1peqleypo4r8d159 13u5qyq3accxujpjw4kcdbeto3ac97gg j imbb5vhvs309 1wfh4jm05psw s \
5v0u6zf1oko2y8p3t saj8uy0gw90j1ce8 11 -jkqs55rysvoyu3x 2tuq33eg383ni4u8 1a -2foim8jh43sygoft6t3qbhsflsimwbm46n9 2pnlwbsly97ybiu43nnrtwzvtsn7pyy1ips t \
2036dmmbpo0wklatdzja3bp 2v5m928zd5d3w87mgef3givk 12 ejelyt2qvw4wba3nvij19f kmq1t8zvfh0s1n4hohf3az4 1b 3gp4b83kfnf1vktmaathlnkyr3o1nffaeuu32aije9 \
s9azw4yzzx17qpv2n8865tcabmlmz6e9nx5s504qxk 1k -1h1yugy88ujurqqd3x8g 3ulymms1kjvvafqlkj1p 13 n0btfxhqr28nduiaeevo4wrtf3s14zpvre2 \
7g3xxyd4s4liyvrnsvtu84v30f31sj8rpcix 1c uenshep0gorrymxcvbyulvn1xvpmo38v3xtpnkma07kynw8ajt0lc0 1wjrx4ranupmakl55cotony34dn206lr7iwgf1rh87wqplo688wlzib 1l \
54v7usgoxojdtdry1dgjjlgozwj1oxufh98g 3ilv11879a65yh028n139uaof74fuh352ywxl 23 -yamn7wgohtd2pp7mnig7ea7wrml53ktj4vls 167acceqf3e1zho0qvod3a3k52dha5p1ozmz7 \
1d -50cvmwsqgflcpi0d89m0fgpo6qo7fbzqr3cxodex8epx54r3av76fjitky21mjn6yo 4ea06624tzj7jc29iqvnf6ro8gwzu8xops9sklz6t78rddu10g8459qzt2huff7moh 1m \
25okywakcmn20tdd0fw4zf1v8gaszcwoi0o8cwrjaucls 4kkn6ucetmkj4ab0qiotlirfc2zr7s5aohjoscww1g80p 24 1ga39gljd1cs51ku9ejwsxfnbomiyvbgfk19q464k02eao \
1nfgdgyhcp5ewjpz9kqyorrwjd2wtt5wuuc3y8nvkiuw91 1n 51kqtaoomdx61ouk5fcuwjil0qj26p09lw3kzlffg3icdz3zswuqkvjecwhdo7vdxmdgym27ln20vrv206egnap02dvfh4sstfk \
9tw1lp1kqyjrgmu545szshh54nykoovaxnywjeherxcmycyz5zi9q9rgnosis0sqsz1wivvgnxmpek7f6rvo96ztfsa713xb2jz 1w \
-8ckar27106wgvu37925y57tev3tqlinx7sslkmxi324zjmyhvdlpt2lkvftdmqgqzm4cv058y0hrt0eep0phglmls9zdo2q8xz4 0 25 \
-1mbntnvszdq19rn0t7oimmomx5ewk5riffu8131jj7apjy4lw9q2uz2d3z30h30nys72fcp33gwvp4epej7cdh5ofdlawsnwg 0 1x \
-6ufzmnlo68gp8nv4oh4hhk0yjaal104gbmop7kok0nldcehr8u46r9pyvsz2mtxu7b3yfd9hwr1wtt6gjohayxey9mozc0lu740d4yhnbiih \
9525pblm4e9fytskkjccc8lk62kxzxqve86n0kdm9i4uhrf120zvvrr7q2wmqeppgfd8l1qzm2gygqis4z9zgvtabrlna93f4c9g7vofg5lh 26 \
8aqixxlglkhtql6u6ak9q30swex06e0b97gejb17rnim3r5h3v30zwtas5fh3z3pc2gzc4zxq1zuqegoe6rwpb5nvzf9c59rnzlzctzbdhb4 0 27 \
-t095jygwbj31p4pv854rniiu2p66l8rfl1jc40o49fdxdyh3xgejann6zlijohd3970nejgxn8mhrfohxcsx50tl7f3z6clp51i2fqu740bh7prsxs \
1t7l2voigophbsgvom4flqngb8kqszs5d6gvgm7z6ctwhan7c2lput203vs8rscw0od7g722zkua1d9j3r8i75r5kb0r44mpryh17uqssld02bqkr8f @24,1 @2l,1 fea5it91ab 2lhkavc90ku8 \
@18,1 as3o20vlw7mkl55msni8 @11,1 1hr50dytyrm1u0m6868o4oz1mqmyc9hcd8c4xs @r,1 8u9yiqe3z6w2go7f9qn1hfr7cizklbwm8czijnau7in0yyo @q,1 \
7mksgky72uezmeq6kgpzdmbwbqnv550mr45v7i0q4goz1g7voz8f12jng6f3l7kdxc4nwnpndnqirgvuiqtsobqw8oles5tjbgn4 @j,1 \
z9nr1sfmyga61uoore00logjq20osb38dnfpf4a4joq8vcv02bk7szpio56sbw4w753zxne7zzyjlh4vmw07usoxrppizvq34mbld0iktam270g \
njqm1fuo0x799a3fvzlmumgw23hogx5xrc3d00vpamsq8udncxuc4hq1eh7618nk8sroujr2uixmhsfwcu2kl2t0bz9sho7b3g5fu3oebpp0u8lhu1f \
1xg1k331qybqd8qvhyeap02rxpn7qsogia64sefme9iifnnbtdb65qoc3pvdyrj9zzvcrmmp1qb7p7wljst2743qz2kxhgrunzn2xpx0usuv6hiyrjgtraps \
31amm1uq1hiefid0hrhaw09g5xhargynh5w80p8hh1mg4as2if6rq7bsu6fkaj40r81mlhhxwxfbfuft83413nr78f1a74h90ef1wq8ul90trzwbhz728rsa5b \
6vpxdn4n1km14lz0odqwql9eyq59kwbgcec2lywabln1kgqzt010ih6u58kziqlusjo01kux1v22jlshgpgm2u8e9b7jiqcb0d480zv2ldkonq4uetrmdy7siv27eo @9h,6 -epn27 @95,1 -2oupkh \
@4,1 4j4yh9 @9h,7 1 @a,1 -thy7h @4,1 eh91fr 0 @9h,4 cs07j @3n,1 @9h,4 48i4fr @g,1 @9h,4 @mp,8 29zc0t6ernjillsx @mp,3 sdif6t @16,3 5v 5k @mr,4 1 2 @8,2 \
@c,2 1h 2s 2g 2 5xyo25 @1bz,5 3 @x3,2 g1humz 0 1 2e0pd @lv,1 6 c9rgn @9h,5 4w3wp @95,2 fkvjr 0 1 1j2in @x6,2 a7owv @9,2 1esc5n @i,2 52u01 @o,1 7 1feht \
@9,1 4 293n0f @9,2 a4ydf @33,1 2 2e0p3 @c,1 @x3,e @82,5 @jv,4 @8n,2 9 0 @92,4 gjdgrl @i,2 19 @c,2 d 0 @i4,4 5 @c,2 @r,3 @9w,3 @9b,h @3,i n @bn,3 @c,6 \
@18t,9 l 0 @1bn,4 1551i5 0 1 fe8f9p 0 1 g @f,5 b 0 @ny,4 @kj,1b b 3 gjdgxm 1 sxptp 16iymz 1 2n4pom 89oqgt @43,4 @c,3 1 @9,2 1 @6,3 @10,d arg2sb @65,1 \
-2339vz 0 7g0h9 @6c,1 9p6kd @c8,1 8tjnp @8,1 -6cnz @6u,1 -edtkh @z3,3 7g0h9 d0jpsq i -3gbe58ql 81865a9s r 9lpribfaoegl byhudwu49wcg 10 -1u1n0usm1 \
hevnamqjnk 19 7vug1h8khle4944dne0kafvz9zw4r 1fle3k137qoifcp1yjtcf1oqiiby0cg j 51k8dxz885cqh 1bc2jmmg9m4v4 s aub5ey4nigvudsq2t 1ygedf4drp6awvhts 11 \
-8nevt7awfxcwkx5x 71n1cb8krptw35ds 1a -3lpydxf357a32vfoijwk1hrq83ap4mgub9r 8fzefpgsturzrww8u03hk0ltvekh0acsfts t m2iwwxanlozak0uoii58hhh \
1cqtv7zyp4a4fslsn9b3712o 12 9yv0g84602sgvirwyg0r8t 17vchasrmlupley0kxks2q6 1b 3nc23j67ay76vm97z8bhq0kh3va2p1fohfrl9d3o9 \
s1i6913p1einljzjlyerfwiilmyjr64ruh0iyr9lt 1k -1op4fv8t1g48arhyneo 4d731s4iynbdwffs6ch 13 3zkhociia5zxj2g9omjx2yao1ubdejbgu10a \
o5gyn3pwrrsuoigw9k8hpyz52k0pt3sy6chp 1c 8xdjzuwspc2roh028njqd5wgp1es9feju8gn611eosqvvkq9yi97uo0 6ottz288h2w2e1480ri3o10y7f7g2l04xyh24kh4qbvvwbss7vdwuj21 \
1l lo2a41r0wdci3bpfnxgfp6bsd23ohhx5bsw0 8pz4icccu11f2uo3ngb2edmotx89bidgcaie1 23 -3e6r0v9xuzdj88aphmm7gylabjv5kqhxpuayo 0 1d \
-76rhrntyot6j0mn64fkhzpgseipap6yogntfzn1n6ol2kp0oldnu5asuphqjiecqp4 4y9c1x4xesotqir92dysaugo05jyyegpeqqyugf64gth96e76lfvswtrjgklxad2hh 1m \
5pw9397suw7swrnt0nzn3cj8a0w3fpf0l6h41de5y09r4v0 dooxdv7oq5zw8y012czkqxvwzwf3r3yg9res0bvbmvrkzhd 24 ftc6ydw1v8c1rx1zu7mubwxtsge6vgnop2e6f3a52i1c5fk 0 1n \
2edkuy9g09dsb4fn2iih4du68so683op5xp0pwkcsejmjpp3gp022eddj7r8r7exp6j6lh75m0c90qobcjcjtj67kkyigzs60fo5c",
  "6epy5hj88dib15oxxmptko9x3n0c45bduswgw2m3ryhei8flgomsjq77u8ysur0xd7gpms4j14i698haylfrm6i8zryse1nr28ctz 1w \
-e3nux8zh3cc4x1rvto5phqeiz5zlwf50p34x2wc3p5ru0yepx9tmi56ve14tapbyklv59xkvyslm33lmgtp4kfmec23l3g5vv5qf4 \
j85ugglop4ix3h2tsw5gq0trax10cfy5kepeo7ubbvg7ipase1wdn6lniqwek92s3me4wcdl3diirpfwvsbaujiqzbwd64z96p2hx 25 \
-g3qjp6jnz1m2mwzl4b1iehy5c6tff7o5h32vd5dcfvxrqdgn7bl473zv7xutodb9votqemfruenuab92r9fog6t69l98499p1c @6,1 1x \
-3w8iflwml0k8nbiv6fxd2ic3v6it3bvarrjnw8xuru6060v45y3gb3tjcxrub8s9c2hf388wv7d0akeltn1wuwvffxkh8wr1wq1pdpgjec5gm \
4nyhkdfgqbo96k8asadr8ykkn2j582zlzgoq0g0tvhwfn2om73aep1wpe4rby5u70zi6ol1rc3dtvkc00zw9flj28x4apkvbft49ygkk6n45x 26 \
1knab67i7s2nalqwnzh7uwtykmydreg772y4pyw5ghzasqaqblg0pzm51akidm17m6113egbsft8w1htt4ybum0zv17j0la11sn8zbxut7zuo \
1jzhush5krw326qrlfgl2ziuvoudqozvbtk8o5c9yhyt7ow7ed3gwcmwgpl3zdy2cbu2870l414lyis00byr576cqz1fkiyft9pfbhiuq7pdz 27 \
-k5mofx3cjdc16bms3ut698xcldfviy2vb0qubb8i0te4kspashocy8pib1rwkksl31imiro0fk7hiy5qzirixl10qpx36sij9tg0ww2gqhicwhihok0 \
11ae179fid32q1x30h2nkula26sg619sb1hcas1yc3ejq02a6kucq76olxbcn5s5uzrrjk14g4xy4hjzxkdgui7fgwvgpbku6ia0gmcxz7uzf54oqatd 6i9uwd @29,1 24oleinetz5 \
5z8x6yf24y68 d3l95cdkvxy5pabcj1f 2onaa7lv32z7pl87gq9s @11,1 pefftiay2fnsgp7amyy43o09m45jg8jr5651c @u,1 jws1ggpl1201f6mpdwouazdrttomk1wqz4wzjsw68pkszbb4 \
@n,1 bf0bdam9dxa84lx6uu3g87o5obf57cn8f5exl6cm3racic0eeu47jughrw4bwqwlfekk0kl4th3afou2mgafngnq64hnn3emyoim0w @j,1 \
1cowpce30fwbd2bwp3szvtf3meobxddx65fywoc8icbrzgjz5923g0660d6jnzjalz3sfeg8y668w1p1q883eikl0vqipg6ewlamfov7ijo15cvls @f,1 \
2yc753pded7lj41r45y7hfdrfrevuy54r4c2iqa7dy46jhigr485sc5ajd1chi2ogb7qyrnx5uburnqt1mktdtexsdmoi5zxze3y2csnfn8yfi9mq54lw60w \
3la2pks1ywo9bbj7ocamzxbn9m7fe3590151r1z1hz47wkt5157147o5gqhfpe0u5w1u41yr4biixb02402y4x80ce7u3002jzlr7s2qagek5qtw0zekpowgwnl \
7vaujkj0sh7yld0m5mt022m87f1hgcb8hv5uz9a7rfagjap9v2rpoloyju6h78ahkvqrh0uvr9jac9oi319lxtm5yvgz5jtoe32n31gz01e7n4lbn748efkc4kufx8g @z3,4 -bsy50x @2z,1 \
-13tajf @o,1 -1dyy7 @35,1 mumlb @9f,1 5v 5k 0 1 -70n93 bwo3k @k7,2 1xb05d @e,1 78mipv @z3,3 9 p @ce,2 @cc,2 @cg,2 @ce,e 10p4c8l2cgzn2scf @19h,3 @ce,2 \
@c4,4 @2,2 kx 0 2j @ck,3 @c,2 1b 2s 1q 0 @lp,3 3iuiqx @10q,2 @c2,3 698f9 @zc,2 mbthx @9,2 ho65 @1h,1 7 @c,3 572gv @bt,2 1minn ntc74 1 5fv7b @6,2 65wf1 \
@ce,2 8xagt 0 1 28bjd @2q,1 b 2a1di5 @c,2 150d0r @c,1 2 ho4r 0 @cb,e @a8,5 5 0 1 4wagoy 0 1 bn3089 @9k,5 @98,b 1b @bw,9 @vi,6 l 0 1 5c1bkp 0 1 b7c5az 0 1 \
b @ct,2 7 @r,2 2 @cz,m l @2c,6 @ch,6 d 0 1 gjdgum 0 1 21 0 @cq,4 @bz,6 @16,b 94qhoh @42,1 -a1yrf @47,1 -cr1aj @4x,1 o9w95 @45,1 qtp9 @gf,1 4awcx @a,1 \
-5g3g3 0 k 9 @c,1 5pdxlb i -3cojc3qp 3is5mhgg r jwgaw46ze59 2mcq4v5y2jnk j akybmslx 4vo8kqkn4 s -zz5i2fwiwd3 1tdazehxbjmkg t 1a7yoy9o17f33tdepni9 \
2upyby3kpui58ir7nu5k 12 -b80kqhdv3rkwe80 7o1tsc9g53ypf9z5 1k -1p7doxqncdbpplvk 0 13 -980qc70wg7xkqnpvbi743ln6xwaxx4w h4h14a8i9g21cfi4ufse5gjdf4nbccn7 1l \
4xjrtoe8vs04amz2ttkqkr1cl4zimhhc 0 23 -iuliabgfez1gq1gflhn8h0l9t5vdzojk 1fdf3cupisc641aiejbd6gdm49dxy11xl 1d -2gzeqhqkmkodeddkqrsh2bcy5u6mnb5hfwl31 \
7wu1tvueytwupqe31k8loqycs6aqh7vb0ovk2 1m -bswxb3ikrrh61j9ovtoh0o3oemfs59xcao00 3yf0wxx7heyfcv71is4audh6e35d8lxnicfs1 24 \
-3gr5udyadv8bk695o652b7pjwtrz6b7m0ow 4ldyqn4vwzy67z2ddoixhuqwyxumcbjc7da7 1n -86ef6jc69tj6v0hi82ug1ppsaw6mr3uz5nshkw00 \
exg6pgvtb6p1g76bw2bzsebyagqezvygnff2effcb 1w -2pjdxp1b21dcedl6ztsl2iphjurz6zrw6glkv3w0s4 67xqsm197nsflqzmycyzwtyzacz08ybcxrfa00fe4l 25 \
-wzvpdwwubbkdf7jynexieib50ogua78dtux7v50d6 22n8xjcf2jxh78zvngbnyxznrgbo2zfsb953c054pj 1x -12lmyvnag9sqlny1k4ozpxs55tz3ll48vy9bqo3zravnqj0qkpe1 \
19z2c0zs9u7tslr4kuu9948jq375ypck04sphf9f3h053kaulmik 26 284e2gn9odp4fhcckjihp4moxkiy9tzphje8sa12kt3n31q3l6o \
2ar478zm3b6w135mn54297ml3rcwc2feen19vd2jz1t1z7qqa4j 27 -2q34pe38crm7c9abr7lh2xww4p4d924dqlv0riojgfzdy3y0g7fmscqvro0 \
5ef654fwqkl4oh339vie0bte5gexj72xwfsbm79z0n9am9mliaflewpdsfb @1m,1 @1x,1 zknp2v 5wamsy4dnq8 @18,1 owp9z0lp0vzuf4sg @y,1 ddqsemo9waycevtff6yngnn92jjuwdngg \
@u,1 3xlo2ulnqmlu0hgcbzdw0x1ybkyfk4t8gx0lq8 18sck4enfxk34clizo6zzd6zuve78znvdya977aa0x q64nf8lpgt1xh3paioddvajf8pa4tbk3uzf9fbzd34 @g,1 \
5o5x7gs6hmrbjmt4wdlgbix4v8yvsth9e6vq9maxvfayif1avp8g @f,1 ejxlylicd9xdqz68fvfg4jt729b61dajy127p9v7irfyitvfn1sgiotxwg4p7uo \
8edygwq83d0m898sx3vw36mc5rjhho39npofte34ummaujuws51p605vv4t40mzgrd j8eg19zfpc2i8b60f6etcr7tot7t8zx4s2w2jxv77mtintrjvnotikh4d1kukdmxb0rn2o @ls,4 -cc8hh \
bwo3k 2x0a0l @2h,1 -j48r1 @2p,1 6ftlo7 @1i1,3 0 1 -ey57in @6,1 2fmbep @10,1 9n159 @c,1 d7rbg9 @6,1 @9i,2 c5i9 0 e38ub @3b,1 @9w,2 @9s,2 8optjt @c,1 \
-e6k92x 0 -5c1tat @k,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 28ri5602yc4qaatvh \
@4,1 pw5sillrohzracxp @7,1 1s6g0h @ud,1 @9g,4 @9q,4 1h 2s @a,4 31 0 39 @9q,4 kk8cfd 0 @1yo,5 0 1 l4kt @8w,2 9iygmz @m4,4 6 47yv5 @ma,5 5r8np @6,2 1j1u9j \
0 1 52ajn @9t,2 4j6h5 @md,2 cysl3 @6,2 t6an @1yl,2 12nxj @19w,2 lo2k9 @aq,2 2ep61l @u,3 0 @18z,e @1h4,3 @1hd,2 d @6,2 7de31t 0 1 4kzowv @1hj,2 p @9,2 3 \
@f,2 5 @l,5 @x,4 @i,2 @6,4 @1i4,g @3,f q 1 gjdgxx @9k,7 1 5ighnb 1 4 @c,2 8 0 1 j 0 1 5 13owbv 1 zg @f,2 gjddrn @f,2 s @6,2 @i,3 d @9,2 3 @9,2 @10,4 \
3b2ozl @10,4 @16,3 2 @6,2 @md,15 @3,i 5 @10i,9 @23u,6 j 0 1 7nh9j5 @i,2 4fy3mv @f,2 s 0 @rv,4 9 @rg,3 @r,5 @11c,3 @rp,15 @3,c 2i6bpr @8h,1 -1u5acd @8d,1 \
2xq0rv 0 c1v3p @8w,1 3vrrt @8v,1 etav @ed,1 -2q36f @oj,3 @c,1 18w5ry0 i -jk8xtli1 rpmoczk0 r 8hoj8j1nel0z kmgc7d007wg0 10 nelsygtnkp 0 19 \
3opubxy32k1qoh0a3f8jooez34uh2xkn cvgsbtt1mbvthhwkxdujyouz07qvs169s j 2vu36kcm94ctpv qbfh7hcu67rog s 1w7ucyix9dlfan2xmv jl3e12ec48dug4tfk 11 \
-22s7qaij43ucsdtp mqthgc2pono7hkow 1a -1gq5lancf6ntr9cp764k14qx12tj76g2ndctkr 3js84bjq3ni8gandk7g1uh8903opzwxegmw20w t -9043bj2kaslabodgpm06oz \
i19h1xk7lvishfswyvzmjm2o 12 -4gev1d5bxvvgxniu52poia7 f11w7lyuc89nqj63h2nosce8 1b 537gdok6pr0sdd5db80fwj515zghrymb1lev1vly5jljj \
l3xas9b4eytvzj46w1yhiwq4u8ewc4k3cfjm3chgyzlt2 1k -67kxltyxce074deeyk8w f598acrxp4z20ydpo0ll 13 1gqbet7p91lvug865rwmvauruokb7q9azkv0u \
1cg0dx0e41ilr568cqaqqeodsfk8dju8eh7061 1c 7s3aq502u6z0vurmvbxnsx2jhheb9f5s0vsvpg46bpmlygbeefoangd3itc \
c3gwli75569wf2unt3zfe5850bz4gx9r9e2f9qlum9htdr2k61hdammtisp 1l -131i0xh02q0ane8hgbb4als4aznhae5gi29s @6,1 23 -18l08bimcpojj817t5i1qftaplhrschqbro0lc 0 1d \
-shitz1r3ucho1wnp7q25tsiog7vc5bcqw73up0r16fo9mhbuz9p1rukyqsgo0d0hvi140js 2irb43c62nxb03y3tc1oa0ofxj6l13m20q9i0kxspwvwtq4v092xgriaeok21mg1xeyjoo1n 1m \
-1inxlzi9kgd1hatw9tu4zh986uxzcqebzjlutuw4tnvu5l67e 20p1oljp0hv7gb5kjn5f114bngdew83nxenym30zmzmdbd15ov 24 \
36kgmnzqqjxuikjipnyv16fshbgtv1rgr2mxhs32ebf863t6o 0 1n \
3jajwotvbu09ti9ljxcphpm7oh07yo16nlwe6j2lvc209bcly58g0w5fpd494v4x0vmtnidku91tkenbtls5busvqt8hsyiyh6t5umbzzdvk \
7wvsmpcumqx9hpovw6slsjpbrpi4ym2lebftc4csd82hz8q1cwe97va6xvoglw28bj57hn9y65anpcmcksh8rzqg37sgaglb4bv7u47ac9y9 1w \
-63hu3kbe6sbrw2wzmtrtlbp1w5wyi8umkvuzq1iq087jcb8gyu24hji0i8lssf8tt0bzfqaata372vyfuey6o74b6m6exuplliu1b2f3gtfk 0 25 \
-32iojdhcdpvuwwtrrsybht6amexgoh1do3xnfutkpml3zbf00hfft9184dvtxevwqdx6de5kny0yhruu6ut8nmgngdxohemexu7bxeeww \
2myljkga7kz35wkamq9j9ikfx8i1njcv4rt9s1g9geotzqwogasr2mfebak5jaoqrudqhvrbe1rjwg7g6xhqxbwtd2lhfhj3pfyem1efg3bf 1x \
-1tzpd50hwu1z63ghpag1z80liehx26jhnq5kc59m3yc9jdz4eeydja7iotdprrndh9ujd0krce8zu5rpy4unjsirjfouxkrfo5nmntase5mf17vljm5s \
2aynsuuikr798q9o3p2m9403xesi39o3cgby21czz8tojgufuw9tpp832zco4tefo3viphc87hd6oo44dw9x9a4xdcgx1qocjmhgi9j8r23cw5y7eol1 26 \
1zkha4svagu3ynyb4re9kp01emr99ylcq2f68bk6act3rv4vw3i5raczy41ifxmrzkij966bqd8p7y9zbj5jxft4hzmk7tqdck98abemtbav5dxfyu2o 0 27 \
-10omg94nw0qnemncp3v818en3iyzdw3fcgeye6qynlu8yrxf0e7b2j0ywovqhg3ijua8lela3aevcjeigrx2pg6v6zz50zpvlnedyqu3p3ywdowfvhopzafn2bk \
213s40zukh5og5kiz6e5xzz5urzzxmexn51axoy04xvlfz1cuutgu1gyagk7esbpmuk0twttgxupd1suxdpmk3bw7axzczx81q5vnp7cz9v5fjmca7es0ubhyfl 5m0pzr @az,1 16mu4478k2vb \
158woeq00fsw0 @18,1 1v60ntdwiu7wwwt5vdbsw @11,1 nhtd4s4aekjanggcjof8fy3hndaelt80a380lc @u,1 1jguszudau6ik5gvqag9dp89aezn5wda84ifj843q990fkr24u8 @q,1 \
4g637u1l53pfsmej9wzjq7ep6nxz6bb9ibqbktxjc8jq5z0c81r0mjymq35ce9ba25ig2x99j7gu7janhzesmi8b22zstme6y1aqsrfkia328 @j,1 \
142xtdt3by7kimjt0frkih2p8t6w20ib3f2fhauk70pr243mj2q3ok1tixvy19nou4lifgnnkvw2cws2r04yzkjgjfnr1x5l9fk5y6ci2e7szk2hsm30r280 @f,1 \
5u3r0lkt5okbxcetx934aokn7w9t0lvgmvq7dsftmwlpa801vl2r4qaymtqh0jdvdbuu5h5ynhp2habvv87ytmjqcjarabe08l4oxjdg66hmbza974myrfu5detopvk \
6idck72mov7xdu4xnchzxol9o5viu2elag4ak5wgfd4dmaqa39y4xt55o15z6phtqpkms0ktarc2gm9mwyq3399g2z4vaetitn4y5zfzh2qqhwlcwzu0rec1wa6ldghtgb \
fff1cd53czxulafcs8r835koyov5xuwugjwt7j9ustycnm9yyowa6vdyqip1hyqqospfpmg6pderp83zssn1sj64lui2c3pfp99gmiw8vevuk1pxytjalx9auuekzp4ifofxmo @et,6 -2fmbep \
@2x,1 -4dbgf5 @39,1 mxabb @s,1 @et,6 -2x0a0l 0 -5aalr @3n,1 4ntfin @g,1 @et,4 0 1 @et,4 53d3gl @et,5 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 \
1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 d4ngwxfl3at4j6yqx 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg cuw3gf \
@e,1 @ej,4 kx m8 fv @et,3 @115,4 31 5k 1i 2 ap60lb @2cw,7 3 hmtu15 0 @9,3 6 aey6p @en,5 dktb ilsnk 1 uk63 @2cn,2 l5rn @1ah,2 pbiir @f,2 3vluj @1nd,2 \
12s2ef @1ae,2 5f0br @10x,2 1oq79 @r9,2 l3221 @2z,1 @1ae,c 7 @m7,3 @18k,6 46woql 0 1 ccgs6b 0 @1la,4 @m1,h 10 @ek,7 @f8,3 @ez,2 36pwl 1dm4et 1 2kut09 \
@1xo,2 @fw,3 @1kg,4 @1xi,g r @26,3 4 0 1 gjdgx2 0 @1zu,4 @aq,4 @3,7 4tlhpx @38,1 -udmdz @3g,1 oyukd @9i,1 1f5pl1 @3n,1 73qv1 @6,1 4aykb @4,1 -ds9fb 0 q 9 \
3gu8tt 179gpwc i -d6mfw94z qpebjiio r 62h074b58qpz 9xqt1xr3q22o 10 -88akehi0px 6mhvdai2hdds 19 1fqdb0v5xh8hgylbnzzz1pjh81wdnhoz9 \
44vlwo8k5s6pg90rfpcvg83q3lc5tohc74 j 2e260fgs9y7f5 scpeqdcc5i8w s 16uivkjapwq1xxd15h a99h8hkaktuw5iakg 11 -4ibspye0ukqkti33 l3ml215qwka2ddz4 1a \
-15hczgv7kdogu6aksoqms0lv22khc93o6upmf6r 2k7b0yypy1gv674zwvtpfmrs8jlobu5xhvaxdz4 t -afbim7axoxypc1laddpfw9 q6itrolz1hoqj6x76z2lwm8 12 \
-1tscq8wqycrpyc9ojfxeobj 1gd1njd7y2zdh2duedy57t8g 1b 3a8ebrc4b64kvocnxzg6hbw87ybxo8yyphr6vuxfs2l59 866f2z2bumtfot8l8eikecjtpwjsbnz5j0ku64stczreg 1k \
-89572cbj640do27xd6o hl8axvcs7jfj3od8pun 13 53gu2uki8qhwz04pek9jcbnn0iyam51zt6p53 uwcropvwksyem1jl4aedv5zka6og40uy5irs2 1c \
48z0miy48wib8o4uu8dpptupf0a8yt194vzhknphdeo0weq08hcw6ihrc0 aokpak7yet8avlyyyirrldtljuwzya7cvdd2ovdp2yynlp4dk7eu3x5x2d 1l \
-2plldafbbnmpn6weqmco3ylcvwz4ghscn400 fg6ducxyaeh7b0rsk576xkzs53c820fh2rdw1 23 -jywd4tw3mao60b8rbg9zae8g0majugnkqy9s t9t5dxzwradnbeq4ul7xz7kffc0f9hv7q2mj \
1d -5yzpbcdax6w4xj76i4qjw0n54z6ttjqs76peyiob59b3sp4iabek6ggmvhrx6r2kpsesgnp co9eaetqf4xkaer2852yjx84ru4kyjbqhx62tnkttjt49kcsp7m5egs8l9o9yroin5o061o 1m \
-wfmpfqo59g0vo7cwudi05u9ivzt14albl44n3zbhytuy4i8 ugd7kry2fc5z8ym38xrpb2v8swc6iwm2unzzhqer4rixxezd 24 6ydkw5jlduiacyl82f7t6a3afh8vny3etbdlezo0p25lqwae 0 \
1n hxye9x1toevgje86zhiw9pgy6cdleq6mthnsn0c0kovnmmr56tlwhz3dc5p6fstv0dh83qslhz0ixw9uto8wc3jewlfqyi07ic9s2090h6o \
1cb6zexaia1o4x4yneeynmycp387rejry2wi6jcsbme7wjreq2fxteu1ooikeu2mbbugstb34ai6dm0qar18yih1ladi23loebc5ngdifyqt 1w \
-y8rbig24xed9kgcx4np4qa82erezj8lgpza2hiqd01omtjbqgtj1glfb0a1i7tty29p2gbwqwo2mxppry19rpw0n8h6szr6t4ciin454w00 0 25 \
-185irjzhe4es1p8xje8nwu2yzchc7f8vv6mia03fzgoldfeva5ggp34lrleym6v3eqc706yfvd6blw809ipct5243m2gcpcjj8uwjnk00 0 1x \
-urdpzohjc1abgvggl5lmvy5tvk5p2ey7567pzm3x37c11e7ysb3jj40hnp55q5p7qfufakr91g5kvnmp2jja2m719z7kyqhb9u8ln26yiztixx1db7 \
10zbxbofy54fz406fo5fdgc9xg1zgyf0ycgaoi8imqzlqzsbirpr7xadb0f03p8wsl5l2yzn4q2rk29xm0c5a9liprkxdz6b17peyn6ibnime6t1x0a 26 \
x8y6tagmqyaj7pdkfy5zyxffip2658go8281jiaxebyxnhbifnti4nvjxzj0pn5s1mtlim2vepuuj2vb98fzaysnf1fvqd579mw29h3p7lzbk0d58l 0 27 \
-92ild03ckvbwjltz4ufea7gbsuzf2yzv87ida81w8d0iw37oh293td2xekmgma2zzkg5uinivqleka8dzv6d45w8mcb6g58uqeblap64hcuvwn6j7yuk7gsdc \
gpqogmfesn2woz104jojzj0xmwmkmtta2v9678s9tg5kvze5vcqfbk6o7d41kfgdhna9gt4a4iancwk12jard26nbzoipft4o37cqafo8a1s3fxhf0bcwlntb atd6h3 @2d,1 8xisxv7b10j \
7y71n5ehdn9c @18,1 40q2b6og3zjfr6ji8yrk @11,1 3bdho6gs7jp9n94itu0mde1j54h1xr1sfdmry8 2jd3mqbu7a0hxqvu9qtb3x8lqep0jkpu8jzzyh789eakts8y3 \
13stq111obidlb6koyrsl7edetxzzzoo0y9ac429l8p0phcmww @q,1 \
md794ulzqfpmoyjsitx3n5en6lyyyu7xscf20w7d0f51lpea45olvyrlmez2vyo8w1phawj02iwj1pftruxfj7ohims6whmegdnjd8t11gqo \
ihnynu7z2k7zk037u2poq64yq0zqh7ih685c949bdhsvhw5rduvlyn6ni7i1umgeaksjhhtkd1ds14yt062n4srcvsgozl5iluphbl95trb73eiyi5 \
bgxa0gkl29p14zkzmrpsu30oqkfmmntz2ipn3atqevkz04zgvslsdsrt2las89vwu4a7gpxbn3oq24a9gy5d04gsm2hdn85qwiyr2qywqmb3el6fbyg85s @f,1 \
1atszg9urc6aiy429dfe1frl7sc55iyhh35kiq0wk875bhkahaxu5i08mcan8uhwyocteovebmu5rhtdv65w6arri3822j08hmyi7utup9nf1xsj4gk1mrblqvohz4 \
r32dlz5x94x47tnibb24g3i79hh4zkuibsnyj2ohj642xa5k8vlv1cpx78qsg2eh8u7bd4xmnfkubl16uo2v4mecsbum88ya6xm6pxicdq02aezj8w4ryninvgeqa2hh \
1rhvfvwrb1iicp6z7wxzad2esmeg1q2sgerq059r8u53bs41777vir8jr350iw2awj38m1s0r9eqqgcsuvzx1uylixjqwqba72a84nlxicgowddxfg9y9tynfq7dbixtm2u4g @1wu,4 -dfy1fx \
@2x,1 -1wq4cb @o,1 -9uos1 @4,1 rwcip @3d,1 @y3,4 -bc2pg1 @8,1 -jwn9p @8,1 5y6wv @7d,1 9p5x2p @1x0,3 6zkp 0 0 1 @9i,2 @9m,2 @9k,e bu85nbk91bhmzrj09 @9k,5 \
@9a,4 @od,4 b p @9u,4 2j 0 1e 0 @od,3 f1kf5x 0 @od,3 4 fnjo1 @oa,2 1koz4r @92,2 1vvb3 0 @y3,4 23avr @nv,2 140w51 @c,2 2ebgp @6,2 anrxj @6,2 898nj @6,2 \
44ma3 @2i,1 b 2bj4cl @9,2 gpg6j @2ny,4 1 1vv8b @y6,d 8 @hj,3 @wl,3 gjdgx9 @1j4,5 @hy,8 1f @18z,9 3 @a5,5 57vvch 0 1 bbhlk8 0 @18k,4 @288,e q @9h,4 @9n,2 \
@pg,3 2r88s5 @a5,2 p @ab,2 @285,3 @a2,8 fp88r tro8w -44eln 0 -ae6rz @39,1 4d4nh @cy,1 2vv6t @3g,1 1klgv 0 -2v0qp 0 k 9 -ksdjy b1jp7l i -eb8ofd11 dmsrkh1c \
r 3a13e0kxtb3 ocmkwtrs934 j 10mrebgzp j3wlwm21s s -1sw6ivpc909l 73z4ovqwkrk74 t 1it32dq2o21cikhg9ccmz 41k2giohwbfq46znneob4 12 -1ig864ebw1qa2mf4 \
1347i3k8d338njfy1 1k -ahooqbgqx8hdnchs 0 13 -143l2b4rcm22tz5r21qpl7cm6nq5tc740 1twkm9lccfro4by4nsjm43jiua40ei9ly1 1l ha2ooubz9riiugzu8c3mzajdsv28s5tds 0 \
23 -phund4y8nkb1anna06yzom15vab8wamf4 0 1d -19y9dj497azby4jewqk9bbr99lg4gghanzjogl 3x8nf0mdn2vh5j6loewc0vvlxe858hsauom6dj 1m \
-16lrdaw25osgs5xufc2zwhb3ngovwvyhl2y1vk brpy91v4x8mfgljt18p02nmts6ofphcwk1uj4l 24 -44m2chehdyn7zs8tjss12z0zbgfutpo2mhqtc @6,1 1n \
-1net3c6j65f4zmo00o0f0utvyyia8vwnlnc2h7239c 2n8b4sp1qwvonz36repbob5pu2qfdv8lc043ry9cafh 1w -15tom5swoem7dx3kr365zpxwcoj6ih9ozgws980u0k1 0 25 \
-16t915wtqw2dwtvd7lm2ujvm729kegis3pyuai5fgzo 0 1x -4jenuhgyuh89rh0kfoi3fqjrq490mqanue4iwyrz59ocud1ad8z4x \
5b20scdwpiysfnph2ik2wggcvu5x1ernh2fbvc95av2zzy5m20gb4 26 bho9ld3nciva8k7iz4shmyi6haguuooegk4qxgs3pdnj7nfuay2o \
bxvjrrvalfo9z8cbenr6j10szmvbc687teghpikkxfxqzvummj0p 27 -jq11vcjlbdwdbi8s5d8z5glmki1493innbwhr8jkqyjx2j48bsrmvl7ifc0 \
13oak9ko84u88exwntl3p9ybgelvi3t8g1l7uu2s9fcsul0in0pg6f0fdt45 @1m,1 @4z,1 uyenytz 52mpcu7adw5c @18,1 4c24im5izz9lijjls @14,1 \
iyn1tvoxt2vl5v6rrxmteaad533jnffaww @u,1 f4z09vxo8bb8bv6z77ifuk0nhp1fi9fogbajcow @q,1 1svutm0vyskwfx7rpm5nn9zri5tpagww3cjj0w67ysxs @g,1 \
xwxs79op0xvfi7373tgktrvbgl8c4qbp90qbbw0pp68a4igajzftc 7pq1xv0pkxvlmwlcmr3pwxo86u94iqon4b4izujhtzhly33mh4y58x2zonsz \
k5rzqm5l36e8h93w5v764n9etio711cfsyldk048yy33ayf7i1mxzuuziayxxkow 3movmwm7kgg8slb0dxzkka3jsss07x1gx5n4pvhe1cfrqkzuerif4tkxbecudco0xmd \
8dfi4tqhva2tejrzhp4kgvutzu3lkh50iq54sqbhltiorxywijs84sa5rbiljgfi211zklc @ia,4 -gr6gjz @m,1 2667vh @2j,1 -tcu7n 0 3n29qf 0 @ia,4 -3m9dx9 @2x,1 1lt1bn 0 \
yaf87 @e,1 e3uxdt @x3,5 rxfbh @6c,1 @ia,4 a0gdmr @c,1 -1qe37x @iq,1 -abw767 @4,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 \
1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1298nc4j4zcxpzgor @4,1 494szcu1gd207yxy 5nyd7j8tbbfl51y5 5vq4sh @o,1 @x3,8 31 @16t,5 e p 29 2 atxanr @25k,4 4 @24q,2 \
2 2ffbgt @ia,5 1y04x @ia,5 2kesx @l,2 t8aap 0 1 5rnfr 0 1 pqyxx @f,2 rs5cj 0 1 dw2ev @17e,2 6r10p 0 4 2pdif @iv,2 17382v @ig,2 @wu,g @2ed,2 17 @6,2 \
5ighmj @gv,3 @6z,3 @c,2 @2em,n z @1i7,f a 0 1 13 0 1 b7j5yb 0 1 5buav7 0 1 1b 0 @258,4 @255,6 @1i1,15 i @ae,9 j 0 1 1enue5 @9,2 4kold1 @3c,2 9 @1r,5 \
@10c,7 @109,s 4440u1 @7a,1 -2z3vv @gy,1 262v83 @5l,1 xmrr7 0 cavp tro8w 1szyd @6,1 -1c29z @1v0,3 @c,1 mz44jh i -aayxe3fr e6kbowps r f6157eprz5n \
11zw9o4wte68 10 boxk84mbwr l3xxdeq8bvgg 19 7lzw01enom6sw203i45wrn0hwcervffj3 gl5jxi5twlcjvefdubqnf9tbuheh2u3g1s j zlksto5t5tqbp cak43gooar2cg s \
c47d2omd8j1bgzxv5 4kohb1mpxcrrd7lds 11 -12ggiyptv76h4x5r 1eo5bpfaqvmdyiy9s 1a -50pud1w8vd1wsydkxw7ipm4tnt4hv8augvnn4i5 \
edm4w6gkqtsfun3ap6tokh7y9lw1rgo8swh3tog t 6tilgwzs7racl4mdp67cgj 1ftfe8i4bek7okss6tgdyztm 12 -6lhw2uqyigdje1o1adpjgft 5r9pky0h9m8uqb74r9tjvzag 1b \
4tzya5x7i9tf28jbcspj25tzqgfod8nb6a1i6ib62hn18n i3hbczd5ymjlkvr9ogtwr8jq92jyyva4643evezv9ciej4 1k -65t84bhyi7024jsfc54w",
  "fh0hrqxhsm0g9hp46n9d 13 -3942601zc9yy34otr7zn8b97vckztqao2hmr 1maeda98ip9t88xybk5k8pp76k9jfl4l2rf9g 1c \
356pgobfc326q31rt876oggtxvqbeschv7oavh2as85d0eccrf6l4wxe6g 4kw19e3jxtaqsilnchjngklqcr4ycrn2x94nsuzcoktx7sx9yvtxushcw1 1l \
3525yncmkcb4536m0uwwz31x0019kn8r0n4 ekllbkb4obgb28hkw1e26fasn2duwa59outd 23 -dip666zf8j8qh3sfmp20hs398myz93obftvk 0 1d \
-jmz6m67u5a3botzh848708mt97mnvzrbrrrlsc4abjtsjh9k18x4weuhsgoj10xbn2aed 3f2sjqjmbc38k9cf0ein0gqdfft93bbdy0apzb23jtztt91stvprdhs4nxm4cskzqq6jun 1m \
-8e5stsbo77i4k2urnhnuzkb2vhvc0okshowwxokxr158mkg 26bbt59vk46kkr3ih3oshgc41rj9339thzr12f790jycj25v 24 -8e4dftem6wlb15klx8y0h1fpv3bzs3lf28wwjwc5woncrbi 0 \
1n bj63og17p0z64f2luoz4p0sg48y7rylopyh2mrm8xdo7idoz1v2fewynsxma9wcmjmfpmst8aidquo8ky65axng0t124dwt32bayw660w \
pqpcbw1j3teoesr1eg57n8p1qck03ydu7jdw45uh4l7b2pv8rwfe7j2p6jdiijnt3ueu2bzmw2ilnfo42joi0mftfq3yzcknsqwof3td1 1w \
-jklts78tsvn111gq07zdhjofr3gfbomniqw8mpevus8j9s7t2fcfhvmr1xq8in0sdgiuh8dvqi5kw4umusd0925wq4fduqrs1avze69kw 0 25 \
-1dbeugy4dg73r9mboy8kquueal6m2vlk44jsklzkkq9sulxudem6fk9n5xqxox9qyozf1qt2vvqi85xucutr252idz3agipgbga4c1s \
25840zo4lbg818e947cfmxq3571o0bv5imm5ochjfdrlx85lqbpa6ml83jm4jjmzfbj8i6zywo7jsyb0c7n1i1vbgb6bwy1pze8q19bg33 1x \
-k8kwdr8qko85xqxw1tcy7ocl7x3z64zvg3v36ho10lbs1weeoyqmbw7xryv3ctzbxkbdj1pnbwe1k7swn3180hhsqz4r2ejbyj1jrw2929lc9eio9 \
q1r652yiv5hk9sc79n0shmlohabskw7k5ppad2nv4ckk2av6gnpgg8kzx600e1h2gx91xy4deoyjrhbhmnrljh5mkr2jaswl9liizrj913f9jmmww 26 \
9esksjft0sfhhfpq0o3qdsiliwc9medcmcxj046f7gtyhtwaa11zebhying6ewmfsorxuptjl0xt8631lw3obdh5v5uq6lajntki5kmroiw58uv9 \
bpzmkabxotgwisyagxrctj65m6g3v03egyys2a7505nnffotwp2gei9g5xasz49hb7rh2ocrmt8chrldbzw7w5x4rc6jhglv64a4y3e29hqo3fl4 27 \
-gqsx2wwcwqgk1xdgliirrx9qd6gtlb5t32hqoxtsud4bi0f1reld6kmgyt3gojxb2tm35he2yiltwdk0zl06681jbbuum9ujx02gt0u7zpz5x37ep8fs8f68 \
y44smpw9vztjq0nujpwifylrs9i9xz60cpc4fc4abikost2xfphsudv51463la4658iumnjuzstcw3gd5du9d4a7m4nfqw34280mfz54kc4u6r22pvc9o0m5 @24,1 @8h,1 jwy0vj3z1kt \
ajyyopd45xq8 @18,1 1qqzgt8p1mbxe2jx7t69s @11,1 6r0jnt46pv6uboxd4ferwf6tbkfj8s6rcm60w @u,1 232y8bjnmyw4zbxjsmy6yknhamn4fzrfq3ojlev83b1vyabr4 @k,1 \
11pnukk17okh2sby394eje7nvbxa0hnztwxm464xcf2rb0i1lg5c09gvrdvjwevww22j3wuj5g4blscb01womg4qrrbb8kuin69vvkphy4g \
1gqybjahplom2cmab47x3ow9p9t0hdifb4dcia9w4ipgffglql4t1ta6iqnume16nwgxmu1lgcnjk7y65zziziqn3f0tfokqe9j9m9f9a6pu0fg5 \
13vmuzss0r1i1xp08ynnf5f0nafesivr8rxenixkoxgclz4g7rxej55e5jp74dwlmuy3ep5qakytmksv5dedn205ddo2nyvl49p1qegol0507ryk19i6 @f,1 \
2qyb6b8bf34jd6chlvsjt8szy2ct56dicsvlmqvqqjjn7ik3gzn6cr9cxoaqjucqmt6fssibhcyd4cge40wfjpi0m84u6lh5yzzgxaf6ir9didsasir7x7bwf1l34 \
1hnte0bs5gqhsbps0ehkpsw9zian75yexq9jar15980jxqq7dx9pu1uhhum3o7u9c29vx0nqh6txdhimer0w1wy0mau8qm6flrw2t40v40wduypkb61yf04lem58geoj \
3lle1m9xudoefd38k9bnd41pdmweskv2r677ahxgzksfqny0d6w274lcvxfgf1qcqc4jahiar1ittqn3in5ybf5urzludvaa979jhzkjtlkmwy36v57gfu60183jb5kkrsao @bt,6 -1lt1bn @2x,1 \
-ydjaz @3b,1 do1sf @bt,7 -2667vh @3b,1 -b5aet @4,1 8q2mv3 @bt,5 0 @u3,5 502wcp @bt,5 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v \
2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 2wwwtne1mr2cx7cfv 1uraad7sbfgklg4xs 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg pmt7w1 @1a2,3 @u3,6 31 5k \
5v @1i,3 e p 1c 2 6oe6d @36q,2 @1v0,6 hrfn3l @bt,5 6mr9p @bt,5 ccgsz @6,2 9ihi9 @188,2 1do9z @2hs,2 eqjuj @c2,2 u14n @tu,2 8cbhd @2s,1 7 3mh0v 0 4 16mh7t \
@c,2 2d8o79 @24h,d @1im,a 9695xo 0 1 7d4azi @a5,5 @9t,b 12 @tx,9 @ck,3 gjdgwb @c,2 @2ro,3 @92,4 @cn,d u @6,3 29bpi5 @o,2 394s51 @f,6 @o,4 k5ydfl @2q,1 \
-15ilib 0 4yu13l 0 sz1ld @2z,1 ejqov @8,1 j67p @3i,1 -6v5db @135,3 @c,1 192enqe i -8884w6p fnc38nv r qrtzm2uj1fl 1akz7k13zv7k 10 -dap33046hv kpbncwhrxvcw \
19 8i6i20meesjsgfu0eqmu67yy9xe74e79 en3lxek2s8qr6tp3hu2nc740lexfhbc8w j 3o4lsvt9p7ory 1mvwdcofgz5sv s cm3f0mjzj0uvgub6f 3w8j6qlzxufvvd24g 11 \
-2pc4sqjvw4fxydajr 12ydbve3zegeupml8g 1a -b66qhlf55g75un3mxtg5dfzwaxivuxieb2d54l rjrq72nukgri2o1yi6vbo6oh1m4ndqlogmwvog t -of3xql7prgbr6j7fycbfpr \
1rzi27jzzeu9y278ib14bif4 12 -3kanv3e9cdywwf44oip3pof vzr13rzzpf4z13m95ik5r7k 1b k18xo8rn9ygagps9yvwz8riaps7exdpv79tx4bl8p5jl \
19924w6lqwhit3vi89lopw4wqpvha5xzrjlp1omhcxbj4 1k -1785bvwb7vcx3mhzzj0 2oq3jn20pti2abhd721 13 3y5ak2xfejyw7lvxj81z4ml4m5q8d8nlhqt \
2e91v3x5u4guydjpi3c5b8t67r72qg1a0nso 1c 2up9vufnpwpy216jv0lfsgkacfbrpmabbgd7tvhv9zswibmcdr85tzr6 5t4vpbocpvimcocv7q7so65khnwatmfnckoif2wl8k8t2cv97o5ow0r7 \
1l -3j1xep1obu3rxmc704wpllg50btrlthc0 ihd98jyogdwcibxr0pqup13wionq8kufkj 23 -2mb6z47wmcrpomo9l5c2wk7a5bcrhezpkow 3ldksnvqr6pafkbk9507yv7rbmsm3o1x0zp 1d \
-a94rr4l0h0qhhp7qoz6gwfjl8hqf5cc8q55ttduvcptc01om248w0dlm9yccep41q4mrf2o yjzraurkh2d8jnz7r1g9i4r51qp3cz497n38e29lmagl7iah3n8bpfgjyu4ivcyh2hetpdz 1m \
-cqsf6x2kt8dn9wojjm9e05chiw5qku9zjyt9228dmxf94ao00 31xs9a2b7480jiu55xu1wwo6shl54yi5zpz5syj5ev32gatgsn 24 \
7nwj7eprlpjn56iyi8asclygcm0rskxqdw8cubnahxs8bs16o 0 1n \
gah8dim265ft00sgupmcgk3cq7qfpnfe30cic6e6061zwa3w52ur4lsfml1pwxu25rjx93nrgwlbxorjerq3rj212i2mqjew53schmtaolc0 \
17i0yxxsgayvtw1hghbqnmgxh629dm0wsvo23204dpx52fp2k4ojeae35jw4stuj9sv5c4s8lr106u06mvbzq9hypca3xv2m8xpu9dmp1g801 1w \
-ueii1uc63zgtgua78xwzcvg4lwlg019f6s4phdiz3cmeo8s5drc2tz9rmh8oqq8sxh1epaqjpcrhrxcad1n49dh114eq2meg72itr0id8hkw 0 25 \
-lcxugkbz4440vjuuti940clwnw4vwa72tqb4r2brr1wiqj4urq5t2kcnagnoh8a50kz8y4gms2cvlfz8mlmwwnmzskuyl145pl33r3qio 0 1x \
-5ffkabfajlw1t8honvsfsolvhiixz3yrf9p8b9bsc4u3hfrxmamwesgo98dmav5ftb2buvzqgtqolmbjrzcrrajlhyi6zymlb56580two9hntcw6pxz14 \
6swpaxyt2l27keapqy4pguma3n1w8gkw2r2e8t3mh5ek85iof0a4t92y7kd2gkr71hmum2yrjvmb7y5ghrz68a4evkxw8bf6jm6lm58oa5ccj2x1lqubz 26 \
5ittby810vikd6ad17potg9gqr4hyw6ztvkzolmx6bcu8vur9vvzxa893kwewdmsspsx7fo9bkhb0086ppzb68otz1sb8m1lcofxxajq2var3hdg6io00 0 27 \
-3606tfmaxxyuhrscbheu9yy5eh2z8ir90jue2w2cpptssn6fh2t9pkv7dy7dr8637ndoahk2qd6fypxg0bl42myvmcp953knh9kiv19pqma0b40n6s9j2zuo47pc \
62holkquisuh5ivioii8iwprbmjkltstcdekd1imgjqk3nobqacqhaorryur51ehdjjruu01n18d85d3151jhd52z59nggm0u4kdv6lcc6mnaqs07eu10tmmsl9h mj7bv7 @2d,1 2csnko0ma1o7 \
15enapszjvqps @18,1 isapf3zz5lyxv6x6nls as4qdzn89k3vaoyorf0nwln9ywdub05r2z3 2cecsczd75rktkfpslcq5nvt1h0i01u2hi4g @u,1 \
1dxssf48fv9ctknu5pb7bwxch49etxa5ltp5x7j764idnulnpxc @q,1 \
h24cp3ua1kz9dytbd2yn39dr5pogsu90zk073xbm5zr7kkz8nhrw9tqr0c8b7uqise3425ha34smrpfgi7fa438aw07hoznoqzc0p8u1h3x8g @j,1 \
6diggs92woexey26qz5w5tez5dxwvgy411si9gwhd0m5oaysin2cc9udwfyl4wlns63wb6dmtey7qgf3gw0oqz7m2my4xrbg6tewzb6uknfjzwukcbjc5l534 @f,1 \
h88e3k4s40ybxryc1u5thlw093dh41hpo0lwyv2tlg71hjynnld7c1okjiislckp8kiz2ib2a3xa1mz308ktp9iu709mdgmwcxst0gqouuh3sfx219k60fxgtfwj7u9s \
1l5gtpoora7xmkpsbd80yqa9g96563x6h5rp3ti67a0wpcljtdsb9f5zc5m9k540jrcpubwoln7eayp5n1md5z3sat8hnf670xlmolgoyajuhby88ngyvcmty2fce4omnvx \
3ubzblk7y2x19fj4u1z0cpjmzt35as2wfefllahsl8cl2z15qsnxqb2rf3e0894e228nze7hnxkl47cq2k8ebhuywji1s6kyvjmvgpcgoqos0yxmbujwvjvq18jckbmgollspog @tl,4 -6kjz8p \
@2v,1 -19ca5z @6k,1 -5bgtr 0 1bk65v @sf,3 0 1 -5hjxb3 @6,1 -3ak1m5 @10,1 3qkkj ntc74 9aw4rp @tl,b @92,e 39r3dg0465axs7mwf @4,1 @92,4 @tl,6 @4,2 @tl,4 kx \
m8 1b 2s 2w 0 9 @tl,2 3995wx @si,2 1h @js,2 ro7z9 @9,2 1t5hdt 0 1 ptn9 @23h,2 @92,3 koft @8z,2 7zf7p @l,2 hpeb @12z,2 affkb @9b,2 k3bzh 0 1 50u17 @tl,2 \
1679af @8z,2 47xpf tro8w 1 3 @6,2 ptmz @242,d 5 @hj,6 @8b,3 3 0 @l4,4 89oqet @c,2 4 @8k,2 @12b,3 7 @u,3 @la,9 @hm,p @3,3 k @3cg,2 c @i,c @ks,7 @3c7,5 7 0 \
@v3,4 n 0 @2rf,4 4v 0 1 gjdgjv 0 1 2w 0 1 z @x,3 @3d7,2 b @u,5 @2ox,6 @3da,f @mj,k @dt,7 @2o,6 5 0 @og,4 10 0 1 gjdglz 0 1 82 0 1 w 0 @1ul,4 @og,1b \
9d9ctp @7t,1 -2lzg5 ilsnk -128ozj @4,1 3or9 1hl0g 2lnmj @4,1 ev99 @7o,1 -9f4m7 @4,1 k 9 @c,1 nfbqt2 i -33jyvja9 2w44754w r 27cww15dnh7 gue7b3qu9z4 j \
s6ig5fq9 g58tj7p0g s -2ik7ous8uh4n c0kmef87w483k t od3y5wlxciiubod4i5a9 1nmpiyz4iwtcpbbhp41a8 12 -1ao5tmaiaeujshs 2042d98y97a5vg8p 1k -jw5bivbvn4tkjy8 0 \
13 1lp1u0sagbzo3jm4w4ato1j16i16g3k0 eqomnyxp6fshplem9v57zxno5pqischld 1l 32bnu8r83chdqx1l24gtcut6y0g9ovsw0 0 23 -5jmgsincbkbjdpsgj5lah3ez6pfsin94w 0 1d \
-xvbs0qp1a6taeh5amnqve8s0p0yxs846jeyhw 2bp4b4i1o2as2nvs9tb4b46wp1373ojo13ypnx 1m -29ecos8bzl0gi9iemihn8ag5ymuncqd6b3rb4 \
gqmgmi0c0gk0j6curgmgmfs507u7xpj7f6xxl 24 35inmpjowwswhihiinevmfg5nfoic56txuyo 5kvhji0405io6e4a95jhjh9do2m2n8ieh2bb7 1n \
-pz4n3l3yvi2xxe5hfs1u6siafdtwkf4am2npspwcg 1g8lm39xhk1rslo5c6rqq4usf25wnf0cwbvvoh1slq5 1w -o8uuk7lcsrf4k4s3tyt4sq376h1nkf5ba047cbkvn3 0 25 \
-oq8ec5e8klcwjwn6902xhsijvb9levmx87n7118z06 0 1x -10g188zhujpjixywg8uvk2gafl8r8mvddvpfna247qmjebgc9tg3 \
18astvocoyuh6phocjx6rtz22psa0brxl93kvizbrrp0z1u3fw6g 26 5eejk47qlmgdhmw3zmgr8pfsnw0ou41ppp6e7loufxnxwelw6ww \
5jclqgjl4ct5c6pjkhnch8vrc8191gzp5my3xveyyymmdq9fhit 27 -131omk80de3skv4kzqqx3j3zdozpi6whs69ihctl59ixls7lz45e4vyfe0 \
2c9hxztgjeau2u8kdb026jnf2lzubn7xljw6sd8rzynfhqsn4ksow5glk7 bpnvej @1r,1 3ms31mfj liu5c6saoqv4 @18,1 88ot6vog9z8riwhs @14,1 \
33v30jp94z4bnadpy17gxhcjr0itgasav4 @u,1 1crb4n1p1afijwigmfmgcggyqzp7jpmgqws07i8 @q,1 12g7ho4gbn4h99ru9ni8d8q78a25peayk34pz6hd2juo @g,1 \
evsowsb6od36aciyzs88lxlhws688dcegbe0avw3x5bku6gjhp28 @f,1 68dp6dw2a8988vsfpj0w950nuw1bbjv4pw52p2rvpbnwhayztgxgwd36ns4h6o \
3ysvsp9oim20ke2xgr5fhtvwpcjpumju8ukk9dnsa1pmyey4r4zuobg687dq4bgml 8w3js6bkwm8ddshl5a0ila0cnrsbpi6ldcqfnk9n8nxsr7yj44ddes00p26w2eck02hvk @ma,4 -3tm87p \
@ac,1 2kbfjp @o,1 -9h5ct @4,1 8ve0d ilsnk @ma,4 -cq2p5l @a,1 1fknqt @a,1 1h5q67 @2v,1 1x5r79 @cu,1 @3ed,4 4vcafz @3ed,5 15kp9x @au,1 -7485j 9awbs -4jh493 \
@i,1 @y3,8 jo5mxjwcqyvytndh amkd7bfjcab48rr4 @y3,2 ucw86d @3ed,5 @d8,4 @1v6,4 @a,2 e p 3d 0 @16t,3 n2lzvr 0 @3tu,a ia7ph @1g1,2 wv3d @1g,1 6 lv5j @25e,4 \
@3tu,4 1l27 @n4,2 bf5bv @o,2 aki45 @9,2 bf0ph @d2,2 tc1it @6,2 3o069 @2n,1 7 2abj5 @1gg,2 llyu7 0 1 1q8qb @mv,2 @u,3 wv1z @188,2 @yi,d @1p3,5 7 @172,2 \
besum3 @9,2 2kab4n @6,2 @2qi,3 5 @6,2 @8e,6 @1pu,3 @1pr,7 @1po,11 j @1vi,2 5 @dn,c @3vr,4 @aq,5 b @1ur,2 42 @1ur,2 3b2ows @1v3,2 1k @9,2 e @o,3 @9,2 4 \
@9,2 8 @i,2 2 @6,2 @1vo,9 @1i,4 @1vr,1m @6u,4 @9,3 @5l,4 @f,3 @2c5,2 101 @f,2 44ucyj @7i,2 13 @6,2 3 @80,3 @tv,2 @86,4 @f,2 @up,2 1 @2rg,2 @1f,8 @1c,5 \
@3,z impbvz @15,1 -xb5pd @1g,1 11df57 0 1nwm5t @6,1 37cr9 0 12pqh 0 -8tfwr 0 q 9 @c,1 l1578r i -ly8fdxtj pyqv5ww0 r 4qqngiv22jv ehqoeqxfhhc 10 5djxg9ya5 \
9nts9tyabnk 19 9548pz4xw4hwm8uosmc5zqv4zf7bmoz r52gmm2x5ha1twc0247j9s38j1t0s5zs j 18e3ph6zry0k9p cyxtnojd8la68 s ighcfs5kxf1iyokx 5fgyx3ncgo69jd9s 11 \
-5dw6rm3vk8megcy9 2evjipmdjeqs8lwcg 1a -1fz4zep59utmvlbdhvcdvr5oj8gpoo00o2u3s9 3e0q8j2kijjycz42qrdxbxttz84brv10ss2194 t qablhor9gi4skjxdpgn97 \
bijcuctndonhemao9ozsu0s 12 2n1z1eqwxb37mb6z7q16rnh bijcuctndonhemao9ozsu0s0 1b 2huf0hqcno785hvxs0ana6ojgrf8r83ugxqijei7d9o7s \
as5jh4wceuox09qjrvm5mvaw59vg62cp7g46pqmtqqsox 1k -6clner4k6rmqghpt4kxs fh0eni68lx3yh9cm2yer 13 8ieqwbcwon6b0j9hgvzua9mcia68is5yc77 \
47wsedpk7ds414b8v250kn5xn562hklzth38 1c 4tnksoo6iigiol28balckf11pw44ej5nm4m3og7twl2aqxzv5pkzbsveo \
9hdqafow4jwqhtr8n2rbxmh54gexrgszcayw2ykd1v85s0kt6ui80k5j5 1l 2yf0tcaps0bzu2n1bajxrzlwmfruxo6lts 11z73lfe1ug10a2t7rj955shesaime5hyd9t 23 \
-v587qy5f1rhi2433qh3c0te614n21asge80 0 1d -htpa7frqi6mdon55sl0ybvx5eyfd9hehuym6idvva1sgwn4ymzh1qqwgqtx7m3uw33pkc \
yd7ciacgthwuab4zol4dz4onaqrf3ccda6wnjxtfzppcjx8vtrp74qhuuwak9acs5sgez 1m 124qkurl9erx46ei4fampbjheb76fpb33hdd58lv0j366rh \
riz3hj97gsep3smri2ugc0l0blubdtdahsenq6tstq4mnzj 24 6bmlf65j9plnz7jxqo0qltkxj2g94v3k836czqr6yscldk9 0 1n \
2pxkiyim1cj7frb9bn2xsccumx4vu265ft98j8mqk6ae4fkorjcyeenqpqptk7n1in77qy2cmdljbn1joctscwrhi5c7niatja5gs7sxkw \
5vkz26ofe2taggl4ycbq2756l16qohktjlv7s8oz0zucbpptlp8qr1e4i6erpwo1xfvltfg7rqv0g3jid1dlat5lobpy6jxrpmw551saev 1w \
-4nh9x3y3xjkur2nuezpgaw4durwssmk17j8glc5pd2d6cnz2so52i544ymhfrijl3r1y2kryutorsjjedtasawf352cvid1e5qojpyhyps 0 25 \
-5a37pix578seyiuwp0byv5wabzgihimot9bf31qa2whswx3cx3zmnfplz6exo7jb0s7cg8iwedng6qpmgrs7ns4i3rgwancyo9lpxq8 0 1x \
-12h0ggpe3co7bojnx6fqtrjz0o24vbp7d5d5jx6gg8kbwkndbr77z8hzo2tvr43etr8uibpfuxmqt6vqu96me46qc9pwgfrqg6cirkxv5tvai1bczg \
1dndhb1mx69005gvgg5455kyw08qzsjqsjoj9251kr32fqm1x89272e9t38m6q2u86iw047wz9ftnij7oxyts14npizl3ux9t1sizyav4939wtrd99 26 \
3jsza5bnucto3fseok2j97wcjex468n0r26xumv872qlay8sv12ijnp0jies6eujk53859vyizw48e68sg7kdjhxv1km0izf4l3glbfuq982arvhb \
497brotqi0rrs8n9mzer6neayzpyybz7l89vmt8d3clt4c6c3sjqbipiy7xscir9yi2qr3rig8k0zj4ruol2ehvuzkjam6ys7cqbb62o0s1vm3dh9 27 \
-te1qdoqszsjzicw1q6fl3961a87h9ccdez59sf68r940pf2topmr66oiwsif782u85tqsg1luswzjf3qssslg9kqkb8dqrzt6e3km3pfzwe012eq4hb3n3v \
1q8jqfi697qgd7gs79gvvu9v1xig5ihvznxa1kgkfdtolwyvznir1e6lgn9aa8e63za029wdrzbqb1x3m5l1s7bk0918tex9w9bv6ireyyf9n2dtovdu83vi @24,1 @2f,1 23n6w4rm8dj \
1xkcurl99j40 @18,1 1u7fml098q85jixkl0l4w @11,1 di10loetn5bh95vgccf7s55w22mpdhhlvqbk @u,1 1cx36vyx78k4mqkdu9hcur5tjpwmh7k2niy1zea2nch6svsw0 @q,1 \
3dasix8i6g0aid6fvongjkd7wz31w8t83zb3w5gueg0hw8f32aldf9uf7hu2p3mh7el84e0h5jnmtxs5qjsq8df59js1hqmxrgauxp8ptz4 \
tsfadts5i5eehoivgvvaajs4sy1sobuh4lx5fomjng8nud8cqju48myonjkifnaxpij79qcl5nw6wpxeys3gth70wzr2bcrhfh4766io5gd5anmcr \
hv02tz6ehnrvkfgq4dogf7ibcvfuz91yxbwd9usx19tpdzdly2t43k0kw0u0vdpr0m29mlxlcoaf5ispe1j8mv2bs64npastbk6z876nfztyyuogq7z7k \
3gh3gv0cifgwqexkeixrrojq3v0wb0zrzbuk34x4urnd7txrzb1i2sd6xaikkgsc7yk04jsrjyngm3u78b63ken40i2hmtujsinqd1itxwuja4rndqrog7r \
a24g4kxip5mcpx9zy7noahd2ef5tk40uzg8dfrm0rddlzxwxvxkctnao0amtz2ehq1wfq8hrwz2o55p3dj5qe5nsg1e0amzgk97et4lhnbgej2og67v9hfpdvr4 \
ou1n10qbxwxvuvf5ufmr7n2rw50lfiaq43l50asnfvsoq4u7g2j4pqskt7llnc6l6zqqkkaogcsut82abibx333m5b9s6hd503chostaovong8ze2093nc4adqqpq7h \
1n3tut2k2a8ll4cwsgrrg3v2tjyjstb069x60ybp3gmca841ku15mci507k341b55tf6s7tguy5s4rwy99tsn8h53rj2w5j4zome904tqp8k25woe2jetewlpbenk3if4000 @f5,6 -1fknqt 0 \
-11y0tn 0 xncrj @11f,5 @f5,2 -2kbfjp 0 -r7cp @er,1 b7z0cj @11f,3 @f1,2 0 @11f,3 @f5,2 6gxx3n @c,1 @f5,4 @1ly,8 3ft8jvb42u5lcgvpf @4,1 @1ly,2 dfw2wj \
@1vi,3 @3ti,6 1h 2s @8,4 e p 1b 2 eov949 @1vi,8 2k07sp @6w,2 782b1 @3ti,2 68eq5 0 @f,3 4 35elb @72,2 a50xp @f,2 1q95 2z60w 1 n0ohh @u,2 zrc37 0 1 1fhrh \
ntc74 7 1xx7t @7t,1 4 155bnl @l,2 155dzz 0 2 78289 @3ti,f @np,2 3 0 1 a38ev 0 1 g9a8ii 0 @1l1,c 16 @3t0,9 @113,3 t @sj,2 44ud7n @sp,2 @r,4 @1e2,d t 2 \
@1o,2 4nkj81 0 1 bvsxpg @1l,5 @i,5 mygwx ntc74 -1qskn1 @2m,1 4ig65 @iq,1 ef1x 4ng5w 6ocef @6,1 2hzr @6,1 -2t13d @35,1 q 9 103ld4 i88e63 i -12htw84x \
1i0e7bcw r 1qem4b8ot3jn 46qg4zk35gqo 10 274aq422dt gqxsjy8cluyo 19 9yvmaig2w4f6nucw2sxgj4tce1jpgvud p3avq0ts11wafmpy8t4nr49r88f2euu4g j swaakoi0mbfr \
9uuj15ug6b08 s ye9k77po1kfzpx9b 963sdpa6okmu2h28 11 -1d36l5k1ahgpjkejn 85fd86h1xucaq75z4 1a -222gra0o5etwpohsrgvp03jfp3yu769zyzpc03 \
4kumnfn3knastqu2xstiz3ayp7435cpac3hyv4 t hos622k6d4cz6wxr7ag0ax 1adhlhd3yqgumwi0arvntty4 12 3y9jxg42yrxhtn0j4acaf23 55hydxgfuxvejm0173inbbsg 1b \
73fghs3lpbfn8mfs9qt4idwo6bzc26749eiuzyh2n4hl9 n5q20qjsbhzk18h6mbphvf903yf57y8bo2526ih35b29k 1k -lxot217zfynickps1kw 1dumgs8rtqtuk1964ouv 13 \
9b8s9o3tjj541it7vogj7zlovcm2zwb1uv 1yer7yul3jaazdd4koda96zimmao8u6zp6o 1c 3hkw6wuftvxjvd3gw4w2svrsledgonz3sa3cl1kqxzo1qr0f036z28g \
9w0ihex3c95wfygmvypcr21q4r0f48qfe3hcrl50zhtm6osrr9tqfox 1l 2qvextwkyb5fhu3rlr5er1l2i62ehqm8 d79lqs8gev6k4r7lvkho825qqoi1nnt6z 23 \
-qiothxnnfdvin81icdj8metoosphhc934 13lst8cpd8ljoe9mtmph0o6h881i4yzfkx 1d -13ipwg8tr32pup442bc45lwzvetayjju0haqr7eag9oakmp2caup0d4xa61p55m0zhili8 \
1qicbetm4amoob9hqw4ur97lk4pwy9owl1b13ix6ircbffwotgzh7tl4iha37v3k29vcbd 1m axhk6o11vsg5egaax4l1z7a5j1s0jcj8io3lw6iw74wumio \
6ycdyievdx8xs3lc2muu0jidmv84rpndwadyxcu27wpqwh8p 24 2h64kcyx1bf7c8ptoq8f3gsm2rzss4br4aaolsxg2i9hfojk 0 1n \
iy8acbb8dojr7hizumttkdfoh8y33g78e7f8h5n2kxq5rx7acj9yhhygxgkntv7ik2o90poaxq3z2jqd8tohij01yl1y3kmda5z0jv6fpc \
19eptco1cjxwpes7ghjb44t291dg3xwlkp0ojvfhqy9f9y4d50mhz7vqu32sdxdwtqbp0jtub16w9yj4fle0hcsia7h6oa006cjk6dt9zyh 1w \
-y4ct3knfps2sy5dpgsovrw0pvn56ju2wc8kwrkz14xh7jezwq04z7rnzy7sjv7ogla21bysndkimbpnsgek7yc9ltg569i95o17il0cj5s 0 25 \
-11l9tf7dh7a0il0mpplaj4evr5v5ipidgs2n58ev8og2wy6025i96y20h9tmyh02np1fmmll15b9g72i93ms8105y45dnf98mhj9nocg 0 1x \
-12fbvvi3lnw1r7mqemqqjg2cc86i7micy96fyugan94xen3by4lz8othrh1z8fctwwamclaog4whhu07l770zmoj1yj4ewsyhlb0l6verv8ksb1c8 \
1chgk8jqyquyjb41fqn8lupvp2fscx7pbvn2x9f6rjnpo7ib1mx37i2k92na3z3yyymnz6hixzo0k4a1oo9wv0bmptj7460i86etm0iiff05iag61 26 \
buz5xqdkpjq3gvolj2ncu93ls1a2qytzt0vmgayyulj81ugzd5zf425id7y38umczmw6tv3ih09igzrxykttl1k8x15f89zgdyl4wjb071c989fl8c \
dycwlokme0aru24uw32s6fa5eq9ktw4tg2u5ammd3eooztsofygu8q8ju0f7r6s5c8sufi7la6jtsgc3gniphacidizwq6b8uqfkt3bsxqgl2i9igd 27 \
-aireuj0iwx8tsezx21oljz1yitog4j0pvasdeksstw6edwmk0k5ig5de515jyv587o7g4foyladxoqo48cpa8p7s86i8p19llsfcuvcrhmnlqidewev1kcg",
  "l8ojmwxfvlpz6cdoogxiu6obdr844rg12uplbcipqhhouov58uj61gw641hrryqjz7gar4amrcgulzc70dsbbguxt8niozt2m77zp0wkydirjcftbsij4g3 @24,1 @2d,1 8vd2q8v05ob \
8dgw9z46axhc @18,1 8y067w1j2f80ih8vm7sw @y,1 8t3ldokn2z7refrwippn5uejrqb7orvjls @u,1 67xs9ee6pmlkemfhjldsegfdhjjfp6ia1uo07un8vxbao505c @q,1 \
oiiwzcpyvr69drydsuxelaju9qv2ez0b26k3rsm81oofkx85e9tkb3z4b52ikjmuyx4n5c01684p0ulfnw8pb3nlo8luhxxpq59t6z8dxq8 @g,1 \
9kztb0naeq6nhmdipc2tn04a2bdkyi7qbpufjxtngpv4hy1fezq4dfc7wdonzst0nybdmx8xy9tvdbmcxhp2wcf9d7e8t5zxafmwp5t5ihvx019ezb6n7k @f,1 \
1pe74fkxthlw3dsfb256kdfu7ux02jeppe5tbw4sjuf4kazn8pffikw1v0gl8bl7419xpqbzsojz8xakoaggsjm651xpygj8ppnomsfp47rmmnhsgq8r55r3kqv4 \
jig9dl8hzx51laxw7690nhm9282ic7518sa7uqph77c2zrqm0jb3zmxnk7rdd4x4aexu2fht9a60mvqu0ahycg8ffupv7rx8ckgdhf5if9u0b17l62qwvaf00v9kixfh \
1ag2vub647fl1950whsttcefeb61u4t78lhzjw8rzaqadoqfs41h7g5nlbv9zoyq1g1r9zobaznflho6mimsp5sievlpomgl169ylgp1wgrtjdldsuu3ic3ps8wrw38uze8lc @8n,4 @1ux,2 @11c,2 \
-10y635 @61,1 2264tz 0 @11o,4 @11c,2 @1ux,2 1p7erx @g,1 beu2fr @3s3,5 0 1 @3s3,4 @8z,e 6jbb4iz6728ao9izd 44r39rdgd958o5zwg @8z,4 @3s3,8 b p @35o,4 1b 2s \
39 0 9 @mg,2 1fnnbb @109,2 1l @11c,2 ooo3n @7w,2 1f73jj 0 1 29rxx @1ux,5 4tbj @116,2 1rr615 @8t,2 59mbb 0 1 a31df 0 1 43c1l @98,2 gdc73 @c,1 b 2km04b 0 1 \
n5jrj @9,2 7 @92,2 29rv5 @8z,d @1ma,4 5 0 1 n @7t,2 5ighm9 @7z,2 @40z,6 @1ip,z @3,6 o @116,2 a @l,f @119,9 5 @119,8 @4dy,4 g3a6r 1 32 @f,2 1dt 0 1 5igh1w \
@o,2 4g @9,2 1h @x,3 @4ev,2 h @9,2 @u,3 8 @x,3 @19,5 4 @aw,6 @11l,h @o4,a gjdgxw @4jy,a 1 89oqgy 1 3 @f,1 @39t,5 @9,2 l @9,2 1x 0 1 83bswv 0 1 480twh @c,2 \
k 44ud8h @39,4 f @i,2 @4jp,9 1 @i,2 @16,3 @28e,4 @u,2 @1r,a @i,2 @nj,w @3,9 c4ghqr @8e,1 -1a04s9 @8j,1 -zwitd @4,1 1a1xit 0 flh 4ng5w mt01 @6,1 -689ol 0 k \
9 @c,1 te4zq4 i -15w3dmi5 wnpjp0g r 16gwhya14spp di3og4hzohz4 j 7ffdnss3 51fttogns s -2oen9o1udeu3 f04ergq3txh4w t 7mk48s7xae19b2xe85d5 \
tbh9lhiask45550ad2bk 12 -4b9raeathjfi0w hq7hsc0s5xhfwnb 1k -4yigh9plj08gtls 0 13 -6yu2iw3klcpuxdmegnffppx970d5t6o 1dh979tfxvcszukr98o0zedo998bfk9cp 1l \
dsdsy2wn81ie8wifn0dvrm5b8tl8qg3k 0 23 -isg0kujm4n4ao6eaf37elyn1wl6pju2o 0 1d -1u65o2ol9tsfy0xy4mwlweydvd3wriphhjjdy 4t6bxp5m960ee21t9bx0n14hyp1sv4pudcg9f \
1m -i3x52grjaytxduu6u2nsjto7bfshnpwn1ji8 0 24 -1ghn6eeps4kli8izqjy2f1z396757aosaqdc 1lq3z8dvf204soolr3z07odhzkclmdkm4g5f5 1n \
-88px952ea0jh9bip8isj7tmc0athrhrd8eham8 ygqmsn7yxv4vre8b1z9y4wv3uqshjt8b04o9ki5 1w -6xhckxshyd6eatrwyce480pkgrzjxyxzy3nyx831r \
egsygguwfzqhrxz1j1x2bu8m28kuh7dpi9ymolu3k 25 -1cxzs33lr0p0ptqeccntasph062x9tx8f4ksrfi899 2t9mp7a0b3y5gfltapdfgavoafo1xcfnyjxqes8uow 1x \
-2cgfnaemg44fr29y3wz4s5c5oxut6ny5h1yl8sqc3nwljmnsno 2zsw7x0222d2qx52w612p1idmrsv27jpyq5juq1n335r5q670v 26 \
jp76o0c5apbhe55zhvf5z0kky182k7j7izkf25zq3u9kcni80 lk6fzeet7o7qzfez8em50aviycz0fwqsjmpkjlxf0mr158fsz 27 \
-1hql1ub2sk4g3vwv6k03yszqpd2zhh7xax5gf943i1q1pfocd3bw1s9vpb9 3i3eglv2x2w10zpo8vs4uc1gxn6rwic80fuznxsecnr6ciehc3gc7fa44gv 7cj8xj @21,1 4jan8pm7 \
r07cw8zzczy8 @18,1 1ab1m0bmcppjjz7k @14,1 dr035fkb2o5xwgqm3lfythgq0523egpog @x,1 mqaplma9ab6j8rbkzpihg8nigjesepcrcm00sg \
35xc1corchxx4zk1gjjlvu8mtqmk60hmgdfg7mryj 2hi0i1ru4q86bo0g99gf2d7kju8h431busrja0dptc 19no8fo5yc0gesfpd77nl6zqiyn8hvkmusv5fz678ia26nsgj \
32wfazp07s3p4p2pukxe8mbmekoiyat5wk5rpz4k5am8urgphc @f,1 9jsig37npyi2qc5a111t0753f3s5b425dxv64bb5ryk5j68ymgy5lh9n9to1s00 \
29oefniq0oz7nn77strqe2ztej4jv3elq12z7k9pctd760n5zn4ukezqd9te8ja2aad 56a1q13yh1tthqegkhztos4lpc43czssvcbdesk5s07ypc78ampimz5qtm9ga1s7om9kxkw @3jp,4 @2is,2 \
@12f,2 -ai5xn @by,1 3orf4t @s,1 @nm,4 @na,2 1lt1bn @bn,1 2swvkp @4,1 3kzv4l @ho,1 @3jp,4 2kefcd @2iy,3 @1fp,2 4vrf7 5yc1s -b0can evu4g -ycsvx @t5,1 @12f,8 \
8o61fcv0s1eca3gz 490y2xdexpq1p3wg @12f,2 1ywo33 @ik,1 @3t6,8 1h @46e,5 e p 18 2 smkz3 @10x,3 @1og,2 2ncc1j @20o,4 7 1 0 5 2geai3 @e2,2 2vz13 @dn,2 mldm3 \
@6,2 2ojvd @ee,2 der63 @209,2 80z9p @1oa,2 1wtnh @x,2 2nkqj9 @3sx,f @10x,2 gjdgxl @113,6 @6,1 1d @1az,6 @28k,6 19t3oz 0 1 f9kd7o 0 @zx,4 @4gs,h u @ek,6 5 \
0 1 1t2vwn @f8,2 9b1xaj @4gd,6 @fb,3 @f5,7 ktiugp @2n,1 -28bodv 0 wbq7 bwo3k h81nd @3b,1 0 1 0 0 -6zber @c,1 j 9 mg56v nh412b i -n7rac8l kv7ky1s r \
2737wfct6y7p as8lto843tvk 19 7sniddg8vasv038l9u6il70dv72njmc4f qxeskhvw2d9drw06evb679rgtqma512rcw j yfyewzjxnayb 8ht9mlyb1n6o s 72q021vmzo3hszljd \
270w5e4h79mmjyeio 1a -7qy69vs1dbxuxvqw0elflez0psj9k603gakn9d fsa6oo9e5vtvi8yd8ipk3gzsfdhjdozbbhsnpc t 3wt6qoeq3qq3bpndsov1 p8ev3q67p6tcufdgh37v0bk 1b \
zsfmptc3s75p091vqhqnql17p6v4tu3bd9zox6gbq37j 6atpwub69gmh2857snsunt3fhlp3rs75rourenrsz2q8w 1k -99qn643ywr9uf2mww0 oeuo9lj2q5r9md2tkn 1c \
142i7im1sk18qbxm56f0qy4rwcmieztf7jg1bjxsxdcdygb02k641hq3k 1w9qtw6lrdqb5kjxo813n1vatoeg8zy2q45awfojr3nifslfnbx09o197 1l 41820woz4zhig01sd2y9i2arcio5slc \
axpxy1fezo70ewijcmskpqv6p54xjtqjdv 23 -1xnofatyq1m2nb981dr2922xwujpznsa51c 24k1lm9zwxpd2wblrgfk1082avzyius5rp1 1n \
foi2jw5099kbc5leyadi1h0kzpaxtrmn5yz59beh9godaha1gbkalcc853mfmkmzu1lcch4puf4kill3yf7u0elxqlstmo \
uo2gwnxw1dq64tlv30tgy7skab9borke3a7ifqkbm8jf0njd0jtnwqwglrkc79439q55kmmmjh50s5g5rgd4xlusfc9ixv 1w \
-pefv7kb05l22bfq397vd9fzft7nqa9wjzrvmvcpfp7c8njy4vcak4u6dirptdh6x3q48q2delgdlur72sppo1pagd090qo 0 25 \
-tehvpgf55kg2gumxbjsi9mass7j4spwx60hcd6hase03egzd3ihqrtk6cmh8jvyx7q2qidw26qh5gn3srenuh1yufi8 0 1x \
-326nk3soj2bg2579xzya8wfk2x2sq3azado8xa47vecs55y1jcdh72mzwlc2u64ihvs4buomma1wy3cgl4tr1w9diipwpznpe4uyiw \
44tf0xkgrt63e8m29k1kd5gf88i7hem2kiee8gc7st8sw7y2q8mcz0vcz78gjp86o73vas5wxk6m9yuncwjbmzv4hytvf8xjbq7fbb 26 \
3dckyzbsww4hd1dxg6y318t51avi8wvcn7w5abgypav0ytmp5gy2qo28jifiubn71x5w8f6d8x8y82uotp5siatiy0qjbzyypscj5s 0 27 \
-stobpwt4uectnda4jikpdqsbakswxgwkvbpxekf5bo2tsyu1fyzbuaxfii5n6k9guap6ncbiueorunsogadsri6uaexcabut63o9l9jh7itc \
1qxu9w217nvo2ygdj5cc949nftm59e16qok2ajy5xnx2ba80wgy1yws9awpjj3tdej58pwrfdksif29r9k8bxofygbrw9nkeab15vore2k3u1 @1j,1 @1o,1 1wt32dxthgx 25nbkc1mf5z4 @w,1 \
1qftehdrdapvljmkyyo @p,1 y2yul3nvdnvmr4bsx292kpicfvrzguxy3nk @4s,2 @q,1 \
ilcl71sgoo77cy15a1v247xa6mhbaeqcpn5jvjmgypw929dulnwh8sfupfd1udf6sama7ldqb530wc9n7xsvx672a8ub2m8 \
ceg92spebfia6pu6so4p3gd9opimg7u7pj76pd0nefqeonu86pv2x2m2xlpdn3ok0lblwchqsojutwjy2plywzldhwhm9qslz6m9xx \
6h071inwq89frrfykq78vbdiw25y1d7cz0uhs9qn0zhfnmn8n8flzhynx91pah7qyqsraa0qa3tn3k98quff2huy74eq0rkwulqiyezw8w \
58tito63mzn08vd4lg10rcsybgufs63k81o6vnuhszr6xuo2peu5wqcrwq4mlbg47lfq5qaa4qdj96t9soozt1bvczbosyp6ux3hn2a67obi3 \
fpbkmbkrtzy79r9vvd0o176evx82jgl82j6xa6bhob8stji4mvytsikhbu7hbwaon538ibrp7rhjpyevs6wdks4x86ufn83tunwmimppdhb9oxy4g \
cvx20lpvqoej3mnzi3gmbwnxrjrx41qdmjj336zwudvgmhiefccss9wd9ab312bzl2eu4dzr1jd1phlq72kuc0fmf8fmaj1ws4q2863h3ngw63znx6n3 \
uzruz4gvpffe6tm7diyqszwh456ec1ngrqdybwkbptyitl3u5aavouftwiq7p73cjrmmo1opeyiup5a2anfs20ehzufn5sjwn0zgsullt229r014weswulfk @85,6 @1wu,2 -6vd0aj @q,1 2vr1uh \
0 @85,6 @vf,2 -8a3h3 @83,1 jbtkh ntc74 @85,4 0 1 @85,4 41d04z @6c,1 @85,4 @mg,8 fgx47l0o64n0l6cr7 @2hd,3 s3evrl @3ru,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0568Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0568Rows : Rows :=
  SourceModel.build half0568Geometry HalfCapacityData.lines
def half0568 : Input :=
  mkInput 189 1 .bound
    (41432645826385999587174615120785774038860140634412398084357888909901848689 /
      237344100552659434323325985925751261496752550797500000000000000000000000000)
    half0568Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0569Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0569Rows : Rows :=
  SourceModel.build half0569Geometry HalfCapacityData.lines
def half0569 : Input :=
  mkInput 189 2 .bound
    (2057804186862037790379061864816203610904718487843799539981366057482762781871331259 /
      11867204873359307152040401309820113761155914736085033865000000000000000000000000000)
    half0569Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0570Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0570Rows : Rows :=
  SourceModel.build half0570Geometry HalfCapacityData.lines
def half0570 : Input :=
  mkInput 190 0 .bound
    (159199842726549397705337052463226753081646759278083 / 892857141964285699107142843750000000000000000000000)
    half0570Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0571Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0571Rows : Rows :=
  SourceModel.build half0571Geometry HalfCapacityData.lines
def half0571 : Input :=
  mkInput 190 1 .bound
    (23495505588332445195023615547001367850428492318454476705212527290860272967282345447 /
      142406458622718144874422337742076268948651957226015304785000000000000000000000000000)
    half0571Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0572Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0572Rows : Rows :=
  SourceModel.build half0572Geometry HalfCapacityData.lines
def half0572 : Input :=
  mkInput 190 2 .bound
    (7274406700667203506204483582080567128118620013640963276690920655261212500721209491 /
      44502018275097401731147467560594288583032175269568239294375000000000000000000000000)
    half0572Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0573Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0573Rows : Rows :=
  SourceModel.build half0573Geometry HalfCapacityData.lines
def half0573 : Input :=
  mkInput 191 0 .bound
    (1570772769118288158488229455946012529904627 / 7812499960937500046875000000000000000000000)
    half0573Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0574Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0574Rows : Rows :=
  SourceModel.build half0574Geometry HalfCapacityData.lines
def half0574 : Input :=
  mkInput 191 1 .bound
    (1873877394130811512807144249479156667121153242571483357813719799649792463298375070193 /
      11265033214888518475014875996360905302190380679455031513808437500000000000000000000000)
    half0574Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0575Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0575Rows : Rows :=
  SourceModel.build half0575Geometry HalfCapacityData.lines
def half0575 : Input :=
  mkInput 191 2 .bound
    (293236302754664430066122836992059841042797647017551322318107191625789926502083 /
      1802405303567731120176750966557662672191748012662805000000000000000000000000000)
    half0575Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0576Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0576Rows : Rows :=
  SourceModel.build half0576Geometry HalfCapacityData.lines
def half0576 : Input :=
  mkInput 192 0 .bound
    (6473483717676815746565729657002550468464836804933067 / 31249999718750000812499999250000000000000000000000000)
    half0576Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0577Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0577Rows : Rows :=
  SourceModel.build half0577Geometry HalfCapacityData.lines
def half0577 : Input :=
  mkInput 192 1 .bound
    (42851065388738486270921556107115353212115977943312429833140005488639381031081 /
      272264403265726419921360628346663330342390085292032600000000000000000000000000)
    half0577Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0578Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0578Rows : Rows :=
  SourceModel.build half0578Geometry HalfCapacityData.lines
def half0578 : Input :=
  mkInput 192 2 .bound
    (34840356290306310798275283838725312418397567114790428927508345081600242769863 /
      226887002721438683267800523622219441951991737743360500000000000000000000000000)
    half0578Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0579Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0579Rows : Rows :=
  SourceModel.build half0579Geometry HalfCapacityData.lines
def half0579 : Input :=
  mkInput 193 0 .bound
    (1045930398685696826372258480289097922303290684115497 / 5208333291666666765624999937500000000000000000000000)
    half0579Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0580Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0580Rows : Rows :=
  SourceModel.build half0580Geometry HalfCapacityData.lines
def half0580 : Input :=
  mkInput 193 1 .bound
    (21793569628406183250835593848948162710874876001696462849108890464351981181131 /
      135180399119383818177713784667186002295028577333574687500000000000000000000000)
    half0580Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0581Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0581Rows : Rows :=
  SourceModel.build half0581Geometry HalfCapacityData.lines
def half0581 : Input :=
  mkInput 193 2 .bound
    (7229495525348313433617431726512642193680910091332468059328023790242168810551 /
      45060132589193278004418774163941566804793700316570125000000000000000000000000)
    half0581Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0582Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0582Rows : Rows :=
  SourceModel.build half0582Geometry HalfCapacityData.lines
def half0582 : Input :=
  mkInput 194 0 .bound
    (1993955654242258867981948292822663217694093851242833 / 10416666656249999833333333500000000000000000000000000)
    half0582Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0583Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0583Rows : Rows :=
  SourceModel.build half0583Geometry HalfCapacityData.lines
def half0583 : Input :=
  mkInput 194 1 .bound
    (51316907207164661863351689213998614615237926002167246942589835356504561396225786886893 /
      337950993743047596195241636163280138576829250302370432751448125000000000000000000000000)
    half0583Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0568, half0568Geometry⟩,
  ⟨half0569, half0569Geometry⟩,
  ⟨half0570, half0570Geometry⟩,
  ⟨half0571, half0571Geometry⟩,
  ⟨half0572, half0572Geometry⟩,
  ⟨half0573, half0573Geometry⟩,
  ⟨half0574, half0574Geometry⟩,
  ⟨half0575, half0575Geometry⟩,
  ⟨half0576, half0576Geometry⟩,
  ⟨half0577, half0577Geometry⟩,
  ⟨half0578, half0578Geometry⟩,
  ⟨half0579, half0579Geometry⟩,
  ⟨half0580, half0580Geometry⟩,
  ⟨half0581, half0581Geometry⟩,
  ⟨half0582, half0582Geometry⟩,
  ⟨half0583, half0583Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0568_accepted : GramData.Row.Accepts ⟨half0568, half0568Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0568_check : half0568.check = true := half0568_accepted.1
theorem half0568_source_check : SourceModel.check half0568Geometry HalfCapacityData.lines half0568Rows = true := half0568_accepted.2.1
theorem half0568_box_check : SourceModel.checkBox half0568Geometry half0568 = true := half0568_accepted.2.2.1
theorem half0568_geometry_check : SourceModel.checkGeometry half0568Geometry = true := half0568_accepted.2.2.2.1
theorem half0568_role_check : RoleBinding.checkInput PartitionData.boxes half0568 = true := half0568_accepted.2.2.2.2
theorem half0568_source_rows : half0568Rows = SourceModel.build half0568Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0568_source_check

private theorem half0569_accepted : GramData.Row.Accepts ⟨half0569, half0569Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0569_check : half0569.check = true := half0569_accepted.1
theorem half0569_source_check : SourceModel.check half0569Geometry HalfCapacityData.lines half0569Rows = true := half0569_accepted.2.1
theorem half0569_box_check : SourceModel.checkBox half0569Geometry half0569 = true := half0569_accepted.2.2.1
theorem half0569_geometry_check : SourceModel.checkGeometry half0569Geometry = true := half0569_accepted.2.2.2.1
theorem half0569_role_check : RoleBinding.checkInput PartitionData.boxes half0569 = true := half0569_accepted.2.2.2.2
theorem half0569_source_rows : half0569Rows = SourceModel.build half0569Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0569_source_check

private theorem half0570_accepted : GramData.Row.Accepts ⟨half0570, half0570Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0570_check : half0570.check = true := half0570_accepted.1
theorem half0570_source_check : SourceModel.check half0570Geometry HalfCapacityData.lines half0570Rows = true := half0570_accepted.2.1
theorem half0570_box_check : SourceModel.checkBox half0570Geometry half0570 = true := half0570_accepted.2.2.1
theorem half0570_geometry_check : SourceModel.checkGeometry half0570Geometry = true := half0570_accepted.2.2.2.1
theorem half0570_role_check : RoleBinding.checkInput PartitionData.boxes half0570 = true := half0570_accepted.2.2.2.2
theorem half0570_source_rows : half0570Rows = SourceModel.build half0570Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0570_source_check

private theorem half0571_accepted : GramData.Row.Accepts ⟨half0571, half0571Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0571_check : half0571.check = true := half0571_accepted.1
theorem half0571_source_check : SourceModel.check half0571Geometry HalfCapacityData.lines half0571Rows = true := half0571_accepted.2.1
theorem half0571_box_check : SourceModel.checkBox half0571Geometry half0571 = true := half0571_accepted.2.2.1
theorem half0571_geometry_check : SourceModel.checkGeometry half0571Geometry = true := half0571_accepted.2.2.2.1
theorem half0571_role_check : RoleBinding.checkInput PartitionData.boxes half0571 = true := half0571_accepted.2.2.2.2
theorem half0571_source_rows : half0571Rows = SourceModel.build half0571Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0571_source_check

private theorem half0572_accepted : GramData.Row.Accepts ⟨half0572, half0572Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0572_check : half0572.check = true := half0572_accepted.1
theorem half0572_source_check : SourceModel.check half0572Geometry HalfCapacityData.lines half0572Rows = true := half0572_accepted.2.1
theorem half0572_box_check : SourceModel.checkBox half0572Geometry half0572 = true := half0572_accepted.2.2.1
theorem half0572_geometry_check : SourceModel.checkGeometry half0572Geometry = true := half0572_accepted.2.2.2.1
theorem half0572_role_check : RoleBinding.checkInput PartitionData.boxes half0572 = true := half0572_accepted.2.2.2.2
theorem half0572_source_rows : half0572Rows = SourceModel.build half0572Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0572_source_check

private theorem half0573_accepted : GramData.Row.Accepts ⟨half0573, half0573Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0573_check : half0573.check = true := half0573_accepted.1
theorem half0573_source_check : SourceModel.check half0573Geometry HalfCapacityData.lines half0573Rows = true := half0573_accepted.2.1
theorem half0573_box_check : SourceModel.checkBox half0573Geometry half0573 = true := half0573_accepted.2.2.1
theorem half0573_geometry_check : SourceModel.checkGeometry half0573Geometry = true := half0573_accepted.2.2.2.1
theorem half0573_role_check : RoleBinding.checkInput PartitionData.boxes half0573 = true := half0573_accepted.2.2.2.2
theorem half0573_source_rows : half0573Rows = SourceModel.build half0573Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0573_source_check

private theorem half0574_accepted : GramData.Row.Accepts ⟨half0574, half0574Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0574_check : half0574.check = true := half0574_accepted.1
theorem half0574_source_check : SourceModel.check half0574Geometry HalfCapacityData.lines half0574Rows = true := half0574_accepted.2.1
theorem half0574_box_check : SourceModel.checkBox half0574Geometry half0574 = true := half0574_accepted.2.2.1
theorem half0574_geometry_check : SourceModel.checkGeometry half0574Geometry = true := half0574_accepted.2.2.2.1
theorem half0574_role_check : RoleBinding.checkInput PartitionData.boxes half0574 = true := half0574_accepted.2.2.2.2
theorem half0574_source_rows : half0574Rows = SourceModel.build half0574Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0574_source_check

private theorem half0575_accepted : GramData.Row.Accepts ⟨half0575, half0575Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0575_check : half0575.check = true := half0575_accepted.1
theorem half0575_source_check : SourceModel.check half0575Geometry HalfCapacityData.lines half0575Rows = true := half0575_accepted.2.1
theorem half0575_box_check : SourceModel.checkBox half0575Geometry half0575 = true := half0575_accepted.2.2.1
theorem half0575_geometry_check : SourceModel.checkGeometry half0575Geometry = true := half0575_accepted.2.2.2.1
theorem half0575_role_check : RoleBinding.checkInput PartitionData.boxes half0575 = true := half0575_accepted.2.2.2.2
theorem half0575_source_rows : half0575Rows = SourceModel.build half0575Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0575_source_check

private theorem half0576_accepted : GramData.Row.Accepts ⟨half0576, half0576Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0576_check : half0576.check = true := half0576_accepted.1
theorem half0576_source_check : SourceModel.check half0576Geometry HalfCapacityData.lines half0576Rows = true := half0576_accepted.2.1
theorem half0576_box_check : SourceModel.checkBox half0576Geometry half0576 = true := half0576_accepted.2.2.1
theorem half0576_geometry_check : SourceModel.checkGeometry half0576Geometry = true := half0576_accepted.2.2.2.1
theorem half0576_role_check : RoleBinding.checkInput PartitionData.boxes half0576 = true := half0576_accepted.2.2.2.2
theorem half0576_source_rows : half0576Rows = SourceModel.build half0576Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0576_source_check

private theorem half0577_accepted : GramData.Row.Accepts ⟨half0577, half0577Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0577_check : half0577.check = true := half0577_accepted.1
theorem half0577_source_check : SourceModel.check half0577Geometry HalfCapacityData.lines half0577Rows = true := half0577_accepted.2.1
theorem half0577_box_check : SourceModel.checkBox half0577Geometry half0577 = true := half0577_accepted.2.2.1
theorem half0577_geometry_check : SourceModel.checkGeometry half0577Geometry = true := half0577_accepted.2.2.2.1
theorem half0577_role_check : RoleBinding.checkInput PartitionData.boxes half0577 = true := half0577_accepted.2.2.2.2
theorem half0577_source_rows : half0577Rows = SourceModel.build half0577Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0577_source_check

private theorem half0578_accepted : GramData.Row.Accepts ⟨half0578, half0578Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0578_check : half0578.check = true := half0578_accepted.1
theorem half0578_source_check : SourceModel.check half0578Geometry HalfCapacityData.lines half0578Rows = true := half0578_accepted.2.1
theorem half0578_box_check : SourceModel.checkBox half0578Geometry half0578 = true := half0578_accepted.2.2.1
theorem half0578_geometry_check : SourceModel.checkGeometry half0578Geometry = true := half0578_accepted.2.2.2.1
theorem half0578_role_check : RoleBinding.checkInput PartitionData.boxes half0578 = true := half0578_accepted.2.2.2.2
theorem half0578_source_rows : half0578Rows = SourceModel.build half0578Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0578_source_check

private theorem half0579_accepted : GramData.Row.Accepts ⟨half0579, half0579Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0579_check : half0579.check = true := half0579_accepted.1
theorem half0579_source_check : SourceModel.check half0579Geometry HalfCapacityData.lines half0579Rows = true := half0579_accepted.2.1
theorem half0579_box_check : SourceModel.checkBox half0579Geometry half0579 = true := half0579_accepted.2.2.1
theorem half0579_geometry_check : SourceModel.checkGeometry half0579Geometry = true := half0579_accepted.2.2.2.1
theorem half0579_role_check : RoleBinding.checkInput PartitionData.boxes half0579 = true := half0579_accepted.2.2.2.2
theorem half0579_source_rows : half0579Rows = SourceModel.build half0579Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0579_source_check

private theorem half0580_accepted : GramData.Row.Accepts ⟨half0580, half0580Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0580_check : half0580.check = true := half0580_accepted.1
theorem half0580_source_check : SourceModel.check half0580Geometry HalfCapacityData.lines half0580Rows = true := half0580_accepted.2.1
theorem half0580_box_check : SourceModel.checkBox half0580Geometry half0580 = true := half0580_accepted.2.2.1
theorem half0580_geometry_check : SourceModel.checkGeometry half0580Geometry = true := half0580_accepted.2.2.2.1
theorem half0580_role_check : RoleBinding.checkInput PartitionData.boxes half0580 = true := half0580_accepted.2.2.2.2
theorem half0580_source_rows : half0580Rows = SourceModel.build half0580Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0580_source_check

private theorem half0581_accepted : GramData.Row.Accepts ⟨half0581, half0581Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0581_check : half0581.check = true := half0581_accepted.1
theorem half0581_source_check : SourceModel.check half0581Geometry HalfCapacityData.lines half0581Rows = true := half0581_accepted.2.1
theorem half0581_box_check : SourceModel.checkBox half0581Geometry half0581 = true := half0581_accepted.2.2.1
theorem half0581_geometry_check : SourceModel.checkGeometry half0581Geometry = true := half0581_accepted.2.2.2.1
theorem half0581_role_check : RoleBinding.checkInput PartitionData.boxes half0581 = true := half0581_accepted.2.2.2.2
theorem half0581_source_rows : half0581Rows = SourceModel.build half0581Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0581_source_check

private theorem half0582_accepted : GramData.Row.Accepts ⟨half0582, half0582Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0582_check : half0582.check = true := half0582_accepted.1
theorem half0582_source_check : SourceModel.check half0582Geometry HalfCapacityData.lines half0582Rows = true := half0582_accepted.2.1
theorem half0582_box_check : SourceModel.checkBox half0582Geometry half0582 = true := half0582_accepted.2.2.1
theorem half0582_geometry_check : SourceModel.checkGeometry half0582Geometry = true := half0582_accepted.2.2.2.1
theorem half0582_role_check : RoleBinding.checkInput PartitionData.boxes half0582 = true := half0582_accepted.2.2.2.2
theorem half0582_source_rows : half0582Rows = SourceModel.build half0582Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0582_source_check

private theorem half0583_accepted : GramData.Row.Accepts ⟨half0583, half0583Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0583_check : half0583.check = true := half0583_accepted.1
theorem half0583_source_check : SourceModel.check half0583Geometry HalfCapacityData.lines half0583Rows = true := half0583_accepted.2.1
theorem half0583_box_check : SourceModel.checkBox half0583Geometry half0583 = true := half0583_accepted.2.2.1
theorem half0583_geometry_check : SourceModel.checkGeometry half0583Geometry = true := half0583_accepted.2.2.2.1
theorem half0583_role_check : RoleBinding.checkInput PartitionData.boxes half0583 = true := half0583_accepted.2.2.2.2
theorem half0583_source_rows : half0583Rows = SourceModel.build half0583Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0583_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0568_check, half0569_check, half0570_check, half0571_check, half0572_check, half0573_check, half0574_check, half0575_check, half0576_check,
    half0577_check, half0578_check, half0579_check, half0580_check, half0581_check, half0582_check, half0583_check]

end DiskCovering.N19.Hexagon.GramData.Block034
