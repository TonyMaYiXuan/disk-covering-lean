module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block016
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨5982, String.intercalate " " [
  "g 3 5 5v 5k 1h 2s fv m8 e9 b4 e p 2j 0 1 gjdgxs 2 10oq8e1 0 1 2t 0 4 3yg6h 89oqgw 2 1l078t 0 1 1 5yc1s 7 1 0 4 132t1 3b2ozk 1 2gmmaz @o,1 1 bb0bx 0 1 \
2zihv 22f6m8 1 b8xgz @o,1 1 mhv0d @c,1 7 9zq3j 0 4 1b4rgx @9,2 9fbnx 1njchs 1 @1c,2 3 @10,2 1 1 0 @3,6 3 7 gjdgxl 1 5ighmy 5ighn7 1 3 @f,5 2 @c,2 @o,8 \
@3,9 13 1 gjdgxr @r,5 @c,3 5ighn9 @6,4 4 0 1 p @i,2 jzdns m1tyl 1 1ju7xw @6,2 2k @c,3 0 1 b @u,3 @r,2 4 @13,3 @6,2 @16,4 @9,2 @19,4 @3,11 e 1 gjdgxq @9,5 \
89oqgv 1 3 @9,2 4 @6,2 d 0 1 33 @9,2 gjdgqn 0 1 17 0 1 a @f,2 5 0 @49,4 2 @6,3 @13,3 @f,2 @1i,7 @1f,6 @3,p 9d1kgd @6e,1 -26bqsx @6a,1 zrs6x 0 zv88j @6,1 \
8oacz @6,1 3kc3 9awbs -2fy2v @4,1 o 9 zrs6x 16opbp4 i -tr1xuwwz qckyry0w r 1mogi8ab8pgr 9sz4s96eig3k 19 9cdraxvoiwznyb6uzgjqlczxgq3arhfo9 \
ohcznwuapujd6qtj4b4fxs0gsprar45yww j 4tsgvmn9mcdln 1c3c7nzqiwag0 s f25ayee3tu154lbj 5yqykcu3wvc051xc 1a -7dtcfqanxink6ucglqwvhlmj5k0w34kfdpc1cp \
dbrskik70pln8ug6fiugc3m0ho4dubgey02eio t euxbd80qr1w3oop6j9umrx 106u6f34x1znqipe5auvhui4 12 -75iuoic2y8g242na4g0 5eigh6fmte5cpfwr0ebb 1b \
2sy8ldrh5o2ws4mbn0dttdsdpohjcbnilseh75py4c3sx gfh3svzf6crd3gtb5fc77m4sxpqj1dvsa6ooxa8u4xphs 1k -2133k9dteanlv75lr0g0 @6,1 13 \
-1d1g0mc6rn48qk6i2e5jwwkqnge73h6igw0 5hno9l1q7om99nlr9t96mjukkwmzh3vsw8v 1c 1eyjm0gg7hfvhkv9sjqkye38yc93aoume25v58q5anvn3ssx7u1kptgh00 \
1sfmxz265ob63re6366npedcwl7zljepeov9un3o97froqa811jyrhl9lt 1l adg82yzrim90oiwyjf16vd9cxrqpcqeegao 761woih981523ltelt6znfwwvam0bc2iq3kh 23 \
-73xuv47qdrvmvsmx8kt2k5brsl2lj9zr0ef4 0 1d 519sgbfxqa4je5d0gn52zva2zb15ixbauvoaweoj2u3t4hwqmvie0av6ps6yidse1 \
2mqxbjfz2ty0ak8f0vv0j14rfpci1gflr5u2tywwkn18b53l03jn09yjk2bbc8ji0w 1m -il0ev2v6curg4j31mjbx2sp0oep9q46nmqviw0 36pymvvv8oiyw2sfmw1dgh1ussda3ehtpznbnh1 24 \
-127w7haz797dnuqvyulzzapz35h4b2ggv3fny80 0 1n uc1x9ssd302taa0gyvf2xwty2je7hgk5sr69c05nu3n3fqk03ze27q5r6adqvjq6npat3i5i145osbt6odp0pn7vrplehv1phxc \
1s3veeo7br08pk7v2cahd4m8g5m0d348aie3e5xkuwibqru71imj7awo08ygee9sl04pdhq9paiuoniajxkavizb8dm1hp41i4aj 1w \
-1e0zcj83cwmj4ou2jem0210wtvpchx9qep8gockv5xuwaoshqlw0gsbelr08il0yrbyk2ng0dnowb1xcpcp3glehzlwvq0i5nmrk 0 25 \
-1j0tvhlovtl8b0pnj34udca91jtrvju90sc25fna10qi9c5iyg95qxm8ra2tonpxmnyw7c05bdqlf5uoifah2nq90zqx9wetc 0 1x \
-5y5hh4nie62cdxxkkbsr87uifyrul2b7rlxivggu44o19kczkw0crygu30xtrb1mlbe4zl4lw69wailkhj312bum96vuhc3udw9wejj48p9 \
7pey96q4d2ynwc1dhurnm4zfey86fbdsg066jgspgkphdme1yqkyjbkzrglcz5jo9y9eadw6o7poc02vi15zuzy5sye2ox5963nh3jtr3r2 26 \
33wcxisyxmwhxo70puc5cky7ofw1g5iwy3a8pl70826a90w9qmk1istix4k3ah87gk27qugvcgal875spjp3awbtbn0sbnjen8g1nja1n9c \
3uph4ld26jhby60oqxdtt2hpph437now80339qecqacqot70zdah9nshvqaohkru4z4p56y3c3uu601fr0kzxhz2wh71cgkml1tqjrwvjvj 27 \
-2f70w85fa1ak6jnbkqzb5gmpwp8bic07527gni4tqu1xix1f7st3ot5lolxnamlgtbschj1f8kqkmaqnak1nm7klxyuy5d27ses5ejp8dcqz9pmo0 \
4uh2oxcn2g2vippvzxh1mjt11nqbmnotg3x5s3c3we00nti420o5u6fi9d5u4kv4b5mcxibcxmo5ye3811xdxpiij1ntblhgljitmpgg4uzhdsdhz 5c35yn 44ud8g 10sh2zgcwtdr \
137wj50pm1se8 @18,1 dmyt0lieyy9p5rxbs3k0 @11,1 4pq3flzu81n243j70bfpd98bedqupeo1iuygw @u,1 2u5i9ox938z68jjg06ksufcqng2xblbwnp6vmoq8 @q,1 \
ymngx2mphbntvybs44h2notemz9r8pekzhnaa65a91t35tvvq0d8sido40k35do2909070kqyjlh704ekkampu2l8nzb44bmf9j4 @g,1 \
296csbi0bqit5fokcaslaaetmsbc8u1dky9t6p84jids2ote3uwoc9s52vz62lllaffk9l50khaele08q1kq5arfq09bxwargejfa8ph5juu328 \
2ae29rqyw5lcvu583yt1rncphs7fhp6pwlunq9kpuam0b8xjwyber91bmf7r85up19nk3tnd3vpet8nishwrkx1qqzs8uh58u67vzq0rmamr7iedhj \
6i6opaopmfx56ub27f8dgo2p1mezb6qgpwe0ml26g28azmudk7abyq6318edqd6kdys9ury96wjrp4bzm8y5q5i2egitym3f9okypbxmpxtkl07gelq0w0 \
3touwdclxyelpftn5jlmvacs34xszrp215fk5e8yy139vxkn2kdqj5p1xickc0wveo6dhd90pev88j813sg2xbpubr0kky24mtp49y1j6s2fkxcsmelpmphv \
97e5ybufe2snor6irkoyf3h4yeq37tst8b4y5zm4vs8i5ta8uukb7mmeweb31zzuch52qtk9plpp6ofi1etclsnwypmszlcbm7f2y23988voqf76y6d73t4zal8g 3 5 0 1 -3r09x 2z60w -e1yhv \
tro8w -1ncci3 @a4,1 -2gzzl5 @2v,1 fv m8 0 1 -g80e8f @6,1 -1muk8r @39,1 -lhsgr @12,1 a0g0z1 @6,1 9 p ycp uv4 0 1 6zkp dpts 5n29 3fgg h2wp 16v7k -7fo65t \
@i,1 -1y2xdz @u,1 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 2y07khqcmwh0xfzmr \
1ni1b3qzci23gv75s 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg dhljdb @g,1 @c7,4 5v 5k 3 5 1h 2s @8,2 @c,2 e p 15 2 68aqwt @bt,2 @b5,2 3 @bb,3 gh84jf 0 1 k4u3f 0 \
7 @c,2 4 4ugvd @1y,1 1 7cb7h 0 1 9rqgd @o,2 u7qcd 0 1 1lrvh9 0 1 1lrwl5 0 7 kqntf 0 4 2c433z 0 1 16219z @de,2 k4u0n @dq,2 @ce,b 9 1 gjdgxp @9,4 5 0 1 \
b663hl 0 1 5d7dfn 0 1 6 @8e,5 @r,5 11 @c8,3 @c,3 7 0 1 1u5hvn 1u5hvr @c8,5 @bb,a v 1oc240 @98,2 d6pcpp @92,4 deppnd @25,1 -ez8xl @2y,1 zzqn 7fx28 ogy0t \
@2e,1 lxgv5 @8,1 21ixt @4,1 -qhuyr @8b,3 4zyp7 1yuq3f i -wd3tsen 1xz8fthc r 9j3mfk3n4ayb egsl7kgc1iio 19 5ftwomuoc9gp3q3zehb9hlgd4irj5c2yr \
60qczjghpvhp07kxgwe8fs9v2zsz2fr01s j 2362391hr31d 11e7u2vg6aww s 49l92psuliz5c1pmv 12nhy9veh6t1dfxfk 1a -10f6mcbfsovura4bzkn1mbdzzlz74kya81o929 \
1dmvrfbfazvpwmchmfiisrkv2fzqznrio7ylfk t ck1qdfxx6kfwdwc8zo6r4r c0l3biiazyavxu2guq0q6u8 12 -1k8u4mjfl0rvb2kcr28 4udmvoyt7mq58sgek63 1b \
8epiauiwjudj5biy5ar9ybizy0fp9mgmxhwmgzpz9snkx f02kbchiglaibvl5xhg73cprg0u1so9fravcwj47wyzds 1k -23bmt7ac3nj5tbv6vi8 @6,1 13 \
-5acjqumygs08fe8ogp9n0r15juu9zxv7cw 5w17l4r39slgxtrseczfey4flxz7ikmx8ar 1c 27ehaw5rg7ged6eenvxxcwdmal20yyhfqoduujyp7jo827zuygq7ou44 \
5vrvlop6a7c8fmxerqm7pem36cwmncrpxhqcfw31n4yxtgtyxxowdnbv 1l 588f6d7i8hgddfw2gyxus2vvo58hess8w nk4ucj0d36dvrb35lfxpnshqfrwu2ajox7 23 \
-3l7xxflg2or6qsvcqyx3rmqnb46g9ko0qv4 @9,1 1d -8tgfppk80u9phxcsb0dgu4ngy7iyay156a6kc3iptk1hlfg4jf1a9mccvvpg9ox329 \
1m4owuw39xxibdj56jcmk7z3tp1pjw9urxv9ojieluqlzoht6ilgj925ewdlyma1pr4 1m -1jnzr2l4k5kwsjh8xgikhmmvst6c68r1ws0aar9c 698ac4zxtkmrf8ncus7whk30mez38xhfjsys2zxd \
24 -cdkww5txv0qq7wf0jspymx2qdiq7fzwf84zaccg 0 1n wotj31wrbc2w90yo4k81p14mzh8ubqa0otpcircfhgxr64dvegwpt2k740rn76lpkn9zzgch31t679fy43q04l6i6uae2fa0hs \
2t3ec6x5qizi5yt7nxk2ymno68zb14doz4lgmwss98q5dvorco0ug4x1180fmcremlq2a2xlrva6eu9xuemfevcmgrdn4flwf09 1w \
-5lh0dmelcnrd0tr2yd0yqxje4c2nul2j2jed4lr17cdnxt4fpsguem2x0c7npiosz7lbszwpvzagdxbdcuvnprhnvrfw9odjuv4 \
8fa70krh7kyihwfmzso8vvz0iqxx3d52xdsdwqecrq6g5n2a202jcer33o1av2a7vt66u8stbluj8ittj7va8m1vea4xdatp90r 25 \
-43dcw803q2pimblbx4zq1hbusvtch7niqwhpur6lpcx00ab9izx90mi6potucnz11ytmm37koyj9h2ma87p8r2l46s7odl34 0 1x \
-hn5g94vz1f7mzn53d3v68l3ibu68ae1zk997259dmdqivmudqry2dyw2exwqtumzqwttlpjckgx1fdyprj9djtrai3s77gfpa0afu0gy0h \
lm60fynxjmjin5xnhehnnuatic9qew2kl6l9za0w2jazub25os2yyyf8k4i0y5ey08oj83ovtu4dzmn5664x17oouw57f4arg4z4nysy8u 26 \
8z0fw76lco86hbxx61rlmwf8zvn76262umzsimevxvlga891ppiged7rcnl14m5lolbxei79sb1o4g9vvtcg4y4i3oj1u0ao9s0p6uzke8 \
at307zbyrt9rbkytqp8ttx5er64v7g1aalamzn0g19nhx5j2ue1hhh7ma290h2ph04c9m1ufwx26ztbkl32gilucfg2lpk5dq2hkbzeh4f 27 \
-b0l2cdzdffmg3ze19dglpsw9m1b4ijjkizcrx5y939enl1etqkkg1pthn7k6npmmss4b8ynuojabjntm6ky3ssu6wtnlav5bj9xv4szgdf8uhne2o \
k3r62q6l6zsso8b16vcvsbset2lt7wyb5jpv1blfv9k24vpdco442pbligygr2gs8jsfuktzt8w7t8lbvjgtll1l8wb6v4p8p2nozzqgytdgctix7 @1y,1 @hg,1 l18wo46ujn g9w5v0idjpc \
@18,1 16f0sbtkku6oipa63vgg @y,1 pcxujdjc0iagpcl9as53g4ksq1wsgyn6oe8 @u,1 2penclhkr8w5lykqatk19lfsxg71pajtujpi3zb40 @n,1 \
329yogpxqn7fpc0zxfdtqqb0hfs5cn7cqd3vo42i0gqe7fmemsjuroqicmqpgdtevnod6mn524radzvw4o2emt416cvii0lk229s \
3lp02nrzl9r93uzlwwexxz1sx21mehcffj3jnvo5cf7tz1ucy4ohttqjfcr05owho1g37cm5az0qbxruv10ti7a455cv8ipskoturzstph \
3k0enguhdgfakb9dtpljffql3ia7ggzkdg21nztnpntxgzzoqmoo8e16z5gbgb955hckwjeqadys2mfh7w6auq25sd116yoangfhnmv0k3ip6o @f,1 \
1iqprzgfvythbhhgdefs6ijvdps7xfg9bhx0hcfbkqd72a6jngryfflnzhv552gjblk43r4qu0r4dtgv5gkmldwf9vatk6pq9q1wuwkz69ijkm0pb35s00 \
4soinqvrkm8qhhgqyssa90hphavlfzplupgbpiz530pqxczbqd5ly1n6940n2yqt436j0smh2q1xjau5pg8ipc8uibgru2sofus1gr3cqs9mhykx5753s7zx5 \
bgemdte2emrbf7pwxr5yug1z30jq90pkgzkyi2olfjn5g36bnkp5whivu1co4j7eeo4i6nl67hy7fstoxurljlk6qmb0kwwwe4be3f945bezye0hts35v17gdjeo0 5v 5k 0 1 -5spl0j @2r,1 \
-1kbdt 5yc1s 1dixn1 @2t,1 -pmpon 0 e9 b4 0 1 -98502r @8,1 -gqfnh @3d,1 l7dhv @i3,1 5dzdw5 @i,1 @89,2 9 p 0 1 @89,2 @8d,2 @8b,e bni2awy12f5vfv9zf \
89i6jiqwqiahcbzsw @8b,4 @81,4 97 b4 e9 0 j 1e 5v 5k 47 2s b p 2c 2 3k1ny7 @8b,4 2 1ec7vv @6,1 4 31ppn @82,2 @7b,3 cw2z ntc74 6 @8e,3 5nr0b @l,2 tno29 0 1 \
29bd1 0 1 33zwj @kg,2 1ggez @l4,2 58ub bwo3k b 1ajh7r @9,2 2brud evu4g 4 @88,d gjdgxn @jp,7 6 0 1 v 0 1 gjdguy 0 1 10 0 1 8 0 @jy,4 @l,3 @j4,e n @9h,2 l \
@gj,c @x,6 3 @1o,5 c 0 1 1d 0 1 caxns3 0 1 48ft09 0 1 21 0 1 f @9t,5 @iv,6 @iy,6 @23,e i @20,f @1x,6 d 0 1 1j 0 1 gjdgmp 0 1 6y 0 1 w 0 1 a @1u,8 @1r,6 \
@n1,n 1chs8b @6e,1 -2deq17 0 -88mhl @9l,1 1k44od @6,1 1695hz 0 2h7rj 117lb4 -1juj7 @6,1 k 9 -wyhyc 3xkqnt i -22eaty8f 2fe4wh0g r 59aqsbju5z ivriibv8u8 j \
bwyfzwzh 1s3ibzqi0 s -23d49m96nyn ycg4zc8qs00 t rgam5p7jx9s8swlewtv 27mr9kkdftntohivwk2k 12 -55rdtj8i9ddjgg00 bw05xvppg2dimecj 1k -3mdqy2lemlck0000 0 13 \
-bsu9j457ezptov5bvlv4wnhup7v13pc dq5enolw40pn33o78m5hd1ppqfpfg57 1l 4t5s6pg272cgc4ig2pqcxpsx8r6juo0 0 23 -cgzsrv5kk9ukm5k19g9sa41za0343y8 \
156g7z1toc24x9b0lpugg35557b4acfl 1d -25or7wj6dq9pxn0v9x4rqnd4ldw919f636l5 i67blqmoavha7p9u2lrhs0odj14h9790bjwi 1m -310v3koxmr153w91pb4jxevge71dbvz6o0 \
zd1llvdyn3uppoutbvnc7tj7u80xktocat 24 -hdpngi53rwcyi9jgjqwkcjz9hp2nbf33lds 3117xmfs1t8vpa7n0fmkyo42966qvj7i1xbf 1n \
-8t3csv7mj4z1su3g67o0j51gxkez9ux21cxe6o00 8jwt334eblbb9wqirowmtt6yd9xu7rk38hpnqzt7z 1w -352i206ui8qes1b89mp48j7a7lppx7g083j9zrsb0 0 25 \
-3clklb7j5f0rphebf8f4mlyxkwotrp7nl2b5mo4fc 0 1x -9koo4mm3v2tx0liqk171w7rp9r6dtk7myfxki2v4gqc51ph5gvd 8v4b6gugnoffzgz3vj10or37apfccjfjv5n8h46ej4v7xky19bx \
26 9o5ekmq6y8kug0lig7065eievm6jhl82haeiz5cmwp370txq80 9o4pabtyjaaaw5fe1o140tjuvbdgqrqs7t2fshnckvhp0mul0d 27 \
-9cq4e6s26bb9c21tejqa362vi3twcvtvxjmz0o3zps1nhwn0hn0o9q6qa0 g5trbd5uoy1d3qe2wm2lfbuhd8eqeovdvgpa1xjqlxnyfqujcpfm3ejg3d @1m,1 @1r,1 bjcnrb9 1t1err4vmg3k \
@18,1 20pf4dgpki6j8jk00 @y,1 ncadxk414ztln5rgwvzvk33p91zc581s 933nsvbc5fqn3umx1avqw0c6rik8mlmi5ry9 35i64uw1fudcnee2eerqy5oiax6qndc1cbpq8 @q,1 \
8cjbt8kodmwirwzcwtfon7pc97oc9a4swmv5rx69s0 @j,1 1szd68zfgo2qr9gwubas56ku0ztj3wvc0hzn8zvvti0xv77g7uiv4 \
38d5go8dc6t2mch7s4ex32dao8vqvqkodhqnlzicisbzoqywo534f2woth 6qga2jm6o9pcjfcg0d3ivco50v3tz68fk4cr4wvr6j27kk9n4yrsej0xt6uwao \
45mpqvzt1k1pgriqzdq3qtd1dju1j1erh0gshebsnrrytqyw5u355a59pa62o7b6fz a8dc5xznvmnaiyiaxv9d89wr8033p762qne7mhwtte2f7vhqw0ajav4c3qoa25cg0tz2tc 97 @b8,3 \
-blxw73 @8l,1 7t35x5 @o,1 -4rlsnj 0 z4w8n @9l,1 @bw,4 -1xkrwf @2x,1 h3f1w3 @c,1 2ill87 0 rdx2d @2x,1 2cjd 3fgg 5n29 0 0 1 @bq,2 hld 7ps 6yi4k7 @g,1 \
-1j46dt @e,1 -csllzb @4,1 -7dr4xqu5l p3stis7qh nzugr2a9s 0 1xuwxd8ifq4rwcj 2vssvn8egrczgjk 5tkqs3pjb6ebp1l ef00e860bssxaps kmglncrvs8ehcx3 \
bj77ikxlv1fxu68 24rus7pcdquxl7y @7,1 r9kc7d @e,1 @ba,4 @bk,4 e p @a,4 v 1e 1w 1 @jp,2 1 ewdwfn @be,5 @9,2 5 r3x5l @az,2 @9,3 5j7g0b @9,1 @bn,4 1gvayb \
@o,2 14la0v @b8,2 ah863 0 1 1sypf1 @9,2 amxhb @x,2 8icap @r,1 7 3gjlst @ck,2 3g0ss7 0 1 fi49f @2w,1 @bq,c 2 1 gjdgxo 1 a58t5 5ighn8 1 58b8tx 0 1 5 @9,2 1 \
@9,2 1 89oqgu 1 @i,3 @7e,h y @r,3 fh4d1 2r88tm 1 dyiqqp @r,2 5 @x,3 44ud8f @13,5 @o,3 @16,j @3,3 v @6,4 @1c,2 5 @1c,2 89oqfh @13,2 3 1dm4et 1 2 @1c,3 \
@i,5 @1i,t @3,3 1diy3u5 @4h,1 -pt1h @6p,1 269riv @50,1 -7fu3d @it,1 7zzg1n @8,1 7kh5yb 0 2bwut @4z,1 o 9 @c,1 1gyywmc i -8nnerf6v 86a9x82o r 4urixxa9vi9 \
1meip4s07y0w 19 7w9jrew1nmelf3egzm6njefof7gjuh 4r8tko8pdmr53x3lmcuprdi7wwersow j adi01rv8en2ld otucut98gdprs s cx0coyddxj5q3p2mr es65v90jt7xvolwxs 1a \
-v786uvsth6tm3907s45lfwax3nuu1ruyos2l 17cdve5spsfkd5rlf14s7p50xdp2qg9tpka9s t 41xip8grtswuzyjmfh11nv8l bb5rlm8kiy7q3elnj5fihpfk 12 -3txj3cy7hteeg6h86148 \
4qyurwcru1hdst9qay35 1b qc887cno43kttdb09ka7wbbx1cqgmb3x92dsyuevnd 22m4ytu6o1myrpr5sxasaay7o9j5s4jwpmvwnm1tki8 1k -12vrqltfjcxkuxez0hzk @6,1 13 \
-dkkln9y9sir9fcha0ejt0cf2u5k95pstrg8w 7z9qw6184pscuqvoif6ovjx0uw915kmuxvc1 1c 5iphg68gpnneocx7654crzmkc18v7hj5npw2ioc5ofbzepu3g30oec \
xoxcfle10u50om3so04wv51gs3lwqx2p3cd4l5mxelayh160y6rexd 1l 2bzkprev8jyx3wur3eu0w5nkuvykgq6eus5c @6,1 23 -2nwg5y5np63cfg7vw3pdswtho3035cluyo00 0 1d \
tly5mhd31gpuat4omgjur93qg37d76gpnvytd8fk0lpbi5cjebkjkmjsm8whafot 101awpbo43mfre0xpltl7bj83ygq3m7cbsdnseg3iltbsp43ztlwwxli1k7bjwmkg 1m \
-44crcrv9mk9iykk1dom59r9172bbv8ipuur4ezy8 nz02fixbcfi4ne6axl92zm4cn3rwff6oiqzmmszv 24 -ciw8ets9ulguruksx32abrt5wvwel8y1q8p56dc00 \
kn523daorpcm057fexatko1qvw90xa2r458ohmyvp 1n 4ztja3rc7m1osl3ue33byhui9itl2ut1911tye7vdzazavfn987erqilxxlduiv35948qhsckau4rmynfs2heaq2zuyxvk \
fhf82e9xgwt6qrut93fvw7280dn43sj5zycs69hbhws1q9a6jib8qt3sluvzzu4ejiwvyoahtugg0p7czz69pygtr9gh91 1w \
-8rc77wwobngkyw62rzp8pfk8ryt3f6vh3vl1qu4vll2kmtbilgs5l4dfsyjh88yslsp4rbfp7xs7rw5nlhq1qvpled0rgg 0 25 \
-1zo6qrk92dsrsyrtlyzerdbx5qkdyxs6241s9nf560y7ccmojcbuop1rijrt34ssq5c5ja4uxkdmp6imx7opcq99dz4 0 1x \
-18q3nnxcdt6ebrloef1mq1e2re5c686hbd93m61q5itmf2qyud7h7ug94bgzyn16tg31csqux4vdludwsg37i28c7p85xdr00f4x8o \
1lb0xyodudqwjls68bmoskiiw2jt5z79shzbfzsrczydz7jlxig4hn1bhd5hh1vh98qta9p619rfev7lbngdqtco65471ji8r3zxr1 26 \
1313o1u4jbuu3jp9wigygll7zzwty54ug7dl1k7cym10x3hfraob6k6llvt2mk97hr7opkjodk497ro6sxznoppsznsrzp3m4p45xc 0 27 \
-aps0ngm6tc1woqi8s3mv6lcfr7s58kq0m6uzs9nlaht8cyzfolzmfybzxnem5mo5akeq1xil94uiehfntji2jf5it0f1b92afxw0brpqt2io \
h80lsvvjzltxahq16209bvd9upr4ktkllqqnbvmicm57j2nim2ubffwz82c1eb6d3dck5uj0tyra47oew9u04bm193lhr4fubwmcsii6b2b7 d8qq5l @23,1 4gw3r59kymmn oc1sgzo3b6dc @18,1 \
7x5nbv1om642nuhepssg @11,1 1bqk8sfyrvi44l4niqpj0efstssi2t3o2z0n4 @r,1 3nyxl68nywzchsq4toyhd9pl18fc4o4xttdvawru9s @q,1 \
289z6fn6tuh1zmmunbjek9b3080xrmcx7i4c2cpnmzt27sk1n0oohe1p7j56us22ij0h11qx99ief6bbo72ng36vm9ubksg @j,1 \
39n1cyqhcdjho4iz4w1akn2mhuaemmsxhlw9cw8vtwstq0icgobvilxzfzy4gstkczz10qds0e6gq5m2i9h7xlndvi8x831r1q23naqp6o @f,1 \
17je27a2x78l984bodun43vnpqmcg868api6yd0zchp1srriun4lpmqsgnnmv7pmttt130gbctbxe5nfdyt3fp4g97h7fzqhcwg2l8dfcw7dfp2io \
8sihi77oqt24vh3nkmvidrb058tq4g6plnfyvicsok7ro43q887zs623gj3cn6b0u8hcxjx1nsmy0yv9dvdvsm4ah6nsqa3wdw5qv83ryrctpppmkrt \
lt3kza4mvypd0c220q4ai7j8a1f42x3txpgyhlz1dkplunida136b0xpkg49sv0wfajjh6po1vljq9msucw3nzc63pk7wvdcr2psh94n0i6ls1ft63sgvls @ak,6 -h3f1w3 @2v,1 -3585xt @4,1 \
-49urh1 0 @ak,6 -7t35x5 @c,1 8xri1 @12,1 -517ff @e,1 @ak,a 3qruyh @ak,5 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw \
ol0jzmgefg3lg6x 16h844hkkwy5qnwg lpvzob2pe1z0gq1 gzoug7115z9hv5s 8yteys382copkef ws0qnhxv8lgsll8 oen4kj @ak,5 e9 b4 97 0 e p @8,2 @c,2 v 1e 1a 0 2v2gr \
1uz9k 1 sy0oc7t9 @9q,2 a4dn8vlb @9z,2 8wnyv5 @6,2 555y2ml @15z,2 2elzxbf @6,2 8rz7d9 @c,2 42hcyd @9,2 igt5u9 @9,2 1os0mqmx @16t,2 3e10sf @ae,2 c9p3oci9 \
@9,2 3xnb4h @9,2 1pluab @23,1 1 80u6gj @c,2 21ls0b @o,2 1gsfbv5 @u,2 cn4f2h @9,2 2o88mt @f,2 1jh1l4l @9,2 4bl51h 0 1 1hc65e8x @c,2 iovvepp @9,2 j6ki5rv \
@10,2 2ia9u14d 0 1 14uvoeox @c,2 4jfilud3 @9,2 etag4v 0 1 5pmzt5 @ck,2 29fxat tro8w 1 jl95qv @c,2 28ryr6n 0 1 8sjt13 @u,2 6n5lzcg3 0 1 sw4egq3 @c,2 \
dnkkjct @l,2 nmkywjh @20,2 1vpht12z @9,2 1vphan9r 0 1 8wnysd 0 1 1p0idv @c,2 sg0xv 9awbs 1 9j8l9 @20,2 1p74kj @x,2 3w3y1n @l,2 2214ov @6,1 1skq9mz1t @5,1 \
5103d75 ntc74 3ii915l7 @4,1 -2cdy68t ilsnk 9del3ytp @a,1 e2uztagr @6,1 advai7r @4,1 q 9 @c,1 3owviw09k i -d6qxrpgwsb kien4xth34 r 18c9zrc13m2ozf \
7mrmxhjlmw78cg 10 -c5erlbzcezmj uj2jpy6ejksxds 19 2670vp6qjadr1kxg5dqk1vcoj169j3xp6zz9mj3oytxxth7 ic72q2mep58zi2wykm5aqgbkewxs7pd4nbzt42wojrhvugw j \
3lq9owgu7e525via1 62hbxpkcdc55mo0y9k s kbwieumc3uogvn8l56ikz g9co31t3pl2403e94x70g 11 115lf7e7prrzumc54f5fl 9171dp0627p681vx2qfw8w 1a \
-73dpv6am96dsrpyzeg0cbiqc293soy8uccj3g69elgq91wrn1ojjfm1 5fc96w6w3f8ng69jdsij2wv8wio1dadcte0azu9au18mndidicj0p0g t 6u6qgr6t1dcss2p14ruooth1a1rfip \
b62kijw6xxhoqqh71lo5c5f9nf3tds 12 -1g9l59ioam4o949oza99qruqqskm8tg9 v0v4zj9fa914q9jrkg72tr2et1ylm9s 1b \
jjmqu9z5fug7iwcfmumahhzmp9q4w1394nyyv9950q2hm0d4xod2jb2ipgug151 15xhpfty1zwq62u575rgf7998gwxbevubs4sr7t2987uer9b9c11thr6b5bl9i6k 1k \
-4djsnpprzk4qaafe0xsj83qg8g 1awbaq1g0zw3nh2nfgup895o2up 13 -1fm0n6uuvlilknz1pbdamcfxdzs7omjkikkk9y0q1fiu21 2s5jta8y0ndrtsapc9fe3akz9g0uygrdawj7x0ny0fukf8 \
1c kbci9hll45uuppgxsgf4vxwmzofmosjufzsfubwzj2h6nlkzigj8tw8xm4scqe9nkememie5pgs43k \
o2bkt30v4ek7q4y0jtbm56gnyk8vc5o179xij03ywy6h5oojsngxsgp0bthekt9qhzbyqfj39bl7t7 1l 359s3i626cafwtgdhez3alra4pftz9bm1elrczz06f75s \
p1dybk8i5ufyg2oc2cuitn8td07qm6ubq4sz95zi3yn3t 23 -jlzeehk1pv622aguhwl6hvf54mkrrw4gtmfl92eyrb1mo 0 1d \
kxnuycdkb4v9cdp1rq7jxbjhrwuo5fmpu9zgzo5p17l3as9h3dk75g6i4pi0dlko8cr58cf8cqjm3p57wzbvj7sh1z89v \
oqkt3pz8oji06ia3v58hmvdggpj2286fykqz1pj18k0598ivmi19vz2nqv3w7erahtkmyuehklb4hcgwwyk9g552myybk 1m",
  "-92o3xpeefs1su61bgqvbboz8u80lx1lfza19zcx81otf1awo18wkxzdmqb 11wo0ktgpviouikon3qa7c0gcifuqzmp66hzs6ik2k049ykiu4pgiokmxis 24 \
-fxh2aenfsh7egw8t2ctxy7mf16a0mc50a4c85if6careck6ld2o0nugp7tl 1abxcpg0fmiudapa48k4gyojzajdkzjqrjxzqfyoj4g586930tr46u180yy8 1n \
qavdy7dm87j2lwwf93nryzb8robea91n2tq1jpuudsb0scdtk4hri8ufijxq3kul1u49tcb9dla95ez6zms768niua1uzjp1uhisqrmxtqg8m1a2iag57igy6dmc9up9ird4wwqjkk31j4 \
3jc03nnsu5ldgckcrspnxm8zsj4igdi3mp0pzej6afqexb5wqaou2681k945b52s9c74iirukksyvwj4cfp11qh2fdwqg3f9n75z44znsm840fdhxd37zuh2k5oonhz7xk8rarlwmy2cjc5 1w \
-1lc3t0q8blmkbdrk92uojagya5fu7cytfe136sbgh537afw11ygz71x9lt7d50ckrpzgcduvs4z4tbbd4basmb0lsb8635psl21l4fy9mynvymjdm368lhhcfpa6shdz769j9i6rgr1xaf4 0 25 \
-ziyg6wj8r3i7lnzwog1m4gmmjjomt1gskwezm3638y2q9jdxn1jm0z2oagph3omq5x43kg5tcl3ikl6arqmk13xma7lmul4y6ae20gfluior08z1onnb2v50sehny0oe34grrxmzppduo 0 1x \
-7jjmduvwrq4q2azaheqthqu4egroawvryrqxmzppn4rwc7ljdkxgnixqz7ttvk6vcbrkpnuwqe1ecj18ikpui0ct1ysqtgnhxt8ewv2w9fu4k8flyld13yzn6jb9hxn8lz4md6lqlex034oplenfg \
8f67b4qrrytqd2zt5bsxa7mjy9ev46odbpxf28pni3b0plqkx21e7dzkup0srh7sjxbtljvfltflsq9mtnis25ejr2a6b72oiuvrcdnhdsj5e6e409uqs8p8l3l8w3wo9jo4krsmo57a1doe76pz1 26 \
7cxjt0yttihz0pn1j78lv12e487k7msd5ilid6x59uyfe9q6jyldecbvld5acw55b4lt7cwqkpijaz2y1xjq97jex3leqjsfb9kximsvsd9eiib0kc8q8kr7pipsvx40engi66gsw12mq3iu3c4wx \
6qjd1pe7tknsagsnbgn50ywfylxhoy53gkqqg6yx79ueyvsgqg145wsgok0n0dru1jgnofwchgchfs7pgitf8x4fsumjg5nqthi7h3pzi8fbijihlthe86yl9ogzwvxc7mxp9f1axprf8axwyjrz8 27 \
-3ybih0ncye6e4f3yekhcry64hymoqaxfgym7db8zt9i059j3ukcdheigd7uhbe7dd5wi26kfiqmklnjwswhq1orpdymo1n9qi9wbzynb6mnw798dafcf8eti9l4d49czds56dacujgmi1fjp5no7d0e0i\
ex \
5qssp2xi1zhzrwfuxl79wcotay2uf3ghogj9rgyhdi1ipbl30upr03mzglnhneupsciphuctt57kz3secmshwjlw6rp8rcpon9wxnlmfm1obexkggntlnn8sq4s74llmsql3p708luf37l9wr7e75qfx8p\
k gm3xv017 @4b,1 7v5gwqso3glnpmsb of98krcbmv1ji8 @18,1 1xp833g1qrqyogss2brkvhh4w @11,1 29ubpd1eewh03rpaj0x6d6wq0p0vxrxerjxmklwoo0e8 \
2w8u1l90z5oebx2vrj9a2618yeplk7zf7zvhehx1710bre2fsuy0fdkr26n 829ph0h4fnyupwyd0t2mii7ynwku67qikvrmytvz72ld41hum2iu18ha8 @q,1 \
ai3gejn6fa9xhsi7pjbye322bmcxmdlldqy0b7ppit0p6nh35hfsed5jj6pk8hx2374egyvdg47xxn1msp2ydrf184bd4zkrkisrrq4fgcy61pxvuvk25eupt1gperhsosnozfdyhuups \
1omu9fcjye5y2m75tv5s98q3znhdf8j9v56om1qqatglqpy46m0a1h746505r3fyidv5x3z34d34cy1xd4pct8a3y7nmv1expddjv9xhvk3tvmvmegdck1qnbf48z7zc1wqfbcrbqffut2qh8mxzt \
1asotjfks4qpawx7cduyr7p3mif36iffsq1xyrjptlpznqki6k69ahn9mamato05ixotwx376jb7b5h561sizalfvkb0ba9l5eolwdvphzdgaa70nluy6xduc2slaoxb2tl6x13a4kd3ew72cjif4 \
pull4v6r8xqyzjzd75eqjl3nv9csvxk7k2epxmb66r6u5y4vlu7vigdfkpfpfcu81kc6qalq55g4dz1skuk8kg8iugnlf37kwqm7g7ay97jfd7222z77gell9liw2p7clbmyndj2qavwg5qlef9w7sznl\
7 \
1xmyhcf2tvl4ulbn0r7k4ob419ppkdnbkiv41bm5gobgfj7re0a3nvq0qrm7c2uq3z4mrdlksy3a02apau0xqgtjcg9eq2zxrsyji8s75qepkgbyc6kbq9odnazu64ip6yt5vv2o7hsthb3vatohxyqhdk\
w \
3b5w5x1ntqtmkybqstac1oncjedvo75wkmzw7x7arco972mnlty7d5r7emhe2bg7q238o6mmdxqfpnqz4ptqttxa53p9ldjq40b5dref0oema4u6lzdipcakvuk58chqv98vx7ubdk10uc1tb0fga3b13m\
9l5cl8b \
ak0dbyxyghputol0378a20bv95bdf20ygrj5jd88rqmdibxgxzikxiqo4fa3ai4nkd9beztjbzh1uiehuhigcayjxi3n1sibonqnc87268nwa5ngzv7p16c0r7lm9ndnfwu7ine9xp4kn0t63h4womg7iy\
xu1ocu8 @uo,4 -g80e8h @2x,1 -bxz6x9 0 2kmf7 tro8w -5yzlgn @6,1 47 2s 0 1 -4zkkcx @37,1 -2iokbx 0 7hxpdb @a,1 kqtij @6,1 @uu,2 2cjd 0 0 1 @8u,2 @8y,2 \
@8w,e 1nx0w9zvlz6o99x 1p631mawiliy6ps @8w,4 @8m,4 kx m8 @4,2 h 14 @4,2 57 4g b p 1p 2 1e7gp9 @v0,5 2gm7t @128,3 0 2 5lk9eh 0 @c,3 @1fs,4 42335 @5w,2 \
cckmx 0 1 68et @78,2 i79p 0 1 2qc21 @6w,2 dno5n @u,1 b 29sca3 0 1 29sa31 0 @ja,c c @g4,7 @gj,2 @gs,3 89oqcd @gm,2 21 @6,2 3 @gv,3 @i,3 @jj,a 16 @w0,6 \
@sl,6 1 3b2ozj 1 h @f,2 1d7bkr 0 1 318fgn @9,2 i @9,2 6 0 @sc,7 @hs,e m @15n,6 @r,3 8 0 1 3a 0 1 gjdgtg 0 @vx,4 @xc,6 @13,b 4fpjcn @42,1 -wq4qt 0 -1if917 \
@7o,1 2tn3f @68,1 p6pwb @8,1 kxl41 0 -1vmlb @4t,1 k 9 @c,1 3cqxtd i -1pv93w49 8a56ltvk r 58smvcgzglrz 65vtpr0erz0g j cua6zlq7 4mdsis7sw s -1nh6iiin8hvi1 \
55qkbfgytmlmo t 512espej95v588gyybbh akvidtkby3q45i6e7bk0 12 -zxelapokziky4n4 3jy0iucdu7ytfnf9 1k -bqs235mbxfh7tvk 16nc6a44m2nlt7t3 13 \
-5z1co5wu7lbnetx274tne7nrd6zpckpvk tv8z0tqobpejyzjo6jf9hg5i7g9cghz9n 1l 7ttf40rr9z1s6vlrgwzd0fhs4vqn7vl6o 0 23 -blz8diho7s5qutgkg7e7u2ha4r9k2rk00 0 1d \
-a3lvsm2jsek7huwaalc79skmc7bj82yvwgjurl 1kgpz96u9ugk58iq2rrzv6ei0agxm5zd9v7j95d 1m -5pitjnruujg5v0wlaahk5a1ck4ikgtkq3szf9c 0 24 \
-4c16zmis0o7jtouu6bcme2innn13r8c9q89hc0 0 1n -1abzwmm9ea3pzypzaupdsy0j38cg7g79isvu1k79slc 15uaq6qihj04oidkf1emrk6jzrkaa0d9yejelzhzuhrb 1w \
-fuz8xf58y19qwkacx300x1fxid9mehao282exi40fgk 0 25 -gi7dur88jfym0wyqvm74tm6lfab7t77yp48rpfi8i8v 0 1x \
-o6k396qzx5e33tkouov7uryvapbwfti16ddr25958gvve1fyhhjn4 nkmd78a2437pxq4kwtjifha3eaw6paf6jdqndl2n3sfa4oqk5i9ax 26 \
8ayz8zth5gv7ua5mokjtxg4mswecxm2ybfztcv82jalbavm8bf7r4 7uvgeercpd2kn8piyxui55rd4rmq8fh26gkvsj0vp9h3dk8upu33n 27 \
-19u2v22lgbngvze3s0mitdxyqmxqpdpqqfsznu0mliyhigxklhbzv8usea5po 25h6yxbuxb6eiepp3sohb5q2ccw8vktczpku61u98gvuogfdykxw2973pdvwv @1m,1 @1r,1 5m5lii3 \
rqh7pvjuhvk @18,1 nla516mkizthgwzk @14,1 b0xxoffvol0p617kyazan6tas92prlybk0 @x,1 kkxzgi8x4c0qyxi67rj8hk8dq6u6xr2t49wuqdc @q,1 \
pxthzhevfjv51rj80fhg2bah6vfkmuhkabcv6sndft34 @j,1 2xypr0i51blzrzove92311fdw01b6pzbd18y66tuq4kz3zaad02zocg @f,1 \
4z3fd1wicm48e2outn6grj4x0mo28201xjf0xmchjn22j4o7elopd24klhxv2z11c 3iz1ys67ylrw04e4ya1gn0g2k17c27zqvednlyllh2lijao6u0vyqwadg6kn2eepu3uf \
86bhqjwl6s62hj3gt93wdiu2j1ad6r4iz16rc4mvmz3gpe991cn8u1ba0wjm55utr3dt3i0w kx m8 0 1 -hyz8rx @2h,1 37m2n9 @o,1 -8np5v @6y,1 @4,1 @hd,3 0 1 -7rtuwl @a,1 \
8rwmnp @8,1 icdhx @31,1 8ryaz9 @4,1 c5i9 dpts @1cy,4 @4,2 qzd jr4 476ukl @c,1 -iyk9fr 0 -1tui69 @e9,1 -10i6kj4o9kx 2dqj8tkhzlt 25ks2v876kg 0 \
7l4u2dzj9m2sep2j 9uheqzv689icy54w mrei75ylsu8d837l 1d8f1qzbv5bjsqpog bwjcl71xkjq2dz8j 7vl4llhql0eorbb4 p3tpqgc79dak1jw7 ucjc9jy52gb5msa4 ovecun @16,3 57 \
4g @9n,4 @t3,4 @a,2 n 14 27 1 @t3,3 ozomgb @9e,4 4 y928v @9q,2 1qzqvh @tc,5 adwh 9awbs @t3,3 @o,3 3 pjqgb 0 1 1cvi6t 0 1 74nad @9z,2 166701 @10,2 3jjqb \
@id,2 1f0ph ntc74 7 8ze9r @31,1 4 2k2u3f @c,2 2k2wmv @9w,d 3 @95,4 @qo,3 @9k,2 1lv3x1 @9,2 4z64br @6,2 4 @qu,3 @r6,2 @sc,w t @8z,3 @16b,6 o 0 1 gjdgtw 0 \
1 1t 0 1 e @f,5 4 @ab,8 @1pl,q q @2c,4 @cn,3 @tu,2 g0s1vn @9,2 9api5 @2u,2 5 @30,2 @19,7 @u3,v sopbrl @58,1 -c06pz @5p,1 3ztg9 evu4g 1v53it @6,1 1vp3x5 0 \
1htatl 0 8o3x 0 o 9 27wd1 v8s5v i -usmzc1y7 12kmbohs0 r jjsk7sql7uh 2e4b21k2obuo 19 cqiaa8enn6g0cpm6dgxp5fikq3cq9 dgtnnvimttikko2oprg0sjbcyv083k j \
kv383qi2d0q7 ddcio1hxlvpc s 3t9sno7cey70f697 22mpfhb85cba84u8 1a -64vpat0ld60pgdij6643bfsvvi9t08c6ir e069urvce46n4ku32r79oviqctfl37n9q8 t \
3iszfklfmfev67i44izuhws3 kyht5srvh6w5b6zxp1ed41gk 12 -1fqhfjgpj1fukvrsepds0 34n8iiir1wnti6d0jz8f1 1b 4f2sc9s3mxbmmbrufz3gvoe7tj32dgt4vt8ca6xp4b9 \
9tymsszuh6gbhd9ljo5pf4qgz2l4rpzwp2yjwwirekw 1k -11cnaacu9x9qvvfpfif40 @6,1 13 -2c2ias5bseo75fcpag870yp835lcmfkndf85c \
2pnbcz0hiiwiho5q5md6w3kq638gspc6s1vz5 1c 7jc05opuxls4b2r9q01azr2k2nuegj0n9uvld23o24sdgxzvg3fdai0 bgaiazuiatd096q50c0ckyp9988duk9kebzx7he64tt0frtmtxviglt \
1l g9tz48eli25yelvglpse6wx4mfc56sinl2ps @6,1 23 -5t516475a3ve52sga07jqzaxir2n2cwc0txq8 84xy2x1gjkpjh0h6gv3koaq6i9pee40kc5nxf 1d \
7rlfvpw5cw39ghc57mwcbnmtxrkuc6sjonahp1idu7nterb6xv4a7bff4yuedc5d it0k7cz1gec8f9wknzgi51m5cne4wp2n2a6twqgzuj7h8v08xps6k7hztms9pssg 1m \
-77um1v035xfadtb7m1v520v2p089yyc02egnhs00 11ag42fwmh6r8h1t839pz0mtx12l74ul2tpcetemn 24 -54wbw9254ptkebf7qwu8017d1yibvjzedvwvleayo \
dgrtgvqs47fu25njx6idn88sxdxnkr1m0q5hcma6b 1n eialee8izi0rfsglqrogxy2m6knn34dgyav4nodjq5a7v439pujed7nm9dbf93q98q3lgkqx9nnwbxl3crij7ka03i800 \
16wuao76rqntqzdrk4cgmlknqk8e4g4i33jgpdj167iekmysu5fzbaoe001apwaqcd07ha4dshemy757hh3lrzj8iw4lz5 1w \
-qpgdzy6nbij2rhgodp8wfl6b1beu8xw0y13v7jwz1esq8mr0cnok63jvfp89853vow3u0fb9ffnck9yavnqkn6cgz4jr4 0 25 \
-ccusvquxrzd3750hik4feyu4hezknzx55m6vok9darxbgfiwp46fm2l6pzxymwwwlfqzdxkjwr8ubkizwdji3v5k3k 0 1x \
-6336luwdcm16nx4wm3j0e29yfpgs253irbhwhjzizlrtibr3z2z5eqc7epibxekkpi30r4hw24fugocezac1lwrdcf0kssb7pycwo \
7a2vp448rkut1gmsqkokt0a88wts88s68uxa3pvf5q1aplzdnm0x8ip6a22d2kj56r95joi05hbospcdum2qzpc719vzs6jbjauoh 26 \
5ladi8s6u9jpypll8pkdfw3czmqzsh390yteolnn5j4q9wafc2610vxk87fthwnrmnurxkhr267st7iq3pv1ertu2c7wvtq9a6olc 0 27 \
-c2fhahcogoqpcqqfg9nn1xrycdka4eopwyt6nfe9gd58v9xhrf77f7s5s8hl5pdphokean3fsaj0wppc1fdje47c1f8d3k5ko8ot4a6e28zk \
kse0an1c25kis8phn9p24kodft684cij1dqy7kapquup83vkw2f3437rvy4t6u7k3ct6oj5lv43iu5pr9yxsgm00wm02r98wrzglxo5x2bcr 7t71gr @8n,1 1i5gi062fif ecpuc9cg1z4 @18,1 \
cmzuxed7lj89nakhmn7k0 @y,1 2qagdr2hehcq99gjkpadpohz659j08sv8whzwg @r,1 2sxk0a3xqvaayk35jjrtbhgal3i6kdd9r6w0rbg7fk @q,1 \
ah1klyoskacy0mv6t12s3elzalh54v6k5bgstiehfvw7aifymzulrs0rb96qp8sd40yqcri12wxhtyapy29ulb9ebh77r4 @j,1 \
920zclqlxcagh9g3uxt9ogurlv4kza74ub5q79lep4xelh48zhlj4mld5ujmietqeqq1bzve163j4d8re9my0cpv5qo0xc0l8ormo6z9c @f,1 \
1jb5sqxpa0l9z6ury555tjajzlk3a94y41ax7s9o40lorxonzji2v8bsplt9t4qq0qtl4t4t2b2a1fs9imx4rb3kgjzxjr7x8tatumb1eeiy3b6rk \
afbphi4t31aethrf0lt5qanqqlcjzpbayspe0iz1kwb1aovhqkwi9fygfuu6gfsz06j2hqxp5gmuitc7d6wfapvihjqp5vel015nafiyk9kyqg0zrh1 \
qbnghbcvgygyt6x4tkwzm1llojuttn7s60682pe08d1lab2a7uim3itnh0xqf6j0omt0cqlllm2otjsihcabcsxa7e8ww09ykflcnajv6mdwzz1tmjw4qo0 @bh,6 -8rwmnp 0 -2afp3r 0 -4dybbv \
@u0,5 @bh,2 -37m2n9 0 y8ap7 @g,1 16dx05 0 @bh,a 8kofz @bd,1 @bh,1 @g,1 @bh,2 @l4,8 134r0cx0yyrfcxz3 xzdowe22byizqbk @l4,2 2rol07 @e,1 @b7,4 @l6,4 e p \
@8,4 n 14 11 2 3fx2jl @1zn,3 @be,2 4tezh @6,1 2 8t616r @ld,4 1 9is4t @14h,5 1kkd qsi8 1 16i0pt @f,2 7eecr @bb,2 1c735j @6,2 19qi39 0 1 5pti1 @1k,1 7 \
1igwmj @14h,2 2t5wvf 0 1 2t4olv @bb,d 6 2 @9t,2 u7xzu 0 1 fp5ixo @9b,5 @i,5 14 2 0 1 gjdgwr 0 1 s @9n,a 12 @1ww,3 fmnuy5 0 1 wplzh @c,3 @1xe,3 @c,1 \
19dtoaf @1z,1 -2xz2r @2y,1 vkgld @de,1 6tmsh @4,1 29w639 @8,1 1n5mwp 0 -20zf9 0 o 9 vkgld j9zu2c i -1kp7qwkx 1zecq0n4 r 2gdg43tvoyir erd0xai9o3cw 19 \
32vo4yyzzker3eftlkg6ep1pki7yfh 4bsudl6ldqmbf1ohssenc77dwqqbzsw j 6ecsqx7qju8k3 4i2y1a6bvnzzk s 1xspbp3tix2c6o1emf xi8p4w6wrd3b29b0g 1a \
-4g8hh4k0v9gyzbbwo0kgjwz991xmyo82o3l3 9toltknxzv0n4delznzga0x31e07ou18jx8g t 2mwkz3ppcexbnv75u0b6hdbv cmh9z8hjivdw8ar67itvasyo 12 -cn6zmlh2uk5a0sf854w \
kctfplyzd8qb7xvtw17 1b 1zup7j8xmo03z26h7tvdvtnfgpkno9gmsphd9jywv4j 3p9b4jx7hj2prz9nbzj1wqsnv704z845rom92o1ppao 1k -1n23mrb5sl5mdqapskcg \
537cxehqub6kszgyh0ar 13 -19610vakz0r9tony6m3c8j61n1e1e66oddz4 1y58r3ug765a9r54kn5uf9mlfo5g5u6tc0s9 1c \
5i9khh7haf7jf91n9uz589wl9cslmtegz1y8gziemk43y5kmdtecgg 8866myaqgofxlslt66yymtmfvqmme1wm9twr4i6ngosdmkwykheig9 1l slfgat955zfe3nq7r1a07tgy56a4xn5zbwg \
5ufq9bjclifut9fdpxhj9svsb0gchikg02cr 23 -1fas5jwat8ipfcz2griatwg8k20k4banhh4w @9,1 1d 4ezme7ienuflbr2k24z22t09qlfikellkvhm3j6wx55my8jv1j8wuo9uqbf95h6n \
bkrem1j54juyd64fw0qmzw3k69uwdnxidimelepbprliqdvi0m15e1vvydh5anj4 1m -1ogf3gpygkxmbab46tbsew41d8j3gw1wyr4b0f5ls 7yhdbwl95ciwl80qxkrnuta5t9wwbxxwr2j96eo83 \
24 -typm8y0c8r736opb3qhipcq299j87h0trxcic64g 2nhsfyv31s6av2o8z6x7y9rdxrayrzbax0uf24w2p 1n \
564e8lubiunzqztb0se35rq3ihi17xg7xuc2w4j76e1nkpyxbbn9d4qapvckencwgs3kgd5lxp9wwjx57qnhp2lh975ds \
gu4l6i910s9w3uyd076hga2ns091fnxj4fxw2tqofe2gbjqhwoki0zg9trzm1uhf9wbymjqvdn7znxw6y8olah4owhett 1w \
-u29dep9s3gqp3ci0vu1wyk9536qdrnw1xffpjfh618n874o7vkssl211qwr9dhc3rqb47u8lmbn3grwrqx2qkil9b7dog \
1eidrjir32ctobkv30ljgcu7zc0r4azsldbto8h81a67cyn7hq1pi2ycthbyu5jg9tozvvn8m4xnyztokuq1rvfe2pg8hf 25 \
-cdgqn19fcjv2zehz4iz41kk3i40oeer1pe0nw65uplcifi9usaahfenkijs2ughq9onnpri9txmk33qxxhalf63xts 0 1x \
-kr7kphjzmnfudtye41gzbpxlcn60m57q2hx0z9clc9kr43yz9ji1uyqtpemd67vql5ghetg7e8kc1li9nw0d75jera8nwclnbs7ri \
oqa29qfh5s8yqrg5coddgve4mmscb4sj2x3118rv22513wkfhuf8o1gzpn7cd4xw6rov4qwvn8z5kvqawreg8ykjsjjnyg9o54xaj 26 \
ipn6081wmie0cxlewz90i8g2k5htany7b0nq1yplywnjc67c1h0o8mlx5fgm460xtk6rxhlkyjm9l0zh09lw9dgfd3db3vc2n5beo 0 27 \
-3hlqz1qiodymvvdp4yf6jszo972xcm0zszxkxjhkzck6jwto9sivkzu95tze27m2hkbjim8w0ucp0q0s6u7c3ax65q2uujrbitsa272j3czy8 \
5yff4mj90cn8czou82sy2deqnls7agf88ortyn18t05qksrtcp3045u0fs45yp1sry4vpjedv8dnqnv0dkgudhj5uuh4peotbyir43aovtcuj 4thyil @29,1 20xq46dncg77 hpmtwr0blpmo \
@18,1 mzbqrr2f28397tjjwr28 @y,1 hrfi3aijrxtzqst8bjb58kt2ubprpsd9ux34 @r,1 g41ga5swjr55a8np7sk5v3rkoqrzfjilb9jd2fr40 @n,1 \
abd4c6ocgo4sriuqcbszfx01cctblpwl5fmsl7x73183gtre266jhv4ad6hj4qxd7tzdhxa80myu9kljkjz3b67xzgf18g @j,1 \
vz9nef7zy9mejfixyoq64fjltrutih23y5wc2moaq0ytfr5s6z3uehcveawe1venk5jene63pk6vwholqrjm79h82z2eazbhly3oc6m80 @f,1 \
fnns24hbfr74ighqu6tldrews8js68xxq0u67ncst41398u28dn002yjzmtm20q1xeekqtmtm5zecdyu49jduep55dd8j8v7qmfdjsvv5rzujxedc \
4fxt64jkdnclm86t78jv57i4hbz44n27bjr9s76n66hn7ogyv8hnhzrl6v88p3llxhmf21qdtgge6ri5wx65v7uleylsh7n5lcq60nzkyhrqqdymxxrd \
bba4tmj01ndm07vnr1wi8zqfl7ktkv5wtvlfimojcfpdg6i17wsyc3smf18lwn9rutr8syyl6u2mtjpnxvm0lbit0jliq4fnzgkm4alykkjz3f90tdjowf7k @7n,4 @t3,2 -3ykvxx @5e,1 -1bt4r \
@q,1 @4,1 @6,1 57 4g 0 1 -1dxjet @8,1 -2v5bhl @c,1 jnhwz @3d,1 b36dn 0 @7t,2 @81,2 0 1 @7x,2 @8,2 @7z,e 3nt7wzm9a4l30n7 3ec638lt171wdfk @7z,4 @7x,6 @4,2 \
15 @tb,3 @c,2 h 14 3j 2 w0xh evu4g @7q,3 2 7 @1ve,2 b @1p,1 2 18h6fp @jg,4 @t3,4 74w8r @7q,2 1catl @z5,2 2xfg1 @6,2 8mdjh 0 1 ckwwp 0 1 35889 @o,1 b \
8as2d @92,2 15huz9 @10,1 @7w,c 8 1 gjdgxt @c,7 @1ko,6 5 0 1 9 @f,3 vc2sb 1 1o @o,2 7ryzr 0 1 2bxxe5 2d1x9z 1 1z @9,2 p @i,3 19sq85 1 8 @9,2 @id,9 @1l3,w \
@3,o 2 @29j,2 d @l,f @1x,7 @2aj,5 5 0 @1ri,5 @c,2 @1pr,4 @1zk,2 4d @i,2 gjdfog 0 1 ag @f,2 34 @9,2 e @6,2 n @6,3 0 @1oo,4 @u,3 @2bv,3 5 @f,2 4 @1l,5 \
@1x,4 @20n,5 @23,7 gjdgxw 8 @2o,a 89oqgy 1 3 @f,1 1 1 44ud8h 1 3 @9,2 5 0 @2dg,4 i @c,2 3ltg39 0 1 xes9 79dte 1 l @9,2 t @r,2 f 0 1 5 @r,2 7 @9,2 @u,3 \
@13,4 @9,2 @f8,4 @i,2 @1r,7 @1o,3 @5x,y 2x4joj @9t,1 -lfstz 0 -1oj23 4ng5w a5p4r @9q,1 5e7u1 0 8u8pd @9o,1 -10hz5 @6,1 k 9 -2zlvpc 584cc5 i -13gp8v5 \
5t0tphk r 13h7we00tp4h 177l2zrefz0g j 6p6lvm6 2otqiqx7 s -1rm7y063da7j3 4g4rrg7ig1y4g t 4gdlsdzy0z2mz18h4dv 9vhalu0f74vgxiufpnk 12 -ebx5jk8yp5muww \
1brk9zocwd37k5p 1k -e982iv60lonfuo 0 13 -k0qp6vsrf5bfzwcpvoep59wu94ydc0 2u7saey7f8s8tu3n410j0ebp10wp1nt 1l oeo7sjgtr3lg22c8y5r7y89iidiuio 0 23 \
-15xcesylvzx5oc28eqnugablykiwzy8 0 1d -k9ewxlp2btbm9vpwnknvwlu8uvpb50ujbar 30xk5481wt56gco2kksesqrnlp7faj3uvgz1 1m -cwg4r25nbli7nm956ob23gooqgzx2pe2j9c 0 \
24 -992klwngkhtv9lpku7fir1drjnn1i3mi2o0 0 1n -x55ag1mwznzw2utg2t33ngqjhq2i9uouo97uo0 p082osq6zgv8p0c1wonnoxldois1a5bwo0wdinn 1w \
-q35yhhp30gmcbmuj8t68do3yxmemx0wwb7my2v2h 1xgmfgvsreius5gxhashpt9be045vk6t2qqhxjtnw 25 -rmpwzvqail3ae6hdyz7f07sc5icip6zwtdeiglv5 0 1x \
-11aemus5zh5sru3j2aksxl0uhl79czn0dc22k36tqfjo8da58j zcba4mxl51ozd3zad1t08ggvbigiz78u9049bnu78spusamkt 26 \
11c85te8mz52p4nfn2xcdfb3brhqavywlk59pkkjviw09a0mio 0 27 -f68hyetzmmd25zupkcz6gofn0s1cs0v2bss8btyy0bry1wa623jv86af \
q3qa53hcl7h08pqq28zjxlrs5of63x3o6pgkf1zsseu5gx8zkyjmtz8h @1m,1 @23,1 3vfgl8j ha8fli5rzls @18,1 aze03s0rrn15728 @14,1 15ofgwfdbdjati78bxrf5bixb3hkx534 \
@x,1 1aygxgq2d8mz6rrxdwc8wiqmhemd7knv1203k @q,1 i0jyash356hwf5ysdp8e0r7mmg8hyiahjc8rki9s @j,1 59zhcwk2vnfv1gt46dzka4hp50ccy4kvcfkjclb1an0mat6qcxs \
cbresen6y0j1445mb28seva4aoj5vumqf60tn3xwlf08kzp8swb9s5n01 rmhmqfqmf58rrk3e3c44ncmypqzegwj720etdf95gkkazyi92is3gjdj208ao \
5c79mkjlnzcpn5nqertnse5s2b6dlga02efuala9n9hxgjk84k6mnzopmswh379 ce85wc3hjnjysw7tpqtljpn9mrniwhmnyqt7zy1mcov7n36zxj95gz734v9tqkmn5og @n4,4 -h801id @m,1 \
zn7zh @dv,1 -tsw6j @4,2 @1ro,5 -d9azh evu4g acunpr @a,1 kulzf @dg,1 7fnor bwo3k @n4,a db9d7 @df,1 -1terip @d2,1 -oyiyx tro8w -764zwnaz4x jh85z99en5 \
i3zfjw3hj4 0 6pn1mtywzguymkyn 8y50cpgcbhtbttkw k4x4whwqyekvvqvx 18qp1rj9plh2n53wg eb3avh592480gqob @4,1 5x18nc47cwj4qkpp @7,1 6lve9n @16,3 @yl,6 n @188,5 \
1n 2s 11 2 ak9hv1 @md,2 @mp,3 9w76r @f2,2 s2cpb @1e1,2 @e8,3 47447 @n4,5 3481x @c,2 5gv3n @eq,2 gpclz @f5,2 17blb @fz,2 k6367 @x,2 14c30n @2o0,2 1rr4yl 0 \
4 10y11j @9,2 10cfbr @n4,d 5 @2jc,3 89oqgq @2jr,3 @2j6,7 15 @6,3 2js4fl 0 1 dzlchz 0 @nj,a @6,3 ejgwej 0 1 1zwkj1 @i,a opv225 @22,1 1xf7h @2g,1 4aeffb \
@4,1 9i5sl @2n,1 cq4f 3pyj4 16oqwr @6,1 4puf @38,1 o 9 @c,1 1hji8ae i -d0kx9dfd giwqk3fk r owspj1titer 32oofxnyoiv4 19 2xq23s2b9bqq2j0m0u6dasfsqsxzjqlek9 \
1shg24mz6xwacauhje54wqxpl57p7201v5s j 2iq7p8jja9by5b 26revltn2o4nsg s mg7k32p6uwvcrz141 enjhegvevwnd6nhkw 1a -3qkag1wwgo9zvxhs2jvicx4p76rer9yzgcvthecf \
8jcazqt3wx60lhryea64n7yrfdpoozebqmhvvny8 t 4vv0kcq2h95spa6ag2g532d5 147ican70zihbqx167elk2n40 12 -sn5ty7py3r15uhejgu8 291ifp79f4eq9hfsl6ol 1b \
49ttp6qt0qb4ba26lqvrj310h8qzxghtwjta7dfuenufiv 8s8o4izjoxrj0y0erwr5derfwqwlq04jva4veykv3k1huo 1k -2b2znebilif2rjknaujk 6r4jb3ls9d86sgbdrk1r 13",
  "-1f1ptezuo9c66pemz9cpzaw061s8uhi6qraio 1zhet96jxzjeoce6el7ccx27q44x7jsqqd4v5 1c sjzqu168rz95hgbwrwmaml1apfz0ztbk4y35b8iw8u7dy4atbhtcificeo \
11hbqysqtcocod6bo5m3b4wy6lql0uoy7kbmm7yfeby6ub63ldmjwndlr1t 1l 9gw1ox5ce80rorhiwctwde9wfmm5h98rcbgg @6,1 23 -1kjzxsjay9n5m95i9ljmb33lxuuyevr0y3280 0 1d \
1g21v8tjldu4rzwr1hyuvhhxglam2qouk4y556zwej50sslp1domikfdut7gr0p2gax 3t27gb2gtzzixo00ge87ezlpkr18zrttr6ydsj6dirautrdajmxr4fx99tncjju4eej 1m \
-sygj4ae5thok6qapq93soo3x1p2n4v1ek1fijvzeo 4c3vouuowgctipgg184ml20pjpikk6n2qmnsrf7ccn 24 -1k9lcdqrfnzn4vkjawzo8fovjuzk20fcbmgkoi5p1c 0 1n \
6t94g0fvngmp9zg1zfnulz81m2ovsbsyr2idf7ah1zthn8j9r5y9bs18lszmbfafart5uogiwqc27u1wq81mn8k6we81b3xv89gjk0 \
jmqp3nr33aff57qf3611iqkqfkv4gj4yxugzmy1ekkugehgo81kmzpencwlgu1cd1nnqu6czjmw4pne3rg3y6mg0ecsiov5wo9yudv 1w \
-c3zmepcghpochjp7yrp47a68aniyv3mak7m858do8air3sfnmo59xxqb2vtzmt5oals2l9o810f3sdt6d42zjoxq62bi01crsa4c1s 0 25 \
-3pzozwampos02k2svjn5zbi0m2u3w67n6buuw6oq5y55d40u38u59hisvupa5vzykegnmuz5v1qxupm4tkjyh9z7pp5ihg9258g 0 1x \
-235jfcbu848jrv148098bsxqed6yg6g84wnzdpl48uzlnovqo9w13xo5uymwubxgk6mv4krbzqhgb3kp0qd8htf4043a71pa34mtk9g7iq2bkm \
2n7fgle3r5zxgf53eweqmk91ittjtab4ibz2cxpvi480i0vznbp9l0rx72a30wur77zfw3fjsmn3h0yx1eiso3l4o709evmfp0wpf3ra51m6qr 26 \
d68nigcofrgtehi72lxyt7pukf0ap74asy4rc1ur91vswkx2zi2ebbmyz6q975xkjeiqu5w229mj5qmy3yfxdoq7iph83c5ysg8sn9gduq29s \
j1hhpvmcmssahff2za5bpnepd5wrggmi2e7o6qrwf8sweksq9jgbejzft97szdcn1lhkthicxbthszs7hayj7x0xn01vrxac7dqomcnmlx8jr 27 \
-42zwr004qnuxr1ow42vz58ksyx0rss1k05tqchuuszpqq4g39y50vlsg0xo385cql9f2mljk1yplbb7l8l74v5fsc5u5iug4t5l1mn03puodbzyrkpmv4 \
7c4vx959w9ct64yesr1cxk01biwwd2qffftpi8hhi9nkaobqqitlrhina77zbmwz394sdfh8rdjtrkqjdjrns581mgm3upqkw14s3jvha083clvrcusxn qrr457 @25,1 736qlri9ykkv \
1d6yv2ynewdts @18,1 p4k9sewmnso9gzj8b7r4 @11,1 nkkluih9odu44xem895h6w5te7dv2nizu8740 @u,1 wu7iqogrf0o31al6817ep0tbmqz9g2ftr78q7lbjsw @q,1 \
45smg2nlx3s30y1g11i6oy42htk3srcbizyrs5u4brwwtr3oybk7nni5o7bz9ifm8vshv66gadgemsqcp4jjwsb8e0yn730469a0su8 @g,1 \
ttwc4wwcpeqwzfn109wq7y9g6cyffy0pf302fszhoslnnpjpl5enmju6l7ttwvr7fgwpeq2qd1ki42xcjyrq03ggblexwq0g1kbmcnc1vy0hohv5s @f,1 \
k3c02wwg813n299r4acpcn6j5xa9wg1il2qu203xhabjozbkpbjcc8wnae9uyopzhw95hu8qw29x6g5xy6s2ptktyi9udvaxhyud5c6h332gh3btbbfm258g0 \
lpre6fc4cl48i8ehczau3s231tdhevl9h5p6yj6rhq4u0r4oialdd46nla3ngie25cyi7yos46dxcrfgeyfjw8bh7ejjhd8o7b1ewps8f2bynl1zupx2851gazff \
1jqs2ai09lls85oa5adc3p05162ch1u9c2m3sr8dcml4mp1qmu3cm6pghdz0u9obecsoiaatyp8okpqqojz65qjosh8tt1mk20ps7x03vy8debyd09y0wt6h5sz8d8zr4 @7z,6 -acunpr 0 -16ky3n \
@51,1 -nawzd @tx,3 @7z,4 -zn7zh @8,1 2g03f tro8w 16qokr @16k,b 4t59z tro8w @7z,4 -klim782qu89 q2g0wdu1qbt fz6gti8n18g 0 boqe2nb5ma6lcxwv1 \
bz46077cazzp876rk z2767xxguujs2tql3 1nvku100pizyi4zxts 6xem483rgw3so4qij 5zk303lo5hzum3lds 2m1mazbr5xlgkvitj @7,1 blcd33 @18,1 @v3,8 n 14 @8,4 1n 2s 1m 1 \
@16k,3 v4novv 0 @7t,4 @9,2 3 1rcrn9 0 2 3oeeah @8e,4 @c,3 @85,4 zo555 @r,2 1bhj5l 0 1 h4vp1 0 1 3f7qr @ng,2 ch503 @nv,2 1dwb4n @85,2 23abjd 0 4 jvhlj \
@1gm,2 2r6nfj @vf,2 @85,b 4 2 @1es,2 7 0 1 wivev 0 1 fmulhv @h4,5 @2b7,k @3,3 x @13q,4 @178,2 gjdgu7 @13q,2 v @142,2 b @6,2 @17h,n w @l,3 5ijdkp @i,2 \
b0u3ch 0 @2c,4 @21w,h 14bhbxr @3e,1 -74ukp 0 1xbrgb @4i,1 2479kj @6,1 98xqp @6j,1 1emj5x @4,1 -9bph @9q,3 42t57 2j85vm i -16qb6qr35 1h6mvt7y8 r \
28tgqj6nocx f5picjphy4g 19 3bgnlotguxuqq780c03q6e5z5frp5c7029 2vrmpc9hhdewcc8g5ra2lbqirwt6ti4btvk j 85gfqy7d4eyzv 7qa5rbs0jx874 s 4xx1wjie0vaburpv3 \
2vjugkg62pzx9y8sg 1a -6wcodo1oygjc02rhmcqurf6n8m4v4i8ilzjes3f f2ycqa9k8itkyoqoo32uphiguk12y3lr5ueqghs t 39karro0vn5zlq5abn7t2ad3 juu6z0emm8athysini9ja4q4 \
12 -4mplgh10ultl3yom7pn28 8w6a7j2rxbgdsf64wnd9x 1b 3d9pvx3gge7ga4js3b2ulsegfwibvvloxyri9r2v7r8ptzt 5s8a3nsov2i6h1jyconkgwlptjw3asr5glebwgycbwqypgw 1k \
-zo0kha0vymf4bmnj6zgg 2yq3eicxb3tglh21mvsfb 13 -c13qsf60slh0k61nyo8y0ujfzuxtkjim9r7k0 kp6d0vbxxcjmgz7u4g2a39dsmyq9tl4301mrv 1c \
81246k7gh827p1z2bnw9s6anoy9svsnopjvz8vk87yxzhtuman11fpku7u0 aupyrgg292me9qkielkcw9jy46ilkol3wsixjntp1v5sjlr6h1kzrjgyj97 1l \
2fy9w1k4n8jzmvu7b85nqsbb5ofiw25dqi9s0 @6,1 23 -g0inq1bsep9rdb7ls8yjo4f1knytgsvgtyio0 0 1d \
f38h8u3klh928i4m5ymifi00hw0ub61laxkj8lf0hej70hxawetaaylkjf8nidlrv2p9 15ti63n703knes78n0sr3lgvgnx018eblfz4cmw6lmevbaermcf4pqnhjeigk01qsj2gk 1m \
-hes2a1dxsjf09reobqv5c5ea57um11spz6vtefa22o 2dqhhxrhxwcc8q71wtut7vytfwdvvscqi71xv82exy5 24 -pntlwueygww52d6cbib7juu56z5eozl9cx01k3k000 0 1n \
1ccsckd32ep33y051pkd4xgijib9a5ats3vd9id5bcz6juyfpt700lr2pxye1qdalr60b0x5omluvsml1hh3p999mn7mq5sauk8gwe8 \
4ajb2c6twk4ktecfup9oen3kvka0j5orddejqgjiubf34evpti3ds5857dhpgfbp4808otez8rqh7404v9mukcdohg0y7kn89du8msf 1w \
-u9njw98zf09jf7wl5qqm0smzbyrdtc3lkstkhq38b9misnq83qz2dwv3a8n5i3yyn7nsdmwii9ari143y4gidfycl8sh42720kg7wg \
1fifos29yupixss5a8f84vp6yirc6dw94gguktiia3t11gyklu14ldqpqghwhh3wdeo2w9szqx8tqdc1mf7m6s4k5tcbeivqr4m2vlh 25 \
-23c5vr8kmfcesf7sa6j6n2b96d9cwu52f2kctxkfthihef22jemwjhra3iw0tbd6lqc408dw7qw08h5po9ldsirnkklw197kwhds \
cvlx70khpodqg71bk3t17xaqmou1lh2a447n7dmkiy99d8n5gia5cfofm4h4d9z3co0q2g8xqb7flc0elswjp151gc2umpxos5ipwd9 1x \
-5ct1vhpx1ad48m7xp6j4bvbxr9kxnv9qxuiyccmlw98xlhtmbk2p74ra41dghb0db94fxdbp573fcfbe6xrc5a88r0qlcnbxvgksagrq2l1yn7 \
6s5uvqv9hur1l1sogz9xj29v1ropox9nn4pa5ldkd1vtieb1ycitltzyxbsfs6892yixbgpn3ejoww7im73x9wckpxq3sbnqgiv32vhblm3ztb 26 \
dpduniwzfudtb9133knaznpyo0j8zs0ybb774xxoczcmuzupnlglnhsy67q0kxzl01d49foxo5907telljg7wevr4s5iro6vp24cxioy8wqigw \
kchkn8lshk94r5e1extsl6tl5b252rsyxe3ugs4p35ngj6x5v1kgthzwrzdbcior8vkrye4xa7n2qomjulbrtp1q5t6bcyz7dkl98mfysubzfx 27 \
-amlsr9loy5x8wjvpp054cvpmxmdbyjn4pus5i0u6ub2q4ksspldrjtts710qi82o8wrs0jrcj1xu9ozib0qm3d9x35ibcnqyu0e3bttvz5i99guny8fsw \
j1dshx0ap3q556bmzjgigqvh2icl9uxpj9jmw753c0asfk3r6gr96t8298e9xbnlhwlvavwf48aeq836zhhpm20rx6n2nhm5rz6eorgwcx3nz3q5dbb5z ljfdyp @2b,1 69epjm51vz7 \
15wq20t2qbr4 @1e,1 119jisjcmkhg4taszudaf4 @11,1 568y72k8z8pwql99l6jld2h9vjmem4tq2r88hs @u,1 e9hsgr51gc764jbwh3i39d3hsyqyfvdnju0qwpm31mo @k,1 \
2a9oaf67alka2j7ckb0t4pk2yxkq89050lwfnuomfz8tmzjxy25k2m5uxe9rs4chaak7eb13m2vywekep7fmxa6sknjmtkbzclcr8ge8 @j,1 \
avd4t7u0emc1uhknpz9nom87m7605y9psn63udd8t5v5cqe9k2khiye5drk32xxqg315jfnn1la4hbqqq1mx55ki0oloxb2ul3zngul5jf1c4flmv4 @f,1 \
1fj17vh173ltkz1v1nokdlx31o99zfcmll2stfn3h3eqfch53ra3vgb1j1orrdm0ktbqddfa5p0hup160kr5ltr5cir73y4b191h6zr7je7wtkkvxsau9fpedc \
5jc57e2fexbaq50k90rq8eeb0g8tjhmuqpkpp187huon013h5xmew789xr0rtf964gaaffqzs647i3wrpbku19gwrzn0iiu23t41l2z5j2w0t7gmya9dk6rnnnqd \
egpzn3p6qi7x979f55sci5ay4miq0s0kqe7mfnsuwsn2eid1t82l4vf15insgfmz582uxjj4mz42jgbeqq7nw4d94odequxwcu1e7cl13oxqb6mxejhauccl5za53dhc @9e,4 -3vwxgb @6r,1 \
-9cka5x @2t,1 -7vd6h @q,1 -xnmm7 @2v,1 @wu,4 -d55op7 @a,1 -72ex3x 0 33ccab 0 1n7kdp @wu,b @9q,e 6h77xn642mxa35w3l @9q,5 @9g,4 97 b4 @6,2 15 2s kx @2ti,3 \
b p 38 2 105zmt @9b,4 2 79afl @hp,2 @35y,3 3nv1 16v7k @c,3 @wu,4 72q95 @9k,2 sxssv 0 1 b28f @hs,2 23xkd @9h,2 a80ib @c,2 a80ih 0 b 85jvd @c,2 29jjbv \
@9h,d 6 @1ni,6 @3,3 @2hi,9 y 0 1 kq 0 1 gjdg7w 0 1 29 0 1 k 0 @tr,4 @2jc,q @3,l d @2uq,2 @w3,s @ux,3 a @6,2 7 @6,2 j 0 1 57 @9,2 2e9582 0 1 e54bbe 0 1 2g \
0 1 j @i,2 @381,3 d @36,8 @vu,m @3,9 gjdgxu a @2r,d 89oqgx @6,5 5ighna 1 5 @o,1 1 5 @c,2 5 2r88tn 1 e @6,2 392s1f @f,2 3e2ka1 @6,2 4h @i,2 k @6,2 @2qr,6 \
1 @o,2 2 @16,3 @o,2 @1f,a @23,4 @5r,u 1bgmwh @8h,1 -fkm4v @8v,1 -1du34v @9r,1 zl2l bwo3k tgrf9 @8,1 d10xb @6,1 -a2fz @eo,1 k 9 @c,1 3l05m3 i -7wb349z \
fxcoy5c r 2fm0yu6wpn 49m0raozuo j 8ce6joyv 1et021cow s -56xtnb5skez r81nzaz9fy8 t 3emef41ssg7hxkymy7 98se0sg7lsuetm7voo 12 -1plsxzfw3lngyyo \
5r0rdv6s0w1lbtn 1k -51ih83v64d0c3cw h92a5lkc2o4rzgx 13 -1nhkwwqdhqo0nlxze6zvdko6n56o 3ozuseuma1mzgzrik9xb7rb62ojd 1l 15qdizscpqx9r4f58x3tdk26mkn4 0 23 \
-1crjixdlniso1iuijo6vt4z5s000 0 1d -q51yw4z4yomyoho55b4uhjq0tw4u7mxt 4tqysbimld5gr6cizqg0a1drrdie45z0g 1m -3zprpkqgnipqgas3bd68iwqq6w1u27s \
1cv7j7qm3rbnu55ruat92tmzxkoapx6h 24 -1420103wjbxaa5yk2ome27cnzt000 9e0o24l9g5jsolqdfl3quljuvo89t 1n -2sfo0dr7akbz85tumq5t4zf9tghbuaovngq9s \
309t61shc95zp1klvquyonpfxehd2plfg6xfw7 1w -14pwpug2n2x1vr1o9kfp7eg2jeijqmuzbde874 0 25 -16l4kifc1dosmy3b2eqpr4mqvjicupn7tw70cg 0 1x \
-4jni643z232elcyjotb78jecz1ql4500yph30q576etxdaaa 4f5fn3qw1mv14c49jhhf7r3m3niimbjdhzmtlvbbq5bzjglr 26 mxifcmnak2w5219qx85p0gbr4l23scv9u1tgtfweqfngy68 \
mqhnve4kszag1qbncs7be5nq8i2nrd1xfdjnp1m8vma7x89 27 -1w7kz5qgxj7z72xou9jvr2mpsnjtnldcfqlkcxbbevu6x1j306cdfk \
39xjdgcgok5t9g6yfrm1nscaggkzyhx3djjvc0mw9tzz0xxa6gxfdj @1m,1 @1v,1 2uvq7q5 etdgms4shhc @15,1 2vqd2q0yi0moham8 @14,1 1sq5b15mimod6hp1nbag32pukxwqo \
9rub1jq0r2byttyd9d1td4ll44uxzfp 3fq0axqe1zob6nd32zf1uhglke5p5204 @q,1 27thpfmwha55rwbf16zu5o5u9to86msuxfvpr0g @j,1 \
mulqg3vdt32sggizmuahiii8wu2zkejrk5l8fsiq97knkzt34 nl3vho3c415uou6vyblxk2ghowzzp6m9wpko04kurllel6nmw6oob \
1hqnahuafujfg1g2mxm3p5km05g4qdh9a0c4wl083pee5kefvtzscfjuo0 ag2qp5gtw70unuio45d5ek8huxntqymwoc427jtgzb7xnc2fza835u0z89vib \
ovzlwsn7yl94j4gfzly73z2aiybvnz7t17w2kqricqj82yyavo3iw9ip4frsdnitc @2d1,4 -2gqrex @2d,1 pm5yl @bb,1 -r5qj1 @2r,1 pm5yl @cc,1 @oa,4 -85rd2b @2r,1 29tt1x \
@8,1 1ad0tx @12,1 aumm4z 0 @2d1,2 @e4,2 0 1 @ec,2 @24d,2 660a95 @e,1 -ik8jy7 0 -di684d 0 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 yanqxw8ilmahq7 1adahect2w3o8zk \
2uvz8topjsuvh6l 6fugezs1egid8xs 25pprn2j9r35lld @4,1 v7gc7v6kn0i3kh @7,1 dbgv1p @10,1 @dy,4 @e8,4 e p @a,4 1n 2s 1l 2 bkg29t @vx,5 8c96v @e5,2 4kjx6f 0 \
@9,3 1 11nru9 @ns,5 9vlr 7fx28 1 vf3t1 @o,2 emjvl @e2,2 83xd1 @ng,2 tgjnp @6,2 tgjtl 0 7 agz53 @2v,1 4 b40cv @wi,2 2gvxt1 @eb,d @1uc,7 1p02uh @ms,2 \
24gby5 @lj,3 @6,2 @lm,e 12 @242,3 @37j,6 bs4ros 0 1 4r8p7z 0 @op,a @85,e x @g8,6 @r,3 j 0 1 gjdgvv 0 @1ch,4 @24w,n kuj6x9 @3h,1 -ulqov 0 36mx57 0 irkh \
4ng5w 735a7 @6s,1 1po2e5 @a,1 v2e9 @4e,1 o 9 @c,1 1amujka i -2ixq9v2z 2vmrvh28 r 2adbavxcqjnl apmji5015mgw 19 hxf20za3j9m365cl6452nvod0cq69 \
e4tbmdfxkmadltszy7648kby8bo4v4 j ddndd1ourdund 8p0vy6c85mnxs s oyd4uttini2dna65v g6e9iubvetuuzqyrk 1a -lf63r1gaxr25d4xvd9jkgdmn5m0p7oye8y3 \
16ovvuod07qxiqmjm4ck0qgxsk19ghfr2k4w t 197an58cmwm6p69gjze3ubhj 8i0wlrzgjjfp5ed1oc11x7cw 12 -3sy2pxufzab1gtyi3nk aa3043yti79g2sjmd81 1b \
3kw4fl3qrs2h8eu7cxhszxzep8h8aiwgd76tney1l a3ems3hlyb9i3yas4nijitd53bbnd1x05kbtugz41 1k -3df5rngch152zdibbwg @6,1 13 -1n8qdckn3d42a4eqxxr4jttd60iebwlowlc0 \
1ffm0usko8cfjv2grpntqhql98a6sts8def7 1c hgiwsn4pzojz0w3wo8pngawfkh11n1t8x0ed2e5xq7hkc4fjbjctmo u5tr3vazbfowln9jt5n5gqi8n4920qhh32xvvhhvaxe346q58kc9un 1l \
w7x16ish4m0p99gl8dj6dtbvco0wo2odips 4aau2kdq0p1anl7eb4zh7h7rroukehcp479l 23 -w3973agkjt70obdacan38bf9ffn1n7790xs @9,1 1d \
1a1rlhw6ud0s80itc255h74tmzgxho9lg5hxjip73znhpvg355w2x1a12x16ndu 2p7qn4allrfcwvgb51m0gepomn2i3z2b20bmuulx5un1xyaj0su5oas8n614m2t 1m \
-hy4028ou24t54gdifh992ybogkqb3uhafuv5bhts 2r01hyf9qrpzyh088cu9kv39sohmxqyb62ykm4bat 24 -19n0th8l19ia4krv60tu9857fqihigkpgd8hjb400 0 1n \
3p2o0f03dfmxzcqhex1ucsyvflz9tcb13tb3pr8evqfeuh4an8zvzri5qb9j9qh4b1olcbji0qdfmhz5wzck5619yk8w0 \
a8w7pkelhicom58vsaewi5yjjonia0chkk82x97fqgahwbewh1kljmlbdwixz904nypntbn61tyoghsiye440ml494guz 1w \
-6jyxp3433kmx29jmp0uyw9tuwjubh3mlwn00c17orbky3t4ff3s5o0i7aarcqxu6agnhdi80cmm29gp3q0xgg6dzcnx8g 0 25 \
-2wwef2rsuzo2dbfs9h3s4exqomo9fydz0mb00q64wqemmlsz3t88ucf2pf9qf8hyx0zcwzktecdyqwtbpd8f3q93i8 0 1x \
-gcufcnotyk1ht2d5wmb2iivdy1qwio5yrxw64lphbxjl1mw3jx9ipj5iwazcupavnzx2zw3en5n2m612wux8fikw9yedfoj5hboc \
jx28brt7f76eul616s26qcxcdctl1ojipdd8r46r00k1z8pqgjcx1s4r441bt9rbg62dw764weatpa13d656q5edx2k6qa5zafrh 26 \
f3dm3etuugte0iu6b8aja92lexk7861j0v1mi0hw96tb2pdhnno6f08fje7rcy0af8ajaa0zcrvas47ftx5bimf4iicd1ceqh3wg 0 27 \
-glykxeajwnp6xkhso6kq4v74815jjpzenv57ynmea3y21riynl3gjy3sg7c4p0me79ytkxgdixh93xrn7t9tcp0x30hp4jon6dlx6znrbwg \
shxbfht2d2028r28hc4u8esillsb1t76eaapxdxmls857wnklh13n29tz6ult7fakny6nzww5yv8yxotths58g8jh8o0z5yg43rm5x6wmff nbf9s5 @25,1 3wuzz6gavbzz 16ui60k04mhvk @18,1 \
vyeud7ws9qj6jy5k7i8 @11,1 1lep53usn0xxzgvd6dukwmraz2twza0p563gg @u,1 nmm9uad3lk0fixgq640nx9rg7wunr7hciryxdx98g @q,1 \
2o90v8619wpunaogpr0t48mgzh7zn8077yc1ox54eky8z7zf34st1wfumumdoy9klctqh6mbj449720qt0nyse2p5xe0ow @j,1 \
py8a3aj6uweavxkm2emgsqmxbyf9s61ny9ija7hjiaatkfppx8imqhnyw2tjw02lmu6i1owwoxk4gm79fstt4bpo4ee364munay8k8hs @f,1 \
23ny7ocntq71d0whftpytok0apqhddwdn5jk0mia9bv54u5lgsogqx3jqx2sp3bnrvtdqijwif2mxz2hz002l0o6ihhf8wk9y9dbl8h9ninx2g3k \
h9jriy3mun51vvfihxewss7pn2ct9hqhvrs9ecmdln9xmwxyhwxu4h9z25di1acw80klum4qvsf5srhwww2lgkfhiwuam5y5ipquydbxq1nlt3hmez \
17aweme5m3u8tr6cjpiyepwhsig4796quk0901g33g0j7f2q9jcxqttymcsixjgirh0as7v4042nuy7qg6pxhpuyawxsc6fxfls9ykdfel7bsei90keifpc @9n,6 -29tt1x @6z,1 -1651ux @6s,1 \
-5okimt @s,1 @9n,6 -pm5yl @37,1 -dk8hn @a,1 blgc9 @g,1 @9n,a 3178tf @9n,5 @1kp,8 akgp3393tgsle5 89kudpspv4i8ow @1kp,2 nmct25 @16,3 e9 @9l,3 97 b4 e p \
@8,2 @c,2 1n 2s t 2 1c9v03f @1sf,4 4 1eicj7 @9n,2 8fgny5 @9n,5 lzoh @9n,5 1ejkpj @l,2 11wnzj 0 1 fcgqf 0 1 3h709 @xf,2 vdjl9 @9w,2 69wsd @2i,1 7 22dxo9 \
@9h,2 sq00f @o7,2 bgtkz @9,1 @9n,c 7 @3gc,3 1rrqfb 0 1 erlqie @c,4 @14z,4 @84,1 @9,4 15 6fsees 0 1 a3l2iz 0 200giad @1b,1 -bz7qn @1a,1 iy26v @3w,1 1wpt23 \
@6,1 l1o3n @4,1 1uyg5v @4,1 -1anib @v6,3 iy26v u2xsxm i -211l5s643 2kuejyukg r 8ry141a4ztb 2rhys6tdjf28 19 cezdq8f9g59i3i9e5rvtmkwtd0di29 \
k9ct7ukejq551vzdho2pqsl8mm5gmbk j 21vwfmgcm3kmj9 1w0jkt9mazhaow s 32f2qpqbn0gqz48irt 1em8zn8gulgjctnpj4 1a -91j6q5x64z1at4chfq3s6vbpoki6mvkf8orr \
euaxxejzmw9bw41owrwn0fcu2uhrmjt04934 t iaym6avsia4iykulr4kqc4x1 21rdtf0gr82zwez9g2ed3jeww 12 -74v8bn4vozyegq5qprls 8n5x8yy1vg3f8ww89tlx 1b \
w3r932qu7ftdbjwq03clqhgnmmtjgf18025tef1e6r 1f80vw4cz9yzbr2je5hio0rlbw0u36aokiya3r2bo54 1k -32itjc0kx7ggxk6qi19ts abo2ppqo8k837nahvqd6f 13 \
-6laxrq1fo4t34yzbhl0098knbjqm41fy6g2eww fk1renylxhjifde4p0jqouaq2ux65wsablgesj 1c 17fj87w5yvezvshbf58mlw4ghtnuttvg30ymk2rpnx2zqh97bhivef5c0 \
1tont4yzqwltrxbl66ltsvz360u1qgqkig1fhwdr0ehpryyxzl1stokdv 1l 1innzz6uv86z80edel58ptimzmfk5yiz1vq8e8 @6,1 23 -b6982ugeyzm864p9b4no6pnaynwg68jox42xvk 0 1d \
2ee8gxs45w2ng57c9v8ksqup1bcls176kuxjd7ativvhidfq5s2rslxdu9x9pctekf 6phcbeynk1vw9j5zl34iixez75841dg5xz8yf2s1gvdye2d4airlpqc0ohhuivddag 1m \
-72vuxjukdlzx8hwn6a17v1at1vs0v0lwkngu4xz5xj4 uqmsuvg3hkr6oeicp6nsa4uqy7ykarcy6jwn6iez7dt 24 -7lthrtva769r9nfysyq8edhycz63a9acsq1sevyisqo 0 1n \
5he56zwdy5hf34pu9n2zaphebu753hque44gimtqqt78t40qzaotmfvlxhik7ic5e2lga28si8zd2zvx9qhm5b3oitir12ww \
jvpmc2tmqh5w87ymfnrtj8bkxzdrwbw0p32qfmodzd54hlz7xdx3zlaeo0oe8a5uschkky8f1z6czt917i1zhnj2zxve2pv5 1w \
-b6759pvi6gydgws4hw0ruw8c0907x8b47b6ij16a4svwz3oil8aj85dedy3gh69f6dxkx1uwojyl3lm1x98yi8t1v7lv2m80 0 25 \
-3kcs23334sapjsu4ogi8hwbaw4o4ti5quml46czwm7ctzhm2yvdo0n5zd8bv11kl0cucvq3bluxit57lxk5x83piykef4 0 1x \
-2axrv7shq5f2s59xaz75wmm252cq70wtdndf1fgicxka9g7e2r35hml0e3wxyywwuzoslwk7x9d9nnwgtq5stw1wf377zjqfruixyuk9 \
2sv8ui2wqkp7ulany5utcxyptmzuc7asrkld30mhvrjazee49wtbhimv4mr914n3p841bxubtmw3u1zqdpk62hj6dv7ygiowjl6w9flz 26 \
1xv1fuhtq60qpfh6jbmgtsxqrc7816m7zd7sz084qpd9e6qy9qlek180xt3wyx3vfq8ogux8trng4sf7cioqgb2aiwuby0zfjsambk00 0 27 \
-shp6lpyj14139ed0hcbcgf1vl5hpgh528cbuljwq2j4xzbwbsuxdg3yixqnco4p2kcyto9qcrpg19zcjbm61n92mx9winpu5kw2g5mjn3veo00 \
1dbkrm35mh6kkw4t7orghef26p7ovq985yua3seq02aznsysymaz30nbbcu1goqbh90e6v95hpns2vna39s3pojj3fuqzd4s7o6vyo8361lgjj1 f1gwgt @23,1 326n2r93qfpv rmzntw5re6m8 \
@18,1 1c7vf0q90lw2e7ocvht2ps @11,1 2o393eh0rn9uabpq73rohn434js316h7zlbf0n4 @u,1 4adb79xfemaa1aidd8sj4ukgtxx1raxq25rhrd3dpuyo @q,1 \
3bjjxusy38bwc9gqxyz98lif50j8vw5vgo6nck45jkdfum131ccej2s2a6ku654u5dqwlu2642s94f00mwrmfgandoc7d6g3k @j,1 \
471n3rkvbfvj1curmz0weo91bwqwpg02qxaw1yfrwsu8q08s9rjeap4rkmn0oh3zsdobliqys61b6s13g3yqkt3t45mm9327llbl5yl17k00 @f,1 \
3jq30mbk4hltwqfzy1fzs7n360cgg50c1j56n5k8549m79u5h4pzsbhx7vhzl29u40xsj5rr1fl8sdr3lwr8infp8oj2410gcnlfbffkdw3q5uz45c0 \
eb2hpb9qqlvljrv7dna68nolxyltifnf3ekt7zz0f8sr7k9yt2af1jpszqh1im8y7vtgmie6tejx1x6nkx5zgml6g177tl1x6kj64lhz7j0sfhadthk5 \
11h002olgd8ruxijnpd04ev07c3g74spxktzejl9q6gn618ss46aabzdwowjcygclbk8aym0dfs822ofejpp5igpg0gahfmu5q8loqre1wu99g50cejdos340 @uu,4 -78iruj @4i,1 -8c9wm3 \
@2t,1 lpkv9 @4,1 -232h5j @3g3,5 -bjz5zh @a,1 @2l3,1 @a,1 2ewbc5 0 reu7 4ng5w @79,2 @7d,2 0 @3g3,3 @7d,2 @7b,e husuay3jig9pb1f @2tz,3 @7b,2 @71,4 7v 8w \
@2l3,4 @8,2 @2l3,4 2p 0 31fn bwo3k 2 r0h13 @68,2 8hht @1zz,2 20siz @1s3,2 4u8ub @vc,2 1qzjjn @7q,4 @v9,4 1pnhx @l,2 dd5e1 @75,2 pn8r @gy,2 9ouhb @i,2 \
dtnkv 0 1 6wumn @c,1 b 12ytgt 0 1 13k9uf 0 1 8hhj @16,1 @40v,c 9 @gj,7 @gs,3 @h1,2 7 @c,2 2 @28g,2 gjdg7h @6,2 7v @c,2 9 0 @33y,4 @354,a 0 @hp,c @3,9 h \
@px,2 f @l,g @qx,5 @s0,3 4 @9,2 h @6,2 1j 0 1 50gtxe @9,2 132mti @rl,2 1p @c,2 a @9,2 b @6,2 @3gx,6 @rx,d @ru,m",
  "a @zo,i f 0 1 23 0 1 gjdgs1 0 1 1k 0 1 g 0 @zo,a @zl,t 22tcu7 @75,1 -1y6ug9 0 -1xvohf 0 14lppb 0 fjp9v 0 5wg77 @79,1 -4872b @3h6,3 @c,1 8hhzjm i \
-1nkwkwmn 2mafuxwg r 1oi2kgjjn2qd 3wcelpll8ef4 j -9b0xq6075m9p 4y0gd7l5pquo s -dvbqmhhnnnwap9zv 7cykk42umlycnxmo t 4ttx1pyfpcu73341ux8v6g5 \
bg4aih77jceuqe0s7uncmgw 12 -4qu8ypk694ti77oglc rorr4y144tqf00wcpb 1k -85q5w1cuw2s92lctmo 0 13 -h0yqgi4irgi1iszmnkf4megy92wj7jxwhz4 \
41yu0cxdb8romzu1a3n5te98k2dwxx98b1d5 1l 10lny37a5t4qv82p1bcyz3q0lf76ikntnke8 0 23 -1mlrryps7g3u4wb7oyrbbf38v8wugy0fivpc 0 1d \
-rrx704xx8no3j9oxfv22j7nwblhox5cf3ezuilmc 3hdvxuwles1vxxn9u8lmilg6sh36rr54j6vz1kuu1 1m -d8rmiw4ijb02nqdbp7yum5r01m7vcj30rtbntp8g 0 24 \
-8jdoj37s3fn99jibpwssari101rruew2fixnrrpc 0 1n -2iq00dxuz4jh1s4oa6pf43h7tf5tchdfuy6dcnqp6ld6o 2dqw04k49hycmt127eucmhqhuw46l41xg85h7hxzvb9vob 1w \
-xr0elsal2jk5446srs3hzd30y42kvnoce0a9io8wamfnb 0 25 -z1p95evuvzs9bb73dlfic50dw6la7auwnn9rxcu2w5oqk 0 1x \
-cmkx1pj2fcjr9w3n9i69o4h7hlaaff24o4r74qqy1xwl1w2kpnilokx cs3fhkq045nzwbuuwd4rleobwe0pc2paef5uivh1g49psnutucazh5n 26 \
d5ptwu9su0adrszkkkja6rrtxfp56oso09sdtu4qpr346c0aemy5ts0 0 27 -5wvd6v46u0sokcolnm678tetd0rb73wjguuf1po80a2tm8jhekk3kio9txnjtu \
b82ttrm3brxtze0chj7d1zvdb0vyhn0cwyu74mby3nczntvxw88kd44hyt3gx7 48qzrt @1r,1 g0re5d2bbf 7sot7f76gsu8 @18,1 51q89uehy0xmuxmt05c @14,1 \
1horqx5yw4ghq9x5d1jfovj0z9ign905707b4 @x,1 1v21c97kyhljvs1pp6hu5dfw8ks1slk5o4ekckhbsw @q,1 1llnfwyh095evag3mxwy35hr16e9c1dujjkllx7iuef6y9s @j,1 \
1iae7eoexmnmmtlbr4hlwk73jflhhld64dx8s0xf9qlpjy5vv5wq6sef4 @f,1 o9walo4u8kyvcswgshvkmctq5p389zhwy05ys978xmvkp7nhj2s8fhjllwr4cibfuo \
9dt5hgep65syju03p0y8wxx0z517x4ax7r7wvny7qdoirknfuh4egvtsyh4psd6fuhkih lbhzuij3l6t3djhp20ioxnaewpupeu6q9bz38jl8z7hiz3kowif0zzzhdu6e83lvr3ufbhlds 7v 8w 0 \
@2o3,5 -c1lnz @2o3,3 @jy,4 @2o3,4 b7lk3 @c,1 aas951 @4,1 1psp 270g @1hj,4 @cl,2 @cv,2 2umm4j @i,1 -8ghfwb 0 -3v7cn 4ng5w @2o3,8 cnlpct113p6y4g33 @2o3,3 \
q8y97t @16,3 57 4g @cn,4 @tl,4 @2o3,4 19 2 rnxcdl @jy,5 11udll @jy,2 pdfvn @1pi,4 @ch,4 hktd7 @i,2 dc2yd @ck,2 dw3qd @6,2 11url9 0 1 832hx @9,2 wca95 \
@1ha,2 jxp9 9awbs 4 2hrse3 @f,2 hy8gx @2o0,2 @1pf,c @bh,3 4r5wzb 0 1 711myt @1g1,6 @bn,7 @k4,4 @3,4 @i,2 1cm2rj @cw,2 c0jqv @l,3 @u6,d z @2nr,6 f 0 1 \
gjdgww @9h,5 @8q,b qm5v89 @2n,1 -3vvzj @3j,1 v3sfz @30,1 ip68r 0 4kqq3 @6,1 do9zd @52,1 -1y4r tro8w o 9 v3sfz ejytt6 i -ks845rdn nyhx7v28 r 7vhhidxfu0n \
1448s4tkf9j4 19 18wsrm854f6jbwmgxhcpkh1ajdz1r 1gxlvxmxpqwvoys6v4zprt42ndkz4w j 2j7hi6mhu6rxv3 1ivoakelda5szk s 4n4ifabsxbh3677fr 2jw8wrbgi3lcc48hs 1a \
-1dr9gka1pm3um22lg1z5m8msw4lu8n0mpir 3d92fzqinnhw06jthmlnk60pkes8y3izm68 t 4asketrkqnp1ozxvf6h9a27f 1ewnhfjx6takizyc6dn4yi0tz 12 -7nlkqu124n6274ste9n9c \
uegcj2xfo6emtqxxq4wz7 1b c3jmwiso3g11vbs0rawm88xzrd8vmurujj2vp6pv7o0 tuphvjstfmz2j45pwbl876rxy5fi5jpt3kqu3ch7i77 1k -b5kfb0b9vb7t8zonhliww @6,1 13 \
-9q61xo0r0ws45v4xk7n5f52kx282goztvr0u8 g8x5bke5jdmf4mibbkx07q6fdhl5qi8b6p6qx 1c hlzh2baysoboosnrc3fbopil3rqr5foz3lgdl2fy52wi41lrxmoqgw0 \
mv845s2jedp9v763u1hszn2xd5s3zir35e4if1mztilrod4at05uann 1l loi3pi79qjjgp7mume9au97mthnzu3nl3bwg 5ez1ruspugjh1ji3ruz02kq54hv1wu2rq8e8z 23 \
-dei3ns1q4t0jh4ofio6e1le7f24vztfxeud4w @9,1 1d 72atzb8d1zoxs7ajcax7z8vmo6fb3v4c7l97thmr6ihaooawlrjzlim6qxnd4yul \
pm4aokmrjj275ioha42e8usbkadorvajvhl47gjz6r0urnbj2e2gsfh82ut6ioz5 1m -4uf737rvyoxdptof0jhudexkgn764wvupiybs7sr9c q327xk36l8f94v2kf7gnt0g64g0c62r2p9miwrpbj5 \
24 -tjziyrslnuvxyro8a57wj9657821c2xn3g8l1rz7k 2ddajex0lkeh6zjvb7825wrngrmxu0908ubv692av7 1n \
1yv11fmup08z23zo4tiu1ft1au5fy5bihhmegh70g9uegq4jwphtqvvshjnrxqvec0lo98dgsvfl4jttam2k1w6nmw16o \
5d3l3rktwdud5jb09w02qjtta773yq46ih3mmesg6zyb918eayqakvh0ifhyciv9l5r6jpjjgebyb6at2ver93z1dip01 1w \
-3j2svnggcn2xexdzembv61xf155tj2gpq5nf45bwku370bv4fh9j0amcynryl4ehfolnfpczq8xenkez8m2oh959pagw0 0 25 \
-1lufr87xhkacpslefndf5c97moi8hk24vfciu1ufn1v6car0yzs0z8abjxne1ofdbvzmkpdivomeg6ehsj1w7asw74 0 1x \
-912yxj505wiaf394iythipwropsnupctj5x2r2aggxdy6tyxbwgp2754a3y2g9eetstg30w5bz9dpeww9d7mhb37h3gwvbkfwv1pw \
b9ggcct2i9cm3vxi33lwf67oskv2dy7urr1r1fnqe0hihxur2nv2yfzev5i7ph79ci3aauwau033fijdg2ejhr18gfb9dx3j6rg8v 26 \
8erhhv9l701fy3hffa3ob4pouswvxjkm056dylx4vgh2fftmwi8uaamkf77i52g5xylb143yb21n0i4f7kzhbaat1cv27uiji41s0 0 27 \
-5s56qe7vec0pfrahuagicse0243mtlfeacn7uwrfde4ti9dcd87xq1k5zhluwpzery6k77zh2bygdkxe2apduxjglkh372qbdxbk85sm96o0 \
aegts5eghztvn8b1q7nno3ozk2he70ltzz1yj1md6t1uq28hf19aqm9v8ilpovqm57uz3005yki9lfbb1g39cu7t7h3g750vctf7jdaazs05 79zewl @2b,1 50178te3tp 1i5q96ibdeo @18,1 \
3gi1bvzqrgpb3r1qrvzkzk @y,1 6mqu2n8nawy2m3cy2b3c936yk9stkjxjsx181s @u,1 7gpiq4mx3g9g69fk6qv7u6n2zbcn5l6ifqshbcfnl6o @q,1 \
1jio36dklmnhbvxagzgob9x5mdl9oy7ohwvl6lbvolf6v6na5q1v104paushf6k6olv89jzryy1nxdmmo30qpdejejlmgw @j,1 \
dylzoii84apld0j44qitrtz7h6f9v421eb9e7sja49e1ap2di4qws189b1sdzd727hg7jve233c3vlmac60hprudcsqb64xymjvm67im8 @f,1 \
sito6037434li6n56e4r1yotcvuihpkvecz3vdpf7riydti7g92j0pq6c5dtdi126hiti3jciec5ng1f3dgvr4dxcnh06cwep2w319klmnycda0w \
fn9al3kvnois4xohx7h17um7jfi1ov45nnsa6qnmeinu3pzrzxzbtikna15r1ks67rfrmqpbyaafsx1wx8ohpy6010dkhb6vqflidszm1j47b223ihn \
13iii3h8fba9umrcdhruix3fczut11p9rd2sj0rr49lo4nf770yy3i9a6mzn5ltnamj6sm6bicyqh8yw2tezmrwm4mujn2vb6f7r0woc9vqdgyywyhfj0nb4 @8n,6 @2l9,2 -bl9uf @i6,1 @2l9,1 \
@8n,7 @2l9,2 d9o3 @a,1 1clxkz @6,1 @8n,a s8t9 4ng5w @8n,1 @e,1 @8n,2 @la,8 49f7ief42scfvi7 @2da,3 nbw9fr @8n,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0277Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0277Rows : Rows :=
  SourceModel.build half0277Geometry HalfCapacityData.lines
def half0277 : Input :=
  mkInput 92 1 .bound
    (28540723247428557821444056524238831021921015130827053028619048599429335257734725444793 /
      180240529816051519144950448383464361018060930434559461022672750000000000000000000000000)
    half0277Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0278Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0278Rows : Rows :=
  SourceModel.build half0278Geometry HalfCapacityData.lines
def half0278 : Input :=
  mkInput 92 2 .bound
    (809681953710027627661925941647967837175697393134358572625350616247496679262537411242907 /
      5407215916110409303676741854195583455399119609205137356005792500000000000000000000000000)
    half0278Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0279Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0279Rows : Rows :=
  SourceModel.build half0279Geometry HalfCapacityData.lines
def half0279 : Input :=
  mkInput 93 0 .bound
    (11736750002035607475135846832860375639199147 / 49999999600000000750000000000000000000000000)
    half0279Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0280Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0280Rows : Rows :=
  SourceModel.build half0280Geometry HalfCapacityData.lines
def half0280 : Input :=
  mkInput 93 1 .bound
    (5492388525585889003037673040227548599012086804104956013898252011 / 54437480123764876676593919330637553995000000000000000000000000000)
    half0280Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0281Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0281Rows : Rows :=
  SourceModel.build half0281Geometry HalfCapacityData.lines
def half0281 : Input :=
  mkInput 93 2 .infeasible
    (-1773985648649740105174837043534512216276155772940615936769 / 43549984273211838434122489201000000000000000000000000000)
    half0281Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0285Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0285Rows : Rows :=
  SourceModel.build half0285Geometry HalfCapacityData.lines
def half0285 : Input :=
  mkInput 95 0 .bound
    (933063334168285416933189161616157196064185903234723 / 4166666616666666862499999750000000000000000000000000)
    half0285Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0286Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0286Rows : Rows :=
  SourceModel.build half0286Geometry HalfCapacityData.lines
def half0286 : Input :=
  mkInput 95 1 .bound
    (381436845666219995881689688290165155306090168361392905340505021953380457 / 2721873998022621815264964465042789800154366900750000000000000000000000000)
    half0286Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0287Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0287Rows : Rows :=
  SourceModel.build half0287Geometry HalfCapacityData.lines
def half0287 : Input :=
  mkInput 95 2 .bound
    (1447751468793094701127422568273809347867882425768072326331743694450953161 / 10887496013865479332340800667414646149933733801500000000000000000000000000)
    half0287Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0288Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0288Rows : Rows :=
  SourceModel.build half0288Geometry HalfCapacityData.lines
def half0288 : Input :=
  mkInput 96 0 .bound
    (450647037476631546672709019913865640912077617631577 / 1953125007812499998046874992187500000000000000000000)
    half0288Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0289Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0289Rows : Rows :=
  SourceModel.build half0289Geometry HalfCapacityData.lines
def half0289 : Input :=
  mkInput 96 1 .bound
    (1450897355928618725016526098316431376298038117615640011022375417956841 / 11354625208874851878843380009671331862610997500000000000000000000000000)
    half0289Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0290Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0290Rows : Rows :=
  SourceModel.build half0290Geometry HalfCapacityData.lines
def half0290 : Input :=
  mkInput 96 2 .bound
    (352518493776667070489611482150522628982996778965061221911987400080369947339 /
      2956933627445957157512283397727157772651349641638027343750000000000000000000)
    half0290Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0291Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0291Rows : Rows :=
  SourceModel.build half0291Geometry HalfCapacityData.lines
def half0291 : Input :=
  mkInput 97 0 .bound
    (62973272239868119408645341214981928661585145306817 / 277777777222222220833333335000000000000000000000000)
    half0291Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0292Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0292Rows : Rows :=
  SourceModel.build half0292Geometry HalfCapacityData.lines
def half0292 : Input :=
  mkInput 97 1 .bound
    (20871418611616176845924577852162118339019129817783764960540978527990898809038953 /
      147128323481797395954154345336106349996779345944765702500000000000000000000000000)
    half0292Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0293Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0293Rows : Rows :=
  SourceModel.build half0293Geometry HalfCapacityData.lines
def half0293 : Input :=
  mkInput 97 2 .bound
    (172622454595404014795025886183483552108276113768640650201480703 / 1471283251002089667598332796178294283750000000000000000000000000)
    half0293Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0294Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0294Rows : Rows :=
  SourceModel.build half0294Geometry HalfCapacityData.lines
def half0294 : Input :=
  mkInput 98 0 .bound
    (775881860154310787503980081981012131652489986632857 / 3472222204861111104166666750000000000000000000000000)
    half0294Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0295Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0295Rows : Rows :=
  SourceModel.build half0295Geometry HalfCapacityData.lines
def half0295 : Input :=
  mkInput 98 1 .bound
    (39564357093962611517267586809726693817798283117260962873994107877969499 / 272187399802262181526496446504278980015436690075000000000000000000000000)
    half0295Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0277, half0277Geometry⟩,
  ⟨half0278, half0278Geometry⟩,
  ⟨half0279, half0279Geometry⟩,
  ⟨half0280, half0280Geometry⟩,
  ⟨half0281, half0281Geometry⟩,
  ⟨half0285, half0285Geometry⟩,
  ⟨half0286, half0286Geometry⟩,
  ⟨half0287, half0287Geometry⟩,
  ⟨half0288, half0288Geometry⟩,
  ⟨half0289, half0289Geometry⟩,
  ⟨half0290, half0290Geometry⟩,
  ⟨half0291, half0291Geometry⟩,
  ⟨half0292, half0292Geometry⟩,
  ⟨half0293, half0293Geometry⟩,
  ⟨half0294, half0294Geometry⟩,
  ⟨half0295, half0295Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0277_accepted : GramData.Row.Accepts ⟨half0277, half0277Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0277_check : half0277.check = true := half0277_accepted.1
theorem half0277_source_check : SourceModel.check half0277Geometry HalfCapacityData.lines half0277Rows = true := half0277_accepted.2.1
theorem half0277_box_check : SourceModel.checkBox half0277Geometry half0277 = true := half0277_accepted.2.2.1
theorem half0277_geometry_check : SourceModel.checkGeometry half0277Geometry = true := half0277_accepted.2.2.2.1
theorem half0277_role_check : RoleBinding.checkInput PartitionData.boxes half0277 = true := half0277_accepted.2.2.2.2
theorem half0277_source_rows : half0277Rows = SourceModel.build half0277Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0277_source_check

private theorem half0278_accepted : GramData.Row.Accepts ⟨half0278, half0278Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0278_check : half0278.check = true := half0278_accepted.1
theorem half0278_source_check : SourceModel.check half0278Geometry HalfCapacityData.lines half0278Rows = true := half0278_accepted.2.1
theorem half0278_box_check : SourceModel.checkBox half0278Geometry half0278 = true := half0278_accepted.2.2.1
theorem half0278_geometry_check : SourceModel.checkGeometry half0278Geometry = true := half0278_accepted.2.2.2.1
theorem half0278_role_check : RoleBinding.checkInput PartitionData.boxes half0278 = true := half0278_accepted.2.2.2.2
theorem half0278_source_rows : half0278Rows = SourceModel.build half0278Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0278_source_check

private theorem half0279_accepted : GramData.Row.Accepts ⟨half0279, half0279Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0279_check : half0279.check = true := half0279_accepted.1
theorem half0279_source_check : SourceModel.check half0279Geometry HalfCapacityData.lines half0279Rows = true := half0279_accepted.2.1
theorem half0279_box_check : SourceModel.checkBox half0279Geometry half0279 = true := half0279_accepted.2.2.1
theorem half0279_geometry_check : SourceModel.checkGeometry half0279Geometry = true := half0279_accepted.2.2.2.1
theorem half0279_role_check : RoleBinding.checkInput PartitionData.boxes half0279 = true := half0279_accepted.2.2.2.2
theorem half0279_source_rows : half0279Rows = SourceModel.build half0279Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0279_source_check

private theorem half0280_accepted : GramData.Row.Accepts ⟨half0280, half0280Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0280_check : half0280.check = true := half0280_accepted.1
theorem half0280_source_check : SourceModel.check half0280Geometry HalfCapacityData.lines half0280Rows = true := half0280_accepted.2.1
theorem half0280_box_check : SourceModel.checkBox half0280Geometry half0280 = true := half0280_accepted.2.2.1
theorem half0280_geometry_check : SourceModel.checkGeometry half0280Geometry = true := half0280_accepted.2.2.2.1
theorem half0280_role_check : RoleBinding.checkInput PartitionData.boxes half0280 = true := half0280_accepted.2.2.2.2
theorem half0280_source_rows : half0280Rows = SourceModel.build half0280Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0280_source_check

private theorem half0281_accepted : GramData.Row.Accepts ⟨half0281, half0281Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0281_check : half0281.check = true := half0281_accepted.1
theorem half0281_source_check : SourceModel.check half0281Geometry HalfCapacityData.lines half0281Rows = true := half0281_accepted.2.1
theorem half0281_box_check : SourceModel.checkBox half0281Geometry half0281 = true := half0281_accepted.2.2.1
theorem half0281_geometry_check : SourceModel.checkGeometry half0281Geometry = true := half0281_accepted.2.2.2.1
theorem half0281_role_check : RoleBinding.checkInput PartitionData.boxes half0281 = true := half0281_accepted.2.2.2.2
theorem half0281_source_rows : half0281Rows = SourceModel.build half0281Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0281_source_check

private theorem half0285_accepted : GramData.Row.Accepts ⟨half0285, half0285Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0285_check : half0285.check = true := half0285_accepted.1
theorem half0285_source_check : SourceModel.check half0285Geometry HalfCapacityData.lines half0285Rows = true := half0285_accepted.2.1
theorem half0285_box_check : SourceModel.checkBox half0285Geometry half0285 = true := half0285_accepted.2.2.1
theorem half0285_geometry_check : SourceModel.checkGeometry half0285Geometry = true := half0285_accepted.2.2.2.1
theorem half0285_role_check : RoleBinding.checkInput PartitionData.boxes half0285 = true := half0285_accepted.2.2.2.2
theorem half0285_source_rows : half0285Rows = SourceModel.build half0285Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0285_source_check

private theorem half0286_accepted : GramData.Row.Accepts ⟨half0286, half0286Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0286_check : half0286.check = true := half0286_accepted.1
theorem half0286_source_check : SourceModel.check half0286Geometry HalfCapacityData.lines half0286Rows = true := half0286_accepted.2.1
theorem half0286_box_check : SourceModel.checkBox half0286Geometry half0286 = true := half0286_accepted.2.2.1
theorem half0286_geometry_check : SourceModel.checkGeometry half0286Geometry = true := half0286_accepted.2.2.2.1
theorem half0286_role_check : RoleBinding.checkInput PartitionData.boxes half0286 = true := half0286_accepted.2.2.2.2
theorem half0286_source_rows : half0286Rows = SourceModel.build half0286Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0286_source_check

private theorem half0287_accepted : GramData.Row.Accepts ⟨half0287, half0287Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0287_check : half0287.check = true := half0287_accepted.1
theorem half0287_source_check : SourceModel.check half0287Geometry HalfCapacityData.lines half0287Rows = true := half0287_accepted.2.1
theorem half0287_box_check : SourceModel.checkBox half0287Geometry half0287 = true := half0287_accepted.2.2.1
theorem half0287_geometry_check : SourceModel.checkGeometry half0287Geometry = true := half0287_accepted.2.2.2.1
theorem half0287_role_check : RoleBinding.checkInput PartitionData.boxes half0287 = true := half0287_accepted.2.2.2.2
theorem half0287_source_rows : half0287Rows = SourceModel.build half0287Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0287_source_check

private theorem half0288_accepted : GramData.Row.Accepts ⟨half0288, half0288Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0288_check : half0288.check = true := half0288_accepted.1
theorem half0288_source_check : SourceModel.check half0288Geometry HalfCapacityData.lines half0288Rows = true := half0288_accepted.2.1
theorem half0288_box_check : SourceModel.checkBox half0288Geometry half0288 = true := half0288_accepted.2.2.1
theorem half0288_geometry_check : SourceModel.checkGeometry half0288Geometry = true := half0288_accepted.2.2.2.1
theorem half0288_role_check : RoleBinding.checkInput PartitionData.boxes half0288 = true := half0288_accepted.2.2.2.2
theorem half0288_source_rows : half0288Rows = SourceModel.build half0288Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0288_source_check

private theorem half0289_accepted : GramData.Row.Accepts ⟨half0289, half0289Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0289_check : half0289.check = true := half0289_accepted.1
theorem half0289_source_check : SourceModel.check half0289Geometry HalfCapacityData.lines half0289Rows = true := half0289_accepted.2.1
theorem half0289_box_check : SourceModel.checkBox half0289Geometry half0289 = true := half0289_accepted.2.2.1
theorem half0289_geometry_check : SourceModel.checkGeometry half0289Geometry = true := half0289_accepted.2.2.2.1
theorem half0289_role_check : RoleBinding.checkInput PartitionData.boxes half0289 = true := half0289_accepted.2.2.2.2
theorem half0289_source_rows : half0289Rows = SourceModel.build half0289Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0289_source_check

private theorem half0290_accepted : GramData.Row.Accepts ⟨half0290, half0290Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0290_check : half0290.check = true := half0290_accepted.1
theorem half0290_source_check : SourceModel.check half0290Geometry HalfCapacityData.lines half0290Rows = true := half0290_accepted.2.1
theorem half0290_box_check : SourceModel.checkBox half0290Geometry half0290 = true := half0290_accepted.2.2.1
theorem half0290_geometry_check : SourceModel.checkGeometry half0290Geometry = true := half0290_accepted.2.2.2.1
theorem half0290_role_check : RoleBinding.checkInput PartitionData.boxes half0290 = true := half0290_accepted.2.2.2.2
theorem half0290_source_rows : half0290Rows = SourceModel.build half0290Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0290_source_check

private theorem half0291_accepted : GramData.Row.Accepts ⟨half0291, half0291Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0291_check : half0291.check = true := half0291_accepted.1
theorem half0291_source_check : SourceModel.check half0291Geometry HalfCapacityData.lines half0291Rows = true := half0291_accepted.2.1
theorem half0291_box_check : SourceModel.checkBox half0291Geometry half0291 = true := half0291_accepted.2.2.1
theorem half0291_geometry_check : SourceModel.checkGeometry half0291Geometry = true := half0291_accepted.2.2.2.1
theorem half0291_role_check : RoleBinding.checkInput PartitionData.boxes half0291 = true := half0291_accepted.2.2.2.2
theorem half0291_source_rows : half0291Rows = SourceModel.build half0291Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0291_source_check

private theorem half0292_accepted : GramData.Row.Accepts ⟨half0292, half0292Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0292_check : half0292.check = true := half0292_accepted.1
theorem half0292_source_check : SourceModel.check half0292Geometry HalfCapacityData.lines half0292Rows = true := half0292_accepted.2.1
theorem half0292_box_check : SourceModel.checkBox half0292Geometry half0292 = true := half0292_accepted.2.2.1
theorem half0292_geometry_check : SourceModel.checkGeometry half0292Geometry = true := half0292_accepted.2.2.2.1
theorem half0292_role_check : RoleBinding.checkInput PartitionData.boxes half0292 = true := half0292_accepted.2.2.2.2
theorem half0292_source_rows : half0292Rows = SourceModel.build half0292Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0292_source_check

private theorem half0293_accepted : GramData.Row.Accepts ⟨half0293, half0293Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0293_check : half0293.check = true := half0293_accepted.1
theorem half0293_source_check : SourceModel.check half0293Geometry HalfCapacityData.lines half0293Rows = true := half0293_accepted.2.1
theorem half0293_box_check : SourceModel.checkBox half0293Geometry half0293 = true := half0293_accepted.2.2.1
theorem half0293_geometry_check : SourceModel.checkGeometry half0293Geometry = true := half0293_accepted.2.2.2.1
theorem half0293_role_check : RoleBinding.checkInput PartitionData.boxes half0293 = true := half0293_accepted.2.2.2.2
theorem half0293_source_rows : half0293Rows = SourceModel.build half0293Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0293_source_check

private theorem half0294_accepted : GramData.Row.Accepts ⟨half0294, half0294Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0294_check : half0294.check = true := half0294_accepted.1
theorem half0294_source_check : SourceModel.check half0294Geometry HalfCapacityData.lines half0294Rows = true := half0294_accepted.2.1
theorem half0294_box_check : SourceModel.checkBox half0294Geometry half0294 = true := half0294_accepted.2.2.1
theorem half0294_geometry_check : SourceModel.checkGeometry half0294Geometry = true := half0294_accepted.2.2.2.1
theorem half0294_role_check : RoleBinding.checkInput PartitionData.boxes half0294 = true := half0294_accepted.2.2.2.2
theorem half0294_source_rows : half0294Rows = SourceModel.build half0294Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0294_source_check

private theorem half0295_accepted : GramData.Row.Accepts ⟨half0295, half0295Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0295_check : half0295.check = true := half0295_accepted.1
theorem half0295_source_check : SourceModel.check half0295Geometry HalfCapacityData.lines half0295Rows = true := half0295_accepted.2.1
theorem half0295_box_check : SourceModel.checkBox half0295Geometry half0295 = true := half0295_accepted.2.2.1
theorem half0295_geometry_check : SourceModel.checkGeometry half0295Geometry = true := half0295_accepted.2.2.2.1
theorem half0295_role_check : RoleBinding.checkInput PartitionData.boxes half0295 = true := half0295_accepted.2.2.2.2
theorem half0295_source_rows : half0295Rows = SourceModel.build half0295Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0295_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0277_check, half0278_check, half0279_check, half0280_check, half0281_check, half0285_check, half0286_check, half0287_check, half0288_check,
    half0289_check, half0290_check, half0291_check, half0292_check, half0293_check, half0294_check, half0295_check]

end DiskCovering.N19.Hexagon.GramData.Block016
