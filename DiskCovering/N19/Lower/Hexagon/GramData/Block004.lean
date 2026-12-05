module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block004
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6420, String.intercalate " " [
  "g 57 4g fv m8 1 2 e9 b4 97 0 1h 2s 10 2 m8qvn9 gjdgxs 1 1 5yc1s 4 1 @6,1 2 d9j8e9 0 @9,3 7 1 0 4 7bi3 4ng5w 1 4ngch 3b2ozk 1 3sosb 89oqgw 1 rsueh @r,2 \
17zxb9 0 1 17zxa5 0 7 3ox8d @c,1 4 n8lcr 44ud8g 1 2kyf9x @f,1 4 @x,2 1 1 0 @3,6 d 1 gjdgxp 1 3 0 1 9spbfn 0 1 6qo5hs 0 1 4 @l,7 11 @6,3 2 0 1 b29tbt 0 1 \
5h3nlo 0 @u,4 @l,5 w 1 gjdgxr 1 5ighn8 5ighn9 1 2 @6,1 ipsfgb @1z,1 -8xb97 1njchs -bli9 117lb4 1d7b0r @1z,1 1h5gzn 0 xt3sj 0 -72b5b @c,1 o 9 -1ae10 \
k09m5t i -xnmg5th9 1defqpw1s r dew15gxdoh9 1gxwjs5yp14w 19 sec35pn5z2fou01zk5hmh8d7v6h1 7s9p3z60b29t0lv3obkqff78zasj5s j 3x2p3p2v5w60r mu3tqw792x9s s \
1x99xemhcwlqxqolt 6sqamv5qids61mgw 1a -m9mertcbkem16oh9cdptyna7rd82k4binjl galzsdx3s111c13h5lqwxn3ti01vzdmbxds t 2269spc77nix7b1cqlu6x0rr \
8q98gduk53fullwjf5f8p4gg 12 -9903a250tfxx4802noxs bq9ifuptbu86892q7ght 1b 47wur163p97erz0zw1mndtt5mw0t5aw90tw0m48nqn9 \
8dazew9et8h1wme1alnzpanx1d11owat1xcrwj86fwk 1k -41pkxoi27bi9ijjyqvi8 @6,1 13 -1gmv4vyqao8w4t7xwpfsnndmr0asf8e79vxfk 65bhdajvu8e44uci7vujstt8o2cxukywuxam9 \
1c qux5yzu6qb6o0lrh1ksc4nfrs8h7wmtmuaogizo6xa6rkiobv4pge9s 1kl3jos8cwr9ik9gwg6b5uusyjk1qaodh3wltu5vgpj1gkfs5c2vs1jf 1l \
1icsrf5fkkcaftxpfu82rxcirv89gkos0q2o ol9xh67jcxkgjde0vje77b8yo9frebvnfp6h 23 -fzju4e1so9eadkd977ewju31ls9vlk3kmh34 0 1d \
1bnythrnu0lh8q7113ib6rm3h970e5mea18usanswi0vqhvjta0zbe0d5cc1bebr3 81kr2eggo7tdpv5lcazmsbe72hwwe35y0wa6sewowsw8025xz98twsxerbqfx146g 1m \
-1gd5gf5n69cq5qy6e1f4fl6qkxl5c6hm8zgi4ay680 5mwvy9zb1rdd1i6xmkhw2x5mly18f7l2w99h8tgfrh 24 -16hqnvbrkxp5lqujuqx5z54wkharlwpv95s5sdh4w0 0 1n \
34nuayuj7v5kc7u641fjw6h8lzvuskm1omtlnq0yede4keortwgd6ocnkdkk7zyxl1xli5p62emmpnsi6sunen699v7herk \
bgl22v7fl8mx6oppui16rmm88s6alqgnjdcvvgku4x8mq11w7hodghjdhfowxrx5nyrg2o0rinlu99oxx0h5jsrn7qsl13v 1w \
-lvzq2sw6ij202kh5zjcbdrp9kz04ros1lph5tiuj6qzjs0y5k670y2a8qufy7731s91lj1q2auqaqx53wfao4m0z43yr4zk \
ydr68lmarpwrk255ji3kavuoqcivt7dym42nmdqierpw635omh14dgm4gb2qtbrgzwac802ajytirt2tr1fgneaxn8dr3bl 25 \
-498a1rgp87wwxlzjqeiskjb52ehzjarl9yjjp606hgv94rjaxzm5qe0qx01yzlykoal24oa3rqb93zob5kx013xscpe68 0 1x \
-7roqt26rzma89pj5y5sjsijkvgipe98dd0q1q2r8aubbavfsudi7ox389b4y68o9wye4729ur5jeahc8xucttsi0rr6abyhz4sp9tn9 \
7u58vtx7p1gchxi05om3hvr2jy1j10xdrocqp4ctkmk1rqt8f4b200zn6g5gc9p66ke8pkjert2krzuh7up0k4jblgyg54mjcbb5ims 26 \
276j52iqebgbkirtab4mpliwc1peasb3m8im9d3xmimlpm57tdx1kl5zr95hk13qh8ri990obaciha45761sa8dkrlvl1rrxv6um8zk \
1yjb7yhax9d34hdi1f5ivgxrmzidr98cfx36oa37e5n0fxpb3s2ri08wsm1d32fajn3k6e4uoy9n6zymayo9514twd8m1a5mu2tsdnp 27 \
-p172h81uzhyxorzd6oxicqxjpb83swmzw2c9jkpez350qcjiflhfd0dydf4d3y9378gu62d408ui74btblpu36x06kg9r42bef62emy5eqmsjk \
10qca2f0l533t2pymgzdjaso861rg2oaczocum979p8svq9buwq4enhic85p1kitealkt0w1em7psxlonyvxnkekkhoup8sqvgylr6jmix3i9mv 401x8d @2d,1 21zmh6hxks7 96vwfn19ug3k \
@18,1 2vm2tau01o6etrsshw4jk @17,1 14xt6zs3cpwh5nrp2hbpo9eozy71d2yg3zrhfk @u,1 1eu3sodalwilpbibae0p6f9cvyb9jznon6r6rn1dts0 @n,1 \
d0r5qtuuyjqcakazc6tx1syxhczyy97mewnar4iofyt9hbx9ei3k312irkkl1v9vce7eoz2uc16npusjeow4b9r2l2uru3gg @g,1 \
avttk845mmx6lafi2bve8rkpg2qa04qif1vh091ct2m0yu67drnypgs4xnx550km4myxxu7u585gen7czc3h90d8dqdmg2a1osa1ypn0e8 @f,1 \
2hbezy1gpzxbhztgsiuu6eptdvqicttehhmq26on0rlqk2zmwjfl0ind9m7ufwbef3qy60hlz7r480clogu3jxr43tb8lwcg24j4pk3svlgl4vuh7uo \
agm6xd6n7u9jqldj0rlr2qjqhz2azgsdk8c5xz699efk0f0cf0qo7m3mpte24wlslw9pahroqraspt9896gxtiqqgx1yw3hwu223q6cb61xd8tfa8dv7n \
n97kzvt30u12mv9weh2p00qw0qr2akyoag2ntp3e3udnvbqge1jsj5fqf00b3szu4reyi01drtcjdo3o8fnehaom60k49gt54o7gbmmk02n221nv4u05m8dc0 57 4g 0 1 -doo735 @2v,1 -2kbfjr \
0 167n8b @2t,1 -2b337 tro8w e9 b4 0 1 -2wcsi9 @59,2 @e,1 2ejbbr @c,1 6hiu89 @4,1 qzd jr4 6zkp dpts 0 1 5n29 3fgg 2cjd 0 2zigv9 @c,1 -13ho0h @3t,1 -djv02j \
@4,1 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 1gwfwarcjjix007p 17gag5ropafph14w \
9k3gry4x423jqh5 @7,1 16f2u3 @16,3 97 0 fv m8 57 4g 1 2 97 b4 e9 @7w,3 1m 2 evfbe1 @7w,4 6 2l7n8p @7e,2 @6w,3 4pfr ilsnk 6 @88,3 bqj8f @i,2 1gpe29 0 1 \
87or7 0 1 kem01 0 1 jj7vb 0 1 4vsz5 @2h,1 7 2pshb @7w,2 2bi5d9 @l,2 15r2tx @6,2 @7w,b 5 1 gjdgxo 1 7 0 1 1dm4er 1dm4et 1 5 89oqgu 1 @70,2 1 @f,3 @o,5 18 \
@x,7 @l,3 44ud8f @8k,4 9dgn8t @o,2 1sh7et @9,2 j @u,3 2r88tm @13,5 @o,3 @16,7 @3,6 s 1 gjdgxq @9,5 89oqgv @9h,4 7 0 1 gjdgp9 @f,2 3k @c,2 d @6,2 5 @9q,6 \
@c,2 @x,7 @3,4 e6ha6v @3q,1 -27bi0b 0 40rmt 0 1hu3t9 0 t6zmt 0 nwxxr 0 -1p8vr 0 o 9 40rmt wzyv48 i -e5ebl3g9 kdbarhts r 45vg9j3nn4h awxpqitvz0g 19 \
32gbh3tu298etp0mpzsvy4pal0rvud ej94gb6qjfymvji3dksuy4lmssptgxs j aoig2nvwq42v3 1kqkt9vw95o68 s lv3ee2gqaaro3jr9 480fx7zydud0lgxs 1a \
-3ipvayegxxy6e3zat95ji7nkn7nreykwx9nt 3dgf7opfsknzj8g40a0e67mzop2z9phyxl6o t 1k4yxzia7h6a9t79plz6jr9 k3nbb0s9zvrt87nu55ds65s 12 -5ohw91g56ltg5g3sg74 \
r0cyo7xmtu0nnahovbz 1b 4fqwy8tuag0h7bwciewpbh2db43rgz5sn3d638332l j9tnwkd6sngc3h11c50jndbty2ob686cpxirqlqd18 1k -a96p9febm7q54d1s000 @6,1 13 \
-ookgq7kwyxv96xv26n6d6sv6ebpd127oxs0 w2esq30wr0flxazucj21ensqeoyf8es7lxv 1c genzu3m5gdtg7yv0yw5j0u91t5u98jb3cp53f5w6tuoe7weq4jq24g \
olgtxtwbkfun03jpg0gx22v2njfd0zyogo1aqn4ys6mjq80nz6oulv 1l 4nt2pd1pe2ncfap1p9802kn7oa5f03k0000 @6,1 23 -o7j4gc6dss4s1lmy2ige6jyek9ynrv3yuww 0 1d \
5zp5pxy4qxsp5u73dine6zf8wakfef8hmb15488krwoesraytyvmx5ic4dyqm2x qpz1ph0rba23czophz1mewj37r773uzlecfs623yfnb4voasa7ocjvkyao9uhxw 1m \
-72ixiv76to4kvhwy7evpflijmte76uwuqoj5s000 11g5pbov7n9zn35pfmh8ctaa3ioldnawplv70v9g5 24 -ek4wmr3sqwrbm01ffmh08s8tt5x9j9mc1pkzc3k0 0 1n \
4vk93v673rl4j894dradidic08cb5qur3bce9acflh7f5nb53drxuhit5to4hz4hpzeobw2ocemtkp2oo1s18pjuw80000 \
c49eksciwo0e0fkja5vg9v1z3ohrulriplaoyw7mju3eu6wcaxyypv8lplmpgrfzxpd02mzddei3v4ltoohdmvi2xr15ft 1w \
-8w89ms1q6jyjmfi9pl3o84qufxfiyly7fcno33wd5uqs1u4b215z1sj1q62p6yb7iqwv627z1991dcmswtihsrip1mvdhc 0 25 \
-1agsjlkmj2jlj5s1n2lgq6jvsanimnseplu9oikga9cu8gpar9xdoznr9d906nxi8sl0tkjncw47v0oeg6ljvl6l6v40 0 1x \
-cbt3r4d117hl825vuurbnjcjdpgdokptcfa9fo40l78wvkw2ij47eyjaockctwy3fbyhqa6d281jiceif3mlj78hyigivkl3rk29uc \
e69i388jr3g9xvazo0hrwvcwee7d82re98q6j1e0xwmptsgxzgu91rzwfb18582ixx5d8clfbtmbv7ld5bifp7cl0woyd2ch775iup 26 \
10t15yx1or2e4kempwdb9xbydi5zxv995n1p4vysgmb2x115zfxasasciq83of6kzbw5yk65mua7jjro4z7potxbo20rfgssg00000 \
1391e3ei4uq6awvb1uhzdlson9eev2zc68z8t5n8donwg4yj89lpmaglvn03e8xfax0ev3qkkal3ojyvh0vvo3c1m81x3rvf63bi2d 27 \
-mpwaqk89n1mf0uq5d38m0dwlwqkv0l2a4h82cd4ffhr8l55advb28q73le0lela30h7w393hgjjc0yv0lomp4z4yafv443r2n7t1fjs6hclc \
142ktok30u2euk9e9jvgqsfrtfhl8w2tc2ry1djhy41heivjrkehfrn6ulxxbjegyweql5a3x0rfyi0mmgblkuzktlti60ry6jlgurdy6s1oz 44huw1 @6b,1 7nqxgzt0il3 ubhnhob0t98g @18,1 \
37ufla9dc4hcyj9ftnnk @11,1 iur9ndcl0rfr5kh2vl1bj4rbuclpl7vwmxog @u,1 eqbuj97mk7qnvfq5ezydujxxvydd1b44330b99vr4 @q,1 \
77j7w4mycg8if01lzqoyiskxcjgre777hb2i3prt22vqccujq3k02md3h8gczr3vhx71q5o6adtth13oqdmv1dyfjthjdhc @j,1 \
2k2iax2f5uplwjah5b8h93yuzqh14akyu9onb1kpgay54k3f0nv877ycoki095gpjp9tywpgygomczivwg1muh558rjz1vi4pdg40ededc \
3c7qh1o92i78jos6snme8dbbgagrqo8g08bu44mhuc4g7kmnap7gbaxkjttrym7ewp87rfubr2abvi1vvcysqkyqgtgii2bujmseka5ukc52x \
8z28loyyaoek1v25ikzqd93rqrqoew4ywfhkzv4004cblt9h985ne2fja4mpi7j99uotz9z9fgh24tf0xjebbv5nsn6i9e8fs1ojnof11lywiv94w \
1s6mxl64m0x93dxxsjqra4kqiit999najtz7paal8x3e5g92muzv2m3vwrz3uw6rushwthq0zydgv5kd0vbdjl2fb0iw7tdtlo0vul7omhe30yqoufhb \
4880mjzvjy9hmizr4hkdzjdva2p2hxy4vmmqxefp1yl4w6tjytja1gdrvg5rxg6irikeydkmwbtt1btzmixttvan8ptjhz0n2xjnr9vedhg1k87uk64nyk8w fv m8 0 1 -als7o1 @6o,1 -3z2tfd \
@33,1 -2pybdx @4,1 -1zjepp @4,1 97 @9q,3 -izinof @73,2 @a,1 -2nf8an @4,1 @9q,1 0 @9o,2 @9s,2 0 1 2cjd 3fgg 5n29 @9q,f 1toykofkz4q6c0ph @9q,5 @9g,4 57 4g \
3 5 1b 2s e9 b4 @hs,4 14 2 3u7luf @9k,4 4 an509 @6,1 2 eq8t5b @1t,2 jtazd 0 7 @c,3 htlz1 @9,2 54mij @bv,2 18yxp @hp,2 lapg7 @9,2 apu7r @6,2 1hlihr @6,1 b \
16nc9d @10,2 uoat 5yc1s 2 jtawl @im,2 @9q,b e @hm,3 2 0 @78,4 89upfo 0 1 89irhj 0 1 6 @hg,5 @hs,c @r,3 g4f974 0 1 ey7q3 @r,d r 5ighn5 @hv,2 b @i1,2 1 0 \
3vhzk1 @2q,1 -29w0m1 @27,1 -2kevgz 0 630f3 22f6m8 ny6i7 @6,1 8wxg3 0 -1f46l tro8w k 9 @c,1 zql9ho i -1xpk4bad 3od5f5fk r 2xt5b2e28stn 5h0maaoh92ww j \
2abh423k3 1phtdlmfe8 s -3d4phnbcqwcfl 2jj4ehoosj1ibk t 2n6rr4bhmwohd86nw0dwp 22j2w33es98fll18it5fk 12 -cmk3v5kk5k2xr668 233xd3kilp6kzyekl 1k \
-atcounltb60nc9vk 0 13 cq23lg9fbiolvoib5j77ah9735bk3tnnk 3ykp957ac81idaz2nzlp28e0ivmeelnec3 1l fdqfsj3fr7wy1c9qdpw36t1w927vtw9a8 0 23 \
-g1nn4ut7i73y5g5t4xrgpu8q5rvo9d14w 1biwf1qfg2oi4fnovzv8cqso6ajgsv7ss1 1d -nj0jhjp4jyux1fosbp5tq5jrkrnjy0jm4acmr1 1n1mfe4b0ywh1m6a6pfpctfa3lf14pnxd84ji7n \
1m -7n0lce144indpfzix21ci0qg3r9x2u8nxa2zuo 0 24 9nrkl5737yd28hgkm1vjxvp2l4svfm0a7fwlj4 0 1n -y1dcqtgf0txo8km8yehgkdp1uib5lkdwdp427jagao \
ngh714lbvz7ljnx46mbrd4d2enscx4dflu9485cw7qz 1w -yxi9waemvy1rxfu49vms19b730o9pws8x7kndnqkwph 2ltws4idbjwue6nogqhb1ghg9mn5fohhqfd0gwlfkuzw 25 \
-10j8bd945zqlt3q7xk4ezv5sy9jj13u5zhyg42ngezst 0 1x -24k3sq4dwj1wmocd13itimsfiml71zhtl461sl0jc2yy80tbjzqgov \
2a4dpvzgq8osytmir51s563z4yq7inyvijg0zeueyhp2eucdbqyfpz 26 2nur383wlwy19grt35avtw7h607wkisatoppeoe78pureumvzhagow 0 27 \
-hjp9i5976yqwec8mhzbqsktfywrsjptt94dn53fyppcxt7yjqlsnu55211qd7 qyaspw8hm7zzeruatu4t0c9qkghbv89x3ijurwbh0yn2nwvz2px7wjhrcsb0x 8xnbdf @4e,1 5j8ri59b \
wu3pps2vihhc @18,1 8pw57ytnjgraqam0w @14,1 9pj7936onb3kl2j1p57w6b5vumnegt89og @x,1 ltz5zesjmajtbozv15blzaq5zycszdvjv5v9ips @q,1 \
6s4h9ekqepiaure41z38j4lkzy5z73pdxm79og8un3i8 @j,1 4y7y11ezqy2hiqd1q6kp001s1xfb9cuyoivdg5u1zlxe9bhubtao9vk @f,1 \
1xbosfjsgauw0z0n06spn1s6l4dpwvjt9bq21za76au4oihr4mhzovrlo7214hitq8 13km114iz5mt2e7yhy9vvkhydmewjv52mg1r3tud5mixn2p7qabjxv5ehabi9gmk53cb \
29wr4ojw0go63nunubld2ohdzjavi66cu8fc99xk2e1vai6sfiurdj1fngciivxa4xqv4qo0 @hm,4 -bsy50x @2h,1 -1 0 3rg44f 0 g1phx @s,1 @hm,4 -70n93 bwo3k 13tajf @8,1 \
6bqc13 @g,1 zx12n @iq,1 @7u,2 9 p 1edltz @8,1 @hm,2 @84,2 3c2lv9 @g,1 -1w4hdz @3f,1 -5p1zwj @4,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 7op20yt8mjaz7dm61 @4,1 2wtc3xf2nakudswof @7,1 oc59n evu4g @7m,4 @7w,4 @pi,4 @a,2 1h 2s 2w 1 @j4,2 1 \
eaa1w9 0 @7z,3 3 3 @85,3 @72,2 akwhn9 @6,2 1actp @7k,1 @82,4 btvpv @9,2 qxih ilsnk 1 41qd7 @6,2 81m7 4rgu8 1 1l1oqx @10,2 1l1tx7 0 7 7n3ml 0 4 bbvtz \
@29,1 1 i4kdh @u,1 2 1act5 0 @85,c 6 1 gjdgxv @c,7 2 0 @h7,4 7 0 1 d 0 1 s 0 1 23 0 1 gjdgpi 0 1 24 @c,5 f 0 1 a @r,5 5 @10,5 3 @19,5 @3,6 @hy,b @3,x a 1 \
gjdgxt @2x,a 1 2d1x9z @9,4 11 @i,2 d0yzt3 0 1 3iegz1 0 1 1q 0 1 n @l,3 19sq85 1 8 @i,2 6 @2u,1m 9 1 gjdgxn 1 2yqjqr 0 1 dkmx6a 0 1 9 @1u,8 @13,k vnnul \
ilsnk -12ox9 7fx28 1c5qx @7i,1 1atitf @7t,1 w8oip 0 c43xz 0 -cq373 @v6,3 4dm3 p3082 i -lm5xlach 11uk6tl34 r 6c0xgemd1nvf e30r5s2h7ocg 19 \
7qg5e19kevmfbhruew6gtxppv5nj4l 1i0i0t5yax77y148zkamclm0k2ec9728 j mrkyixaqvki3 3z8d1ossrb7k s fjaphwdokshweyq1 1haq7oswz023zwu8 1a \
-6r3wjatcibc6qexb3q76euro95pd6541ebr 5oelv0cgonrx60id338jhhvvho2tc4nyyv4 t cu3sp3ohpgo0gq4rqel9vxr 3nwg51f5ua7p4gx8pmt77kuw 12 -12pmkcqotn3icgytg4jk \
1yw6kazv26rg3x6kn697 1b 1m8dcsnm1hsqyimanzurun2vbyorh5xrsz7ipyxl21l 2t6789uhh4mov6gc9gradwvls9asmhw5prl94r3xi6w 1k -sqqxw2aw27q4m6utdkw @6,1 13 \
-inio52k2fojwolpw7n0vd8v7s8pxqn8s86ps 7uyrxtu3kq5kx78263hy6dnqireyofjualkhd 1c 2blateo4i56il6fyfs1b1qx7d6of0af7ewttu420s6nsk6fw6wnjqjc0 \
611k5bns3627eoo8cg9z9dri7dcwdky2n1j4oir13run4piq726g3t5d 1l 4u9xiy4f4osieh9j8q8lg5i2swc7ccr5ds00 @6,1 23 -4rfp04fo82b6ygotplew8fslnj7js2thjw3cw 0 1d \
-igi8mw78syfms7erac2b3wjzlrwxvhj6ycc39qnsbvzwrl7s750pl5mog7a1v4np fitkafftfwhchdsxf5er6a6nlojfxxu9rvzngdy1e807jrcr4yojj31v76ouc7i8g 1m \
-1erp98qq1zjhf6vjrjs2npvhj9og1ivp0xyyb3wxds 5fsfy89vjok4yfi68w7ph6qozw6nb1bttlvn090txd 24 -ldg83rs1x9wt19v0biicfbp7uuv1mpo5i8qfoi5fk 0 1n \
ix8h3wzmt16yipmsj0fxcidyte502sxurhtzjxd0zixprzz1dn9mkv8ahanuhp8d46g5l7wpu70z8s91foh11crps3vg9og \
1taww7sjt65zk3yuy24w2pbqpwk436fv4z53pcwnxxesll5gcuupl92eydtsq181hz2896aqa3lp9qrfitib5bxj2ul4n3cl 1w \
-16fwiq4imhftnqwwisazhs86kjt0ywiey22k0v12lzhk9mlvnuvhpciw8h9kktcrqcxrowewwtj663ccv3k34xsa9v2eu60w 0 25 \
-66elj748wg0tjfcjj2qkepyhf3xu9083sy9tnkk0ae4159tmqmleppnfe0264ohzujsmvvs1accfggckho7x9kphzh98g 0 1x \
-yc7a0u72ae8jtsmluapfavb5y8ghtbkndrb1j53yjbrr8v5jen00fx1027zkaw34wbnv5tpv1tuhpvkg6b2uzs2cw6mwz5h8det2kyt \
110250nl53ix8a091eogm6fslctvdrtkh77ktcn3b661ck4khlyz88xu4839s2ejwk4ah2d6wzfxgsj8culchn0cqyp4b6hdzmhascij 26 \
14uud99dl9p3u4zsttmmyf1eglfqg0tmgvxqqud1gcrrcxjnye4tua5ewrtd1z5c4mdyrbw6l3rcvvgoqlt860qy0iqtm01qqr0w32m8 0 27 \
-z50xk7g99pobd92h6lh5tebeqgu53oh5vyw872fdxs1nnc9d2hzwjqmhkq09k0hzzbs1ilrazy6y6wwc7oe0yxd0yj03e3gn1yaxwn2w7xvsow \
1i329c179g0vtte61ye35tnpy44ivt467wmiqnblnnmopi0tz6bmuekigaybvduke4xt8hvk9rjomtgpo74ryrpdlocbapucr37icxakppv3rdl 3tyj8b @2b,1 1m0bri56lv 5rf1ajnx81s @18,1 \
juv42p1jrhc9jo121728 @11,1 yd6vavzwh7phszaajhbygjzriaw9mpkepksu8 @u,1 1szvbqkuyzg2slxkjuahy3cpopcj5scnf2lj43mhb7k @q,1 \
p4lhg3g398wnu3xp94docn03mgf7vxwivh1qt292wwta7nw9i45d460ie5023g2zleczhhmu47ehxesfcm6kb7w7r962j30g @j,1 \
6w2kj37fy9i3trii8l1zdd2cuu8rj9dzsgo90ji4vpqy5qu6yklsfhcixijid2gwzix9yy8sbcw6ljpdqkahidr5i4f4vkjodsebb4hhm2o @f,1 \
3wk6j9dh5ypvv2t5z744y9p1c77pfopcrbbsakht5dioe3w0bt04ni5n16vjqijk7bsai7qpir6g93oq7gtdki4ht3103js4m65uqtl7fvrjat89pts \
128o5k4146f2i78io26jy0e8ebwatqyu5bd87shn6r43aeoxoh3hc1ri7ntyst499po77azxe2jsmn7lmzk2mfiav9rpikbcv1suzjr11lqzlukp2awhq5 \
2a6knw4fowt20gwtwpm3jhro4y6o4bor8lhoqi42bydid4tkzwj83mamhzkrlye5jgcjqyu3qiwqltrk1lx36tb7ye5nb0bthzncmimsa4keian7ech0fq505c @dk,6 -13tajf @2r,1 1l0x85 0 \
-hd7z @kq,1 @dk,6 @bq,2 2v616h @e,1 27u91r @gr,1 @dk,4 0 @v6,3 @dk,2 559h4r @g,1 @dk,4 @lg,8 1kfs7enzvoc5xcyj @lg,3 55hxez @bo,1 @da,4 3 5 @v6,4 @8,2 \
@c,2 1h 2s 1g 2 8ej8kz @kv,2 @v6,3 z5jhf @ks,2 @12z,6 1vgd7 @f,2 168jjp @d8,2 yc2b @fj,1 1 km3jh @d8,2 56pav @c,2 56pbl 0 7 rhc5 @r,1 4 bkxtv @db,2 \
2knf45 @12z,d 3 @s6,3 5kbfi1 @sc,2 5eqlxj @sc,3 @si,7 1c @lv,3 @aq,9 n 0 1 fdy5su 0 1 15fb2p 0 1 w 0 @ab,4 @8e,h u @98,3 @9,3 4 @3,3 3b2ozj 1 gjdgr8 @c,2 \
z @6,2 @c,4 @9,2 @13,e k8wfe5 @38,1 -18mo5v @3v,1 tncx 0 vznxz 0 1orf9 @3j,1 agk5f @a,1 -27vxd 0 o 9 tncx mtjy11 i -6tcbnk9t 71kdm3f4 r 1kitv0v3c63 \
61e42edzq4g 19 gqgdi4mm0rs9z7mf8cxolj714amz3 40qtekusx56ckn1s6abfrrapio4bcow j 6extaurb7540h nvn63v1l8yao s 2x7c6ayobyx5eenp h266apk8ls1ihvk 1a \
-4f0xxgwjpz9mi0kxdkok48tix5zox4xtccl 4jkli88up3bqlrswuf8kg4tzxqq8oa1yu4g t hqt20495hxezd1ayc18z3 oc9zspbq57omu9aj9fzqg8 12 -2rijile0dax03ruj9c0 \
19fce9wn7xinsb184nr5 1b 40ui5jtuamx9nxqcpe0eadghtb38mci06rekjei329 pxijpeyw6y2iibxi6h6cumn2e0ys73tvepvutbu574 1k -hakzb2k2cm23btsqj9c @6,1 13 \
-mi0amhhoo09rvjwnpoeliub0ghip608k5c 1ifo44225452etggf9m4nkexo1r8ffxafhd 1c w3autosmudnj0exaljrovj5i2825d9ldkzoxup6vkueerlgu3lsg0 \
15r4hx6x8rwv8ghv7motxb4aqvk7ipbzr1p1qq946y80rxdorbgo5d 1l 3s0u89gdzsai2l8ql4ytbq4kc6sdbjwkqo @6,1 23 -1eq0znpp9ifjhj48fjrz9fchio6ewg8cy68 0 1d \
9fq60i1kik1f8wjyzuf6iflk3zgjmxj1pyeibuenkab11gotx2netagvsi1a5 2un3zwar5b49zz7o4zwewjido0vaeqkflwgm7rcpexnksbp1k6oxmc3jzdih8e 1m \
-6pc2yjt4bl2iekr07uswqbyh2ypdahgs5qcs8w0 13yh5nkckafg6mpz60q87d5zis7i2pja6rpj2gpn 24 -ecoy33v7o9jz94evnjt3ck1rc4s5qa3i7g6wd1c 0 1n \
92us3vb80pxbtem9s4lotgd69nv627frz26s3agvsy9z7ki0cyckjdnrp6msobt9cl0oo4615u8la0d4vyvq04uevfuo \
jmmm7dss2g5n4vybxc5d6570aa9zl2wvh1bcpl9ou0tk3pjywrwljwrt0rep3p3151sxmmiuek71ia613efe206iabet 1w \
-1a0slj38jvk0iqwan8ymelm2ps5jt59w5k7w20ijhah4eavnft4flsi3k45xegaeyrcoyhchz52mt7t5nf4pwq0pbsjcw \
1mvvum5ec7cgxenuzs0g3ifl0uutyr8qmf3y24rt2i2gob4nwqbpsnqbf2a83b393f5esvvkj7ol4iui3a7a660jiuy8f 25 \
-2uglx5emqmdxdrwv6prwqjy5k0ew9layzkwqumfydc53ov9dzlhvcjpbvodqs8dl0i5yuoqg6ax2981pwxes23wruo @6,1 1x \
-78l4ve0suk4jykrz6qo8x1eh7ycmmegdjlobjilo4m80idpug77187s5yof61fvpimhm9pbttk1iyp8n6gqvcgjcp52kae3d1lut \
97i809auf8aftqwwjyvva66niyzfja8y3eoscas5jrlmqyz0glfo8nq0setl9k7bfuyy445ou57rn89cbvhtmi7w6okd0j2pbmmp 26 \
8byt8g7o6r66qlbo5xsjg0qqyftrafecj48beh58ebhzu5w7ha82lergol8wnd5szmeaexvxboyixipxpds1uyyx61c7p8rbezuo 0 27 \
-4rqb7dbbesvv6owxnrkhl65sb1i3v3qquxnpx4q9551c5ke3l64d1mj844b734gmy1ghsml5u67kfpxlfmbxrwltyu2f91ge7tvn0lpozk0 \
97cbi59c6ildgdcazrzqc2rueagfyswcms8bunkfwqp0g53p25ehv12v3lwz4xe3upocmklwx18ll5vqo6in2fcps7kl4xcflyiwalwpzpt @1y,1 @25,1 12omexm7m6l 58pi12zn9fcw @18,1 \
3dvxxdy78bqbklxvjqio @11,1 10j2jx2v56tsfzctmic2cm6vfec48hyoz7cw @u,1 p09ctpymh5a2vt5cy3puypr65b8x5ouq722gpqf4 @n,1 \
10x7y7icvfs3zlhx7l0jmtc2o3flzjfmkfk2fq2lb8l7bl1wv980fj6g2dpst1exbpm0rp4ueftarfmzjwyyryuk7cfrb4 @j,1 \
11a5o5oijufta47pkclc9si7fk6arv4xbwkye4geq4jihvt3nygs1fst6jyniruxyo02a4wt3y0esyejdogdcm9akrjvsya92oj3ypz4 @f,1",
  "q8hhgm7rjfanugzhwmp17sp615qgqmjoryg7mj2zbm502k9b6ga9wgvssgafdy7o0zdwuvim7y6eewm8lux0j4jsav83cqratonaci75mk8fa2o \
u6n1szmmgl4bvdf91kgnizrqdo89asliwcpriiis8oou271ua4b6fs4hud9jk88kc0we85llgy0kyca1y41mi483cl81opgntp9s3u6a5grwgaqnkn \
1xxds23zslhaszewrq2topo8mwflfqyi97x7dub9vlit2e9me1oj8c91jvh8fmn6wm0lk8rip7ri95wjm8wtglqbtb4pwlz16wtjr1b7d2vy1476wbp0xds 3 5 0 @uo,5 -u7a0t @2x,1 -9wnij \
@6r,1 @v0,4 @uo,4 -3la9br @4,1 @98,2 9 p @uo,4 @96,2 @9a,2 @98,e i60ktf7i6ajggbx av2m1fx6blxd9a8 @98,4 @8y,4 5v 5k @6,2 2p 5k 57 4g 97 b4 1 2 2u 2 8u6eat \
@1ca,5 31bqf @1k,1 2 7p2s61 @ux,4 6 3 @f,5 ok59 tro8w 1 2vm83 @8w,2 62xl7 @c,2 9h857 @l,2 8bzk9 @9e,2 3bzrz @9n,1 7 fbv bwo3k 4 5bew1 @c4,1 1 2d6553 \
@9e,d 7 @jm,6 @8z,6 3 0 @ls,4 1 1i4hwj 1 v @l,3 4h5jh 1 gjdgoq @jd,3 @c,2 p @6,2 c @l,3 @kd,2 5 @9,2 @jp,1b h @r1,3 @c,7 @3o,2 @46,4 @dq,2 9 @6,3 @49,2 9 \
@9,2 9nn6yj @9,2 9wqb9 ntc74 1 1l @6,2 b @r,3 @4f,2 7 @u,5 1 @9,2 @13,4 @5i,3 @1i,6 @1r,9 @3,s 6 @d2,3 2 0 1 8 0 1 ml 0 1 gjdg9s 0 1 3 @d2,2 6 @i,2 @4o,9 \
@1f,k 8yzhw3 @2q,1 -2bl1a3 @2j,1 -1uxbe9 0 11vd4x 0 5zdj 4rgu8 12j9x @7r,1 -cyni1 @a,1 q 9 @c,1 14m3818 i -c4ra4nz3 p2ivmj5s r c8i2scs9hnv kzmtnhajgsg 10 \
-845j3 8e94nsim6ps 19 oa5akjmgyyb19fsiglgzgjhe611nuf 152jantip5iu0ghw9uo04s47hqiowhxts j 19tu34xmy095n wujyya4vdeo s 2o1iz84x0ctqyysb 1b5aklyilgx0sw0 11 \
-zrtgkwewo71 21c8g25oxebd8xs 1a -57gigjuif3mopulha75akxmq2co511511p4v n29l5i4iex8oyvc21n99vizk5d24ivz9mw0 t 25omnl1gi30jn8vu8dnv3j m8n6x98sqkc9bc8lgqsbeo \
12 -5szfpknlcif2y93bdtkui5 etrgm65v5pk67k5qb5uvls 1b 56fg6xebjppjfy8t9w9a7y1f9ddsbre568t9dly205 c8lw5zcn4k5w3682tyxlei1vrjajpzsfu6dgfnx4f3 1k \
-12wp6h3iielwy4hpmo 2hngjq80wrnfu4s9b1 13 -94sa1hdrwftbc25qnk5eoq7uv1hd41qxjzl 2041drl2lwu3bni7cy6uhli4cxp680d12v82 1c \
25kbhe6vq2adz0ysa73bw130rpegex6scn3965fn4m87b6ni8p22zrocg 4wdj27k5b1zmthmlhc4v5cqb5ypgtazz1hjc0r3qzyxtr07j7tgidy9q1 1l \
169r1b9ohur9vd13fw9sucdw2xos4di9z40 1020ovsjayf1ntr3oh3f8sr26gul406ijfm1 23 -obwf4vl8cb094h1ykb159w57icyw2pg5c00 0 1d \
-29sq0gf4fqpem5z06ybgr339m1p282p1b76s3kxymsnbqw0x5re15phalrkoadyeh0c 26vpdcb3mf5uigxiycqzznolgoygx19im5tu8gyoji532t2cznofj528vyeg35j5r1qv 1m \
-3x94vf2tpdziuotuseju4an0evrpx2rjqe8g8s9nv9hiio g4ii8yx5mc4reqcv64oe3uhiitve54px59zzhfddy5xsav 24 -2mu8ovufjig0poe50vnqavwbpbmjmcvy4riw0qb4dn3rvi 0 1n \
1jfit3wgsadoyxlqql6rfe83lqav6nogcijzuhe2c1jwq33bbs7d2iorbdw6ji7rgi5hu5t27yzkllyqpk7i8i0acx5dia0mvsu5fn5s \
4w1bd1ss28i3v0rninrhvujtbroc41ky3dqrbpunqnqvk8gcrhvq4p8zf8p3ylso47kbx6m5e2tn4laxnchdoxvg05plj3r7owi2h3v9 1w \
-uvhg7wtjv1mpcvenzeq2qc1wx1kvl9v5t6puqdoxlft31wz6t2ws9ig1ztp5691ptlc9nwxxfy5uxc9r9wipyxz19gyzcct9yzzkk3r4 \
180bu9g70k4iyr6wvnxvgymybxx310e8iufotxgnxnxpw2436vgxj6b8ut69zng611w2zanjcipes5bqeu4cf8gv01fedrxsx84im9yt9 25 \
-aj2wj1dbe4y3klr60k5y8ceuj03qwg1yl8wtaf9si8o7czhwux0tkrrdlpn9ar2cgzo7pd7l2in1gzk7ndizid7tx14chjd14j2icxs 0 1x \
-kmeq6rp3yrg5lw702f18djfh2jv0w0umkpht6p3efmct5b4r1yuuxfypoyey48zlmck17la9u7krlh9nv2wa12gictm2tvovr7m3z9t9gh1dc1h71 \
misw0tugldoqk0nldfm7um8ok7vdkgaxbcw8z1sfvwc50k79olct9tdb2ew27xvrq5cg4o35l2nfr2y50ozfch1xeo3x5r0u5b0dngp213zbbwdg0 26 \
1kv67gn73udua1f7004hvhfjgz99ekied8aa3bwhgr3wb1m3rgsw0ubybhmjv52qd6e6lbx24cklawn6l6jcpq5s3z1s0abc26wrxm5uu2hfd6mg8 \
1eob01v5jc3snr1h3384znw1j9hplj0okyk0k6v0zqrrba9gcsc1tv32xwfi4zv8hdu10ai73keyqfxmtak7pj2dc608tlxsvtxrupskdkhyghru9 27 \
-21u1rmgb0r7ds6a0wwlvp5ovk14jgnw62fo41n578cjq0cgba56st7w9d2qd7rxhieaybyxoclbnfy87z0hx10jr9l492km79wy59k68dyk0p4wi2m9xqkn4 \
3al9ow4jioz4wggmp470zfnbnvfqgorcpbcv3kxferttlmwuct6hbfp82zea0pbc36vigynjzkskmh5kunaiirkkqol5toy14dt2gfeey45cl52sct793qxz a5it0b @2l,1 vxfyelnqr \
7go455cjpyww @18,1 ry17k926mvc6px2lts @11,1 8ownyudjvtpxy6zm0daxgzwdpuv36ajq0hs0 @u,1 7filuegwiek0textlvk1926nw2158o16ev5jsl2h2sln0n4 @n,1 \
qxnw1a5br8k5p8oi9longosp6w6dvenzvt4vtp5g6e75z17row114a08ps6b097tru4ozxfuc88d3v34ycvatd15xemj3qy1zvgg89se8 \
5mp807gm5cf6n05wccwjynk651yue42qbu828rg3yz31951tf5c7bgcbrlq0jzgxxjc4160se9nuxrqj968uu49hco0zafr7jbr3ev69i9zttz3d \
l3wshvdrtrop5be0s0y8au4jpvwy8ncxszkc5qpqf1o9fycq0jmxq5alxvjqb51ebokl729b2y7noowgu6aucaa172akzgklll6s2is9qtneacu928 \
3r281cl68ag0kyqxuls04ctka6sx5075gtxnf2u2jtoypn3ekl8dq0vq7eb9estwrmtw1bgtriojhljcqwiz3defme03mter9zq3spjf0uq3c2s6al99d9oov \
9sx77rm1oqlxqh2u5iucng88115ypkhim9r5qj07wdtdla9jr1415vkenf1hnc09j44yed7qxhfhxcngdo94xvg3sj5zmv81s7cmy1lg7iq3g544l8yayyr3jxmo0 \
1qx0gwhptl7o4s2036nukpon3xxp9dibzyb104jrv0lnf2xhyxl9q7cfb8hmsnc6b71c7je8wwiajpcprjcg6uw4z45ulr2rnnsd5q8nia2yybl3c4yuhlcfxj35de5 \
3r5dw32wo0ejp8j61559sug3cc3po6klo75tgw03dy9u4ktdkkvs3cc171o0gq86w8snnj24dyhyumzshksmpd38o5jameiblgd21qagk3o2sz0vh539tehpp8p84xmlcao 5v 5k 0 @1hy,3 -1 0 \
1vq227 0 w8bhn @16y,3 0 1 -br28un @c,1 4mwuf @3b,1 44opep @4,1 4p6oqn @14,1 ycp uv4 @dg,2 jkagd @1i4,3 @18a,2 4xs8q3 @6,1 -7zwl8p @e,1 -cebwql @4,1 \
-7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 8hpa6je2ndveugca1 @4,1 2xq8qshidcmjnqsxx \
@7,1 cscwyz @g,1 @da,4 @dk,4 1 2 @a,4 2v 5k 11 2 aay1gh @d5,5 24hk5 @dk,2 huw6cb @9,4 @mv,4 40339 @8h,2 qcslt @c,2 3q5ib @8h,2 2ujox @dn,2 123bn3 @9,2 \
123bjf 0 7 apl7 @de,1 4 16zl3r @f,2 257fn evu4g @dh,c c @mj,3 3 0 1 89oqgm @ms,2 9 @9,5 @l,5 14 @1qf,6 29f2w 8dvob 1 c2sq8c @9,5 @l,5 v @1pu,3 fy00u1 0 1 \
74hd8 @182,2 @9,2 lair3r @28,1 -15j2at @21,1 -4d89f @4,1 17rnpx 0 nrgxj 0 bfodj 0 -e0zpx 0 o 9 -1ger5 fsby7i i -4pqaq0c1 9qtlk6o0 r se302dexjsh \
1cycen84ys00 19 mce0e6ra0xwl3r4lo5y25jrar3r0j 57qupszajsa24ivnnblmpk3cwty5w00 j 3rb75kyxii4wv ho8bbgu57bog s 65jt7koqdsxp7pkp5 jq8p0xvo985c1w5c 1a \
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
9b3bla9crtsufbauipzy4ubk3r21cgjgvxuwmqi8yl5mtu1eqgtd7wagseneu7y56g62i9t8pzyjca1x00fftajq09c3ptynvscnjfrbfunvps67kt5qjydc0 @7z,6 -4mwuf @7n,1 1jfev3 @4,1 \
14pwp @5i,1 @7z,6 1 0 5gehl ntc74 8r6t97 @6,1 @7z,4 0 1 @7z,4 7ga0d tro8w @7z,4 @lj,8 39r2d8bgdrz5t1yp 2ewkwbjdekvey29s @lj,2 67bckl @6x,1 @7p,4 fv m8 5v \
5k @1px,4 @c,2 2v 5k 1i 2 g2dg2z @7z,5 3gum3 @1g7,2 3lgbmx 0 @7z,7 jqdj @kv,2 bzvwh @82,2 7nvzl @o,2 ws8z @hg,2 405kr @gv,2 k0s3x @9,1 7 1lxab @1pr,2 \
2btil3 @f,2 2btk6l 0 @1px,e @75,5 3cm556 0 1 d6rbs6 0 @ld,4 @fp,8 19 @x,6 @v0,6 h 0 1 ti 0 1 gjdg2v @h4,5 @v0,k s @1q9,7 @1ql,2 @r,3 5ke7e1 @c,2 2qqtdn \
@1rc,5 @i,4 @1r0,a 8amedv @3h,1 -29gfst @3g,1 -3segr 0 4wvl3 @6h,1 fvprl @6,1 5p1nh @a,1 -ee09 @6j,1 o 9 @c,1 11u4mpm i -26lwd499 3c47udvk r 1tzfcy60pxll \
4cfs1zeeoq9s 19 1ve9n6ojvw56j4b3f878exwe26c009 gnypjk9l9s2o8otopmzbp7lmdtztkow j u9msfehe14e6f 327d4lbtdt0ps s 4gtyvy43by0enquzx ki58xal0v94orpfk 1a \
-2g7wurwejf3miufwi88j70wyijmpe8vq48h9 26mwclexl5s19e8npghogowvgjg1mibkx1ts t pfn6axi8u3wnafszvlef99 gv462uhtss2tv1uwh2xb8u8 12 -di5kvpo7bcw21srydc \
2tyzw8bzetwyej8yxih 1b gq093xda0pwz0cyumgif7tzrcotkoab5gmxyxkxxr 20rfcvzz2r2dp2qxuz8gaqwwe2ouopygkdaoqbtv38 1k -14t098ixwjiosdyeigw @6,1 13 \
-54nxl1g4z5u0qeup94al84701fpmqysdukg cwkqt8r36nbm6zoudh8fs8t9b08twdfu4oh 1c 6v2nnn4ygnx5taauxcfm4bfd57uhtrp46k2lic9djvnwp55kbh3io0 \
9wcdixpu0npwu72jwxa4jiwnkq8hed3c1cvsqb2oh413qe04ppbs0h 1l ym0jk21z6x80912zd358914teif34f3ls0 @6,1 23 -nij5tsrl34pcq66cxuipd4mlo8hscjd5hc \
rbt3u5tu1de0eszo34qc8zlq24r650xjc1 1d lc0ftnpvj1evvfwl69lcsas6y1hzs1pc6krhy4hshnlphhdqz2fqtgf1gypgvp \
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
1b1wnghcimnit8cwsp7m5xq8umvjfg7t3vuh8e7q3xus4n36st1puwzj05sjalxps0atsu5bozpfu1tcgpv7whpgwjaouej2vy6pjjdr5u8h8f83swz7iqkg @ul,4 -9nx6mx @2r,1 -gdd15 @6z,1 \
-24ene5 @4,1 -jeej @1pl,5 -132zwj @7c,2 @a,1 -d9kqj @74,1 26spbb @g,1 @9c,2 @9g,2 0 @1pl,3 @9g,2 @9e,e 1wdmj93whjrvmyql @145,3 @9e,2 @94,4 @hd,4 1b 2s \
@9o,4 2p 5k 28 2 1ex96t @145,4 4 ufhdn @1hj,2 5etrz3 @gj,2 2t @8t,2 @c,3 ce873 @8t,2 4cniz @95,2 2q8s5 @f,2 h0qrj @9,2 fifct @6,2 67db5 @c,1 b 28p8br \
@9,2 28p2mp 0 2 1 @1hg,d 9 @13q,6 @8t,9 8 0 1 r 0 1 174ykp 0 1 fc8ia4 0 @1ha,4 a @9z,5 @ul,9 @rc,n q @c,9 @wr,9 c 0 1 11 0 1 gjdgp2 0 1 4z 0 1 u 0 @1js,4 \
@1j7,6 @rx,t @3,3 d @tf,6 7 0 1 153n7m @t9,2 atv8uq @c,3 @6,2 @16e,h @3,3 29c8c9 @5q,1 -24cbij @5p,1 -2k4vib 0 apbhb @6t,1 1xerr @bm,1 54y5x @63,1 -cntxt \
@a,1 k 9 @c,1 r2ss20 i -natsd3p 1e56mmdc r 19htmzxvmx3b 22mwegfmhxxc j 105t12g03 n8v3joqns s -20083wb8a0a2x ylm8ozq9b36kg t 14yb7lt3q7vkbcgbfvdf3 \
15dnikdktgz9cd8auk3gg 12 -yl06zikzm6wdlc0 6y7d2w7vkpyqwnhp 1k -130xt13c5lme4un4 0 13 8m16wagd78688tn6tf8f07ue2wr87shs 3f3dx4zqsm5mlazn4uuc71r7df4wdosl7 \
1l l21171ntc8mpkdllal6pcg4y42j7kpa8 0 23 -16pubppvowfffwex5d2d1mefqh4qmqp6o 0 1d -16drzfk7jmu1ftwr1g5nl8i7tbc7aazx1w224l \
3o80dv20mqib7kfuyy96uitojgus2byp954jmp 1m -ffmp75b8s7raa2qpxcpdw0btorisys87q8ydc 0 24 ag7ywo6wcfc4gntcnk4mzs3ywxq57uxx2vb40 0 1n \
-byg3wqp6omtb7dnla5doonxqvuw0u9q78xfnqfvs0 a1zutxxsm8iv9mg1zk79a7o1wm7cf70dbslyytf607 1w -1qiihfqhbsvltoh0za86j6t1ouvnz8wd4l005o3ifq7 \
4gvxpb30pvsdw9z4vsz84jeouhv9ir45x8prjh2qo34 25 -1ruakssjbybc5b1fajsle057bzzv8wq38hhxvpvr4p5 0 1x -rt5f12y6255celhoei477ib6vhw9dmg7udj317n2l4agm1c0q86m \
tvi16oqtxbu4n9fc6sr9gqe4lnyqi46flyhvld9s93n9s9z8a16p 26 xikj2i4cutds75gy8k0chv390buv4j2i5nn5g34b0m8zmgwo9ko0 0 27 \
-ok6npe33bi0k1ha3ys4xmzhzdd4ofcnof31y1i06iwc6lbuemkkodrykcprh 13hyr1l5ur0n90c2ngtpwl48fezu8t1z64pj2ssq4ief43rqz3v7ft21v17rp 3duli9 @1x,1 46mvljkn \
ovmsth7hzb40 @18,1 tnwzss9fc68g1o1s a9a5rez8dugvrwyxekj0l59m49ep52drl 1cik1cngh364iby468bjdleqc06tkmibcw @x,1 1kjr17qip6v33ccrm840nofs6enlbpfe1dffrwg \
@q,1 3so47sz7fp3nk9k5ea6pxew328l2c4ecigpkndilp5s @j,1 24e9xoba1qehpz74d3yzn8yoxdvvo9e8ilno4u3r2qgj3dnhlwfuv4 \
7we5eptyy7bulo0j3d56img32zyuk7lfmji7rcy0wha80r5e7z1hk7lz08r5 k6booeuc7qh856xsvszqwnlgb9a25o6bi78qmd8i92t7yi3xllpl5tftmw8f277k \
ryaycudmsas16eh0l4s3krrus6sw1tqoebqnwsozdbz4w8nmbjqre8761e6ul81k2n3 1o0onydaii1a5lylgyzruy1gt2qcw36tmi22zw7kptfjvitcwmpg3a0ryp9q6ih9ql20fx8g @km,4 \
-dmhhdz @2d,1 2hza9 @ay,1 1enn3 bwo3k u4e13 @rf,3 0 @2aj,3 2kbfjr @e,1 4k1sxh 0 i9mup tro8w @km,4 com1x @i,1 @km,4 5x20av @g,1 -7ymlar @8,1 -646twr 0 \
@1sx,8 5t55l3txnl00k97t 40fmvtgaiiq7jlz4 @1sx,2 1ngy1d @1a,1 @sl,8 2v @165,5 1h 2s 2m 2 2mvjq7 @b8,5 xi0h @fz,1 2 10pqer @d1,2 @km,6 45wsn @i,2 e4x1b \
@az,2 ewcv @kj,2 95gb @aq,2 126arx @b2,2 3tfj7 @162,2 6ylf @162,2 49olv @f,2 lcbhb @o,1 @km,c 6 @11q,7 @13e,8 b @6,2 h @c,2 g1sz3v @6,2 hkhpf 0 1 1f @o,3 \
@26,2 @13w,4 @138,1d i @2ay,9 3 @v0,3 @6,2 6 0 1 i 0 1 cbsnh5 @c,2 23senv @c,2 s 0 @1px,4 @vo,4 @2bs,5 @x,3 @1iv,4 @1l,6 @2bj,a @3,o c @mv,3 5 0 1 p \
@nm,2 2r88t3 @2ed,2 5 @6,2 5 @na,3 @2ej,j @3,9 kjqm01 @4q,1 -9fja9 @7p,1 pffod @53,1 1bzfmr @6,1 ok7kd 0 btsqd 0 -3ooh 4rgu8 o 9 pffod mx4a59 i -17etnyhb \
2cvzuws0 r 2uvqkj7qund 59iz989f3uo 19 cw7uhavfv55frh9elgtk0azt3d1 1d7jcae8smmrz8nckscloa704tq80 j 79pppy1t7498x 1slsolz968568 s i5ri0cp0eezbs349 \
306iu0ga4tkqxs34 1a -sp1dco4l0ndwbwjsecjed6arew3ry1a43 11g8vay46c7eqzijzbgoyhpqyc2tcnh0xs t kbm7g7s0sinpvp8pusump3 6vdi9sa3qftid3uu0fayjhs 12 \
-3efs0w26kjzh1ouw14w 98e9l81j46gt90nynzz 1b 2ishq97oo90itb0nztti3vamkavi7u85x4e3kzo9 5cor2jeynms42paj7dv4u9a2t0k4fgtyipeju21s 1k -3wxwco89s1ki72kxcow \
@6,1 13 -170d9x7z6o879fo05i7rrjdzcvuhr1xf08w 8wkucw7d9o3lj7wh8aetrwiz3mpvm3pz3ht 1c 8n66jvaptxzmhap1zrmwx7h5xl0zbajnypx2fr1i68ag36mqj8fl \
hc9q27m9msrds5vuxm0efd8297lpc9m0p8mdlvpd1pc7plksbgf5 1l a6m3efi4gv1ui6eqk3mzazk11jgq79faio @6,1 23 -67hc4vvnenjghsauv3a9dnjplsfc0f86h34 0 1d \
-101uoaq89k5cw0h7evtp0jzreflilhfvfbjkgmhqf3udr73l46ekfqalcb1z 64c0kae8pxsa9mtmeoxb81wcfaylunvzzhc37mqy7h20yr62rx65yxcrposao 1m \
-o641a4416wt0jgq2rqftoj4ra3tj6afnj2g8hs 2u42in804gbayf8s5lyeoqkq9ftrxedsl20vibf 24 -ug62wcpn6bqk6vs45rxwbs9o7qv4lpfjvvddurk \
5a1kop7w8ad1e2dcefv1c1gkvkgez5ro76rmn38x 1n 97qydw9ecd3bj0v1nwifwm039lftqy1vlvqfydyw4ae7o60h18j7u5cv5wqtrplnll93i6udzwn0gclsezshvg3cw \
saz9s5hwy2mysv6tpmd4hfcftcq14bfqdt09471k9jbj221cwus5pjacdp3byoohxwf5istb1efnyz8g6a2nhih37 1w \
-jbx4k8fklwyqi4bf50hf7hne220x5ip728oq3cgfsqcpgc9pkariv3w4b27dpr6gyku8fyybjxa08jt1i2xusucqo 0 25",
  "-1f9esqellrfd1zsvo56osddb9ss7f63ghnypxnrj16c0ysoy4kwxt1m7wfcdm261qn0avqz70l3d0ncklxmjym8 0 1x \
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
8uglc8d5qgzshrc0jytma1vbgnqqbynh69zx1yrygkeklb1vhqudvuc9zmcrmdefe0nblij6emppj31sekac0yhws95wg2r0q78gaom299a6e2rhmo @cq,6 @2n9,2 17z7lp 0 -4977 bwo3k \
@cq,6 -2hza9 @8t,1 yf1m9 @4,1 8b7501 @xc,b 23vfod @3r,1 @cq,1 0 @cq,2 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf \
9m6cnv4zsomv1ts 53wjxqyjiduzmob 3ugxv59749uqtj4 1izrb9ovcd1r0bx 3j2yaab8l7r1lua ovy7cz @u,1 @xc,8 2v 0 @o8,4 @cq,4 hc641d @xc,5 agsu3 @ny,2 1bztyd @1s6,8 \
29j6x @ak,2 1gah4d @l,2 8usx5 0 1 aj3ij @an,2 atanv 0 1 5encx @2n9,2 1dkq7 @1s6,2 2br0th @i,2 46qdp tro8w @cq,c 4 @ny,3 4 0 @24k,4 gjdguq 0 1 1l 0 @nj,7 \
@lg,w @15n,4 @c,6 @10,4 @15t,2 5 @f,2 4 @6,2 12 @6,2 2j 0 1 gjdgrb 0 @yo,4 j @23,5 2 @l,2 4 @16,3 @6,2 @16,4 @9,2 @23w,12 e @b8,7 @2qo,5 3 @bq,2 f 0 1 \
r9phd @c5,2 zz9nu @2rr,3 @f,2 d @2s3,5 @1nd,4 @ce,6 @1f,6 @ck,m @3,6 gopkb5 @6q,1 -22olz7 0 181o9t 0 1j946f 0 42ja3 @74,1 1637b @jw,1 -qubp @4,1 o 9 @c,1 \
120x698 i -ghttcam9 nh0h70xs r 9p8deuun9y7 p5ktje6f5kw 19 253i9fjz1no1lwrlx5x1iivzg29j 8i5klf4wqnfoe2ztmy1rmz97g62gw j iqhx6dzkotqyz 3mmvzoprq4q00 s \
6s2tre1hqa3do7hgt 1mbzf2t9tae7fmo00 1a -dkiu6eydl4w2nrty3suto9k42f9eaier5 ka8mmfn53v8nt5c9fublysh3ud7r3jc00 t ffepr8oy935p9cs0n28tjt \
b0ln6p0ew5fkvyigxsk527o 12 -c5ndr6vujdpdy9ngg00 2qoqg7cj0tmvxrc8wxwn 1b q4rw1fqittu0371yuvtnlkrm7zg2joppkuzkvl4d \
2z9jrj1k6wa2sy7scfbbqsuwguoj9ssh8ej21ybyc 1k -131kjz0q2xjpky2brpc0 @6,1 13 -2ig4g706ovpy5nx7nnkulrb1tj2dhr8mz9c 6e1jidsl1zc0j0wym0jdvdxxu302sfeymip 1c \
2qnbsasm9ji3h0z0vpahje5wj01nc051qn5g0slrrkzp83pc5egjk 3svn0802k5j04m96o2lr2feutu7uw7hbd7ec1hhwxcnnxhf53vq6z 1l 530p3jgsnt59idbhw0tk7qek0tfxxpep3i8 \
1yagym7qflso5ta2kq5x8l9dc6x0uopkkvpn 23 -1pi98ycn6ey0o25woie796d84ao44tbkyi2o 0 1d 1nxzuxyez920atvacmhikp3yueu0a0nmyhj3pugovkrazyg1kxhmmpmlgdu7 \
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
15ajblk5txplo6uuulw2ih5t9nn3xe8munk0db4ifpzes4wtlfsnr5911698lng0pmoqjdptzlpzu36vo1gv51994i5r7f5lxfa9oqdxltje067ly4nrpc @10o,4 -j8r6zr @31,1 -gaqvb @fr,1 \
-2chqs3 @q,1 -2iax9 @2x,1 @10o,4 -254h17 @a,1 -5wstn @8,1 -1sfpmx @g,1 egwu5 tro8w @10o,a @cq,e 2zh34kswwu6g84b @4,1 @cq,4 @10o,6 @2q9,4 @381,6 1c 2 \
5bzv8b @cq,5 ed7m3 @cq,2 1c21o3 @24h,2 12ml3 tro8w 6 2f53h @f,5 boc55 @6,2 2smgb @1hy,2 61fa9 @6,2 wyc3 @p7,2 1bjhs5 @6,2 1bjc3h 0 b 28wuvx 0 1 g6qlp \
@2i7,2 jbah evu4g @10r,c c @24h,9 6 0 1 844nvg 0 1 8f8t1i 0 @2cp,i 11 @198,9 2 @9b,2 gjdgtn @c,2 t @6,2 @u,4 @lp,d n 6gst51 @nm,2 a2knsn @1c,7 ah3473 \
@32,1 -25252v 0 -2b7pwh 0 lujn9 @57,1 3ds95 @8s,1 1nzot @4,1 -qqwq7 @c,1 m 9 @c,1 pfzy60 i -2fultft7 58h6af40 r 372qq22n33p 4obkrgrwdmo 10 -k9ml18fy4d \
bosxwnxqy2o0 j 254fmteefg5z3 31b4qzo3yehs s 85xv2sxx6hsi8b79 84uxwk656uthse8 11 -tufd76e0egchqig5 29clf1lpfwk6xvy8 t 5blvvpuajiaffnor1r8i93 \
651dk7fpbpjuzl4m0i1ogw 12 1fwy00llgc5l67lvpbul5w5 5475au733rajtnlucf1ee2o 1k -kye9jnz1zan241v8xs 1pvk0ua6a0v8b9quwi3 13 \
iv1mb22ai684w7l53aibf3mrxrh1305n8n 433vbtn24ztasb15nkajfbl0mvpjmo8ntw6 1l 28zyrua5xxmvaluwri1lee3op8fne4vd34 oin7yxuctyvspu6xxdr8jxi3ta99s1fyzd 23 \
-8meztxoy7go9wyrkmjq0eis1wmxscbsnb4 0 1d -7xecbtzeozvrhcrpy4ob9ppepoumklqe0kmxxnob2y0chs 3njnol1bxhskejq449cnez9dbo3za5vf0qt1y8htgcteyv 1m \
7rvxsdcfiguwqw1f3bgbirqn20qntexgy2tqcn0ao3wj7k aymz1r3zshdp7n6ccs1y8xs3z0bxuhm928f5uphgd2g8wl 24 6gtfrkx1edptjqrgu7n9bc03j250qb1zd621mixfvz6ef4 @6,1 1n \
2irz0ska3x7py99liqe0rwor9bt7s4wzv0ybwgrfjj23oum1dts 7qxvmgaexfnwmrudialel3a5gckdsf7jk5zdxn6wxbe79zbj6jf 1w \
-1uwarep0egqr4s53u8hosoizhwdi6lu80k74vfv4pw2v6fyewro 2kzajhfgz57yvla4i3j4v13dtg6slh2iipzsn7qaz3sqfbrue6h 25 \
-gzeny5je284i3dk0n4vigmrzl68yh58qf9wm545owkwa41r4q 0 1x -4cws0bsmqgg1q4elvrxv1bhfhte9rl93kclyh7rnl4z25i2q8v6agpglyv9y9 \
4vcona2daz9ai4bn2cct8mg7oavmthq4w3cjfkilhkrimupqwxbrvavzi0yoq 26 2roh17j8lbfk598pzn5gsdk8adm41i4dgjlt4b7am7p598bmvdaeoixf5gps0 \
2focbn16nhmn925tj66emb83u5fteqv2g1o9ps9aqsdrbfcvggnvxnfzr0hcd 27 -47x4vtjg8ub129lecz0aq73niz1b0v8u4oc9219ptlrqwv63p57fu567crzdsijzbd40 \
6yxim1p4whx40ncfay09lhxtg1l2zt7ljbr8e59k0t3grwdwxj8lr4jynrsv9i7039pd mwecr tro8w 4x2ww7duvz ndlvtbvhw5c0 @15,1 fhydv1d4kl92bomdhj4 \
21jxnwtj2hwne5ikts59pnsibfurtc4bwy3 5rbr6tt3r7dpcc498dzea6ei568sccryj28 @r,1 b88s9182lhmvd4ihl91632ibd312d36waglo2do31dod0jk @n,1 \
1ofj4f1fiyw2ffvd4gw7fujgk7tn6cntbyzdf0m45xarxm4jadj4 @g,1 c9ih4s4b8qn0nhkabz2nllx7zzvimcgsuwdqixrvekkfm940la32wjpclkh5q80 @f,1 \
ii4eq62i5h0x64kgsi8ethtvcn3kp9sclsrg1hnnzvpf6y8k3rb3fmnqsrmqilzwfycfqneo 37e9o3tvrr87obkdfjshpf9x9bkwwo6jtdcsk4gept20jcglujt1bksfwd6128b7ras6jendm89 \
6mb1x6ucpg4cavbvc4s19uopjcw11ryiiit45ipq3osn6hjagsxg5clsl7jkl5eoelb1rlgndvjrqf4 @lg,4 @2r3,4 2tl33b 0 z4jez @5u,1 @lg,4 @2r3,4 2rx3dx 0 48zwr 5yc1s @8o,2 \
9 p 1dcvuv @y6,3 @8y,2 swx33 @7f,1 -6wbum1 @8,1 -aa72k5 @y,1 @y6,8 8dhtv81y1usaso71t @2r3,3 5m218t @16,3 @le,4 @2r3,4 @a,4 1h 2s 3b 2 9a3hhr @8b,4 3 \
@1z2,4 0 2 iqf5cr 0 1 97g1 9awbs 6 llr55 @8t,5 gmwtt @6,2 2m8t3 @98,2 8sx7 @2r6,2 o1zlz @9,2 dgemb @ly,2 1htp51 @1a5,2 9cfb @f,1 4 5bi91 @x0,2 16k6xn \
@1jy,2 43b3r @1s0,2 @1j1,d gjdgxx @c,7 @2r3,9 g 0 1 3 13owbv 1 94 @o,2 3b2owa 3b2ozl 1 t 5ighnb 1 v @9,2 @i,3 2 @c,2 7 @16,3 @6,2 4 @6,3 @l,2 @1c,4 @9,2 \
@2r9,1h @3,3 3 1 gjdgxu 5 @f,a 89oqgx 1 1 5ighna 1 1 2r88tn 1 5 @9,2 7 @9,2 1z @r,1 1 5igh9x @6,2 ah 0 1 2h @9,2 b @9,2 h @6,2 @o,4 @6,3 0 1 2 @16,6 \
@1f,6 @1r,9 @r,2 @3f,18 2 @dt,3 h 0 1 5ighmr @e5,3 @ny,3 @103,9 @r,3 @nm,p 3k18l5 @ag,1 -27c81b @8v,1 3aaap @4,1 18a8d9 @4,1 gqgsb 0 aanp @i8,1 -qp87n \
@25q,3 gffhh 14aklwa i -cqly9g59 ovexyla8 r b7qm9th7vjqt iidtduks229s 10 -441myudlhkp 0 19 1k1f98l922uupa51x3pwey6vk05ar jnq65gltyd5nto7tcekw5kdx6h91q8 j \
2fdt11wz4iucf iv8c4wqj4l28 s dr4tz6i2rk5uay1jj 1y7hbagwvjn6na2gw 11 -9o2n67smja54r0qrz 5umfxveqmmxjxu7eo 1a -1wgux1ast17k5iiiwqxo1ceh27509vhu0yl \
5dv5ezok7cau56snab1g68dkh9i3lj9u9kw t vhnjuhhwgo9c92fkjs7mzcf 1fxstes34my5orq6kog1m55s 12 7dmn42cb9errgj6ticvcoe1 jh6b11j68lt4sebgr60lsxo 1b \
1k30u6t6ybefzwzj1vrlcxybz17l92519421fnxh39 9yjqcxa481sysmpot6agr065vt178cszq06g7bc5yg 1k -e45vr4fqpxnto459xq8 yw7vgdlvne4c4c1gwrd 13 \
16ftrce9lavyckmby6og3lbvxnv7j62wetbym 4xjqt2tct999rkjwl19t85i2a80jyzcf9qpg1 1c 4fnt4ooau9qk4exl87tba5wrjpnmtu639813m1x8gqnqoi6b8uge4w0 \
3s6noml4iina22u5mpj59lqibdgsk6d2enzx7mp4ub75l98dga88c241 1l czjyrw1u377c9u8b5xoqv1zgvte2ntbyuww0 @6,1 23 -1tw2i961k7f1ycn7zx3ffif2mgzmqcw1r3cao 0 1d \
-j7n0you2vrwl0rc768qaxr58ywrkkwa13mo5o4xo0jjhonk2jaw38ttu2u0lu446bmq f3fvhees49yv3jqceefbf99qbmwkzuzmc3fb6gp23n8mrntyok66peu4a7t8xl5mrel 1m \
17ctt2dl1936b4mplkaabxq2o58dcjjfj5b05yccndnw6zd4 3xp7cehp3uxsnwdsltjl1et5bx40xpfp2kls8tbqf55dtt2x 24 19fdv3leokz9lrwe67dtuf86zo57v0sfrieg4emzr5cr981s \
1b8eg4twdab9jyslj9uj0gxprz1cb8h8cuv9exrwt1pslxoz 1n gpg3m5vah5ja09vbe14qatnerp8dmrkky33n4viq83o9z8buraqd43lwk56i1j1npcsrjx4p6hm8gceomvr7ympq5gglpn1uha8 \
1fd8ri7mteyioez7h39h1jchnmx1u1cgwc66szwbwk7umalcc3m0suthfe9ru0x522xk9fmlbk3azpajc8obr7oebf01eiryr6xj 1w \
-zcavn12lv16azz7blbzdcwrnsxz44hxksxmxjzzi44avrodl0hf5km5fshyd81krx76pq8su7k4iwh3hq5r027w5fx6saj39edc 0 25 \
-4peipi73a358ldav384bd3g1w2ad8gdvw78r8li8j3ukn80leam8t6ejsjvdhn76tkb1a3yco0c3in145kc91unozowlyt79c 0 1x \
-15lf8hivxqpzzz43mvnau3saumv1pcmwnvefa31r11qqgmf6d0e7a5eu4x1ztlz12upq4z012owm4jwyxmbq7u2gakpdqrm4n16q8vb2d12e8 \
1b17htmd8u90hrtgnom39oet7wfm39wmeb2clac24lvc07od97s2z02h9b9jhozipyjb1oenwfkowxl46xg6sz5hub0pll8hst99in650wzl5 26 \
1ecv1ggx1jumrxahmhht1mv0cuod1yosmv6dsq5wy8zalept60zmwo73ahg2b3234v5tsmdaov2ky77yoyhfbc1nljhe0t0cfb0vnh5w8w2o0 0 27 \
-27nka0gosa9vqichutwn8e9cpsgrzmk0hr9ck4e9j184838vy45etm9x1v3nh9nwsstd05r7dfrfebmgfk07oynasfwfyzkmhzebe9r9x61nhxlxvr40 \
3n0nyh70fje7dggz9p8ozh5yq2ovqpgeodzrlrwtwhwqyo5ofji9o5y37sh4o0xichzjjb5wq358q5ztf1gbw536aelwsdzurgfzimy9k9yjcu66w1wt k5aay5 @29,1 cqhbsihwplf \
110rmrp5k44jk 2wonmd4tmy6d0d04eqa3 qr2iqdxtzmzuz6t13qww @11,1 dj63vtynqj7xz8dim54whc9lxk8cph1rqgwsg @u,1 \
393emfju18d8f63jq0lf8br52ueh0iud0mh7iibqiygascmbk @q,1 \
oaptv0excyf2fzbq08pf7ibatwdpi0hlengbe541af4fgmobm515ik2as51viiovlklf8nsz7uya064ieijo0k6epshg0tf0x4ao @j,1 \
9qip54x20gfnebija3hu48eg15vdzs76ku7o5606q9u16up43kamcr80g2ohxkh67e3gk8mbzet2bdzq0m5ynmicya7jxc83wrcucfatvrew3p4w @f,1 \
9xc79xjj3qe8e0rtsselh92qmktqh9bx1hz0k8tfaw54zqw6f6osjviuucqozvo7u5cqx4gfjwnfbmjh41vsgln4le0g0joekn4a1cqqqpf71hh9l2jqje2o \
cu7ze1soqugka14hdlefofpybjiu6sprr2s4du3ixzwayqvfh4bu0sziam72fxc0auqts4jg5nqtl94rwzfe45aidfzjksupnjdz5wi9insmnewvh5z7ld4j9sj \
rnf0gw92tjuh0tp238nh437wcz5y7olsyw42vackawf9ae3bn6q41ev9fctvnesi4a6579gmcfpfqejofuz1epb19uogroibhirtqm4feflyyxoql9i6tp4uac26vpc @ez,6 @2si,2 227xnb @4,1 \
xycmv @1wl,3 0 @2si,5 2e8inx @e,1 5cl87t 0 @ez,4 yqz8j @3nu,5 1kallf @o,1 @ez,4 @1od,8 3g0cqehczemep0ux @1xr,3 qpitxf @10f,3 @2si,4 @1xr,4 @36a,4 1h 2s \
2u 0 @1ab,2 2 71e7qh @109,2 @1o7,2 6 82gob @2eg,2 @2ja,3 2c3ir @3ed,5 xopv @i,2 2a0r03 @eq,2 9d8ux 0 1 4tjed @et,2 lzf25 @9,2 13kjx tro8w 7 1btsd @1xu,2 \
1acrkn 0 1 n6evn @f,2 @2u,2 3 @2sr,c 3 gjdgxm 1 8vjw3p 0 1 jp978 16iymz 1 b @9,2 2 89oqgt @o,8 @c,2 @7z,h 10 @aq,a @bb,5 @en,4 @ct,2 d @l,2 z 0 1 4j @i,2 \
2r88qc @c,2 6j @c,2 v 0 @1ny,4 4 @x,3 @f,2 @cn,j @ck,14 9 @139,6 @136,c 1a @6,2 4aycv5 @6,2 3mie71 @6,2 k @6,2 2 1u5hvr 1 a @9,2 @136,1h @3,3 kw9ibj \
@75,1 -6adp 15v1h 1mj1p @7i,1 63twb @mg,1 6cgrv @8,1 1xwhl @6,1 -3vmnd @dk,3 1mj1p ngz1gt i -5phpztlf 5smvh1ds r 5vumbsq4xb mcx4zag1kw 10 40wgkh18or \
25mv2aj9phj4 19 1nre3wkl6s5jclymgvqxbhxy3ncrcf kocs99jmofegxhovwx2avf9jxvqx6gw j 5685dh24mi6s7 izbtsqwyzd8g s 1cffb2ovwo8zmmh 7bmo9v9txv7ta8 11 \
-23g1h6tybokp9j29 3j4wnfbxosyynegw 1a -248ncgt422c75fph3h4v3u2gboedldammgl 2xzw82ir8fqjjtpzeucyhkgrzartmod8ikg t gf70tvjx1attg9tu8qlu1 \
fdfnuiwsed0rgaqb7px34w 12 3de0kfmn9k7u5lnik5li0ah 1hdndsznulv7nbl9cxszvvz4 1b 4g2zams2kx4416bzym9kzztrzg0hq2zd87idju9f \
138ws2oqtb1s05uek7rn32jwg42ujq5t3is6tuiwk 1k -j7xuumxmdmy04khn9c 1fn47cy1wov2tlc6zo1 13 ed210bkc04zrpqr5ew3w2w1gamh3wkdf35 \
1ffe2mndkf8xx2nijtpu9c1ryt5oirmoljx 1c dxeo0gks4j71vk480opp4pouj82d98usrmuamrghsw5k12yzzpc sn1knuxy2l744m27p6is2lax5ap6c4lsbkwgemc0bqteephq885 1l \
23fkg0a6qnect6elrdks1a0tzpl6b6kg pe23csbssx7qhonh5hwfb0cbr6vlwa1p 23 -czkzarb3hl6xvq2hxdsswfvh4od99xdkw et77ygivsvdigbdp07fwxf76uv0frtuzl 1d \
-1lbt5acf3obgz6hpf7hwkcgkpkz5zzwzpq727x12818hc6wxe878pdumgsrytwitl 22y0dbmboeqlu3vue68lo679frudam06podrll2t9hpq170s4fnmxy9cbrhi66bve 1m \
krrstbl9ps9vp3twyifo5q7zo2gy0mbge2c4hovh0thu 1ycl1czwimxrb5tnnjmjgdjopms1x2juax1gr2t0fd791 24 xbu4va53bznp8x40w3bn87zjpsobyre65mmwm0qpu3ms 0 1n \
35iwxqzk299go04df6q20740xeouvi4q957vgyt3cqoqbgy5hbuqcwhtds7kg005m9cvzql128co6vywumd5f96z44w8kjp05c \
6hqijffjv5qa6qonwjkdezv1ssftxy1o8nhadpumpoyb0w55eidxcrgltqwqfp4x4alutn1pkt543kw5h5qpvamiirsqynio6h 1w \
-59h9l86zs105gv0gr0z7t1mdz229vnm0kc3nucxuf5gpr7sqe0zuiwqgz7y9df8xi2u791a9xwsjash2ebq6fiwaec6uoqofsw 0 25 \
-12ryf3ih2lj3yljrmg9r6vm912ymmus6obx9jcdcb34qm99l3brfpj4o0qtrk4t4dsikj0fn1thzqecxuk69t3wpe0cq66f4 0 1x \
-55l44t3qhmdfg2ynzrfcxfghdogi6bkeindf52ra5fq0mtee7tp9cfjjkqy3jx4000oktr9ovq4p7cganlgb1em15fzc974ygclm5wcg59 \
6qb5d2j1caapmf66df0tbkewialrx6wu9tu44nv94m5w89crkql2bzw1fmzz3t7d36mirgdr24r334z2e9f9k9xy1euokg570q7bf8tx0d 26 \
62u9vb29c6vwc3lp6a3heqyx26eecx7n2z42qxftqqlduy8hiyfok1fuct9qgw1ilqnfu90i3y5qu59g8nh4nvx9g5c7o3wxa4c1h8wai6 0 27 \
-1po4bmin9uyl1uuikyzzwnk192887ygq246lxp3ti19fun9oq8683f52rv4ftg7x21qn7q73z2ad2qaudypnw197brt68oikja6e2fw4583z79kqc \
3ielc9bg7mld5uyl93wambjwtmgs7045nf7994wa0gt0o25d6xxlb8lnik0pp6ggz77pgkeohvnbnfnut2uoucuxfkuxbibcye13hudco2fkwdbh1 4ozt3d @ah,1 24vhavtt4vn as6bbgocjfnk \
@18,1 3vio2sksvd9vgg2qbr4 @y,1 8b04ut3ivwlopzyzuq5vzc66ze5nqoc0zk @u,1 24b9kb613lkc3jpyifxjcpmj7agx54cfj9k4clcsm8x1xc @q,1 \
4iikkfhdl2w985asabh2asjsyi9u2hge7iwqtce6qkiidqnmo5mr6qb3iu0w4i5c4y73jxho1vslsx9l7c1ml5x0i4q3q816ubk @j,1 \
onwrpq1u6zye5dhn478akwj09ienhhvkzkmequtdnjxvrs4yrptplucw44pizh5nsiid351cb3dp63etpavaleht1jc02isnsdklcu8z6h7gg @f,1 \
a86vnktvu9q1r7nvn0a292mifv8rzmvcvzaz6mr7724nxjyg900nw9c49o2xgh79ufhlmlwoun58jitn9wf221gv014jj11prwoxnhv08241sxshwdyio \
3utkew4wq4augnxfq03kt0f66if270hzk9lj9dek9fvcdojvio6qyeorfpa8b45g8o9egb3j3x0g0fsd7e4kaoy14jdhsu20j0xwi8bb4v8lxv76f48jiqgj \
8w4f8wubvbvcp1salo70u6yrszil1re0gjag7hj2iamx1vypgkio1kbycppndljynrurkzs09egs187z3osgi6o40fddte82rttgwh36ixi1br37g6sjtjl4vpc0 @2wu,4 @21x,2 @119,2 -2z25it \
@4,1 31kq0n @31,1 @11l,4 @119,2 @c2,2 -2o0tmb @a,1 @dk,1 @4,1 9 p @dm,2 @dk,2 @3ro,4 @dk,e 235uolyq1z4w8tb9 @21x,3 @dk,2 @da,4 @do,4 b p @41i,4 1b 2s 2l \
1 @1nm,3 7qwp7j 0 1 @d8,3 19ju5x @11c,2 3niaon 0 1 2t @3rl,5 cwe3p @l,2 118kl @ry,2 em0b @sj,2 l001 @e5,2 scfq5 @c,2 scf8z 0 b 546bh @f,2 kgb4z @sa,3 \
@3rl,d c @1ck,c @sg,c 1q 0 1 gjdgj2 0 1 37 @8z,2 d 0 @op,4 8 @13,2 @229,6 @9h,3 @9e,z @1qs,8 @3,3 @1ps,5 @20r,4 @i,2 f 0 @1gt,4 6uikct 0 1 9ouwf9 0 1 1n \
0 1 9 @2mm,6 @1qy,17 9 @pv,4 @q7,2 b @6,2 5m5gj5 @qa,2 1roum1 @9,2 4 @153,2 @1qs,q 1d3mbn @9a,1 -jzq3x @6m,1 -tknvf @8u,1 andbz @4,1 vfpd ilsnk j5qfr \
@6r,1 -cigyd 0 k 9 -9uvyh 4e7x88 i -bq0r97o7 ga00egao r tqe7tx8vwfz 41dcazqkbvgg j noocvofl f4pvol1z4 s -6ya51z1aok0r b9e0qdx4vv3sw t \
20wezoov9ukvevwxpf93 28ijy2ak55ygk4ahtgi8 12 -7tvi3voqejplqtc lmybektwu04l7st 1k -4my5usojq0gi680 0 13 3i72cttrk8pazlb65qwiwew1prvtclc \
1pus27dbrbr0fkd0axp0zdbs2v8nlid5 1l 8jxdejjgv05ewbzstuz07u2mja5o8w0 0 23 -nblgld3fgqi35buw3jldu5880ca8glc 0 1d -m5wxzukaw0b617a6halssqzn64ag3u1o0sjh \
2d4gpuwpgw38gxq5c42enczzg2o3bnx0vj4e8 1m",
  "-evbt6y160ewomzi96qoeevtw4vfahn5t40 2zqgnq6iqfv3eoonmn5anxw1js4m7g7hf5n 24 519r2sg2o6gf8tkvdijq975cy2mb12xts0 0 1n \
-jk1bhl09p90me1ndwx4qhi1h8iu9dnpeje6e58g c6vhsnved2wovwodz7xxuzcdtcme16ytsegii1bd 1w -1hz1svn8r7iar0fsi4swkevoyo64mwszv3tf6qiv4 \
43vqqhfo0ht0k55357rha1qh6d93y1yfikiv9zns9 25 -100e6znmzipf8nc4lt7thfihkfv219pgxd7gdewzy8 2mha2x50cbdjcva90byk1f3wz2gtir8zwv41zds71r 1x \
-qdbjuw4s8mf61623axoxsq7icppamfkwikezpuudzog0eh744i p3nt86hdlesq6v5qskut1qand24ofk5j0uvtt594gf4dvajctv 26 \
tmqxcugc92mh58ucop0sl2hlbpmi7bpbtmjzs30bog74jny800 0 27 -cnwwitdkb7jb7xh0mrrxd8c0amu2e0tdtw5fc2j19rz72hugs6inov8aosg \
inmpuaez47p63w7ob8pnninip8zmv79jv54r8q4lv3pqoif8sfve965b6m5 1nbyyl @23,1 c9803pp 20oo5hva5xq8 @18,1 4mtrpiww8de5nzeo @14,1 \
9fud3iknfq9ux57k8nuiflrh67jt3q4g 5zgxbgd1gvq6tddb9aalbvs33k98eweyuba 1zxdzqlu43j6zeczgoxyrqhc72e3jt6ioccd @k,1 133smz9x17ctcpz85qu5v1m64fjrs4n5fb4p1qd40e8 \
@j,1 2kmd5fje9nf7m493uu3dwpoq0jfw8wav19u94vri9aovdyyd0g00 @f,1 1520d9vt6b91d9jldo6z1cltyl4xvoaqmy1l2jtpmsjgjlhjjlndnr525dj7y0w0 \
l7ajs6208935tufb0ewgzdpz52fjy5kf3ho5qc7hblhmnth9b0de2ha5yry26wpcih 1b8wuqro4qt6t7oxv46wr8y8jjbje3mbu216t4n0ovrlhyine56licmj37zm5rgtpp3buv4 @pj,4 -dfy1fx \
@2f,1 jwn9p @2l,1 2xy5wx @4,2 @3vx,5 -5hjxb3 @6,1 19ca5z @c,1 65bnqd @c,1 lm48t @9u,1 @4dj,a 19qwxd @dr,1 -4b5xwb @i,1 -2kctp9 @4,1 -17ap3qskljt \
2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1ose4facxy4g1lxiv 16i9gt9q5d58gz30g 494szcu1gd207yxy \
5nyd7j8tbbfl51y5 de7bcp @16,3 97 @2wv,3 @14o,4 @a,4 e p 2o 1 @206,3 5dmk81 @1q4,4 @ck,3 3 2dp5l @q7,2 c52ngx @2vr,8 10xc5 @14o,2 rslcl @c,2 a2vjh 0 1 \
100u67 0 1 6co5j @ev,2 1etcij @14u,2 63zv7 @230,2 2ov2yx @i,2 2oulg5 @2ns,f @mv,6 @11c,8 7 @9,2 s 0 1 4whu9p @l,2 4vceg 6x85f 1 1t @6,2 a @f,2 @1md,4 \
@og,1m d @f2,7 @dw,3 0 1 n @c,2 ep 0 1 gjdgfw 0 1 p 0 @o7,4 @o,3 @ov,4 @u,6 @o4,14 i 3 @2et,2 azgpv5 0 1 5jwr1i 0 1 e @f,3 @2f8,2 @f,3 @1l,t aslnqj @6t,1 \
-10x7ar @7p,1 1v62yh @6u,1 1keij5 0 66315 @jr,1 104pl3 @6,1 -1mxkv @2r4,3 @c,1 2jqjfu2 i -84z9zljd bbpyedkw r qy88uksbdu9 3tx9qbsripds 19 \
24eyiel4j2nq2jpcuba9rx0lsvqfc774l 6krmgpof65qc5nl9sjzllzsw7v30il8cjk j wxfx0whf0g37l e1mha791hr4kg s 5yi539o2lxhl6btuyl 1g9h1i21k0ks14ueps 1a \
-5owhjirt92v2aupwhnlxp90do4qwr6bo702k5gt 85mciv1q94hk31usz1mzombi5urow4erfe5gdds t 10p0smrah0pj0ktmr1ty6393 4wy9xmlzqvjb1kk62jus1mls 12 \
-2yyv4b3ykm78enqft2bk 3yntdzupnc2styc73pfl 1b ftu1dcnaosalwhybpzdrs0d0bmw3ru25eel5y4gxsvygx rm4znnm64ncc66uchxirr6p88a2jandg5m273df9wx55a 1k \
-g2bxhjjrsrnmta3kohs 1bjxsny8js0xlzg2d8h7 13 -11xygijmv2r783rq04hbk3cxco89302xhc 49n7q8kq5vpfpsohc3yeer4ulrx6lvb64n 1c \
eg9bfvx7y4gu1gi2xgwkurrn8quf08kh7do5q2ip2fnjlbrmot63vexc qn3tnurm5hbk7sfo04katq1i3js7acqc1ge7l51ltfi39dnlx7altjxb 1l 9dckxijnjhg0a3iwnxz3pvd2h7nyake80 \
@6,1 23 -2vwor5hqokup4v7luavcmm6nwt13pgfv9c 0 1d 1khuibr781m8os7qc7p41o0vk4k7xoxfd6rbqxljeu0dhm7r7xag44hgo3op7z77x \
84ar3ujubwitiit7gdqzk85y3ncyqxzqcjdap4jzp1o5m3t5950y0hm8yxbd0pmrh 1m -6wlx4ldqzzoo8yzed2lkrq7g95xkgd5fdlpkzhc ryp1g4flrqqb9067aqg9hrqv09e36q2mahypb3d 24 \
-5m30ms995xybnjn6yoyo96yui86m7v3ye5gi2o0 0 1n 5pm9mv0jy8e650e3kse28vtog9ve6433189z1tzytgqkmzf71qsof35nvkxh9rde1ig8qk9imbb52ya40fedkn0x6y5qivutj4 \
kev81bchj3i5q90i8za5g5qrpqfi10zx86qf5mjtzgtcywie656t0ww8ua27qjh334cttissvnw4tels2ht3ppkpq8tqosntpx 1w \
-11a0z7t8opr2b1s5rezm1r2asbejjlvknt6403gxgcrodxi1jzb8ll70k0nxt0cx8pu05ga577xzyjm98b9u0yy0qwwhegtqsjk \
1p8lo3y1glaih6r1iqxugch8b57ai32zrok79gvnhyeg2wpj6ifkf2qoqiu6n7mf99d2hgkeemzoeg7tc7hfb54q56qh82dzh5r 25 \
-dd4bn4weqcicgwi8n5e4mv2tw322qc06e3om8ylufoq2sinzsbepm7hn4784cpowup6i6m6qyrreil5y4asxzjbtz3va1a8 @6,1 1x \
-1tajswoed460d1sv9rfkzxu807gwp3aujqtqftm674t7hephy0q75x2v2f6arl22qjht28xsk3z1hu9i9tsd22xgkt59opdogdyoqyyn92 \
1yuqrm6nind6qw1kfcr4tgfzxiqzbcpdw5igtlycm535y3anv4rht3hnq0pvo9o7jxslufvudbxxpzryf20t6qcil5b2oq3ytfdon8vidb 26 \
d6fnut8shdufivtdq5ka7ur104x07ug6qsra5awi97lhu74dfv6eup3z8nqh0wut7ik0e2f8t5jbr04n2pcq0vrvc455hu8u6u1amp7uo \
e65cq1bwj2my6epoo5fd3aedwjsnvc9z8aw5x6vbmm8e0nqdfcp5thxjlqrxnj8pl5pyvz62nzl575la7lrfqvax127qjme5vvjbukp9v 27 \
-1vonwkywqs3uuls937ee6ur0igbcmgv6fm3ou8llfwc7c10xe6m6052gwka5ox5bbuo5aez7l5cb4aso6hvx0izlymjoxdleu759mh5naoq4nz9c0 \
2z7638olr9lzvjjl5ezgirs8pjajze6uvhpkr6qqd0n4l7qfd54rz0rz3xyi4q231lvsfiljn57xz0cw7c5q2yqrc5i3zoac4zrjr9jz7txep2jrz 19v9px1 @25,1 35rk3714u3ej 2caby37ktfif4 \
@1e,1 socwmjscyhmfxit40qv4 @11,1 qvytr6wejrkn95nwhkml4dprsvledux9fk @u,1 5vr0j8saecddqbxvwyxlws5gg4di43ddjaoe0q2o @n,1 \
h44by7z3yxkp6occtaxf2fsfeb0q4ui5h6bv0qefmlgx1pc60o5wzqie5pd2m9lowprzvz5ddcb9pwoaiqwz1g41xnspehufm68 @g,1 \
ac7mis44x2ka0mm8horamdne95onlbpkzbzx3fchpawa0gbvwms19qkggg6cljkb5m2xtnhb5ym3fj8hrb7b5fez8vqk4g72sqx71hpyj7thc @f,1 \
7h5od2pifndofk79e57tjddr874ssayqgkxmt0r3ur3qzeugwmlyc67gz7ugbwq7ug3lvzvool2q2xltr8sof9i41wzxtpvuyu50q0gfffde5e6fzv400 \
9equz745372yqiwupyd2nad731zs2y6ycbo2zc88kzpx96c3vj47ywfmomori96zj2jzae4dgg74na9qrr67i1sjasyv217g3c4qectta91vy5f7og9lyivx \
mmg5oq0uqoz773qx6zxeecsy8d9y3mk3yob0lp7wwt3k9y5r6wepyi7x5e53wy16x0r0jzbx4h5vcmp0tdbzpibpnz0anc47pus779woaqmea2clz3zkk4o0mkn4 @cw,6 -19ca5z @33,1 yfe9r \
@33,1 @4,1 0 @cw,6 -jwn9p @c,1 548acx @g,1 qx04p @37,1 @cw,a qpvab @cw,5 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 \
5sq2xubv5f51rm45l abvq6efmx4v3oezr4 4vezc400ito80d6rt 44r39rdgd958o5zwg 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 31oakp @u,1 @cm,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0073Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0073Rows : Rows :=
  SourceModel.build half0073Geometry HalfCapacityData.lines
def half0073 : Input :=
  mkInput 24 1 .bound
    (240527798169995918807091003230466017350717428125886256490204169841939431917 /
      1424064594771569011677379062702502634209484695215000000000000000000000000000)
    half0073Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0074Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0074Rows : Rows :=
  SourceModel.build half0074Geometry HalfCapacityData.lines
def half0074 : Input :=
  mkInput 24 2 .bound
    (4034662196744916170402073064609794010770268549276507308618851843095142923 / 22251009248803747154094488226385154434093112300625000000000000000000000000)
    half0074Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0075Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0075Rows : Rows :=
  SourceModel.build half0075Geometry HalfCapacityData.lines
def half0075 : Input :=
  mkInput 25 0 .bound
    (22025969335925542364798720332827632769802447 / 124999999500000000375000000000000000000000000)
    half0075Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0076Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0076Rows : Rows :=
  SourceModel.build half0076Geometry HalfCapacityData.lines
def half0076 : Input :=
  mkInput 25 1 .bound
    (1404420373307271765293786216336188675473196516328961992912611412569859267879433841 /
      8900403744023517403747307873840438355482347424797353274531250000000000000000000000)
    half0076Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0077Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0077Rows : Rows :=
  SourceModel.build half0077Geometry HalfCapacityData.lines
def half0077 : Input :=
  mkInput 25 2 .bound
    (1205979172882450775893017550357456911758615922068245441013621213708360142855339601 /
      7120322931135907243721116887103813447432597861300765239250000000000000000000000000)
    half0077Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0078Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0078Rows : Rows :=
  SourceModel.build half0078Geometry HalfCapacityData.lines
def half0078 : Input :=
  mkInput 26 0 .bound
    (87116527939825965291518533441521192662302255112207068371755484893738451368583 /
      470807028538516776321351087323652334660809995590799000000000000000000000000000)
    half0078Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0079Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0079Rows : Rows :=
  SourceModel.build half0079Geometry HalfCapacityData.lines
def half0079 : Input :=
  mkInput 26 1 .bound
    (126194769472022048052450871339885622724988946502962659141522137782396261423167165693 /
      712032295961719911067120519673872254402239713398015304785000000000000000000000000000)
    half0079Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0080Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0080Rows : Rows :=
  SourceModel.build half0080Geometry HalfCapacityData.lines
def half0080 : Input :=
  mkInput 26 2 .bound
    (2035396139279023380191750373191933059027377237333041203218675033516880223 / 11125504613276368930394361242839567363147959225468750000000000000000000000)
    half0080Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0081Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0081Rows : Rows :=
  SourceModel.build half0081Geometry HalfCapacityData.lines
def half0081 : Input :=
  mkInput 27 0 .bound
    (964153418583607705659492493500801364551493 / 4999999960000000075000000000000000000000000)
    half0081Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0082Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0082Rows : Rows :=
  SourceModel.build half0082Geometry HalfCapacityData.lines
def half0082 : Input :=
  mkInput 27 1 .bound
    (591463638320361750360140851199114081386082538927495457465021312525487 / 3487064862882270909180611472014960435396428050000000000000000000000000)
    half0082Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0083Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0083Rows : Rows :=
  SourceModel.build half0083Geometry HalfCapacityData.lines
def half0083 : Input :=
  mkInput 27 2 .bound
    (2045587509113156166865532206675618910820837852594729001755009105664277525878531 /
      11623549519693803933096682612657789474910314698017859750000000000000000000000000)
    half0083Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0084Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0084Rows : Rows :=
  SourceModel.build half0084Geometry HalfCapacityData.lines
def half0084 : Input :=
  mkInput 28 0 .bound
    (3702655770718589550692125186228666733355833836119773 / 20833333145833333874999999500000000000000000000000000)
    half0084Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0085Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0085Rows : Rows :=
  SourceModel.build half0085Geometry HalfCapacityData.lines
def half0085 : Input :=
  mkInput 28 1 .bound
    (21225199601765484258188636386897728379457337939231206810405172010357913448742009 /
      131857833772224183800630950078796973104166246078722598500000000000000000000000000)
    half0085Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0086Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0086Rows : Rows :=
  SourceModel.build half0086Geometry HalfCapacityData.lines
def half0086 : Input :=
  mkInput 28 2 .bound
    (1246436392904716858001252483022616984400900610657342104589406964154160197995645017 /
      7417003090351585393462713882128549163421717312905931150312500000000000000000000000)
    half0086Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0087Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0087Rows : Rows :=
  SourceModel.build half0087Geometry HalfCapacityData.lines
def half0087 : Input :=
  mkInput 29 0 .bound
    (4293981149317717630541234570598801760519972595350447 / 20833333187500000291666666500000000000000000000000000)
    half0087Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0088Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0088Rows : Rows :=
  SourceModel.build half0088Geometry HalfCapacityData.lines
def half0088 : Input :=
  mkInput 29 1 .bound
    (53948529810158647288617017168127766653971651001130985021759670528735715884159118812659 /
      360481061794989406896950982518902794949138126369070127110467500000000000000000000000000)
    half0088Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0073, half0073Geometry⟩,
  ⟨half0074, half0074Geometry⟩,
  ⟨half0075, half0075Geometry⟩,
  ⟨half0076, half0076Geometry⟩,
  ⟨half0077, half0077Geometry⟩,
  ⟨half0078, half0078Geometry⟩,
  ⟨half0079, half0079Geometry⟩,
  ⟨half0080, half0080Geometry⟩,
  ⟨half0081, half0081Geometry⟩,
  ⟨half0082, half0082Geometry⟩,
  ⟨half0083, half0083Geometry⟩,
  ⟨half0084, half0084Geometry⟩,
  ⟨half0085, half0085Geometry⟩,
  ⟨half0086, half0086Geometry⟩,
  ⟨half0087, half0087Geometry⟩,
  ⟨half0088, half0088Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0073_accepted : GramData.Row.Accepts ⟨half0073, half0073Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0073_check : half0073.check = true := half0073_accepted.1
theorem half0073_source_check : SourceModel.check half0073Geometry HalfCapacityData.lines half0073Rows = true := half0073_accepted.2.1
theorem half0073_box_check : SourceModel.checkBox half0073Geometry half0073 = true := half0073_accepted.2.2.1
theorem half0073_geometry_check : SourceModel.checkGeometry half0073Geometry = true := half0073_accepted.2.2.2.1
theorem half0073_role_check : RoleBinding.checkInput PartitionData.boxes half0073 = true := half0073_accepted.2.2.2.2
theorem half0073_source_rows : half0073Rows = SourceModel.build half0073Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0073_source_check

private theorem half0074_accepted : GramData.Row.Accepts ⟨half0074, half0074Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0074_check : half0074.check = true := half0074_accepted.1
theorem half0074_source_check : SourceModel.check half0074Geometry HalfCapacityData.lines half0074Rows = true := half0074_accepted.2.1
theorem half0074_box_check : SourceModel.checkBox half0074Geometry half0074 = true := half0074_accepted.2.2.1
theorem half0074_geometry_check : SourceModel.checkGeometry half0074Geometry = true := half0074_accepted.2.2.2.1
theorem half0074_role_check : RoleBinding.checkInput PartitionData.boxes half0074 = true := half0074_accepted.2.2.2.2
theorem half0074_source_rows : half0074Rows = SourceModel.build half0074Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0074_source_check

private theorem half0075_accepted : GramData.Row.Accepts ⟨half0075, half0075Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0075_check : half0075.check = true := half0075_accepted.1
theorem half0075_source_check : SourceModel.check half0075Geometry HalfCapacityData.lines half0075Rows = true := half0075_accepted.2.1
theorem half0075_box_check : SourceModel.checkBox half0075Geometry half0075 = true := half0075_accepted.2.2.1
theorem half0075_geometry_check : SourceModel.checkGeometry half0075Geometry = true := half0075_accepted.2.2.2.1
theorem half0075_role_check : RoleBinding.checkInput PartitionData.boxes half0075 = true := half0075_accepted.2.2.2.2
theorem half0075_source_rows : half0075Rows = SourceModel.build half0075Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0075_source_check

private theorem half0076_accepted : GramData.Row.Accepts ⟨half0076, half0076Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0076_check : half0076.check = true := half0076_accepted.1
theorem half0076_source_check : SourceModel.check half0076Geometry HalfCapacityData.lines half0076Rows = true := half0076_accepted.2.1
theorem half0076_box_check : SourceModel.checkBox half0076Geometry half0076 = true := half0076_accepted.2.2.1
theorem half0076_geometry_check : SourceModel.checkGeometry half0076Geometry = true := half0076_accepted.2.2.2.1
theorem half0076_role_check : RoleBinding.checkInput PartitionData.boxes half0076 = true := half0076_accepted.2.2.2.2
theorem half0076_source_rows : half0076Rows = SourceModel.build half0076Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0076_source_check

private theorem half0077_accepted : GramData.Row.Accepts ⟨half0077, half0077Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0077_check : half0077.check = true := half0077_accepted.1
theorem half0077_source_check : SourceModel.check half0077Geometry HalfCapacityData.lines half0077Rows = true := half0077_accepted.2.1
theorem half0077_box_check : SourceModel.checkBox half0077Geometry half0077 = true := half0077_accepted.2.2.1
theorem half0077_geometry_check : SourceModel.checkGeometry half0077Geometry = true := half0077_accepted.2.2.2.1
theorem half0077_role_check : RoleBinding.checkInput PartitionData.boxes half0077 = true := half0077_accepted.2.2.2.2
theorem half0077_source_rows : half0077Rows = SourceModel.build half0077Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0077_source_check

private theorem half0078_accepted : GramData.Row.Accepts ⟨half0078, half0078Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0078_check : half0078.check = true := half0078_accepted.1
theorem half0078_source_check : SourceModel.check half0078Geometry HalfCapacityData.lines half0078Rows = true := half0078_accepted.2.1
theorem half0078_box_check : SourceModel.checkBox half0078Geometry half0078 = true := half0078_accepted.2.2.1
theorem half0078_geometry_check : SourceModel.checkGeometry half0078Geometry = true := half0078_accepted.2.2.2.1
theorem half0078_role_check : RoleBinding.checkInput PartitionData.boxes half0078 = true := half0078_accepted.2.2.2.2
theorem half0078_source_rows : half0078Rows = SourceModel.build half0078Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0078_source_check

private theorem half0079_accepted : GramData.Row.Accepts ⟨half0079, half0079Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0079_check : half0079.check = true := half0079_accepted.1
theorem half0079_source_check : SourceModel.check half0079Geometry HalfCapacityData.lines half0079Rows = true := half0079_accepted.2.1
theorem half0079_box_check : SourceModel.checkBox half0079Geometry half0079 = true := half0079_accepted.2.2.1
theorem half0079_geometry_check : SourceModel.checkGeometry half0079Geometry = true := half0079_accepted.2.2.2.1
theorem half0079_role_check : RoleBinding.checkInput PartitionData.boxes half0079 = true := half0079_accepted.2.2.2.2
theorem half0079_source_rows : half0079Rows = SourceModel.build half0079Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0079_source_check

private theorem half0080_accepted : GramData.Row.Accepts ⟨half0080, half0080Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0080_check : half0080.check = true := half0080_accepted.1
theorem half0080_source_check : SourceModel.check half0080Geometry HalfCapacityData.lines half0080Rows = true := half0080_accepted.2.1
theorem half0080_box_check : SourceModel.checkBox half0080Geometry half0080 = true := half0080_accepted.2.2.1
theorem half0080_geometry_check : SourceModel.checkGeometry half0080Geometry = true := half0080_accepted.2.2.2.1
theorem half0080_role_check : RoleBinding.checkInput PartitionData.boxes half0080 = true := half0080_accepted.2.2.2.2
theorem half0080_source_rows : half0080Rows = SourceModel.build half0080Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0080_source_check

private theorem half0081_accepted : GramData.Row.Accepts ⟨half0081, half0081Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0081_check : half0081.check = true := half0081_accepted.1
theorem half0081_source_check : SourceModel.check half0081Geometry HalfCapacityData.lines half0081Rows = true := half0081_accepted.2.1
theorem half0081_box_check : SourceModel.checkBox half0081Geometry half0081 = true := half0081_accepted.2.2.1
theorem half0081_geometry_check : SourceModel.checkGeometry half0081Geometry = true := half0081_accepted.2.2.2.1
theorem half0081_role_check : RoleBinding.checkInput PartitionData.boxes half0081 = true := half0081_accepted.2.2.2.2
theorem half0081_source_rows : half0081Rows = SourceModel.build half0081Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0081_source_check

private theorem half0082_accepted : GramData.Row.Accepts ⟨half0082, half0082Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0082_check : half0082.check = true := half0082_accepted.1
theorem half0082_source_check : SourceModel.check half0082Geometry HalfCapacityData.lines half0082Rows = true := half0082_accepted.2.1
theorem half0082_box_check : SourceModel.checkBox half0082Geometry half0082 = true := half0082_accepted.2.2.1
theorem half0082_geometry_check : SourceModel.checkGeometry half0082Geometry = true := half0082_accepted.2.2.2.1
theorem half0082_role_check : RoleBinding.checkInput PartitionData.boxes half0082 = true := half0082_accepted.2.2.2.2
theorem half0082_source_rows : half0082Rows = SourceModel.build half0082Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0082_source_check

private theorem half0083_accepted : GramData.Row.Accepts ⟨half0083, half0083Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0083_check : half0083.check = true := half0083_accepted.1
theorem half0083_source_check : SourceModel.check half0083Geometry HalfCapacityData.lines half0083Rows = true := half0083_accepted.2.1
theorem half0083_box_check : SourceModel.checkBox half0083Geometry half0083 = true := half0083_accepted.2.2.1
theorem half0083_geometry_check : SourceModel.checkGeometry half0083Geometry = true := half0083_accepted.2.2.2.1
theorem half0083_role_check : RoleBinding.checkInput PartitionData.boxes half0083 = true := half0083_accepted.2.2.2.2
theorem half0083_source_rows : half0083Rows = SourceModel.build half0083Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0083_source_check

private theorem half0084_accepted : GramData.Row.Accepts ⟨half0084, half0084Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0084_check : half0084.check = true := half0084_accepted.1
theorem half0084_source_check : SourceModel.check half0084Geometry HalfCapacityData.lines half0084Rows = true := half0084_accepted.2.1
theorem half0084_box_check : SourceModel.checkBox half0084Geometry half0084 = true := half0084_accepted.2.2.1
theorem half0084_geometry_check : SourceModel.checkGeometry half0084Geometry = true := half0084_accepted.2.2.2.1
theorem half0084_role_check : RoleBinding.checkInput PartitionData.boxes half0084 = true := half0084_accepted.2.2.2.2
theorem half0084_source_rows : half0084Rows = SourceModel.build half0084Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0084_source_check

private theorem half0085_accepted : GramData.Row.Accepts ⟨half0085, half0085Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0085_check : half0085.check = true := half0085_accepted.1
theorem half0085_source_check : SourceModel.check half0085Geometry HalfCapacityData.lines half0085Rows = true := half0085_accepted.2.1
theorem half0085_box_check : SourceModel.checkBox half0085Geometry half0085 = true := half0085_accepted.2.2.1
theorem half0085_geometry_check : SourceModel.checkGeometry half0085Geometry = true := half0085_accepted.2.2.2.1
theorem half0085_role_check : RoleBinding.checkInput PartitionData.boxes half0085 = true := half0085_accepted.2.2.2.2
theorem half0085_source_rows : half0085Rows = SourceModel.build half0085Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0085_source_check

private theorem half0086_accepted : GramData.Row.Accepts ⟨half0086, half0086Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0086_check : half0086.check = true := half0086_accepted.1
theorem half0086_source_check : SourceModel.check half0086Geometry HalfCapacityData.lines half0086Rows = true := half0086_accepted.2.1
theorem half0086_box_check : SourceModel.checkBox half0086Geometry half0086 = true := half0086_accepted.2.2.1
theorem half0086_geometry_check : SourceModel.checkGeometry half0086Geometry = true := half0086_accepted.2.2.2.1
theorem half0086_role_check : RoleBinding.checkInput PartitionData.boxes half0086 = true := half0086_accepted.2.2.2.2
theorem half0086_source_rows : half0086Rows = SourceModel.build half0086Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0086_source_check

private theorem half0087_accepted : GramData.Row.Accepts ⟨half0087, half0087Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0087_check : half0087.check = true := half0087_accepted.1
theorem half0087_source_check : SourceModel.check half0087Geometry HalfCapacityData.lines half0087Rows = true := half0087_accepted.2.1
theorem half0087_box_check : SourceModel.checkBox half0087Geometry half0087 = true := half0087_accepted.2.2.1
theorem half0087_geometry_check : SourceModel.checkGeometry half0087Geometry = true := half0087_accepted.2.2.2.1
theorem half0087_role_check : RoleBinding.checkInput PartitionData.boxes half0087 = true := half0087_accepted.2.2.2.2
theorem half0087_source_rows : half0087Rows = SourceModel.build half0087Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0087_source_check

private theorem half0088_accepted : GramData.Row.Accepts ⟨half0088, half0088Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0088_check : half0088.check = true := half0088_accepted.1
theorem half0088_source_check : SourceModel.check half0088Geometry HalfCapacityData.lines half0088Rows = true := half0088_accepted.2.1
theorem half0088_box_check : SourceModel.checkBox half0088Geometry half0088 = true := half0088_accepted.2.2.1
theorem half0088_geometry_check : SourceModel.checkGeometry half0088Geometry = true := half0088_accepted.2.2.2.1
theorem half0088_role_check : RoleBinding.checkInput PartitionData.boxes half0088 = true := half0088_accepted.2.2.2.2
theorem half0088_source_rows : half0088Rows = SourceModel.build half0088Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0088_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0073_check, half0074_check, half0075_check, half0076_check, half0077_check, half0078_check, half0079_check, half0080_check, half0081_check,
    half0082_check, half0083_check, half0084_check, half0085_check, half0086_check, half0087_check, half0088_check]

end DiskCovering.N19.Hexagon.GramData.Block004
