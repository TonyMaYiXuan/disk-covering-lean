module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block003
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6276, String.intercalate " " [
  "g 5v 5k 7v 8w 2j 5k 1df 18g kx m8 1b 2s 2j 1 1 gjdgxs 1 7s3i2n 0 1 1 5yc1s @9,3 3 kq4bp 89oqgw 2 3xnxvt @f,2 @c,2 7 1 0 4 q01f 117lb4 1 4enj1 3b2ozk 1 \
4q94l @f,2 7eszh @l,1 1 2avxp 1njchs 1 n0vj1 @9,1 b jpo6p 44ud8g 1 13gmub @c,1 4 @16,4 0 @3,6 9 1 gjdgxp @c,7 2 0 1 3 0 1 5 0 1 b 0 1 14 0 1 gjdgoj 0 1 \
5n 0 1 r @f,5 6 0 1 4 @u,5 2 @3,5 @1o,8 @3,f o 1 gjdgxr @23,a @3,3 4 @6,3 5ighn9 1 d @l,2 e @6,2 13eugq @6,2 ffymc2 @f,3 m1tyl 1 h @10,3 1u5hvr @o,4 4 \
@9,3 @6,2 2 @6,2 @29,q @3,6 b 1 gjdgxo 1 1 89oqgu 1 1 44ud8f 1 7 @6,2 rntu2 @6,2 4hkpul 5ighn8 1 j @i,2 7 @r,3 @c,2 @o,4 @9,3 @x,3 @1f,d 181rl9 22f6m8 \
-j3lhr @6g,1 -wzswj @6f,1 n7uxl 0 63yp9 @6,1 1pw6t @6u,1 -1wre5 @4,1 k 9 @c,1 bz8tgs i -ktax9ldh tksvv7cw r 10s00deticr 3i8a9maguf4 j 44k6cuamp \
2afa2miruo s -5we4gwffagvj 64tvyvgnmbthc t 11766fhk2et6utjn4mnb7 1bjudvvjw6j0uz512lw34 12 -1x30ut8xv969etxc0 8vgynjcsjegdvesv7 1k -1qa9ssjqry9y01g5c 0 13 \
pckffxjh7w7qoig3c9e1ghaadd9rtrls ulq9eqindtppgyi8hqr5qfu5u36nygu9t 1l 769tgtp8dr7kuiy8fjq3q57lsjmkz2sw74 yuqwps78mqua0baro7gxj41cn9mla96h61 23 \
-crfnps3qcb1aw3a9t6a38bf9ox80ax6sqo 0 1d -4wttd7eue4f1juqq19l967zb9dc8nf8ufaf34o kccbyghd30coe8e1puaiomd5d7ltulu3dpkkj1 1m \
-fso6305ih7ashh1iz1f5piws7lrgbywx1jabk 42gv6w3h0lo4vna0cd9axq2mo8pyrpyth5443t 24 25qc3gxjor33uaajghs5ry3axfaz2qt3xcnpc 0 1n \
-6c6hjfr000tnev7x54zsj8ynapn7vdi68ff9afcfeo 5i7ajttpx4y7k5crvyzkxeaslpr4a25ywvr6hdm98d7 1w -46rkrjq19h2v1vmrohw87vzjb94wl66h72i3t0muyyh \
b0el3nnfu9wf4apjrxz5usll7fi8k4bxtricyr8igqe 25 -4aqu1ccz7hxu8tjb5pfpve2zkqpwk9ntsg5g2slul17 0 1x -ezkq8s3ncyggml61elpv4tfrce1ddwnjgmci4fzs7gr4xqryyktwmr \
fabkhmauqa5uz7phz9a6y3cupijp7pg1bzfujdmt9ypea0oog52qiy 26 c8mcs83tqrtn2t4ypf0lm5ovcclylnnblz4makq4bpsfufr81m7eo \
b08bvem7q4fqmh2ipdvthchw6umto9oi8mmxi9tdvnjq4c0hlp965 27 -upnibjkmceivg9mjcy08tb1d3gucov8nz7zs9tck4waeh58z3tdteyxjm1fvi \
1cjariq2063iwur713mjlmwfp89xq8kuoezzrhw3gjzr996l8kqovlp68q7v1t 2zt7d7 @1r,1 6ocl5xf 13mef7waacjk @18,1 1aqwf8jkfb348e8iyo @11,1 \
6vsakx9ula7svjmwjnf520uvmz9n79adpfk @u,1 1em24mxoca77yxl8rv4hqmugfphlul9ehkjyubk @q,1 2c3wgnv0p6iv4gu4xsxjg0t0evg2vz5aaxi5ybjbepog @g,1 \
yasp934okgyfh9z427qod0btqjy7bk1rjzaoe2yrtqwbm5hd6pjt34 @f,1 38530im3645cfgoag2kaooareemlqogunrwu3el9kjvzz2owmnin7k79s06czfls00 \
a7qj7mr67d8xy2ld2dakpqeqy6s67yjdo9qlkv4h0usy69m87tznqi838n2ywzyndogt n1p3uqjqcwoqufsfeg73uetcaw85g4xre04hgz5l52p7lxj156yfnkfrji3ids0z8zvigmtc 5v 5k 0 1 \
-3tm87p @m,1 2qnus5 @98,1 jeul7 @2p,1 onyp1 0 @ap,2 0 1 -e1mkzz @a,1 7tf6r tro8w cma05 @35,1 fx95z @a3,1 ycp uv4 1psp 270g 0 1 1vu09 1ivb4 c5i9 dpts \
34kvhr @i,1 -ohcux ntc74 -3pcxj1 @y,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds \
3f0exjogg4as1eidx 2k4t164k1d6mnfnr4 pw5sillrohzracxp @7,1 bv4v2t @18,1 @bv,4 @c5,4 1h 2s @a,4 31 5k 3c 1 3 @bb,2 ravhv bwo3k @c5,7 ir6yb 0 2 3ntuhz @be,2 \
@c,2 6 @cq,3 @6,2 4 ynm9 ntc74 1 gdybt @c2,2 537un 0 1 42dpn @2g,1 1 goy3 7fx28 1 ijppf @c,1 7 q5kf ntc74 4 pwif9 @x,2 2vkhdz @u,1 @cb,c 4 1 gjdgxv @9,4 \
@c5,6 c 0 1 13 0 1 1c7mkg 0 1 f75u83 0 1 1k 0 1 k 0 @c8,4 7 @r,5 @cb,6 @ce,9 @a8,w @aq,k gjdgxu @9,5 89oqgx 1 1 5ighna 1 1 2r88tn 1 7 @9,2 8 @6,2 gjdffv \
@l,2 1c1 0 1 t @c,2 b 0 1 2 @f,2 4 @9,2 5 @i,2 2 @10,6 @19,6 @1u,9 @1r,6 @3,14 8 @g8,3 4 0 1 5 @f2,2 3fkdtg 0 1 68obew @c,2 s @5o,5 @fn,f @5i,15 1gbqmcd \
@8k,1 -11kxxd @8v,1 3v8el7 @4,1 5y7hf @eg,1 fzt 5cwg 8aduh @8x,1 -rstj @9b,1 q 9 jw231 frtc0e i -211cb975 2q52iqf4 r 2zfcbifb7dn9 cohkzyqolczk 10 -bs11r \
6c8shzdcaohs 19 1d129x0lkyszw0eswkn23ve0hbb95fbr 70ijqx7hl1qh990nu8zvwfxt5f7j2fe9s j 1riz4bb75cg0t k846qqpmu1ls s anr440cel9luxwzu9 2m2qc8ughstr7hw8w 11 \
-50lsi473mp9 0 1a -89ya9t0jy4hubdap58d4c5pq5jir24sdmvu0z3 isinjdyo5lvtpykbrtze8ecng2uwfmqme7n5ds t 2uq9yvc3c7k5ow7mu8y4wr gsmhcf2v59eumlgpkdg3t4 12 \
-cqojqdwbsop10jaki4zwhlz nbr838xz9b2mjdt7iaodafk 1b kd9ybwpago5gapr6yw8rplmuvq7ltmz4au2460cn69cx 15xpo64jrnzw9b2tiyhjwbmo5sd2kuyfuhlbhslvzd8ls 1k \
-gd8kzn1qn4uopjt2bk 194uxgz3gzonexrohn1 13 -mxof06ofr5jqvwjigia41a4lqm89x4tnd5v 1imofjqacep8zlxeupayuuw3l6gbebf4sq5e 1c \
48mof7tx45fkc98lp5kt3rgo4rnfqslojc8tixm1a918lnsqr2e2eddo0 6tj8ebzdic4f55f5529ux8zq48uedxplrfuqcz2lt7z7z2785aa4oes5d 1l \
2ktsqx7j5mkolbw0vjcxvrpuekvjq6h4ow0 rbc7rv567cmhsypfcnhffg1sl85p5pked2p 23 -k1c7mz9ol60ois5lbawgdeafdt514zn6ha8 0 1d \
xgk5iphpp4ekqvhsbbb8gsxu5nhnd5bhe09fsur73a62jqrji9ghflxmkbgnh9nbqni40p 47bwvteo8r73znk2fy7umbse9inordpcaq528c1mqa6pexzqax5q5m0l8gw7z9jpofb8e8q 1m \
-5oea0f30hxa0pb8gcdhv8v19p85345uujvdpyencpd8qtjh68 p93huahgvwbmwhzhyc5bi593apdp9fda0wxtwpxyorvkpfw53 24 \
-6ml2wdt7vasla21530wf8bpxhbcw3o8mp7vwsfj21gl40bvi8 0 1n \
5pe4m8ff1e3trt25bsm4ihj31718mk9suoiyo9dphm0nmvyijjgxqzsacncypn15qh984if7s8v2idriesj3yrr1dsc6kxijz38gmpg4zcw \
i8fdi9qh6dr4uath360pz5pfp7kgith2c68kmk4uu2ai7m8umhwxea9f4nd0kl0jd9pdiozjz2gmxdjq2xf0exp8ot4uuh5d13ljnardim3 1w \
-bo8hvism2obvn86gs7c7blyuz905g3kgert3ztdu01mq0z41i18khujvi558zeowimdfjcvqhj8y999yminhj890woy8l4anq1bbjmo41ds 0 25 \
-hf5vfsoo7pv9hqzyuot0d4zaml7xoqf4zm0bwadm9bfa9vu9xakd295nia3vi4942vhmror8va2dcsnau8jmvw8fj6hiq1slcsg9c8ow 0 1x \
-x1cfcvsg5n5gckulhhqjl7tn55ljznmydalk0y2mzv4ocz6pf2s1t5u2yte1ktrq37zazdnhpm0kic3417z62244mutbm34h7l8pxug8bs4db28da52 \
10dkzou5kpgr09ofj5x6g7tx7cjebjx5aznf4up77jzmmge7pohtd5x5f2pg8e644ak9zi758e3mry54m7xtvfn6ja4y79n4lte1ib3fq0sii24k53p3 26 \
yrtvkfe2kwg863wepxcy699qxysygwbpd7dbt7p8md9fvsquptoro172sv31eaqlpn1elccra3kqlw6w0r6g4ngtomld77qyb0zhunmv8wzgq5afq5s 0 27 \
-1n6boxkp8ykofnspdqhw549dj090hcjapv0ff2pn5d4bm9dm0x4s085lx46wah4sb1vpe2htkkr4ej2ji1noovyg8vxpkrvi6moblftpg3554scuc4u68oqtdk \
2nmlpcf3rg7ahv2oxz7f7y7j7b18i9mrlwrehy9gcamh70iw9t6c367cqwi6oyxy4rlcnag6qn1hmzgp9vkjw11txlmu5fdvfj4kzt9r7zl4gyjujmwqt8rwrv 1j7co1d @2h,1 mr4pl31u6st \
ehp8kj4s3u9s @18,1 89bqsxahgpbtjp04zcw @11,1 7nok5o8l2xcaul8hw6adnsl7xndmaxrmr474 @u,1 616rq54c1mp9v419nj0ps7j2lpb3wnneqnius31lekfx83m0ow @q,1 \
5xni7t20fqoeubz6i6v4ut2p34i70wlmenlbe5qyuj7hui8lmu1c5w8i3ae29pbyta67lvuihl654mzicd0afzspg4kvma5lswqx9m83zmkg \
c4izwa1uwhl03856dz25elz2g6grun1rnvt1m8eeinvjhgqkk5xsdz1t0whesq1dfirbu2dqsp7lbdpjen9yh7q6fdnef7pj9soi3p58o9i60pipp8d \
6ew1in4ql4oc0aevbw2rbokmzzbe7ot6dg23yt8p0lhrktchyjkmtsynch0c2zlclrh6m8u3tyxlh1x7qks1jgh4szpe5m7fpmfjlhcbfrhsp495nklzwu8 @f,1 \
6wqmzlj6c9ld6ppa3cxceak45zl359gfvsl8fu2hed59ktjan3coa7it4gvnyg6rx79oqvd21ndimha8urx7jet6odu3r5i25c33y0v64afbz6mkvl1x7b0ewvo4g0 \
crr620442yh2ce1s255lnq4xv1zfe8zdhsgdxez8ou3io2vl4e2tjr7f65pif3z6i0wui2jckss5yp2aa453j4jmemxu47i9kp7561de9iaj4ej5iwhiwepkbafhr8gn \
u9sx9r9dox5tbdcyaj17o2tuxmvwryzkgzirjd7i24l2xzwwf28adeescb89q7f7rjh6owdrs284sd6a4h1jtioq7fa2c7ab4g8amx13i06dx2izk69t4co8ambem7anlio0 @f2,6 -7tf6r tro8w \
g1urn @q,1 @4,1 @37,1 @f2,6 -2qnus5 0 266dmd 0 fwqo9 @3d,1 @f2,a fhfpf @u,1 @f2,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 9dlfjgvbyv9860fhh 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 1d7ntj @fw,1 @es,4 7v 8w 5v \
5k 1h 2s @8,2 @c,2 31 5k 20 2 nific3 @eh,5 1hlwv @qm,1 2 c3d8xp @9,4 1 9zzd @5g,1 6 @f,3 20jhl @en,2 18tpb5 @f,2 58bnv @ez,2 75ozx @ek,2 3fu91 @c,2 riq1z \
@c,1 7 3qdm7 @9,1 4 2i0lvz @i,2 2i1eyt 0 @ew,e gjdgxn @9,4 3 0 1 e 0 1 6otpu 6otpv 1 1d @f,2 8 0 @pa,5 @8n,j y 1 gjdgxq @19,7 3 89oqgv 1 j @c,2 cpownd 0 \
1 1wua41 @9,2 p @9,2 9 0 @fw,4 @o,3 1 @f,2 @16,4 @13,5 @3,e o @op,7 @pd,2 b @9,2 3y5unh @p7,2 4bivsn 0 1 h @i,3 2r88tm @i,4 @pm,n uae3dh @4t,1 -8l8f \
2dqf4 8ayff tro8w 36ab9 0 zjx4l @8,1 qxlrv 0 -2f1tb 0 o 9 15is53 ge7cmq i -1gzqgeqff 28yl6tji8 r guc8ab5t4lz 17dqruwj5ybk 19 \
1cg9yrnk2m2ei0emqyoxquwccudjs9pyf 4p93oqfhrkl4zh5kyrd6y9tqck1r7xubcw j jd37g2xwem9o9 5iq0c826bvbb4 s ybsogpwmj35gxcqtr a9qcnn72ixqnscy68 1a \
-4v495oy4s72ufr9b4afa9glpp6bq10e2rfd3e5 bjfu4ucs852xr5g789udky0wj56ppbme92snwg t 156vpahvj0mnony1ky0e3rr1 b6j9sc62e7gek6tvi751o2fs 12 \
-18va6ro3raw5l2qlg4pvk 468u6czkvvqpd49ee54cz 1b 33yqsq3v72uomj3viob4v408f23mzw4dsp6yulritfcz3l 8q3gp89r634kt8akxp3329sl1v2efyv9kmtx34m8364d7n 1k \
-4ppkhw8ckuytvp9srzhts ciqij2yqnn843cs76fd2x 13 -54nvfatt9xqnwv8qsqg68ln19454yatcxmn7k 8fk0mpca2ktxyf8csp50niw1wl3a5vhiidi1n 1c \
1gn3aqucb2qpw20zklrops228ly1wtwdd1ld8kz8dxi0wmxp0nk2r1ax1xc 23snwlb32xj0zo1fbde5wq8k4eayb04ygnvomkjovnli6g8d3b9x429356z 1l \
10czh1wtr4hsekuasc1xljvl3t81r5aoyp9ts @6,1 23 -6lbkfbjl4yfh1giz8br8dnhvo7yki8ohvtnnk 0 1d \
68fuza20s7wlhzdgl0yp63yr7xylkv51o981rokbviml73po8lzgdgyrpdodub46uf9 qcp34li8w85c7j9rav659vvzmm3px8c0zsl6n0rn37ccq91dkyzlbrofgbu8zloxr1w 1m \
-mc4k3r3mhvvndztr3akkcra6ie4kiqkc75sq7rx1c 35g7sknz2vmp2rzpxjrlzg8f4obuclorjx1vu0aogt 24 -3hnare1q4q4dnwdd2pbq2w4o4qknqa6j3xl8wyl8g \
abaiyltdcoz0938wi5s6hu7x5hfullvyjd9fthc1j 1n 4a5wuhdlae7nrp07z3fwapnw3wh3qu3d88n4hjzv71xdl99c0gjdx1y2en07wvd0wlpchi4c3p7bgl1b2dgh6uv82krosxsp1j40 \
bpxecurb2whf3dkbalvj6ivj9s79d4xlffv7x913nryooo2cj26pnwzzn8sly17cdt1h5y45897hfjcnxu0d678c992pjmtcmpjd 1w \
-80ic24toik3e1htkr6zf5zepmy77hdjxwqg7li27f9bp19qt9oryv55tvxqtauknapamnrdp1n1k4wzdsywyq7r3sthphzjp7lz4 0 25 \
-c0iwlzfbwcou8c3kfjywxsb710j9nadw98p8umvtoenfvycgsnu0u8n0mrvxh7uc6fqr6xtxh9kp0nymz8yz4ot6uogqeeps0 0 1x \
-6bwcm8yyj02vkk8kctwhukxtdp21imkmzhx1w47cheo465xalo2ba29fph4fjavavlj4s8a5lksfv26f6nlzrif3aad4nrmleoj633djoupf \
7amh9iopuck2qjdbr65u74gn0qg37dc7bx5yf2zueltg0uqzsjlr347y7w80wscdlokef5saa4bsfej9xtnjn0tfqh2tgyfz7anglpqwvbiw 26 \
tzn948uktm1wmblsitc9zv26e8btgqzwtdnithbeegffg8triegcimjnc8jsf65mhnrj1p6ku2h344fkd9x4j7zj7hzlcw0h32o32xybv9c \
wtt5ou38akicbf5yw9q9w22vlb0ef60wzn8svvhatq6i3udh2g7vw0zrzj043jjp7kjsw81a9jh1xbeqq7fydlogt4uomazwetxkppv3wxv 27 \
-2zroz20errqoidf07pe3subn6f0h6pxhb1ma7d8yhsxv4or5vt1anyoydbpn1ze1uuoqfms5gbd4tpg1w9tsz5vqz1bwgb18ztjz4o18662vpdu2xhc \
54z04tzhcg99uiqd3gx0bc39po3zkdjgcv22z3odfes7s4ehku8ghzns8l6n3om85pw44b3s9e4xvw9xoqnhihkloh901s99m7ivrwm15nkeghbh95t 873obd @7b,1 2slptl6i1yj 1vs8311by1vk \
@18,1 1qm4b5zsud9wg7oavgycjk @11,1 3n3k5fwzy862ac9ee5xpigidba3fw1nf0dxwjk @u,1 yv2cvaou45f34ehbtcii0esdvs2i7z42vwdyylrou8 \
z5s72k9x8pg9a4oxvtmljkmltcls3essablnrr3azbw22071l6k4zqzyxqdtu3m15f4fhucformgam1zti13ilp0rr84mwg1w4m3 \
dvxcpns2xix2zf4f8t1k9alq866f9yp9vzg3k3o3sdbcp6lvm7950apx7dwa9p1he2n22og1t6vsfz1s3xm7v91273fdur1l17668 @g,1 \
gp1v14u3d9mfyqf8vbfbddbxiw6zitic87d5yn3pqgx34q2hy64g60renj0pqxcu776kucgjl7a1c4jk3ec31gqmdyyprdlswq1vsv8rat6tsio @f,1 \
dutobuk4zyv7aqhy6objg05qz51hazxzdl23dnano4cr82y3rq0qzqziavk57l9k31tzl5nxe9kyapem0i80092g1ub7l0kf6w2olfm5t7d38rvydmh20hs \
42f50f4irb75f3km44tw8i7rh023b54g32y82b7kmrf54zxurjlgejqrwc9ydog11aid84rb6lapf4nkztct1asznk792273dkb0uedamme4ymrxe3rh0xhwpj \
9rbzw7ofoxti4lu2lzt5if3v0gvljai8t8l6zpv5pbg0vk0puepptpyt6drxtcebhefy89iqi5hbf239srb1c3k2k4kcn1b65rhbs2w2m8170ax3xv7ov6iplsp1xc 7v 8w 0 1 -914lzj @89,1 \
-2kcd6b 0 -18dqa3 0 @4,1 @2z,1 kx m8 0 1 -gr6gjx @6,1 -1muk8r @e,1 -ap1un 0 39huux @6,1 @au,2 @ay,2 0 1 @au,2 @ay,2 @aw,e 559mb9p02c2nwuasj \
44r39rdgd958o5zwg @aw,4 @am,4 5v 5k 97 b4 @123,4 7v 8w 1b 2s 2b 2 5afrcn @aw,5 a87ad @14,1 2 5qm4h ilsnk 1 9pfp @b2,1 7 @c,3 avjrf @i,2 lub1f 0 1 4slof 0 \
1 an03 @qm,2 cbdl1 @az,2 65oxd @r,1 b 252wdp @i,2 b431 2dqf4 2 9pf5 @bw,2 @at,b a @8h,a @8w,2 @zx,6 d 0 1 eeb3ih @l,2 12j6o6 @f,2 t @6,2 5 @6,2 @pd,6 3 \
@13,3 @9t,3 @9q,j @3,3 q @sv,4 @c,6 @2x,2 @ts,3 1 @159,2 9 @6,2 n 0 1 1n @9,2 gjdglh @9,2 1l @o,3 @15u,2 1 @eh,2 @o,3 @u,4 @10,2 @19,7 @1i,9 @3,d c @b2,7 \
@be,2 7 @9,2 n @bn,2 5ighm7 0 1 4 @11f,2 5 @l,3 @bz,6 @bw,d 7l29jb @1w,1 -214bwt 0 -9f6kl @2i,1 8vsfh @2h,1 jxulf @8,1 1lgd1 @6,1 -4jk55 @2h,1 k 9 -3526v \
t6fhr i -e5g7r271 o0jv1xc0 r 1n7e9jkdc5 3rpxi208j0 j c50j8vc5 5o8bkt2tc s -ptub2l3ln7 e8z2ykrzkb4 t 3wqs3nhjugtinoomhyqo 4t07wgqspxh2t7jcqr2j 12 \
-2l3sg6rjgb9ehjpc0 ecld3fkig07v3se0j 1k -2tzfgbfh21jm79xc0 0 13 d8m09riwb4ifh2sj5tl1pdcjf6ojpj4 9wejmq4hmlojvfwkbrvi6rie3fwpfddl 1l \
mp9d3qk0byo9z591m7cxttgzt23n11c 3asujkphvj86mhaurxai2964p5awh4gj 23 -3l8ncyefpdov1dqnubzpqvys6sfygfsw @6,1 1d -2zodmblirw1iehfgxzns6zb4x92u2sj3pouer \
ayn23uhd0fd3gul0t565xehomjasotjv2p73e 1m -mr4e3rn95chiq9o2phfbyct2h9x0drsulfk0 5hbj1x8oi7ojqfaiekl2yp8ub9necerxjcljp 24 \
677gjifi2cyu0cgks4pjkrkqg942tugen8cg 0 1n -18ztvp312cp9ri3hu21yjduu1hnf1oaygduelatc0 123kq9mq2lmoat03k77y7bnak7tjry41ghqm7u118z 1w \
-4hzc3j2bnclcwatlf02e6otz841n39mbfjaywxos4c bn3c0xxyslxfav1367fg8k486e11jf8g1f4se6bdqp 25 -4mnzj2mx6njl1gx4930wmkwc8occxla4gr00lklhbk 0 1x \
-feeinpkkgjfz38alacbnxou4q88p1pwg9ay0ahg2djr8bfrw86p fyhdbv3gnr6hj5oe9lrhtl7xl3rtoqscf0ptm7ywjww9b625ebq 26 \
1rxzuu47wkhmkwq1psy3qfrkzxparvi881snaajx69488rkcn40 1lg4xl3y2dincprn0ykqzcx6yidkyvh8fwgzd0soushmj47extz 27 \
-5p0pbj5zeyuth27ty9tplvlwe5y3zt8kc8m2em00w97x9pzv8uloe25h4w 94bwtrdajnoyn9668h1ikty8zy8zuovpu6gp1wdlyx36l4zhp7vuhd7pr9 2fjah9 @82,1 rkka6t 4guqdedm3uo \
@18,1 257xbwwv69lcssagw0 @y,1 1rdz78ojkfabebiinqtro1frifilnjyf4 @u,1 29v4vpa4iu9w5p3pmj83zhje1lbcj4ingef3eo @n,1 \
51amrtv7j1ehmdz2cpgesucvl2hjrgm1oz2fheynugw fo1cfkpnk1ta0hctpskg6sot1qm2yrlxshq0a1a1uofyo20sv3 1bd6qygt0z9v6x69zwib49repvoa4hn08f9wlgq5wa20gbpin6kg \
rczqha3vmz2vxriipf4jqhuqzuqzk2n5ije35p4twr9jreyh3nnjg3n59r 1uok1n2rnl4obabzkkromq8gzm779ucyndu3sxz1xzr9t9xdfosurnsckgoya68 \
680s1d3srchs58l9jm0d39k3q32sex43iuc6qnaufawlayf65yxz0hezim1wp1kd duwfgwtsxmke4v08rgjatc3g1ygl891qtlt0x4jjacedva5bc85nhkeaafkjgpfwvklc @md,4 -wbptl @56,1 \
2kbfjp @2j,1 1on191 0 2zzthx @11f,5 -tkhwl @c,1 42wc7t @c,1 1pi0p5 @2t,1 8eqz0d @4,1 @bf,2 2cjd 3fgg 7t6bn @1a,1 @bf,2 @bp,2 27vrrz @e,1 -3zrmrt @8,1 \
-1dwvdj @n5,1 @11f,8 73d56utq8l4g1kwl7 549m2c942qd9avbi8 @11f,2 p3sf6v @u,1 @b7,4 @bh,4 @11f,4 @a,2 31 5k 24 @6h,4 qm2kpn 0 @bk,4 1b @9,1 2 shxs1 @110,2 \
@11c,9 ko4q9 @6,2 wpae5 0 1 a1s2n 0 1 fcjwp @7n,2 jeut1 0 1 jeuml 0 7 7yqgv 0 4 1cnoyr 0 1 2paein @11c,d 6 @jj,9 @7k,3 t 0 1 gjdgtv 0 1 5 1dm4et 1 d \
@jm,6 @198,3 @7q,j @be,b @o4,5 @nj,4 3b2ozj 1 i @c,2 5gn8sr 0 1 b2q82n 0 1 5 @c,2 9 @o,3 @6,2 3 @6,2 @x0,t m @1h2,3 @u,3 8 0 1 gjdgw6 0 1 q 0 @149,4 \
@en,6 @16,h l49c7j @5e,1 -4r6v 15v1h 16ei03 @7f,1 79b51 @as,1 hh2yt @8,1 2i6z7 @4,1 -1kf1 2z60w q 9 @c,1 mgx16a i -5h5ib4st 8ja4cd8g r ohy5cxv173 \
1uw1jyw4pkw 10 -385569 15ag2jre0og74 19 2s6jzfo7isu0dnupgfpd8foov33rpz2f3 cvy2qh11qvgy6pr5kff3vbs9fwzx3q0lq8 j 3klp143yg7pv2z 12uu05kllxhfk0 s \
4ml229h14vnd0bzv 11h6ltdhabgna4g0 11 -2v9fimm3ojrb eginqzz83b77clq80 1a -1vsxt81tick0hvf01bohekruocj0pycugcddahp 4igo657awsa60evhwp8b91w7y9wduylv6jgm4g0 \
t 9ipr260afrfmbcome9yfj7 2dwljfsgdjwfvpc3pfmumxm 12 -1xbf3f5qrl83l540ur8nvlobd 4lpnrtwk1960utnghe9qvkm3s 1b \
pevqm326rfdz5jc84gd89m1vps6wm80w5i586dgmtclv3d 1fpzmczlbhxv33nofhg3y8q4kiw3g7r8fyksgauoufoxuo2 1k -4ub2prwwu2rod33xisxs0 cdc12k84979hiwuhhijyp 13 \
-obd9tjtb96ihdy6zoy6045y5vg4xjzu13jkn 2o0cqrshlz44094qhqtoxv3ednh5d6lvd340a 1c 79cfxtdqtg1k75gl5uy0cmvx3e7r7ljgxzexd4widjuu8dsvmttz2aeqkg \
bzikqj9xlolef600qnjb2b2iyx57sagnykgcbnwkh5ki3zelfcbyswel5h 1l jm9redl8kz5ykm83xh3zpiyc4l7y0s5hfy8 9lmvh6g5spm00wvg6a63dwqmyqwxpuzjb401 23 \
-75b7vq9o6fdzg5v8iyrfckzjpl50zodnmeww 0 1d egsp38ouoezzbj07a5bul3q0rccjnybry38m4klejaj9ktqnwvfc4jj6n079zmamng1q4 \
3mvckdea6qfw86nyj9mimahomwf0k6fkfzfbior0tkpansos0dzpl1uiy3dl475a85igir 1m -8hdfde8less0yeqe91kvu8cfdh30xa3zcbh5eloqljz5c3p8 \
11uq0fhwf12u52u7868jypnevva00cg2pic1w3tlvw59jyqcr 24 -8024xauj52sm7banfk70t2iq2yagu0wwvtsp0y84l08q64ww 0 1n \
nprz4m3oscjc0ce0n82v3jxwqv10hhsapvd5awsivmzlrxbtfjtf9buoelwettyboc1kqimcacdl7nrr1143mh5wwpor24sb55mhzrg7b4 \
20g55m9txafrr73hfymx8nknbqi56vuxoxuj85e8ewxdmomlfkx4htqzwgkye3kleoq7h3erch7k2gh6p90a31rmleurrtdby9cdm6o33gh 1w \
-1bms0ciekamp2bdpdk9equhwdjdu7icmq3oqk029xetxv9wo2q12nb2b6hilbablrb4sbad5jdsae7ziwsv948lxgjxfwq9pww2ff9zfuo0 0 25 \
-4fsylgnfi4n27wltnd7hbm47dcej2pojqzw9rkeeyigh0ulq8ukt0ka5dkoc0g55aao1wy1fezupnb4934bxmaec9ssf2xvfjajl0cg \
49f4kda8b7a3ptuo8e1ye3bykm8rxmzv43ww8sd78afmie19dxpocc6chwzwldx0v3nqf0v97d5eyunos24ttr1buir1mwjrfdfmhc06k1 1x \
-2gmkk09h9b6nsbshrkymrqnrv29sxcq1gziwu5kl5eyrntx4ts3xwcl8716d6ggewh730q0vnr1mnbpgeabyoab96zmdov92jvu31intj7trd3rxs6l \
2rsdpzcoa7p0dh3zmf2bmvbw9x07vysl9vlzsjzpt9qrcwnriyre04mnhj3rt00crpz1cqfm8kwd1er0wkjm2tiqwrr6b8vmz5xgmmkxoee0jn1ilkz 26 \
2njyjnnxivri2aiwi4h1zd0vx6byv94zntcfk4lajr1p9iifj9r3zqwnn3il55hyfilagqftyfr6rffnjmn01vr3tws8bcmuaxuyckxgt5oczidjb4c 0 27 \
-8jrjoktd21ze53mzdkh8pujuazza2i4coc4g18urisjku0887z7ker5z3iaund0ga4guih7636anj26ll9qqfezisduxb268tvvl4w94dek5vxvag4u8t144d \
e7ka4rnr2unu1b0e2suv8cf3z0jf1ekzh8456n9ao30dsk4qrp9mk1y5n9mq7bku411uullusms1c9chenou94doshiytmb70sesot10gw1i7kn2pxhukdmzk b8gil5 @2h,1 sbqzgqfgqr \
ikwfjoxb3sw",
  "@18,1 2g5epdy6tus5g2pyuh9fk0 @11,1 2hj26mlumftu6l0wm6a8yyexg329kv3uf1zb4 @u,1 azqtvt74gynoog4lpwzr6c090jr2g2e8o7i8gypigebu3dzi8 @q,1 \
pnu0y05u84zul1edbv6yxbuws2gn8gtj3zjutiv73v7aryhxp9zlhty1bob967gvoxaqcs135l0igy7ylxyy0xr3qn3thwq62it66bsydc0 @j,1 \
1dow7kx2ywabz53qw5a819qdot8saul9wvqz84bum2ib0z14lyiu5ms7ufdr7mvmj89tlmkr9gjvv81hc8pprvwi5cn0xuybeebpj81m6zijgvnu5xbis5c \
fzibed47yphtagvxu5gq4vyzyw3uf2wlwvmntz5yi3dximnc45xbvk6xcoc2h8ixvj6l7fb357mjiaijkzng19fee1pu6blledyn9wnn101ozipyk66kvxcd \
16n8saxi3jped8sv73rd3ytjrjjlf7n2b1tajw6mi6aykigit704c8zqqeghdxsr9u5u7qzctb3tqq3gff2kahfmhcmfmwmqbkwwxkgeww6z19edi869gjz5r6og4 \
bjhwz5kg2nhwcdrepx6m2cqjk8p0o6ertqwqebfg3h5uv1ik1tkrfy5gdxzmcueb85s2jqxnem5z06wmxa79t2ox9ydvsbglessk8gipanlit3mdu39nqhxkdrbnujrr \
qznkg8dfnjtxili5ge0sqvdhvc9pnf5xi52ghoaldrzx4rra7ujshydxre1ycq57plbh9jpqs2yttxbprvvajkrh7n1b4p61vvngq87bdzx3gitgj5qr0vkfgpc7e2avmvi8 @be,6 -42wc7t @88,1 \
dg199 @33,1 -5t16x @be,7 -2kbfjp @c,1 3kitr ntc74 53534n @be,5 0 @xr,3 @be,2 h275b @er,1 @be,4 @mv,8 4wxppnz6rfn61j86z @mv,3 bed9vb @1ct,3 7v 8w 97 b4 \
@xr,4 @8,2 @xr,4 1f 2 cxeqm1 @i4,3 @aw,2 1fud 3pyj4 2 awf3f7 @1os,8 91wh @mm,2 cadmv @xi,2 58rw1 @o,2 6nam3 @6,2 da5r1 @6,2 da5i5 0 7 2jxo9 @22,1 4 \
2hzgtd @u,2 1913gl @1ov,d 5 @a8,4 @ah,2 bmt8qv @6,2 18521m @ij,6 @aq,7 15 @x,7 @f,3 @bh,2 2b @i,2 2r88t3 @6,2 @vo,3 @1ky,7 @bn,a w @9k,6 6 0 1 f78q7b 0 1 \
1c4qpp @9t,5 @9k,e 78kcl3 @3h,1 -1qk6tj @37,1 tvvy9 @3c,1 crbch 0 616dx @8,1 hcafr @8,1 -pt4n @4,1 o 9 3h3pr 1gnur2 i -rblwepy3 12tu20t34 r f6iw5em22ah \
15m0tcoy5szk 19 hflkx0etlppwa5x6f9839adkz94fs0z9 1sxsqw909tai9thtlvgba4rha04gs4en7k j uidtx7m7g11t 85h7sfzu9uow s 2tlq4m9vk9zgkfpfd uc23u4zeaoni0rnk 1a \
-5lle9p9jfa2d2iz7vh4bt73lg2vf8jqajyztr dmtptkr02a7mv82qx91jjt0u3gblisym2blog t ymzre1dznx81nhm8tncvlrj ftl9md9gw7a3shhhbix1i2ts 12 -k57pyz2c5q90w8xhzytc \
2yarwe9g5k3bzbe6om4yd 1b 1kqgaqo3znacpi3yzjhrfcbm78kyct4m047gkxos3ciy39 4xs27elia6vk1l5nakvokrfet42u8su2cr09186yr8zh8k 1k -151814lx4z8x3ck2hxu68 @6,1 13 \
-tobwbx4ywyfcm40ybrnkrgcuemqedfnkh7gg 1t3grebc853qu27blpmb6r7ebolvkp8uy7kiz 1c bwh11nwnbeikrtvkktmido9va16x8d2rhjymmmuvtm7o5e3s36m73ipbxc \
g95ehv52lchsd15g744g974spnh4kcxzf1wd91osbm7cjvlmlkwv5f04kb 1l grit0aelzbzbv4v2blx8g16h413ib0sgx0cg 5faea6y0ofb8i6lyt4uxk9m6z1tmq3qkumpkx 23 \
-1j0sa62tp0e3kxacrv9fn1rohdy9uebknbzls @9,1 1d 53qwbfozrcu8pkvo1572hx2symlghpziatzaplki07181mp4v56tlap17laozxrin5 \
vxk2jeawllqq4bcwk0dhlk1644biu30213mepos1binyayxfcvha5j8ujsarjkugqn 1m -edo30lvui5tpi9dcbha9rzc8lwird9sa5qlagrfnk \
24der8azlc7od93zheenbfq3kseywiuznyvg6fdwrv 24 -o9etd8y6l7zpauh7qq4omueoiaid8axs9utbcevpc 0 1n \
6of9s56cwrz3r8ufeltz6390w45x3fck9uz8k8ux79cxnirqtl0y6gqqhyy81dzyjzq20m205n8e67vsttkchqsmvw04acm4r8jk \
gxkimiv4tg7pqvberj5lv6n45fn5fyf8g8ks59gh7ojevi8iefn3ri6bpvjt86mc5n23t8i3q30j7nn81fpapy6jo7efjm5lzkbf 1w \
-40a42gz5ygkhxpjgd70ihci5r0jay4fzflid7dsshopsrc4l9t93p8yjr3zi64mv6n067bd0ds7b0h943smz6zct7pdss0u3ry0w \
5n6u7iadltekkyfsx6dvae7pdt7ptbh2teuxdr5hqk6gyi2u4t7p9623wmilqq7g1vop9qu18p06ejvqoh8fkne6k2gt6jdvburt 25 \
-68vhawt2xqrlumgh6e8i9zidfl8ozi3zhnuetycf6z77qn2zyvhlzqdtchrkcl68y1spclkjhw7tbhkmkq45dc24oggl14su8 0 1x \
-p6fb5ereuw2n5su0cwzfl57vkf7iu60nj72jtrpce6qnvqgtz7lil6dmjk5nrtxyphgwe54e0zyann1e3lcg3oxef4znos3vmw5w8qkkxns \
tv86fc4mru32bjj445vn77pbky5vy4famsv78rcdsvl2aiqrjue8uskt6d1zculorxagkn2dqjtuxb4k7o73kk90a0t5b3tdcv2jdtjdt8l 26 \
8x2f546tidk8d6es4ejlhsbddbf1dha9ya6ohc3upwve9ob8e12s07d2e3zq2q4lk5cn3q8ja9xarheil3bk6cv91jztvdbr0di8cpf14hs \
9yeq541jla10ruidddyjqekfuzdyndh3jlmeex44lmj0ri8x6m4qy9ixq4cnsa789b3hivoskulyb3piqk2d6ur03c9prp9sgacugluglqv 27 \
-10jlsd09qu75j3jvfe5feeo2u4o1l519k0nqzz56t8yyq1skg8yyw9kogtrmc1ptueaap95qeamtdmsbbk2m5hwq09q2k363ikd205vbau5qt4xr7k \
1thppq8lwrhu1ghyv72pct85nvyrl0i3roc6zs3g5vp8aivceqzg1se9c5kwuku9n3bt3s5qu0ovakjac7az7u2glu1zgqaplt3i9sqwr5syblzwfd vg8v5p @25,1 1u1693lkb7t 1cdvxakmz7r4 \
@18,1 dt11qptpqklxbvljvk1kw @11,1 2kr3vjj1y7yjlrouylsfpipkt0xmniu8eayr5s @u,1 twkmwhqtog9e47lotouz9zfper8jjwyphrzgrzrwu8 @q,1 \
7h8ctj15c6ddd0dx6x4c9ihxl7vaqh0yzeaxqn1exou8sh8grhbnbwpmnd8dla4mq1icwk94dowb5d5wzfh2bexjut8vnct1sterk @j,1 \
eakwm94dpu62kgdea3sqhhfqgquz3ilpi9ntmzkekgt3uo1sonit8qz3t0yny11iaiwpuinkrw4uyvh6dims7cwbb0pnpmxjhzj350cubgnorgg @f,1 \
51j99uthr1axlbn07o3zoopkentltk689unnanf47b6ha79ethvd6xmjvowcfmhl5fjtmik0n1jip3veebameecbuyijygyv96hg7872slt7h3m8nsf3ls \
5s76kh6f7zdmk6vyx7om58bmqb8dl5bqbuv2ogx4b7kge5ftmblpxorygcfx9uiet4gvxa9orbz7fjjlxx2eakhishknqvgjkyzi28g199q2rnd0z56yqe2mf \
dtkt2z2qd9su9va7n8htqo81vaf8wfvhde4nlhsf3tqyievn90vsw11rsfgrrbjnouzflttz4dk4ap29zuo5ohil54p1wh0plaxny1e296krabzq4hij142854a9s 97 b4 0 @w0,5 -76353 @8x,1 \
-ut4tz @s,1 @wc,4 @w0,4 -18xjfv @4,1 3ee01 bwo3k @93,2 @w0,4 @93,2 @97,2 @95,e owdo784krduw89vj ildwpx6jnn5l0qzk @95,4 @8v,4 @2,2 97 b4 b p 57 4g kx m8 \
2j 5k 2h 1 @k1,3 9ngv6v 0 @98,4 18mbu1 @kj,2 2j597h @9,4 @98,4 12vbt @1xo,2 wdgl tro8w 1 4cvj @wi,2 39eir @98,2 b8utp @98,2 b8utz 0 b 29so9r @13,2 14weu3 \
@95,d @rx,8 @8k,6 @jv,3 @8h,2 @1tr,3 t 0 1 44ud6k @8k,2 3h @r,2 b @c,2 5 @r,3 @kp,c @f,3 @ks,m n @uo,d @w9,8 @vr,3 9 @c,2 b @6,2 44ud65 @3o,2 1v @9,2 r \
@l,2 3 @9,2 7 @r,5 @x,3 @188,4 @wf,6 @wc,m @3,3 9 @1y0,9 1 @om,2 atalf @3u,2 eqhpbp @f,2 @wf,3 @18e,q bpnk6d @22,1 -81hnd @6v,1 -1guddj @4,1 15l6x3 0 \
nzjz9 0 253c1 @39,1 -4g6lf @wi,3 @c,1 rywgw8 i -r6bsljon yj372w3k r 1y29fhl9ee79 cukbepu9y8e8 j 7hmopdobj 5b0elg6lds s -tcgh9z0bosct 1z2rrqvnpqjpj4 t \
4kkhtsda9gcklw2x7lgy 5wtf46z29i1ucgndahml 12 -d3e17hcfu3ng54w0 16d4i6zj5ciu33wkb 1k -9tftu6jpyvcqy6m8 0 13 9i8bs7oyuzdnqtmeo76wop8vefg9ne2o \
f7wtqxtodg9t0leml788idue02b11otjt 1l 2l9dxtu78h8s06fu6hcg8yulxyeemqfpc 0 23 -5uhst82izri2heon4kswflzy0x34pineo 0 1d \
-wv6wowvan087rfqux356q5cxz4huptpuldnmq 3rdztdfauj9c5pgkftapdfo7f2ekryvs8fyygn 1m -3j4eq6trphajdh9p34s3pohs4paf4nswdpatc \
r2srh3263uo153bad252oqfvta45ldk1oslaj 24 bxpxvkozrbv9l4jr3d5e4kwbdi9x1ajthuyo 0 1n -6crgpsom3x2j83qpxz18u8khyl3sfi9ctl4seoohs \
4d43x2ulqm113uh6q347kwf4576oa8eshewbncpc8x 1w -jmg5dhj74a6sa82r0cth0klmaqgniiiagrfjv3gz6 1gddb0y78vccda5q8p1eiyt1dqe83esxhsyrvs8g2z 25 \
-528r4v79rkdn9qpfm6rqrcqi7izr3kypjp285fawum d3cbr8jt7u33bjfk69cmqp9cflk0up8dg8oyy240qr 1x -2xvw2rpm5s8wshiqf0ne3tulw6sioqlehuti4ly4kwmck0nhssqo \
2u8g5n86xm57tu0tqllxyrpk7ynyj6ye4edm10x4pyzyaw74bfe7 26 nfk4k4ype19v9cogm2p4v72320d01g7ig660l5tjh8oex8pyjgg \
kg38bufsbmn5ysyqx4dzr541lbzpfsh82vit06mjlee26ftnvvn 27 -1w10bqqjuterysbd4fznwu18wcp78l0cywfx6jdvnofzkbagvaer9r6rk \
2vvb5ppgfde23jhsdb50ryz7tcl0eko8l8dozlmmtdb80y5qe8z63verv 3hv241 @4q,1 uxz72oz 550xd34ws3cw 3j3dikylg1ki9bpox r2zqti1s66qb5m134 @14,1 \
32wb5hatn05ul0x2tm2umjybqq8cxh67eo @u,1 a2gi3chmaovw6ojioug643w9k6n0w1yv6cgsu8 @k,1 67wp2kcr21yo4q6hvostd42q8izifilz1k6l77w5bsw @g,1 \
27ktwtrwx1voxd0mso33h5k37mi4m4ynzdcrpu4lc73t9e8xoyayo k7363zy6zlqeosgil5z5fsuipg32u0po4mnux7efpl6k6n44rqu6r3vf1 \
18qmocbx6enysqn5p4hfixrykr4l8wkyv4f4k54bt3fpvhdxvjy8foivb4z474 efgy040iyygnvxbcxbk4zobu9awuw1xo4hr9jm5et7swzwwwvprpaac0psb1v00n \
wvqaal5w9fhxdjkajqtc5zvjc7zv9z96clh866us4s0bjupciumkkd0dsv85ts511j40 @ks,4 -xmtpx @bv,1 6veu1 tro8w fh9l9 @q,1 6veu1 @2t,1 57 4g 0 1 -cq2p5l @2x,1 1fknqt \
@a,1 ucdq1 @5m,1 8bk23r @6,1 @br,2 @l4,4 qzd jr4 @181,2 4isyrp @c,1 -vg4dz tro8w -vtz39 @y,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf \
l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 eu25a28ulfa0pwvv amkd7bfjcab48rr4 494szcu1gd207yxy 5nyd7j8tbbfl51y5 6aodv7 @y,1 @bp,4 @bz,4 31 5k \
@a,4 e p v 2 1j9wmnh @w0,5 miwj7 @29w,2 82g49 evu4g @9,3 @bw,4 vi1ll @i,2 8gkvh @7t,2 2dbp7 @7q,2 13znah @9,2 mh6yr @7n,2 18xbq5 @1is,2 hgkap @bt,2 \
38k7vt @c,2 37di2j @1is,d 9 @1ro,3 arpd4p 0 1 5ro3sy @j1,7 13 @175,3 3bvik3 0 1 d7hydl @c,6 @r,2 @k6,1 @9,4 10sqrwn @1k,1 -23ixot @1j,1 1cc897 @4,1 v1eqz \
0 1tyzw7 @6,1 17igjl 0 -6iyx7 0 o 9 @c,1 24u1rp3 i -4bmr4c165 59pr19xmo r 22f5wrxmmcr l6f8jplkebk 19 2kq7elhpxbxz2x5x9j2gngd16s9x8qucf \
98u2nl4m8t4nnfn53nuymcqmixpyujal8g j acjt5mm14m39tb 5pjpgh1t10as1s s 1363j0gszfpr43ydl drmnov01ssizoubk 1a -frx7txngudsuzm61eimo678hc7m17dw0spbildr \
u1u05h8v3fe7gwfrjrt7ve2zbcrcnj975802q68 t 1x7s0g5qf15nze8uy720v6v 9gdsreei5h28po3ggqo3269 12 -cx18le1qa41kuysn6ifb4 jlth6rg2ul7l4bpw0dtu9 1b \
1g0bbmj96pgru3kyw7evr5kjabms08i9szz6fgrnq7mtd5 2n93ey7xd5yqbn8zcczy9erqg8hg8vvth299jz1xxg4o26 1k -6mjvgje9n7lgyvso5ojy8 @6,1 13 \
-clxh1kszjm0h8xw393yjo2bkkk54dxj9m9s txys7vysl4fj8ixguun2pm1qcwd478bsngp 1c 5xjt0utqoee5nnlpxiesqfyzz84jjfmeftita0hj38qvbfv84sx9a3nnc \
9etkp7s9ghl6uu4f69pvsuv0ctahdb4as8a65flta71c4czgri4a5h93d 1l 2vsfubizjoaigciesfllzu76utmgl4v6zgg @6,1 23 -lk0a4evdvx8t9fq3pdhp4f7a2al76b6i2o0 0 1d \
4wa6pe37l2tc6g87vhekn2j1hiqd285plaqzfp21cn5nr4dt3shoktem0yy4juuwz hoqo1vxn7xnh3x7zjr0g831etuqzd16zx0mp89r5ert22wzgk09yc1x8xmfvw6o7m 1m \
-g4vtg4jz5a0pp3cs2v10ir23ragkn21e7mw82l8g 1ykl12s0cwt2jhlv1ahe4hfqj2sq7wym514t9lfbx 24 -uw6ohp1d7mohdtv6f96v8kam1oy59zu4wzugg74 \
3czac4rg1k8oxer6x2jj2jlu1uie3a7wt733vvl5 1n 1jd8zju36kqid09m7g3nrxlqrdp0uop7ieyhxzo10owujscqpdc1205q8bqz863et4qbht7thrf1kox3fimtqsw928dfpstmubk \
56ueernwvewrdo3ncr4j6k47zldn8z5ag0zpbqhhqx6vzc3pr5a9np8rfmteemlwufq78ug799reijwldnqw1racxwc51r4gk81 1w \
-35hazi9oir2kj9hl3dquc1ohfskmrx88zcv4kv6up8kz8xb7h077p0phjo22p8cw9d02kt08q9p276zmke7ceqyf4blt9bjfw8w 0 25 \
-21te8a987qbdp1b586212go393nhud7ws824ojn2xc6088lf5ip3xvl3elrjtaz6aoh7u8y837btfl8iuylx0yp9p3pnoirk 0 1x \
-6nqy0rq8gwnvmo7564r2g34phm2k069f7nipwk9fltpg0w57x9oapkpug6rys90z0211q121wghk99827oaldt9llnhvt73gw0gpf8tldxr \
7lr3lqixalahpfq2sra1lzexngo56ylno03w8naqpkmhg2i63df1mi0oozaobsl4w9ix2kuea9wrvnnk2vncg7d6dguph3e6v796auorj85 26 \
6bahj8y9z2mx39lfckwaw6y58ccgxxlh912tqc7c78uk30vnu9b26x8rfgr29awaqrs6lhb9wav0t01nrur4a1rpsot7j7yml3j6wrp4w00 0 27 \
-3dqr4csdsl3mtb5z35nmuxnpzkuqkr60i95uavi27rkthxny3g72put1my63rvtt9wsl121n7wedobdmyupjsvapeqn8hy9fay4ugvoz5bo6akrocg \
5mbxg0astx7m2whknier7m38hdhgiwunw1rfug8wn3tma75c2x7x1q8hllwrbl3p4qznmcj2bvmhyo50pbaiw2u9zsqt5xiaxtwoqc7x7dnwpw1k6n @1y,1 @27,1 gndjnp8kuqd 7252ukj6sruo \
@18,1 38krhnt1bvjo20xtrv4f0g @11,1 6xff3flwnrei98lfkwekpaltjp7qzc69mgw0 @u,1 dr7l95g11fcc0496hvugn5muenm0pvkb8enf38nwg @q,1 \
1axi1i1c5691imvtjy8boz2go4eqghs2q14nq7k27e62ak9lqtjuxtcqwbu97bch9mbg34m243aov51pn6ptkjjxvzuwoou0zif4 @j,1 \
7o0w91mnvmufi4eto7o12zzikzee22i9atcayat9ekqlx7iphyqtpw1ff12euguqnr73rv6f2bjn1ptnx18q0taluo5w18yt9e6biukbm1ehs00 @f,1 \
efylvemivroois53ytlx8mpi7s34pk4ls6iacsx3yzvqqpdyr6tagjyv4x68zeqvvxq5b1s9b8thica9u78zavc8nhcyalxz4vs1s9ajgsgrukqqg3sq9s \
1drnc0ttyxc2qqeccacixz2sxg748fps16c004lvllmnb809e959p5ben5mdvmwb4wiou9xgzcxjj85nfp7ubvq4ytgruhxeq2t2twpph9x1ob1o27v4qyk5 \
3gn0m6uf1u492878ucsy0se4rn5yvu9k0hs00007qph0lgkt54rjypm3gbkbbc3typ3odimffkt3a7agr62dug64wnrdmd9vcnzbrp7bfrzjfxpbd2jxiwk9aao0 @7h,6 -1fknqt @52,1 ejhwh \
@31,1 @4,1 0 @7h,6 -6veu1 tro8w 5xzpb 0 3jom9v @7h,b 5dm7v @u,1 @7h,4 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v 2bg3uyiqeabpqt668 \
6m386i327vfeo33nl bl8jaslnzfmkq1uv4 55gbjh3rryrau021r 4mw7px1gsknfhmccg 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg 4kce99 @69,1 @77,4 97 b4 @sf,4 @8,2 @c,2 e p \
28 2 du46mn @7h,5 awbu5 @jd,2 4tml97 @su,4 1 8xngn @9,1 @1qc,4 g5hxv @l,2 2i82n @jg,2 blggt @6,2 s44d @82,2 d9d6p @o,2 9jp3 @85,2 oehdv @13q,2 2bj3bb 0 1 \
46c5t tro8w @7k,c 3 @f1,6 2 @ep,2 9xkb1 @em,2 7usdzp @9,2 @24q,4 @1bd,9 @iy,j w 1 gjdgxm @9,5 89oqgt @8w,4 b @c,2 1j 0 1 89oqei @c,2 1f @l,3 16iymz 1 1 \
2d1x9y 1 2 @c,2 3 @c,3 @6,2 @10,4 @16,6 @3,j n @1hj,4 @1im,5 b @9,2 z @9,2 gjdgtb @6,3 @c,3 0 @1sr,4 @1ij,a 0 1 @1im,n jq9sx9 @5k,1 -ujbrr 0 2vz3vp @5u,1 \
1rv6hr @6,1 13f2t3 0 35g8r @g4,1 -cicf @8,1 o 9 @c,1 m1sw8k i -30rqw3yt 5g00uk1s r 6vnhm17mw4x el4dtv8fwu8 19 buwext0eo50lvg1htbcnookl16obriiw3 \
fx3qp8xynsuwafkswg6mnbgam34o5cyzgg j dk0d2iihfpex5 5ybkzgaxsy4zk s nwrv9630is4q7ll7b b2r6md1fdq9cng3r4 1a -7rsjkkq425364jopm0rpooe26l9d7qa7b0fgwjz \
heoabclxdifd5y7wpcd3cz71gphartb3r0czp4w t 9r4j886s341arcbs2gwklgp 2n3r79dw8541xkis3jr80dg6 12 -jbc1es4e78fcdua9zwg 1w5l4u8a6levoq94isu1 1b \
5v6r9fspziym5g1ygsbe99owow1k1jkq5w8we5v0ljzs3n glushpl39iq8lq74jwhe7wj8o4d8xd5dtlk3uls9xz1sjc 1k -21ojgkobe5rfr92y0dts 5ogreioujs8n26rdkei3 13 \
-wxfanly124mk60a32wivh8k4dz4jasb99w5c 16o5blleehhua3b0awzxt15ygdsyuvcc1ou4h 1c 9h5y7hir81r8yxluzluw71pbgodzf8v9ow1ct73p5f263r947f72cge3kw \
deu2bsdsgdd1rysi0ig2nmeakazk35tzipaocmkw3611t7v6t91bity7lt 1l 65tj1w5gpzv1009iv9fgkfqczl1fskcngagw @6,1 23 -wmcdadcnzh5gnpozlywrkiyd5iojnmorke80 0 1d \
1njver7ovz13fr1abbhiu26n2ruq7w21nndoeiukfl14z0pr2iyucinw8aeuy9hatzw7 59mrkrgdedefyx4tpm2ey3nmwmkpc71l5txci796ncc74uj7rp68jyzzymqbap8ivucg 1m \
-lud64a8z2w280mjs2fewuylt33x5atbndi2066tc 38qjdbds7khgcvzdbzh00owdu4313tk2i1etgeqrn 24 -18t1ygw410fgxu55eeoyv71c3canvi8kmv9xio740 0 1n \
d5emttq4hof5txp501tsube4l4xi7pgx8mpu3w54cfhyy3440gt7y8j8szjfm18ssvwyf65zx8245zit3rfdlmtfgvlm1hioqy9s \
zfc208yxorpgbz9qoj3xmtx4fvovpbpqp9pinqj00ty7jx08oh13jpf2wb5bkd0zkw6vjlz0alqn1pfx5cfwsqyyvvfsdaw1upmt 1w \
-3e70hn5i4w4kzq6v8cyuo5lsoma4w28bdmp8etgw2ztndnyn9uxjhc8dmevtfdvg8ua7d7dteyvhgv7e5k14fbujbn8r2t1b1l34 \
526v56f9ye8s1plyo2q9y49vhp3jyh3odw8sdod004a12ufgo2fl2tcfubvm81uzxub9ndfabstipyhpb1rzjja4zerywr9pz8sz 25 \
-i677xlwd00rr6c7em335f3f1f99lxsh7uu9f8ura5td8omqls0cwsragakz0s5rxhviovaj739e5pno6hp89jy3yk3wz0dszk @6,1 1x \
-1pvd9bc6ocex6azfe38mgaar3pt3s47e7foq7cyvw0fcsb9x5dr3jo1b57uefjy39hmyfku3uztxibevif3g91t521mz8u23yf6ikvidun1r \
21dd1gmb1dniyuhrygrx3oy8533k0vs2b9v77hff37m5t59xrd5r9f2n0c5ls4baps6uxav6q8kre3pf9rxu64p6oglc3ixmpjtnvqo9z4ks 26 \
f3z66bylhwroha08aswfir9iczslntoxm32f1ugnk1yizmox8ts1h6vv8xjnvfl7ez4g6tn64xvdguslcvnxz9zusltr1wz3m00o08izpxc \
icc9d5krcevqpmfzm6z9x8k19rw07y0ktgssvcurswjgabhfuaftcrnr31eg12tog1pqbpsok56uixctfzgjj6ao45c0vqeodyeyxo2hs57 27 \
-bsbj1cef90pep92tvl6z8ewyrvhu11z2cxy1zds44rz4dsvlyw5lf8331zyorgo7xmu9grxbewk5j1xcpjj78la7jivh1wi66cq6ynu7e1f2z3629s \
km7f5tenn0dik0xyvskykczfjrn5yq47sndgwtmlehjvet0otqikptwl1kcjfgolkcr1wzeq6yk6uusc3tk8ua2mi8742tyz9kxpbv3smwab3pow93 5ig825 @aw,1 o403zl13pfv a4o1lqov1szk \
@18,1 ob6kr5k2jrgmflynng1s @11,1 jtmyb5u6bpmx3vb3k1u7xz2hqjtc5lmc5sutc @u,1 za94yxtcuidghxnv2ctvqkhi2qk9ycip0wnu5i3r4 @k,1 \
ckuguhh1anvmd0cv0rokbmwbmejpjyks64eojqjet79aeq5wqjia7gzqc4h7dwypc9j1bvh524hf309fz84o9v3bou9ph7fti4sn4 @g,1 \
gtl5476kzl9m7evi66k86inz2o5fov5jc7ieuvsd64duth1jhm3c4wk04vml6ujeqrdw85n8iua9sqr6nqukgi5re65gxu1kvh40fkfg8m1w6tc @f,1 \
1jqs70dbzagvtrbgt603mcjo19eych6kibswlzadlxgssbitlz6jq2omqiun3tkud6fjm6l53an0yy4brviwv2wiv36atjso4liqgxqstumlxzk9ot6ll34 \
1rujvuxqrm2m0mnoxmwcjhp954k7bo9eolntskuo5uau0pdqoh2pdz5a1nr2dvlnk6rev2e3rqi84qjp3gd2v3izahxg416vxs26zozmtie97tvjd6i40wlc6j \
4cmxmv5ofx1arozqhi6iinidn4oix8v1llro54zvoz8nirft2x5f5o37qr3vjn3v79ngp6osaoj7g1sic361qswdl2mfp7ld6zqq3w7q7wb3f6q9ut0ie8l7jh7l6o @v0,4 -9a3usn @2p,1 \
-1s1ewh @o,1 -1s9rmb @4,2 0 @1r0,4 -h3hti5 @37,1 -10xqvb @am,1 -drw37 @c,1 cwg07 @ly,1 @bi,2 @bm,2 0 @1r0,3 @bm,2 @bk,e 5wyt2rmacwon73m4z @bk,5 @ba,4 \
@2gy,4 b p @226,4 2j 5k 3f 1 @po,3 26n7jh @148,5 kl249 @j4,2 30sk7t @148,8 4xifr @i,2 457bf @j1,2 223q1 @6,2 6gg3h 0 1 ai0hv 0 1 ai0fx 0 b fesab @f,2 \
j9e2j @21z,2 @bh,b 1 @2gp,2 7 @c,9 @2r0,9 6 0 1 a 0 1 l 0 1 1s 0 1 erhmme 0 1 1rvu3q 0 1 23 0 @2tc,4 e 0 @218,4 @u,3 @2h7,1s gjdgxu a @f,d @2g1,6 @2gd,2 \
@2gj,4 @2gv,2 3 @9,2 8 @9,2 b @6,2 3h @2gd,2 5igh5b @6,2 16b @6,2 1d @f,2 11 @6,2 a @6,2 @2hp,3 @u,3 7 @c,2 5 0 @2hs,n @2l,4 @f,c 5 @2x6,6 @60,6 a 0 1 w \
0 1 1rm7db 0 1 err9g8 0 1 g @2gv,2 g @r,2 8 @5o,8 @2ha,1b 54e8av @9w,1 -10hwh5 @9j,1 -1t2jvr @4,1 16evtd 0 7c1v 5yc1s 3ke0b @9c,1 -8pjf ilsnk k 9 @c,1 \
eiwbgs i -5udx78wf 8yry6su8 r 8mkqgsvswsn o0rzbjix69s j 3q130s54n 1e9mhdd59c s -7teaa0awxzsp 3qobegcuu5beo t fpboqw1xp5oqlp06dcwp mehk8eqt0xf6r4m69nsw 12 \
-8s3m02xnpfyn6mtc 11ml8h0c9eq5si1nn 1k -8xi5jmtp56zw1340 0 13 hz9nve55jeniqjvhwv9fd0ginfuhog 1rog0gbt7jkxv2ap8b1oslq432dxqcph7 1l \
1ra0llvn02a92fjduyu6dw2r3zsb6m0w 93hps1oqsif4fr8qwfo433qaq1zoc3n1 23 -3h7hbyc3n4agvd8auhakrhy1a6hepvy8 0 1d -8pzst6ifnv2ss2n3nn07l0prnak2415wc5rt9 \
z5j4rp0s7blr9gtrgbohqj8py8olwpnoa4uwn 1m -4a2gkjpxl3jbskkx732vj4955swto1xlv591c 0 24 76e0srkesi8rdpxrx7u6xx6n2fjpsgddg5c 0 1n \
-r4r04zz62q7fcykgb1jysmugsfi60l8bro1udc00 l31jrb0bps0u7qh9xtgj0p6vlt7aejokway1fusaj 1w -6azd5aszq9lrasf6y0tvcvfuc90gk0pc1l70n9ljbv \
ged7d8k941sni0lfqawusjlckypo3bb494ih4by06s 25 -6h0w39eyh48ub4u0hh2sz0ysj7mbmg47nur4wqzh5h 0 1x -18ci7mn1flgxay823he2tc71i6zlx0f9dgs7sobae8hdl33ihhqq \
187ayamnnzh3lo3gd6pjhiqvhz1e04oels7644rcdzv1d258dy9p 26",
  "1d7kfe0lzbrbxchrg45hgllo07oj4tuv1lzwkg6fz7grzmzrz2tc 0 27 -2jdld28wf602bhxetcssv5qun2sm94h27yfz3ht4jnebzm3l95lxf5t2cwx \
4164img5n5qt4r3gl5plk5vw0ake3sy73hnejwcjl37nkofg1setucypv67 3mq2v7 @21,1 29flav0f dcfjmeuifhfk @18,1 74l00d7kewheqvrpc 5b1c1czfmmqtl6w3ox52dt6c975t724fl \
160x19sz3x3dn6lw495ef3htnabj3g74sg @x,1 emkf7y1i2wfqsdtwupp0s0s3jyltar32popce8 43laub52a0g5vi5cxkq7p4wc58of0tts2a4ma2zi1p \
20o73eaotgdn6s5y9hcbbos4ncb1pfdznwufcd8znb4 @j,1 4g6upkgb5jv96kfxrdffxtg1p9qvy7c0rrjlpei6opgrorboq3if4 \
t183q38bty5tr0ox154b8dksuwvmczn0p4oido3x0n4pqhhlyhd62lcdfn 1v5zvr588binadb5lo2p9c7sa1eqsvgvan5dv94nzfuaj7eqqwu0y0zrjbriy2o \
vhz6sez73pkwx2od3ukk5l4r7pg1d7lbmx386h4gjqfnv3mowj9h2oqod7nw9kht1 1zhiipiu7l289mi2x9towulgizjhlsyxa6xfmnnrbderen5ql5d7ibz7ptpv1xz8grhitc @1iy,4 @qd,2 \
42wc7r @2n,1 5mfzb @ef,1 21g63v @1t6,3 0 1 -6ss27n @y,1 @xu,2 bww09 @i0,1 86opm7 @1iy,3 @2gp,8 120y4p @g,1 -22skn1 @s,1 -3l4d1p @4,1 @xu,8 \
7g6x2c5xp9ijpoep 5ba6lnpro55k4dvk @xu,2 cg5hw5 @2vr,9 31 @37w,5 e p 2e 1 @14n,3 116uyst @2gj,5 @2vr,3 pwpo7 0 2 36lqor @2vr,4 @ew,4 1q9b 15v1h 1 z4sq1 \
@o,2 bf7v7 0 1 hxkid @x,2 12wgyb @9,2 4v243 @23,1 7 6wirv @et,2 2tddjp @9,2 20z4p bwo3k @2gs,e @37z,5 3 0 @dt,4 m 0 1 fiu54 0 1 g3umps 0 1 u 0 @37q,16 \
@3,6 m @9,6 @20,6 l 0 1 3f1u92 0 1 d4bmlu 0 1 v @20,1d l @1wo,3 4 0 @2tf,4 gjdgvi @20,5 7 @1o,5 @1l,t ovqwrh @68,1 -apdu5 @kx,1 4rmpxl @60,1 1q6obn 0 \
1c1ijl 0 z5sz ilsnk -3son bwo3k o 9 @c,1 2x5qe5a i -2rhno9ilr 3ltqt0qkg r 935vy12qbb9 17h86zlpb7gg 19 8icxi2ydpi9ebm5srzk5k5is04a9phkl \
qa3tykftjlgukzne3ls6azvhbgbd0hocg j 2rspjaj2col275 199uf65xqppyrk s 4e79flitnv79c93vb 1h2et2llmaze3xkkg 1a -ogxvxqjgkicqhgkcuibpi70q5w87l6pxl24ckd \
1s5i9qwtt24p1zhr5lq8avy2bjfhl2ltwtggiww t u25ugikihorz0f51csahg2n 5ljwqovhkoj7a2qofzvi7gw4 12 -ex1m9zmf0p84lrbd3dhc u3aupwn8ibpt8dyu88mt 1b \
354lb941nxibympj0eeb6klxzsnu0b0hetoe52gt71cjt 63ajgn45rzef2z2exg6of2dgxwusmzww8ljy3ogtvn63t 1k -awqppiaojo90mtgav75s @6,1 13 \
-1hjkuh7s8l8zrqewsbavl665vprt1rykubif4 3m02vj6d359wxx8yru0yc9f0he47zsmnd2b2x 1c p4a0voo5gifezw9qa90472wrjmlflns1h6g0dr7q90dfsa2ep31tqh7r4 \
11pv6phltp0drwubxhqo7e5bx1vg66dtnp4w4idb23rxo7l5u4s6wsboan 1l bna5x0im7lounqgi4ki4qihy4f1szwvqtwjk @6,1 23 -2q6t9e1il02no18qldka4siglycra1ixxdo1s 0 1d \
bv4a0ptoa6k0yul3n3l1i5x0xtzqdhww4emk8b8jxutwqziixq56vgdprbhax7r8fx 1fa77nkpwo10kwbmjimmxo8ijxraev2ln59x6kb8fx0nzxb2jab59udn39lbohi714h 1m \
-1j3pyc6pyg3rt2ew14jxbtp7vozioizky1u569ivb4 71c6rzlbg91tlxzj6l6wq2ms5rmame7pl8vtdc26zh 24 -1tpbakdz74f1x7tkkicl20u6r91e4r6oqaf55ud5og 0 1n \
bhvvxvfzjgo8r39fpldgwg2hl2pn2vexj6l51cztji8plmkxt03ekz57clwklgtwye3jhfmvjidevp1saqm0jvz0duhp77w00sg \
103jzbh3hhy5e3wmgzhzpyo2js3avcnlad7b2z2xzlspu1uxu2g91lc1xsq2nz54bkdx42dfcap6e3jpvf7of0gtpliaoxzkg48f 1w \
-mp69avr6q11os7g8w5amqm4ct5sjixkks74z0rym7dw2m2uxs9l5rwen91uwemabtyyar1y94q4k0arnhx3clr3hlfi6vd1m3gg 0 25 \
-63q2i8ptjhaoyzdl6dit6kq5ldq83ujnvmamx02lcbjcpupsqeq8zzxdtkjobjdv8iaml3t5f2u3don7m5lb0dri0x7dfegw \
c16nrtp5tzdspavhntzwnk0uld3mg7v3gefozozbv9km0mba0tf0j40n9kovzppfusn1csh43ke4p6kmh2k505lwj63kbbutdet 1x \
-7quzbi129t6h4w5c342fybh0anmij9gasifi98v9s0abmf8uq7qsljy1nmxsyi9gh4lq9n1giux1v0peac067sfocwzy0cg4xuo6umzbz61 \
8xawygwkniwtjjodppa0htt0uxmj4wmho6gvtj6t9lireo6vojjkkdydafs9f5fsdpb6y5e43184ovvbi1vthktmeml45gdk2031dhm17ev 26 \
7ov742pk8mduaxea88ouco92v89gtwxnjamwyzotub8m7267gcylzzpxdp80rin1x86k4i5oi6mbjfd03u1ggwi79nu8ln3u9nlyb12yqdc 0 27 \
-1wauyfq46wh1k99ii8rzhqh61mnvdlor8ltm4j5al2nsrbmqnn55rarxeix2bftwv2l2117eydrgi76966i0xx21ja8opopi8xzonl779q4oly4veo \
36vi6ipikzh7489871o5s8z7ovv4d7ki85fysxsmacsmbdsgkg5t7ukakwprzkij2evjnfaaim0odkqrz33h80wug0dlq4ks9iz1w7xj6xx3zif8cp 23pq7b ntc74 74p7ywfnx14b \
2oma7j488wkjk @18,1 54vgy9nt9mpqsrecqk4xs @11,1 10rcm6fngmylpbz4ou4z9yshncg28viamez30g @u,1 1npzyq7st9nw4g9m6gfuttnk7jgwq8ui72i9tdo5yio @q,1 \
agtfr15d8tucny47hg9kdaxyenux203gbqhxdh9oe6tl7ks281q4kqe0w97m8p9lr7iwkjimr1yjxtbw4d07cs74173s8vz6tb7k @j,1 \
7m9er5jf5ew5kjhfgfcp2h6vncns06j745i2qeoc60nzuqyq7zf63dg29onkkv6wjn5ub3j8musdp0i9d4hyvz5tv6ks2nxc1uazjl5m8i61beo @f,1 \
8h50057b4tplqhdo507y7hvep3cjtdesfu95grbvlo6njvwujohwhefuahpie4l1cppdgrjj99i4utvvdznt79d521fuite3rlizm9ktfp43c2wfvburi8 \
1z7bqylao12z0s10stfo2r0xw2ggro9dawrprzh5mt7fhpw6hk7sitr3ww69z1n8acf3zhqiizb3axyqij8szuwcpfc0xpvrk9sdo6i62ll66hmdyx2scsg03 \
4ujxbnith2b68l46g7sjq62zwhqdlqw35c282di49t12p11ypgttvaqehwmkth6e8lsqnmg3utrpesxv7vwx7d8s7ss0i48uyhqxhx8l3d7jh619ogsb5qb29oykg @c2,6 @12f,2 614ub @12f,3 \
@c2,6 -42wc7r @3b,1 2e7lwp 0 2d0vp bwo3k @c2,a jq06r @c2,5 @qv,8 5738ybzv90bzp1s3h @qv,3 ba1qtb @c2,5 @26g,4 31 @sb,3 @c,2 e p 19 2 4o5uzp @1hp,3 @qs,2 \
jpvyf @12f,2 9fsrb9 0 @bw,7 3wtwf @c5,2 1aurlj @be,2 bl9rl 0 1 fpu0t @bw,2 sx46v @9,2 15n5z ntc74 7 mmt47 @12c,2 2fxn3b 0 1 2fy0mp @19w,d 5 @1t9,6 85wsat \
0 1 8dgomm @7q,5 @o,8 14 @9,6 @i,3 16 0 1 gjdgw0 0 @kv,4 @8e,b z @bb,6 8v9be 0 1 gai7ly 0 @nm,5 @o,7 r0r3q5 @2q,1 -7u3lh @3s,1 525r6l @4,1 glgyh @3e,1 \
erd9 7fx28 odq09 @6,1 -1vogr 0 o 9 @c,1 1mxdhmw i -aj0jjm7h ejsnwrgg r muby84q1at9 1xlz4gndo4xs 19 32i6hg2653z4j7yzv1ieeazc5fk3bnttf \
62so5d6z3f0nylocyr9trg2mcltopqnmkg j 283pwdva5vadp5 x3g2du00o02io s oy14ahregbr4g92wb a9gfjfntwjxuc4we8 1a -jdaipsae8uilqzaenj1fyqv9cdqims78ou0vzv \
1fzvona2toxiqe0e6zqiwlc2r979o69fuh8zzeo t 8cinfoecxxm3ds1q92wsy7f 2n7x4h2o48l9s4kzr1qokink 12 -xi6980zi4w30z0gx6o0 3jy2krruej8p5gdr7fn7 1b \
3yf015mbvktq1f85ybhmiijg1vn9mkwpzdtaw7px53k3h1 ae43uf4c5d7eaym1c8jkgq8x7fh86szggc3zge6jbm49h4 1k -1buziwflmrtlf28s8q2o @6,1 13 \
-2os6s7bpf5dc650kbbsjgje3xo1d2qwajsao 4qjv91474zq3mh5g024mq3ow12n272fhgmpn 1c 5nra8ls5u9z1br20j5w5h4wctvmm94v9c1fsgykxn94a835dsum5uxuqo \
7noz1dqmclgo5lb7bufq8lrnow1m4p6q68cnryux9ouka4gdiqjc4v1m5 1l ihhnmz2o47k2yqipyblibx37r0di777x2ww @6,1 23 -bjtjgs5mvtpjlk81r28851a22p48tm9o6ccg \
e7nlr3clez6avfgc06dw6b2o37x6l7agdw4x 1d 4eqrsbmasrcjnzo175boa9ckkcfok3970tsrgl3aii0h38xnr80r4inrkr8bffun26 \
i0r56verrco2xxr1aqa16e8d943w8a8d2poqi2eyzpp0dxzl9kdl9n8vbcbhnrckbn 1m -1b325mtqjai5om0jkc503cujxb7uoxptga7akq9s0 \
6uiwx3zajcmb4wg5zf56snkeiqv7zia5cc9id0koz 24 -2astt7qbe7vu7pj5k2hwb5ppzgv9s1iyhi3z7239c 0 1n \
5jalib28krv13i26o51kd9ivzltbwslksp8tek7gfxn2ae5jcfroclnpyxv70vbwifrhtkvikgd20pawsmidjj65zxl03gh1jy0w \
f0ikvmw72k1qisq0cmye87ljzsaqdsg1oyw9o86n11mbn0n3zthvuv19vka45htyhtohd9nt5brwx0rgjolzwly2xfhio3bhwjgt 1w \
-a3jqvi3g644iolvojumipu6ha8yismytb0l1yyuuicg77lq7vuuh8b8egzvtd566s3dwwaclbfmhubqiy9v2c5nljlh5m908ya68 0 25 \
-85sq8fifmimxrrs3ojc4wbjugljvk1ymfgfz61nsokxr13xwaj8rbazl3shaw1b4rctcapj579n1a9ackda8fkrd7ion5quww 0 1x \
-34imh0tg39t7xn8a0mjhrsit5uuwla0ku0osvimvdzc2rflkqf84ojr1ky1v9dccv98ifnjab3mnslot70lqdidjuavi34cz8uk0k8i7l8y1 \
3qhtjimb7rf7h4nwpifrzqxg5jaeguhkx2bxudjwjn5haqfdj995r2hj574u7mtgh8u0go7zg2d5au555frg1q4xntn2vmkwu2vhio8jcf84 26 \
s3omzopqgs8sngt3kpzuqs8muh3cbyyxjo34lsv6al6dcu6lnzznf911ouho0ct41atp9s3x1h5q6c46bbolic6mulaspdrxilus87e0ydc \
xmgdvnksxusva5z6dlxzxqd1dtlm7me89kzgldz4wsdboludtbafrmdsas7jwpd4b7i461zv0labpjaacxv0fj8eyerpwn87ipvdo24u3t1 27 \
-5xbmcraiogwxlr2a6g0h06udlbi7o8h244k47por4uazaua30hie09w8pvlucelrw9neqskpvpb0v7threpkxupvwwhma85x6kwwh5f15sfas8m4sn4 \
ael3leql2dgw3z2da0q3qwh4xogg85njd0j97uex557jw5ihzl19w2blhmy3g79xuudvdi64e3evwsfnkltv7y0izhyfgl259juogus0q291x1volpb 1h18jh tro8w 3q1cv983oat3 \
1i53bgy6mru9s @18,1 gw5pq7pg6rsatr6d1gqo @y,1 67a6s080txdohxw2h09vhl2z05g0ouxoyt1q8 @u,1 26cm6xegwl05bc0wshdn8pofqm1yap3vwgs8ebge0w @q,1 \
5b9i7zko7n38vo0y4twmvqbv49o8s56vdy3c0qk8vgkpzqz0dumhppxqyww7dq2uevd2q2uartmwr177gjc9ja4w2rs9gc51j5r7k @g,1 \
sinaicdv0m59dn36ykduuzdtzhad0763ihcazgbk28xj1sihxqhjqg2nch6x1f5kbly962urkzycm1cgik04iher4fndyqwl26bq3yr0flf3u68 @f,1 \
sdtvse8rav95y8pbetwvht33xr437mnxbh0g6etmx83msqu28kw5kjlwop67wjtzruxi0ydib5fk2f0tll80zph492ettb0p19kghrpx6i8inlna3xqkc1s \
jd8utlw3tqxbgrjdh1ghc2z02idd3cmmj2u17tmiu9y1y3vm7xhe11v1wmt8hagklpk1h5kbxkt8hs6qmko19umn9yhdnoo359pbs1tfx1mhoe9iugloknff2z \
1bfk2vh3btfij7gy918bp3h8bsivwpjj91mc3wx0yahqfv7i2c8kv9l5k6li30okw75s3z7qddyj4110gfkjtc229bn4i1crnju3f2wr78l2rxsugpa0hy4fmqvjdhc @1u6,4 -hnp32n @2r,1 \
-ugm21 @7t,1 -2lh2o3 @4,2 @31,1 @zi,4 -g80e8f @8,1 -1daax 4ng5w -2d0ib @3f,1 2v9wet @2qi,b @8n,e bfmk93qgy15pdihdv 99sffu2xl5auz8oow @8n,4 @2qi,8 @zi,4 \
@3sr,4 1u 2 2j60p @3gd,4 4 53ed7 @16,1 2 1qla2d @85,2 n9f9 @1a,1 @2qi,4 9646l @8b,2 audd 9awbs 1 20ll5 @f,2 cio6r @9,2 meimx 0 1 mei1x 0 b 249vk3 0 1 \
ybip 7fx28 2 5tcn @bp,1 @2qi,c d @2mf,9 @1q3,6 fn @f,2 2r88qr @1px,2 @3o3,3 @1q3,a @1b2,d y @3tu,f 6 0 @2pu,4 9wtmhp 0 1 6mjudq 0 @ma,4 @32z,6 @2da,n g \
@w9,3 @j1,4 @vc,2 t 0 1 gjdgun @vu,5 @vo,6 @x,8 7qz9p tro8w -zs4el @4v,1 -1bhv3 bwo3k 1yfqr tro8w gbc6t @4y,1 1a0sn @5l,1 -xfpl @ry,1 k 9 -wzel3 6f9gxz i \
-6rvwovn bf4u4e8 r 4njx2hc7ibp amgt0za5vy8 j 2og2kje3 wdmmf2v4 s -9ge2anwz3nir 46lraq67m6n7k t mcjvu9ygm4ctjqyr8j u24vueiafaq8p4g0pm 12 -d1k5taba1yyfb4 \
1smhqihrka7f8fh 1k -fets3w1vz69am8 0 13 38s5lbetlp84r4oxs8ok2chyvattds 3xufs2xq7dubv9pk84xk8vreqdmi1qh 1l ofn6nw944h5ymgkc3didomypqza7ls 0 23 \
-1i0z1hfkq2humfhnul7waj05diemm80 0 1d -104phyzfdtxr2s35j3recw532kj9rllzlb9x 3jkca4wmqnl1vq9brqiagikjg9ws5b80fbxq 1m -8b718xidvd48ey1q6l3iai552ipdxtzgzr4 \
1rs652gbdbsixv4nvv9589a9q4ye2nm07nyv 24 1fegbzob6dnd85mv1notoyrikl1l01xhj40 0 1n -48f6hveyxzbj66la16uzquf54e76cdniiw213myo \
364gglx538px3to9d8x7o8d9qzxhm61vaoyo8t1jt 1w -18cxyzye2fgudh2hsissr5clqbrdok23mioicywmi 0 25 -19qvljinvg2hino91kqwet4lpx5xpy9qi6ouffrv6 0 1x \
-26lol6o0nobu8zxv0z95gyug4azosxghutqcl7t2ii41rd2alyg 27hkp26mbgi8osyqg5edreqbe8nry4mkxuhslyqlhw634i9c6rx 26 \
tk700sw1abv2sknr09b6fayaqr7labffgbw88lnmz7vh0hx05c qhuwcq7fti2w9nktdssl4wrsqvxbdjiza5xjbkv5yq11i3429b 27 \
-281clnx6crwzknhqir2uofpj5qucbx01l6a6ko32bbvxed4ks3ytxl3c4r 3kbygpam6etpe0zgam8g0lvbaqoa25ip139n59l5x00k1k7u3ax184xgxp @1m,1 @1v,1 i7nz3zd 2y8o29stmvi8 \
@18,1 d7zflwhuqk40rnk @14,1 s709ja7cri8pbbe056f886ey1jxkdts @u,1 wkxkrpykb0nepib6d6prkfvjp91ok3p69l34 @q,1 1mloxcp2onn9jasxu4kc8tqxcg0lfi9o4oj33l8r28 \
@j,1 810pl1jgnyrsvpdkh0z69y4zxn552iz4ur7mnwhvsoqe68jjp5og @f,1 8dyga2hzakmo31olld5q5vrzvxz9v9vu9vcjfebhive9qro94l5hawq0xuwt1c \
2ffdiutu4mz27rkk03tc88lsujcwneuw2hn8fbcx5dztwe6pa1uwntbddz8n6n6s5 5f01xyctjtt7tbqdcbw0czugsxu375hafagsprv89gc14z4fj6fw5hwipp977g3cu3k00 @ip,4 -e1ml01 \
@m,1 @1sl,2 zxd83 @2r,1 249wpv @ip,5 @1l4,2 o88h7 @2t,1 3xtdun @4,1 4oisol @e,1 @2dp,4 1jk7xh @1la,3 @aa,2 145eg9 @ag,1 -fm6zwl @8,1 -df9oql 0 @ur,8 \
uopy108l7k85wq2t @4,1 @ur,2 q53chv @2p3,9 @ur,4 @a,2 e p 1i 2 simsbf @1l4,5 @1zw,2 2 k36i4z 0 @ip,7 mfc5f @i,2 8wj2n @is,2 bln6b @6,2 z8wl1 0 1 1ooo3 \
@2pl,2 23ux1 tro8w 7 2hcoh @59,1 4 2qv7up @f,2 1dfa1x @24k,d 6 @ql,3 2 0 @qc,4 1l30sj 0 1 eyag48 0 @sc,4 @ql,6 @85,e x @2q0,9 @b2,3 5ighmh @6,2 f 0 \
@1mg,4 @bn,7 @az,d u @i,3 7w9yyj @i,2 8n3hyt 0 @265,5 @u,a 8t9p2t @5j,1 -8drhb 0 1dou7h 0 g0yo7 @42,1 i17c3 @3j,1 jlgjh @3o,1 -8bxod 0 o 9 6wg71d 2lmfehg \
i -24aegh3hl 37l0sjrb4 r 1hrx32m248zn 4au2kkrz2u4g 19 kh2h7mgxc0m1k0ttoutqd5isidzfrxfr 1ou0rxjiiqw92clyi0gpmz2bmme5pnybcw j 42gqrjkdd5frg5 1pd1kr996fuxmo \
s 58tuygcj33yzgygj95 1l30fgw9l3dx4wbcao 1a -16qtp4ricjvlry6jfzllgz6n7mku3rxw7s5d9 3jzz1bkzvheo25mm84i36g1uyj7muvj503osg t vw6gn5dftsxyj08tg3jp1ba \
900f88nti7l4uzcq0fetxlm1 12 -ajhejosybz8bx5lngr280 qvhs3k1tjk1fo7pv2y5k1 1b 7ghpm3dfnn8gzgdfab76pgny0u4dcvnj5bzbx4ky8ekgq9 \
e57jomzk3drpw8dt87j9pjgj90iphozm3bpqbygltl4tzh 1k -aeq0viizyojl8y0ar4q2o @6,1 13 -mr2kfytvl8oa4xi5n20pile8baflm5ivjm7sw \
2lxy8wx2gxw7an9u23by4o1elfnei2ixelewm9 1c 23tyjvwjjoxqptqpm8buup1t0u596xs8htfnvk3g3acjgi38q4d4a4yjy80 \
3a3zz5pkkdjluhjts8ib1llw5xfuy6qp5x6x2osd886tx5ukobpnooyxp3t 1l 4yy6npgzv7tw18x35gtp7b3pe3vuqv43vubcw @6,1 23 -nuuik6c7lj0ex3xzibt7jzdr2gl2oryq4w8ow \
vbbeyz0tnaqfjra0p3zdk0gv57su0ub4v4yvf 1d 9gtnh0g9akvsf5bi38kjkw90y1euig5hnavjmkyp0m0cphbbnb20n65iekscwsbe69r \
2ahf64hfpox34bcd99eble54wl74djgs49t6b8ui6aef1u032vk9uofr5ucf7d8judia 1m -h49tjc7d7rucm5g1tb4ghctfpg0she3a1sfjvfhl34 \
26cxqzsh9id9rt40psg069l6cuteefdxdyh2yf21qad 24 -fy7g3hi1aora8egx7m0kl1laim6g311skruelgucqo 0 1n \
27jsgfue0wb92f0hv4f2vngw1kjbdqjxsiwzd126lbzsjl87iwlted0l0xbbw540alpp1w5m45iel4d1ajqi64d7zebmuts618gsg \
6pp6tn2jzcck06um185ml2nx0a07hw0ptyn7ttsrkcrkooug6eb7pzkavylp1zvpso2jrxs4m6l88b67bisqfaa5sbub2f6jpp90f 1w \
-cyg63sckz1bgkqsuambg2bezy6nd6ass4dtvpvthja9juen3ckidu05sg8y1zcexxt78dzogtjm1spsi942efn8qrha61qttv0c1s \
k53kgx7ny11o0kju3ogvr7zr0u0mho25hvxnhheap2aq22jcj6xn5yownvt35zn5e07nbtcdujrooxilyke79uuhczix79jn53r19 25 \
-auaj3g8fswlyyu58maunexdukl9jsz5ij8updd8afzgixd81ibq5fim6j7ffcnr30m62ep6losa8mwbmsnzjf8i3afibi753i8 0 1x \
-1ippsgucojfhtf6gfyzyjby6sr882ia9vjccg9z1molf0xslixqcnl84q99yycs4tkzd2kyppbakudusgnthhx4fktc3i8d0k75xuqck9dq67 \
1sbhjevc2ql6aut5aua4tkjdxa6ci7ib3j3j29f3dljy5htje100r9gwnt1uwhw55v1obztyoasv58q14zqw9qvvww3gdntki3ax2c2mtavqx 26 \
1jzhobh1vj7x5ca6p60mgoeupacv0t8yfbty3sf8e36lo9x1lwfrgqogcjwhxsw8lsxldlfp9g4pa2y9yszcokcwqszblg4cwkcw600017jls 0 27 \
-1g61ex5ymiv11krjtf4dl5yknnn97vjjtfq5jrd6zduefpt8i4sq7f3srf76o648at43d1xrrktlo5bpczzv1bc0mjvaws5cgzlrg6b5nmiw49tjemf4 \
2hmzy5ovbwc4c417z9bwhkygbp66y7qtw65ddud89g9c35etz83u27eo9ma7l3zlamebycgg781u8jv0cxwglz57kdc88os3gaorec25jic41fpq95nv nelumd @27,1 6wiml2e2z313 \
2e0pffjjhkqgw @18,1 4u0bpo9g39im50q19ael1c @11,1 ng7863mw8j39dlk9dahncaxb40bs1e9c9fyu4g @u,1 lktn8yullunzv2t7k7nel8cs4exq1no4yj6gokatds0 @n,1 \
62uxr4m6fuprsgyax9o2kwk3392newxubvu08os2e8cvczv81q9wzzsrpribw8wtxsvazkdscz4bw3xdfrlhpxsvqz6m3cwh5e5ips \
lftugyg0wv23m9prm3dluugn3e462i3p6d6cr514j6ndtxugoc0935mvxomatyppyck3zxzk3lmdqwodnwyr8ymmyp5gjxuu13n0s0vlrmkz \
h03upaoq19kkc38we4mywzttl5e5geqsuw4fog3ccapk09e6cr920q51rt88ui3ocwzsvc9rcrbn6xx73zv6dg0y7bn8ls3k73gvwfiaxt7arh8g @f,1 \
6sbzr13z2bhcxem4bthpdkhffw5ju8dbxt6yepye6wwuvb6ft5rg19m9cdm6l2mocj9f3e3skezh60r4uenaigugpph9fcrbq4jhph8bpgabd4soa7wspa80 \
zcsj2oao8p93a8770dd56gpdyb46vrvlggcx6fhbqmdf3xc8dgifbtyp7ffvw49qlzxw2hx4nfaj3xp7dhahcnlzz2lhvj5djkpsmhw5qeczdpb9w50vdmlkk7 \
2d4ni05kb42hrocdipnhd8g92cqf301s2g39ccmcuhnbi61es9ql0yt0hdef24tn95d9s4ewp1t183rbw8hzq8n0k2ls29qlj8r99qp3ubbu38gk87r2ssv1u6z2j9c @9e,6 -o88h7 @92,1 2o83l \
0 -l7f qsi8 @9e,6 @1ui,2 2jcg75 @4,1 16ums1 @3d,1 @2n3,a 2hq1ax @e,1 @9e,1 0 @9e,2 @jg,8 1cuquxs4n9qg6yccf 15q1xh9d755uvel34 @jg,2 1fnmgf @3ku,3 @2n3,6 \
31 0 @2e8,4 e p 1b 2 e2v85n @1iv,5 dyx8b @9e,2 a7coz3 @9e,8 d7l7x @8t,2 1i743t 0 1 m9ot @1ui,2 fp19t @r,2 etpmx 0 1 5xhi5 @3aj,2 19ud9 @1k,1 4 19nnyd \
@c,2 2jblkb @2yb,d 5 2 @i4,2 8yxrwm 0 1 7kfp0u @95,5 @l,8 16 @2a1,7 @jj,2 gj8fqb @9,2 f3k @8z,2 @8t,4 @js,d x @jm,6 5 0 1 gjdgw9 0 @1si,4 @s6,b @3,3 \
tgq7fb @2q,1 -14so6f 0 5japn7 0 i74rb @5g,1 31mnn @5y,1 ha4yj @a,1 -2j4yx 0 o 9 @c,1 1s032o2 i -tr85tl0x 13i9wbakg r 4sv3f1k0hrfl ep8oh5dwmi9s 19 \
3iirkm0adl4qniv3qo3jz92stdtjhllr 7zwsxmtvngq0nfxa6nva5oz0aouud08cg j 6sm7ru8axa0y8z 2jz8tnpxm4dy3k s 2cofd9npothnhx9c05 y85667zg6h0aioge8 1a \
-6eomyk7uir1r1au0ug4zcm4om4q4lwd7sxxw99 iman2kh1lm2psu39cpr1fj6b0krhcuvzr75obk t 292xl4u7gfouwyc94a7ujz0d 15rx83od7d3n9p7lzaep746y8 12 \
-9lsw2bc05qh8f97r2n0g 1k4t69vxa4to9ktemy7fj 1b 3wn5u4bu9fxor3yn3a3930fliouawvde3dmk085bemz5r bd2mc4f791p9pn37pahcngddnn3d3qrzv0wuv6yl03saj 1k \
-ldaorsnv3xtctvvc5e68 @6,1 13 -1baihepgxz3mh91h9f0j4t42ts8nv0phq6lfk 31jbrhowhim6ciarc635w5pnxq2h4d9hyba41 1c \
21c766dfikkw0q12uqjd27sl2skrjkn8v6oh5eil6go8k9wr00foyjtts0 2ncbimakx21erk8jmka1ii896a320xnespr2kcs82lvzo4g3gct62q4x6d 1l \
8njdxnm66al66hul13l90w2s1k7g8jmmckcg @6,1 23 -2nb9r9gfltyccqu7ydqalr2e8t8p4dedc5m9s 0 1d \
4l5ff61hviuhesv0cqwpe74hzc26rclcfj3ckch3agtm0jul9glzgein0jble20v53 qz0hnmtcb01liuw43g7he0q310hui0ops4u49wuwy393wtb9uigbuzfu0z91sx4bo4 1m \
-63f9abfoj4orzerizcfp55ioco9qzigsmetab32tc xb72hyduv5mfxsjpu22rtyql8hngt3bib20e7adk1 24 -akhrvrz8xtmmcw24gxkcwfmkz37183n5o4wtcj4zk 0 1n \
dakgbl6hzi7uxlupvdm8ctm6sopwn4gogj3z7lrctaggwsyop5k56p9lo6w3s6m9siigwo9xxrh1fyubif5ry3j6c9u5nzh8g0 \
xqb3du68vqfz2fcq94l5mpkjpodge9m5iadcxyqugmx87wpi5x0t1jtdjktybcvlpoveh0vggx5i25fobx8136yd9ac3m1pje5 1w \
-nief3gboeptlupg4y8w4qhi136y4m2z4ocldmiw4hpfzkyma46l8j42v0wdpp0fckadjtnpyisu7leknaj1iv820fm1k439y4g 0 25 \
-itck33x0lnrh6t9p9411w55h981rj0jetfkvsf0fp8qo6rpxrq8u60a8hq1gb33j226457ujv5k34zp6d0m3eet5cvcwzk0 0 1x \
-7euszc3rnwoethp8diz9t5duo7azyfysebdz5lvxg732p9mxiuxfnqzlmp0dn5rb9thllin8aad1r0ztg6vpwecmm18c4udkeutugjm7dw \
92qrw4jdhoo38fpkojfzhikzr2wlmx210gngtelye34xm5o9ou653twnec0az9t5z1gr5x5gmh0v5e7fnr49ix9a7bxg8c5gals5etblbn 26 \
7irzyixwxalasrpqif45z2xwiozlhog0zxabn1kfsuybbnmkje2tc3cuhjg304xugjdtl76xk3jrxsph4a7yje5jrcnkiq4kkjje297aww 0 27",
  "-83ny8nrqmqq34hcfwwgr603xyqljxilgbunz4hczn4nnqzd2g7yz6o5mcdsh46efoem6dd6y699eqr15gw0p94ud1947l7gqt8gecebfd8hknshs \
esvp8xeg0n9wxx38kp0rvj64ziwcn5qppmrhwofedk8phenreg0geu6106f63oytaer02ivk4vhxvynf3x9xbofyzii25t42c319b785xwnjzdi9 6eepgt @5e,1 4507tbsbz487 1msypwljmi134 \
@18,1 6iqx00lkv64cv992dhvr4 @11,1 1czac96x64ulo2nb5g4rjjw6fzzed4heb6s64g @u,1 ckvuqhv9189amn59kbkbx0tlmf5szwhl3cgknvjr0g @q,1 \
cdx8sr4utseezzvas61m9763pm4iuspwbrxtryj46dccpxprlq6gvofrykjhu6h3vbrv42uixq66m238mfl96vns6h5lw22zev4 @j,1 \
749qseqnekr54yl6dys8mshrxhp3sr2bsb7i1eu93n18qoka3evzjrl5oi34kkjbze0qfz02y3fre9hroh1un1vb0wqostt0byb7bcmcmcv0u8 @f,1 \
15dgtu3dlxf1c95nl3m8mo6019bm4l6f2st9i6bj9klnge4dycl4rqghvkyd7gvfrd5srwyr6best74u2djgdwpyaoqbsjo40xv3drvpnpqi7tw59e1vk \
5rr4q1kqgag9t89jcv60cie03rtvjw9flggwdhy7sl95rxthsksrumjr9fay8gfn5v6nyn7ytr13myc2kezlfio7668728en17z6pbkaddj8xg8egg8z7iz \
e22lgjcczdwam3exeqvcefgq8zft0icc6a5oobrnjv4w2ixs5p5qdy3zgacww2kgp1cs1ekwc7f7ga6pn737rhvipr7awekj6bryn8lgi9vt389vttwaubz5ow0 @1rr,4 @s9,4 -obqf7 @q,1 \
-17lkr ilsnk @sl,4 @s9,4 -l4pxx @6a,1 47eilf @6,1 @2mr,a @8t,e 2gbjufc2t65ijms77 1uraad7sbfgklg4xs @8t,4 @8j,4 57 4g fv @4ko,3 e9 b4 97 0 1 2 1n 2 rjj9h \
@85,2 @8t,3 u535l @8t,2 8jzisv @8t,8 2gekv @2iu,2 juatn @8w,2 2umtt @8e,2 aesel 0 1 7i3y9 @11q,2 di6z 5yc1s b 2qnjr @2n0,2 2fp2s7 @8q,d c @35d,6 @qu,6 \
@1cs,6 gjdgpj 0 1 67 0 1 j 0 @33y,o t @1c,9 @36s,6 9rpxk3 0 1 6rnjbz 0 @1sf,4 6 @1c,m m @aw,6 5cxkbh @ak,2 5ixbn 0 @2yk,c onuyxj @3t,1 -175yf5 @4a,1 \
-10i00d 0 1eiq85 @6,1 242s7 tro8w vtdl ilsnk -e8g9l @6,1 k 9 @c,1 r3jwhj i -15ob4az1 1o7w86y8 r 8nfv9952x4z zupinepcpa8 j 4eaqn7m7 4nfspik9s s \
-stq3ke0dunp3 1x87vhacblrfgg t jc5raq28ycg499021dq1 haqcrxem3ikf6aqbdcqo 12 -hh1uvnkgapyjgg 1o8vt0wqkm158vf 1k -87b9atjx4zyqkg 0 13 \
4nh86aal72onyajmavp85nlctk6iz8jk 10kicr8x9ydmj1ruuzjv07lh5e00ibsgp 1l 5funxihr8i9g0s1izegggansoqxejtvk 0 23 -coxgn43l0jaof729d5hrimii7bg1t1xc 0 1d \
-2hsy17faxp2v1hzrnr35y7z9obc8o28s7ki9j 9l7wud30go69m9a2jtxnfhh65cma4o2fcrbip 1m -137dzi9xvfub7u2bp8jmkk383ac49d4v0b0io 0 24 \
u3dckxsvzws3eej5phpeg1rfzfkp9j4g4s8w 0 1n -ap3r4egpl5bkbzhjtotl5667l39qsq7g79touslmo 7t5cvzvy3u2ybpwtjplvv9wgn2i41jiq64f5wdlp4t 1w \
-2ru0l7fxfyd1nx943xca2snco28nylelnhh4u8ofml 0 25 -2veu49rupb351ribqkdfhk7z928e7nbzglqt17lywm 0 1x -naroao4e7xxn7ptghasyui8ebtwx0inwhuv8ox88pxeobgfpcq2m \
n75ynfvon986w1qdy76z5vhjapgkak956q4m8e09hxi8qzi5apqx 26 rcwnydu6qpylhdz560jyj9pnyt8cqzbbwdr4yyc4ay429gy4zvgg 0 27 \
-1f0y00ty2q3yqot0irqf3rty9u9wf3quz9zpbbljvvkb1wwmleufrn1345c4 221yv8ylgr99sgep6cbnfl7o26wbe6eo4jejfvmmmqq7t1grsp0ksp90y51v @1m,1 @1r,1 11o95qod \
682xhkawge0w @18,1 6u57zxgrt9diygw @14,1 420x20lcak8ppepzbllskwp60z051vhmo @x,1 23lkzv1ljavb71ayzijuq9wphhp0hn2sgd7ozk @q,1 \
27anh22a4ytuqt4m6whqzflzti6a3dq3qr3gfyiklq8 @j,1 1nc1bzdtbbagkgoj2y0z46p0jl6qv9bvs3utvtxd4s0fql2s456ups @f,1 \
4w9734md8juz2zm2b8ksjj0diew3m9asqdioxgrcqw9qy8ng8auf4gyaia0vh79c 1776nkjhexqidj2tylkiozarxkjvvjxw5xc5ue2zcvxeh1ix8i7wws08x3oc336ngw3 \
2lrsoaucyx83ro39o7y9ki40c9z58hss3bry55k3r2gkuk0ycuu82ar6frdyi9wj8s1b18g @2cg,4 -doo735 @m,1 -1 0 2tl33b 0 -1 0 e9 @9t,3 -2wcsi9 @co,1 2kbfjr @e,1 121onn \
@77,1 1xx501 @6,1 @210,2 6zkp dpts 0 1 5n29 3fgg 2cjd 0 627d3 ntc74 -13ho0h @91,1 -djv02j @k,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 78knhy60aecsv94fl @4,1 2wtc3xf2nakudswof @7,1 ovqiof @e,1 @97,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0057Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0057Rows : Rows :=
  SourceModel.build half0057Geometry HalfCapacityData.lines
def half0057 : Input :=
  mkInput 19 0 .bound
    (712845804355904021923198684963797591107083529619221 / 3472222194444444510416666625000000000000000000000000)
    half0057Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0058Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0058Rows : Rows :=
  SourceModel.build half0058Geometry HalfCapacityData.lines
def half0058 : Input :=
  mkInput 19 1 .bound
    (4599352086542199046064815717890141358015570911896010686567702755177919115850930216499 /
      28838485174307033254088702527223972036587581080256665898697560000000000000000000000000)
    half0058Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0059Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0059Rows : Rows :=
  SourceModel.build half0059Geometry HalfCapacityData.lines
def half0059 : Input :=
  mkInput 19 2 .bound
    (44742388142470075344578410885059650728321469122629470845553382456171053528013472221589 /
      270360794453716485345152380185114706763686966225640243668597500000000000000000000000000)
    half0059Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0060Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0060Rows : Rows :=
  SourceModel.build half0060Geometry HalfCapacityData.lines
def half0060 : Input :=
  mkInput 20 0 .bound
    (3179089763065555915083107685875856248291941 / 15624999906250000125000000000000000000000000)
    half0060Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0061Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0061Rows : Rows :=
  SourceModel.build half0061Geometry HalfCapacityData.lines
def half0061 : Input :=
  mkInput 20 1 .bound
    (57636521549592206060949813307945362670293294688725551982307758812908118634971234705777 /
      360481058911140920467619073134781567880686930340812987337195000000000000000000000000000)
    half0061Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0062Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0062Rows : Rows :=
  SourceModel.build half0062Geometry HalfCapacityData.lines
def half0062 : Input :=
  mkInput 20 2 .bound
    (89906302473813801194389715616335294381003278908878162761175558599203894824611 /
      540721591070319336053025289967298801657524403798841500000000000000000000000000)
    half0062Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0063Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0063Rows : Rows :=
  SourceModel.build half0063Geometry HalfCapacityData.lines
def half0063 : Input :=
  mkInput 21 0 .bound
    (1659516290516961998370481826840659 / 7812499968750000000000000000000000)
    half0063Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0064Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0064Rows : Rows :=
  SourceModel.build half0064Geometry HalfCapacityData.lines
def half0064 : Input :=
  mkInput 21 1 .bound
    (244637800090511193988299165945376977483277623964423721696275738189511627000911 /
      1701652527217400236781409925323780918046555765929200625000000000000000000000000)
    half0064Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0065Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0065Rows : Rows :=
  SourceModel.build half0065Geometry HalfCapacityData.lines
def half0065 : Input :=
  mkInput 21 2 .bound
    (22124114620789337493453047677648637848820317205229798695948178774880549064999057493471 /
      141804375991877293112466310673073589636622322406154405641598750000000000000000000000000)
    half0065Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0066Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0066Rows : Rows :=
  SourceModel.build half0066Geometry HalfCapacityData.lines
def half0066 : Input :=
  mkInput 22 0 .bound
    (1775472201287888880524514070794944061115489814543167 / 8333333366666666674999999950000000000000000000000000)
    half0066Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0067Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0067Rows : Rows :=
  SourceModel.build half0067Geometry HalfCapacityData.lines
def half0067 : Input :=
  mkInput 22 1 .bound
    (50420506849283754554440147152833665345883469475340834564666711261082379471357 /
      340330503741827519458220738757708190792174555143800937500000000000000000000000)
    half0067Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0068Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0068Rows : Rows :=
  SourceModel.build half0068Geometry HalfCapacityData.lines
def half0068 : Input :=
  mkInput 22 2 .bound
    (4224109006017143355280208386282058197716439140738089104292565982647303 / 27226440435478403734049677770865044117699185000000000000000000000000000)
    half0068Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0069Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0069Rows : Rows :=
  SourceModel.build half0069Geometry HalfCapacityData.lines
def half0069 : Input :=
  mkInput 23 0 .bound
    (8783144171057071766463465844109272693079797591707097 / 41666666333333334124999999500000000000000000000000000)
    half0069Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0070Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0070Rows : Rows :=
  SourceModel.build half0070Geometry HalfCapacityData.lines
def half0070 : Input :=
  mkInput 23 1 .bound
    (40509380270321619504572861918825192518512526878197859830528406449447357976917 /
      272264402721197611756321364008824280635546275486721000000000000000000000000000)
    half0070Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0071Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0071Rows : Rows :=
  SourceModel.build half0071Geometry HalfCapacityData.lines
def half0071 : Input :=
  mkInput 23 2 .bound
    (16355487719679839366701809605217632431396490332948177566540515159143129652063 /
      104717078179125546123600241671793588593226955881551000000000000000000000000000)
    half0071Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0072Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0072Rows : Rows :=
  SourceModel.build half0072Geometry HalfCapacityData.lines
def half0072 : Input :=
  mkInput 24 0 .bound
    (626303565449149334703675861232431722589259 / 3333333303333333400000000000000000000000000)
    half0072Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0057, half0057Geometry⟩,
  ⟨half0058, half0058Geometry⟩,
  ⟨half0059, half0059Geometry⟩,
  ⟨half0060, half0060Geometry⟩,
  ⟨half0061, half0061Geometry⟩,
  ⟨half0062, half0062Geometry⟩,
  ⟨half0063, half0063Geometry⟩,
  ⟨half0064, half0064Geometry⟩,
  ⟨half0065, half0065Geometry⟩,
  ⟨half0066, half0066Geometry⟩,
  ⟨half0067, half0067Geometry⟩,
  ⟨half0068, half0068Geometry⟩,
  ⟨half0069, half0069Geometry⟩,
  ⟨half0070, half0070Geometry⟩,
  ⟨half0071, half0071Geometry⟩,
  ⟨half0072, half0072Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0057_accepted : GramData.Row.Accepts ⟨half0057, half0057Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0057_check : half0057.check = true := half0057_accepted.1
theorem half0057_source_check : SourceModel.check half0057Geometry HalfCapacityData.lines half0057Rows = true := half0057_accepted.2.1
theorem half0057_box_check : SourceModel.checkBox half0057Geometry half0057 = true := half0057_accepted.2.2.1
theorem half0057_geometry_check : SourceModel.checkGeometry half0057Geometry = true := half0057_accepted.2.2.2.1
theorem half0057_role_check : RoleBinding.checkInput PartitionData.boxes half0057 = true := half0057_accepted.2.2.2.2
theorem half0057_source_rows : half0057Rows = SourceModel.build half0057Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0057_source_check

private theorem half0058_accepted : GramData.Row.Accepts ⟨half0058, half0058Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0058_check : half0058.check = true := half0058_accepted.1
theorem half0058_source_check : SourceModel.check half0058Geometry HalfCapacityData.lines half0058Rows = true := half0058_accepted.2.1
theorem half0058_box_check : SourceModel.checkBox half0058Geometry half0058 = true := half0058_accepted.2.2.1
theorem half0058_geometry_check : SourceModel.checkGeometry half0058Geometry = true := half0058_accepted.2.2.2.1
theorem half0058_role_check : RoleBinding.checkInput PartitionData.boxes half0058 = true := half0058_accepted.2.2.2.2
theorem half0058_source_rows : half0058Rows = SourceModel.build half0058Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0058_source_check

private theorem half0059_accepted : GramData.Row.Accepts ⟨half0059, half0059Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0059_check : half0059.check = true := half0059_accepted.1
theorem half0059_source_check : SourceModel.check half0059Geometry HalfCapacityData.lines half0059Rows = true := half0059_accepted.2.1
theorem half0059_box_check : SourceModel.checkBox half0059Geometry half0059 = true := half0059_accepted.2.2.1
theorem half0059_geometry_check : SourceModel.checkGeometry half0059Geometry = true := half0059_accepted.2.2.2.1
theorem half0059_role_check : RoleBinding.checkInput PartitionData.boxes half0059 = true := half0059_accepted.2.2.2.2
theorem half0059_source_rows : half0059Rows = SourceModel.build half0059Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0059_source_check

private theorem half0060_accepted : GramData.Row.Accepts ⟨half0060, half0060Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0060_check : half0060.check = true := half0060_accepted.1
theorem half0060_source_check : SourceModel.check half0060Geometry HalfCapacityData.lines half0060Rows = true := half0060_accepted.2.1
theorem half0060_box_check : SourceModel.checkBox half0060Geometry half0060 = true := half0060_accepted.2.2.1
theorem half0060_geometry_check : SourceModel.checkGeometry half0060Geometry = true := half0060_accepted.2.2.2.1
theorem half0060_role_check : RoleBinding.checkInput PartitionData.boxes half0060 = true := half0060_accepted.2.2.2.2
theorem half0060_source_rows : half0060Rows = SourceModel.build half0060Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0060_source_check

private theorem half0061_accepted : GramData.Row.Accepts ⟨half0061, half0061Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0061_check : half0061.check = true := half0061_accepted.1
theorem half0061_source_check : SourceModel.check half0061Geometry HalfCapacityData.lines half0061Rows = true := half0061_accepted.2.1
theorem half0061_box_check : SourceModel.checkBox half0061Geometry half0061 = true := half0061_accepted.2.2.1
theorem half0061_geometry_check : SourceModel.checkGeometry half0061Geometry = true := half0061_accepted.2.2.2.1
theorem half0061_role_check : RoleBinding.checkInput PartitionData.boxes half0061 = true := half0061_accepted.2.2.2.2
theorem half0061_source_rows : half0061Rows = SourceModel.build half0061Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0061_source_check

private theorem half0062_accepted : GramData.Row.Accepts ⟨half0062, half0062Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0062_check : half0062.check = true := half0062_accepted.1
theorem half0062_source_check : SourceModel.check half0062Geometry HalfCapacityData.lines half0062Rows = true := half0062_accepted.2.1
theorem half0062_box_check : SourceModel.checkBox half0062Geometry half0062 = true := half0062_accepted.2.2.1
theorem half0062_geometry_check : SourceModel.checkGeometry half0062Geometry = true := half0062_accepted.2.2.2.1
theorem half0062_role_check : RoleBinding.checkInput PartitionData.boxes half0062 = true := half0062_accepted.2.2.2.2
theorem half0062_source_rows : half0062Rows = SourceModel.build half0062Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0062_source_check

private theorem half0063_accepted : GramData.Row.Accepts ⟨half0063, half0063Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0063_check : half0063.check = true := half0063_accepted.1
theorem half0063_source_check : SourceModel.check half0063Geometry HalfCapacityData.lines half0063Rows = true := half0063_accepted.2.1
theorem half0063_box_check : SourceModel.checkBox half0063Geometry half0063 = true := half0063_accepted.2.2.1
theorem half0063_geometry_check : SourceModel.checkGeometry half0063Geometry = true := half0063_accepted.2.2.2.1
theorem half0063_role_check : RoleBinding.checkInput PartitionData.boxes half0063 = true := half0063_accepted.2.2.2.2
theorem half0063_source_rows : half0063Rows = SourceModel.build half0063Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0063_source_check

private theorem half0064_accepted : GramData.Row.Accepts ⟨half0064, half0064Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0064_check : half0064.check = true := half0064_accepted.1
theorem half0064_source_check : SourceModel.check half0064Geometry HalfCapacityData.lines half0064Rows = true := half0064_accepted.2.1
theorem half0064_box_check : SourceModel.checkBox half0064Geometry half0064 = true := half0064_accepted.2.2.1
theorem half0064_geometry_check : SourceModel.checkGeometry half0064Geometry = true := half0064_accepted.2.2.2.1
theorem half0064_role_check : RoleBinding.checkInput PartitionData.boxes half0064 = true := half0064_accepted.2.2.2.2
theorem half0064_source_rows : half0064Rows = SourceModel.build half0064Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0064_source_check

private theorem half0065_accepted : GramData.Row.Accepts ⟨half0065, half0065Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0065_check : half0065.check = true := half0065_accepted.1
theorem half0065_source_check : SourceModel.check half0065Geometry HalfCapacityData.lines half0065Rows = true := half0065_accepted.2.1
theorem half0065_box_check : SourceModel.checkBox half0065Geometry half0065 = true := half0065_accepted.2.2.1
theorem half0065_geometry_check : SourceModel.checkGeometry half0065Geometry = true := half0065_accepted.2.2.2.1
theorem half0065_role_check : RoleBinding.checkInput PartitionData.boxes half0065 = true := half0065_accepted.2.2.2.2
theorem half0065_source_rows : half0065Rows = SourceModel.build half0065Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0065_source_check

private theorem half0066_accepted : GramData.Row.Accepts ⟨half0066, half0066Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0066_check : half0066.check = true := half0066_accepted.1
theorem half0066_source_check : SourceModel.check half0066Geometry HalfCapacityData.lines half0066Rows = true := half0066_accepted.2.1
theorem half0066_box_check : SourceModel.checkBox half0066Geometry half0066 = true := half0066_accepted.2.2.1
theorem half0066_geometry_check : SourceModel.checkGeometry half0066Geometry = true := half0066_accepted.2.2.2.1
theorem half0066_role_check : RoleBinding.checkInput PartitionData.boxes half0066 = true := half0066_accepted.2.2.2.2
theorem half0066_source_rows : half0066Rows = SourceModel.build half0066Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0066_source_check

private theorem half0067_accepted : GramData.Row.Accepts ⟨half0067, half0067Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0067_check : half0067.check = true := half0067_accepted.1
theorem half0067_source_check : SourceModel.check half0067Geometry HalfCapacityData.lines half0067Rows = true := half0067_accepted.2.1
theorem half0067_box_check : SourceModel.checkBox half0067Geometry half0067 = true := half0067_accepted.2.2.1
theorem half0067_geometry_check : SourceModel.checkGeometry half0067Geometry = true := half0067_accepted.2.2.2.1
theorem half0067_role_check : RoleBinding.checkInput PartitionData.boxes half0067 = true := half0067_accepted.2.2.2.2
theorem half0067_source_rows : half0067Rows = SourceModel.build half0067Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0067_source_check

private theorem half0068_accepted : GramData.Row.Accepts ⟨half0068, half0068Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0068_check : half0068.check = true := half0068_accepted.1
theorem half0068_source_check : SourceModel.check half0068Geometry HalfCapacityData.lines half0068Rows = true := half0068_accepted.2.1
theorem half0068_box_check : SourceModel.checkBox half0068Geometry half0068 = true := half0068_accepted.2.2.1
theorem half0068_geometry_check : SourceModel.checkGeometry half0068Geometry = true := half0068_accepted.2.2.2.1
theorem half0068_role_check : RoleBinding.checkInput PartitionData.boxes half0068 = true := half0068_accepted.2.2.2.2
theorem half0068_source_rows : half0068Rows = SourceModel.build half0068Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0068_source_check

private theorem half0069_accepted : GramData.Row.Accepts ⟨half0069, half0069Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0069_check : half0069.check = true := half0069_accepted.1
theorem half0069_source_check : SourceModel.check half0069Geometry HalfCapacityData.lines half0069Rows = true := half0069_accepted.2.1
theorem half0069_box_check : SourceModel.checkBox half0069Geometry half0069 = true := half0069_accepted.2.2.1
theorem half0069_geometry_check : SourceModel.checkGeometry half0069Geometry = true := half0069_accepted.2.2.2.1
theorem half0069_role_check : RoleBinding.checkInput PartitionData.boxes half0069 = true := half0069_accepted.2.2.2.2
theorem half0069_source_rows : half0069Rows = SourceModel.build half0069Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0069_source_check

private theorem half0070_accepted : GramData.Row.Accepts ⟨half0070, half0070Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0070_check : half0070.check = true := half0070_accepted.1
theorem half0070_source_check : SourceModel.check half0070Geometry HalfCapacityData.lines half0070Rows = true := half0070_accepted.2.1
theorem half0070_box_check : SourceModel.checkBox half0070Geometry half0070 = true := half0070_accepted.2.2.1
theorem half0070_geometry_check : SourceModel.checkGeometry half0070Geometry = true := half0070_accepted.2.2.2.1
theorem half0070_role_check : RoleBinding.checkInput PartitionData.boxes half0070 = true := half0070_accepted.2.2.2.2
theorem half0070_source_rows : half0070Rows = SourceModel.build half0070Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0070_source_check

private theorem half0071_accepted : GramData.Row.Accepts ⟨half0071, half0071Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0071_check : half0071.check = true := half0071_accepted.1
theorem half0071_source_check : SourceModel.check half0071Geometry HalfCapacityData.lines half0071Rows = true := half0071_accepted.2.1
theorem half0071_box_check : SourceModel.checkBox half0071Geometry half0071 = true := half0071_accepted.2.2.1
theorem half0071_geometry_check : SourceModel.checkGeometry half0071Geometry = true := half0071_accepted.2.2.2.1
theorem half0071_role_check : RoleBinding.checkInput PartitionData.boxes half0071 = true := half0071_accepted.2.2.2.2
theorem half0071_source_rows : half0071Rows = SourceModel.build half0071Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0071_source_check

private theorem half0072_accepted : GramData.Row.Accepts ⟨half0072, half0072Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0072_check : half0072.check = true := half0072_accepted.1
theorem half0072_source_check : SourceModel.check half0072Geometry HalfCapacityData.lines half0072Rows = true := half0072_accepted.2.1
theorem half0072_box_check : SourceModel.checkBox half0072Geometry half0072 = true := half0072_accepted.2.2.1
theorem half0072_geometry_check : SourceModel.checkGeometry half0072Geometry = true := half0072_accepted.2.2.2.1
theorem half0072_role_check : RoleBinding.checkInput PartitionData.boxes half0072 = true := half0072_accepted.2.2.2.2
theorem half0072_source_rows : half0072Rows = SourceModel.build half0072Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0072_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0057_check, half0058_check, half0059_check, half0060_check, half0061_check, half0062_check, half0063_check, half0064_check, half0065_check,
    half0066_check, half0067_check, half0068_check, half0069_check, half0070_check, half0071_check, half0072_check]

end DiskCovering.N19.Hexagon.GramData.Block003
