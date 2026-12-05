module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (100 rows). -/
namespace DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block002
open StaircasePointRows

private def payload : CompactData.Payload :=
  ⟨4401, String.intercalate " " [
  "2s 1jnoxl4997pr 1 7fsdh4ulc7ym 1 1fjjgtqk9ij2 2 14bds65s1yj0g 1m lnom74p25k5b m ndxp3s2jmbsh 22 e267s6p50z7j m 43silc24ukxl 8 c2j5qzbj5vd1 1y \
4s5p6eayzdsn t 6x4x0b3jt4wx 10 -qlaedt4gmpg1 an 11180dzbfdu3 6x4x0b3jt4ww 1 0 3 1 2ozsm7oxv828 3cm6sej135gt 1 1 347uyb4yasgv 242i30tklk3c 1 1 \
2tmik6eqp27k 2ze6i2s6h9hk 1 0 3uxnqz3upcb149l dgradj9ux6ozvvldrncw 1jnu4bfj5621 1 7fsceblt8mj6 1 1fjdv64ol0aw 2 14bi5x0oyjkiw 1m lnp2i9qzjosk n \
ne2wp26srv0l 22 e26o3br2f3us n 43sdtwmfh96e 8 c2lfb12gvpfc 21 4s4svbqgd8bz u 6x4ui4bz9bfu 10 -qlaedst4qdel ax 1119xybxs2zd 6x4ui4bz9bft @18,4 \
2owxq9gavrzd 3cu8trt0ayia 1 1 3473iwghvf0h 244suk8tzif5 1 1 2tm7jilmp4md 2zf2c4djcz9f 1 0 yujpvwrrsfu801 3d6tldtgqao8yywcfwu8 1jnzb0ck4vgd 1 7fsbbijpbu5k \
1 1fj89iwd4xrk 2 14bmjojadr5vc 1m lnpite42lkzn n ne84ascmy1sl 23 e274eg45h01v n 43s92hp0w68z 8 c2nov24ho28m 20 4s3wklk9n25c t 6x4rzyh5ag5v 10 \
-qlaedt37t3m8 as 111bvhvwezj4 6x4rzyh5ag5u @18,4 2ou2sxs283my 3d2aubko9p9f 1 1 346c3hwpv7tw 2473lvpy5t82 1 1 2tlwiuy524ow 2zfy63spswtd 1 0 \
1xgt5phiuybwtz7 6qdn6rmxglchxxsovtog 1jo4hql9t0cm 1 7fsa8p3wr8iy 1 1fj2nt3tmfuy 3 14bqxj0cqzyts 2e lnpz4qcc0c1u r nedbzozznrq2 2o e27kpscevr42 r \
43s4b0rztznr 9 c2pyebq8oyhv 2e 4s30aidk0msr z 6x4phxjidn3w 16 -qlaej1ql8ido d0 111dsxjsihv8 6x4phxjidn3v @18,4 2or7u8hq3f3j 3dacu1uaemq9 1 1 345ko3hir6ag \
249ecz8znu76 1 1 2tlli7g9dze5 2zgu011qi0xx 1 0 2urmu7czu01adiv @2g,1 1joeuunwxvn3 1 7fs834hwd2pn 1 1firgnjcyl59 2 14bzp2z6bnqgb 1l lnqvqmuqup4f n \
nenr6krast5e 22 e28hboutq46n n 43rusc0s84yq 8 c2uhj1sq1l7v 21 4s17qh4ckzqn u 6x4khm9gxzu8 11 -qlaedsxq8zoe ax 111hnzunepx1 6x4khm9gxzu7 @18,4 \
2oocu5erzf44 3diesym44vw4 1 1 344t8p6t095o 24bp3uu10xyl 1 1 2tlahk3zalqn 2zhptw4m5a4v 1 0 hdw6bgncobn4x9 1olesowqd5c4hhg67yf4 1jop7x868pqs 1 7fs5xjs4rdei \
1 1fig9f2z0mgm 2 14c8gt0kzxw2p 1l lnrsctebkkex m ney6jbzj2l5y 21 e29dxveefzh5 m 43rl9lkavvx7 8 c2z0ml3lmuod 1x 4rzf8973829s t 6x4fhkm7rbnk 10 \
-qlaegf97mc0n an 111liucgy0z2 6x4fhkm7rbnj @18,4 2oimpt4w7owt 3dyiobpg1d7i 1 1 343adwyfhk43 24gaky6dhmwq 1 1 2tkog9w69tmu 2zjhhfs1208q 1 0 73nsoutfx3ts8r \
5dwijtb562oecr1cpgjk 1jozkrg4965s 1 7fs3s0drhxu2 1 1fi52b4kkg4y 2 14ch8jcf6im82 1m lnsoyogqu6gf n nf8lv37ysk6b 22 e2aajqgtplin n 43rbqzok3ekp 8 \
c33jqsw05vl1 21 4rxmr3ygw149 u 6x4ahiimsk3u 10 -qlaedstmmphh ax 111pdotb4iux 6x4ahiimsk3t @18,4 2ocwfvhwic80 3eemgewra0wt 1 1 341rj56t2ijy 24kw15rju3ea 1 \
1 2tk2f0amv5bi 2zl94qr42l7h 1 0 1e3fqc5wi9b3rr 4uigp16fg9lyioc0mww 1jp9xisroc7s 1 7fs1mh5u6ru2 1 1fhtv5r9geru 2 14cq0elgne1nk 1m lntlkp9y6ggk n \
nfj1bcq337nf 23 e2b75ra11vis n 43r28dclmba6 8 c382u7cbw3sr 21 4rvubmmt0tjb u 6x45ho180atl 10 -qlaegfcgissn az 111t8d16jria 6x45ho180atk @18,4 \
2o760b0yv56d 3euq58a53ym7 1 1 3408odv5i8fq 24phghm4c1hj 1 1 2tjgdrb9xyej 2zn0rt20qee0 1 0 i4v4fgjzkm2mkx @8k,1 1jpka1t299md 1 7frzgz9d3kku 1 1fhio4waojjs \
2 14cysa4nd7brn 1l lnui6ekwjeql n nftgqlxv16hv 22 e2c3rgkzetst n 43qspvlngla2 7 c3clyadb944s 20 4ru1x7vun99k u 6x40ht2x5yfu z -qlaedskwtlhl ar \
111x318jhvck 6x40ht2x5yft @18,4 2o1ff28xjmxf 3fatqrvoqhwi 1 1 33yptmyojjq8 24u2uxqn8pzw 1 1 2tiuciy0dn5k 2zosemowkofl 1 0 34xfognumft1t \
awnjkbngrlmeo0r1fk 1jpumhyh9s2w 1 7frxbhj9y97u 1 1fh7h2m5dlf1 2 14d7kalcxtabb 1l lnves9nfatem n ng3wadtan3fl 22 e2d0dbni68gu n 43qj7de8vme4 8 \
c3h51k0fh58a 21 4rs9kgyzdbbk t 6x3vi5qyesqc 10 -qlaegf775zqq as 1120xj6vl8dk 6x3vi5qyesqb @18,4 2nvoo3oayfmx 3fqx91rhb6cw 1 1 33x6ywglx0bc 24yo8i5oswi6 1 \
1 2ti8bb6r1mhz 2zqk17nx4j9t 1 0 8rki09713ncy3r @8k,1 1jq4yprryrdq 1 7frv614mt2v2 1 1fgwa4uecm4y 2 14dgcbc61eck4 1l lnwbdt7hb0tg m ngebt5dzesnu 21 \
e2dwyv7k6fvo m 43q9ozrv3yki 7 c3lo5i8kpw8c 1y 4rqh8sjzkb1g t 6x3qihxy7pc8 y -qlaedsj4xt8b ag 1124s14ulixu 6x3qihxy7pc6 @18,4 2npxrdt9iiau 3g70o1zlxrn1 1 \
1 33vo46c5cvwp 2539l6vt8vdc 1 1 2thma41etc0s 2zsbnjz7wy4w 1 0 28aa57g9afw8fl 7r7xwuooq0z4tvqff28 1jqfauq8xj5k 1 7frt0kwec1ze 1 1fgl35nl6b62 2 \
14dp4h0iedfqe 1l lnx7ziiqjl8o n ngorgfn14ptc 22 e2etkkitf0aw n 43q06lp4ad0d 7 c3q78n4o31f0 20 4rooyrusn0gi t 6x3lj1qwkx0a z -qlaegez27vmm al 1128mcu5mozf \
6x3lj1qwkx09 @18,4 2nk6ov5nief0 3gn3zsm5o9ix 1 1 33u59gkil5yd 257uwzxksfqv 1 1 2th08xhwk7ye 2zu39nmygrk3 1 0 3bhc0vkzd0ncn3 2oy99wnkl1c76diocq9s \
1jqpmsqcjydf 1 7frqv5pal8w4 1 1fg9w9hl4odq 3 14dxwo50d3siw 2e lny4l0nk0fo1 q ngz743loe622 2m e2fq62nmvuq9 q 43pqoaxu69yx 8 c3uqc32lav3r 2a 4rmwpywnj6xb x \
6x3gjn3rvhhj 14 -qlaegf6429iz cc 112cgmywk5l6 6x3gjn3rvhhi @18,4 2nefgi6yzdf5 3h3789p7ivyp 1 1 33smer4xbjjl 25cg7xbjmxl9 1 1 2tge7rk55r6s 2zvuvinaapd5 1 \
0 6yr5r1e2el415r @8k,1 1jqzyl53uoig 1 7fropr94x9eb 1 1ffypevflpd3 2 14e6oxv8fch39 1m lnz16fw64c2w n nh9mtiojxnfc 23 e2gmrhw8zr54 n 43ph6290dvjg 8 \
c3z9fgow76ea 21 4rl4iixtdyp7 u 6x3bkc0p46e2 10 -qlaegf03nvyt ay 112gatzidbin 6x3bkc0p46e1 @18,4 2n8o29edkhvq 3hjadhaug34p 1 1 33r3k20l9fbe 25h1hz29z7ol 1 \
1 2tfs6m81hf96 2zxmh50cxcp6 1 0 xfu10q4w4tygrx qxikr2jpuddzrr6rjaps 1jraa7yu41yy 1 7frmkdjvnffq 1 1ffnilswqmjz 3 14efha7dnrawv 2e lnzxrs9742na q \
nhk2kp4izk7l 2m e2hjcu99zhpi q 43p7nvmfve7p 9 c43sirxqm1ib 2a 4rjccfxg8zow x 6x36l4hwg4mh 15 -qlaegevagcwe cj 112k4xvtp9jh 6x36l4hwg4mg @18,4 \
2n2wi38odoeo 3hzdffh5cjh1 1 1 33pkpd6q3xdc 25lmr56bznn4 1 1 2tf65hhieqc3 2zze2iqbv606 1 0 82yz3ixgl8ap3f @64,1 1jrklnufod0k 1 7frkf0vrkns8 1 1ffcbvrdqkse \
2 14eo9nzjevlbp 1l lo0ucxf5r04n n nhuic96c36kn 22 e2ifxzf8mf6v n 43oy5sbg5vrw 7 c48bmea19oih 21 4rhk7kjdpg47 t 6x31lyimueks z -qlaedsa5ojqb al \
112nz07xlyyu 6x31lyimuekq @18,4 2mx4ry6bum86 3ifge4a735rp 1 1 33o1uomjjv65 25q7zfo9u5xk 1 1 2tek4dcgt794 3015nntcmh1s 1 0 1xqwpnxr4b5gl79 @18,1 \
1jrux0vsbbu7 1 7fri9oe0lvuc 1 1ff154alxowu 2 14ex26pn9o9b2 1l lo1qy8ctzdmn n ni4y8ceoawvh 22 e2jcjacwusov n 43oonojwv5he 8 c4cup7acvjz8 21 4rfs4cm73b3s t \
6x2wn0521bzp 11 -qlaegezlsr9b as 112rswbr69rh 6x2wn0521bzn @18,4 2mrcvsnflpei 3ivj9js2h36g 1 1 33mj00b99rgf 25ut6ukno5vt 1 1 2tdy39stkdh0 302x8k9kpgwt 1 \
0 go3x69ncejqrql @b0,1 1js585lohv9j 1 7frg4d7q3lzi 1 1fepyhcljbdw 3 14f5uppjm4wls 2e lo2nj7qrrrzs r nife3f4w29oi 2n e2k949qun720 r 43of5pdlice1 9 \
c4hdsoyli7ec 2e 4re026weipjs y 6x2ro19odu7v 16 -qlaeds3j96wh cu 112vmsfx2kau 6x2ro19odu7u @18,4 2mlktl3qaunb 3jbm1q0u9pap 1 1 33l05c82xu5b 25zeddw1mlp9 1 \
1 2tdc26uhjt3g 304ot835m7zq 1 0 3vo1vznmo44j4sl @18,1 1jsfj8uxg2ul 1 7frdz1xhqwav 1 1feerrhohqjo 2 14fenetpd9kg5 1m lo3k4h8r0iwh n nipu4fafzimr 23 \
e2l5pj8tvxyp n 43o5noh5k9zv 8 c4lwuzsf96ye 20 4rc81tuupqq6 t 6x2mpc0t5wt8 10 -qlaej1em4yxo at 112zggrrctt3 6x2mpc0t5wt6 @18,4 2mfsl9yli8p2 3jroqn2l6m74 1 \
1 33jhaoc88096 263zj1mztyhe 1 1 2tcq14hdn2uy 306gdna8uo0y 1 0 5paf0fyys6d69d3 @3o,1 1jspu3tbswzg 1 7frbtrymqawb 1 1fe3l6551k9x 2 14fng47za2srf 1l \
lo4gpf82cfh7 n nj0a4fd01uws 22 e2m2ah857ujf n 43nw5s5kvrvh 8 c4qfxz6rn1ry 21 4rag2iz5hoss u 6x2hqmajzgd1 11 -qlaej1uo3p0u ay 1133a53o0zg2 6x2hqmajzgd0 \
@18,4 2ma06tn1j16w 3k7rcazdvohy 1 1 33hyg0mwrvs6 268kntu2e88i 1 1 2tc402peps4x 3087xtuzwm2e 1 0 5q8z9da9cx67mmz @18,1 1jt04qgbsfk7 1 7fr9ojba5uct 1 \
1fdsepbslscv 2 14fw8tvo2a5a8 1m lo5da1ma4pqk n njaq3ek2g4xl 23 e2myv3md04ss n 43nmo0fjh59n 8 c4uz1nckkp15 21 4r8o4a5oxyev u 6x2crw1tvl2x 11 -qlaeds44685n \
ay 11373tgh3w5w 6x2crw1tvl2w @18,4 2m47m6jp9z1r 3kntuptayzek 1 1 33gfld3c8rn2 26d5rqhtexvr 1 1 2tbhz1ihnixf 309zhrtk9qi7 1 0 1xqmcvaxxbpjilr @18,1 \
1jtafd0hfioo 1 7fr7ja9nmbeu 1 1fdh843om0nk 2 14g51qu73lhbx 1m lo69v2hghgb3 m njl69ppzpn5k 22 e2nvg4hjcvdb m 43nd65pmp8ll 8 c4zi3r4i3cee 1y 4r6w7z61e983 t \
6x27thgjahz3 10 -qlaej1pzlk6h ao 113ax8gwgi47 6x27thgjahz2 @18,4 2lyevb2u3y94 3l3w9vmf0ur7 1 1 33ewqpoq9njr 26hqurmsz5a2 1 1 2tavy0wjbxv3 30br1h63fl2n 1 \
0 6lcskzoza6ak0r @dg,1 1jtkppwee3om 1 7fr5e2trf4wc 1 1fd61ow36wy0 2 14gdumw6zps86 1m lo76fng4o9oz m njvmdm98kqbc 22 e2os0pg7jor7 m 43n3ogui9omq 8 \
c5416x3t5x3k 1y 4r54ckw2rxh9 t 6x22v0c4nivq 10 -qlaegevrts65 ao 113eqp283xho 6x22v0c4nivp @18,4 2lsly5mboh1e 3ljylsgsjv3i 1 1 33ddw2eah7y1 26mbwx9l5f8b 1 \
1 2ta9x0vgmo75 30dikxwqvku7 1 0 wh9f6jhngmfb63 @b0,1 1jtuzx82o60u 1 7fr38w4rrnsf 1 1fcuvb8e3zw6 2 14gmnlk3m2piz 1m lo8305i9f5uy n nk62ja9k0mqp 23 \
e2pol7icakx6 n 43mu6u1rqzxs 8 c58ka0t6qhqy 20 4r3cij5i889t t 6x1xwmr1661d 11 -qlaedrq2pvxy at 113ik2k83757 6x1xwmr1661c @18,4 2lmsuojns2fe 3m00ugei0tpg 1 \
1 33bv1f78htw4 26qwy7epzvi6 1 1 2t9nw1f6fdt7 30fa461o307t 1 0 7rtplnm0gg4r5b9 @18,1 1ju5a1qnsqth 1 7fr13pm0xa0y 1 1fcjow4w5bz5 2 14gvgp6tkrdnx 1m \
lo8zktdonhrk n nkgitiibl56p 23 e2ql5vdriwts n 43mkp6rz6iiz 7 c5d3cb4bpv98 20 4r1kq4ilqynq t 6x1sygrjro50 z -qlaegem6kfh0 an 113md9u9i2ah 6x1sygrjro4z \
@18,4 2lgzku7y6m20 3mg2zvhlusny 1 1 33ac6s2rxize 26vhym2rk4ub 1 1 2t91v2jllr78 30h1n5l0j0yy 1 0 7kdk5ghaat1d3n @4w,1 1jufjxyihaiq 1 7fqyyker9y8d 1 \
1fc8ilklrcly 3 14h49t2yf672u 2e lo9w55ntsj5r r nkqz2pzblrah 2n e2rhq7nwny7z r 43mb7o3nos1y 9 c5hmfa6y82dy 2d 4qzsyrr4aptq y 6x1o0a9cs6gk 16 -qlaedrhvqo40 \
cu 113q6h5hb2p5 6x1o0a9cs6gi @18,4 2lb64kzwhl9c 3mw521s6f2wi 1 1 338tc504e190 2702y5a9vcz3 1 1 2t8fu48n1hhf 30it5wixoo7w 1 0 s139m6ligihqhp @h4,1 \
1juptq073b65 1 7fqwtfo048v6 1 1fbxcb23csgh 3 14hd30rra7x1m 2f loaspjf3p40r r nl1ff3owbs7g 2o e2sealf6kj2z r 43m1q67r47nj 9 c5m5htdljzp2 2d 4qy18wpujo36 z \
6x1j29bs3jvq 16 -qlaedrpfcglh d1 113tzjt06bvw 6x1j29bs3jvp @18,4 2l5chv7ty9dg 3nc70zca188x 1 1 337ahhyhgr2i 274nwt1sy8mz 1 1 2t7tt6i7mae7 30kkoevl0ufh 1 \
0 4d8wtdx2gysueh f5cp686lac14dd1jzls 1jv03ci3y0dl 1 7fquobo4hwlk 1 1fbm623f2jnc 2 14hlwb2naazch 1m lobp9u9yiplq m nlbvt94mefld 22 e2tauwa1e4ny m \
43ls8qe59uwo 7 c5qokaaj3bql 1x 4qw9ke1j3vqm s 6x1e4bxa843x y -qlaedrpdpenv ac 113xsjdhph7q 6x1e4bxa843v @18,4 2kzion7nbr6o 3ns8wo7yz1h7 1 1 335rmux2qr2i \
2798uldwszl1 1 1 2t77s9c87w9z 30mc6on40bft 1 0 1jw08ffv2miqf6t @ic,1 1jvactgh7lms 1 7fqsj8f3d5xh 1 1fbazuogcokm 2 14hupnzqxhp1o 1m loclu28qw8p8 n \
nlmc96gagcuh 23 e2u7f48trnrg n 43lircmpx23z 8 c5v7mowqmwd3 21 4quhx7p133il u 6x196i1ytcj0 11 -qlaedrq4hpsu az 1141lfuvzmfw 6x196i1ytciz @18,4 \
2ktoovaup3i2 3o8ap4hbgkdi 1 1 3348s7v3ss1a 27dtrib5fclf 1 1 2t6lrcqlq237 30o3opto3qfv 1 0 3vmwja1is8d297l @dg,1 1jvkm68moph3 1 7fqqe5mmrwyu 1 \
1faztnblibmx 2 14i3j4peictkj 1m lodiebnok6js n nlwss9w5ynw0 23 e2v3zdnrflm0 n 43l99znyy9pk 7 c5zqonqwjudd 20 4qsqbiw2oc8w t 6x148tqixqsd z -qlaegefa77f1 \
am 1145e7p9e2jl 6x148tqixqsb @18,4 2knuihsjb4s0 3oocec6do3s5 1 1 332pxkrs78te 27ienju2sli1 1 1 2t5zqgp90je7 30pv6iferlzy 1 0 5qiyo5719xsz0r @2g,1 \
1jvuvaqviofk 1 7fqo945kzok5 1 1faonkhthl1k 2 14icclok5hlzk 1m loeey9hkndqi n nm79acs3i7z6 23 e2w0jbhnissq n 43kzsrai5mrk 8 c649rbb16ytd 21 4qqyqvskt69q u \
6x0zb4wda2x6 11 -qlaedrkxr39n az 11496zkwbshn 6x0zb4wda2x4 @18,4 2ki05gzdedrj 3p4e0bd7q7my 1 1 33172xmbi88c 27mzipz8vj6s 1 1 2t5dpl82z4d2 30rmo2ghgc1u 1 \
0 4d7r0781gb8uz9 @4w,1 1jw54dttzrse 1 7fqm42khktbg 1 1fadheqku2xq 2 14il68taqdnr0 1m lofbihh4mace n nmhpyemrvkm9 23 e2wx3jh7hpem n 43kqbh6et9h7 8 \
c68sss1kux22 21 4qp780os2g5h u 6x0udpnwpkf4 11 -qlaej1apaa71 az 114czjpbul38 6x0udpnwpkf3 @18,4 2kc5lr5m0t3t 3pkfj23vpp1q 1 1 32zo8adx9gz5 27rkd0r7mhm7 1 \
1 2t4roqb0hlro 30te5dx1m5wj 1 0 mtsd19ueqw7d2dr @9s,1 1jwfd5w81y1a 1 7fqjz2vfyk6n 1 1fa2bgi8pn68 2 14itztucp6zlk 1m log8255a7cix n nms6imyreylw 23 \
e2xtn75d2rl5 n 43kgue72hhpv 8 c6dbvom37dh6 20 4qnfpwno6etc t 6x0pg5ucm7q2 11 -qlaedr92ytlh at 114gs6zpyjv0 6x0pg5ucm7q1 @18,4 2k6aval2vhuq 3q0gykgfnmbm 1 \
1 32y5dn1t0diy 27w56g6izbu2 1 1 2t45nvxyfszh 30v5mgt8p88x 1 0 8rbd4et35jghgz uapecgd6ko28qq33z7k 1jwzuexjg11d 1 7fqfp4klulrc 1 1f9fzipkq55t 2 \
14jbnchg1v41q 1m loi15p85xe2n n nnd3y1hi8fk7 24 e2zmqr88st4v n 43jxw9c7evwj 8 c6mdzstow2m0 21 4qjwu9y8cgbw u 6x0flkvjt6no 11 -qlaedr2jssv1 b0 \
114od23u1m33 6x0flkvjt6nn @18,4 2k0fy1j648tz 3qgiaugxjb13 1 1 32wmizl6a01r 280pz09qvfzi 1 1 2t3jn24tpjzf 30wx3b585j5p 1 0 3wb29qfochyhhv3 @64,1 \
1jxkb1vgl53p 1 7fqbf9933fpl 1 1f8tnr4359gz 2 14jtb5ltwggvq 1m loju8xpapo6t n nny1kkfkjl56 23 e31ftzpdl391 n 43jeycq23nma 8 c6vg3o1d979h 20 4qge3zar4pfn t \
6x05rdz1ncjg 10 -qlaedqn060v9 at 114vxky59dm5 6x05rdz1ncjf @18,4 2jopiyylnndl 3rckpppysjnb 1 1 32tkto77fxjd 289vhii3wq9q 1 1 2t2blg5zr46w 310g0a55x7wb 1 \
0 1rdv3xwdp19j89 6252vah1bc0g5cf0sn4 1jy4r44obhao 1 7fq75gmfk73s 1 1f87c47dkk0z 2 14kazaes9r5eh 1m lolnbyz5i44k n noizfn6qiev7 23 e338x0z8dj6s n \
43iw0n2edd5d 8 c74i6wmh3f0p 20 4qcvj5nh9nk6 t 6wzvxn5z3h7a 10 -qlaegdwv896s at 1153hpylag49 6wzvxn5z3h79 @18,4 2jcyc5a8an7c 3s8mrobed6mj 1 1 32qj4c1ossxf \
28j0wjkpw46g 1 1 2t13jwdtpa17 313yway2eohw 1 0 17zr5fmrfadc8f 1ch4mybsaio3l6rc6d4w 1jyp6kc5n1l8 1 7fq2vqz1291w 1 1f7l0nhvqb63 2 14ksnppgr9t6g 1m \
longeomw799o n np3xhv26yucg 24 e351zqmz2obw n 43id35nbxsqk 8 c7dk9walydmh 20 4q9d3ncet0o7 t 6wzm4adyq33l 10 -qlaej0xvl2ji au 115b1iqlfmb1 6wzm4adyq33k \
@18,4 2j16d655b20o 3t4ogqpmd74o 1 1 32nheyya8inq 28s683lzrvwz 1 1 2szviermnak4 317hrdl51bpe 1 0 29zijq7litqbqkf @dg,1 1jz9laeimscc 1 7fpym55u8n3x 1 \
1f6yphhq3xwp 2 14lacbxiwqdat 1m lop9gpjlyihr n npovn04maaqa 24 e36v1rjotxjz n 43hu60a9b459 7 c7mmdrr5iog1 20 4q5ut0abfpe5 t 6wzcb5j0vf2o z -qlaedq9n9t7h \
ap 115il3zj6go4 6wzcb5j0vf2n @18,4 2ipdlmz1flcl 3u0psxd04tep 1 1 32kfpkqnh93a 291bg6qcault 1 1 2syngzapoo5e 31b0li3l6iqx 1 0 1yjlr5q45k32qlx @fw,1 \
1jztzilghfuw 1 7fpuclgro3nd 1 1f6ced6fl6ij 2 14ls1c8cvw818 1m lor2irzbpks7 n nq9u3jecnuz6 24 e38o3tzekzuf n 43hb8zbwz4ov 8 c7vog9lykzr5 20 4q2co3nz7b5u t \
6wz2ikrvc196 11 -qlaegdj62oed au 115q48c6tkvd 6wz2ikrvc195 @18,4 2idk1500k7ok 3uwqs8pw8kep 1 1 32he058g3dgj 29agkt260cr2 1 1 2sxfflydx6fo 31ejeoim5lgp 1 \
0 l9vzh847ma7gv1 @8k,1 1k0ed3fqb29c 1 7fpq35176hfc 1 1f5q3gkm3y4v 2 14m9qlug167h5 1m losvkee98cwe n nqusptsqtxsp 23 e3ah5gec3rym n 43gsc7vx0n2v 8 \
c84qiw8pixg0 20 4pyuoc3gdmek s 6wysqbyqhzt4 11 -qlaegda7zjms ao 115xn22olk51 6wysqbyqhzt3 @18,4 2i1pn98f7xyw 3vsrep8mhbez 1 1 32ecao9bhctr 29jllypv8ann 1 \
1 2sw7eapygu7s 31i26wvf7uet 1 0 4ssdyzotaj1eux @2g,1 1k0yq0yc1tzb 1 7fpltrv2qis8 1 1f53sro8ace8 2 14mrg4rxmp0z7 1m louolksc6lk5 m nrfrhvmnun20 22 \
e3ca6msf20md m 43g9fpy4nyto 8 c8dslnnief9n 1x 4pvctp9eg3dy s 6wyiyf37w66r 10 -qlaedprv82ff aj 11655l7hqs4t 6wyiyf37w66p @18,4 2hpufkgnvx0w 3worobdhwbo6 1 \
1 32bal5mwvp0v 29sqjntu34vc 1 1 2suzd1kqfxdo 31lky777kj06 1 0 8ue2gtu8bnrjcx @9s,1 1k1j2falqqjz 1 7fphkh3ae00h 1 1f4hi5ymwgin 2 14n960m8z6aqn 1m \
lowhmobttj2q n ns0qjy7bybs5 23 e3e37qbwoy4y n 43fqjdolcjfr 8 c8munf4bh8fs 20 4prv4mjec23g t 6wy9708lmo68 11 -qlaegd6g62ft au 116cnp29492g 6wy9708lmo67 \
@18,4 2hdydn903dwp 3xkrl3ksr9zz 1 1 3288vl6vctl0 2a1vdwighwmj 1 1 2strbui0yytt 31p3ojj6cvly 1 0 4kzb46581v9qml @2g,1 1k23e7q97i0p 1 7fpdb9ajizgw 1 \
1f3v7qgdxwh2 2 14nqw6zekdl7s 1n loyang7z8cva n nslpt7t35bls 24 e3fw8i823rxi n 43f7n9n9cqwv 7 c8vwoxvtu7p1 20 4podkt2u09sv t 6wxzfzbj8kqj y -qlaej0jc9he8 \
ao 116k5gsfr3i3 6wxzfzbj8kqi @18,4 2h21h1xdcg2e 3ygr52askcf1 1 1 32575yqtt0nw 2ab04ow4689q 1 1 2ssjaph56qe1 31smdxwio3on 1 0 cs23akw659s1jr @eo,1 \
1k2npcw5g1pl 1 7fp924r9tra8 1 1f38xiod8hak 2 14o8mmnwqo0av 1n lp03ns0izeoe n nt6p89332m2c 24 e3hp8u0lutqm n 43eorf4k15ka 7 c94yqlpk1i8p 20 4pkw639cyny0 t \
6wxppa9dxael z -qlaeizhiqzvl ao 116rmxzkzjoh 6wxppa9dxaek @18,4 2gq3pcl5t7k9 3zcqc7zq27r1 1 1 3225ga4eybyw 2ak4s136mbp9 1 1 2srb9mhe88qv 31w52ecfjdvy 1 0 \
b8nfp49e83nvnh3 @c8,1 1k37zuujzbxm 1 7fp4t3h5nn9w 1 1f2mnil54kgm 2 14oqdbp0smcq1 1m lp1wnnthe42b n ntrot3nhdpak 24 e3ji8ptk9j4j n 43e5vu360m8k 8 \
c9e0se90k4sj 20 4phewgwl5zlk t 6wxfyx3n6wis 11 -qlaegcqaw8f2 av 116z44mpqnms 6wxfyx3n6wiq @18,4 2ge52330t5bu 408p6l3t8592 1 1 31z3qj59chnm 2at9bx8150t6 1 \
1 2sq38li38rck 31znpww3xw72 1 0 3n988jj8zd9pnr @3o,1 1k3s9sbmr9h9 1 7fp0k4vrs9sd 1 1f20dn7vwtp3 2 14p84cg0o71dy 1m lp3pncadf5ff n nucomkhiwr2k 24 \
e3lb8eagakhn n 43dn0g0hmnfc 8 c9n2tkt2ud4h 20 4pdxs7xyzz3p s 6wx68ztwubea 11 -qlaegbzt2ceq ap 1176kxnoytfy 6wx68ztwube9 @18,4 2g25it0n2axh 414no639a076 1 \
1 31w20pmzct8j 2b2dsdf0trwa 1 1 2sov7mijdsc7 3236chkqss19 1 0 47eypotq86e86r @2g,1 1k4cj402ay9t 1 7fowb9964dcw 1 1f1e3y1h9rp3 2 14ppvnr06ueww 1n \
lp5imp4s4sdo n nuxona4blg8s 24 e3n47r4v07fw n 43d45a5936xg 7 c9w4uin77l6b 20 4pagt6y6teh2 s 6wwwjgg9ikds z -qlaegcfot9is aj 117e1elz364o 6wwwjgg9ikdq \
@18,4 2fq531qiq2us 420lsze8obik 1 1 31t0atf764gx 2bbi5dsiko4c 1 1 2snn6pi1t2h0 326oy4fiz6dg 1 0 lt7ts6u7kuann @dg,1 1k4wrtvicioq 1 7fos2glkbu9g 1 \
1f0ruf38s1xv 2 14q7n9l4qay7l 1m lp7blq8pmq9e n nviov7n4xo29 24 e3ox6s8si5bm n 43clacihpn9x 7 ca56v84bg2tp 20 4p6zzdgj6aoc t 6wwmuawdbee2 z -qlaegbsx63vt \
ao 117lhjjje7g5 6wwmuawdbee1 @18,4 2fe3qcbr59w1 42wjl1gx4bck 1 1 31pykubiso8u 2bkmeygv2fx0 1 1",
  "2smf5ufxol18 32a7ithna7va 1 0 3elbbhuewmdxb9 @2g,1 1k5gzzd8njb4 1 7fontqmcb7ql 1 1f05l0tohyhz 2 14qpf76xiilde 1m lp94kk3zwt5r n nw3pbtsf7fv4 24 \
e3qq5m42s87z n 43c2flt4gl48 8 cae8vbejbnlq 1z 4p3jawflot49 s 6wwd5l8f5f33 10 -qlaeizhl2sxk ap 117sxavm07yg 6wwd5l8f5f32 @18,4 2f21g7lsf1kf 43sh0crfjyoy 1 \
1 31mwus5k21gh 2btql3keshfx 1 1 2sl751bi6jrg 32dq2ksah0yp 1 0 20xw88xbxccg5x 2f98cil7q4sz9c60bgg 1k617hqkea6m 1 7fojl3wcazff 1 1ezjbuacmka5 2 \
14r77e54c85fd 1m lpaxixuqzeij n nwopy9h900g8 24 e3sj3zututkr n 43bjl4luvuul 7 canavjw1z1fn 20 4p02rh2jbghs s 6ww3h7caikxf z -qlaeize9t4ih aj 1180crs4asnr \
6ww3h7caikxe @18,4 2epy8646mf7r 44oe2xpw60yz 1 1 31jv4mqwl1vj 2c2unt7i0uzk 1 1 2sjz4a42hern 32h8lecn8q0k 1 0 28zp77gan0qbve9 @fw,1 1k75knyzk8to 1 \
7fob43mziqta 1 1eyau1czkhx3 2 14s6smip5gv0b 1n lpejeltbeohn n nxurrhz5pok4 24 e3w4zntea3jv n 43ahww4m311v 7 cb5evp8bt5yw 20 4ot640hi3ufh t 6wvk5iwug3ye y \
-qlaegc82r3se ap 118f6r7jr8pf 6wvk5iwug3yd @18,4 2edu1q4cu2hx 45kasssee3mm 1 1 31gtedx5tozw 2cbyn3igubfa 1 1 2sir3ksxrugc 32kr3a7w8fep 1 0 2l7on9hu702gp3 \
@7c,1 1k89vi8yfdd9 1 7fo2nenrjubm 1 1ex2cu9mim13 2 14t6f3lhmk0so 1n lpi597q98e3f n nz0ugpeg66rx 25 e3zqu9qc3t5n n 439g9hxwxevl 8 cbniu63dl1bm 20 \
4oma1hqjhg5k s 6wv0vhmck7q7 10 -qlaeizzpda9n ar 118tzbq0vs73 6wv0vhmck7q5 @18,4 2dpirm7ghpzv 47c36f1tn3it 1 1 31apxlar932r 2cu6belcixv7 1 1 2sgb2bsu3ah2 \
32rs08zt6dkz 1 0 bbx0q8w5t8m3au9 @4w,1 1k9e3tufyiyn 1 7fnu72emtaxj 1 1evtwgmzworg 2 14u62nazdg128 1n lplr25abv1ug n o06xuqgorsov 24 e43cn7aeqgwo n \
438en4hn3748 8 cc5msv6dd0x7 1z 4ofej44s2yf7 s 6wuhmt399rep 10 -qlaedmbhr60w aq 1198qpbnlqf3 6wuhmt399reo @18,4 2d13hs1nblgf 493u5b41q2rr 1 1 314mgcuzzyb0 \
2dcdm1rmefer 1 1 2sdv1a5oqtvy 32ysthdhbzk1 1 0 4118rl58jk5fv8x @18,1 1kai9v9bs8ku 1 7fnlr14fi0a7 2 1eulgnam5n4u 2 14v5rh1v8f8zc 1n lppcu59ebe79 r \
o1d26cs02h9v 29 e46yf79h6t9h r 437d1jzg0biu 9 ccnqpidr49dx 2c 4o8jloa8j7l9 x 6wtyftj31uuu 16 -qlaeg9xu6ef6 ca 119ngmorh121 6wtyftj31uut @18,4 \
2cck3ytuyuta 4avjpkj32bjz 1 1 30yiyn6giycm 2dukj1zrsj5m 1 1 2sbf0fpzfyd4 335tizmbulak 1 0 3joandqvq0dyl @fw,1 1kbmdfr1cpw9 1 7fndbc99aan3 1 1etd1lw8bhz8 \
2 14w5heqelmz86 1n lpsykl92xj1c n o2j78dqd6f02 24 e4ak5n95sy3k n 436bgyvzk0m5 8 cd5um0krk658 20 4o1p8djlv4lw s 6wtfa8jf2krv 11 -qlaedl766dm8 aq \
11a25btzm9fn 6wtfa8jf2kru @18,4 2bnwhshvxpw0 4cn7vaum4o9w 1 1 30sfgetm0tr8 2ecr2g86t29k 1 1 2s8yzsc7zmmh 33cu4rzqzudz 1 0 214lfyszooapr3j @4w,1 \
1kcqepurucxb 1 7fn4vygqhzvc 1 1es4n5eq2nhy 2 14x58m1u77wx6 1n lpwka1rkytc3 n o3pd7k6nfxfe 25 e4e5v3rnu8eb n 4359x78ieyp3 8 cdnygn1oeeh7 1z 4nuvft2mtmgd r \
6wsw6bf7nit4 10 -qlaehupv7hg9 al 11agslo0dxif 6wsw6bf7nit3 @18,4 2az4ipg7v8jh 4eeumllzgxrq 1 1 30mbxmcubj6a 2eux89f6c9h4 1 1 2s6izbuwa7wm 33jumur45tql 1 \
0 6ivem3kc192prur @3o,1 1kdudk60jims 1 7fmwgwwwgrcv 1 1eqw9g15xykp 2 14y50y29pkoph 1n lq05y0o6bo0z n o4vjy31ry51m 25 e4hrj2o97337 n 4348ee90oft9 8 \
ce62axgarbe9 1z 4no27bcbqocy s 6wsd3trascmw 10 -qlaei9ict40f ar 11avemoon9im 6wsd3trascmu @18,4 2aa820970ksa 4g6fzkc7r9ch 1 1 30g8e8cftdye 2fd30iiy36kx 1 \
1 2s42z24ibff5 33qv185rv58n 1 0 89dnkrg9nl9lcjh @18,1 1key9y3713qt 1 7fmo27rfc4c2 1 1epnwinaeauc 2 14z4ue3fgpl59 1n lq3rkfcvuxeh m o61rf6k14g38 24 \
e4ld5hcyqcgp m 4336wknme6fv 7 ceo653ttv28a 1x 4nh9iqvswium r 6wru2q9aeltt y -qlaedb3w3y56 aa 11b9zfwxcsnd 6wru2q9aeltr @18,4 29l6ytbeu4qb 4hxzyajztilo 1 \
1 30a4u7cle640 2fv8f8hmk1uk 1 1 2s1myyzk67t9 33xvbwh1r1gg 1 0 50nvubtikuapw9 @ic,1 1kg242mbyghx 1 7fmfntka8wme 1 1eofk5o8kamr 2 1504p4bcshrp8 1n \
lq7d5vxxq4cy n o77zu523179e 25 e4oyqxy0ljf6 n 4325fk11gsu3 7 cf69xapz7bxy 1z 4naheqi6xp6d s 6wrb3axlksl7 y -qlaeg7harpwl al 11boitq3u7p0 6wrb3axlksl6 \
@18,4 28w142jbd3ut 4jpiivroop2q 1 1 30419hxec7me 2gddgg992neb 1 1 2rz6z2ak0qmj 344vivy8lh9c 1 0 9e76ayj6ervfl o8kbh5w59c1sldo36kg 1kh5vsdre709 1 \
7fm79rhdwiw3 1 1en78jasy4pl 2 1514kzrpl0g2w 1n lqaypwb5aoiw n o8e9155ly1v9 25 e4skayb863l4 n 4313zhkx2gp3 8 cfodp1l8rip1 1z 4n3pumx86xcz s 6wqs5be83499 \
10 -qlaeg6x0nzsk as 11c30ykzj8io 6wqs5be83497 @18,4 286qcixwto1m 4lgzpfhbm9ou 1 1 2zxxo2mu9h2v 2gvi46rrsoig 1 1 2rwqzbw049rd 34bvm6umb9ha 1 0 \
r7lgzlymb7kj7 @1v8,1 1kjd867cs513 1 7flqimehjl72 1 1ekqnbte4849 2 1534gbuovjwzx 1n lqi5q3dj2v2z n oaqtxt0zgfe4 25 e4zrb5dlya57 n 42z161miguwr 7 \
cgol5lrl1c64 1z 4mq8ehsafbo5 r 6wpqdvxrwka5 z -qlaeiuskiw9p af 11cvxb9ujwut 6wpqdvxrwka3 @18,4 27haiqaio297 4n8fi16m5k0e 1 1 2zru1w0t0lnk 2hdmegz1q4wx 2 \
1 2ruazrmet4xv 34ivltffy4iz 1 0 lkenxilsk2f1vhx @qw,1 1klkb0wwbzx3 1 7fl9stbhyrp3 1 1eia50srlc2g 2 1554gayg7zupa 1o lqpckmu9ws5u n od3i1cm9wyh8 26 \
e56y5oucs782 n 42wygcizfyhc 8 chosjyvi5kh5 1z 4mct5c4fkyf0 r 6woos8u0va8b 10 -qlaedf9as69z an 11doonozsev0 6woos8u0va8a @18,4 261z1hxo8em5 4qr6xshdrzes 1 \
1 2zfmr31b4mnf 2idtus6vgxvu 1 1 2rpf14w5r08l 34wva2navaab 1 0 7nc785oxowg0j9 @3o,1 1knr4nmvjeyd 1 7fkt4a4bgj0l 1 1eftpbf5n72o 2 1574l69cbkm2i 1n \
lqwjae4bqwv3 m ofg9mq1cxewc 24 e5e4vg4embxb m 42uvu502zj3y 7 cioztibph1yp 1w 4lzg3ljfzlle q 6wnncrjq6m5m x -qlaeishdoiq9 a5 11ehapuvs2uy 6wnncrjq6m5l \
@18,4 24m1c96ubuem 4u9suxf6r8a0 1 1 2z3fcrbt5y35 2jdztldvipp8 1 1 2rkj34vx7afu 35aujpncla9m 1 0 l2io4lti3570gwv @2g,1 1kpxosn55m06 1 7fkch33k5vvx 1 \
1eddck7u286r 3 1594unwdriq63 2i lr3pucagz4z3 q oht4ehrcec9u 2r e5lbfeajuk1b q 42stbphb0x76 8 cjp71cxceutl 28 4lm57l5gtkpv v 6wmm2yif8a79 13 -qlaedc39umxh \
c9 11f9rvi1kmdu 6wmm2yif8a78 @18,4 235fyspam7c6 4xs9a7m32uah 1 1 2yr7ul7e5bbe 2ke4b3zt738o 1 1 2rfn5qdur8fv 35otesgqpr41 1 0 2g46ty4gl73wd9 \
7kocl43an60k6oirzsw 1ks3zr20ioaz 1 7fjvv64vnj5m 1 1eax2gay7ge5 2 15b5914zz4zax 1o lraw9cya7qji m ok62nox7iein 25 e5shueyd35lq m 42qqwsmwrij5 8 \
ckpe4vrgp27b 1w 4l8whqt4mimo q 6wlkz78keo8w z -qlaeg05emw95 ad 11g23ulp5vcf 6wlkz78keo8v @18,4 21o5cayq8f2f 51ak8ej0pir1 1 1 2yf088x8wshs 2le7bjf298gu 1 \
1 2rar8w65652o 362rvd49arxf 1 0 3yjiy03yov85ab @22k,1 1kua1eol72lg 1 7fjfakcmya6r 1 1e8gv6056n3x 2 15d5s560kl7qn 1o lri2ixcijiyq n omj48tp3cngp 27 \
e5zo3zcley0y n 42ooljnlrkru 7 clpl5oca1y8w 1y 4kvpwyiy1468 r 6wkk18fqbgsg z -qlaefygfhzq2 aj 11guauk40v81 6wkk18fqbgsf @18,4 2063qpzifg2t 54spq9hurnmf 1 \
1 2y2sheolcjhz 2me8v30n7aug 1 1 2r5vcl10b43t 36gpxhmay0yr 1 0 i96hebzikjcvc5 @b0,1 1kwftvoje9aw 1 7fiyr93dsn6w 1 1e60qm7xzr08 2 15f6g2w92cn9n 1o \
lrp8naaj04bi n oow99gezwt8q 26 e66u8calvjdq n 42mmdvs8gm5k 8 cmps30sxmnxr 1z 4kilgz0ptqwg r 6wjj95ag8z9p 10 -qlaeimx26anr ap 11hmct8jtwj3 6wjj95ag8z9n \
@18,4 1yn9a10kjaic 58apsjpepitp 1 1 2xqklqmlm6vf 2ne8xy47lsk2 1 1 2r0zgrqp2t93 36unl7ywvvf4 1 0 3yvvziwzyy8xloz @198,1 1l0qn6u7jtt2 1 7fi1sjphljxv 1 \
1e14pzxmiv0t 2 15j868vutrwbo 1o ls3kfkbo2ku0 n otmte435hng8 27 e6l60mbqxzw8 n 42ii9iza2tms 8 coq5pwucvm9t 1y 4jsiwfbk49xz r 6whi65jo3940 10 -qlaefsziko5s \
aq 11j620g83c0e 6whi65jo393z @18,4 1x3jvdesqecs 5bskg07hh5tc 1 1 2xeckwubaopm 2oe7kc02euln 1 1 2qw3lf3hd77p 378kum5r2ge0 1 0 pz3ldebwsq2a43 @2g,1 \
1l50g4w4sj17 1 7fh4z0b7hayx 1 1dw90fisft7z 2 15nafqxtb8p4s 1p lshvmme4uaq0 n oydrc081016q 28 e6zh7oe7pps8 n 42eejk2v5ba0 8 cqqj0f1udvnm 1y 4j2oogb46zug q \
6wfhq8n93u09 10 -qlaeifvq6c4q al 11kp7i27m8n8 6wfhq8n93u08 @18,4 1txas84yfu2l 5irtlfljnrfz 1 1 2wpw2g3x0sb6 2qe0gh35sghu 1 1 2qmbvyvkkxju 380e6lyy1lgu 1 \
0 94ni5jzhft5p8k9 @18,1 1l998uvqa6ga 1 7fg8anmc6qdw 1 1drdm3sybx5s 3 15rd8ibg521vo 2k lsw67uhpydqn r p35312sam1fe 2v e7drswhstssv r 42ab83nql4wq 9 \
csqw0hy8fdzf 29 4id2odex5nrh u 6wdhwylmqawb 15 -qlaefkdzqh9r ck 11m7tohw9ppj 6wdhwylmqaw9 @18,4 1qmqt2h0hbv1 5pqhchbeeafi 1 1 2w1evbw538oq 2sdnl3to94ph 1 \
1 2qck7ynyanv1 38s5xwrwzpkl 1 0 9h3q4b4qm1stmz @64,1 1lhnv3tpd4dt 1 7fefde0yh94l 1 1dhnqv6w3e5t 3 15zkge7vkcbwp 2k ltoplhrvk7rr r pcowhxd37c38 2v \
e86b6jryfmtz r 4225sc6kbpxu 9 cwrl3rzfhmw5 28 4gyiwwbqi391 t 6w9k5y0ng3pb 15 -qlaefa3a1lmf cf 11p7gmj68o3t 6w9k5y0ng3pa @18,4 1n74nf5l2q1w 5wojv0u7mjw1 1 \
1 2vcwwuifovfm 2ud4zt6afjt1 1 1 2q2sl4rmjoeo 39jw4y4xurko 1 0 6hmg421vkkkgd9 @dg,1 1lpyk9qq6c6r 1 7fcn0mpy17ah 1 1d7z4bfnyw5j 2 167tuj3kw2d1d 1q \
luh6jy6d8roa n pmaarjk017ns 29 e8ys506g46qi n 41u1y0h8vqje 8 d0s927lvlvxd 1x 4fkuqprp925p p 6w5ovjbgljff 10 -qlaehr4s35ki ai 11s50iiaucx0 6w5ovjbgljfe \
@18,4 1fsh94ax9g5x 6aixtsib75mv 1 1 2tzuerlz3llv 2ybmtooujsgs 1 1 2pj9dx6593pl 3b37vxzwxyfp 1 0 6967ol9hasfd80v @3o,1 1ly5eijjf4ow 1 7fav8ad1dz0o 1 \
1cybqmkiuijq 2 16g5ffjh34w5c 1s lv9l29waa44v n pvxansg6x4he 2c e9r6nbwd5j73 n 41lzp0gbpzq0 7 d4svz6qxauii 1w 4e81bc4dpj81 o 6w1w01chvwpe y -qlaehe76rvf3 \
a9 11v0j32z6gdf 6w1w01chvwpd @18,4 17cgfejew9yq 6ob0rk0hpvhr 1 1 2smnxt59jgjs 329iafx33iu7 1 1 2ozq86niqvhr 3cmdiyxq65fy 1 0 9fzu1a1v4t0bui3 @c8,1 \
1me7r1d1vbea 1 7f7dcduqjnga 1 1cf4pzyfjkn9 3 16wz80wmskpzx 2o lwu6o833mfqd r qfc73g0pnba9 31 ebbs9a36husl r 415zy4giej09 9 dcu2x3strbfs 26 4bkvi20vl23c r \
6vuhbses5cbx 15 -qlaedn2xplbr cb 120lmifr8z4c 6vuhbses5cbw @18,4 x2ado3vzriq 720tx7q4ql8c 1 1 2r9cuy7jfb16 366rq68wp2mw 1 1 2og71rtrtan2 3e5d5bwpllbo 1 0 \
w34m9o339eyjav @4w,1 1n94qv0pyqb8 1 7f0k8gj70z45 1 1bd5ouw8m1x9 2 17vdu608wimoi 1v lzyjtlyy8ijr n riqckmxwsya8 2h eeg5enz13xlz n 40ajaqbip3cs 7 \
dsw6k81cdq9r 1s 46jv9ze313bs k 6vgf6j9fg7kp y -qlaegcjt84db 9t 12b57gpkxrhg 6vgf6j9fg7ko @18,4 0 0 0 1 2oia7sfg6eob 3dzhtqkv06vh 1 1 2nd4ebmdtmdt \
3h6uoxyxx6z9 1 0 6wrmzwyrzcql0f @3o,1 1o2idhg8sh68 1 7etzu73q026o 1 1abqpymud64e 3 18utfzmm708b0 2y m31s1u4o095y r smwzi52pow5u 3c ehjdmw4qvo86 r \
3zfrgi3w7byn 9 e8xyeif8v7ms 21 41uaed57ch49 l 6v3bbvl3sjav 14 -qlaegcp0l59v bn 12kwn65kanh0 6v3bbvl3sjau @18,8 2ixqzd8tsofo 3tdzqo8sk1uk 1 1 2l6w8jpzbgss \
3n7xege9xp4o 1 0 329g3avkf9rhi3 @b0,1 1ogng82suyla 1 7eqsuacep28y 1 19t8rktrp8x3 2 19cxhxwz9vrrx 20 m4kyk1qsgsvl n t7bi1ct2mbh4 2n ej2k53qvc7xt n \
3z0mpp5aov3q 7 egyq83uqcxcr 1q 3zlg54tq3g11 i 6ux3lbesp2r4 x -qlaejfws9x43 9n 12pihajrj33g 6ux3lbesp2r3 @18,8 2d8u96obmypx 48jnuvd50zsh 1 1 2j0h1omfeb9z \
3t6la6zyifcq 1 0 sedl95bt7nq8jdf @4w,1 1oufvk5aswbm 1 7ennxxbbyelp 1 19avu29al4fl 3 19vb9b6lxk553 33 m63uiivhxudu r trxqzvzynppv 3j eklg3kvkt9g2 r \
3ylo0pqvcqqf 8 eozfdqvw4sp3 1z 3xf2uyrsmyr4 k 6ur3n694da3w 12 -qlaed61jttk3 bh 12ty25gj74zk 6ur3n694da3v @18,8 2ac858cosk8b 4g1cdc6f4vzv 1 1 2hx5l9byfz6l \
3w5279ir3da2 1 0 d0bcsgl3ilgwk1 @11w,1 1p7w0y4o9ima 1 7ekl423d3nna 1 18snwvsau9yy 2 1adywe7fkx36c 24 m7mfvdtdxqn1 n ucrycphstbf3 2s em41gftgt5p9 n \
3y6vb9mnmllk 7 ex01ptcw2umo 1o 3vb2kne8nl7t g 6ulb9maugg9f x -qlaejjn11mlm 9f 12y7lifh5kzx 6ulb9maugg9d @18,8 27dud00gn24g 4nh00q4yuoi4 1 1 2gtqw70cbsgu \
3z2z7o6ne5oy 1 0 eusil5ffvbfw7f5 @4w,1 1pl08ronw859 1 7ehkbr6m90uw 1 18al06w0wgf4 2 1awwkw9ss9ixy 25 m94qiq1fp2g0 o uxubab40vqb8 2w enmc3s1ikhi8 o \
3xs8jnjo8ts7 8 f50l6bzoo1t1 1q 3t9bigzzyi0v h 6ufq8ecj0s3q z -qlaegc5926k5 a1 132bbadamiz0 6ufq8ecj0s3p @18,8 24def4wd1e41 4uuotzspkmy5 1 1 2fq8g4g9ss6b \
420cvclohzgz 1 0 an4alvt0pak853 @3o,1 1prfzhj2fi26 1 7eg2ov0htxym 1 181lfc8m68bm 2 1b6h8qc6jizk1 27 m9vrtbgno4ft o v8gmcwibqqe1 2x eoddedgqjji1 o \
3xkzdbhyolr9 7 f90tqvpaji7j 1p 3s99c9in0tm7 g 6ud0ep2si00j x -qlaegbabcwm2 9o 134b1qua8or8 6ud0ep2si00i @18,8 21ak592ubsyi 526grf72u66w 1 1 2emlqazi8qji \
44x7pi0lcms6 1 0 oi824wv0zjrwf @vs,1 1pxsvdr7izvf 1 7eeljz3d08kg 1 17sn3fteupls 3 1bg4hcar704e0 3a mamqerkunbp3 q vj51s2gvcf9z 3q ep4bztkxiqrb q \
3xdrnms0i2fe 8 fd11ibovrpex 1u 3r9q6c7s31xn h 6uacce8n48hj 11 -qlaegd5g7dsg az 1369eehgfnhv 6uacce8n48hi @18,8 1zq48xb3nqy0 55tnhgdqczo9 1 1 2e2qlrm36gsv \
46dg8b73mkjq 1 0 90kdtj5o79bcl c4a5qky2mo0waou1la8 1q42xvjqrqoe 1 7ed4wz5dc79q 1 17jq0hdmsftj 3 1bpubhryfpln7 3c mbdmanuzexa4 r vtvmh6cce3v4 3u \
epv7vpv2accc r 3x6led90qdyt 8 fh18fs5rmsc6 1w 3qaplzpltqb9 h 6u7q0l49vxpc 12 -qlaedvjv3xbb b7 1386e46o1v43 6u7q0l49vxpa @18,8 1y4x6duzwxf6 59gdoq959eod 1 \
1 2diu7katylpq 47tk8mi24j40 1 0 krb53p84o7jnf 312jfn8ino082o7iebk 1qaa8iqh4s1g 1 7eborplbe5xk 1 17au68ib10a2 2 1bzms7n3s2h7n 29 mc4fhahyzbet n \
w4odnkc6jhjz 2z eqm12ci1uqh1 n 3wzgl4a6njkf 7 fl1egljj62rz 1l 3pc79cu5jg44 f 6u55emmgp7op w -qlaeioolqgpc 9f 13a21ji7ioa9 6u55emmgp7oo @18,8 1wiworqeve1y \
5d2nlbub8jio 1 1 2cywh7xpjfgs 499jsnfxjkhu 1 0 2hyngghbmxn933 @18,1 1qgesjg9zfvk 1 7ea943c58so1 1 171zkw0kgxmz 3 1c9hw2auvnzfe 3e mcv5xntjz9a8 r \
wfjc06fu084t 3x ercriptmuocg r 3wsd7tjasbdx 8 fp1jl6a8t0r6 1v 3oe6q8braye8 h 6u2mhfnf8njx 11 -qlaegn3gma4a ba 13bwdnfsmc25 6u2mhfnf8njw @18,8 \
1uw0arm09kdv 5gohf6x7cbuu 1 1 2cexc84rncvu 4apeyk3jg7gu 1 0 bbrgq5qs3olnq5 @16s,1 1qjg21subhft 1 7e9jgukses4n 1 16xkqyfo2ex8 2 1cegg0kuknve5 2a \
md8i55rvoeas o wkzn9yv20pqj 32 erq3q7ryjtd0 o 3wou2ia9enf2 7 fr1lsboc8y9n 1n 3nxd16jdk9gu f 6u1dngjy5kiv x -qlaeh9wwk5e5 9m 13ct24wkh3qv 6u1dngjy5kiu \
@18,8 1t85982ve43k 5k9ve450r3pe 1 1 2buwq156mda4 4c55sh580zwf 1 0 39t33drm122u09 9p0xe2cuwj7x1co19ts 1qmgnebf87vf 1 7e8txz3o93b3 1 16t68945yyii 2 \
1cjfo1es9be7m 2b mdltnx8on2jc o wqgiok2m7dca 33 es3f8z8rihlk o 3wlba3th5o5g 7 ft1nr13lwwcb 1n 3ngnnhj377lh f 6u058clsnzdm x -qlaeei28n3nm 9n 13dpf3dqqy5e \
6u058clsnzdl @18,8 1sdtsjmst519 5m2ehvdiqhck 1 1 2bkvu6e5hsha 4cuzllef78rm 1 0 1tzb5ymz0d3vv89 @9s,1 1qpgkvkdogkn 1 7e84jfa15lad 1 16os0l4tkvsm 2 \
1cofkg7lizp1x 2b mdz4ihaq36sk o wvxykqniplaj 33 esgq3jasylus o 3whsufn6t7yy 7 fv1pfqry8zfk 1m 3n02jujsyrxt e 6tyx87gpp0d3 x -qlaeij05klfm 9h 13elggxzhoz6 \
6tyx87gpp0d2 @18,8 1rj8hh2h5zbx 5nutpr4bfoiq 1 1 2bauk1s6z6ba 4dkschvyosc6 1 0 ismsxx7qzohi45 @vs,1 1qsfuhfx7h5v 1 7e7f97z1080a 1 16ke473uwoua 2 \
1ctg52ri4wdth 2b meceo1zu726v n x1fyrxyznoyv 32 esu093zx2h93 n 3wearnoym3jp 7 fx1qw1w9fs03 1k 3mjlo9lf8tk8 e 6txpmo5eexfh w -qlaefhf4y9vp 9b 13fh6jrmpchc \
6txpmo5eexfg @18,8 1qocw1emlli2 5pn52p25ymec 1 1 2b0svbfbm92y 4eak1ft6s5dt 1 0 tobrlx0zpf3csx @2g,1 1qvegihirgq2 1 7e6q3bj4nuko 1 16g0ivy0fsq5 2 \
1cyhe8r9lkrua 2c mepo56xr0vnf n x6yjn8644mwt 33 et79q8xtwapn n 3wat1lconwmb 7 fz1s2dakwi5w 1k 3m38zhq7ftmv d 6twifujtbmje w -qlaefslb21pa 95 13gcl9qephji \
6twifujtbmjd @18,8 1pt6j9ixu8kn 5rfclml0ujqp 1 1 2aqqrnbwgvqd 4f0aooahly1a 1 0 giiyysxi9hkar @9s,1 1qycf4larvuj 1 7e611pdpv03z 1 16bn8n9pgqkb 2 \
1d3jc2aetk0z7 2c mf2wxvf2d67o n xchpbavy41bw 34 etkiixf58l9w n 3w7bo7dmskzt 7 g11sygklx37o 1j 3ln0fzid13wu d 6tvbnndjv1wv w -qlaejgxlkvm8 96 13h7opxp22px \
6tvbnndjv1wu @18,8 1oxox2sn6w65 5t7gbgs6db1d 1 1 2ago8pej7xm6 4fq0agdcbb30 1 0 475qpgsh5bnvq9 3sc6ak1nbl0a3c9dzwg 1r19qcyql32l 1 7e5c4e1o7st4 1 \
167a9nm4nb0z 3 1d8lyff0yqqhy 3j mfg51hrvmhen r xi1fo2v770h2 43 etxqmjryhwgv r 3w3unm19lodc 8 g31tlgom0wlr 1t 3l6vzx8t3wmo f 6tu59s2wiasv 11 -qlaefuvsvsd7 \
b0 13i2h4q4em9b 6tu59s2wiasu @18,8 1o1vi7a9tq9g 5uzg94gcskcu 1 1 2a6la5fy94jv 4gfov10c7qzx 1 0 7xjvn22prb4kn1 @dg,1 1r46ei04r4rl 1 7e4nbbv6tmmb 1 \
162xlprc0t7a 2 1ddp9o6c3hh1h 2d mftcgm1t0775 n xnlr2xodzabf 34 euay1o1vvm9d n 3w0dzmmp2uxc 7 g51txrjtanpl 1j 3kqvm47wqqy1 d 6tszacpvhppg w -qlaefi7hqgq1 \
96 13iwyftts2gu 6tszacpvhppf @18,8 1n5pq1ibhaed 5wrcfi3ul01b 1 1 29whvn4wlp9o 4h5cen37ygxz 1 0 1kc6mry8jap1fjj @fw,1 1r72fnw1a7xu 1 7e3ymimyc7wr 1 \
15yl8vn5k27w 2 1dit9tzrfyehi 2e mg6j70ios7md n xt6nlmoavs2u 36 euo4s2irnmol n 3vwxo9rxqw8x 7 g71tzkskyc20 1j 3kaz8zopfwuv d 6trtp7oeluc7 w -qlaeetd2jrkz \
97 13jr4rzdjd4t 6trtp7oeluc5 @18,8 1m96yjm3en5q 5yj4vhymjhdk 1 1 29me0u21tu42 4huyxjewn44n 1 0 d1e7umw46tn2cj @og,1 1r9xu0ahh9sk 1 7e3a1xsksthr 1 \
15u974ww5uub 3 1dnxz0z8joqjx 3l mgjp8oesnzoj r xys5cucrvgjr 45 ev1atqevjeqr r 3vthpi9eafo3 8 g91tqnei71f1 1s 3jv6v3cb5sho f 6tqoi9t2t7pe 11 -qlaedplg9wvp \
b1 13kl084g60zy 6tqoi9t2t7pd @18,8 1lcak1xkrfb2 60atlzyfwae3 1 1 29c9pdntsns6 4ikkfypixzrw 1 0 mkccjsy67kvzgb @18,1 1rcslp76hyn6 1 7e2llkoh5bqt 1 \
15pxggn58g9d 2 1dt3ddy6tqv0m 2f mgwulmpjdpmf n y4e8i0jlqs9a 37 eveg6opm94on n 3vq23af79q6n 7 gb1t6m5eusaz 1i 3jfif0hw68ng c 6tpjpgl8kihz w -qlaeczfwtwye \
91 13lekuprgo4l 6tpjpgl8kihx @18,8 1kezt4sdqaf4 622envqycdrj 1 1 2924wxaccroo 4ja4y5mg7s0k 1 0 6dmhv9j6hqmtzo1 @3o,1 1rfmqx3bjmk5 1 7e1x9eigl85w 1 \
15lm0t2ib15n 2 1dy9h2rewc8dd 2f mh9z9yxvle7a o ya0x7p7yhr21 39 evrkv0xygt9i o 3vmmtjxwjif6 8 gd1saxuk6tum 1l 3izxveepe3jt d 6tofaqe8gf0f y -qlaeeov3czyk \
9l 13m7upkfh2ql 6tofaqe8gf0d @18,8 1jh9ydf8e10j 63tw20pu0s17 1 1 28rzn458x3cn 4jzogcqbko06 1 0 5jpkz90x6b240r @n8,1 1rig9sgq903f 1 7e191eyxmlsu 1 \
15haw7d3jqsr 3 1e3ga5sgtb8o6 3o mhn39jq5d6k2 r yfo7knh6hikz 49 ew4oulq88lma r 3vj7watwx1vd 8 gf1r3nvaoxpv 1r 3ikh6sjomie8 e 6tnb9yktgkbv 11 -qlaegd8f6mr7 \
ax 13n0twnsw5yo 6tnb9yktgkbt @18,8 1ij465wb5woh 65l9t9yvg13g 1 1 28htvlbly05l 4kp6ysj2z1j9 1 0 24tjtrgek2jvlv @fw,1 1rl96g3mghuv 1 7e0kxlnghaau 1 \
15d02o720kp6 2 1e8nsq00jksqz 2g mi06k97964u8",
  "n ylc3o95f8log 39 ewhs5b7c1jwg n 3vftbipf4f9h 7 gh1pkpsnq78x 1i 3i54brwuwhes c 6tm7n127ywat w -qlaegb8gh3xo 92 13ntijjvudsn 6tm7n127ywas @18,8 \
1hkhkfrmqgxp 67cjyic3dv18 1 1 287nlzrsaife 4leohpg09mfu 1 0 45w1wboxr74n9 @2g,1 1ro1h28mn1qj 1 7dzwxxsolngp 1 158pk5xckb17 2 1edw0x63fu4eb 2h mid966jfhyhe \
n yr0loxwg8ccz 39 ewuur8jiddjm n 3vcf35cvzx4s 7 gj1npkvasddm 1h 3hpv91nfru7w c 6tl4dw6puzed w -qlaegclq5yzj 93 13olwo18xd52 6tl4dw6puzec @18,8 \
1gld6db3vjvu 693qikduozav 1 1 27xgtybaheuf 4m451btq9425 1 0 ylh8itoygtet3 @zg,1"
  ]⟩

@[no_expose] def actual : List RowCertificate :=
  StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k7 .ordinaryEdge ((StaircaseData.B12K7.ordinaryEdge.cells.drop 200).take 100) actual = true := by
  native_decide

end DiskCovering.N19.Scalar.StaircasePointData.B12K7.OrdinaryEdge.Block002
