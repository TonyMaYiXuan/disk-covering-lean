module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block025
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6852, String.intercalate " " [
  "g 97 b4 kx m8 1 2 7v 8w 18d 18g 2v 5k 2x 0 1 gjdgxs 2 ohvd5d 0 1 2t 0 3 1 0 1 1 89oqgw 2 3xrx5f 44ud8g 1 1 5yc1s 6 5ukp3 3b2ozk @6,3 4 a292x @r,1 1 \
kv94f @i,1 1 78op evu4g 1 juyjz @9,2 7mh5 4rgu8 1 1nkc7 117lb4 b 2kfd8v @9,2 1a705j @i,2 @1f,2 3 @u,2 1 @1c,4 @3,4 4 1 gjdgxo @9,5 5ighn8 1 3 0 1 17 @c,2 \
5ighlx @9,2 7 2r88tm 1 7 89oqgu 1 7 @o,3 44ud8f @o,4 1 @c,2 @x,4 @13,6 @3,m r 1 gjdgxu @c,8 89oqgx 1 1 5ighna 1 2 @6,2 4 0 1 8 0 1 q 0 1 7lusxw 0 1 \
1bnuvb @u,2 p @l,2 4 2r88tn 1 d @9,2 4 @x,3 @9,2 @x,3 @13,3 @1c,7 @1l,6 @1u,9 @3,s 8 1 gjdgxq 1 1 89oqgv 1 3 @6,2 4 @6,2 v @6,2 89oqdn @6,2 1r 0 1 n @9,2 \
5 @l,3 0 1 2 0 @r,4 @x,3 @19,4 @9,3 @23,s 1jl58r tro8w -2ge9dh @7d,1 57qf @7o,1 1k2hyn @4,1 1dqxx 1njchs 79mzf @4,1 -6gai3 0 m 9 15pvc xg6a3v i \
-1frrpddnn 2al9qaf7k r 3i1h3v2o99h5 7olf6y1sj37k 10 1ngbuem8u3 rnqpw7dnibk j 88xbo65c70tdp 157mc3bv6qchc s 1e5859cz7gpvb3ztz 7o189o1iy4g826yo 11 \
-n1h3x537739roa7j 86fpmb8tt75azxts t 93w2fwl1m777lmmmom46k4vn f0q7f72frqm2exp4eclq8u3q 12 kqj8tibf1mnrs8cv57tzmc 25v4t9db75ujct1lnnzo86n 1k \
-q7rrh5hbhg7gwsw270g0 4hgkt3xne7v4hc8umgonz 13 84n8fgnkhp41kmtnlmw83d56rciycb2vr9ir vciuppbbj6u2les80z501j6nsnqjh0kifits 1l \
jej42dfjjpu2htmf6uio8pmv3vtbwe2wfeo 1yj6f3tygy6dnu69i27293g5zjheptaa5gxd 23 -p8s26ytq0amg1uevoaux7muj20oq8bm0lq8 0 1d \
-17odww31cdn899yoll8mckcvtzkrm8re5c29vn3wj1rx7ulmo imv4gbdmxsyg2gkoe6mt2f3pyal8qgbzdirkftnclfl1qzsv 1m jrcxq0qddkes2t32d5h9lz82a5fe17l7z9w88q7s62o4pww0 0 \
24 1126z6rr4hqupxq91tu5ik49oqdedjyjhofi4i89465eybdc0 0 1n 2u9b2jzsnnlvr1y32yagek9a8rys5y7gkm151yt7myraj4wp2vc0 \
70m56ge9o359riiitons5ymo96vvj9wi3gquxkms0mm1usgsm00v 1w -aa3d7wgp5pdlodb0ohdxtbxclkbqn8f6j9sa0gxkbw4oqnay68bf5 \
dn722jvqsu48zi00lpy8rlc35vdzbh976qk85a4ah7yvlvcnms1oa 25 -2xiyd63eyun65y40rhs6kl3uuzh672kztys26jipou4zwsqhnib \
6tlj19xvef24hr00auz4dso1kxoznqmllda42n258lzfsxobte0u5 1x -4jybg0xqc4glutlteavrhma6n8ffxr69m3u1deaa4u43wk4gwudv174ln2gg \
5hpkoz46f6zv4hcqc1hi2nu4m38q8bie6rno6ik42twd53cgw0rpbcgkmmll 26 1tnsb4uzuaojuvzyy7dovwhspfaias8k69vbje37b8p8sgvksiwc7pr7olqw \
1twiwbpe52bydhs8s0hu0vy1jd2wqru4q97w266pcxysdp45mo98fs5ivjj7 27 -1aikus6ogoxjh3v1isp08gg2o5iwvort33ztpgk6nprohjh6vho8isimbt6nn44y12c9 \
2d71pgcmp0vas8l8w2z67ebli1v21id43nkt9bl10kzgp5hm5fnuzzk0aihdo7vo9bun @1s,1 @1z,1 3pixhkv8vw3 fd6udw3l26f4 @15,1 adz111dnp0gmetv5z51xc @11,1 \
cogsfmfphboxcr905vj5elfwsqj6dblxp2ww @x,1 1zs9semnyvrushbs36a4drl4elbh9h3n5z8rtfqmbp4kx80t8g 1d4b096rvom0wcllnrsmh5qepsc74qxbio980j0fg4eaczj9ka061 \
uthjjr83r48fyylu2r57k2nca5lzfpwq141m7ada7v4z37ke2vt34 @j,1 8vvi8xz6hgmysqc7kkt2k9jcx7zpfqfy4nwz2tluejklpvvdku4n0ajygp97a4g @f,1 \
6rebbc3t0jbkh2cyh0sgiv7pkuycehzcvxgcgx6ow5avvf89ysxx6uk06q318rfq4pn1as5c 7z74tk54bt6zi7xaf67kjlnbm1xwu27ftajgwdz46tftm01k401eiyjqkmfettz0gloxu7z1oqp \
hz9zkxepiysf8lj0la24scg2ry3faqn8md4mnp7wq47pyjma2hrwgj1z5cl29mjg6jze39ba1fpm134 97 b4 0 1 -gi9a6h @m,1 -1jxaad 0 -1tmjp3 0 289459 @af,1 7v 8w 0 1 -7qycyl \
@al,2 @e,1 -foqwh 0 1ngepn @bi,1 2cjd 3fgg c5i9 dpts 17l9kz @a,1 1psp 270g 1inwp 1ivb4 3ppd4n @6,1 -7arubj @k,1 -6eu1wl 0 -3aa1v39u0h 5968lffcc1 \
43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 3ircds3hbrhk4c5j 2ewkwbjdekvey29s 9k3gry4x423jqh5 @7,1 4vi49d @u,1 @d7,4 \
kx m8 97 b4 1 2 @8,2 @c,2 2v 5k q 2 4dyzp @ce,2 @d2,3 kt5npj @ce,2 @6,3 v5cb5 @6,4 4 5zosh @22,2 vb325 @9,2 3piir @6,2 kavj7 @6,2 utl89 0 1 fetsn @9,1 b \
2hhn3t @9,2 2hngq5 0 4 @d5,b b h @75,2 gjdgx9 0 1d @36,2 1 1yisu7 22f6m8 1 flj43 @dz,4 x jx5r @f2,2 44ag2p 0 dtoaqj @b,1 -2d9li9 @a,1 5z70r 0 1f5p5v 0 \
7uqkd @8,1 1sygz @f,1 -9ob7p @a,1 m 9 5z70r 1o9oh5q i -1gj5jdbb 2z57ii68 r 85y1srkg9gdl dud9p576ukn4 10 -1c65orgog7z roqjeaedp5a8 j 4gzcw7od4b6y5 \
q1xqlx35ri68 s mmc8vw8s0z0jyqk65 3d6omuwx2804vukn4 11 -ijky9fufsz0gtw41b 6qdd9ptu4g09rp5a8 t 5hglxnyp2i8t0p8sjq9amgn 6ythk9g4kec0kma0aszup6s 12 \
jb0z6hd8xmslpprn0rvzxyv 1jqjwi3l0j6o4ky82efytli8 1k -a2j1qwot5lgve4okxs 1hx99ebh21oyspjk5wt 13 2abvmfk6qehvg2jiex62ikqrz4w6to5sx2n \
9bie5fdvpxgzdbepd28rbyhtv5i1vc7a32o 1l 4ds1e8bj0uuy73sdvxpafn2c9kstuj0vsw kywdu7m8dcb7kyo32e1phwm473dm7igdox 23 -778zlf1qci7fvyy7ybxd24aamlv37cgt8g 0 1d \
-7gghnnitg6sbn8memrgh6terudhax41b8o7tybvyzr3czueio 3i7e5tfsk5tsq5a3fmffe3kjwz4e7vlmj2xmrhg4wgsofy3oj 1m 2zgarq8oidmfrf9f7uqizxbi1zxp3xq9ai86c9ugbbr7ibxcg \
0 24 66nbbh34boqpbbjignk2xdik20e2vnbjd8bzp4vrreyou7br4 0 1n zrkocejzchjwqckfz66fiqhmraukmv0g6kz2wzjydpnoye9syu6n4 \
2pyhk10adlwpu4sof4ehxjxs9kyax31b86uuh712t7k0hrz0attsbb 1w -1z68gtlvfehog5sjn74129noa6d3n24xnow0yt915uha3itq6mz0sp 0 25 \
-4lzh56qayvqv4jth6t13sdo64umu5pjc0q1ihtq4d7igq1f6j44 dzs8056mik3ovjix0mn4sk96if6papwglju2gfkz12uxea56otywh 1x \
-fr1m6v5jq2feijfmvc43ewvg5lpkldyk2h0246dphqx2ks6aj3m7nzauabma1k i7gr1fruk4tyvwhht9m9agwykox91js24gd49be40kzqh586p3orqsk5f20a39 26 \
j1y24066pwh4i6hw1wkbp0ei8z53659bgj5at6a0g9p0yvspx8fg5r5lt6ep1g 0 27 -sucigxsfq94bs0a2b303otq5wjxjekf6a9sz3fezfh99lfhtpzv0xzcyrm0llb9v4pla8 \
1doipxn2phloenmrezah3tjo34bgc6f5rk0uxb72zaf8kcvurm6c9hmbnuet7jc2ec7wjj u4u8kv @1x,1 enl87tv0zpz 1jdh2sksreakg 25nerxkubl5pmmdrlh 7nrj3jb2fm7o2pqby8 @11,1 \
2xv7mq1w1n14f0b5mhjocti4xr7xbevopvk @x,1 aain7c6ti67a7iyqb046z69utfktl7iy8e0izxrck6wpi2kkqo @q,1 1lz7f3yvz62o0tsbw2480x5jd2kv7x4ssi7svoyj8hwvjdslyi6nshs \
@j,1 15ch77btbe5xn7ix9ay5br5avd0ff6eh23ejzjz291pd8xcz6t3cwy8xqt1kp8rw8w @f,1 3ubx1w1dilb5w4yqyfbbdz8qyqwbce7r9rqe0dbn6048218nbxgbukbg0nxdmzvlihrtk19ts0 \
12grbmwgp2xp0pyraezmcw7afzrkxelilxoh5zduup9ft4o0ad1con6qpjdiu0ajgie67343s9np \
2cxdixxkouued30x625ixvomoo7s2qsgi3388uhdj679byi15vxofrg79be8vtf8buztpa1h9gurjk74 kx m8 0 1 -emj849 @m,1 -1djue9 0 3sd7x 0 4jqw47 0 @5g,2 0 1 -jmarx ntc74 \
@3h,2 pxy75 @33,1 @6w,2 @6u,2 @6y,2 @6w,2 @6u,2 @6y,2 @6w,e 3cfa45f8v063kskj @6w,5 @6m,4 @70,4 5b @kh,3 5v 5k 2p 0 1t 2 b7yhax @6k,5 63u3p @q,1 2 29xavn \
@k7,4 7 1 0 4 bg0gt @i,2 gkugv @5n,2 6bly7 @6,2 cb7l bwo3k 1 4dqjv @km,2 ayctn @6w,2 2ayazr @c,2 2b1l1n @6w,d 7 @k1,c 240m3b 0 1 3efvjl 0 1 b @jv,6 @js,3 \
@jp,d 12 @9,7 @o,3 @km,3 @l1,2 n @u,2 a4b47v 0 1 37j6bn @f,2 8 @19,2 2 @r,6 @la,6 @l7,g m 1 gjdgxm @9,4 3 0 1 b 0 1 89oqef 89oqgt 1 3r @f,2 5 @6,2 @1f,7 \
@r,5 @3,8 22b2cj @aj,1 -27ekoj @4g,1 -2rau73 0 dih4p @5b,1 5n64b 0 g1ix5 @8,1 -z3bt @4w,1 k 9 @c,1 11mtnjy i -13l2n1if 20q0lv28 r j6hbm30viyv \
12we6wj5qjls j 9olj940dd 79intjbqgw s -fq6z1dud1v9x c5wr7fq124p8g t 1oo9py0eu9ho18sm3bnr9 2efbarbbb78ucut6v4www 12 -pb1yd2tj03w4u4u8 82bmi3ammnakr1qz1 1k \
-1166s3jbt79s0ia68 0 13 -nso4lea6tcbnxge75ziysvbys3w5pips 7e6ucd57oek75sx50dr9l5cqc14hyo8l2p 1l 278jxpc00smiu443flb1ano95wemm0su80 0 23 \
-2j5yw365yagkt9i2960xmmjgdieslusp34 0 1d -2cmhrizflo79734flved958htsnu1rq04w6e6a5 9vlznztgevvtuf5eonsjvxgqfyn60x5xazztaza 1m \
-agzwycqs6d6y9k9ihm9ysk3zu8ccwxa9o9fny8 4xsztzwq7fxwx7kpcbw9xyqd7zbl0gkynhzwnhn 24 -8unxu53caciybjxea0qbtw055fomly7x419ts 0 1n \
-6npbu9munm266abhgmdnkkfaw7x9hq194233pofn08w brbjo4sbbx01se4p0exxd0gi3snvrpcke7404p45hnj9 1w -1kavty78kjz6cm4l9z9xtf6k7o9ha911dn0v2492dc1w \
3x3uk1lfrz00lgpkc4zb4c5i19jyl8g6sqdc1kddtvuf 25 -4of49kybow4kayu9ljywfpfn61qjeu28mesducbk5hrw @6,1 1x \
-bva4oddiaorjbea6slkkcm3cgwt02kn9blknlhx8kqonaxvvymbnto dfnekfeb6b8fui5vs9nk0m25243a6q2litxmuuoyhpb9m057xqpo5d 26 \
dv5yzx1zfrr7qzxj7bjm0u6k81uogyctojt8iere0wax43qwgskkcg 0 27 -m5wm52rc0bj59r1w21zeyrbgs7y5h2nyi369w0bj6ohfe75h4al0nqbync6g0 \
125xk2giw5qi0o65upcelqj9jridda4mc9y5cu81k72nmchefd5697z1bhqhk1 itetrz @1t,1 5vtvj8tb yksm4x13lfcw @18,1 ijfz68xvmt3o2i5ts @14,1 \
1kalq89fmvs2rqo73krccekscs0wuk0libk @u,1 1p55cm299s1y0qek09ft2u0jdj6qkrh20h2mlzi8 @k,1 4jd5iqw98kji5cimhhuf4ll5apbgrjvbuvkwy9ivm5bls @j,1 \
ts2b55k2rw2fedftbkgvo4y9e9lpze1h6wr1qy101q5nio3w4c5ips0 @f,1 2u2jotdt48pdbmf8guwq2k2qmzpl7a341pt4ama4gonguojzuwfd48ldzazkcvt0qo \
12grke1d6ybf708dnlm08x9701rtputmm4nfzdhqy17j66wuye0vjqjw23rvgcdhpvewb 2ezjpt5bd7wotada28rubtxpxluqtrlj4v9euhhh6vt3a9u4p9n1a9sts1tmzwff57qh55n9c @gj,4 \
-8onz89 @76,1 1jxaab @o,1 -5wk6l @2t,1 1z37d9 @4,1 @ab,4 -865xep @c,1 7yqz 1hl0g 422l tro8w q5nu3 @k0,1 @gp,4 9jnp evu4g @a5,2 ycp uv4 5a3a9 tro8w \
-gcldo3 @q,1 -egaxnz 0 -77imoultqsh cog1e0d4mw1 afhnsau40lc 0 109i6w6xgegngxcqz 15xr6aw30ot758irk 30sikoksd7dyes28x 5torvigf3g1zq6lts 10v7278ov25ljf9e5 \
q7lhft1vxi8yrtq8 2xbhlz2kudbdyp8sg 51biygyna0b9cmrqv br281j @10,1 @9p,4 @u6,6 @a,4 5t b4 25 2 alote9 @f1,3 @9z,2 a2sz3 @u6,2 1hp36h @1n,1 @gy,4 1 @a5,4 4 \
ogtx tro8w 1 a44dv @9,2 50m9 9awbs 1 nv481 @9t,2 q5mi3 0 1 q5moz 0 7 xs6v @2v,1 4 191z33 @16,2 1922fn @a5,d 5 @a5,9 1 1dm4et 1 4s5y7l @6,2 13ft4n @u0,3 \
@u9,3 @a8,9 @r,3 @8t,g w 1 gjdgxr @9,4 2 0 @tf,7 1 m1tyl 1 22l0z7 5ighn9 1 15ahjp 1u5hvr @9,4 b @r,2 2 @c,2 4 @x,3 @6,2 2 @c,3 @1l,d @3,9 l 1 gjdgxn \
@1u,7 1 3b2ozj 1 m @c,2 3b2oyx @6,2 1d @6,2 c @f,5 3 @9,2 @o,3 @1l,k uryz55 @5k,1 -jng0b @5s,1 2dhcj evu4g 71805 @5h,1 qfdtf @8,1 3q8a7 @ax,1 -41ted @4,1 \
q 9 9hxe4 6nm6nv i -nw9ul589 153420mgw r ckkgpimjj91 ripbyv5sghs 10 29qzzb 7n71bonlwkxs 19 n9d9gy6pxdek8g1vfgoc2cbs5eh 4ngt0c1uqd6mvf41rn7k8up6iwk4w j \
36jioljg4sltn js08fld7u0o0 s wq4skwjkq86coxsp 5vydv9j4u1vfv9c0 11 -cqsyyj2hlj 5archc6f5g33hc0 1a -19fposnd9okqrkwahja8rjqu1wokbhl5n \
28m3zpbxcujs90ali75wrfcj8bz3vte60 t 24bpbkyomo5uvu3ncmz079h prf60hwa5ut35xugoz19418 12 -xckqknq4fq7alycitux61j1 3kt3u2hheta1ftp8bgv69k64 1b \
2wsg5nwiq4rhdy2gavnmt5oo43ws0m4etz455eaes 8pjf0xj5sdvwavo8asgv0rtnq3njyr5f2f1mkdgoz 1k -7mepvj5w0kstdicrzeo0 j8bdx3qtu6l7ah14wteb 13 \
-qqga65s1z7gyoriy3lalef3hb0rloizy5zv4 1p53r8ko6thur8d651jt8oyiya1shw60fes0d 1c fyk6khfodxg61ywrox8f2wue8bc85sz5hsm6f9la051p6kehuek8w \
nt91m7eps0znnpx2x6q8yzrrd86jjppj7x7t8s5he8ilo0c3kuzrt 1l 12x2pn71h15osqium4vj38z1ruph4i62ax34 c87y8wxmyp65g2mtt3ync6wl97k3ku032yeh 23 \
-9t2sjfas6eytxjneciq608bu22cfb1djrytc 0 1d 569m2j1g4k1zzpglcphvs1g6i899n3ei6uxkqpum2xtyami00655tsutdyg8dmkxc \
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
1nsfz6w0c4rg7zywmtqqm10lg2t6c8p1ccxabxsynijsk32nbla0quqy3aoyhdop89vd3robojzl6iy14rae1euf7cxqnv9s5ygzr9fka0banxt2cfx180zvrerk @bh,6 -7yqz 1hl0g -wt5px \
@4,1 -a4el @3b,1 @bh,6 -1jxaab @39,1 -384wp @12,1 9gugv tro8w @bh,4 0 1 @bh,4 1z8s7r @g,1 @bh,1 0 @bh,2 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 \
1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts 2isryh3eb38fr8t @4,1 1izrb9ovcd1r0bx 3j2yaab8l7r1lua m9bsn5 @cn,3 5v 5k @s6,6 5v 0 @c,2 5t b4 1r 2 l9i68b \
@lg,5 cab1x @bh,2 huabgz @sf,5 @bh,6 886ph @aw,2 w210t @f,2 48zll @6,2 ckgpf 0 1 fcxrz 0 1 32kw5 @c8,1 7 1moil @2j,1 4 llmwr @r,2 h7i6b @6,2 @lm,l 5 \
@az,2 3y88o1 0 1 4bghs7 0 1 7 0 1 5 @l,3 @k7,j x @10w,7 @118,2 5 @9,2 f 0 1 d8jvu9 0 1 1nesiv @c,2 j @c,2 7 0 1 2 @11t,6 @3,3 @11w,d p @1u,4 @23,2 @mm,3 \
2r88td @n1,2 3 @2c,3 @l,3 @2f,d hayg6d @4h,1 -xmzd 7fx28 hsj2f @43,1 5b2d7 @4e,1 7gxdt @4a,1 j51of @4u,1 -6n4p9 0 q 9 2gync3 220mvzg i -as2gnpkr i9xngb28 \
r euu5c5zd1rc5 y047cmoxnh8g 10 -t855 4i0k154cxa8 19 8mke9o9toiwlg2hfka633dwlw6lf 1u7qxgw3vmdf3omb2a9xxq62271zb4 j apsiwdydcpusd 1zohu14jw970g s \
39g04l17tjrbrw7xvl iitmopnac7lk94t8g 11 -9zs5im6eiqd 4619lrdc85b5ggds 1a -454b9m5a2n2z7yh0sd1zv5aknuc1tg0dv9 77pbywp2z7vpnqzy2g58gunan5fs3zvv28 t \
7zpa5aoqk8xyvzw39jnupj3 2133oritvdae9mgvbz15yyaw 12 -dnzaui5qah0f9nc47jkm3nx 10jjudrexon74t8fnzikzh5g 1b 1n1glc40a64mqcpeqo89nndn4zmyuyssv34ddn6qr \
3yblm6v6p3mametdnda1y5xa8pm668bj6dlaq86g8 1k -frczzqagbig2dk2lukg 13a5nxx4axww1bejfc3p 13 -4khhz0pfdr1lqrh38vad4sovlfdjlts45rqp \
e6wnv5fo0smvv25nrl433oj99n5udh1gqe9l 1c 5lkm6vc32yo1u2p96ikun1bcjf58h7s6na9b4ms5s2xzgbwect1y8 97msz59g9tz5p3izsxduravzomx5hurczspg3gdr56u9cnyqf7ftv 1l \
c3w0aed2sz9mzsorx3na99ewsnyezk7hvcw 4qavydt809jmmcpvx71d186f37py4hohksr7 23 -ar581ecxadsyma3op766br9mev20pemiycxs @9,1 1d \
gph2wlg0z63jje031hbau33zq9ajxsuaglyuursyr9i49u18kgxye56qprh9n6a6i 4325060rusnla0g1dxvpc3o0xwsggpy0els4tkfd7dpa0ph4dkc4v3pikk7tk2gygb 1m \
-1uorjw4j4lzhocd906ma0xxe1a1l71q353aj9u55uru37nbg3 8e2pp1adou4nbw1cgfhyc2oarscsxpacfi9ki773vumu6uuzw 24 -igqytkc60qcp3epzfvfflcucnq0e0clehemognzqqnstcota \
23iof9blf7j5tz0c43vhl0o2oy378fbl3vke4jsryynpjppqz 1n chp6cft75qi6713rin8jo0cg1pyfboy5mmg0b1tn2h5hede7s1vc6phjt03wbwijcy2hvhbfoq524fy5tlo1eyzd18d4d4gjr4 \
10y75iptqed12xnbz1mk030iyvt7f3ueoki3107828taq423llm74f6wozlfatwxcf1hjz7iz3pzym2ltftwyjcgoezw37c26px 1w \
-pbihn41le8dupyff6r4nu2xr40faztai4dzgw93d8qdiw9ashc3ny1hmk79jxn1mgtuobqt40zob7ywjvmzham12nixuj7bnr4 0 25 \
-xp4yh0k8v6hupvcl2gm5rc92lw1e99drfsjw8sprmvvmple3xf2reeor8d6c7x44wjcxtes9ei6sfn98ki0u4ez5heoq5ts \
cbedu8lwssccz7rzojio106bmlqh1a4w6u10c2eoqxrkpcp777edh2awbv53lyz450hunqibp8nzjcv9t9yzig5k4zyp2g0q8n 1x \
-28ekcdx2ps75zhgujc8kjwf8ve9hsswwxg7rupw7qfrywd7bjfftwerkyaos6p2tboertprab0boblikjg17hca9ffznw6xm8nclgm27gao \
2h69uovbp4gsa4onw2livdhoxk5ha9eqvjydqrvvno4vgxxyvm0fzkc3yeegba4kkz1q4hsgqnldntzy29xt5tj7zpize82ievmel8fgiet 26 \
2imr50drdxjhmlx409wspxgs5huwdizzpncwp4mu1hivbhut0htizcdwjwg4srmubdyq4owyn782wg2i3e81r45kj18j42ik18cu4b14qq0 0 27 \
-25ha9hzbu4qtxlxqtks3t5evck10b3hn1cvcfl9hyg4gl84a5ncir0901mwck6le1aozb50r77c65rp3ngtkkluhme6d37fj4ipxfqdzwdvypa4zdc \
3jpjli2nmtu2xfpf6otmg1nezaiddbi973p6f16pp62spf68ym1m6tndrfadvti2u2ada5vtcj1paf9m6tv78gczixi9apaz56bevjzjv2qcrfl44n ii5pzv @2l,1 82b0885u6fn dlna51vknshs \
@18,1 84pg8a2m7tuqyq41j7y8 @y,1 4rdpt574apqeqqlthqm4s18jzke64w8xprkzk @r,1 pe10qohkx545c4vtsnv7np0womz4g7mhs2jkb2x1yqhtokoao \
32ulgk5h77338sxzx4vo091kwnfm9bj81pi930lo6qfw6c6assuld9kq2ys9whqs194gnxmkxb5zvu7tgbhqvm1e18zo9m06k5r \
1dz4cl6onhm7ikhpbddugmpmi6k8vcg334rupdjjf8t8kh0rnchzffr1ghvl2foeuoe7p36v2ineyhlyf5x5efay5gvh7crra58g @j,1 \
kslxpe3vf9ym4guy4kzwcuvw04i4rhi81e2gec9lpog00bjoa2nizkwedwyrxyi4jd18n7qjp6lrgu3829pm0hn7ev80kn4nuqoc38w44fb8qo @f,1 \
9er2s12rsymsjrq5tuh6l8rh519nz176wjko4xvnftzc91um4anq5s4zgz5y2euospvqwswjnuydw4w982ywe48wjwhi9sk0zczrkmwgrb3fuk0dxtb7y8 \
bsd86e27fwm8coq07fcddprta79mutgeder8gt1nrwmsfjyscegdp52blibv4bfc5wuqqkytrnjexv2ufwo6tsd0g58y00clath041lnv78f8r57kl4kezax5 \
qy9zimgbxilgt5wezsuagk507re32ku7tjs5ah95yti77kwtgx78bbd6902vcolom6a4nobtosx6im8sc26h5rgi2rb5zbju8mn93yj09hrlezjuop7ovqzqv1hxc @vf,4 -5kuhz 5yc1s -fsik1 \
@35,1 3pah7 @31,1 3o7pf 0 5v 5k 0 1 -eha4dn @8,1 -1djue7 0 1fi389 0 1c5eod @3h,1 @vl,4 0 1 @a9,2 @ad,2 @ab,e 4ri2msnvb605wkt 3ugxv59749uqtj4 @ab,4 5v \
@lk,3 @ls,4 1b 2s @al,4 5b b4 1c 2 28bqlt @9w,5 hp843 @ab,2 376zpv 0 @9,3 @vr,4 2nh9b @i,2 wg97d @a8,2 2y5m5 @a8,2 g1egr @6,2 1b0ul 117lb4 1 ag6v3 @vr,2 \
4ygxb @6,2 7xjvl @60,1 @a5,c 9 @6w,7 @7h,2 89oqft @78,2 t @9,3 @7n,2 @7h,8 18 @10,7 @82,2 d @f,2 3e6yn5 @6,2 6cskz5 @6,2 d @16,5 @8e,b r 1 gjdgxp @9,4 5 \
0 1 7amiuv 0 1 98qy2d 0 1 6 0 @jp,9 5x5qr3 @32,1 -9e0l3 @j9,1 -980at @30,1 ddg0j @3n,1 l2kwn @3g,1 3ru1f @4,1 -2h6q5 @c,1 k 9 -1a41i1 e1n0b2 i -511khra1 \
8o4fatog r 2z5ogyk6noan 6gachahjt9fk",
  "j 97y88jsz 4up57upcw s -qdn2bap71hdf i22grmeen6ubk t 15w4jylpvfdj006cgtaoz 1rdsdy40k61gjymqpnvc0 12 -4dsun2g47qwuv20w 16l0esmi8p3vjamrr 1k \
-6r0tj5ikpostqh34 0 13 -ky7b0y2rxeuu0likkjuuvqbg3cl5c5j4 113jlqmln1db5lryk6adnxsh3f3mtebrzd 1l apiipy5l6v92e7ga68vhnhap7ycuu4sn4 0 23 \
-cwpbgaeijp8ctav2iufi2k1y5vjiboqo0 0 1d -axkjze2kb78kf7vi8t7usk91a5r6zi0nvee47w 19y2jx3mmdf8pn2cxjexs2qwpjzboknaghfdol7 1m \
-madw3qdkrv24steqfb9c94z7620qzhrpuo35s 96tb6mbq2oncbt9sb2zk0js53zv4wxghp32qin 24 -30bvmo10v4qqxkqlgu77q2kiak8ow9m98zxfk 0 1n \
-wu9uhp4sjbt872pcsz51ctjdbhqsqg8l3xzlmncnb4 1f4zhdzy0z8pwv8qkft9yb1uatcm63c53iay7yzzi6aj 1w -kgxjjuysmtmfb6ypnxql0c660bwu1360a3ugebvml09 0 25 \
-kh11fhl8docky4utlekqz71e1jz2bbloy7aezh1za7m 0 1x -419ray7znguogyihawinslyocd6kzmp0uxdz9wijtdouu4bd5gasco \
4hr4gauvnyyw318lva8kczjk72vyjmwlaws1bzgjat80medlhh0yy5 26 nzt0flhxvxhokr0ffgpvby18fcgkplnp3qglxf32bnv4i2yvgvjeo \
n3vhr9jya4zfv189m181usibap4xnudbueah52d1jlpswwss7kpkb 27 -7l1fpr2y18dsdg6iqxn6d0b0vark1p9pkvwykfh6erkhmsa2x1t6tx06srye0 \
d0olvpuq59i9nk2plk6prkliz7ijrouzv5vabv0564eojwovnfd1kxhbo2aah 70ti5j @1r,1 13b22o0b @1j,1 @18,1 3fumqluiwsadvzw1s @14,1 \
8997jod626latfs8482w2r2wryyr5nsao0 @u,1 3ephqycpke00y5flyj88r4q0hdykig4iyk01la8 @q,1 l3vb4edm5e29kerk44ui4rcskhtbl98i1m1ioyws4nwg @j,1 \
asiy1p9rp88wvq1t01adi4toc4iwtkcn6usrz92vjsvlc1o35wr356o @f,1 y4xd3b9p0ahenv7vf7fhnr55cdpfhcgb0a5x002iwm1r495q0qpxmv2ln21te8glc \
17n8omp58nf62mdxsrdet8fu9kso0fdivmbyywvb06zy4maoowlbgws6iyjh9e9d0pp8v 2qwu5w3o1sam9oz39d0uoe6tc2til4x7wtvr1hpgdihwclcfnppmulw9my3wmjbhhnntuwkjk @iv,4 \
-7ru0x 7fx28 2bqc8h @2j,1 -17qjzn 0 nguc1 @iv,5 -g7qck5 @a,1 epn27 @31,1 2b2d 3pyj4 7r26hd @1b1,5 gzpbp @6,1 @iv,4 u3nn5 @o,1 -215xrj @i,1 -764a5z @1k,1 \
-6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 7za4pa3khdujomse3 @4,1 2wtc3xf2nakudswof \
@7,1 nz491z @iv,5 @8k,4 5t @14b,5 1h 2s 1g 2 agqvrt @uc,5 mc3zt @1ou,2 dp6c4j @8k,4 6 @19y,3 @f,3 3efqp @8n,2 14n2ht @9,2 99jdt 0 1 oyee5 0 1 1mw4r @8h,2 \
q6add @c,1 7 204nz @ip,2 18hq5r @16,2 18htwh @uc,d 6 @78,4 @7e,3 @u9,2 44ud87 @7n,2 @iy,3 @im,b 15 @gj,7 @o,2 @1ox,3 89oqfj 0 1 e @13t,6 @jj,g t @9,6 5 0 \
1 7gkuj @o,2 5dhfqp @w0,6 @x,a ai0cb 5yc1s -1xxoul @3d,1 3ltb8h 0 1lt0g9 0 cztp1 @3d,1 1tt2l @92,1 -3q4ut @s9,3 @c,1 1ra0t04 i -nl4t7z41 1326pwigw r \
cqrps54vef7z t2ibph2kpfr4 10 8sn 302ifjek1s 19 1cf15daki21oif68frxf24xn33ktklf 6qtpjvsrp79uoxzjkuoyoitt0bb8wu0w j 43rvini6qbpwkh xbmrgf8y4nhsw s \
ld2t3r5t62duebnbd 4yk2ju44kr4lwc9a8 11 -uzyagtpiuav 2ha19x22adkay64n4 1a -7gds0x6sb56qme7284do86hsn1pw7ejy1s4v fxnxlcuenbudfm49dobqz41bvh4ac8x7zny8 t \
6zdfhorwwjqtn9pq5hqu10nv 2ffpdjvtmmgoy4aegs6isc3q8 12 -4f5bx7eql3svawoeycisic0t hhjh3z5xboxsf9a3cu3r9mcg 1b 3ip1pe6vnz2jmmkicvyj30fwsdrivxnb77ejmme0sxjj \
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
3u6uh0hm99wjucly92haersnb0qeuwm23mzro4bvbx5d44pu54mgbfptg14ob7a9sgq2tno2e8e8hq4lkqv47z7jnx1n7lwmx93o8a1i214iqrg7s9cru3l6vnqw0zjrpc @9e,6 -epn27 @8k,1 \
-6yhwz @31,1 -6ud0x @13q,5 @9e,2 -2bqc8h 0 -s28f tro8w 18l413 @7f,1 @s9,a 20763p @i,1 @9e,4 -gnah56n30x oiv82j94b5 i0b4xiudj4 0 2lz9e81t5y7r9yl7 \
2te93rii4f2z7728 7txs6o5fhun9tvrl e2z9itkim3evzzb4 1gp3zqqg05v55nqb 14k3n3t01rmsha0w 489g3j9lafw1el53 afx1kw78nsv13ucs b5cnyx @13q,5 @s9,4 5t b4 @i8,4 1h \
2s 2m 1 @8z,3 13o4mn @138,2 @92,3 33xuh @19,1 2 3is26t @1xt,4 @sc,7 c9s9 @1dm,2 gl7zh @8z,2 93ltl @u,2 2ocxn @14e,2 36p2x 0 1 vuypv @9h,2 b3sd7 0 4 \
1a91h9 @i,2 98vn3 @i7,d 5 @gg,6 3 @7q,5 f 0 1 2s 0 1 gjdgrk 0 1 1c @c,5 8 @l,5 @r,3 @1te,6 @12e,n @3,9 m @ct,4 @9,3 @2r,2 3 @9,3 @3u,2 b @6,2 9 @3u,2 \
k61mr @4c,2 5c0k6b @9,2 1b @o,3 @d5,2 9 @9,2 3 @e8,3 @l,2 @x,4 @9,3 @1l,6 @1i,6 @3,p f @152,3 3 0 @14n,4 4wui8v 0 1 bmiyn0 0 1 l @49,5 4 @46,y yx9s7f \
@2h,1 -217q0f 0 1tqkl5 @2u,1 rmljx 0 f8s35 0 2ef39 @7u,1 -6gzgb @cw,3 @c,1 11hrv5x i -40so3fn 6nyjxuo r kz1ufjlcqk7 1dltndl9f85c 10 -bqed 1xrbbhzivjc 19 \
4rtkqsmccgfjvm6fj090h6dxh2jscaz qn6xatidzbsc2j9pajojtcdvz5df083k j 1qasxr7a9qytz eux0ur484u9s s 1j585w2c6zfex3eft b23f299pjymu1e68 11 -l4cjod14bz \
fjtk21sa272uzpk 1a -2ep92psn6ta1e73lzqjf88emu6cjwmyqgex5r 539yhgh2ezqw2ivb74sfbr0m4m10sanq7qark t 8mhw5q5va3n0myb8tck4p 2a0pv7mczws8dbrwxn5bt4 12 \
-2lnecdo1e2h4jfvdrwn8cw 74b8u1bdm7y85naqf4u5eh 1b vktx9op271gqi8oqgx48qqisgp6nh92kgt47w49z4bt 21f8xqiw4uxzkcojlkfjdsdrzy0z47c2sze5k26prvog 1k \
-c680iyfahypid8vpq8 um3gs9rw04wb7ct3p5 13 -4rgqh7qbx8n3ntfq5l7gy84asspfx32ps ewqtgouzt8c099t80cqvstjk3202qnqmt 1c \
ezot3sov5howa0e4zea2d3q8np51271vkcdvyepmre4bk3qigkhisg o0vpubrieynja5kxepvr8iz5ga9v7ywofz0i8yapk9yupykuszt71d 1l 11e6h0l7nrlxry30g6v5x36qzqdzbskxs @6,1 \
23 -betw8b1n6g6ayh5r6pobhc8dqqakn99mo 0 1d hh23f5apjh8poqgk6zoz6mmi53rmtjyyhy78j5uipqnlf7g32qei3ow2cncvosu1pf1 \
41s9mb0h9ypwbqu3bmgfq5mww8d341ftar8bbclto5opq9ky1bq70ujhgskmfrpuh2dc 1m -1jhe6q02n7x2zem6pq68bo2vifrnhpbfp6ynr7vumj4dcg \
72gio2uf6h7vyiht3pq2bdlevilv181epjuhmpa4zmoy5l 24 -kkm9nmqsv9y2jkx4xtp2tgck7s7hxh1m09g3c9znqmqww 2cti80y525qmni5xp8korsj4yi7aceogwim5vkfdnvkbdv 1n \
9p077d8jkozp15l9j12b3cots06y8idy75h0s8gwrlceq1cghrm6ow089vpq04heaf0hok9bp4t6kb0849c8jiweh8z46qutuxq0w \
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
cr4bduq1ev97swarlfo61jbbztdsc3wqffdyt4eu2w9wx63zex4vx3ybueqg30ibie1nhcjqpgz568fvb3ltsdmaapejrtryaxbk2xwmid3ary2y5zun275ctj552ry8 @uu,4 -feszll @2v,1 \
-2x0a0n 0 60hp 0 -fwyx @uu,5 -76lqkn @3f,1 -113env 0 1fzbc3 @g,1 10ncj9 @14,1 @uu,a @cw,e dt66c0wbw74k59gz b9l0f220hobwss8w @cw,4 @uu,6 @4,2 @1ql,4 @1u,2 \
2p 5k 3o 0 @2ay,3 2xuoxz @82,2 2t @29p,3 0 1 hdgfr @v0,2 24e69r @c,4 6 1a3ih 0 @cz,4 zozf @cq,2 1lq71 @9b,2 66trt @8h,2 21myn @1wq,2 2tf1f 0 1 mjc9z @9,1 \
b k86xz @u,2 14gzhb @1wz,4 1 1 0 2 @d2,d @27a,6 @27p,2 @25m,4 @28j,5 l 0 1 gjdgo5 @l,2 1b @i,2 e 0 @14b,4 4 @u,3 @28v,1m @3,9 7 1 gjdgxv 7 @f,9 @b2,6 \
@gb,6 7 0 @xo,4 r 0 1 2d 0 1 13x 0 1 pvvz8 pvw1h 1 40 @16,1 1 19 0 1 m 0 @3l,4 9 @x,5 5 @3r,5 @cq,6 @ct,9 @h5,z 4 1 gjdgxw @9,5 89oqgy 1 3 @9,2 5 @2x,5 \
@2i,3 1osv22 44ud8h 1 2g1i50 0 1 1p @i,3 @9,2 b @6,2 @2o,6 1 @c,2 @10,3 @16,3 @1r,a @1o,6 @3,11 fqodin @9k,1 -26acjj 0 -2ar6cf 0 1fsrl9 0 gxkq3 0 1d0wf \
@a9,1 -2z353 @9z,1 m 9 @c,1 zz6al2 i -6mkrdw5r b3qtxly8 r xsdv9q1dya1 22dh7g8b7jwg 10 532mw2pzl giztnluhof7k j 8x0jokjfgjlx 3atjocllmz4 s ben6jvzwwygdwd1 \
4f6604eb1ubosg 11 -gn8ij1yzt9woyh0n eqkk0enou52ymtc t 30ob7nbiu6vwfdcbhb5o9 5witebcgujld9tkqoilun 12 dvsnr4mp4edqeq46vms99 1hz2bmvqkbtzxx84hnkz7k 1k \
-6py5bi77skteqha8 q3x10uq3osu19zzp 13 3mh7xw4t2jg3roguyy0d12kqlkdtjqu7nz dddxbfyiq2u1xgkdgj7k7jdvcds9iopu0g 1l 6v36hewrbz3f6au6dlb6aggodfkdhr0g0 \
u34byqwo4odmca9ua780gym7iv0lf1m4j 23 -bx71713dztghomfce48r5rifyryb8th4w 0 1d -64amyo5qo2zrki29n8su7i3djvfs69iwgevnsm7ncqavi80 \
33maa1h4o0gwgoe8wbdql9uj387ske3wyslb01qxytpwbr5 1m 2ciu6stfgr0z3flm3gmz6gqdt9i4lfvzebr0u66suis6yo0 0 24 4rjw00p66vct2nnrkkq6hiy1t1t7eejnhc89be959dboglc 0 \
1n 5tifnodj9jcqkcyfq0xicivvg7feyqemalsgk5ijx8q2cyeig00 i24wm8a4wqxhloi5dfsv484ffhyb2jwli8p4avogi4fuxo94jz1 1w \
-comrq05dhbyfvu8kw0o1f9q0ioc50u256tr74f5k1voje2kye4e 0 25 -23ao6dm71i0ttun7w6hqjzclcdcg8toup2x5ef5otvetvrd0i1x \
1049t8gk9thuz7d0aqvlq8g8uuzwm53t70he8lrcx08vpvci93y2 1x -3stkj1fs4wwepwwa7cqwi5ih3ngtda5ujgv3xzs02pl12vg14exbbvny1g7sl \
4cvrexjw5hi5gatgbjgvv3pcd74ttfhxv5azo6tlr06g27ohw3bjo09e7lur8 26 f1xn7dt7jbndhlq8touo4y3ilvu3j4xrcfw541vwo2ht7t5myt4badizq30 \
ek0orlvxjfsc9wslur6aogtq39csc78c624slezshgk1ou3vxc7e3qh9zfh 27 -2bl37puxwenhvrrvhhwptda5wbyw86tmx9hl0obhyxngxhgwqm1nqz64i3cyvf0iji0w \
435gbp9bx0e7kjv7fo8c0tb2pogkutjpnvymyba8uig6hlvhioxczod43df0399763lv hzl5aj @29,1 w2xr3eh03 x1znb7ozcuf4 52rf75z2ptlu8xzxv o9d8sismii5671bls @11,1 \
6x69jjr6odacbxm916q6mdh4yarrifvqps @x,1 a7g9mkanfu252as63kjta0rlc70p8i7ylwjdcv6zdhoytedc @q,1 cthrv2pgsl374hvne8xy0gxf0uiv3pp144l1ovn5mm8c1p03y268 \
137xuqdz1ddjd2pd2vv7yrxc3as7gcvhgsbqx1pefr1m0jx4h0tvx02cjwgot h5ffrn4uwhyv14k8qpxya1o1xoyij315zeig2ya0ils9musto7z7tprccuqx6o \
c9gcz3rzr16mpnlmb0p02fx851dqkgn4znvwuxuqjjcjgtmgk2s2z13ca4909rrliatl x3x1ll2ymu2hqpme9a8cty792a5wa91p4knzpjp39vqzx4tpx2qdxvqip5v73nknssmeqm0w \
2rzvlelenv99e2922kd3eokf8vdqox0f4oum0bhz1k91qvnxdwazn8o67rl08bkw9w2u8rjxn4d \
67lihnvawrpgtn8mtbzkse6qtwovh4ofchexlqk5nviak0kz1i7dw86chcr2znl6ou3ndnwmys83if4 @sm,4 -gfmc6v @m,1 1gqkc9 0 -cvywr @2n,1 4l4evr @sm,5 -feszlj @6,1 2bqc8j \
0 lsyul 0 uc96t @1wc,3 @fk,2 1ehb21 @120,3 @fy,2 1y925p @q,1 -fgv27d @8,1 -dmnm15 @1wc,9 47dlbsalnaun32xaz 2wudxr87jq0zv3aww @1wc,2 2ggk9n @u,1 @fg,4 \
@fq,4 @1wc,4 @126,4 1c 2 aamji7 @120,5 24t31 @sj,2 cteab @s7,2 @sj,3 1j2h9 @sy,5 d0bfz @ew,2 7u74x @p4,2 1rfbh 0 1 5t095 @fb,2 1rg2n @ov,2 5n13h @c,1 7 \
4aupp @i,1 4 2j0nhp 0 1 2j0cfz @26h,f @o1,2 4 0 1 8xaqly 0 1 7m2qbb @f,3 @1sr,2 2 @1ti,5 1 0 16 @1lj,a 0 @1iy,4 j @f,2 7 @f,5 @110,b u @1o,6 dgpkpd 0 1 \
32nw7v 0 @1ak,c 7wo61b @35,1 -jqzwl 0 2vypgn @30,1 b80od @35,1 9up0f @47,1 2b6ld @4,1 -ps51 @45,1 q 9 @c,1 1wben9u i -n7c70n9z 1665hh6io r 5o2mm1u4ys5 \
baqo8ohndhc 10 sb7ybppir itwgegteygw 19 c446wj5hucjs1dyjdacc6gavavhb 48sdrivyinbgtfje7mxozclymp68lc j 3oqqewcmsq5lmp mzlrl3nj2skf4 s z33r19ccnk2hiv1t \
65qapqiwm45z66ww 11 -mkpipcwroxvgs6r ps69ounvvglo5ts 1a -r1q8fvvinynk0m36fpt3zw60asw4kit4u1 2bah3ig05uw5axt8zz6oihjgmy0n5b99k3k t fw1pdzv6dm32qssqldgess \
2npe5brx4fsx5uwn7mtwyix 12 asy203uduyysw9pbk0dq5j5 zg2kn109n6pm6439hsevgc8 1b sem8j7p1ux6f2kcyo665f7e3fvy2kyjdhsrvbm00j \
3zsx1dmftm94jeohlqnvsvs3olnqer7of5uqzv8n8o 1k -55ecav5lcqv9227o3v28 d8ahavmf8sa5rhh0rmhj 13 9itmwvozb1tggl021424pqx05dnkj75scjr \
gr3uddn2zqgz0cemjwfe931aogv81gr8stm 1c sipz961mwhzln1fdfxv1rye95erisgwm4c211v8h5tjukvg4fvs 39fzq6sseec7soc9qy6lisi4mtwspfvsk7x85jqjlaurrybz98o1 1l \
72bl6q9enwmx62ood0lwnvjtnt8g959yio 1ob6mxriaruhwfn296uc83wj2g34ejobohd 23 -10ty35i4zjg45d4ii318iffdv3tnluxfr40 0 1d \
-2o1x3icbtb1z7q6d67zt8og09egwhtli59iarjrjvmzxu6ommgap2q790t9lwx1r 3m745tkxac0p1cbuu9mzll8fm5dp8b5av1k6s3nvpudl36r1pc2dnnh53ii2ehrd 1m \
ju2l0zjlrzjlwgvfena5utrbbgkop1nsftjp00tmx1dko 2oa0lq91y2bkc7b1ie115f4qp5ox3qtkn0j518xydgorc1 24 1adsjt45eu4ukus4ecrlmvuzm7piofuhodw7iimigr6go0 0 1n \
6jw963i2q91b91fjebxwheiq8uwf8o34k1evykocccw369o6pfld3yeposywrjrdofvl9pjgnzmiixn6nmlhmbc4ilgbz56o \
h9zmc0uw5h2axia5zxurda8ubype9g74oc2ik4pj318w7lxvqo7pyy67nsds3nkqtke5au5kcnto8tm08y5mjjaytnl1o6sd 1w \
-cfc0fhe3fu0esa7zgawuak66r4epilg2tjxo5zperbqj1yezey4aty7zxfbu8ingn2twb7msgekfqvzrnehx576i6k8yf37k 0 25 \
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
7p3shrt31r6ohladdjkrxj8u80y2fvhcsmdi3vyjp3vjk4zx8yy39306318fx5pinznbai0kp5g9fdmbptlacugo1kk3vgxcu1voqco1g4snxw4c0onghczcw @92,6 -2bqc8j 0 -37zr9 @6d,1 \
jdlbh @s,1 @92,6 -1gqkc9 0 -slhl @a,1 1msiwf @11o,3 @8y,2 ojbx @6,1 @92,4 2kqyl1 @i,1 @92,1 0 @92,2 @1jm,8 bpplckiznlh6hp 8nk472tp0m66cg @1jm,2 n2d3zp \
@a8,3 @2m9,4 @1tx,4 @8,4 5t b4 r 2 wgtz7 @8n,5 596b 0 2 5bcnin @2zk,5 1nt2n @f,5 e870t @92,2 3exhj @op,2 8hbhj @6,2 4o0a9 @98,2 favor @9z,2 7nfg7 @r,1 7 \
11fhz 0 4 951ux @i,2 kkyz 3pyj4 @92,c a 32z1wn @22w,2 dgef14 0 1c 2 0 @81,2",
  "@238,2 @24b,2 11 dpo8ra 0 1 2tp86h 0 wckreh @1h,1 -jsmd7 @1a,1 1jph1b @1f,1 1gyeq1 @6,1 kf41h 0 ay83n 0 -7bb5d 0 q 9 @c,1 yvz9zn i -25qivwkd 4b24see8 \
r 4fc8m1ucslft 80ht0edtvbwg 10 -mc9gwq253 1lp5svod69kw 19 1foxzi7bory7yev4fv1hnjgv4565 ji8mat7emomyry70nxl1tafozs6gw j 6ic68fz9nfjo3 16brfdupbudwg s \
d5wnmkk5pkyeq4arx 26r0ybquapm268e0w 11 -3r1pgpskoktffv9z 3xr1pscbc2wib7wg 1a -1n1mwoattzb1yymqyqcjjt75wl2f87011v 5bovrp1q0k1np4nzywl00dy2oqdfmvq5ds t \
cdl2zsgq249uj0sixrj47j 1gvro3qntnvyiey8odjysjq 12 1ops64qywqab4ielymu9z7d 4p8254rpu4fv8j1kkekoxr4 1b 2yrln4uqtd4aufl7mdszyixzu3lw5kjm8bykpkup \
eaw8o0gknt95tkxmgetiybp67mbgi7vtpex7nola 1k -18lxon8z81en5xdtrls 35oxf0mr3f63i5xnof7 13 6do5zcrly5bih1vuhqdcv0aw17i680oafuz \
bqulnqxix6y7gxg58c146jclwxgvwvm8g84 1c 10pto8n7qoj2by4zav6ce6i5bmicyu9h2ua3uwqk72k4tg4vll2o 5putlh84uipphgdjglkmr9dnez4mt6k42j6oe90ldmpi3x5xpsop 1l \
bzh5na4x7iaevmpr325piwr1in4c61qq68 2xpnexqdqaqjv8d1b30a1mu5h8d7z7wk421 23 -1kv0thx0lwjadekp82x0p3wwxe0sz1o5dkw 0 1d \
-7fklwc4a9hy63c7smen7cmgzofnbtv44bwbuppklnma60049z0eb9liycdmbiu5r4g 99h0xmrt5wx72pt3pv2is38rbn2cg42esfa9qht2qdtm9ov4h375usxzygylnam717 1m \
1fgowtai8gxg010puhd6hqs5aykye367bbmwfotvxkpgfolc 6ulg3jymws1s69mr739i17xkcwqvmiubdl7ze5vjlcsuer5v 24 3pzb6sdbt28ji8o6oeppl638te5h1f6gxumo7er7rp2hoqv4 0 \
1n 441hofm3p9b9xuwn1f0nsdthgpfqgim1lkfni6n3te961qkcgpuxxr0d0ynhmjdx16vd93r021guyjvfqhxq815hyp2p0d6osg \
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
31fe8wvlie19lk8hbx14id5tcgi7jqaussnx14lu6qthee6rffrqvat96oxblmclr1ix4ceusyllxx3ynioccdxu7z0didd4w03x78ifmwam94sdbh2bm9oukqo0 @6z,4 @1qx,4 -8cabr @37,1 \
2rbehz @s,1 @wf,4 @1qx,4 60xq3 @e,1 3aece9 @e,1 @75,2 @7d,2 @7b,2 @79,2 @8,2 @7b,e 2j69d4n3zm6ff5b @218,3 @7b,2 @79,6 @4,2 @1qx,4 @2mu,4 3c 0 @w3,3 1wayr \
2z60w @w3,7 lu3h 9awbs 2 61zkyx @6z,2 2t 0 6 3 0 @7h,4 8jmf @36v,2 7u9vl @7w,2 2xbbf @7b,2 33oyz @7h,2 lqdyt @o,2 lqdxd 0 b ftltd @9,2 273yff @14z,7 \
@w3,e @l,7 @rf,4 @172,6 l @1i,2 aaoqzr @6,2 s3385 @xo,2 1l @6,2 h 0 @sl,4 @o,3 @172,1b @3,3 c 1 gjdgxt 8 @i,c @vo,6 4 @hs,5 c @9,3 2d1x9z 1 40 @x,1 1 \
316u5t 0 1 di6mja 0 1 g @f,5 g @f,2 a 0 1 1 @9,2 5 @9,2 @vi,i @33,w @5o,b @1cq,5 @1c2,3 3 @53,2 j @53,2 tro8f @f2,2 4j @f,2 r 0 1 3 @c,2 7 @1de,5 @u,4 \
@13,5 @5l,12 cfotgd @z,1 -24825l 0 -flh3v @1i,1 1f9x3n @6,1 tkkz tro8w o08v @jc,1 -1hxwt @1w,1 m 9 -25zdjb t9lp2c i -49y5pkj 6i4tkio r 2nrui1ta70xv \
6q0bwwwu3zeo 10 -4zt8x 28o3yyyy1bsw j 2erql5mj 10c8n3th4 s -jaou0rvd5j6p 11k8rs8ikd6u4g 11 -gyuc0sfckelr 0 t 3j4wtu1u2mlg7lwt0zk9 5518zrd79w05xpu06vwg 12 \
-f8j98qukvon8zasehyh 0 1k -3in1m6cciriutc mdk6jp4nrj24zn 13 nd2cszfdd0pjsuslem7qse1e8lcb7z 2bmsw453n03nnlzugbb03aftfzwzxp3l 1l \
7jdqeiba9bsxbbwv5rl2paekgvwu800 rvlmpdp7o17vvby5fro13h9tbyzz8d7 23 -9p5wxfgvcliambfksc57s45hzruzocg 0 1d -1nng81eawjo3ihjsjn2zxidia8an6awlflkcd50rjb640 \
65dghjqo0e1mc6fkqk2atena1wnu55f9eeblqwohixv11 1m -h9z4f1l6hd25hyc6p50li7hezx3dt9pymwi4pe47gvp0 0 24 1cntzr6lkx330r9vyz66jb2dvgsxgms4rbp6dbyfet6u 0 1n \
-879nml95prpd5aq6rr3v9pbtdbgu3ax32kl81hxq6ajf6yu0 bqp50z5r394ger84rm1l8ccqhrupw9aobjop7jl3yp5oryarp 1w -j2u1v17zil62lmmj8oapnk7txt3uj8suach2bciudze68zsxz \
1aysk3wn0d0htn0wj2g6cxdexz3evl16pa6qsu6cfusmr3t72s 25 -jaakda9oxdszk37dm36ur7lhu5sq1veqaq7ejqncxr5dj214x 0 1x \
-8anal8uuxsf1opcfdl4jjw9nboxqvh95s4bpm77mq0m1l6jpaltdwjnd3pc 9e0wjrfjg56i8kpj3ji9qq4s1dikrmx8rptg1fqwhhm1bgsyjdwbfymeu4j 26 \
1e037xcdb5mxkomd7imepjdgjfnlos8qwwoqjbipgkfcbxg5gbkun0ani80 1caexohnclb7qxtd0i7r3tg4072njdk6e8tx5cj9s7npwhtunc9rckdhjqd 27 \
-l1wkho0jp291b15qiy1uzdajx6dv38fzen0cet12zy2ymlustbp6j8qmo1avcenbt 10xic2p1vqf3jf532jekx70ekesj8vbsknt2rjru57qjm7r1oqv9zv07o4l0oikuzp 7bef9l @3e,1 \
4jj2vz6n qw1bnnncfxmo @15,1 1urzle7507g5jwg @14,1 hcswunm7kpzfk8j819kgs36m6qvaf2f4 @x,1 2vwkdq8sw37gnnwtnfsn2acu3w4cmo3jzp8h1kv345cq2o @q,1 \
5320h4tm2335041w8l325eesgzmwalnokltcbpbbkwnogmfh4w @j,1 mav68jic3fr5pnbmtszktjv8h06c771n9e0p5x321av5h9iy502ko1pjfev4 \
32sj0835n79am9f97m7qrl17p8dlqlzdpzf8anbifn7mun9528ltzl0n0dr21jqkz3 85i4n6wpwo913sy57rdxt6hkycxmih6ips6gq0svm961i6att32v4m2vi5qhulh5fadm9s \
4zmvsvvg1igez4e5yk2wav58ol91slwio05554xfb6g499vy66y0d6ygga6wiwu2nfs1cl8b b81f8s3wzk1274l4dp7nybru21q6zlkoz4amcfvh4mw2e7dbmtgt265ss3y0vg3gvpzqal4jotts \
@m1,4 -432ypd @2j,1 26yks3 @2r,1 -10z0b tro8w 50r3o9 @v3,5 -7n8gfd @y,1 dx35n @an,1 f9jbz @4,1 4fpnkz 0 @m1,4 typvt @ew,3 @es,2 4cojpn @o,1 -3ufvut @w,1 \
-ditkyd @4,1 @1x3,8 epud5839shdue2o3 a1337jmqaativ0xs @1x3,2 p0srjz @m1,5 @eq,4 @1x3,4 @a,2 1h 2s 2z 2 1blv35 @u6,2 @d8,2 3 @5w,3 hzg8p 0 2 1pthj7 @2ri,5 \
6bt5v @1np,5 6e1ff @6k,2 a7539 @9,2 9dh49 @o,2 32ys1 @d2,2 7694x @9,2 sp0hj @1np,2 1r1zt @6,1 4 19dth3 @l,2 mow5b @6,2 @3lo,d @3gu,8 9 0 1 13 0 1 gjdgr1 \
0 1 1s @f,2 b 0 1 9 @i,2 5 0 @2ev,4 @3gu,15 @3,3 m @2s9,6 @e2,6 @2rl,4 0 1 d @i,2 y 0 1 5tqvh 7clzj 1 3ffzyh @9,2 28 0 1 n 0 1 4 @o,2 7 @c,2 @19e,6 \
@2sl,9 @dt,15 @3,6 9 @1ss,3 @2v3,6 c 0 1 29 0 1 gjdgsn 0 1 10 0 @1fk,7 @1sp,6 @2c,15 foskjv @7n,1 -2jrn lfls 229rrz @4,1 2n51 qsi8 4wp9j @7s,1 2x46v 0 \
-2qk5j @8,1 q 9 @c,1 xwcs1w i -2zaszdop 58bqzuhs r r5rrchbyb6p 1k28s8szpdkw 10 ogr3878dv hip8tr25ohs 19 6nou1ddrlllqh0ntf4yxmtiy9wzq9l \
1e15lmo3l0lmoztnnugmffteiaw4jegw j aezd9sxtx9luf 28r8n66djai7s s 33u1mz1p9uu3jn7k3 o1g4eqrl7ie4ooow 11 -cz7f9p86ieqtm7nx u1t5ifghidznuuv4 1a \
-10ubq2hul8p911umd2d0slcwis0vtqnc3hep 32c4i43gs7diw57rc91i7tpvppsit9agmjnk t ao14g3dtvhqyly03baukt 84q559lcjoolzxcji7dbls 12 18sebgo3fyfsdip8i2p9k8j \
9lkv2ptpb8n1ywvb0zp877k 1b lxsfeyfp5j147qtef5mn1vxx29yiw98dg1gyo66pox 253o6cwhvb68wgn0ec1pui7ikxaus5b83hih37nxaow 1k -3j3hba885wt0unpu7k0 \
827xpmyh2n1w1u09dvj 13 1gmhqkfknmy26b3sgjqcs0tncg6lugywmtq 3h4tn4hln8q9l8sthj2l9fa7lehpncab62t 1c 16q7gpyjlmk67pdjc7s4q5ysg7qm72dnn48zasq9ju4y2v0d61reo \
2h2bjn3zmy7i0dc4h7uz19zx7jx3x53g5h08hr1w46tpxxnywo1fd 1l uumhpamrlthogmfh3tlxnitw7wyvtwcg0 p0yq83iq8y1x1rd3i7puonn4a3jj2ggmtd 23 \
-jp4emhbz2yq8ij4s0mcr52ftrv5ae1ygao 0 1d -36f8pr2v8qq8jkfybglttomxgx1zrl5ac8hcsw7lk44b8035ssge7ujlrqsomd06oxf \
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
9nmv0fbvk9rwj980e0yodemj11erg3gnwv5yjs2cn23vcum6c7d45vykbk3x857jkx3123a6s9kryjg62xf64wtkaxwjvkmmdm5lox4dtom2j3titupespqwb5v96v4 @dz,6 -dx35n @b8,1 \
-1kgpv9 @b4,1 2dlgnn @2sf,3 0 @dz,3 -26yks3 @a,1 -5e717 0 1r2px 4ng5w @dz,4 0 @21o,3 @dz,2 i1och @hk,1 @dz,4 @1os,8 f3vqhciysnhh82th @1os,3 mz5kpv @100,9 \
5t b4 @8,4 1h 2s 3f 2 4norsf @dh,4 @dz,4 8ppgh @1op,2 k2sk93 @sm,5 quqmt 0 @i,3 4 vkxp @en,2 ic9lj @dh,2 4l5xz 0 1 pbclp @l,2 347y5 @en,2 fl3gv @c,1 7 \
78h83 @195,2 2jfvqt 0 1 5pqql @o,1 2 @u4,3 @e2,d @oj,2 @bt,6 @1hp,4 1i4hwj 1 10 @f,2 fhvqes 0 1 5cthh @p7,2 7 0 1 i @pj,5 6 @9t,5 @pg,1e @3,9 e @1jm,a \
@1ld,8 9 0 @1rj,4 11 @f,2 44ud3i @1kv,2 6b @6,2 1l @l,2 n 0 @1ly,4 2 @f,2 3 @f,2 5 @1c,3 @1lj,1p @3,9 3 @i2,3 @63,6 2 @39z,2 f8 @h2,2 1u5hqd @6,2 v @i,2 \
@hn,6 @hk,f @29,12 36cxpp @98,1 -hqnhj @aa,1 12nahv 0 seqln @9b,1 56v39 @6,1 blkn9 @93,1 -1dw25 @bm,1 q 9 b1ife 4wflu9 i -3ptxefgb 724ekgio r h2ye9jkea57 \
wf5l1qd5340 10 -2lwd4q6nt eqiwh5fshs0 19 12yadsjut0i2ww1ti8do1a1ktc44zkn 84juwr9vlp0ggp2f34x2nqj34wdjd3wg j 2wjocfzmwl6xx nnszvn80pmrk s \
9lno6vawj27w8adoh 1yfpqi72lky2btkhs 11 -fzzqh6cffycch7ib z7uv93jash15ws8w 1a -rb3fftbwy8eoyhsuop20xdoi80g8fzu4c3wr 29pusngsscvl5t2bsc1ckdmmdwkdkhv7c9fr4 \
t evrt766poidahw82llmrybt 9fbsfquof7l4lk6cvszs78ao 12 mal6s26696ihbn6r71yrvkj 4pnw7vfc7lskas36fwhw3m5c 1b n3863g8azk37j67hos34rahb9j3il5h2iyns2d7znl \
20ofqw6258o90x0ncikrwjw9y3vzm4ualagltc1bf34 1k -af14uueh6qfg9137v28 mspomnnu4e8egvouaaf 13 6suitlwpfbhusu9nre6w4u2b67ing4r3dqp14 \
fobjf2alv14fc3991gtrxh45y6dkvhmka62wp 1c 1mzna0899kgcztehlv577fhr21ujc8m6p57mel588214fmxz5sia8y00 \
3wpo57nl3pfg6796ei1q3xs4a04r5mkhpm9rvcuhwc7zh7d4zfj8irsj 1l h78f69msfg9ll45whbrh2wusew1pwm4rwf7k @6,1 23 -bbd7nxbtzx4kd4qqtbdxm70au9i7pohpj5kw0 0 1d \
-wv0hsxj50mn9mzcq4w7i4p9ut9vmdcvrsi459se616kcl1ig4hoy19m7zy7fk6bjcfwm97 1tp45qs13wihp5k5ezv5yghjfo6sy05gi20ybrpszdo32iu90kyze2n8mlt48k0lelvcvud 1m \
1zkoqzx2robdifrr2s7edwxcheysu1xvf941s1sz1q97j3ikf4 sbar31dcz89tguo5jkf69ltuyng8iw4n9682e042hmtkik56j5 24 \
7z1xlza1yi8eit8xc8x8uc7mkjsa5wy180f7l7julb7skstp1c 0 1n \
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
16g0i3udokd2dghekvoft8iw0rsf5z3ozkyf6f94yhig2ljz0nepuv54epwwaydike52278dw698v3pulo475xk9aa6gf6z7cnpiyo6kzzyn31d25j7uga8ot9bw2x6800 @ez,4 @243,4 -49gqh \
@2z,1 m7mk5 @35,1 @180,4 @243,4 eea7r 0 bc47x tro8w @180,4 0 1 @180,4 @fb,e 2xrsh6kxs03qfki1 2947a7m03j9kyk1s @fb,4 @41i,6 @2yx,4 7v 8w @3uo,4 3e 0 @zc,2 \
2 qvbtv @zx,2 1f @1q,1 4 ek561 0 2 4nl4wf @39b,6 @6,4 4 9wkd ilsnk 1 27bhh @fe,2 4at9 @1oy,2 1vxr1 @ta,2 9yf53 @fk,2 so93 ntc74 b a77ql @9,2 29lwrp \
@166,4 @4ey,e @3jd,e q 0 1 5y @8q,2 gjdgbz @qm,3 @9b,2 g @r,3 @6,2 5 @9b,1g e @23f,2 @17r,p a 0 1 i 0 1 17 0 1 51 0 1 gjdgfb 0 1 6v 0 1 1k 0 1 p 0 @2k5,4 \
@r,3 @23f,1k @1df,a @17u,9 7 0 @hn,4 agt2uv @c,2 1in3hb @ne,2 1n @6,2 l 0 @za,4 @l,3 @1dl,j @3,3 @183,y @3,3 dtzv47 @12,1 -jwwl7 @1m,1 -1va1tj @4,1 qp3m7 \
@1k,1 324ej @1v,1 2k7wz @8,1 -z611 @4,1 m 9 @c,1 w7761q i -1ksdl0qx 1zjzxfts r v9oplvf8xxx 2yi7fzp1gd8g 10 1oqhal esj17yh79u68 j i4g9l80h b28wzjr74 s \
-15aw4sd42kfrb 2abtvevx4o33sw 11 -c2iytiaifh8l 0 t 124mf5ymd7133ozg9kwfb 1qxj1o7wsg1s65fkuobeo 12 -25q7qtvubyb3x4jg17kn vgriu3ye80w32psfc5pc 1k \
-o2mn0emazrxa41s 487ijo13koc41qqf 13 -9oovly83rctto247dxzarg6upybd1hk jg9ujovdq34s1fs7yir9dzzfmpeesmdp 1l 248e3pgbfoohk5zkr5r9kbtauzmm4wohs \
70vk13zbyf4q4ip6vgrue1zsn767cc2y1 23 -2gi4f9fah25anvmfdofqws113ro83hw5c 0 1d -7bh9ordnm0uaip80bkfmrm1cxfmzy6fj83mzugscy9mwow \
ro1m66hpyqcjnnh00hddqemzul78dhcfqir2i82sssoe6f 1m -1rjv6j6lo0qp3zo7orv3hk37xt05n98ik4tp9z7mop6ups 0 24 -a9ifrb4z5lxcarso11yxuq46vvlb7fk6heq8y563wzksg 0 \
1n -fjikqr6xnio31dtijk2m2hhn5nyzwlljn3n9im43tfklwuhnnk s4nlbol06qfd2mbj765ez9gbtavcjaeah5vsflc4ccbhfqlbftz 1w \
-blpikdndgvaq6hfniyi1iy0z83k6nq8z4kqv68aytujkog8vnfc 0 25 -bmatd503whz3jeay0qkbdt2y4bxe9116dy5lede0mqwojv7vbeb 0 1x \
-4gcoh7smcnu6rc53hkt5bl8uzuq8enl5jq6ugt7d2xnuh1006v5tndiajb2v9 55on2976uios8bec9tanva3pdbb5oby7k70ewqhctgajyn2v39ba1na1dpmib 26 \
56mv6v6n44w727k316j82zilosur6dgv4nfq1k17xehrpma6nz6j6w36ax340 0 27 -1gbk4chxk1qtqu3qc7zpi8iolv8gyand0zzk5fxpvyny9w0kkomh9rnv6bo0icl49hpxw \
2mply9h3r19mufxabfx2nsu33rlf16tgir9z9iyxnt9s9n37o3f5xmhm3jorfw3ssz5of g3ll0v @25,1 zublx3j 5x0evze2wqgw @15,1 bak72omipq203zsw @11,1 \
1n0zofvgtjzvwjokpl8dlskqmhamqlk16o @x,1 dqxqu4sl8n1wltbfneu5tqgeo3xsneb4rfrfv90xbzar6kg @q,1 cpkreofkkc1uw5r7qrg4vznd37oujdae45xe22yln960wop78kqo @j,1 \
bvfczywahrz8xyhxbj4efalh4xgxcnx3cs1kegy96pr37037w7lt8sf14vr5s0 @f,1 72ptz78estg62xgab4gr3m0w3exn84bv3cvr16art0u9m3473teoedy5dexyomco40ceqt0cg \
8scsnwetqhk6yxpm37mtd4qwcvz9uoczqaqrgsipc4wzwtyezqe8tls39086e7kttcrf1w1864q5 \
jzkm72xa6iahyr57ix07o0v2583h98j16cvjxhg2f1ug4i4uvl18445tdbwe3tctl5xzhp6dn23ds4qo @4gg,4 @3zl,4 -2d6l5 ntc74 4m2cyx @4,1 @uj,4 @359,4 -e85j @31,1 8z9l4f \
@6,1 @49i,2 @es,2 1i7ycv @35f,3 @2j1,2 k0k61 @g,1 -1jawfz @iz,1 -df1dgb @186,9 c3pv898pq79sn775 80v9rmwl11gf37y8 @186,2 6a184p @w,1 @em,4 @ew,4 2v @35f,3 \
@359,4 3s 0 @ss,3 qbse1b 0 @4tx,8 @23f,2 ns9x5 @1u7,4 6 j70yr @ez,5",
  "85un @et,2 19xuyz @9,2 2au05 @78,2 n1gst @6,2 3a4ir @et,2 d4ict @ua,2 abb yakg 4 6mh1 16v7k 1 19zhtv @4u0,g @o4,4 @9,4 @e5,2 8 @9,2 a @6,2 g9j4yn @6,2 \
9ubuv 0 1 1a 0 @1mq,4 @ez,3 @3yf,9 @de,4 @od,1a @3,9 b @sd,2 4 @f,a @ud,5 @td,3 2 0 1 7 @c,2 h 0 1 3p @f,2 44ud3t @f,2 8h @6,2 1p 0 @1ke,4 f 0 1 5 @o,2 7 \
@f,2 @uj,c @1kn,4 @um,c @3,3 @up,14 4 @iw,2 @9,4 3 0 @ih,4 @2iz,6 ddk26p 0 1 35tel8 0 1 1q 0 @2lq,4 c 0 @32g,7 @2lk,1e @3,o fhzt1v @9w,1 -28xukz @9v,1 \
h5yj7 @fu,1 5w0td @ch,1 hsavz @6,1 fx29 ntc74 -29wzx @1al,3 2dtsnz 1v3zh78 i -1jn2wzw3h 2aup4sgzk r 4frmei151dv b3k5jdr18u8 10 h3cwlt0mr 7nk3ti68b28 19 \
1nk77vh5y0q84wu485iwcosf9wr hagg6c19xkaju820t1qaz0o2iakg j 1hn19m0bxa1ojr 8r2tokk41xtj4 s 4gxzx7xbcdyeoi6ln tb6w16faeaxri5j4 11 -8udapplkdvdd50kw9 \
ga7tsnkhry2ra32m8 1a -pz6mqy52hesw384lk3lmxnwapz8bhca9 1tr4i5c1wq57xti3pbypxx60ll82x29kw t cv006hy22fycvs3pjvwcg1 8tak3g837p9odujafwhxaxg 12 \
3eogpqhvir1obcu1f6chol8z ohdbtl2gxe6vqgtl069sicwg 1b 7vuk7i056s5ioe0ckicb30xvepwhc7vv0by49wp9 ybqrptsm2hw5az4ujg3trcx715x41y9zy1vn33c8 1k \
-1wxz4hry19dbmaj8dm874 4khgcm8getkmjqhhkeb91 13 320i1bytnyfo6l9fvohuhpf0c9hon8r3mwq0j 790px93l95facmqgcyhfx5amnr2tj4tgdq4lw 1c \
cdtd60dfxrn1h880ez5mnzhthqj6wf7aebr8ncsciaq0z6bjfa7s0 pex65jzukhgufrbck7u7vdbtjfvedtcupvt68d5dgsh0lpxve4dpd 1l n9r18mnnexkol0ejenvt8iqljqynmg0wu0w \
d1u3gnkv22kbfjbm8x9snnxj6r52r8o7vwmp 23 -aox3kl1wkgnxw6i3jggk3kao6q7xqvuqxp8g 0 1d -1qck16otd1o7eyuqj6c5ov2yc7ic3r0qnezb3k3r50zalvn0b379lvtp480tyojt5 \
3d0ku5yap4ofb9c5ba0wfpcyziwcno6b5ln42jstlitbbv29p03wy8q9ej6cxyg9k 1m wuf1mszm6jwjllrkb26gtelpxcvujdddl5pjdkxd3ss6f3 \
7rnh4l5l3vpxls93rwmthmz2hxg0uufeftnwu7v9jjt4t2j 24 240dqc8pdg3kdmzehw6vt178wu7hbcpznbcn647z920fzfw 0 1n \
14ebvafkz56fmptliim5zbkq0rkxzxo4isqyzamsl0op17xb2a84jj13sdbiklpq4zmfq64tnwoss9jmtekt6ehcj4mubf9c \
2t5d8avm8qukj0epzh5bimaw1eyheb78q77htpov4ykzxvbw5wy0ato0dzgz6a2dobnqtlijf4f6cbs6o3jbdll9gxd519kt 1w \
-2295ntrbyqkjl6wuz8rgmynoen8217ewt2z9f5obwm7g12xqlzmkn3fnama2xtep4a0mm3dydn3p2dymmp6d9v3s4psiv5kw 0 25 \
-8aaqevhqhja96ah1fnxymveqww7atvqf21ynlxmse5o3mjqhtkl5diescbfoo3mnszyjtjtawvqdt9zzalgnj1jaqsp34 0 1x \
-4b5rpd50wnm1n5tvuyoap23hjemvshmxeamm2knv01m2h42r65a7m43aiu1k0utxo75du37edfvpvaz9fyatlxqy9213pgqq1d283xs \
53u8bhwpxkwma5dt5aoqkw0ageaxxs8pxeszhshd2nlqi58ntvl7mnr1n5xshqd6pgs3hu9nr6362ih8dq4fpn1v8dsuyappifj2lvf 26 \
4vrsozru80ul027p07tjjkzug3soy5mxwpn3zupioh92pjv18coj70lfmo2xiz5q3vd66lfi4dwl7i0vaxkn227xw6jwwr7gj63bc24 0 27 \
-k27wofk7l4pdfyuybkoqsyq0okwa7bq0ah228esds1zaadwydmlzajehs3rlldqlm864zu6qut7vd1rzjd36mddw8yiykr4tmjk09hptiuds \
100l4i3njf48yms4l3byvljo8qtklqtsee8tztdku28p10haybslr6eatwk72awilxco4t79lnyv7kyt4vj0lldqufifwb9xs3278lmhh3hkj grzvat @29,1 zg2ftb9gf1z 1pnryroe6x3wg @18,1 \
othkd603p3vzt8xon9yww @11,1 5qo9ih8zs5eaw0rg36qfnq9ecw8kp2r5oak1s @u,1 2otxj127jkt7v67f8xiu742iehr172j8g0kkylhfcakh01ds @q,1 \
1haqjtnrrqhuo3m0gkznlxjx2tamzqcxi84msk5bfktyf2z63wvfilbn7vmvwtda3p14zotsl4jwln0qitocwnb7h12oo07wg @j,1 \
11y6xt3b1ez8io1695g5nzehg8224d4smxiefws2g812ugtqyidhknic8l2i1io67n3jgzzz4whr5ggem5rt6gcy2eah0eefjsi4ma14zy8 @f,1 \
2skbi9jkdvruz64d0jiet97nzr3095qdx3jkqzq6f44felblnaq5n66kw3z9vm46yz4ns1uagcfwneuieu3ycsp4h57egig6noyr6na382jfa97uo \
btch4lkhk8rmpy1qr7mu4aq99vjntdnxj3eh9fesu4cdruk1sfuyov6bkoow5l7e2cpcvr1xg9hj6um70n5sf626ypaa8tzb4ldgi5452y7gkqi3lnz \
rd33aja7oiqfbqxmukose7epla8bh6av8nmnn0ftbg7kipgfm9edapuxoam3jdp5akiuvv7hkdkzwhwzkfolnyot5mptaxpldbr61wodidkw48kcwz49vr4 @ge,6 @3c9,2 -2lcjaj @33,1 jtae9 \
@f8,3 0 @ge,3 @44i,1 0 -hvxm3 @g,1 6kgdqh @ge,5 0 1 @ge,4 2sglmp @c,1 @ge,4 @23a,8 5e2veov6knb0j03 @3u7,3 4nzk73 @4wu,3 5v 5k"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0424Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0424Rows : Rows :=
  SourceModel.build half0424Geometry HalfCapacityData.lines
def half0424 : Input :=
  mkInput 141 1 .bound
    (3753341651650273005016364975874455090865898339867399 / 20833333249999999916666667000000000000000000000000000)
    half0424Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0425Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0425Rows : Rows :=
  SourceModel.build half0425Geometry HalfCapacityData.lines
def half0425 : Input :=
  mkInput 141 2 .bound
    (89170596543284807483151163282877447 / 499999999000000000000000000000000000)
    half0425Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0426Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0426Rows : Rows :=
  SourceModel.build half0426Geometry HalfCapacityData.lines
def half0426 : Input :=
  mkInput 142 0 .bound
    (509216472099827930370293731405848070128179 / 2604166640625000062500000000000000000000000)
    half0426Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0427Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0427Rows : Rows :=
  SourceModel.build half0427Geometry HalfCapacityData.lines
def half0427 : Input :=
  mkInput 142 1 .bound
    (12633645199109134102130561284684901002418323525692256189657707045300078105451 /
      71750305533621634715850477895541411536138847716233125000000000000000000000000)
    half0427Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0428Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0428Rows : Rows :=
  SourceModel.build half0428Geometry HalfCapacityData.lines
def half0428 : Input :=
  mkInput 142 2 .bound
    (4034222748483408697698468504498091082745857966950072533519317554381027 / 23247099085881806061204076480099736235976187000000000000000000000000000)
    half0428Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0429Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0429Rows : Rows :=
  SourceModel.build half0429Geometry HalfCapacityData.lines
def half0429 : Input :=
  mkInput 143 0 .bound
    (6237080521106360923604705020297391041383433 / 31249999781250000375000000000000000000000000)
    half0429Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0430Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0430Rows : Rows :=
  SourceModel.build half0430Geometry HalfCapacityData.lines
def half0430 : Input :=
  mkInput 143 1 .bound
    (66551523609657747655213989095568129968427439999008693876668599507 / 387713504845716529804195762488150563799750000000000000000000000000)
    half0430Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0431Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0431Rows : Rows :=
  SourceModel.build half0431Geometry HalfCapacityData.lines
def half0431 : Input :=
  mkInput 143 2 .bound
    (262051954369110864043114969179980878577170498548625507269940862506590057497 /
      1550854013179450040134464547499187833826679043003750000000000000000000000000)
    half0431Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0432Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0432Rows : Rows :=
  SourceModel.build half0432Geometry HalfCapacityData.lines
def half0432 : Input :=
  mkInput 144 0 .bound
    (507013129794939173669183429194649725382201937738129 / 2604166690104166734375000062500000000000000000000000)
    half0432Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0433Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0433Rows : Rows :=
  SourceModel.build half0433Geometry HalfCapacityData.lines
def half0433 : Input :=
  mkInput 144 1 .bound
    (1529045373760015769230053223179288390655488269434280544876186989692127 / 8717662131052690749028523813336805314977675312500000000000000000000000)
    half0433Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0434Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0434Rows : Rows :=
  SourceModel.build half0434Geometry HalfCapacityData.lines
def half0434 : Input :=
  mkInput 144 2 .bound
    (13501792649376713057230833200231490310288350771208365640031107 / 77490330673724340006830962714176588750000000000000000000000000)
    half0434Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0435Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0435Rows : Rows :=
  SourceModel.build half0435Geometry HalfCapacityData.lines
def half0435 : Input :=
  mkInput 145 0 .bound
    (99307733552975456129289828833879719 / 500000000500000000000000000000000000)
    half0435Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0436Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0436Rows : Rows :=
  SourceModel.build half0436Geometry HalfCapacityData.lines
def half0436 : Input :=
  mkInput 145 1 .bound
    (51051048828186489986382314725170485775578165376226436081825460428572650607632942581 /
      298241156977145785596848630571684358934968840159861227461250000000000000000000000000)
    half0436Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0437Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0437Rows : Rows :=
  SourceModel.build half0437Geometry HalfCapacityData.lines
def half0437 : Input :=
  mkInput 145 2 .bound
    (675903204420756178989289586309609385163450245077767117147605609854995444260258893 /
      3976548799460764929118427668354357489471690198851544244100000000000000000000000000)
    half0437Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0438Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0438Rows : Rows :=
  SourceModel.build half0438Geometry HalfCapacityData.lines
def half0438 : Input :=
  mkInput 146 0 .bound
    (197793001943896605179594074577871337135655939 / 1000000001999999997000000000000000000000000000)
    half0438Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0439Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0439Rows : Rows :=
  SourceModel.build half0439Geometry HalfCapacityData.lines
def half0439 : Input :=
  mkInput 146 1 .bound
    (3051777792241604956838685731551074451792328025080029221760882315630266142093421 /
      17435324523635247521876694940504216762021726609526789625000000000000000000000000)
    half0439Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0424, half0424Geometry⟩,
  ⟨half0425, half0425Geometry⟩,
  ⟨half0426, half0426Geometry⟩,
  ⟨half0427, half0427Geometry⟩,
  ⟨half0428, half0428Geometry⟩,
  ⟨half0429, half0429Geometry⟩,
  ⟨half0430, half0430Geometry⟩,
  ⟨half0431, half0431Geometry⟩,
  ⟨half0432, half0432Geometry⟩,
  ⟨half0433, half0433Geometry⟩,
  ⟨half0434, half0434Geometry⟩,
  ⟨half0435, half0435Geometry⟩,
  ⟨half0436, half0436Geometry⟩,
  ⟨half0437, half0437Geometry⟩,
  ⟨half0438, half0438Geometry⟩,
  ⟨half0439, half0439Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0424_accepted : GramData.Row.Accepts ⟨half0424, half0424Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0424_check : half0424.check = true := half0424_accepted.1
theorem half0424_source_check : SourceModel.check half0424Geometry HalfCapacityData.lines half0424Rows = true := half0424_accepted.2.1
theorem half0424_box_check : SourceModel.checkBox half0424Geometry half0424 = true := half0424_accepted.2.2.1
theorem half0424_geometry_check : SourceModel.checkGeometry half0424Geometry = true := half0424_accepted.2.2.2.1
theorem half0424_role_check : RoleBinding.checkInput PartitionData.boxes half0424 = true := half0424_accepted.2.2.2.2
theorem half0424_source_rows : half0424Rows = SourceModel.build half0424Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0424_source_check

private theorem half0425_accepted : GramData.Row.Accepts ⟨half0425, half0425Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0425_check : half0425.check = true := half0425_accepted.1
theorem half0425_source_check : SourceModel.check half0425Geometry HalfCapacityData.lines half0425Rows = true := half0425_accepted.2.1
theorem half0425_box_check : SourceModel.checkBox half0425Geometry half0425 = true := half0425_accepted.2.2.1
theorem half0425_geometry_check : SourceModel.checkGeometry half0425Geometry = true := half0425_accepted.2.2.2.1
theorem half0425_role_check : RoleBinding.checkInput PartitionData.boxes half0425 = true := half0425_accepted.2.2.2.2
theorem half0425_source_rows : half0425Rows = SourceModel.build half0425Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0425_source_check

private theorem half0426_accepted : GramData.Row.Accepts ⟨half0426, half0426Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0426_check : half0426.check = true := half0426_accepted.1
theorem half0426_source_check : SourceModel.check half0426Geometry HalfCapacityData.lines half0426Rows = true := half0426_accepted.2.1
theorem half0426_box_check : SourceModel.checkBox half0426Geometry half0426 = true := half0426_accepted.2.2.1
theorem half0426_geometry_check : SourceModel.checkGeometry half0426Geometry = true := half0426_accepted.2.2.2.1
theorem half0426_role_check : RoleBinding.checkInput PartitionData.boxes half0426 = true := half0426_accepted.2.2.2.2
theorem half0426_source_rows : half0426Rows = SourceModel.build half0426Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0426_source_check

private theorem half0427_accepted : GramData.Row.Accepts ⟨half0427, half0427Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0427_check : half0427.check = true := half0427_accepted.1
theorem half0427_source_check : SourceModel.check half0427Geometry HalfCapacityData.lines half0427Rows = true := half0427_accepted.2.1
theorem half0427_box_check : SourceModel.checkBox half0427Geometry half0427 = true := half0427_accepted.2.2.1
theorem half0427_geometry_check : SourceModel.checkGeometry half0427Geometry = true := half0427_accepted.2.2.2.1
theorem half0427_role_check : RoleBinding.checkInput PartitionData.boxes half0427 = true := half0427_accepted.2.2.2.2
theorem half0427_source_rows : half0427Rows = SourceModel.build half0427Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0427_source_check

private theorem half0428_accepted : GramData.Row.Accepts ⟨half0428, half0428Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0428_check : half0428.check = true := half0428_accepted.1
theorem half0428_source_check : SourceModel.check half0428Geometry HalfCapacityData.lines half0428Rows = true := half0428_accepted.2.1
theorem half0428_box_check : SourceModel.checkBox half0428Geometry half0428 = true := half0428_accepted.2.2.1
theorem half0428_geometry_check : SourceModel.checkGeometry half0428Geometry = true := half0428_accepted.2.2.2.1
theorem half0428_role_check : RoleBinding.checkInput PartitionData.boxes half0428 = true := half0428_accepted.2.2.2.2
theorem half0428_source_rows : half0428Rows = SourceModel.build half0428Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0428_source_check

private theorem half0429_accepted : GramData.Row.Accepts ⟨half0429, half0429Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0429_check : half0429.check = true := half0429_accepted.1
theorem half0429_source_check : SourceModel.check half0429Geometry HalfCapacityData.lines half0429Rows = true := half0429_accepted.2.1
theorem half0429_box_check : SourceModel.checkBox half0429Geometry half0429 = true := half0429_accepted.2.2.1
theorem half0429_geometry_check : SourceModel.checkGeometry half0429Geometry = true := half0429_accepted.2.2.2.1
theorem half0429_role_check : RoleBinding.checkInput PartitionData.boxes half0429 = true := half0429_accepted.2.2.2.2
theorem half0429_source_rows : half0429Rows = SourceModel.build half0429Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0429_source_check

private theorem half0430_accepted : GramData.Row.Accepts ⟨half0430, half0430Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0430_check : half0430.check = true := half0430_accepted.1
theorem half0430_source_check : SourceModel.check half0430Geometry HalfCapacityData.lines half0430Rows = true := half0430_accepted.2.1
theorem half0430_box_check : SourceModel.checkBox half0430Geometry half0430 = true := half0430_accepted.2.2.1
theorem half0430_geometry_check : SourceModel.checkGeometry half0430Geometry = true := half0430_accepted.2.2.2.1
theorem half0430_role_check : RoleBinding.checkInput PartitionData.boxes half0430 = true := half0430_accepted.2.2.2.2
theorem half0430_source_rows : half0430Rows = SourceModel.build half0430Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0430_source_check

private theorem half0431_accepted : GramData.Row.Accepts ⟨half0431, half0431Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0431_check : half0431.check = true := half0431_accepted.1
theorem half0431_source_check : SourceModel.check half0431Geometry HalfCapacityData.lines half0431Rows = true := half0431_accepted.2.1
theorem half0431_box_check : SourceModel.checkBox half0431Geometry half0431 = true := half0431_accepted.2.2.1
theorem half0431_geometry_check : SourceModel.checkGeometry half0431Geometry = true := half0431_accepted.2.2.2.1
theorem half0431_role_check : RoleBinding.checkInput PartitionData.boxes half0431 = true := half0431_accepted.2.2.2.2
theorem half0431_source_rows : half0431Rows = SourceModel.build half0431Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0431_source_check

private theorem half0432_accepted : GramData.Row.Accepts ⟨half0432, half0432Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0432_check : half0432.check = true := half0432_accepted.1
theorem half0432_source_check : SourceModel.check half0432Geometry HalfCapacityData.lines half0432Rows = true := half0432_accepted.2.1
theorem half0432_box_check : SourceModel.checkBox half0432Geometry half0432 = true := half0432_accepted.2.2.1
theorem half0432_geometry_check : SourceModel.checkGeometry half0432Geometry = true := half0432_accepted.2.2.2.1
theorem half0432_role_check : RoleBinding.checkInput PartitionData.boxes half0432 = true := half0432_accepted.2.2.2.2
theorem half0432_source_rows : half0432Rows = SourceModel.build half0432Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0432_source_check

private theorem half0433_accepted : GramData.Row.Accepts ⟨half0433, half0433Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0433_check : half0433.check = true := half0433_accepted.1
theorem half0433_source_check : SourceModel.check half0433Geometry HalfCapacityData.lines half0433Rows = true := half0433_accepted.2.1
theorem half0433_box_check : SourceModel.checkBox half0433Geometry half0433 = true := half0433_accepted.2.2.1
theorem half0433_geometry_check : SourceModel.checkGeometry half0433Geometry = true := half0433_accepted.2.2.2.1
theorem half0433_role_check : RoleBinding.checkInput PartitionData.boxes half0433 = true := half0433_accepted.2.2.2.2
theorem half0433_source_rows : half0433Rows = SourceModel.build half0433Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0433_source_check

private theorem half0434_accepted : GramData.Row.Accepts ⟨half0434, half0434Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0434_check : half0434.check = true := half0434_accepted.1
theorem half0434_source_check : SourceModel.check half0434Geometry HalfCapacityData.lines half0434Rows = true := half0434_accepted.2.1
theorem half0434_box_check : SourceModel.checkBox half0434Geometry half0434 = true := half0434_accepted.2.2.1
theorem half0434_geometry_check : SourceModel.checkGeometry half0434Geometry = true := half0434_accepted.2.2.2.1
theorem half0434_role_check : RoleBinding.checkInput PartitionData.boxes half0434 = true := half0434_accepted.2.2.2.2
theorem half0434_source_rows : half0434Rows = SourceModel.build half0434Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0434_source_check

private theorem half0435_accepted : GramData.Row.Accepts ⟨half0435, half0435Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0435_check : half0435.check = true := half0435_accepted.1
theorem half0435_source_check : SourceModel.check half0435Geometry HalfCapacityData.lines half0435Rows = true := half0435_accepted.2.1
theorem half0435_box_check : SourceModel.checkBox half0435Geometry half0435 = true := half0435_accepted.2.2.1
theorem half0435_geometry_check : SourceModel.checkGeometry half0435Geometry = true := half0435_accepted.2.2.2.1
theorem half0435_role_check : RoleBinding.checkInput PartitionData.boxes half0435 = true := half0435_accepted.2.2.2.2
theorem half0435_source_rows : half0435Rows = SourceModel.build half0435Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0435_source_check

private theorem half0436_accepted : GramData.Row.Accepts ⟨half0436, half0436Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0436_check : half0436.check = true := half0436_accepted.1
theorem half0436_source_check : SourceModel.check half0436Geometry HalfCapacityData.lines half0436Rows = true := half0436_accepted.2.1
theorem half0436_box_check : SourceModel.checkBox half0436Geometry half0436 = true := half0436_accepted.2.2.1
theorem half0436_geometry_check : SourceModel.checkGeometry half0436Geometry = true := half0436_accepted.2.2.2.1
theorem half0436_role_check : RoleBinding.checkInput PartitionData.boxes half0436 = true := half0436_accepted.2.2.2.2
theorem half0436_source_rows : half0436Rows = SourceModel.build half0436Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0436_source_check

private theorem half0437_accepted : GramData.Row.Accepts ⟨half0437, half0437Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0437_check : half0437.check = true := half0437_accepted.1
theorem half0437_source_check : SourceModel.check half0437Geometry HalfCapacityData.lines half0437Rows = true := half0437_accepted.2.1
theorem half0437_box_check : SourceModel.checkBox half0437Geometry half0437 = true := half0437_accepted.2.2.1
theorem half0437_geometry_check : SourceModel.checkGeometry half0437Geometry = true := half0437_accepted.2.2.2.1
theorem half0437_role_check : RoleBinding.checkInput PartitionData.boxes half0437 = true := half0437_accepted.2.2.2.2
theorem half0437_source_rows : half0437Rows = SourceModel.build half0437Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0437_source_check

private theorem half0438_accepted : GramData.Row.Accepts ⟨half0438, half0438Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0438_check : half0438.check = true := half0438_accepted.1
theorem half0438_source_check : SourceModel.check half0438Geometry HalfCapacityData.lines half0438Rows = true := half0438_accepted.2.1
theorem half0438_box_check : SourceModel.checkBox half0438Geometry half0438 = true := half0438_accepted.2.2.1
theorem half0438_geometry_check : SourceModel.checkGeometry half0438Geometry = true := half0438_accepted.2.2.2.1
theorem half0438_role_check : RoleBinding.checkInput PartitionData.boxes half0438 = true := half0438_accepted.2.2.2.2
theorem half0438_source_rows : half0438Rows = SourceModel.build half0438Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0438_source_check

private theorem half0439_accepted : GramData.Row.Accepts ⟨half0439, half0439Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0439_check : half0439.check = true := half0439_accepted.1
theorem half0439_source_check : SourceModel.check half0439Geometry HalfCapacityData.lines half0439Rows = true := half0439_accepted.2.1
theorem half0439_box_check : SourceModel.checkBox half0439Geometry half0439 = true := half0439_accepted.2.2.1
theorem half0439_geometry_check : SourceModel.checkGeometry half0439Geometry = true := half0439_accepted.2.2.2.1
theorem half0439_role_check : RoleBinding.checkInput PartitionData.boxes half0439 = true := half0439_accepted.2.2.2.2
theorem half0439_source_rows : half0439Rows = SourceModel.build half0439Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0439_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0424_check, half0425_check, half0426_check, half0427_check, half0428_check, half0429_check, half0430_check, half0431_check, half0432_check,
    half0433_check, half0434_check, half0435_check, half0436_check, half0437_check, half0438_check, half0439_check]

end DiskCovering.N19.Hexagon.GramData.Block025
