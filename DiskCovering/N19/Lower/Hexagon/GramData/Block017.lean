module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block017
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6390, String.intercalate " " [
  "g 5v 5k 7v 8w e p 57 4g kx m8 n 14 2i 1 1 gjdgxs 1 4ac5t9 3b2ozk 1 1 5yc1s 4 7hho9 44ud8g 2 1dralh 1njchs @9,3 7 1 0 4 74169 @c,1 1 kpctr 89oqgw 1 \
73ixb 0 1 4ea0x @i,2 3bcp 16v7k 1 1a1nlx @10,1 7 96k7t @10,1 4 1abq9b @i,2 2kmpg1 @9,1 4 @x,2 1 1 0 @3,6 4 1 gjdgxo 1 1 89oqgu 1 1 2r88tm 1 7 5ighn8 1 \
21dvnx @6,2 25j3fj @c,2 11 @i,2 d 0 1 7 @u,3 44ud8f 1 1 @l,2 @u,4 @19,6 @16,3 @1i,7 @3,o j 1 gjdgxq 1 1 89oqgv 1 2 0 1 h @9,2 3qonwd 0 1 csosyv 0 1 d \
@f,2 b @c,2 3 @l,5 3 @u,5 @16,4 @9,3 @23,v l 2 gjdgxp 1 9 0 1 gjdgto 0 1 2n 0 1 e 0 1 6 0 1 4 0 @1x,4 @3,6 @1l,q 455fdz 22f6m8 -1clgn 0 1aefll @6i,1 \
4f29d 117lb4 1hbktl @6g,1 46nkx @a,1 -2f037 @6n,1 o 9 6g05zx 1zfpr8s i -5vuuz8k7 8thuh30g r 9i5hndd0z8v tjabotzwf0g 19 1lf4qbgxnln4ggof9rkxy0hx6zsgw9 \
1xa520n1qayds3i9qm6rrvy1s1609vk j b1rf00kaw1rrz 6zrfkdmgpqoyo s gx01f1r0eqjqat3v 7bhe2xpeqsh4dxoc 1a -7686o5lutnkrd6gfc1h41jcp6bll82jh4vf \
ib93kdzljvphlk47himw19mkjpfli330wsg t 1drih3x1xetu8bm86p2k5b05 abukc9bk7ibwhwhamvj2q3zk 12 -6e6n2yspalxn1sqi8sg0 dvnfilzlbf2em4qppkk7 1b \
1o7m1ko4farkoevbriclvttkari061kdvgy4cw3ljzr 31138z7oafomjxn5j28mma38ymrjmliksyei771am9k 1k -4yr9mktqkd4imfw251c0 @6,1 13 \
-3340xi7nlseycybgm4q1nnei9ss1xuancao0 7o37antt0m654mg7prqjr23jg9e52ye3v99d 1c n0ohf0fu1p2wgur4j8foanee8o8gmzcbunpsaa9mdunc9hlgt9peo0 \
wdppf5bh94ll7obzd8zhhbgrjpl3tfljjoo6df3mp6p3rr0281pvyp 1l ndh4221shdok8io9w6zrlix2j16fbr670g0 @6,1 23 -5ylrn7l6pm4q9txcycyr7uienvfz2wtgb1fk 0 1d \
x0d3bxip7c6ywo15p8gscti5522oqnn3owx77npn7jsnsz0u60uzmmqbp1bkk09 3q0n9f183p77l2aglqkw2u4wo67qi598zdy48yzo59s1s70kptvh5cm0phh9xjk8 1m \
-pu7uclf3h4555xkgxwwiepgzxxxjgyafncvugw00 3etym3f2w3se08sfs0ni0c04ndff4ndlh1qvmthet 24 -venu1yqgz5yzdm7hlq5t2ixjlwj370ikkrr8h6o0 0 1n \
3pb97iyzsztzbxox29h7i0v8bm71dl7abjze31fz62v447z1da8w1dmwwrhmdsy3cjgpqcbznbc3il46dbv8pb3c2kg00 \
bgw3m6blyi4cd4bey8yt3y1yhzv6ticbsp46g7s6f3hcf42rn9ss7cariigvxf3wdclpwvms0fjm5a7z2xop1kg98y105 1w \
-71z8sjvj6g8brdeizblo29pi7w61178wm6x5d8gm8fre39pqlpt0no0i35x1rp5meeb024xzd2d72gpnz3g8zaydtfvuo 0 25 \
-gd1b1uoyl7uay8exvc4lj4j7t92jsbym6fjt7sg87gwyh11rz88aq0fgn060avg2uhghca35p4gzlnykxtz1hc9hc \
1mzfy0wikcvh70m7a1a45pfphzzb9cwm98qb7gjgcfxc25q3y6jjgh6oi2mzf25p71stezdjfhndg6lpkzo3ksmw6f5ab 1x \
-1nokoh71dslfmd7s8av3sq7vn4b42zems8f36ugywdbjxedyhdjrhazus86g7onh2z0ct95lh8as6ad4ofvn2ahzd0afylkea70vc \
201ezg0ea4619vzyp5k6tkaaejnju4ss841rdo7dvuwinot8qgetry0bvmyhl33do2zaa2js22osa35jlkoett2edjxpvqx3t6xst 26 \
1jdzbesrpi6gblvlx7qyqxvpto3k3y9yc0ckjyalphed5sifi07dpx4lmmnf6z5kxim6n5pxh1q3wofoqinwnr6f62wbiw09bjeo0 0 27 \
-37eaf6r60kw94j2j7n0vgywl67f06dk7sclzjb3528u4mc75kdyrfq3yyqr6l89y3hct7tzrp5d6lt2l2cj2g8j1hhp0io41jqeqvt1lkhs0 \
5m4y8z1ggm3f262wduzxjxst6m4943i9deqg06bszzx5efiwqibph9x08jpmrdwos60yidkw582r8nd29yib6tfcgv7algpkd3asapcsm14v huxft7 @23,1 7v8d0fbrsyj3 1tmuxz6ns1czk \
@18,1 1ze6aornudpiktafyo2dc @11,1 1xr8b1o8xqosnol1nixb99625x7kove9q1rls @u,1 pd78xgptvlvpsk6bpthzlitt69izgn7b70qw7bwu8 @q,1 \
2njac41adpx392ywvk5wpz9d75ow4pvr2fhog7a923g7w99x6alc4qner531eha2dpwkkfqadoym2dlxwi17v9lmfejlz4 @j,1 \
2f4ygs9rwz8lqy3r7jdxrhaf4wqzl54sqihofrm5m9l23d8ok4lmm803kor0cj018aiy2txwrrissv4xaq0mep9hw2wz709gpylp605xc @f,1 \
f7bk6opm415w5kefqjqxvusksp8kwsnxvapsxxy7wy9dw5jtjsekcevzengfo1z2i9gaa9tpqmigh16afieso4xmm9q2vkl75gfxgno952q1an0g \
gy376vu1u1ywekku63u78abeu0oa1kcp9qfh3x97aztg9i4von9cv4fdslxwd7jj6c43bx4elnb794o9lsa17ma6ocsca5hgsz6p98rgr0u6nr1m7sl \
16nqv4sm0xsb2ao9gy7wbzk6fai66nf83phzhx5tudy01kvx1cig7gidvqle3ifp2dbj24zl3oshb5ezubq82vrg47rhcduw9bp94mov4t4i8wj5ibytq7ls 5v 5k 0 1 -78iruj @m,1 -72ex3z \
@2v,1 4cfv1 @4,1 -1l8r9 7fx28 57 4g 0 1 -6ikm4r @8,1 -3vk2r bwo3k 35cki5 @e,1 tec7t @af,1 ycp uv4 1psp 270g 0 1 qzd jr4 c5i9 dpts s8t9 4ng5w -8ghfwb @k,1 \
-3v7cn 4ng5w -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg izd3kx4ybxgqdq3 gzoug7115z9hv5s \
8yteys382copkef ws0qnhxv8lgsll8 nbw9fr @w,1 @c4,4 97 b4 5v 5k h 14 7v 8w @c,2 b p 3o 0 r @10,1 2 jn86bl @ch,2 x @cb,2 @cn,2 2 sc8gd 0 2 x4rmp 0 @ch,7 \
11z8t @cz,2 vbv9j @o,2 3nqfz 0 1 91ynr 0 1 d47kf 0 1 2mfw7 @f,1 b 1atthh @ce,2 nilc9 @d2,2 1 ilsnk 3 @ch,b 5 1 gjdgxt @9,4 @9q,4 @82,5 9 0 1 k 0 1 22 0 1 \
19sq79 19sq85 1 5b @r,2 14 0 1 i 0 1 a 0 1 1 2d1x9z 1 5 @f,2 @x,3 3 @3,5 @95,z @3,i 6 @ek,2 b @ee,g @f2,9 @fe,3 @fk,3 @g2,2 3 @9,2 7 @l,2 n @13,2 1b 0 1 \
3v 0 1 41475n @l,2 18pzi 1dm4et 1 4z @f,2 l @o,2 b 0 1 5 @f,2 @u,3 5 0 1 2 @19,5 5 @26,3 @9,3 @1r,6 @26,c @4r,1 6 @2u,c @66,9 @5i,3 1 @60,2 r @5l,2 2e 0 \
1 5hf 0 1 gjdb6i 0 1 5 vc2sb 1 5 @l,2 i @i,2 c 0 1 8 0 @fb,4 5 @16,5 @6f,f @6i,12 6kxkmn @9t,1 -3qndn ntc74 -3k9tb @mn,1 9i1vn @9w,1 9ghgx @ag,1 1mrt5 \
@4,1 -11gh1 0 k 9 -htd2j fris88 i -15io6z4mr 12xadp6v4 r uuiudijlmev ehfjmpuq23gg j epvee80z lrwib8fwg s -im95ugqgjuhn 14ihi911caji0w t \
1dr73ypdt8l9qg2g6wokz 3y6apsrh56pxtl7xies6k 12 -1ymk1io7jelp4n1mo l85ofytmxprdbvp5j 1k -6hyaudkjrugt8zbb4 0 13 -1lpei1w15dust5hphtp8elde8bap9fowzk \
l45wzzflq6fk3ahg8zzw927q6um1lwf46h 1l 5ggq63arebvtrrqyzn81rcldnzow4yfj0g 0 23 -8lm7nt49ipmuh7e12z7gyz5vj4dxweel1c 0 1d \
-33drh0oibt7atgrv88v2wh7ug40u715n36ycnyh btd56jxkmdn3fnhtvk34v4idfgoa0w0q8y1q8yy 1m -1obpck0zsicvm7mdvzyuh7n6wix40l2n6igjcw \
gcytbud9629tofwztukyfejwfve8cb3s1b55vt 24 -dujjm593ywbajdu0p9o6khei3bu79rp81rrklc 5wokl9ysb6tjptqwxs1kfk96pqc50g0d4h0v4hh 1n \
-6dtdicyvfd08q09oz9pkqj6hswsvw9p67h82dxlo074 76sv1d3qkofgnl8ipznmpbkt3p66gn2j7til095wq74t 1w -2yzh6thaziwn5bjeqb4ludnkntehvoiiws1562f0d5xi 0 25 \
-31v8mz9wrsixbqu8h433x21tlyetnxcevhz5exy8c9v2 0 1x -oamxtrqttf6va51v7sr7guvut9gvklh8z4ud1bhn5z1ejafzeuaj5 \
pxe5ykj85amebtmni5ydmfgfqawit807u630n258w6yudyfofey39 26 po1y92sbpe5qrk5fslbaukzzmdwrp0l3mp6v80vi4iku7medimsjk 0 27 \
-7vdt49qfjk91qb6bs4oi3rab0obfopblg1uhi5v464mcsdgvm7a52frcaupmg eiofjoj5qu91rxd06v5w9nw9ov5xc6bas4iipdvwoahtisw257gd8nyvvkv2d 1yxuj1 @hp,1 183ej2y7 \
78prtcxd11q8 @18,1 3fhxd7bpdtugtyvnr4 @14,1 88cfgwhmmmx0qs4nid6e6dvj9a7e5s716v4 @r,1 4ulv43rh9kgn2pwu3l9sdg6k0ilfqed8g4z4avb4 @q,1 \
5ferej4zyulzlq4a8p0acmjg0wxhrhf82xp7h7oiyg4cg @j,1 2vhj8ef9mc05ndf9elgvkuv5mj5pehxi4plljsrxc8u0w7oygtwnd34 @f,1 \
ynkqtypjqeb3qkggiudj85adp48yydc6le4dmtqflyp7leayxvdzekl1khr44jy80 9aiuqowrxc2eccwffdkyum0c1cxoj9q0r652tkdqkmjvlz6d18txj01pjsonfswj0r1l \
m27oojc9akk5jmm1q61xkfs85p825rm59lqn1qklaw8au7jl3yw7079onmvpemv72urnzbwg 97 b4 0 1 -hyz8rx @2h,1 37m2n9 @2r,1 -ffi63 @cp,1 @4,1 @6,1 7v 8w 0 1 -7rtuwl \
@a,1 8rwmnp @8,1 1gsg7b 0 2b46kz @e,1 2cjd 3fgg @fm,2 xesr ntc74 @fo,2 @fm,2 3jgms1 @i,1 -mvxed ntc74 -cv48hl @k,1 -10i6kj4o9kx 2dqj8tkhzlt 25ks2v876kg 0 \
7l4u2dzj9m2sep2j 9uheqzv689icy54w mrei75ylsu8d837l 1d8f1qzbv5bjsqpog dacckjc6qslleibf 7vl4llhql0eorbb4 p3tpqgc79dak1jw7 ucjc9jy52gb5msa4 omgmh evu4g \
@fa,4 @fk,4 e p @a,4 n 14 14 2 7ezxh7 @eb,3 @rv,2 7dafv @fk,2 5f5jr3 @f2,2 @fe,6 d71gt @9,2 sh123 @ez,2 dcqmf @6,2 y3arr 0 1 tln6r 0 1 5x491 @2b,1 7 \
st7uz @rp,2 mi6lv @13,2 2i192b @rv,d 5 @nm,3 gjdgxa 0 @ek,4 @7h,5 17 @l,3 3 0 1 6khii 0 1 gcszev @8h,5 @82,8 11 @a8,6 1l 0 1 gjdgvu @ab,6 @3,7 543v21 \
@2e,1 -1g501 ntc74 umn0b @2c,1 etqqh @6,1 pig63 @2d,1 4p4tz @6,1 -5wat @65,1 o 9 1p9a0m s2k1pl i -583d812j 5rxlu068 r 1okdg6yqgrc3 8lhubboyqqrk 19 \
3s1ep5u5s0jhyls0irvwz6hp735n0v 51htp1sw84929zrnxxs8qwxlfl7u134 j m9802f60ewq03 c26j921etipnk s 1u7nznejpff856s0w3 zwi312dnc0sjj04xs 1a \
-41jimm9rn33iycjf876ugel5qm8hb9bxtqn3 aiz51e9cwvu3jqtbjmgel1ufifgmhzapv1ts t pl4wvgjtm2x4nq94xur2ex d14ythkzthsmweixmne68vk 12 -59xokjaham1hbhhve51c \
vm6ixof1rldor7t2z1fn 1b 9ugti6q95h0edqmwnpeo0cwy3pwr3opbbrlsvhd7n49 rlgor54enrn403cv817d76q5ew8p3isgkugiuhh5o4g 1k -bryazgkjujsmpchxfaio @6,1 13 \
-1zg7v8lkjrrdj1mr47jcivtrt9glw21tcpq0w 40rl4p1lzgg7a109zyspew015orffb9egyqxx 1c 4k4kmlwjt4ywxg38faul31y2rywhgrr9tbvjih9sc51wydmh2pclvzk \
5nquw89stbp3zis6bghnb3pqhgzq00tmfzebl9lbey9nqlhvo62g35z 1l 4919p45p5a9jtiv024914n650rza3rruheyo 1c971kcjbthefcc3bzlkgyo0dw9553r4tnkzb 23 \
-16b15edzase3qiiq4if51rabyd1lkes2k6vb4 0 1d ckv5evf3n9g2a8ayqurp2axdp3a7jdt4eaqk4n43wv6lf2few15f5c8u8r47neca9 \
1klldq4tcnq6xxrz4nt2nuxapbw8f722vn0txuw9jtau9gehofe7jkd3jm2pddbjls 1m -1g2wsl6luvunky7ppqpbvncdgvjltclza9utzffb40 \
83suf90dyjt3y5i9rpf39xjtm1bq5zu8gytoda4agp 24 -2row9vaqus8o79bi1q06sk4eb5k1j7gyiyxc63bytc 0 1n \
11c0zr06qlxg1pcv91swnamdja29jqy0hbe605hgl6ovxyixczp5i75ujm70931ls5xouzq7hxtv3red6e474x3ot25wcg0 \
2nba98s5smcbvbz2gnpa0oqmhg64u732rl7gxx63l88j48pfn599h0ymi5lek1ej8nvblctb6wcgliezi13aew0kg5nqwwp 1w \
-1sz7x8byd76cbtkx4iaqbhcvub88qh7njbds3i961bpk0lyb8eien34nxb8j9wlmp5wm6a7bwspxlmyz3c9lm6mrvwoydc0 0 25 \
-x4nur2rqmdnsy7h7sjxqcnz0kv5ji5sfh81dzn95t9ff24cegwzu281ss81tftkqnxgcqx0jjgdylaqnl0996sfnj7k 0 1x \
-4mzkf0iopq9qsl2p9f7qbzkglxnrrrv2ra5bh0jchb0s19r6h9zl7cdefxsmq3atzxzx95lntcku3uizg2kvq6ddhpl6lt6hco3wr5 \
5ujy0jivf2yerikuaiis2mp6jkmu8wrvxj2rtqystztsqemj966lh93j2spjhfz171v1coh529by7phh0p8kfk114tgxwrxtlz11su 26 \
b7dkij5kiq6w5lbyi7018u0bnl2ijjgvzt55knckspzxqd2fsuod04t7xqb6ds4xb0icrkwjc1fozd2a1ce49la8inei48ezo7b4 \
ev1z6vtqweacychdvdlvy7pg7dw7elg8anwvqw3q9azws4z8p01ikyz88swpsnndmktqqaizqhs90j0s0359584bco2e67gww4b5 27 \
-2vyk5gdrx9qxkb811t9hj2v9rvcdncr11r0ivchetgrqcknpvpxwnx0h549o7y9nsufq3o0tf31joysov8bg2qok9f2k3csv2jrekxusaa3uo \
5be9j1clq20zv8itj5ubdczubzraxricrgyqto6fl88e600iv29dkcwhv6po9a3bg12kuc5ufxbs531pf4oe6hikrnpvll9427sw5act9sgq5 @1y,1 @27,1 jjdgscnvxf7 6g4dqhrq222o @18,1 \
3f4g6u0y5uif7raldnvgg @17,1 1vwn65crp4bn7z66ocry04w3xrzhrglqx7khds @u,1 302iy0euftlf73m98kugqm2fa5kpoybq78t124zns5c @q,1 \
virzd0327ycrcnd49ltqf4so3bknpv0weq98hntls0w9eteievvfyo9jmw5w9leqfmgv5t8qyu9qpsj457kkv9lkt4zdi4g \
1r5zek99fboq11z1vycu0ser5ve1vh15z9bmqxafuljqmbl5ry96fz4nq1ev1msicwyielqqpvll2b8ub0ddbv7ic8ua68dqvsibc9 \
20exgiantgvhqj3sanyfhj55oyojd6yrkjoajbx8jiemzeif416w8pb73fxe2mdvq61chraazzwa7r6cbw9iowq1anvy19aaore7agt1j4 @f,1 \
et8aeop63ggwcw7s1j6v62uexb876v5yh4ogcm4gs8q8zg0ej595ue7zaxwgkugsmrdh591n43owmqslau0bp13r201nri82xahn63o3b8fbpto1s \
412oul5cc5607uu0enl3cxsol27ei2xbjmghtscwz6n6v5l50ay9yvajxejg7qpr24cmh5m6n3h5pszy9qh8g9lvrjz2lmtgmews1fwmqcd8jowtdfvb \
a3j908cwnz0i0pmpw0jsv4stcrbvgsd48gx8730wiazvs71oqgyxe2o0c7l6momneid5jgb8mh55ib4h2t7oybpfgjelytebmb3ldblvjzfkdl9000yygsjk @88,6 -8rwmnp 0 -5uyvj ntc74 \
-4dybbv @88,7 -37m2n9 0 -gk8uh @a,1 sei6r @88,5 0 1 @88,4 3o98g7 @e,1 @88,4 @ns,8 1rwb7pjnz2zxpn 1bm1zbbsm9czy8 @ns,2 obzfu1 @16,3 57 4g 5v 5k 97 b4 \
@106,4 @c,2 n 14 30 1 @106,3 7w1tcv @7q,2 @75,2 3 1 @6,2 9 @nv,2 53p46p @7k,2 2t @zo,2 @8q,3 o4adh @o,2 9m15b @c,2 3b5vd 0 1 145bl1 @9,2 bes2j @9,2 \
19n32v @l,2 jkehn @x,1 4 2jtdu5 @c,2 2jucav 0 2 1 @3,3 @8h,a 3 @nv,6 3 0 @gp,4 4 @h1,2 3186q 0 1 7gfdc 7qcud 1 4 1i4hwj 1 g @o,2 9 0 @wi,7 @nj,1n e 1 \
gjdgxu @9,5 5ighna 1 4 89oqgx @yr,4 25mre9 @9,2 1oev3u 2r88tn 1 m @c,2 8 0 1 3 @c,2 1 @c,2 2 @c,2 @u,3 @10,4 @9,3 @1i,6 @1f,6 @2o,13 @np,2 p @o1,2 gjdgv5 \
0 1 7 @o4,2 @pj,3 @od,4 @15c,1a tr1ezn @7q,1 6o81 @lq,1 27c6hp @83,1 8hc9b @dq,1 11n7cf @8,1 4w7ap @6,1 -7pvuv @4,1 o 9 @c,1 g5feew i -atwtpqv1 jxt8glq8 \
r 1tt0oj46jl41 3pjvjoc06jgg 19 6zefyhwtw9aw96j2y2di9075jy5mwr 8p9s7xc52j4o10r82icjy9htwwpn1fk j x9jgoh0i3471l jy94jfi0i5k1s s 9c6gx8l48js8i6ivr \
3pmtzfng3zlhx7s3k 1a -33pw4tnrugc32mylez6umiwqsulg73pz7fn3 8pgpw1hzenfrfpf7dsrh9bwym8juje2txr0g t krfn5kao79vm5enocdv9ryh 6ezkal1nptx6qek7xmh7583a 12 \
-pr8nr15v67e9stpwxiio 1wz0i68qqkbk00wbbia5j 1b gzkkd6h0tauw1ejjr3ccp403y5rkueydgozhvpeboxr u3nggsuemuesz9wmhvt6272czz9nvow5j6owvgf6oog 1k \
-qb134oqjielgrv2rppfk @6,1 13 -2cv1mipdti5sv97nbgxhrkp65df9vo791jwg 9zpwk198valcuwmwfkli4d3tawn121movynt 1c \
spfh9dxxw4dgp5buljaam08ugcqoddcxk7qf82aytpwym8018j5sw0 166tm2usla4n7esnur585qa2bjwbom96krf4mjj3ci4wdncyt3zztih 1l i3xsgzhyvxqrz6bztafpbpdzgyklffo8kxs \
@6,1 23 -7rmas8jy3nni4prmj1gikqdxf10jjmxnbm68 0 1d ziop2x9cz5tzki3esciplnxhxfeqndzta6t0ag0nojgspizrsk6r1zxs8y4nvun \
7or7jisoujyl429c9p0fgtbx8yyntaiqja17zodybigy8o0tyz8hb2h1wher8gcg 1m -xtvh3au0ygo32rdsu4racf75gagx0bp0hehysbnk 4ej9vw395g6knc8onlu5utpfqgw2oecmajzhz4ga7 \
24 -vg2ivky2lum5io4iq3x5zld9wlgo4sxosvcj320w 0 1n ax0kiwmays4x071t5ck87g6a0ib6sfd6f6v3kp7jd8rmoigmlj17ypoc0y6bxqt1v1wbfvlubmk20x9a7ui3wwrlqxrls \
x3qkqeipzg0ssjvg08uuksmyvfycimm4j017j4wptx9q6zyjwuzp9t779cpc1zmwnxx070yfn6edpz4kkat58nhgbbrwl 1w \
-ksby8uiz7zuele9by2itf7b0nuuc9aeizngb4ptptbguuadhrrt2i0m45h1bmz29jhf4hoctpy14nlcnvopkq227pvny8 0 25 \
-9z5hw8pkm4gwziga9lhykx7etqkq4s4if16hzv2zlzlyjse6qaj76s48b8ciitm5yxuptyw6n5e00ds8o7nyvvqw3k 0 1x \
-2elhhy1qybvu4ho0ye579ixmmhvrv0rqelf6jw2qud4e5m10k8i6dq8r6h5adcltq28z2o7pjekp8e1a43mwjmmkx9ua1sqeo94u2 \
2ynk6rdje17kf70zm3hut1fkx341ixi3uho4x61jalj8spq62s1xa0442je7m7po1gqntxykdcbttldh8u8sqa01uzgafzrmb2eod 26 \
2a35udafdgwujj4u4nuekhb9ddj5hbyz4twyilqehqzf1vaf0mbh6m0m7gj9x8rltmm64xhsj5op3adt5e11lritm5mztb3mdex34 0 27 \
-37b2m2uhu35rnln5zbn3ormrapw5qb9uld47c58d2ymbdbcdil45zwuwhrdahlnba2lg0oy82fcb2g92b4v33mb6dgpszr0u6bqv7hxx2io \
5r1f5zhdq839sp4mwtvxrhsuhtv6bh3q9r4qvrczf8yibgru1j0hl1hq2y4psu78u81y6trrizda9a0f02u5a8pw3zp41hkumjf5vx4su6b 20ofav 117lb4 g5s9sp5ladv @1v,1 @18,1 \
bbcxrldm5iptfk9z70v0g @11,1 2enw0awgby8b8s8j5smu33xu1tyehwd3uelts @u,1 15b9xo891jkg0dr0usaykqazrehj0rpeuqlvwqo60w @q,1 \
8k9fc0kp1nktzkbl6465dy07ke65h96vd1hpd42jd6e32qud1x3vxq5qd9cu0nq67n1hlqqpm03w0yh7ft6a447lesd5a8 @j,1 \
3hr4tv16qzmu9wph04cwepuy96sfekfdhzwozox6m93010nrfpimka6bd0wxtmtj2p0e8s0v153yh0mhy72d7w3pgwtm0lol2dtyezklc \
2pro5tr7hdtjmjv6ti42xzemef3pzf2relt8ozx4q78anex56pz8axpdbe486m9f69sx5823zyp9udq731c8hu485vuuwpaugn65s2n9m8z7 \
7i3q6yha4ju8zux62ik6vofhver0vje4vvsslbg3ikpp7tixwm47pjmpsbxypyseoflfo2c7vhmwxg2fa4p5ila2xusnmh30ytwb7q65fnt70074 \
8sdai4s6hr1dz0pii1zfs5dn2xhd0puz8axoahcf5wlrsk9lfy5f06ff5nbiz922djvdd62hzq9s2xnoi7qvfmloit8t1njtt1rhmury30zm3hpo5p \
luhst38lr60fh98vo6airollbtqa09hz5ayme1274e2w6bmwf3kzlb59hta2iiczc01zd3tarahlexi62ubbvv75iwegkwflwjthrsbxrjluyby0t16eio @11o,4 -c8lpl evu4g -6n1hq1 @2r,1 \
gsvsn 0 -4s3yd ntc74 @11o,4 -63hj7h @b6,1 -2iokbx 0 3kfnff @e,1 xwst1 @dw,1 @du,2 @dy,2 0 @11o,3 @dy,2 @dw,e 13jeb2ckm4c981y9 xzdowe22byizqbk @dw,4 @dm,4 \
@m4,4 15 2s kx m8 @c,2 h 14 1i 0 2cl8z @11o,2 cewzx @1db,2 1dlbl @6,2 4j79 0 2 csaz7 0 2 3cvpv @1e5,8 4xol9 @db,2 ck4hb @ee,2 1gojb 0 1 7mf85 @9,2 5zfzj \
@9,2 2zq19 @5q,1 b 14jn51 @6,2 g7wbf @129,2 1dla7 @6,1 @11o,c d 1 @ma,2 2 0 @ui,4 gjdgwm 0 1 h 0 @la,c 1d @9,6 @u,3 @l,3 8 0 1 bw85bh 0 1 4n5bl2 0 1 f 0 \
@y3,5 @8k,d n @1g2,9 q @ae,2 44ud7j 0 @ah,4 @a5,b oiscf @35,1 -25hf75 @3m,1 -14sbsv 0 38orh @48,1 9m1jh @6,1 ul2v @9i,1 -130l9 @3q,1 k 9 @c,1 789pxs i \
-2ni2idb 37obj0g r 2zpm5u0w8nr byfsytdughs j -41st40biqwx 2ohvb152oz4 s -fxainqxox1o39lz 9z2krh54kmaf30g t 24hbl3ys9j9cfxo52ni8t 64uky2ccaxf1hfc4r2tog 12 \
-5q4f0n5vaqnqzhj4 18igybzz7quaomssl 1k -eymdz2kpwpyzuhvk 0 13 -v9xg5a7buc9aj4c26euhrbmcvqoo54w 9n964v4pt7klupbh7469c4apauqb9rv7 1l \
m8itma585uqmdpe9lw3ke2ek4pcxz4 2qfmzymba9ili22optt9qe99q1c9zxp 23 -431f17syju3otgq4l0sxuzz9f25d6o00 @6,1 1d -3ytruriiya2tkpbk1yfi0vino7najst1eqhn9 \
fwusikx5wiwcnbzpd6ivnb2csbl5zm6hf5r7a 1m -zetwjhke0t4y75blim7k6zdvfhlbge9gim0w 7yfe9agky9g6bnzuol9ftnj6e5skzt38pkvln 24 \
-l8we82yqd7360hqtyip8dy5rux16zg3r4000 0 1n -vs0ozkozr7abe0qymcx4prvfujxj7ngt2u4jw8w0 rfhu3sbnsp738pohh1qidq1ykmo2o3cju7mt8yj8d 1w \
-3dasndpl7zab5goaouhqv0ol3zy5zwvxc65w83zk8e 8dqg75nk9rp5znuhc7j3m6ylkaxctd0u28byxqjvjz 25 -3jaw4b40xhtf2utp4jkbp3zir2dxw2r4okpxqvx0ik 0 1x \
-13z04ita7kg9zlvbatnmteb6mdq50kgb69g724ovymyw2f82lo2m 14bmlnqw4docmtgt97zfg7hnf9vqpj6j1d09vj7roaihuth9mgun 26 \
14vqqt4os11ql2mwm312h0c4kgi4uhkru5zoqtg1anothlizmrk0 0 27 -m7pughudyzoxf68dtm84vbucemibyxxnabu74h0gkzxzq6g96y80v4yqa0k \
17lnncjvorb5uikfdlff2nks0mkygnbck2q3qylgswzvp2fax8mv2oklh6nx 394dh evu4g 6147ftkf27 6n4s3cbox5vk @18,1 9umzm8xial4igb3sw @y,1 \
455bc7lak4owi5fqzo29nhg7mgx42fm68 @u,1 6nafr59r6ka2g992bo0m7zqavzgui4dp63t2io @n,1 7b5z9yky122e6j7lkp0x9l9qz3175oviyfrjf4299ts \
1m2cdwr7di958dmrq8m7ujfc4pqzkxdpz2w2p8y866hzsjes9bb 8c3n0v30ox2p72jxprekfkwyl8dqieyufsgmdlxm20fj6m7k5l34 @f,1 \
2llwnwhcqdjl3hxe5ms8u6dogqt2wprmh5268dg1t5bw6k09t5zyvatm4cyplzwg g3kkrrw16gqt93cjasg8oa89g2dtf6qqy7rg4cy5ool1p2nbuhnbbt8moc1tt2vvhf \
10t22hdq6rxmzjiprupjndz8lqzyl1xobs8mgwnsu39qxz15o9iapb1xwff7qllgvjcpdds @my,4 -h801id @2h,1 zn7zh @2h,1 -1rnx7n @4,2 @2j,1 kx m8 0 1 -d9azh evu4g acunpr \
@a,1 2uyplr 0 2kyowz @my,5 bsqbf @a,1 @1ao,2 @94,2 a2bc3 ilsnk -g7kqmd @8,1 -dppnf ilsnk -764zwnaz4x jh85z99en5 i3zfjw3hj4 0 6pn1mtywzguymkyn \
8y50cpgcbhtbttkw k4x4whwqyekvvqvx 18qp1rj9plh2n53wg fsnov5cjb49rpytf @4,1 5x18nc47cwj4qkpp @7,1 ecmp3f @41,1 @8s,4 @92,4 n 14 @a,4 1n 2s 22 2 21er43",
  "@1u,1 @8n,3 4 vhtbz @ms,2 5q1kxd 0 @8w,7 fiexv @8n,2 efbwl @mj,2 3ruwb 0 1 13fclf @9,2 39x5n @9h,2 gdj9l @1h,1 7 1878rn @v0,2 ad0y9 @13,2 2awzkd @v6,d \
3 1 gjdgxn @7w,4 33uu9m 0 1 dfimn0 0 1 2 3b2ozj 1 6 @f,2 @m4,6 @gs,k w @a5,6 5 0 @l7,4 7toj5n 0 1 8poxq2 0 1 l 0 @ns,4 @i,3 @nm,9 @ig,n q @9w,7 @k7,5 \
1dm4ej @19b,2 h @6,2 @19t,3 5 @i,2 @kj,d @kg,m goz9wx @4z,1 -1wrtn @5a,1 42sopl @4,1 22rjp3 0 3qcyr @5a,1 llio9 @6,1 -1jw9 @i1,1 o 9 1cxk8j cnwzom i \
-5cczpp7 71abto8 r 1oymvd403wf3 5tg0v73793b4 19 r0gnbojn9n8vbf6xr8bmmjg4ixun24xb9 f93fz30jfcle6utsgwlcd4p1gxv1y121a8 j c4t07dxa3k1l 9a1pucxk01rw s \
bnu665dof2vv7v5c1 7o863gq8m9r3o13wg 1a -n8ipsfvk9ef2pggbyqzy9du1anq1bfhmpzsie3 1jpepxn5rdnz1rqmpajwaisxncb4if8pfacd1q8 t gf3q116bpvv5rikkhr1l3r \
7igxpeez3uv3t7v3f9vbny8 12 -49x2o2k8aquknn9y80 mpprjkdrcgn66fuiud 1b jznxit66e4ezujfokt1p7zsqpdj0u7kocsm880ml429cr \
1d8pjqg6qxlrqh2fw1tk0xcjymo4senrqwlkfm890n3l34 1k -89gpurh31svg9gw91c @6,1 13 -ajdim3ypfn8rtzy6540r5x0q0qihkmgdts0 k9fjcoy7hzy3p53bi8z777wzt8f8bxp3tgh 1c \
8s79sp8gcg5iko3itw1hmqc76ybbkoibwvhvlouwf7f8ahcuon0vf0bv0 amgrdq79797bb3c5rso9qlua8ac77t9cjivta355qgkboo7c7u98o4c35 1l \
1v63qk2to2vnlbm7jrjk97y9eycu4acxs00 @6,1 23 -ht8qgu2vax4g3vx151g83hcfx8r77n6d2io 0 1d 1z757wttcsj4jlai8fjkbw0rbrt3zsc7lx3odwnxj8bfquubroqp8pb70nsrfbk1gon \
7sc55lh6jhcjf6dqlde82a3eji5x0geh7o6xeheibr08x568meb1s0cqr23q3cs0uww 1m -4kuece2h1ukdld2e1a004t2w5yg25acvy36qtc0 pv270jfi0z6dz3c88y4vdmakz2k4pguh3xrwe21 \
24 -8t6djbxnsp6l6rk5nx0szr6h7pz9bcq1196zuo0 0 1n 4r9aosbhjwu4l1lxo734zgz5463ttmkdo85twkpd6b6rfk07c53i72b4mxk3u428yp6slmnswc1g8u9po4ru8hgw9hz9mwpd91c0 \
cfaugel6pbyf9ypw7hhwxmefzn36i4abubaqab7354boqinhl5mk9tpgbgvdbs390dm5icyjo7iiramhk200b26ixv1zljbalzfz 1w \
-87taev6763xtvrr0ulucttylz7ffedoyqgukmygqmhvknw9ka79c4vn2h6asycefhzuydk1uk7igzeef5eifb6glrqr9es1q6olc 0 25 \
-2txv7t78uixsjcaqlswk9uodw96ovc54t0f42hyndx1m96jdz036g35sdzzh9enkrhfyplybtk4ngewuvpt4b0tly6zg5qkn4 0 1x \
-o6o2jlhcxu0ru7cjsxkvafooxhzrp44q5yxo4qfy1qfp36w2ghhh2gwyjy3bg1j8rsrazk9xhtaak7wrx2ynrmi2mse6w5owqqzivbdppfy \
vaiolwpi6xx6q28arm8jp9sb1mbepmp1gxzxr3lhjmsuhlmryaxtwnhmu1jxp3zcckeh7cy82z3srr8d60qnjd0kf7a34azhenbuuqg7193 26 \
76q8duyiln5zcvy07cnbh557oebjuvwxhxnh8eq9mcxidr7yqmhmcq3r1nunxvf735o57i8z3fw6xm0prat5edxq40q9fg92jk9tfwb1fk0 \
afi87awi2bb28oqrl7eukf9fojfswjkchnbz9175ujlm5v7lbfn9yvtvm0in8dbs46stqgbeozp9l92se08vugc6t2fd1fntsvrya8tecf1 27 \
-198dhxd3qx670ywl3pyjtld1lforslpvi22is8evvjmufozep46u2qg7x09oefpnwj4gg2aks5wff8pgtcicbbs1r3l63ev89d7rwixvndnwrwrocg0 \
2csw41ujyp81r4npa13ea13u6s1m9eshjftsvtj4v5id00lf8bzxogopk0kexuvavfd0jgt4zxgzxuzp8j98ae8ro8ow09tp9nxopxi1donhosmyu07 izvhix @25,1 1e3uvjxu009l \
bmw1qe6ei6m8 @18,1 2d96rqhvjrgd4r0bchs @11,1 8t45je3gma6z9av7hr78nct81rf5p43lsm4g @u,1 8dl49lof6dm93dh70ifdqg73xsh6jfrf7ppxc37k @q,1 \
3g31xfo1xmdm9dkcokmadajomycowt5vqatc0s7czvdqya4gyecbi6mqx89oa2g4b6gvu0etu7s3rmqbz6uu428eprm5dzudwdxq8 @j,1 \
1b76xqddzwv1hl245w41nibxmat6he3felp487g3utp7sj5vss806aulh40j01eaeih3b7ud0sezdqyfjpv3qwb8fk48jkekwzyrw6ar8bhzcwzk @f,1 \
6lqrh05kglxay2v8rtuby9z0vs82msvh8o4qqx64e786hos5u88x53nl27tkmnh5sg5h1ua88flpihm66y3qdepo8ep7k4tdo3q4v289b7jijkvowc3s2dc \
168joq13ij3fmdxln57k3286lxgxqpvurz0f59qeu1u6ei1hy5qsd7n3xw4ve8gr9k2sdr61b5wdmtesvw0tqlnma5ammzkiwsr9yy95q5dsthdxsyuu5cek1b \
2zdqnil5rnlairtqhe0ol303hf4ga8huv6r3wtm5y20zj2q3zx71627kybv3902nc8d6gvyx5n7dmwiow4owya76plspbrcr4vjelzfxuxnkdf94xbssfz67rdxtds @b2,6 -acunpr 0 -23ssz3 \
@33,1 -nawzd @2z,1 @b2,6 -zn7zh @8,1 r1ud tro8w xyb71 @93,1 @y0,6 @b2,4 4w305 @b2,5 -klim782qu89 q2g0wdu1qbt fz6gti8n18g 0 boqe2nb5ma6lcxwv1 \
bz46077cazzp876rk z2767xxguujs2tql3 1nvku100pizyi4zxts 812ccff74t813a9if 5zk303lo5hzum3lds 2m1mazbr5xlgkvitj @7,1 cibimx @b2,5 @y0,4 n 14 @1m2,4 1n 2s 1j \
2 j32phn @15z,4 4 6mbl9 @168,2 adixnh @168,8 5fg7p @jd,2 ugfn bwo3k 1 ew7yr @f,2 wwvn @6,2 19uq0z @6,2 2v64z @5i,1 7 dfs9b @u,1 4 8x70p @bb,2 18m4t3 \
@y0,2 @1y3,d @an,2 @9,4 @aw,2 1d @9,2 6otpu 6otpv 1 i @f,3 @c,2 3 @6,2 @9k,h w @ka,6 @u,3 9jj2s0 @u,2 6zue4o 0 1 g 0 @175,c @13,b @9e,2 1p @9q,2 44ud72 \
@1iy,5 @9w,4 @9t,a rh50zt @3q,1 -guqz @3j,1 1p41x 5yc1s 1032mz @3k,1 198eq5 @8,1 2ku25 @8,1 -54uil @tl,3 sajjy 9zgbq9 i -8qdnlvjv cbrplao0 r 2fxlxpjl7cdb \
969enr7yqdc0 19 u5zar3lixhmw4aq960wdqc75gqgcxtwj o1u31nks92e0illi2acj6eh7unv5bboqo j 7wnfvofu7dwt 6ed7n9yo8osg s 6kzkio6pass8yagzt 3b22w3xh7r06w4e0w 1a \
-1ablhgn19tf36nps2aglnsjea8qgcvj652dxl9 34d7eal89n07u5sy95aqhgmxy0mqgpr6a69khs t c4n0ipbtpkcrit7hvj5qx2t 38wa5naqt69jy388ttznh4hs 12 -367jzoenw7ssoqd3j4 \
815ob4ahfariqll1mv 1b 2rro4xqgckwa6bjp0fj4a5dfwflfcxwilwnmyc667a96d 4sdwlgfjj38abnt4zredr2h26xptwqc695ltd6zf9iyfk 1k -wmunjaagcjs5ukrkn4 \
2gcqfeb7boaeq4lfhzh 13 -1osyx47gl4ls7ht34r5rmt9ipesb79aaokjk 54re1tm8xur79y2ftcyaegnwaefa01mujvan 1c \
19edg4j8dc1y52dmf0qj71ohwubrgsz440pg6tlpp4tbzzicuwde99y06dc 1pw5lu0fegit3n45vba28w2qhfk8y9sr2y9cgxg7juduoq4o6bxkarp81e1 1l \
82ze97o4os16bxwp65yhkx99djtb77ieydq8 3a1hz5x7pmndncrk3r9wn8n9mn7re11liozsp 23 -2lwfj42b4t863z38oxwtyequ4y91gyfrh3m68 0 1d \
10bacylq348zxmszlf4cb1h6i7voubxfit3evyc33j3zg7as7fahcy050658bwytrg1 53n73of4se02uqtehrv0zlc78x1hc73cpnn40pe9yr0fqk97vnjbvqntcy2mubw470w 1m \
-jl0i9qusrx268ezd8b223o3z5zcjasoi0dsv4qv4 2m4gjsy13tmtb3l26r93yvmpiuey7h0od4yynq7rt 24 -lj2x1p9uka4darkgoe38ia0y9n5t863g8iqcw0sg 0 1n \
l6fykmjkofmwcxnwbnrii43mhxacdo4f1453o6tl0983sh9s719zt0pnisih4l85gxxwu66mtr1ky45w9gu1ej534pq1vwo8y0ow0 \
1szyyc16640c9xqs4nn5vw9qxc8h2olv1alr0tqb3sei5yvk8aedrz4slm3lok0xxhjxdonc8y52vdpxj2gwsr73pne9c0x7a397ih 1w \
-13vgoqsgqy16odpgl41xbow4ij8h99jdz3bavzt2suqwwpumbx102cmdal2lgco2bw3j2lhgayvhymbrm1lm7w2qeug79r8ouqusxs 0 25 \
-d71880ubfncgty8qqxkanjsm22v6b9cz0rwiu1ir4ds7d5au10esyw900mtyww6sl1sskcwvxd3n0f0kjh2uxohgfplhdvtb0g 0 1x \
-1g651fdevy5zut8a2nwfk8gvzheagfww07s9nd90xysfjnnnba3hhd252q3zn7goz0vf9p64jwn2kg6gb8v8y5qp5uuftq1ulvxegk3sn7gb9 \
1ujxaq54h7mlev6s6zr98yyfrxb233u5qggnvxtwhobkpnskxwi2xakomhi860wtv8kjnir5wtropv74x9yd4widna6y1943me6rlfzlput85 26 \
19uvymwp9r5yubowi6mgxnwow9udi85qg0iat68r99nz41lab7ftlm9ohgya78oqjezd761anp3cmljzn35gtggak3vb8d276ea8xm873j56o 0 27 \
-2rp2pk6jbwdlrieeqtpfyjxn7z88n5ti0dxcu0xja0or6zpgvj1sk3viqvy25l50g3tdcd67kjnoktqedqgndlwju5zg9i34ymhit12g017670wdswe8 \
53cbdtrvo25fpk1d0hcalotj5a2c7pejfkpq2f33tgrxzyq06l09qafp38p0rlr2ftd8mt6swn332bcnnpdqcowsmspsmks4bmpwdzvygt27f6wt47jn tycz6r @23,1 1ssgrx6dkfz dre3zmty3k0 \
@18,1 crbsxnltr0eql9dnvgg @11,1 uggafmtgp4xp7r6pzjfx6uoqb5l6qqooa3a4g @u,1 l7wgifk3n1zk6nopsr3ykfowifcdpv6bos1xpsku8 @q,1 \
efbrhopph3mmawppprd38zd8ntg9rlt1zogcsih1bw5d75a4msyuqiz5dyfv83y6nqcyv6ef5a64goo6jnmniwjuj9llnrggc2nyf4 @j,1 \
2qrlm51oa0fmmh3lukhvoftoygt57baoh44rlsht6qc435tmyilpekjciiklaornneiixmk9z1rpfofra6o8aekefo6tingrztox9owtqskpefwu8 @f,1 \
e1n448wumrrq8anblvcfl7na0mtykixucycn7g1spxyn30l4yspef8ql2fdyehvha342g1c2i4ep6tasgi84baoachabyh8os4dockho33piyi3didhgxwcg \
101pqxqksvgzd653vmofj91g9xfuuf81e24dihjqhtnfr1t91691vkximhp0cvhcavxouo174mvmjys2j1hz3d2ypxqlsmsp061tql973dom36cob06nquiksxt \
2kv2nquhu87pqhayphmlt4b9c8y5wxqsok2ayaggnxdfpfrdl436iyi5hxkolykdbptttgerg6n2dotn54gamwmroa5x2cck9zhqtphldzofdqly4pfopgo3ih8nf28 @tl,4 -3gtuj1 @6l,1 \
-8c9wm3 @o,1 -efsj @6s,1 -232h5j @31,1 @tl,4 -bjz5zh @a,1 -67o2c1 0 1xystl @a,1 4q1fxx @6,1 @tl,8 @9j,2 @9h,e vw2i4eqkl3pae1hn qy0dig7ioqzbrg68 @9h,4 \
@97,4 @2,2 5v 5k j 1e @4,2 e9 b4 15 2s 3b 2 qzn89 @98,4 2 pkud ntc74 @1v9,4 745xh @27w,4 @9k,4 4k0yp @l,2 hvl8l 0 1 fqrz @kp,2 na7r @ka,2 432pd @tc,2 \
865eb @f,1 b 2enua7 0 1 17bx41 @9h,d a 1 gjdgxw @7n,b 89oqgy 1 3 @f,3 44ud8h @8b,4 f @9,2 a @9,2 1 eirms 1 89oqd5 @l,2 j @9,2 p @f,2 d 0 1 2 @9,2 3 @f,2 \
@x,3 @13,3 3 @1c,5 @1l,7 @1x,c @3,r 5ighn9 h 1 gjdgxr @l,g @m1,7 @r,1 1 4 @r,2 5 0 @2aw,4 b @i,3 1u5hvr 1 b @i,2 8 @6,2 9748hz @l,2 7c984z 0 1 4 m1tyl 1 \
e @f,3 0 @x,4 a @i,2 7 @x,3 @1c,5 @y9,4 @9,2 @18k,2 b @2x,g @19k,5 @19q,4 @19w,2 5 @6,2 j @19h,2 1d 0 1 4d 0 1 89oqap @c,2 g @i,2 b @r,2 h @i,2 @o,3 7 \
@6,3 0 @1at,16 -r3svn @8w,1 -1s7zjv 0 -10k2sd @8u,1 x2m6t @6,1 ydcd tro8w gnsmh @4,1 -6t2b @c0,1 k 9 @c,1 1nk1ek i -x9b9gz9 21iymeww r g9xe2gmvsf \
n6bf7xkdts j 1j40zmh6n 7vji6xdj4 s -dhh4l7untxi9 167bkds8wsc1s t dovffc0faeyf1p5gihr 11gv0u4vw8vrnlhes62w 12 -55o612lwaq0m6q68 dzgk3kk8i85zo41d 1k \
-4tu1pj1v6je5x79c 0 13 -4kmjamsok1t06p8v617x0toh4qhgwwe8 ctjjy3txtkqt9jixhwecld040khyfaft 1l 331wcf1dbhq532zirfldpb2uuuy251c0 0 23 \
-5ac8knawbb4jgo7eyh715bcao55ybdog 0 1d -1mexfocvgdo8kg77knzdjed3feq94kujcl6d5 am9eycbksfh7wgjl5bwqjv43d40bperkw0336 1m \
-93xfmlhpmzuovp98tkv3mi162ezbhxdoadq8 1rpkhq1xgqkvber9ivzgfb6ok6o1y8glhc0ij 24 -pllod93rj3kgo8cqlxumwaspbyto4tyi4c1s \
5b4ph65se7qly89sknyd9xk1ok05updsg01jl 1n -6x0ujdhbaqh211t80c4sgk70jrsqd8kp9qburpslc 46kbnxaa835in14mmtyb2gyrqw5s9i6qzsajfvspyd 1w \
-1ixvvoz1p7g3db4as3z4yyww9vjf5gg3jhhj370sc0 0 25 -1p45lo4w6nls9guto1twszrcfble3pxgozrcs7m55w 0 1x -3tfti8jmhkdsos0mxoo0gy4r7avnpauoniit96e1uo132tqtcxps \
3dmn46wrkxh8w4s0qgpmdw28welbd79mieof6xd35ynqryr1ydxx 26 16umrh7gl7dq6uh91efr41n1ffnvtuku3ad9jdz5hapwuk7xnw8w \
14jjpeax6z5qyplc8tkjgmoqysv3sef7i4w52b4d1zjwxbl0ngnb 27 -2foldc7ccnyilj04oijyyws1fayniul6q933qdig6vmh9l7fcm4h0jvzq00 \
47w4hnf19xq64zdlbfs6bh42ksdu1fv6vxp8q251oh8ru9oanlgncz3d0un ew0cn @b8,1 6do2ut7 rcyhgv4kbnk @18,1 4gt7p5fvx1hpcwhds @14,1 \
7t5i0nutemjnw1io4ujq5181b6ptjaeps @r,1 2y0jfybpfn701i3xxbu6mlasda803lodnpz8xs @q,1 4vlwneun3djivxahruuzdaihirpfx07ug610w2ngyyo @j,1 \
vrx2wvp06g3v148l6eqodu74h4fk0iesyp5xb98bii4hvi9oo1r7k @f,1 8k0yfv79hl2hc0u2cjg7jmy8hxovnisckl499hqf7p9ptlwydxdr6v9q2bau800 \
6pdyeelqcfkd6x8kf9fcc4bejf7awl3iab08gcozp232mfp1uelgdkyfumno97vbyz g104gvhg5x59yatek1t4xxl7nilq9lnjhurgeuo90jy4mpd8iqcufjlk5jkusahmxw2qdc @nm,4 -8ycmf7 \
@2l,1 9cka5v @2h,1 -165huj 0 4oa52x 0 @et,4 -cpvnyl @a,1 wo2ix @2r,1 59tu7b @4,1 ecbpf9 0 @e9,2 @ny,4 @4,2 5n29 3fgg apbwdb @e,1 -iw5r5f 0 -5zhmi5 @y,1 \
-2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 6sq0oubyy5hwy68 en84al3oa29jsx3 xzm3g7nuqrhkqv4 8s2cm7539uiun1hn 4py2h92b9ptfvqbk 4qb06mazm3kcuow \
@7,1 tuciwx @i,1 @e7,4 @eh,4 1n 2s @a,4 v 1e 1k 2 5rgtpv @1u6,5 1i0kjf @ee,2 2snmx1 0 @9,3 @ee,4 7ecd 4ng5w 1 bl5z7 @eq,2 i9fjx @ek,2 1mtqt ilsnk 1 kl55v \
@ee,2 kl55l 0 7 14anaz 0 4 ifczh @i,2 2k58rz @z0,f @24b,5 2wiuvj @lj,2 w6z9i @w0,2 7 @vr,9 @vo,d z @oy,4 @np,2 cdlo0n @6,2 45rsw7 @bq,5 @np,k @3,3 x \
@1w9,3 7 0 1 gjdgwi 0 @2az,4 6 0 @110,l bn4z7r @3t,1 -2vtwj @4p,1 10a33p @3l,1 1ihtn bwo3k 1gyknj @4,1 11zzap 0 6l2r @3w,1 o 9 @c,1 1fotipq i -73nhec87 \
7z5vzywg r 2dmu0drkpuvz nquk6hyoxou8 19 covz6cmua34cfw9y3dhazi12s5hzk0t 5auzahys5orhtbaav09ggy4hymb9xbi8 j nxdu8gvdxf84z zkcrnbpw2rajc s \
170myg895ktn8qkuil zahen0ctsnj4k1se8 1a -1ih68dnrcc9iom7p8updu3yzbx1jg4a1qrz09zp 2pu3dedfy2o2chylxlqmqchf0gher772suvz0lc t fksjwzauqk038jb2v63hmxex \
47luwig9kbsyed5djdunj9qbk 12 -1m4uatuwp3mezh9kf6tc 53cbe9941udl1ey3p6zd 1b 753o2s87lcuo74u0dm4ltsrs96t3xfuxagtl5um9aj2q1 \
e0cmvsnjdkvauxbnmmnjgtgd0vmvyr7beyrxgh53jmr7s 1k -1rlm02inpx3usonrad6o @6,1 13 -jfv60zsow2654yoy94ceu2t6btznwkthbuwow \
t04abef5jfjbfj8lokokyhpdsulgtrxzprr01 1c 2omrroghadqrtpadq00gvdsccy57fxomvszpkjuj441wz5es1xittzlqps \
3ar1aljhih0y2toe4b5aayr7t882gs9znu37us4j1zszpqsvvka69i5e2t 1l 3jz0cptv924u1ee2svczc1f5bjmiaiw0rtclc @6,1 23 -o1fknwsroe5lzush17qgl4mbb6fo5sypunv9c 0 1d \
1o8zit1gfxlz199kch0srbp6ltx8uamky1msgcibelk13ml40cj2ejmodc4oirhu12lj 4uazt942zae3tqv52g502jw5jm57374ybd94kxy6k4xc7mc2avc87m7ekrwhb4pr6xpc 1m \
-yrb1tr5144seh7ure09hxsymxd3wxdzyuk1m47whs 5a39ws0hlfymzsw9zxciaxp5fi8hzw29zxh036a8n7 24 -1t81qgxn0jwth6l3ynnk505br1ox2vgas5zcinufb4 0 1n \
6rvja508t1fczx9huxa5uksan1y4dhpm5jzrwpp5dfkocxom73dnft42bq4rsd1azqv1ai8rp2o1rsx00vu37hcqhpxu5kzvugw0 \
jeatl7snk1tdmbyt7i90n4xby2z4vgmccoqjk56n7ymu3fgnzrc3pxv9a0pqarstyzyj68dm1y2gvj7nmgfj73dbfsufvst7v7uj 1w \
-bxwxqxt0v9esiq6plo5epzd6vhudnya9wfs6g9n9yw96qa4gh0hnnce4yhtzpo3pr7rmrvvfgc5vcrlmxfdvvb2sfsjarjnb0kqo 0 25 \
-2k161r22ue3zjg78phspaxwy4uvasx9ahytxtkcnu1djsi652w27m89alqdgjn8ls7z1nbunmmgqjlr5k4hbie6pjh4f3vsao 0 1x \
-1jkqs3kzlhtgu8jkkaaxdadlvdx5e75ucn5s4y7hqo3tuvriw6zusg02rqr701p8q09a9rx33g2c7gcndnndgr4ec6tf3uez8ajhqbfds4p0 \
239ws6ttvv5u7hh2uvi0goeazzdifs1uushtjr44udipl9fs8r99d0jn7mev84t5667g926v0viuwljujx880btmywka66fz2ejdnbdoh7bj 26 \
18gmrdgyg1vpk35p2z1g7owhc2psskus6os04zx214luni1i54xo3k9r29cof3fluiagwz9w706ansod2bn08u445rvw81fq1z10rfrzd340 0 27 \
-rqbzzii8gfn5h16aj4enfrijqo8vozfd164n2dmiqlyrcuera01xj6kaw9fn5fqjmwpw2mvgkf25bsy25f3ydkdhcag8igjypmy2kjqbdrc407h3pc \
1g5dfmgh3g3bmipzdpj5vad65w6pu4evn789vaoakzwk0bkkmawl7gmex3e631r22oe0ldl5irxsi0kwxl5x1jjqlbjm0msvfvubvr1cm6ttvqyr0jv puercv @27,1 6egp4x2i0hvf \
1bhp4czxdvdog @18,1 i5jh0ffxjryfj1ygi1hc @11,1 9vi83tsehh2h618q0d8zmrlcyczztfrazba8e8 fu9tqc1gsbvwzeotzs1iwt3gaiphzo6tzsf09iupxl \
3bwydtximq8uchgd4sdst7nr59jbint52cffh8i6d8g @q,1 3rz0iis0ct1tq7cbin3cefg4qrrhra06x5qxvzh7bl3gxk320eesh7pbjdxyqkhsurodjupe354jo3mxw6e7iltb25pl983m78veo \
@j,1 43dczds9g0eb13iw3dk9jdw8kc6774zqry8er5h0s102bgsxc30ljxlrzc91055urjq2fd63e2xs1ug1cypb21wkt8c1psb9yvxdmyt84mssxiio @f,1 \
3yz5oa6wmuhdzabc1xrin2cns5x8lwig3hlunn2m0pz1l58nfm4o1nt399v3bjm5qdka6o9j9lk1upuj8t9wenykrj9kxjup7fgxfrnl9m6t58peq02t2m8 \
24517eu9ie6dk0ovif6w4x25qut1a1g6r29ogn6rwt68xe8qq8ufna88mpz5c5rl8at7c3fjp727cbi1diunq3tpagew5xo5eokczip1gvaa7gdm6lua4kc0f \
5kw5al4uckxtoxj4730qstqr2039rbplq2a7h2sagzecdzzkcm1rkkdk47n6tn2on1emc1d6g88e15cct4e4jxms0lkgmobbcges2p5e06arosl6pchfuk2x52q68 @9k,6 -wo2ix @98,1 -icvjx \
@lf,1 @4,1 @9k,7 -9cka5v 0 1pab9 bwo3k hc787 @37,1 @9k,a 2a73yr @u,1 @9k,1 @k,1 @9k,2 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b \
3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 27xwsp52ui43tbxgt 1q6oalck1x3joaji8 ldsbl5m67wowt1s4 @7,1 2u6bf 1uz9k @9a,4 @4,2 @xc,4 @8,4 v 1e 26 \
1 @1vi,3 hp1m9x @9e,4 4 f10n9 @xl,2 6jbsf @95,2 @8q,4 @i,1 6 @f,3 8ap1p @95,2 1hlm2b @r,2 k816v 0 1 6dqan @xc,2 bgzhx @c,2 ec797 @u,1 7 mevef @2vr,2 \
2lv93l @i,2 irxh3 @6,2 @9q,c @7n,3 8 0 1 sy 0 1 gjdg37 @7q,5 7 @8t,5 @17b,w @3,6 q @x,3 8 0 1 fydhd2 0 1 kzzj3 @1o,1e 4 @bw,2 g9opky 0 1 9orbn 0 @qm,4 \
@10u,9 @1i,t 33ycav @89,1 2xuqf @57,1 2cmgyn @5c,1 276kgp 0 7sn0t @5s,1 1dnfvn @6,1 -awdx @2uo,3 @c,1 1iyzz0y i -2jx3epkn 3e5rxu3k r 2d8km7zkihr \
e7e2ue3yr4g 19 pp2mhrzsy8t30fnkmjyz679xl1f3nbz9r 8tdmo3z638r6kces38sumklzkdvfaz11q8 j dgrk7brqcyn9l k4mkef80032gg s 3be6xnaxlmrt0j79l 2c9g8a3iwumueaftk \
1a -46gel98be6if2qloxe1o7vo03l84bfuh47ubq3r 7gy0o57g216l72mrqmpk850ph5671mavp6qu4n4 t 27dhgfsmft8zh71d6yrkail fgu8sb2jogtbcs6os09c6em 12 \
-1xqlqsv0m3ytt4mr7y8 3znpl7oh7e33qevisjx 1b asaye44pxbwh7qbj3gov1wqjvlvfjaryx69sznt1o4ia9 ha1wwx4b3z9hm8gbny30uu9t4qgepsasjbq15boi3k59s 1k \
-1by8ewj4st89g1cqb28 @6,1 13 -j0mjqes4mis2hr61lej2e27bftm7k9fny8 zd99mxrr4fgsaor0lbvruauk3njgzgrno3 1c \
d39ahunxucmldcy228n1jg9n3nayux4zxanauw0tupqt33kkq62arzk9 ggnkx9ekmqgjyisqh7soseamnxrth3at0gd5puu8i1qdgg21cr480082 1l 198qshsvbq4ytvwi5yw6kq87uv7qgbwsu8 \
bsf37n991h5lfk9073yla3m6p7uhntl7w1 23 -2llrty2v5ikmzi62unonz4k3q5108x1wjk 37r0vjfm3obce2901xt2j49bn8oogbcbyx 1d \
6tbhf0vibmk4bv1c8qjueksaqvohctukvc6ow5c297wgm3onit9mmkktbegzdyun jwwfqq0ohi3o9wt7x3b5ihrczbfvhmu72lajpq7zuedklp1jtb6uwakdc5w12tcg 1m \
-1jctxusskb3e4d8rh5q4t8l3t11gt9004xm7on4 7r81j5j3wdnp03jzw0iz1ad1m3mzavtx5um7dpl 24 -26qexh9pskrajxyu12bga028oyjer29xeekc4xs 0 1n \
2focbfyensg9grxpc2444wgn31gnx2n4yl9tgrxebgv6q3dwn5wo2rr74718ircc3umjfguvqr6o21gyyvnfpx6p0t6m6cwwwe8 \
7onvwb7haraqfqoxi6t9meqe9acyvj4zb186z2bk279bpdjy1rjwwz93iuuhix9tkhml7yke7brft50z7wfrvzfiksdqaa63di9 1w \
-1hgs39rukg87iai86i229cnh46ao48kmekt9tht982hi28kupuzn7mh8jstybsuh022bb7j54djh9qgy89wtn52k6v052b1d9ts \
2k7ymrqhrl3kt8wb629r7gwsr3gbmidnroeqboruoqf3wgincl6myzr16aa5ub39utvj2nisqfx59pobqmt9ant66xgkrfe14i3 25 \
-tfwus7uo9tply06uqyosxyqgefizqrzj6geel7p5ml46oescrtgmpn3lzapg5j821ydmoeom86gi9ekc83ijik27ha1a1og @6,1 1x \
-1u3xhq91sbr1f0b0zo75ld8zida8alx99vhvvdglk7yp0n1a582wkatv2hmyxgjd0mhebkm1kfio7dd9blwkwpbys4d6zvi3dsgdqy7fowx \
2h4nxs4qt86gf2ubf7dqu0oj3hovphl1372djmwqucte17anmuclyssq08tif0lbjhe2q259uyovkb724vfb8njffw5r0el65mxp4e95egm 26 \
prekn1lguv9f8adjgn54704p8x5hfkj6ynq2f9zwvw4za52ou3h29gyjaukf3uqv419s5cfw8r3jtqpbma9a8lm3ghcpzrbi613mo4514w \
18kbyw2dem387jf5plovf0c9jqufuqsijlj6rtgdf6ep0lnbtf6azeed04er7ianrqp1d12mxhcfs5lj2fpnmbrppy2vi7al2tguk74kp8b 27 \
-3mbn8yftrh9hdjeph4a8wntipzkm3iqyyg4gx17we4j36kvukskf0dioefw0gmyn19aithfirrqh7274z6ihp3l36e4kzsgz6ik05qzvy1u2w375ds \
6ty6gfsu7u1dozc7izckmxtyr21jxlpkjly5l0yysqrijf42dz0pqx38y2t50zj6gwokez6b997w6rv6vp3kzqfxwsrv1m6q8luwxej4c0ityeng9f rhhzih",
  "@25,1 922ydoullmzb 1eia24263kfsw @18,1 esmel89u7nf2czrk5j4 @17,1 85siwsxw07wcftyij8mjacu98yj60jxrhts i3irkowl3jvac8anqp89r06frkhmde9tdnft7zp \
2phk3m896t0twmnnj84k8tkty34gov89xw515yww @n,1 dutvs8saeimj9eg4yme1b1tt25mzzeyiqq2rdhu69eayirfabsaj2y54fit2q0e308wff2q3z3eu85l3zf324yqm0wycq00fz7k @g,1 \
2fkxteqafjzb7fir97uiick49r772opgabtagbs9sgjs7zmfxg3hqo8fncp3abqgn0isz9tppykm9uesieibe4c9w422dfrf8dw83awahr4kao0 @f,1 \
it5xjv3v5c1cqfe6aa3js8qx2e0kl260j1i4045vgq28frzci8uzmez56lysyq04ocserron9rarq18s0nxn35vledrdqbgtncu1rsd0l22pygu6rsrxts \
9pzn4k7v0gftu37dh8wpoke3gwfceglftm6pk6qh0d8oyvqk0phe882hqmu9ielmc8x20ivqpu67u0qeid7l7epijpqxgjaudkdg75i3wzz4msgzzgil1dedn \
pyay9f7nel0caj8l3kc5iffo8wvgisrb06ozxawre138zxa3klwxe34et4lc1no7ccjw98pqpy98yeilzlgrbn3ssxxq2rrdfhehmzylh0z0bxvcmd7hh2qb9nfuo @b2,4 -7d63ph @2p,1 -bxz6x9 \
@o,1 -imecb @4,1 -5yzlgn @4,1 e9 b4 0 1 -a7nrb evu4g -8c9wm1 @8,1 8vjtp tro8w 6te2h @bu,1 @b8,2 @bg,2 0 1 @bc,2 @8,2 @be,e gx6t1skfdmiilibf \
emqw50u4oq8v4lj4 @be,4 @b4,4 97 b4 57 4g j 1e kx m8 @zf,4 32 0 @z6,3 54nqn @ak,2 @26k,2 2 42k1h @56,1 @zi,4 mddo9 0 @bh,3 @l4,4 51smx @at,2 bva1l @kv,2 \
229vd @6,2 15u6b @bb,2 7r83h @6,2 3vm1p @c,1 b gszvn @9,2 5929j @2n,1 @c8,3 @1t0,c 8 @33w,d @34n,5 4 0 @kd,4 45 @o,2 89oqbv @f,2 1i 0 @1tr,4 @35e,j @3,3 \
@35h,p b @10,2 i @u,g @1i,5 @1r,3 2 @9,2 3 0 1 9 @9,2 f 0 1 t 0 1 2b 0 1 e818tn 0 1 2bc7ul 0 1 2f 0 1 h @r,2 j @o,2 6 @6,2 @db,6 5 @19,6 @36,9 @z3,1 d \
@29,c @cn,6 @oy,4 @zl,2 @103,4 @zr,3 7clzj 1 13t @9,2 gjdfma 0 1 1p 0 1 a @f,2 5 0 1 1 @11c,2 @10o,6 @10l,4 0 1 2 @9,2 @e5,t -3c6v 5yc1s -2rtbz ntc74 \
-gkxjb @jk,1 k4hh9 @88,1 q4n3 ilsnk 45b7f @89,1 -27vv1 @85,1 k 9 -x5v2m 22r4c3 i -14bmmed 1ug3uqo r 4ct5o5ezmyh 8l2jwm7vp1c j o41qyr1 32x5ixrk s \
-196p7tg54xj1b 6daxk84m0rocg t 1t5kq4ea7bc19f860f9 5k8892m6qw9xd707wds 12 -i69zhy452zitc 1jch4hpsnd1fvt 1k -3m0wnl0fvya8lc arfbvg0kjja36n 13 \
-3bqjy9cpjykldkfi0cus47tsirzc16o 6nesge9f50x17cnk42v5htrqwhr0tg1 1l 1y69g3msgf7hsox3bk7cbwx1jrtjpc0 0 23 -2img2uacm4n8tbi0atkti3an6dy8npc 0 1d \
-xkzsz2ek6veqwxcvx5gsckgldje6rgr8kax 6fe9femp0rv1fdm8lf8snd3ivckevbcxl8dg 1m -xm7vqs61sa12p44wuwdb80zri6cilc7wg0 89ic4do1ba3wowxqh9bb4bp3ovl3ou176q7 24 \
-16nodosbtko8o8wypi9vz12auxgnjj3fgg0 0 1n -180g87ua21i4jtjec818qc9pglzrcf21g9fy4u80 xka5lzvenyxiul5847q2j72rtkhyw3i9u6vu6s85 1w \
-11clzrf5frxepuy8dg57l818vr3ak3hqsgzwgjnvg 2sougtzm7zwskjrfocn67ll8bgphwoaitiknikcof 25 -148u4hhgdrroy1jcb39vfj9eb0c1mxklni5ztrw74 0 1x \
-hjcs16alr1r3jhqrjofilq0xbf4bwgm3dvdw8u2sk0h8zpifcz g3l8er0qcj40zycij6yw24rf054ct6ge1c3af3gtftffbhr2pf 26 \
5h8qtpl3v9x3icdfkb13vedeq50zap6d3z3qv7lupxl085ydxc 5d72sx08s6dcbzg66ebmopl501pg9q5gog13h15lt9t53tx0wh 27 \
-xirieubjq2iaa6sobyoy1fc1lmp0t2vkqg3x1prc3x4lrrda5zc09sa68 1mdffl8so21daap30lrocdcbr65efgh1611nmasmd4gj5mv7nrmfy23iu3 ey82f @1t,1 6xklflz yca7mgvis5c \
fhw5kstmdqbnb 3mg50gs81ptou8 @14,1 468v3j3kgfguf7khk6vh8kd6f2krzkzk 1lukcuno96yrcuek5ct75u9vpu53ptu8eb3d rhurbm9fj4uxnlc024avfkfdvk5xgvmaj0cg @n,1 \
2yavauhlypb30cmdrcihks1kgootw4x5a5koilxy4g @j,1 3jhzapn7avimyn9nnn0c5h5vjqrlcnrhjx2cytvk8vq4zao41gjk \
jgh572xk0ogffkd079844g3x21st5hoe0cjvfljgdhidvmejx7hbcp6a1 14rtf5i4fsrfcrcxgvbcmdm9igty249jaznv4pnughsafr7du0yi49yixy9v5s \
3ecflwv4u5xy9huy8s5s7au3eateb12d5ljx562x7fk6ejitaejyr9yre69623c7 87ns2x033sl921w5mrqfh1z18zjjfwvh6gtglk07jzu6th8nc3hfhqaruk12pjjb5q80 @1mm,4 @p4,2 22kj55 \
@o,1 -240ivn @2h,1 2l7nxf @1lg,3 0 1 -71mgsh @6,1 @yo,2 6hiyl tro8w dv70o9 @e,1 @1d3,2 @1d1,2 0 @1mm,3 @ds,2 6nnf apsw -3dd523 @u,1 -bnqx6t @g,1 @yo,8 \
8pkexq5w53r3k6gz @yo,3 esb343 @16,3 e9 b4 @dq,4 1n @26q,3 @yo,4 1m 2 145n51 tro8w @db,3 4 1daoj @1d5,2 3wixsr @1de,4 1 866wt @z,1 @p1,4 mkhv9 @c,2 21xqfh \
0 1 4wtfb @zf,2 aozmr @de,2 itz3v @dw,2 11nyrl @2kj,2 24nmlj 0 4 2h57wj 0 1 2h5tzd 0 @yr,e @y9,2 4ohj85 0 1 1sllm8 @33n,3 @yo,j 10 @1xc,6 8 0 1 gjdgvd 0 \
1 1g @9,5 @3hd,9 @88,e x 2 @na,2 7 0 1 y3ost 0 1 fl9s3w 0 @zr,a @9k,k 85r7 6uww burk5 @3v,1 a5zf3 @ik,1 l1u77 @48,1 3a8y1 @6j,1 lf20t @46,1 ojtl @6,1 o 9 \
gxz15 7dtlue i -8rocwiv 9ufh4io r 57cyedp5j49 uj1y76hnim8 19 ftdaqhnf9bnfgt4rmsyjxym2g9s216vxl 5x5jnvkpcelcng99zy2b1cpyb9aovehvy8 j 2nkxsy4u4u85 \
2yyjtbt0v7ow s ar6f2fvltqhk8e9fd 97o76hidr4zbjodmo 1a -28ukjuk95hftln3tzh1fgcrv7sdpeid6p795f 4ua8adrrntmm14h806yw44l4aj1fv3dib3da8 t \
4cam41fa8f6d4z129tpbar3 1dsyaxm1r7od371vjlneb81s 12 -2w3i52s5eqlkgjj2tc c1nh0jkxbuwx48lddv 1b 996p7v6a26nbhfdwe33hn6nc3nptnk0387zfxbu5z25s9 \
lqe7jwi8u7qa2wz1l2p0imrnq8e49ceqm3muvk5dzixf4 1k -42g6x1cyb7o3462q2o @6,1 13 -1su1s2zr895gp324ls8n3lub0a3wbtbpyneo 22czvwr064oqgh66nb5apkj1e8lkh8ahs8up \
1c 5pi580bn5dlip2cp47e7geyjy86qh4s3gvs23trcgofoj8sgvx1to4mjk0 77lc2amt3qqbam2zjsy1jqwq8n80xwe229n4s2r4ib2fux2yvufmj89o1h 1l \
ax8nghu0yjvc909ox6e3cf0jqqwxt9e29s0 @6,1 23 -1n7nidqlmhewtuvmn1d6auzex2ocjs229s00 0 1d \
2c49zg1f7mtrqxwyu0vasjqpkhg71tlfmeziui9wmb90lpx07cyjockiz6rkc4j6uju 5l7tijkue3o0dsaown32sea6wq9mlxlp14rc0yai0dgeo3d5oofc3b1yne4e8eh5zgp 1m \
-8cn0v9k2s11yff3izkrs3t9xie6vbmwpbzyfahvk 1dkfmz8sbsxiu80lxcddfhpkrwwip006qhcoad69d 24 -kz28l3n5c36g5rajdad4a4t0flz6upon1ehu8lc0 0 1n \
6ymjh1bmujm3oip03sfd647lvnheu7f8ite92ety8cwdhoimio5zq4egak4xt2yhe9yamjlpztzcfq6rfar0ksfssaec3y4hoiyo0 \
iy4hsavl6ii11oko4g1ads5zdh06s4hxd959xiuu0tgkjrwwddy64f9f2uwinvwbemmd93acoi4fh165vdeiw99rgiueppnzl3487 1w \
-bu1qlbnd784zqzsv5kv7cyv78gluav7773gcv2rw0clsllzapo1fn2nxcc0up224sx5f0l2zy5juiq7sqmocgv3vv6o2xlmmqm0w0 0 25 \
-2qmue8nr33mrlxnj12qfy4mopzanlqewzejcap54831t726pj5gfzev6n9iufbpn02w37rjxfykbg1qoqxopalorfp2157iq68 0 1x \
-7d6kwsm0ayogy238t1equoa2250c5gj2leu61s1xn4gftyam9erlrcf24z5zw6bs1oiuqjf8yymwesqvhnfxf92a7gd2h7xkvii2ejgxsou6 \
9t5zj8or47adx9l4ka0knq2sj6gh6vrnqxeuaagekau8t33999xllda6l5df7p6j9q9zzfpomstgv67a9c51xh41kgmkqpv2igh0wvll1rc7 26 \
6f4496mj6x3x6khuxzjzluboiv1hvqdyxwjlr1cmz7t7n3ugwn2rgphfvyqi65z0atc4tmrt3or1lhf8q2qm6vhw96ayx4mgzf8d1147r400 0 27 \
-evn8amvdzil87bsa2aelvcb47srx50ehmwufrk26qndgf6mctni7tppc8uwlj214fnaez5xnyo8aeds0jgizqjkwtyyluvc5wfty04ef3cpqxtkwsg \
qrf7gaa7kp5kgwb01qs9hftsnrfv0f9ba9gdowiwui5au4lvocehoa32rshd6k0334puoixqwbo9whzahjsgrlqwx1pvip4zev2wn26hiqlqs151yl b2qerl @25,1 k1z7qyowuox 3e47sspym2gw \
@18,1 wra1j29cwhpl1yoglc @11,1 s11dhbzk8dqefo6wka7l32bq8dni0sojusqo 44pawxqczeskio1ts144ah4qbqpk300k7g20v3is3 y5smswica7ze1xu8eymuf6tdu0b07ptn4xhixr4sg \
@q,1 3nrv2bvgu6acmlwdkiij13ocgd1idg4dm17lu9n08t4nr0qgcwttps3eeik190wf9xb5jqdzklsyb1let940usats8qvybdnjpk934 @j,1 \
hzt3a230ttquwea9mhrtebtzet5o5vz99bu220varmf7f54cnf2jnbyde1oki4mw76o9scf26tnccxe1jjutv1ha9u3vt109j3k9fhwubvigyvpc \
6ousv2kjw6ae482r0fp2dcyg5xuyr3tbtkd3f84q7mjbpj5gx33mf2iroy4can00rs6go4qfq2x2h4htmdy46wfq89fgvoa8uprq5rjmdonfp0a9hn9 \
imsq7t5vioqlf74hq8qb330f2ix5n4y38d3rgk0v0kl5fn91gsw87hgse2iy2j7lo70ra1owp4sdh02e6je0gv7mlecfcevqf0ng4ib3ixacuredqt27o1s \
5escaglg4jvcs97ehkg65qhgvvfimgoqfm7bumvlz5sij15wcj0o3p2k2fo8qw6zysmup82wio5o6236joh8xdvgpfe81e5yh7wzx38ayf6fgfjcs2uzm8ll \
dpghzmc2m763l65q1o1ppljn0vm92bzteiviop7kjvelos1qtbayqn5ulycqgofj9grbywxdpqsfufhkay38e8lyjmxm8n3lc25hm9rjey8xfn3gpbs4hepa8mbk @9q,6 @yu,2 -b75e7 0 @4,1 \
@1wc,5 @9q,2 -22kj55 @7e,1 qkns7 @3f,1 ppkb1 @6,1 @9q,a 4vmjqz @e,1 @9q,4 @ng,8 14aj3ajlyu8vhqbwf v3c5aoa0yjru59r4 @ng,2 piqiwx @e,1 @9g,4 @27g,4 @yu,4 \
@c,2 v 1e z 1 @yu,3 91vb6v @27h,5 je43b @19,1 2 2goteb @18q,4 @nd,4 165inp @9e,2 1qu78r @o,2 rbzhv 0 1 1c0j45 @9,2 2roxo1 @9,2 3zk37 ntc74 7 2guzcj \
@1ms,2 1zoeg9 0 1 3zv6pt @3ui,e @yr,3 gjdgvj 0 1 1w @7k,8 @l,5 12 8og7s9 0 1 7ux95c @f,a 14 3muny2 0 1 cwiszm @9,4 7q1nz 16v7k 18t9r @1v,1 300th3 @1r,1 \
2x2vvh 0 24g7uf @6,1 3j6cr ntc74 -14sz 5yc1s o 9 @c,1 66i7vp8 i -dp2ukktf h62lw228 r 1kyg6rxlw9rx pjyldnw7bkzk 19 5cf6fjduea8398npm8paj7olzx6jhvjei1 \
4yf4ikx4wisqe7f4ys4lz42s45wj4fw06bk j 2j7mwnb9s7ihh1 3uwgqb1sjwp9bw s 9dzsnli7xx2cyx2979 5qqva81irvjybh9ta8 1a -nnw9d6330rkht3ha4084ugsmvyjh8sz7dk3d42j3 \
143hrtligrrg9wvfxvtr1ohlfxlecvpmslvbae6m8 t idrkpbsuquuzmmviiozmf5t9 2lgj4z6hg7s8rqeulwm0wjx28 12 -19ir2bkwg7jf29wpqrg2o 1qsg574urwu5yew9u9905 1b \
d2r7eeodxliz5tq0mg50ayvdsxnr2stxm60e497j7ilpkzf i4j08q476dydxvs1fkrx42xri08axxx5dauw6xjqr0q9ge8 1k -iphnxg7nt5irfk17m6s0 @6,1 13 \
-106f1coijtjgghhz7bnjty63i3jad9i99v40 2aqewxaj02bw3f8osgairwcvli47354p4bvz 1c 18qfhsfxyahpmt3s3sh69eh5bvnd69hek3bjhl5qkwbic379zsycyat50k \
1lrijugsqozn3abc57nkn1r4sh9brklixkleacauxzd43fpwb2gf8trrnz 1l 7oduxapg47zochwv6kxsf2hf5lguz270i00 @6,1 23 -1rvpuz4pqd2w4l2pwk4v1s6xbi4f8uxl0l4w 0 1d \
kpk8w30xttpcrnsad2y645firqmkmal2zjfvtmkugr9e6l1ramw54ey0hv00qgxm9z 1j3vh5i87pptt4iy6jyzwfxx02f5i23q0lq51w9kp2h32gg1nulloa5s549tpryu940 1m \
-a93inbf38ze0m4439t4pfc4mzx7p2pq6et26bhuu 1cbbdhp8mqul47h0vvqyh1orygstd56z76786v731 24 -bheitetitdspfzglmfdoaif7sgm9668kttnue5hc 0 1n \
3y6d7hsjukwsc3pns2ss4lqyxnxe83j3fxmaae1td5jupdyqoednso87epw39zx89hqiogzp14bpwothogme9194quy2oxrvwklc0 \
dvikp1yi4svxcflnpmm2kynpmdr1lygfsejt6ww0h8dfwoc2t0om3vj157vc0yey8ohp4ta7kttqup4x2y6vsxrsa0x2burn8snsj 1w \
-7ghmat1uy9p4nrtlczswydxbo0z0wl7ud3zdpn76mw1ukjw94h5uxa4rt67tn2iatjn5pgeqn3l6mrcby3immpwjm8vf4i0j4a9s0 0 25 \
-10h822zudzay3uhti23ktfpjmiigws81e1xiborc3b3x7w1ao3pvbdpsmgv563q30azkalcs639cfh93yggf2fosxkc1ccagw0 0 1x \
-15mh5f9k8mzw2uxtdzyo0rywnudfe39u9du9ojbvrulmsh0wa3qxrvh1vxceovfkc0pkm883513gjfc8e3ie7b0y0unayoh578ln0qqjevi11 \
1jiw3t8ibgsw9o05mk2s9jupwcd3okzww5tub8jzxsafwv2glzi3o9u5krvmnz0rvo6tznapgy5id4r65sfb9x5p9ye2i17x4hkqvw5h2ed3h 26 \
vutduzycl2eqnerc7vkuthdnr69yzlnlg3t6g6nkocc3f5u36jvokwaaufhgg2hwf5ml34f5vhwwqr21eoeuzu40l5zvep7xkkafoxn62oo0 0 27 \
-2rzav6s8v6597aecmk4k4qgpkte6yjcynowee50mvk1tnzc9sl5f5jd5q4zfshmgs8rorn5fvpdabc4h47l0f7q8iv4nu0i1fe11sz7hpsm3rli8a1c \
554fcleclfqe7lmtvim0ljgep4r2ztrqo92aq77h7qvfmqudkcup3qlpcjnw5hcudd7llxq2p6k87s446fqoekb2jkd3x21xhaq7evopc0g3sooejbn 1jmjyxb @27,1 a017d6gqrzij \
14vxr09fiwxkw @18,1 4x926fzbukdwac3brtq0w 6w78qrvl06zoa9q2dcvkbp2msicl9fe3cznx utgu15khg8xfjb9djwtxqteizyf6jca0bda8 \
c2tudfb5opna1v97yxqm9f6zm77caaqssjt1psrr9 1209iyxbvfqj0mn4aqpdwpmjbfw7fzp0njvibt43y8 @q,1 \
1a8lypaw4d5lsfwhro370fgdnrhhshjt9qjaqxvxbn1ib0mmqxlz4ua3jdwy0z5pjdct4560m5e3ap64orojfq9juzq3lb5cen3ls0 @j,1 \
2xf368e9fpm9r98dg9104ehpfrq7vkkegcys1z5xrdzq7vtn1nngsoo5lhsvgypdagdg6f3ut51fi644dm8hy6zgdvpxj5dkt19oa85a4nxev4wsg \
ffda1s71sb76mswhmju1smd83e98zhb80r6w6lmfn8maw8j4p2k3b7t41mzogg2j43mstt683jooncccjb817ox7mp3br65sfw6m8n2401cbe217lyx \
166nwxh4pheyyvobxiid6i47z71iyt5y6902kmgq3l7h9zf4to5wxwpud6m3n32zqmut4c6cw8bagxuvtftfhh6o5fox95rtr78rh50chubz17ivkzvaxwjk \
1g5kyzw83ey39oiavr41cg18ba2xhv94m7tb6hvmsa770dj0iwfoa99l4xtm9f9ro85gcc4lw56kpgwzrxd2rgfqqbkxh5yf464x0epgy2xmym0j9pa2wjozvp \
3wnbh200321gbpc540bkcfdoxvtlru18x9n2s7pnh3eh34i0gfixy785ueklr3b04kf639sztovd9sop9rikxscs6meslsqo39rpe7l80lap6uoycxxp94up9rr668 @1uc,4 -d55op9 @2x,1 \
-2nwk1n @5n,1 zmnul @4,2 @s,1 @v9,4 -4zkkcx @6,1 -44hqh 9awbs 5m7nb3 @c,1 b7ji1 @b8,1 @7r,2 @1uo,4 @7r,2 @7v,2 @7t,e emzegxp81a86g5c5v dthecqsgfcsdecc1s \
@7t,4 @7j,4 @2f7,4 @v9,4 57 4g 15 2s 2f 0 3 @7k,2 92ijzv @6z,2 r @23b,2 a5ox9 @2oc,2 fnvon @248,8 6pu5 @ul,2 3fpp 2dqf4 1 ep93 @hg,2 hzx1 @w0,2 8yadb \
@l,2 w88j @6,1 b 18dwbh @82,2 18e1mb 0 1 1 @8z,1 @v6,c b @gp,3 @q9,6 @3pr,6 w 0 1 gjdgt8 0 1 23 0 @23b,4 @158,6 @fy,n h @uc,2 m @i,d @uc,8 @3ki,4 @c,2 \
@42b,3 1d 0 1 7yziax 0 1 8kdyh3 0 @s3,4 b @42h,5 @1sr,4 @tx,c @3,3 @c,1 f @1v9,9 @1ux,6 5 @f,2 a 0 @vx,4 bh 0 1 gjdgiq @i,3 g3a6r 1 e @1uc,5 @1u6,6 @ti,6 \
@3x,h @3,3 5e1t9n @6b,1 -4f183 tro8w -2r0nh @63,1 mgs49 @6,1 125tp @6p,1 3idwv @4,1 -3ukvh 0 k 9 -b02lw 7utlwl i -a6ojvkv 9z50yio r 4by3h81f23 \
2h3c4nz3w1s j 1nt9sikj 1cr7k9tb4 s -b5nc68v3sr 3ti15jn6kc1s t yxw8ib08yscfgcq6o23 47g1p0ferbhl0d5jrwds 12 -3jm3ln9mx5tq2gw 14p6b5w0bhu7sfx7 1k \
-fyl2j7k59h4mccg 0 13 -13avntdiy5a1z27hjrh99ea97rhw2vi8 de62z22yhrqg84cl00s486ntvfrpadb5 1l 2ml2wxytj2ujv55gmagw7rqw1w02lreo 0 23 \
-63x1vaqmo9dm2wgl87c1gykra4cn75s0 0 1d -9zw9js29moh2m28jypknjcw0v2nnu9d0eeus 11bvetuj6vxrxw9jv86wyy3u7nfmsh8qb3m5h 1m \
-5ggc6lnvb5280l3sb2944p8h6jsrmms4ybr4 0 24 -3hsa4d9jjf1yez3gm8nxj4elga6zb8nf0n40 0 1n -21bfox8fizz1afts16cgv4cuv6orzd2ezjny4074 \
1lc9t13sn8dg9mfwrkujgs05kb1ur5em9978h9bj3 1w -2lb94b6iln38i3pmxkj1cmhm69j39xs4jiaeprsod 6dd384f6kxht2hrn2be5v40m987f0lmh10sxx1a4c 25 \
-4s807qyztfmxjf83t389b2guph7szfo32cp4r6gp ax70dxalkg9yek68ojj4wrghkyn0112iwly6prws 1x -1mgpvdfzznocmrllwdlrvv0x3ofyxgm7g3onive5ogdow8oe7i1 \
1lvhpje8ujleprkac5sdwmt453xkpj6o211qoikjd4llxnfxmwn 26 1l3k0ulx0lc8jum2wgwgsjyu5d78ckzznpsgptt5bwelwcfc16o 0 27 \
-2y8t1mj9r514cznmqlnjthow61q1uwig3g2fzkpm5j3ag0zumxku6z4air 5nr1s2pkl4779njb432aevfpo3n72dfbqhtvao35qg3ls2bus1f0dsap3h gagl yakg ayx79ep 1syolehcl4ao \
@18,1 b26sq38h0i0klhj4 @14,1 7w3of9ljt79pijcj3qxr5vwanjxprqygw @x,1 1jdjqjwhx4wv91ipnepjifibwrv2m06nk6r728 @q,1 \
2565dlbi6s0eazub4b63io7m2kbhnnva23lwplc3ls @j,1 c3ndgkfvl87ezaprtsbscqn086doubd9zo3vpkn3bna5bvwjlqtc @f,1 \
c7pe7r5zip8z0cvl2irdgbypxajiawp0ge0lzxxz1cccmt6rrlnkqrn3bzwlj4 5ushrf6rxp8ufal3cbwswdscte8nitorwm1j84liv5jxyky11y2qo4x5skxdss8r5 \
ec0379vgjfqrdym5zbr7xsm4k7r65i4hx7ypx5g27t21vcgtfovsjqlxr5s3ejvqudmo0 @jm,4 -21fu9l @2l,1 @1s0,2 -butdp @9v,1 4oa52x @ig,3 0 @1ig,3 d8c5nz 0 2j58rv @9a,1 \
fdxxx5 @tc,3 @16w,2 16dcld @2r0,5 1lw639 @u,1 -fd04cf @8,1 -aiw8eb 0 @tc,8 29ppvcv21voeyqz1 16himb9ktfgcyxkw @tc,2 z0jun ilsnk @2r0,8 @tc,4 @a,2 v 1e 1i \
2 jmb1fz @2fy,5 4lig7 @bz,2 ztjp1 0 @bq,7 365kx @bk,2 1tc63f @l,2 4gx9h @jy,2 1fty3 @1iv,2 116r77 @9,2 1uxu7 tro8w 7 1m7qih @jd,2 lgv3r @f,2 2du3hv \
@1s0,h @2nl,3 89oqgh 0 1 @3wq,4 @t9,3 @t6,a 12 @6,4 @2yq,5 e51yd7 @l,2 175r9v @9,2 @u6,4 @10,3 @1su,g x @u9,6 7 0 1 gjdgvy 0 @dh,4 a @9e,5 @98,h 4kl571 \
@3e,1 4v5qb @5z,1 u91d3 @4,1 2bgn6j @3h,1 ru2ud 0 9m5dj @8,1 -ged evu4g o 9 u91d3 ac40lk i -4a8csck5 53rben7k r 5s1efz612v9 rcnasdvfp4w 19 \
4755jgcbm5lz7bep7oxkvru61nmq89pj3d 1ub2ixd8184ngi7yu1j8emu3gp0i8lpcqv4 j 6k3x108mjja2b 6fcqejqbw86m8 s 6dsig5jkvljj9m81t 4s6e2tli62rwg6sxs 1a \
-bqkil49drc0lui0usk1qr3be7jzks6l8qciu3 sspk7g4t6bo549rqf1ep19yvueld4e8ndhaf4 t k3cqi8zuressmdon2m2hf55 bv0b8jw0cxiuzjxds95q6a0g 12 -ho193ydov30f8rzh4hs \
36r4ser7rrnlxdl8vz5v 1b hp0aenv43wjdu7nu2e1u57egxcqqezlkxok4k23im4ygoh 15eoe484xgwv1j45j4kbytvp53mw36m3l2mngtyhx5vx7u8 1k -15gyh76yu8vpd6wagmio @6,1 13 \
-2estam0oxb5afzjr2v19dkfjs4lfgxnniy2o 5iazp0fjs9ak9fao831wyg6q4drnwja0n81d 1c q9eefua2ov24v9yjcjqfioz4s3c6kg22qwbgihk71tg34sr5smago48nk \
u3kfqimso5o8kcdrygvwar3pr6a75arq52lzconkenisogxss7lz03zxv 1l ew3n79913grul0j6prtemcasrqd9taaffuo @6,1 23 -52ku7s2hbp1qgg5s77nc1nx0jq7sezanzqio 0 1d \
n7gt1u3344bm0wk8jbf5iuevi2f2xgsp2tbs9njfom94ci7q8uknm9hfaf1qy8o5erb 2syg185o0pgqls65mk89zarf8xmtowo9hpx7lqpawsry5ul2x44hck88rvrn56g2n1s0 1m \
-3zzytbe4ffapgwmfzlpk65jaqii3k0tvcgezrtvk nbcjs40xjo3g8oyns8nllwtm66ny45va66stf8px 24 -2ivxvqqrizferu6akqzzltod1xaoouczzrha1la8 \
7rs6ldcb6k15ewbjxevv7axve27zddyfe29lt2wn 1n c9241l29vfso4676iq6m9o66u51puf2bp63u5blxmerpbkfw8v4hx59k4se110kwvhl13s2lhjn827fmvhmmnn7s3cbjg816fmyo \
vkhodu4xqs99p37m2a20pn24sdz0tzt0b28vniytkm36ot9adg0pf6xtkeytux1ysa5wpc3oqmdjtdifwfvw8a6vqoqtiuanhltb 1w \
-kpyc0ze93v5ieit3eg82xhep8k73rdq3w02d9qebgf5kv6p8n04l355wzoqmx6nycf9hq20lg4fd4xjke7nxvl1j7538z2b3o5c0 0 25 \
-54q772ag32kk1s3k8k4t0s67mydxdul7495iod15ufmrd3q6ukocu4sthud84ikeij3oap2gnc6za59c5tmk19ndqfzfnwn40 0 1x \
-24k94zicckvwo0m1y9vu458h1rmnrdgwxtn3muawpuwcqvp8s1ix4c56s66d3l99ai10ji7rey6cz3ny73vg6dejao6olkg6g3phgzto9wn \
2vgs3ykdts6j5a8rdm8936mtuxm693p7rctwkrt8j3os18dsumu7ermeup7wguu1olscosq9k3mnclz3xcja2530ey1fok8f3l6t7hycd1o 26 \
5h5m45tae2sm0hzfk9yxunjscy3aee7e18jwi0v30oypuid075e9pssqfy8e3czq4n1pnd23anye8bsuvc3ceoxipqcciij1ohcb9pddc0 \
8mecbvp5hcjlfuqa4uor9jwhksuirb3na2hpqbfplb2c3p5ejwim8av8k3npeki51td22e6soavy1txbs1lu6f918u4b1op9arkfmhv135 27 \
-1hsheao1d6v12sggmmtp3jm36e798e9y10b2fxel2nfoxo3elv7b4nyp6eagsq9pye12xl7bcm3ucai19kh3jsp1yhjzkb6y8xg3fvvkmtyh1nc00 \
2vmkfi2ddwgurph29os671uja4kf75cuazuaiyos3di8dy59400uetlx95g5c43l9et8p4b00rq9q5tdkmwsjuver68kbsk3234t8l1fujfx29nmb 1aii2p @i4,1 d0hoo25macz 2dh0t7pcqk1s \
@18,1 ahw5f17g0w5xfxcp5b0g @11,1 283qrvffbei8hkgz1z4wk99q9juoikgciqoe8 1xy1ncc2sn0acq2vzcpystqguijzuchluikeg9q5r \
mrwgt234vhjoj2j83v7gr1xr54dkvo9ltdf9xfkhs @q,1 7frkinhoiezesqs0e2954d43bnxod5pv4n3vzxd0uqa66g5d66he8djd4ra3kwmfz569h8lf1xcmu6hzaw4ful32rkmum9oxgl4w0 \
pv70zn3gg1msbk6uek29snpgqejk9xaxu7h56yb4rx70b3g7npjuowlpoaz47pif5g3676ke0wnu5hrzc4tij9r3qicx523rwapavhl39f \
18yz1u153clhjh0qijuwe77pahbe16wcao56ez4xc69pcodjtz5e459wshg7c3jf1sbi9ztknvgyeqshpha2snvtaxcd0342pdtbj7mlczgal0g @f,1",
  "86s6da4fnrpoac9smne3lxq7kidz5l58b0r0ofhbimk8p8s5u4zvenk6pelb0lrsadmepeta19moy7cvg1f99vjtnqzit3x61lef1uv772jg5hnj29gqo \
49izktys7a0bkptsclzblwlm9y3ah85d2rw24sryjp2nieknahay96l26na1l1ibjoh4keo1fhnye44cjcbaq0qovktochagjwxlf2sczvqfpt1bfvt8f3r9 \
axnjuq6mouujtewm9al8kg9vx2kdv0ilyg5hpzcezlzlix8r005oe0nr4jrcp5ljdgjf83w1hydl5qcbolsy94m1fe57dl75egm2zulddf7nnsbpwjjypdjotekg @9e,6 -d8c5nz @2x,1 -4yggh5 0 \
-trrcr @t0,5 @1ru,4 10wm1 bwo3k ifpr1 @c,1 @2pc,a 60h8jh @i,1 @9e,1 0 @9e,2 @l7,8 j6ch9wfqly6kmq2l5 @l7,3 qidprx @ak,3 @2pc,6 1n 2s @2g5,4 v 1e 1p 2 \
ax7yzz @3n9,4 4 @3n9,2 2 13d5jv @39a,8 v1d5l @92,2 9w3p7 @9h,2 iac2f @6,2 1i8son 0 1 1jqfdf 0 1 5kn59 @o,1 7 7lfsb 0 4 9a8w5 0 1 2wgbr ilsnk @21e,h @85,2 \
@2xe,3 1zepih 0 1 3j1s49 0 1 2 @21k,2 @2nc,4 @21k,j @3,6 u @6,4 @9k,2 t @x,2 gjdgud @u,2 @47v,4 @f,3 @19,m w 1 89oqgt 1 78jr17 0 1 alzu3 2d1x9y 1 5 @9,2 3 \
gjdgxm 1 @f,3 1 @6,3 @10,d umw5lj @4e,1 4reux @4j,1 10ypz7 0 293rf5 @6,1 l37r 7fx28 ndsmd @4,1 -2tz1z @1qf,3 54tlvz 1ufh91u i -4zx8bijj 6u1bw6sg r \
8fda1jqc8iv 10mctyu41mv4 19 i2csfomv0hparmr3tcydt5udmeiq7f62j anj225zdl3sks70htzz69op0wid151c8ao j omt46d89pp16f oy53gejt3czxs s woxko3wyor57xural \
ikev2o4lc6y7lcni8 1a -578i8potlb2bczm7ntlo90q92kohzsodzpmpgmp cyokxs80b7ps7xghx3jr6fu9sz4f1wx5y2v61a8 t 1q02d8zm4ru8wlr18kz5abwf lqhd5j0xowtul1jnl1hycze8 \
12 -1e4c2cjisc47ng749i4g0 4212v7vieq60aw75smrxn 1b 1azv94cml0hetvmkamm6f99lc2f8sqssox9on3ml5qc57yz 23vmm3nj5lm4w7nfs7ka00020iv3gu7pzwg9nzt4q00rdv4 1k \
-1gw6tgsb1cg9czysqt7gg @6,1 13 -1ik29cz7a8vhm4fu4r1unfl7ogl5z6awgmww 5ra6seqf4g7uj3xd3kdmbs4l6wlgxc2nazht 1c \
33qt0rw9im2btsendpd2242xrflrak8eps2ygt5rrx7lns136fmje1aon0 40q2dpglwq0p7m9lkk59mx8z780npg2kqkda408ngx8hrx72hljeshx9xt 1l \
avbg5cevm335knza05mz91qd94u3ogt4ydc @6,1 23 -4qaup6nl1pfhjo27a80j65ns2j50bp5vffnk 0 1d 8vb0oc5ui5uxqpp2dnshec1hgvzgw27e7388c3gqp4r77i8a65tvz76w4e4sxwdwf \
1hvap6eb3pdt7z5r4cmqhk1igjd1jjl20ytivkq0t97kyvr3bqvdr94wzw6ilahjmp 1m -96hiqg2v0dz5grsutapj4szzme9v8r5f1l37xreo 1a2rj9laq95b9lt3ptcxpfj61pw371vfzsa69abc5 \
24 -9az7wa83bspx7w4sku0jn5xjx0du2d4vdzjw8su8 0 1n w8t0c0sn0vj9pjxqjyu10b1aumbwim0xiygblrsaxvgmbnsm6vh6wszd1oyuywbmiqkxsfnjzvemzmodpz3b0aiigm4psahmeww \
2nnabxdxe4qmbjynmtmqref3zwrl8brbs8fa7i9uit82x3uizc7m0ix3zl38781i9l90zuhudk29abpilwq06ux02yx20nwr80kf 1w \
-1lusijot0wc4wo8pnj896wh2jkwcg008befrxdiui9vzv8vwh01rau1x8c5cxsku1jmmivz13jlvm38q7ppleyglinybihgn6ghs 0 25 \
-d76dspruj1y7amxb95ru5lwn2xmiocajts45002j5l5sqc919thkcjk8nqhfa05npfrmhd3isgt1h2ap9igu106cvmfhqyv4 0 1x \
-1gse09d4ov3owidk9q0z90ms56c78dvr3jtf2g8uzlcj4rh3gjbg2ajwmp0hswhrt9b2h8ulddfmki3dtg6ks50oz43np3lw3crktm2rw8q \
1yqfshb35bqs4a3fp1e0sksmombp3wpvnc7n88f46rqzxdh0j8wxt2ielu9surjgg0jm8mdkne0we9ei3ej38qg53bziiv3flk5l80o9bf7 26 \
183ltz7yvoo7fbh7f60fw079umuqt8hystg3bvtyaqgofjn4dhzmjgr0tvkktrtx77wdt0beuyy17ma8w0g3wbe6z5uf4rwsgzuvjwsybr4 0 27 \
-oax7huak7gbd4rkwljk4i2cy25axawln3jd8xdbv83zwwkvu2pa0rrqk2hd20mq64xw0sqvxssp5i5fnjqmh19jwvi5l8qtu5v5e2tyf135gx0a2o \
1aztegb83qo2fpnuiu2v1xjcpyjvjno8a7wx1vx7drvl6rhjdigyv3fntbrz7b33h6xzmblfxuntsjdb0i6q0ha0xb2fbs8ou8aecuwm7pnq9j3oun x7qmix @25,1 b85w5ky43b8z 1p19dy26qq3uo \
@18,1 hoq92hec0puhyday9asjk @11,1 19vdcbisreyturuf67iw36ti6vs8nxm81c3y8 @u,1 9it3fwfoc4wlg60n5lgeg11fgh69ohiiitdn2jojk @q,1 \
hn09qjrtf08aylcmt07i5mvlymp3hfo2c42dkc9zkmfcm0kfzmsh4pnwqfd1j2hbk6144kyzdposnmanae3cdo1296wmnoaq5lvk @j,1 \
3d42vpfzxufta3bwvu6blyqb4hlkh30jbto2a2bdyk2ihfvjydwpjz6arh1d76558hcvpgj2jvlc7hxzagbc0f4qx28dzbg9bl2yffhbas3mp6o @f,1 \
3qcntlry1ziqvnewo55yfp77xly1mqq12qhvxi6m09mors05d3tp9qp7vmyi0pvtri7z4qxbsbs59cx5qbseqqzia7l9t9icohjeqau2k3r904n82sqi2o \
rxvr6almpwjod3fd9et39ivu0v1ykkjik4635cniyz971okgxr0vg7vncu01qquotz3dn5wq5p580kfgov94zu0khddj2bj55pgkk0nazlb489um99y7l8h \
21g6b8nk47eevrvuwp8aysyiui15nhxufkrguyfu7fakdfnqqfyul27dhdm4t2bfkw3673sbzauylzhhijrz5byhvbb4kqcyaxaiokbrg80m7cnab9r5b84ndbsw @1qf,4 @v6,4 -s1o15 @v6,3 \
@vi,4 @v6,4 4ocm9z @c,1 11wzcb @3jf,9 @a1,2 @9z,e gvqr8x294f95tti55 @9z,5 @9p,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0296Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0296Rows : Rows :=
  SourceModel.build half0296Geometry HalfCapacityData.lines
def half0296 : Input :=
  mkInput 98 2 .bound
    (185424639161639542730670658375411930695729953709168397472581618403726876129605513 /
      1360936996289436909609860417256430435034393650220633099250000000000000000000000000)
    half0296Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0297Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0297Rows : Rows :=
  SourceModel.build half0297Geometry HalfCapacityData.lines
def half0297 : Input :=
  mkInput 99 0 .bound
    (13785718307141405465885983353237286261028093 / 62499999812499999750000000000000000000000000)
    half0297Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0298Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0298Rows : Rows :=
  SourceModel.build half0298Geometry HalfCapacityData.lines
def half0298 : Input :=
  mkInput 99 1 .bound
    (21654938272141217927825504493226638985692887273681015903581379 / 147128324805952316265158695603488285125000000000000000000000000)
    half0298Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0299Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0299Rows : Rows :=
  SourceModel.build half0299Geometry HalfCapacityData.lines
def half0299 : Input :=
  mkInput 99 2 .bound
    (4712264547727855884116728080632314899633177252820241682518348883222320538835997 /
      34367096140831639619168882328250672563194760509012063125000000000000000000000000)
    half0299Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0300Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0300Rows : Rows :=
  SourceModel.build half0300Geometry HalfCapacityData.lines
def half0300 : Input :=
  mkInput 100 0 .bound
    (358245075434000539452004431407194147198123 / 1562499989062500018750000000000000000000000)
    half0300Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0301Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0301Rows : Rows :=
  SourceModel.build half0301Geometry HalfCapacityData.lines
def half0301 : Input :=
  mkInput 100 1 .bound
    (157996100485316167284036407815484433146032068212728408626919020617814063121868765610841 /
      1135462509532860009666974179273078110516432508294647712832992500000000000000000000000000)
    half0301Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0302Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0302Rows : Rows :=
  SourceModel.build half0302Geometry HalfCapacityData.lines
def half0302 : Input :=
  mkInput 100 2 .bound
    (292576768305839080329626722094672377653733090599000784457248291639025318096657 /
      2270925025878495096969433649454457169396236524778005000000000000000000000000000)
    half0302Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0303Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0303Rows : Rows :=
  SourceModel.build half0303Geometry HalfCapacityData.lines
def half0303 : Input :=
  mkInput 101 0 .bound
    (339415715199753863948346595253867102602901572691183 / 1388888895833333336111111100000000000000000000000000)
    half0303Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0304Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0304Rows : Rows :=
  SourceModel.build half0304Geometry HalfCapacityData.lines
def half0304 : Input :=
  mkInput 101 1 .bound
    (11031490996553607857100171071113520138622437221414642964120203007153156589446730351653 /
      88939179520929844187489235658229564140298468548373586710752500000000000000000000000000)
    half0304Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0305Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0305Rows : Rows :=
  SourceModel.build half0305Geometry HalfCapacityData.lines
def half0305 : Input :=
  mkInput 101 2 .bound
    (1973335552758506686511477284097854677942218772290286564585499944684851141061 /
      17787835975337312738847098087034305176196914414462375000000000000000000000000)
    half0305Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0306Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0306Rows : Rows :=
  SourceModel.build half0306Geometry HalfCapacityData.lines
def half0306 : Input :=
  mkInput 102 0 .bound
    (29894964608484318734057673389920136697345257 / 124999999625000000250000000000000000000000000)
    half0306Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0307Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0307Rows : Rows :=
  SourceModel.build half0307Geometry HalfCapacityData.lines
def half0307 : Input :=
  mkInput 102 1 .bound
    (29925246357073755199369718959756718482803626393470025442728412818858357631536110561431 /
      251994341975967891864552834364983765064178994220391829013798750000000000000000000000000)
    half0307Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0308Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0308Rows : Rows :=
  SourceModel.build half0308Geometry HalfCapacityData.lines
def half0308 : Input :=
  mkInput 102 2 .bound
    (615567167617798800116842116398417334963252193845960795890089150567357 / 7559830327317509550597564439977401899770698125000000000000000000000000)
    half0308Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0309Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0309Rows : Rows :=
  SourceModel.build half0309Geometry HalfCapacityData.lines
def half0309 : Input :=
  mkInput 103 0 .bound
    (39679165489381369049186784030727425845766231637193731 / 166666665666666668499999999000000000000000000000000000)
    half0309Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0310Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0310Rows : Rows :=
  SourceModel.build half0310Geometry HalfCapacityData.lines
def half0310 : Input :=
  mkInput 103 1 .bound
    (651621825971640608172213607520101561101945708231051226431205073451417843976163 /
      5039886864718792160885017491724762759907393683944805000000000000000000000000000)
    half0310Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0311Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0311Rows : Rows :=
  SourceModel.build half0311Geometry HalfCapacityData.lines
def half0311 : Input :=
  mkInput 103 2 .bound
    (6280258812868310958975972661854485161300849557660353328051443260860741718709 /
      53998787674276409157532061684181804440675596798817250000000000000000000000000)
    half0311Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0296, half0296Geometry⟩,
  ⟨half0297, half0297Geometry⟩,
  ⟨half0298, half0298Geometry⟩,
  ⟨half0299, half0299Geometry⟩,
  ⟨half0300, half0300Geometry⟩,
  ⟨half0301, half0301Geometry⟩,
  ⟨half0302, half0302Geometry⟩,
  ⟨half0303, half0303Geometry⟩,
  ⟨half0304, half0304Geometry⟩,
  ⟨half0305, half0305Geometry⟩,
  ⟨half0306, half0306Geometry⟩,
  ⟨half0307, half0307Geometry⟩,
  ⟨half0308, half0308Geometry⟩,
  ⟨half0309, half0309Geometry⟩,
  ⟨half0310, half0310Geometry⟩,
  ⟨half0311, half0311Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0296_accepted : GramData.Row.Accepts ⟨half0296, half0296Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0296_check : half0296.check = true := half0296_accepted.1
theorem half0296_source_check : SourceModel.check half0296Geometry HalfCapacityData.lines half0296Rows = true := half0296_accepted.2.1
theorem half0296_box_check : SourceModel.checkBox half0296Geometry half0296 = true := half0296_accepted.2.2.1
theorem half0296_geometry_check : SourceModel.checkGeometry half0296Geometry = true := half0296_accepted.2.2.2.1
theorem half0296_role_check : RoleBinding.checkInput PartitionData.boxes half0296 = true := half0296_accepted.2.2.2.2
theorem half0296_source_rows : half0296Rows = SourceModel.build half0296Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0296_source_check

private theorem half0297_accepted : GramData.Row.Accepts ⟨half0297, half0297Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0297_check : half0297.check = true := half0297_accepted.1
theorem half0297_source_check : SourceModel.check half0297Geometry HalfCapacityData.lines half0297Rows = true := half0297_accepted.2.1
theorem half0297_box_check : SourceModel.checkBox half0297Geometry half0297 = true := half0297_accepted.2.2.1
theorem half0297_geometry_check : SourceModel.checkGeometry half0297Geometry = true := half0297_accepted.2.2.2.1
theorem half0297_role_check : RoleBinding.checkInput PartitionData.boxes half0297 = true := half0297_accepted.2.2.2.2
theorem half0297_source_rows : half0297Rows = SourceModel.build half0297Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0297_source_check

private theorem half0298_accepted : GramData.Row.Accepts ⟨half0298, half0298Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0298_check : half0298.check = true := half0298_accepted.1
theorem half0298_source_check : SourceModel.check half0298Geometry HalfCapacityData.lines half0298Rows = true := half0298_accepted.2.1
theorem half0298_box_check : SourceModel.checkBox half0298Geometry half0298 = true := half0298_accepted.2.2.1
theorem half0298_geometry_check : SourceModel.checkGeometry half0298Geometry = true := half0298_accepted.2.2.2.1
theorem half0298_role_check : RoleBinding.checkInput PartitionData.boxes half0298 = true := half0298_accepted.2.2.2.2
theorem half0298_source_rows : half0298Rows = SourceModel.build half0298Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0298_source_check

private theorem half0299_accepted : GramData.Row.Accepts ⟨half0299, half0299Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0299_check : half0299.check = true := half0299_accepted.1
theorem half0299_source_check : SourceModel.check half0299Geometry HalfCapacityData.lines half0299Rows = true := half0299_accepted.2.1
theorem half0299_box_check : SourceModel.checkBox half0299Geometry half0299 = true := half0299_accepted.2.2.1
theorem half0299_geometry_check : SourceModel.checkGeometry half0299Geometry = true := half0299_accepted.2.2.2.1
theorem half0299_role_check : RoleBinding.checkInput PartitionData.boxes half0299 = true := half0299_accepted.2.2.2.2
theorem half0299_source_rows : half0299Rows = SourceModel.build half0299Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0299_source_check

private theorem half0300_accepted : GramData.Row.Accepts ⟨half0300, half0300Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0300_check : half0300.check = true := half0300_accepted.1
theorem half0300_source_check : SourceModel.check half0300Geometry HalfCapacityData.lines half0300Rows = true := half0300_accepted.2.1
theorem half0300_box_check : SourceModel.checkBox half0300Geometry half0300 = true := half0300_accepted.2.2.1
theorem half0300_geometry_check : SourceModel.checkGeometry half0300Geometry = true := half0300_accepted.2.2.2.1
theorem half0300_role_check : RoleBinding.checkInput PartitionData.boxes half0300 = true := half0300_accepted.2.2.2.2
theorem half0300_source_rows : half0300Rows = SourceModel.build half0300Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0300_source_check

private theorem half0301_accepted : GramData.Row.Accepts ⟨half0301, half0301Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0301_check : half0301.check = true := half0301_accepted.1
theorem half0301_source_check : SourceModel.check half0301Geometry HalfCapacityData.lines half0301Rows = true := half0301_accepted.2.1
theorem half0301_box_check : SourceModel.checkBox half0301Geometry half0301 = true := half0301_accepted.2.2.1
theorem half0301_geometry_check : SourceModel.checkGeometry half0301Geometry = true := half0301_accepted.2.2.2.1
theorem half0301_role_check : RoleBinding.checkInput PartitionData.boxes half0301 = true := half0301_accepted.2.2.2.2
theorem half0301_source_rows : half0301Rows = SourceModel.build half0301Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0301_source_check

private theorem half0302_accepted : GramData.Row.Accepts ⟨half0302, half0302Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0302_check : half0302.check = true := half0302_accepted.1
theorem half0302_source_check : SourceModel.check half0302Geometry HalfCapacityData.lines half0302Rows = true := half0302_accepted.2.1
theorem half0302_box_check : SourceModel.checkBox half0302Geometry half0302 = true := half0302_accepted.2.2.1
theorem half0302_geometry_check : SourceModel.checkGeometry half0302Geometry = true := half0302_accepted.2.2.2.1
theorem half0302_role_check : RoleBinding.checkInput PartitionData.boxes half0302 = true := half0302_accepted.2.2.2.2
theorem half0302_source_rows : half0302Rows = SourceModel.build half0302Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0302_source_check

private theorem half0303_accepted : GramData.Row.Accepts ⟨half0303, half0303Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0303_check : half0303.check = true := half0303_accepted.1
theorem half0303_source_check : SourceModel.check half0303Geometry HalfCapacityData.lines half0303Rows = true := half0303_accepted.2.1
theorem half0303_box_check : SourceModel.checkBox half0303Geometry half0303 = true := half0303_accepted.2.2.1
theorem half0303_geometry_check : SourceModel.checkGeometry half0303Geometry = true := half0303_accepted.2.2.2.1
theorem half0303_role_check : RoleBinding.checkInput PartitionData.boxes half0303 = true := half0303_accepted.2.2.2.2
theorem half0303_source_rows : half0303Rows = SourceModel.build half0303Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0303_source_check

private theorem half0304_accepted : GramData.Row.Accepts ⟨half0304, half0304Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0304_check : half0304.check = true := half0304_accepted.1
theorem half0304_source_check : SourceModel.check half0304Geometry HalfCapacityData.lines half0304Rows = true := half0304_accepted.2.1
theorem half0304_box_check : SourceModel.checkBox half0304Geometry half0304 = true := half0304_accepted.2.2.1
theorem half0304_geometry_check : SourceModel.checkGeometry half0304Geometry = true := half0304_accepted.2.2.2.1
theorem half0304_role_check : RoleBinding.checkInput PartitionData.boxes half0304 = true := half0304_accepted.2.2.2.2
theorem half0304_source_rows : half0304Rows = SourceModel.build half0304Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0304_source_check

private theorem half0305_accepted : GramData.Row.Accepts ⟨half0305, half0305Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0305_check : half0305.check = true := half0305_accepted.1
theorem half0305_source_check : SourceModel.check half0305Geometry HalfCapacityData.lines half0305Rows = true := half0305_accepted.2.1
theorem half0305_box_check : SourceModel.checkBox half0305Geometry half0305 = true := half0305_accepted.2.2.1
theorem half0305_geometry_check : SourceModel.checkGeometry half0305Geometry = true := half0305_accepted.2.2.2.1
theorem half0305_role_check : RoleBinding.checkInput PartitionData.boxes half0305 = true := half0305_accepted.2.2.2.2
theorem half0305_source_rows : half0305Rows = SourceModel.build half0305Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0305_source_check

private theorem half0306_accepted : GramData.Row.Accepts ⟨half0306, half0306Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0306_check : half0306.check = true := half0306_accepted.1
theorem half0306_source_check : SourceModel.check half0306Geometry HalfCapacityData.lines half0306Rows = true := half0306_accepted.2.1
theorem half0306_box_check : SourceModel.checkBox half0306Geometry half0306 = true := half0306_accepted.2.2.1
theorem half0306_geometry_check : SourceModel.checkGeometry half0306Geometry = true := half0306_accepted.2.2.2.1
theorem half0306_role_check : RoleBinding.checkInput PartitionData.boxes half0306 = true := half0306_accepted.2.2.2.2
theorem half0306_source_rows : half0306Rows = SourceModel.build half0306Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0306_source_check

private theorem half0307_accepted : GramData.Row.Accepts ⟨half0307, half0307Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0307_check : half0307.check = true := half0307_accepted.1
theorem half0307_source_check : SourceModel.check half0307Geometry HalfCapacityData.lines half0307Rows = true := half0307_accepted.2.1
theorem half0307_box_check : SourceModel.checkBox half0307Geometry half0307 = true := half0307_accepted.2.2.1
theorem half0307_geometry_check : SourceModel.checkGeometry half0307Geometry = true := half0307_accepted.2.2.2.1
theorem half0307_role_check : RoleBinding.checkInput PartitionData.boxes half0307 = true := half0307_accepted.2.2.2.2
theorem half0307_source_rows : half0307Rows = SourceModel.build half0307Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0307_source_check

private theorem half0308_accepted : GramData.Row.Accepts ⟨half0308, half0308Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0308_check : half0308.check = true := half0308_accepted.1
theorem half0308_source_check : SourceModel.check half0308Geometry HalfCapacityData.lines half0308Rows = true := half0308_accepted.2.1
theorem half0308_box_check : SourceModel.checkBox half0308Geometry half0308 = true := half0308_accepted.2.2.1
theorem half0308_geometry_check : SourceModel.checkGeometry half0308Geometry = true := half0308_accepted.2.2.2.1
theorem half0308_role_check : RoleBinding.checkInput PartitionData.boxes half0308 = true := half0308_accepted.2.2.2.2
theorem half0308_source_rows : half0308Rows = SourceModel.build half0308Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0308_source_check

private theorem half0309_accepted : GramData.Row.Accepts ⟨half0309, half0309Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0309_check : half0309.check = true := half0309_accepted.1
theorem half0309_source_check : SourceModel.check half0309Geometry HalfCapacityData.lines half0309Rows = true := half0309_accepted.2.1
theorem half0309_box_check : SourceModel.checkBox half0309Geometry half0309 = true := half0309_accepted.2.2.1
theorem half0309_geometry_check : SourceModel.checkGeometry half0309Geometry = true := half0309_accepted.2.2.2.1
theorem half0309_role_check : RoleBinding.checkInput PartitionData.boxes half0309 = true := half0309_accepted.2.2.2.2
theorem half0309_source_rows : half0309Rows = SourceModel.build half0309Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0309_source_check

private theorem half0310_accepted : GramData.Row.Accepts ⟨half0310, half0310Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0310_check : half0310.check = true := half0310_accepted.1
theorem half0310_source_check : SourceModel.check half0310Geometry HalfCapacityData.lines half0310Rows = true := half0310_accepted.2.1
theorem half0310_box_check : SourceModel.checkBox half0310Geometry half0310 = true := half0310_accepted.2.2.1
theorem half0310_geometry_check : SourceModel.checkGeometry half0310Geometry = true := half0310_accepted.2.2.2.1
theorem half0310_role_check : RoleBinding.checkInput PartitionData.boxes half0310 = true := half0310_accepted.2.2.2.2
theorem half0310_source_rows : half0310Rows = SourceModel.build half0310Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0310_source_check

private theorem half0311_accepted : GramData.Row.Accepts ⟨half0311, half0311Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0311_check : half0311.check = true := half0311_accepted.1
theorem half0311_source_check : SourceModel.check half0311Geometry HalfCapacityData.lines half0311Rows = true := half0311_accepted.2.1
theorem half0311_box_check : SourceModel.checkBox half0311Geometry half0311 = true := half0311_accepted.2.2.1
theorem half0311_geometry_check : SourceModel.checkGeometry half0311Geometry = true := half0311_accepted.2.2.2.1
theorem half0311_role_check : RoleBinding.checkInput PartitionData.boxes half0311 = true := half0311_accepted.2.2.2.2
theorem half0311_source_rows : half0311Rows = SourceModel.build half0311Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0311_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0296_check, half0297_check, half0298_check, half0299_check, half0300_check, half0301_check, half0302_check, half0303_check, half0304_check,
    half0305_check, half0306_check, half0307_check, half0308_check, half0309_check, half0310_check, half0311_check]

end DiskCovering.N19.Hexagon.GramData.Block017
