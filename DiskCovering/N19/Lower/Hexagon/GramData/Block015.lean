module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block015
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6495, String.intercalate " " [
  "g 3 5 5v 5k 1b 2s fv m8 e9 b4 1 2 29 0 1 gjdgxs 2 v4obln 0 1 2t 0 4 dcg4v 0 2 azpkt 22f6m8 1 1 5yc1s 7 1 0 4 5awhr @l,1 1 22onnj 0 1 6tomp 0 1 ec731 0 \
1 8h38l 89oqgw 1 124wd 117lb4 b 1aqxgp @6,2 1aqldv 0 1 @19,2 3 @x,2 1 1 @9,3 @3,4 3 1 gjdgxm 1 3 0 1 gjdgud @1r,4 1 3 89oqgt @l,5 @i,2 @u,8 19 1 gjdgxr \
@c,9 1 2 @6,3 5ighn9 @6,4 4 0 1 d 0 1 dpsiuh @r,2 2tkxyq 0 1 1b 0 1 h @o,3 1u5hvr 1 5 @f,2 @o,3 @x,4 @9,2 @16,4 @3,p f 1 gjdgxq @c,8 89oqgv @16,4 9 @f,2 \
g @9,2 5wf989 @6,2 5bh3t7 @6,2 d 0 1 b @9,2 3 @o,5 3 @13,3 @9,2 @13,4 @1c,9 @3,a f83ox9 @5h,1 -1a9r2d @5p,1 -1d0273 @4,1 b8svn 3b2ozk 48ebp @6,1 1iu8v \
44ud8g -33777 @8,1 k 9 @c,1 zn73pa i -p8ti2o49 m03hu9q8 r 8fi1wm4yup 1h1yffomh8g j 59xnwar3t 3elm35gjc0 s -4oa7b32ibmj kj1zfsy99lo0 t \
95f185frp0gsiicmodhz s3k2igwot3oh4ew1bo5s 12 -w1c3b76rtecneo0 11r80e025izjjapph 1k -7ulrylhykyvxutc0 0 13 -1bulgnqxrnwjbur4hnbqa7lu4wnu8glc \
ntaqnnam72l7ghekxbdx36v9mu0k725t 1l 9ou1sv1qe16vy81t52nwon37jmji7ncw 0 23 -7zehmij6sz2w0iwug678bu26q3v9hyww 0 1d -3ia4gxjlwbje7qkxszdj0dd5g9zpndzn1j51r \
cvtn03lzdlv49l49ojsjalw0z5qfrf012v3mh 1m -9lcsntf2hqdzkai4des3c6ekxyeecu0oitxc 0 24 -eb6w49auusb00x32v6nx6jwetx9a8sntt6o \
6x7v5yps55u5il0ojmzr0v3rxed4ph701jeb 1n -3mt8cnr68hyr2ajy0xon6r8f6tm0t08sk574npc0 ti3syca0ij1gs2zroq675sz3d4nonsa3s5aekwmqp 1w \
-54qo3h9ifnuleefs7mpe6fq7qcf00iee2hof9h7a1h bh1h9crw77ekix5wrm6es99nb3t7l8zxgy21o4oudq 25 -52i31cio21gief1j1fe5msgsskql6sm6o26mw18hfj 0 1x \
-2l5t196r87rm4ds7xliy84nx0g9vx1zs145cw9llnw2hxj26x66y 3auazeo5aw2ne3jp4zwuodegwbs5cpmy6rx7qknonxjlr42k32r5 26 \
31je6oqy8eijuvzn0h3m0gl3s451wvvkmy1awas6xxr3ecbwk4jk 0 27 -1pmt2loivqvkvjpoi8nplvzjl39hbhvtb0gbkh63d7c0j33bafo3sp6wh9t9 \
3hfwbo4q7hzqev7kt8tx3b3yazywzt2a6b784xny6vbt5o811h9yhv815no1 htljun @1r,1 5im1xwlr wqzh30j7iznk @18,1 1qkvfxw6604t8phc0 @14,1 \
6l79l1lpcrfpvmnspijjxupdk0gqdtqf4 @x,1 axu5atm16gd26tfdxrgfhs7zu8jmeri3tjiw3k 5qiqmody3lpa9gkydt37e4mtnjwlsmhyqh10u2cf6v \
2yje7k5xemeze87ys0zbg0lvf3058al9jyem7i7thj4 @j,1 685dpp0qdwy7vwo8k5vs3beszwegfycuicsxov3vlbl4z80f04fls @f,1 \
9r4nsf27l4g7rdqbjdzha3akiihw2nzhz26v0ou9hqoukni0dcjribhsa5uips00 5s2acir9kv684oyl1q2hrtw0445fii1sir9cno1mgpmv2sapsq3prk434cbrj0aeyxv \
d8iu5ex978ij1szrwguxq2x6ngw7wqz0mug0dfrvevgcqg582xogdiz5qole7elukjln474 3 5 0 1 -als7o1 @2h,1 -1 0 -2tl33d 0 tvd4z @s,1 fv m8 0 1 -254h17 @9f,1 3z2tfd \
@8,1 -1aunmb 0 dbzqtz 0 9 p ycp uv4 1edltz @a,1 6zkp dpts 5n29 3fgg 43onmf @u,1 -1w4hdz @k,1 -aa72k5 @a,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 \
4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts azbleun3qqtd4g6p 5weituluaallolq8 2wtc3xf2nakudswof @7,1 s6q49v @16,3 e9 b4 @bb,4 \
1 2 @a,4 1h 2s 1s 2 viea21 @aq,2 @a2,2 4 3agnt @bh,2 oc5it @4o,1 @b8,7 5l89v @i,2 23ljzn 0 1 8ie65 0 1 3kooh @i,2 9j6t5 @b2,2 3t9xn @6,1 7 3bnqt @i,1 4 \
2kdf1b 0 1 1a68n5 @c,1 4 @b8,d gjdgxn 1 2vr88c 0 1 2qbnc8 3b2ozj 1 3 @9,2 @l,8 1b 1 gjdgxp @at,7 3 0 1 5 @at,5 p46aj 0 1 fu9ale 0 1 l 0 1 9 @i,5 @o,3 \
@u,3 @ak,k o @ch,9 4 @19,5 n 0 1 gjdgvg 0 1 g @1l,e @1i,h gqxe81 @4b,1 -2sojl ilsnk -1a9b 4ng5w 3gknv @fs,1 4i0nh @4d,1 6gd2t @a,1 -mtx 3pyj4 o 9 -2kim \
lq7nx i -pjy2vl77 nue8ketc r inzo6f87wp 2jzplhuxm2o 19 4a675vqq40gwa70lxmhejqqjz36u0b y10cx1dr91xdx70guj39kckj20gvcao j 9egmgdilfssj 125c8v70ptfk s \
2o6y0lwicogjhtn gcpirhujyf35z4 1a -1lx5ryxcpvxw4y1f1c7h3q1zicrs4grwdln 1ifvtcxkevwt5gd714mtu8xf5f7crh93rb4 t 1pztsrbmuqywzbmjw8y05z \
3egb2cra9phzaup4jhcjp94 12 -agtdbi9u5rsp54fohz4 6ciyjks2ch1c1q9l86w7 1b 1cvmf8yqfb3r7nkntm71hjz6dxxkq32hpwarvartee9 \
924mtrjd3acdsg3h2f7pxzoxssrxix90hufofu6b9yw 1k -2fwuhx4gynq5ehi8i328 @6,1 13 -1avkshgw5ww8tuiucun8huunx1ryz1vmpz4 4pzdbovepyz0g5htmb61c98yat6u1fo16ib 1c \
dbxhvribk9vl4994rwahu7vgpvk53b6vzhh97m7mzwwwh174rzperk i3woxrhbu36zyz63a7tmnnar6o4ycrppq4995z5oz325w1xl4gtl7j 1l nmlf0nf7536kcbkiojrka2jze83ari8fsw \
e5y3z2m85wx1cghguxi40rquwfki4b03jix 23 -did2zeblrm3chwiolc06wzgc1i9123kpgjk 0 1d 1eoquy55vnz88mkrz12h6ykbsxo24ifr2eyh6d427muioon18hqc3uqsf1491p \
1rmxdc96wkcpcd7lsxw813ul1a94pusuvmbrierm547y9zenha9q5s1tic63wqw 1m -7hdfh1el9br7w21l8vc08bgmokhv7z0t4jdne2o 18lb6frqsv7bw1pky9cgdb9mvaw8llkfbt8k08ep 24 \
-e8y3surl7q4tjg5luipqy0rnbv7dpivapd62ku8 0 1n 3o9rx0zqfmhto74ro4zfznxyo4j0sdu8rmx3kjbicsen1cbbgq57h7b0v925lgch9rm3lgf1k917sl38chtnacxnyaups \
7pua3q8sibu3bo260prjb2mcgd3jwdv0ck8nleol2stnwfkcgfawh6ndrj2a6ioesefnyk8jbl0zlcl58z2b0x36vmhp9 1w \
-66njpis5zxe5d4gudfv5nu4ufi1pstggzpyci2t8x7viwhkb9u83pia663qsqwbiir18oobq1g79idj8f38ck2a7t8zr4 0 25 \
-140vi4sicvseoef9ifze8wbhe9qzvv6jfugn2svirfpblvfc3dirlrt7fp5d84a2xu30l106ryny2gybs4k1pdcm7ls 0 1x \
-9wqvo3ptavo9cs41iy6fr2h05yza63udhb3gveztd47g48pej1zg7gy3rll3g6m097w17h8nr89ij101yv3o3owik3vq88kjlzr77 \
clki7awgqzwlgctd0m3qt08fh74esxk9fb4l4yje2qvy4vhxlofbmsa2infhlt28ij7pxzza1z9xf8lgbkuja3nd5bapd0jhkut2a 26 \
5mcmreae46x86c1atkj9mwypi7xlpmh5umy462saeci2ejvhgsp94mwpcl7jubg4xsqtdufoqruw8dqi4cjd4nd96t0p6h1zmlzb4 \
6as93ng8dhyaq6eoib1vei47qlk7egs4pnkakh9p1dfz2fqysu7nte519bpqswj499luyzzn0zmypmaq5sf9n1toknncoi9qsfej5 27 \
-1ej8ri2pe8f9xhe7nx6yfh96mhcu2kmtmymxojx5713uy9w45zka9upvifirdhmyys6y4a775hpj5f0r7ekulfshjsx3vv17gf7pf0wefqdxc \
2taa1wrq555gj3lild6hxi4y2x9vl24m6jvx6huvop5lvt8bgpzxe5th80zyjapc8j4jnj1u0rzzyn5vzvqdigmpznrp0lrd3bynz6mzxnoez vadx qsi8 uwelky4jh 4zo6ojoz9xc @18,1 \
j8clcujn3lob7nrw4rgg @11,1 a7ji9engo7i2pp963zdt4pvt4u01yx9wu9kw @u,1 131llhmfie7jdxh2osh7de61u9izurdw6f2tjhv5s @q,1 \
5q0x01mf2yr7ys4slhwbwks6jc0d7y712u8yxppvk0cfyq3thinosv85dmvocg2kbb51qnrcolz27pvc69wyaknxnnz3ls @g,1 \
tbgbhz4hcj1eo9ov3xiyov1iwh79istcwgnrfs9ppn4morc3e47s0f49r7r0ac6bw7z06o6948piprpdtwy60vt930y7m3lwjm7oe680 @f,1 \
7z60zos2h2zcy8pwetwcapgy2vappu9lvojsi0tqylinrraqkl1odcgk58wsig7pnk5doic470nl0djtnqcxt250hh8jx9oqftewc3php9r7rwidc \
560jslkhaqn6upoh06lla5r6mtuc8bonr0qb6d562ve39nhcacveynfyz4fyshdskr29yeekrrkmpc3yq8yjhqnix9x4s459cmf7qsxusbqnqxc1cdv \
c0us32bx2a87xw718e6djq1x7dfksi5s6p9xv1sd6h25df3nnjvjy7dv8enupp4onv7qdo48wudk58g9pkc7ll2pfiyqg9ui6ts7u2dkffb6vr1qrb1bntk @a8,6 -3z2tfd @2t,1 -3i663d @4,1 \
-15o1kp @a8,7 1 @a,1 -2o0tmb @a,1 2u4313 @d5,1 @a8,4 0 1 @a8,4 1kallf @c,1 @a8,4 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg \
1mj5w3yxdstvt04x 30mq4ef7r839oku8 268d9h422xsroaa1 17gag5ropafph14w 9k3gry4x423jqh5 @7,1 qpitxf @a8,5 5v 5k 3 5 1 2 @8,2 @c,2 1h 2s 2p 2 2q3589 @9e,2 \
@92,2 3 1 @18,1 3 id2fj5 @9z,2 8f8pp @c,1 7 @ak,3 8brhj @i,2 ot0zp @c,2 1j7tn @a5,2 o2mad @6,2 1ho3cp 0 1 1ho3px 0 7 85m65 0 4 2ct5yj 0 1 2ct7i1 0 2 \
8f8ob @r,1 2 @ab,b 6 @ly,2 @c,8 @1f,2 3 @c,2 3 @6,2 d @6,2 13 0 1 4k7gdl 0 1 5zl07n @2f,3 evu4g 1 n @l,3 @2i,1 1 7 @13,3 @26,2 @x,4 @16,5 @1f,7 @1o,9 \
@3,p f 1 gjdgxu @c,8 89oqgx @a5,4 7 @f,2 5 5ighna 1 11 @6,2 7n3de1 @f,2 196pzz @6,2 1v 0 1 4 2r88tn @o,8 0 1 2 @l,2 1 @u,2 @16,3 @1f,7 @1o,9 @3,s 9 5 \
gjdgxo 1 gjdgwj 0 1 5 44ud8f 1 @9,3 1 5ighn8 1 1 89oqgu 1 1 @9,3 @10,d 3d5wcl @5e,1 -27k9p1 @4s,1 4p3i7 @53,1 142wd5 @4,1 e525 bwo3k y61p @5i,1 -drlph \
@8,1 o 9 5gdd idbc1 i -e5ic5ur z5h8skw r azqu7k0jrq1b ej7u6aew1ou8 19 hxohjv1s3k0mnd6txsq55y6j3retnx 1jqm8gqnfqyd8ic7yyzahwbpk1jtjuv4 j ova6v6fhh4b \
5wnwwmn8ols s 9j2tlvwy26lgposj 17yoo3r097rpxce8 1a -bhyuj5pnn3s7rf7l5n6c6sdsz49rrcxc4zx 9d7nyvs4aryi5cf4duhl8ss86yeksgw9la8 t amfthdg8xsrz74xwc7v7qb \
79mxu9frja34glqn55f49a8 12 -b3m8j3gxcfgcgnxj4 vn1ypzzy6378w7li7 1b 11e33jiru5yzytm90i40zugur7j1r6242z58v87ox 208uwg9snrdzr362fzh9gh03vst6tici5q5yl2ri8 1k \
-e0qvvav1ml5y6w6v4 @6,1 13 -8daodtwvs8enfgjgyonnr0d1swdd3u2bcw 83n4f6ng9ndstquowuaib22wjm671y5ztrb 1c \
e6tu4m1texc0u0k2ghz3kik06698pah98cej0xna88mtp8zqavvxco 17hvyzv2a5ubmkrimv6s2m0y8fireqanj9pzjrhqmr31bre8430zjn5 1l ey1wk09ymbo9kr9o14zhqxe2w6ckvr2by8 \
1kphuyak5vjols7yudw1k5ekbtb7ddn5ysb5 23 -xgyh338h3w6hkl3xojypej1asqplp6esum8 0 1d -1c3px8w6bbhep7k90wmybvy5lxwk478xx0dyerc16ms044zrfqe5pwv142d87tp \
8qse5c06753wug5f9dfk05s4ingxd2ikwsl7xsbfh2kh0qlxbql060429a6rrvk 1m -1y9p1cao4vm6tr51lgq2dr152bg598a92ve0cveo 7nq49ek2ne7kak50be6to2lr2sge9l49iftjvzyz 24 \
-ivm74t2xkzj2n28ywfta186p5nrmqqr6wk4eznk 0 1n xi5cytm4k4uxar3se4m0fqvevpy2763bm722hkjg7xutncde57nfbwzc80dv2gx58mu2hwod2trjjtrlo6n79m49uzrpc \
2x6hvhca0ba1hb989tt51quk9blhupjnk66x4v6i5i61zgns93i3kod4gaf7g7mwkt1ai1jnyotwdky0gxc65jds45nh4h 1w \
-2040mizys4l0rjay07s09wrmunb4t2v379bi44aa8dng75tlen8cac5y414klgursxabtgejp8sm903kl1kf1qwx9zzoxs 0 25 \
-60ljkkg5q338x19ov0kmg6444oudki3pygg8gcrjpe57p4qb3uubongts6ewhpm631f9050sx4wkl7nvlsib2jso0e8 0 1x \
-eu09ljcgxmdxf2arpe1lixfdkxcsocbrmsjunx28a0k3d2yu5z7nygec3cjusoarwua2u5yqbsaodfldiurh1ilp2j8j4pdm3br7k \
gmqkk9bp1ujw3kdyqhlwh21hzgxa5u6uxle6m3hlxx60tzx3hpflo07dii5fw461tivbyti9j9nilh03kd7vs1hbk6qm0q95l8iwd 26 \
h8j420m9ykiblghftih7zqko73gsx0ex21z7fhh34dnhzdoako5dj37ljx40m4rfy9a2r3grsyvyfyqb892xxe1ai5rm24eqesbnk 0 27 \
-76dlvk359j0tfnfb4wabvh52nz9r08m26uiu1yfreja1zdzat8ldg48qbwjutley49mae1om55nui0p02rfkrdlrv8un8bqdpj92xxwzt7uo \
byqzd82y3lm0i24jzyz00hwo9q5wz5mjdvxnney78mn9bmzl1dvoodzl4avjet8yuxx1zo4554e8mwxzwrnwzvdvmkoof3egh61eles9vkw1 35w5gz @25,1 2np5t2znph 8fsxs1ega9s @18,1 \
9cidpu1dyjh2g47j0g @11,1 6tenihij1ef1rn408m869xvm9en7oj26dpfk @u,1 3pz8anhesnouzb47cg6lxbcpm8ra7z3gkra1e92bk @q,1 \
1djhfvqrmh05qrxwiom3fqggz80zfa9ajrjcxqq7lu51n7muslhxb2yyrduk0ekudtav0r5sh4hf0tce6ga3wrg7q2204cg @j,1 \
5js087rgvma9hm0obbompt4uaz4xrjmcv35ljhouhbgghha4o5gn0o3x3jr02d98avepp14d067xflrez5bx1xldux71489w7krhvkyrk @f,1 \
vl8dqsz10b4m763cijebok829ez3ge5prpi1pp7gp3dlrq6zn7ouf40ykfjs51fcj6r9lstsmzh6d39rpbgoqcybxrestsxtroka68fmh8dq3ytc \
ks4ga1ip9laxyiqaz3o5upu67bmce24w6xbj011chvpyxvrzjrqwjx8kftcdma1hoz1x4s4oz5gml283dcz3au9dnv8py2lj7iydbd79oieex9sy5d5 \
19gbe2tz52kqlcnp2monktvobuhplhuu4jeb7p2de0gpnrfrj4v3xoiom604ubujynnzej0kcm39pfalqqao3o36uynup3cys09khcikr7n00n00xd6c6z9c 5v 5k 0 1 -bsy50x @2v,1 -13tajf \
@2r,1 227xnb @4,1 -9smq7 0 e9 b4 0 1 -70n93 bwo3k @85,2 2v616h @e,1 bcgc4b @4,1 @cx,2 9 p 0 1 @cx,2 @d1,2 @cz,e 3insw6cz1xkkv5w9 2ewkwbjdekvey29s @cz,4 \
@cp,4 @2,2 57 4g 2j 5k 97 b4 e9 0 1b 2s 1e 2 afjmb @hq,1 1 @bq,2 2 a3tv3 @md,2 379lgn @d8,4 @n7,4 204hl @an,2 160bz9 @a8,2 2olxd @f,2 2ry3z @9,2 ezwcx \
@9,2 ezwe3 0 b 42oz1 tro8w 1 29hpc9 @x,2 @ct,b 7 @n4,3 4 0 1 agpm8h 0 1 17qdc6 @n7,2 @i,4 @na,4 1d @7h,7 @7t,2 3 0 1 w @85,2 gjdgt7 @f,2 5 @f,3 2r88tm \
@8b,f t @vi,6 3 0 1 6 @vx,2 4xee9b 0 1 6okodz @f,2 f 0 1 2 @w9,d l3ru3 @45,1 -1lsmel @34,1 -5jbual 0 ukykj @3n,1 7iohv @5f,1 plkwf @8,1 -21ryz 0 k 9 @c,1 \
nachns i -9xaeyyr wcdcj0w r w45izc9awvv 1c539ltc74e8 j d5m0xyq1 5aemo6zi6 s -ehh6383t3kl1 2mgw35mt2ifcw t iybnqztwhyifjxek80x 182m5eqvmzfiimzi598g 12 \
-1j8ec93ziimnluc a6f9ytt2rw3r7td 1k -255dcm7afhm756r 0 13 -e8v7fw5zdtov22bipt43xs7pn2f400 1jxwd9miz1g50jrirtus356606psomj 1l \
kbk1botce9e5fhvhr37qhsw4yczk00 0 23 -j69umr64fpygxdj2x2st1mrhtjdkhs 0 1d -4r88ihg6ve9yz4oib5uocyq2qfas7bm6ja8l ri9vdvso5nsqxx57hg79guykspypt8faggjg 1m \
-7edky7es4p4xqbuhv6rik1a6sslyy74wg00 6vkgugy61ey6qhaavd1td7qn76hogb3tm44v 24 -iju7reh0squ7aqc28fmz1k7w9hdqlxpj400 0 1n \
-wxy61770si07ls29hxtmklsgi0dyrvjek6kmio0 2zboqyt2veamnn3ktifdzkciyzrt1v9mp15w9rmov 1w -alul7i1tqafegnaw87km12bkp41e1ajeom0u5q26s \
qtx6qp9puknnwrw7dluhw34qqxy9gteo9ah2fwo7r 25 -agt8avexxvhp7ftjbyzsa43oaj2xgn1jih60lj354 0 1x -7igk66gguppxzh92n4ehmok1upuw0bp9xi4ulcbohibivutycay \
88ycgzugg1mysyq9xtpgd00ee4fz4s82ceiaf02vpug6ho6sprb 26 855biabdxjjoqtb1cmpbvxnmny2q8zucd5y3qccjneye8ysveo0 0 27 \
-kqq6q9rkynjdud2d9nrsiw45rh22kdb83cmdwwpvk8jaxo78fa2uii9fow 10awcnfur8z2chrxlmhms78z7p5vbxw4cvquzmqsvz2fkha1ydk31hze19v 2wsk7h @1v,1 3t3c0513 \
le9g9p1f5ybk @18,1 ude61v7b4elr6dc @14,1 iloputkl7lvm9q46n7jj3nu4uzc1mgw @u,1 1yo82qouife6twra3lwolpxfwmznq4dbs2xkw @n,1 \
cmxbp8bqyvz4p8cw6d6yk4q9ht2iw72aez2j51dssg @j,1 mnehhs4bdw8kjdomt2oyz0x71dct3agwx44rxta3so7ibhpyvkzk @f,1 \
2m06cyzq6eahtnjheramhqqezsskm9jzx6yr4dt3etmpbyzongvlmkpbyf7ojk0 9vwxm4312dmow7hpabjyickjtvhthnosia932pz2atb410ezbqs3f09l85v6hn57wp \
mzfly6rxalfnt4ok3qxqlft53ddejte107z66ocuu2oggs1e4ub2b41qwqzxs8o3zk1wqo @ld,4 -3r09x 2z60w d1ean 1njchs -1milz 5yc1s d1ean @69,1 97 @8q,3 -4n1xeb @y,1 \
16lszn @8,1 -9ap9x 0 4tob6t @31,1 @8i,2 qzd jr4 0 1 2cjd 3fgg 5n29 0 56rg0j @39,1 -4b5xwb @k,1 -1boz5d @w,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 \
123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 30v832hitjdw40w7 1uc3mfxiqwj688e8 pw5sillrohzracxp @7,1 cweyit @u,1 @8g,4 @8q,4 \
1h 2s @a,4 31 5k 26 2 21h155 @16w,4 4 4q0d1 @km,2 7hlqel @w6,4 1 @an,2 6 @f,3 6e5z9 @8n,2 1mqcvz @f,2 24dkj @8q,2 7jqp 4rgu8 1 4knyx @6,2 4knyp 0 7 dxep1 \
@8q,2 l4tyj @k7,2 2ciukb @8w,d @w0,4 3 0 1 22 0 1 3b2oyz @8w,2 @tx,4 @f,2 @tc,k 11 @8k,7 @8t,2 @hd,3 b 0 1 5 1dm4et 1 gjdgsd @9,2 @jv,4 @9q,2 2 @f,3 \
@hy,9 0 @i1,i @3,6 n @9e,7 @9q,2 @165,3 @16e,3 8 0 1 7mbi6g 0 1 nd88z 0 1 j 0 1 6 @at,5 @16w,w @3,3 i2ropx @58,1 -t8uw9 @5y,1 1qlpkv 0 fsu9p @5h,1 xw2t \
ilsnk 31v9f @6r,1 -ztdj @c,1 o 9 @c,1 kfb0k1 i -1xwgc509 35h1739k r 21rbtdoqjiix 4owb3kii648w 19 2smt2uytnmpiyoku68eip1e7agwojkikf \
5uv3c13yqqqaniwqleyoy1q0cs2wtsbgn4 j 65621r4x46chj 1t92csuw5j7i8 s sqqmlnkyzodfl81w5 ashq8vxg6wy6ns0e8 1a -1rs2dsdr64nn48iiqn7g3mbww6fzui0p31m0xtt \
3d972srihp1uopeeahx9fqzx9nl0mmw0pf27fgg t i6zaizoieu87n37s9aix34d 7e3cp14bvb4lc93mlzdxi7wg 12 -8fcr6946yqyhkzswm4g 18oyoka2tzv80b0mink7 1b \
1prnajpmoc8e68iglia4jbkhvpsiz0x24t69dfmsqjz9n 6dzosiyu5puqkd9lr15ildvj49j11ojmc7dxrujtbome8 1k -gff04ju0pm82pie34zk @6,1 13 \
-xqk446nipodc4tr6v2ns52nyzttmrhhplvk 19cb7aj4faew00q0r9gig8u4azhdiz3dh9nd 1c fkmidvayj1nheju7iivanv9ojdmekyk74e6qavsrcurik4uu8v7le2ps \
lg961mlvkm5jrtyk8x648wr05dzoljph3csdn4j7czrmm8k2mmz9swwj 1l bhdt1vr3lcvtq8jz7h8ynyo03pd6asxou8 2dwssz40syw001dawpi0us40ktc2w5v0wpv 23 \
-100kxbyed8hfh8lclnwopc1cnsyyazqs8hs0 @9,1 1d a4e9ks0el1wo2fneqtgnh4k7kdzsxcs20sekowkxfv56nmb7xy893xf3lcqngmcpl \
13ia4wm83yjathxbgyul5sufzrvb8wt8pn8yblazbm626xj55na6ffl69apz965bw2 1m -53awn5o6qy1nqaskkrisx63r7i2wxmp0aro5hdkw sci7yizmalbrw9s3s947p4awggktw2oecrjuafq3 \
24 -3q6xj720toh49oqo57y6t7rmq58kd0glqbbzt5hc 9g62nibvfj3xar9d9f1ekdfmthixyow4s96m3h8p 1n \
gpf10e50iw8newekejuctznu4icdqx3dyg4jq46e3df3b65gtckkb70ih0eunqycd0sbe0ccuufteqf5yrdhqrzinad4t0q1hc \
15a15lwrf6fhvmb1d4r1n9hcm78im0sp1h08dhkiue8tpri0ytkx2apzl3mdvqukn0c7eskrppjchmect7y26lvq9atxoo3d631 1w \
-7bya0opk4782liduonfchismodii36lktz7dbrtozzl9w621jaw3in043bffds9ngtyqk04sua6hl6wjk160ib0mnjs03bzmha8 \
abiaeh6uslvgwkrca6retdc5jt4ni769d923de4plk7ffvi8pe89kohw9wlgxpn5r31up56xfdu4ell7azijngxkbphf60uair9 25 \
-9gl29lkkq85mqm2axkb55mee41ikafitskrsfij1g2o6he31aak8qwtz0y0qk5cyvgmg4nd8hel642hx41wtu4z53ijhcb28 0 1x \
-11smzkrfh7w0tktkgy3cr2psg0oqtn6kdk1241in6msbwir8kpw9gfjy5iik79h46dc6al209po1znkb1dduusfranjlsw6mprdsffwyds3 \
191ige9x3d6ozake9xgjebd9orqwey9os1k24se4ij3fjx7j60gdo0qqvouigcdnaq32arn1ysa3crt0f034na3sb952y25bnr1c1q5zbhe 26 \
jg1oao7bubzcks0grnm5y65wgoltqh6yt86sp4jn5g2l2tslxd1dgvn3icg7ec56iv4xy155l7x9s7labeo09es663jfrw8m879leya9s0 \
mir874yjolchna74yq9p5omudvg7h4ue0s12e7299jprylrl086u0ddfuf9866tnd1j5dtize51odwi7i1kbn1w5mkjh12ntvio0v2znqp 27 \
-1gej8r1odzxf33zdq11lywr1dkgr6fynbchyat6be1dw0qld45mnuuj0rveman1rxvlvjtn6dhg0kd6skxvnqj9qzm6ln2dip8jvg3lmjx8rd3f30g \
2lfzb3ccwfbvgcf0s2aw1neb4u66n31p86dcirxflp8ugiccfp7bky2sqhpjoxtg3aue33sj6d8ferlmp7a1x0xskdn5ykpnfn5hprzuelo61ti74h @1y,1 @23,1 1guqqxgdsyn 1682rw4mjj28 \
@18,1 4mj95hl6f7ltboa1nh8g @y,1 oyievywq9nbm1uyp7kfswo4t92v9i5irgef4 @u,1 aexpyslz225s6gymkjyouoszlmemin7e9cjmg6cjk @n,1 \
4mjwbxacd3ecdinuxeilgx1lwjgy5c089oyvcvmi4y6jqu5b8pri9yi3k0fnggj95xutfdnri3y7q9yibv1iue3uhtt16pwt1on4 @g,1 \
d2f9glze6s40tb6f3rwy6zrjt9edx67cgcwfo0iz4ayycq6nv69e1ym4akb30vke2jg3uow50uq1yw7e1qe3awuixk4na5ez29560g5ggvgydc @f,1 \
74nmb3ccrv8h4kc3e5b8msvsm25xpqbyfjs8kb9h570m0j9glvoognh28qlywzs9p6kiguw3i19b2swdg757y2do13ntc795fqo981gttyw7b63jh8bgg0 \
oh0dobhbg2oo402fnoler7482pyon6yym7dxldl460gw9dnygmf4ywlx65ewpd677jxflfha96fiej2ehnf8m01lj4lazu1omvddiyoc5h8w3u1bdjijpzp0n \
1n5tuh54e6x2gnek0rno3osl1dahn9lik8t7e0nmppp6u35742263vgciccq6hw2aged630fmwlfrq1d63uctdzwc5nrlk3kqk8revmqboxcj14vihxzrhdwqpb2tc @be,6 -16lszn @8n,1 -ph8ql \
@2v,1 -dbbb5 0 @be,6 -d1ean @au,1 -17vvmj @3f,1 4vn4fb @175,3 @be,8 budcf @g,1 @be,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 1hxd4f7p4oqtpprs5 116rtfud3bab61hz4 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 2zm4u5 @18,1 @b4,4 57 4g \
@wx,4 e9 b4 97 @be,3 1y @az,3 1 tqpr45 0 @bh,4 4dvr9 @t,1 2 2wc6f1 @17e,8 8vopz @at,2 ththz @o,2 2ou51 @6,2 12l8kl @6,2 1i5jmj 0 1 1i53bb 0 7 pm311 0 4 \
2rpo7b 0 1 ceaxf",
  "@10,1 @be,c 6 @ab,9 @9n,3 2 @9z,2 11 @f,2 gjdgsj 0 1 t @c,2 j @9,2 @f,3 @kg,6 @ab,v @1r,6 @19,2 7 @6,2 3ndcrb @19,2 xjkfp @ld,2 5 @1f,3 @lj,3 @1r,3 \
@1l,p q 2 @1a5,2 g08vea 0 1 j4lix 0 1 7 @bb,8 @u,b oc90d5 @79,1 -21ycyv @51,1 8hgp1 @6v,1 f40sl @58,1 dm6wl @5p,1 14ihhz @8,1 -6rhod @uu,3 16fbh5 1fg7oxl \
i -f01ey0cv l687apj4 r zwnygv7xv0z 4q6g1gve2i2o 19 5u1l11pfpwc0htiad2atcyv71u1tz8dt3 jo7n8qa97paakbcxfr2hys05v6s7p7t8n4 j l9t5tmi6wwgrl 8k3hmejjtcg74 s \
6t3k3ger9ysf1v4kv 1lbmcivmxwim4bke8 1a -em4ff0l3nbcr46ufqeqhrkdwfz6s94oav3pdt9 m0q9wir4xcpxwpt636iwy2ovyo0nxqviba3qps t 11mhp32evcv6mfejdrvz9qox \
4ucmt69o9x50ibexda46o324 12 -2rwoyjzqh9ph8agcrsk5c 3m5hcj60lu5wvriykm9pj 1b 1xah24kl68hymz9dypvn85kamauka8278hbwt979eh6hta9 \
3cxfzfdxdeehj4xd7r7jjtmn8e2s3obkt8f0vknhh8jyb1s 1k -17a6j4ag9f4o2iuohqrr4 @6,1 13 -sdbqwte6nlbi19yogwx9499zi3yctwvdc8ow \
31ra4p7xq4nokpygl4qpmpyrawd8hgltie5ex 1c 4zv6qsbtybshkuyggtxq2x1ca80mi7h2daan2svw3qqmgof1r99dxjx1vk \
94vcmptmwr795tmbv6eq3kjoolc7ks1shyrsekbkewjlfdw5ezvscngwib 1l 2bx34cbzot8jxican8dlz8hapmbdwh44qhog 10l3dken8pjw6wnhj1kwjknl3msettj9u4psz 23 \
-22cj3v4g8eicn3l6txkb2jdveqdrb2wslps74 @9,1 1d 9z7l1zgs0ti8zjloe1o8fgo0sb96iwgfigketlhgi3q9jhva9pzgtofrhab6bohregr \
1c9c8fdy5g9dasp6arald69s4emrfyyjdvr5jfq3fk0daxxur49yodm7uv5qsya6rh8g 1m -200inkwu3gcn07knj4cu1xixjsf9a7n9o0q5w8iyo \
845w0uruq8mwnfvu96udq7z7fyrgzj7cdtywzggt7 24 -1nzqtx0bchlfh8w8jrg3fnxemvrcyy22rz254okxs 0 1n \
1f7fcor3d0u1emf2ilg9yib7yth8nu2t9kjnb4o2cs87h88uno92nf2nkzkecyq6toajn7m17ivp8rt7p9frit8nzaw5x6f2s4jk \
53nsrgt19l3vl38rxj99xuxltgss8erlohzm9g473kw2jt1gg007y4cisrjkn39lqjnwj6jw93gk7ep2bubwe739r89e3v7cpjq7 1w \
-339g8ebfa6k3rzks9dk0med7vei8qg2ku0khoasaq98cyx88ywa8n7qr6edwonzmz833wrlgbburq1jwsspg621s3vuprsqbqxog 0 25 \
-a2iizkxzaviv6te2sckgrk7pcrfb5b5lj68r9bsl1g4z2hye7s3n7aqd7tpizfwxf2y2q8rrnphwdr5j4k6df5n0j3izwr5ds \
fazeaef3srbmr9qbslrttkstgeecp8at1hyuscclaqo7nf4dc00nud1keampx9st7mzpljnoradom836zizp6l9t9os6blm24n6l 1x \
-1gkybxnrdnw92wreh5fspfnc3eo6qm24hank1bt3agpn6c4a55sozejpqtcwuquwaa3f64vji7xq2tnalpegx8x0enwqjqdxc588iiw5xweo \
1kst5tc0vdf0ejngmpzx03q5n7zier657f93ow4bxo1ckj5hbfarp9goxjdbn96q7rxam2pco9b4oud5gzcb3hnpegmwsikfv04a1gyfz0qt 26 \
1hnzdf9nmygmavvlh1qlxqc14sll9nzh0kizkhkjuy0qemle80pon7r55u45781pcxf991pfljx3e9kvpty6bf73d536dh6gfc80jnc1d91c 0 27 \
-9469kpn6bcf67zel5xzykmu9q5bwsuahnm3gqcfoywqajdcfcdi6ptb0hlx7wt84lo2p5frdj30jx2xzwk7dg6t0u2aa40hhix9awnchibgjbabwn4 \
eakxc71xxwxf0dkr13eo87sbcf83r6t9rqw3ia9subjo4xkx2sekpim2lu5ztwl2eiki8qsqcjmgb5gfknoiunr9m1cd6l1319dm3m5qjsqmvgdo3p @1y,1 @25,1 4bz2e9m1pfj 2yd10x1makao \
@18,1 o9ou7i885qyb4azb3n08w @y,1 i653glwo61xax6nq33wrgrkbn45qf9k9uf9j4 @u,1 1kq3camyqmvu5lwch51asuvevmeq9piy9ox8ro67dc @k,1 \
3z1qxfyln89ou14xkzbpksmj85fzd866d9bx0mvtp7tmh0hgye9n2wyu747kszbxdmmqeprnkabsrhfgtnv33rbfwpv5geunb2rr4 @j,1 \
12rdcjwp16801bx59w41ukkw6jgl9qb1dav0n2vg8ktqj195ldnx6cptsoirpc56x8jl5t0g1md4u58klabda7gocxaraas15fajtqpqk4fosdmo @f,1 \
zymiv4xhf7mnpv2tzckypylaxphuqjmfan1rstjud393lvf5nhyhokyclileef3d8v6yq3y1vsd02xcwo7dsuu2v77lqdcwqgmfp2llnm011rwwvslefb4 \
h4o8b6q1ikkb43bzmjwvkxnamjgq6w66kw9ulqwgj5xkrpay54bnw5p8caabgk5pfueya0rftv8idjoo0oxn81ihx8v837m4g8nfoqac9g3ha3dhmr90dxfgv \
14q2vzrcwgre9m09bhbbng2pfocfec4nzebjb6xl1cemy4u0wwhoi3c7l9qfmjpa6ctmkswf2v6drt55f6k0nlu2joxvf1en62c0jb5y7vxshykkqfzi6xkpojmzeo 57 4g 0 1 -dfy1fx @m,1 \
-1wq4cb @2r,1 27b79z @4,2 @uu,5 -bc2pg1 @8,1 -jwn9p @39,1 m7uv9 @81,1 5lyaip @6,1 @ao,2 @as,2 0 @uu,3 2cjd @aq,f 9ie78kare3w3h5dm9 89i6jiqwqiahcbzsw \
@aq,4 @ag,4 @m4,4 b p @b0,4 2j 5k 35 0 21p7h @1hv,2 4wpy1v 0 1 1bzcj 0 2 3y2kt @4y,1 2 36t83 @1c,1 2 2t00qp @ma,4 @at,4 9ko1 ilsnk 1 143ipv @c,2 15gqz \
@at,2 1hbkj @n1,2 dd967 @9,2 6onhn @2x,1 b g2nrj @bk,2 27i0r7 @9,2 1bz9r 0 @1tf,c 5 @1hm,6 @tf,4 0 1 o 0 1 gjdgex 0 1 g5 0 1 q 0 1 a 0 @1fy,7 @1hm,q @3,9 \
j 1 gjdgxv b @i,c @1c,6 3 0 @xl,4 7 0 1 c 0 1 r 0 1 2m 0 1 bulh0y 0 1 4orzn2 0 1 2z 0 1 u 0 @1ip,4 a @u,5 @1kv,6 @2x,c @30,q 9 1 gjdgxt @2r,g 6 @f,3 \
1i4hwj 1 2 19sq85 @26,4 gjdgma @u,2 3v 0 1 y @2l,5 9 @r,5 @2i,15 @3,c 4pf1tx @85,1 -cp2cp @8a,1 -4sljz ntc74 rv5pf @8h,1 652pv @8s,1 acivv @4,1 -ki9z \
@4,1 k 9 -29ex7 9fc0w i -4mv6v3oz 8kdo2eww r 38mnu14tydo7 6di23tpwonb4 j -24gqfhsln15 rhp9ixsaqo s -2081isryxb78s99 y3l7tf6i447z7k t \
16c7rvv5c7lw29hcbnznolql 35hw9u3yeowdw72cagpitq9s 12 -5x3aeoyufpniud9sutc 124jpgfdj4e06tfkefmt 1k -9nuhgdq68d2j92m9jpc 0 13 \
-toz1ke1as2kfbm0y4x7q21aalqnf3vgsagw 33wbi2ev86opku0pfuui69lklydn0oq0qhzt 1l 12iisi9nabjk4on1861a5h1bkxpm1r2khudc 0 23 \
-14ahbvirois307x7motx80cy3ji9jyp58dmo 0 1d -d8548zaqtz7gx939ig0nxpijde3hs4le92y5zp8w 20vsh6vilwfeqq8rhtudcyt7eiuio7suo2df0hb57 1m \
-3i7qskgsgknm9i6puantfqz5wtq7uwucl9pq2qdc 0 24 -6gbrhlqmzait7nx0ch21hbumgustcyi9x5edtwqo 0 1n -9y1jwrd5ebbogot7j31sfmzona99g931gvt5cy8bcem8 \
k6ilo9o531oedpz8ue2t309m9ttt7ndf76shni24s77xz 1w -nzltl3sncj8nw90eqy9zidb41xpbm2xcnkw9s0f3dr91k 1ojjt0t0f951755xqj68f90suthhfmy49lkdgyi6eclntx 25 \
-nz5ujzb9gkff79nh1vckwlej49l3v7xydhacy5pgwrwoh 0 1x -m3x5brzye7nxzpt7nab2j4xqoqqjcteex214rdexy6gdtk48lqmzbrm \
no5zd9ao1d5pkbgpgy7ujy901zwlo4ndzx2cfxpno2xmnxg8toxwemd 26 naf5wem335qxm0b7j5xrs22x2bkmgtctahntdh9segih5fjdi02rwn4 0 27 \
-ca8sqxatso55v7gjthfjvtnd4slz9399o4w0vcflothlm2rpzit5ucqzrml9x8 nrfn7rr946g9oq8djcmox1ui7jyfvt8njkz852lcwfp36zkop4gjmyr17mkx4v fm0sh 117lb4 uxex7t0c3 \
8nrxfdvss1s @18,1 3zgulpr8ydhjg9kr0wlc @14,1 16kz2gjgl3atgpbau6ybodgmddal3u6njwxds @x,1 ppaipk35j7xbq0y815fm7nh3aa9mwno01i6zjqups @n,1 \
xhcpfxbuwddp6pap8ccorv0wnow634mahn1uy82uorijgg @j,1 24nv79ypq9v4ay5ed2yxapwzee9kbijbr4aa6f5q21o0qs8ouyqm6dkhs @f,1 \
1hyb2u2a3hcmrwe94xibug280kvsoh382d4dd4cxhwftj010j14rholv99f2a18gidc 13hl545kigmiyp2qk7mo3r8dyp24hhwpyie2o48rtawjgea5j8j455hmgiji8mh4lm3y2x \
2i9lfpimqa3s30jotkligkildzr83v0k86mazn97a5ginj5xwdbm6gus2xgrtf3z9048vue874 @op,4 -kd8yml @2p,1 12trkr @2p,1 -4a5esv @4,1 2p2exv @op,5 -8zhmdx @2r,1 e1yhv \
tro8w -2ghjp @bm,1 9s5bz evu4g @op,a 19qwxd @s,1 -7l1kh 7fx28 -2kctp9 @4,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 \
1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 20cfy3bimdfuc902f 16i9gt9q5d58gz30g 494szcu1gd207yxy 5nyd7j8tbbfl51y5 de7bcp @103,9 31 @18t,5 e p 2w 2 3ote4f @od,4 4 \
2ehbh @om,2 37gk3n @18t,4 1 @1j4,2 @103,4 9bn9 @1ay,2 wo8cf @f,2 cd2ij @dh,2 3ufjp @dw,2 p69tf @6,2 cl4sl @1mg,2 f9f5 bwo3k 4 8im05 @g3,1 1 2d952b @103,e \
@ld,3 8 0 1 avq0iw 0 1 5nngd8 0 @wu,4 7 @88,8 @82,z s @aq,6 @1x3,6 c @9,3 @ah,2 rj7yn vc2sb 1 2089i9 @l,2 9 2d1x9z 1 k @r,3 @az,2 1 @9,2 5 @9,2 @29,c \
@ae,12 @3,9 c @1oj,7 @60,3 @jh,2 1 @59,2 11 @f,2 67x 0 1 89onar @f,2 15 @9,2 h 0 @d5,4 @1qp,3 @r,3 @1q1,1e @3,3 4es0sx @1k,1 -14u20h @14,1 8h0n xhms \
zjamb @1h,1 78l1h @8,1 1gtlb @bf,1 -kjnv @129,3 11nmu8 a053mj i -3icyop9r 4xuioghs r 3eyp1yexj9gl 96w64fn4btvk 19 18mnax8scqc635rnr3hifrqhimxoxwyf \
1llp6vn84b9a5idce9d84e2ra80yxgykg j 1dhm1ibbi77v kb68as4tv2k s 1vtd20fjr42oqvt6f xl85n774eypcb1fk 1a -2wu4vvwy9igje8lei87xyxtq974kw0ww79ch \
6ktgh05ywwlaxdq1bu2w2dj7rf72djbtnkgw t bz5e6zb0ranrgsifdwouchf 5otflp0hrposad0s13bcmg54 12 -hxc3z9dwfn0h1yx9ce8 3231v2j7qpozujcrpqvb 1b \
a42rvn51jx0iklyr0hro3iau6vf48ua6vl02noq1ulht znl2m5lkmcjr73bdvdy4v7cbh6s5hftqi5fbxb3h5zqw 1k -14ggsu5hbss4hent07pc @6,1 13 \
-14hiusrsbsg6j60cyua634vq20kfczwu7ncw 1ltb47ir6tcozubz36geraaedzr12cms4umx 1c cwzo3fp4n0pgqijs5o8aqr7rxm17ini80nf5o38ljjjrtgxgud7fuhc0 \
grv5rirpok6342re5aleprfbjsz7r2rqyn435ck3ej4ygn02rcsxqudb 1l 2d7ylkvblg5qsji0jrm5dlqijhmc2iboh6o j9rpei929s8by3zp25gx3fgsnx0cs7ldm7n 23 \
-1buku7b7spfvma9kjssydh3i2lpb19cgd98g @9,1 1d b9pm30db251kuxaih1wztghne57loewn3qphwtpowizqful6vwslrcqkzieqd6vf \
16iklzhfj9nyc0jommc4ckyc4xtexm5p43ayimw2rh03qsip5y3r5wxj6t97zv66s 1m -6e8ukxnmfaf8w0cm4rysfft2otym7ejv5ciybcw0 10go7mbjsu78x42cayrhdfg9cglfywg4vfrai8wzd \
24 -eh5tmyjkjf2fr221fy4ingxy1gb1vwt5gn81rtog 0 1n 1jqhwerbjgcu77lf5mhfxuu7og8udiavwfyavbl77nvw18kmbyur4kr3discgjpl7o2me4juxau5ywjwk69w45f6rth898f7k \
3uou8itjur09scoehvgdil5fj0q74h1w1bdxvol1xwrvv2fc8uzgq4pdu081klhqqs8iib01pugbezxsq47pzfwsbebpldtg3 1w \
-82jlhj4v3dx6r1fsyvkspyqbbzd45l4rdid3rrawapigdalxmjn9gjeomjvhql4b7tq6c88vallcvtz9iqokqdbzw3la75ssg \
bk2ipkgnk90td217hmd4jrgal26ldf5o3y5tn1r5tqbnl7a0qkye6e45i0o4psh88cpjix055jcy8zte6cn5ybqcy6z4s5gc9 25 \
-1wy2ozl8c51myzrb3tcfe38zilbt0wmw1lx4qniugf072z8a6fz0tx9vkfw7v2y69hnwxvgxngzj2ikclvtq43mvimh4ow @6,1 1x \
-qbzefct3p5oio0ztm8gt8nd72p0g4xhpwhx1y3nf97cio6m7gpph19fx52uh933489guo9yb772k55ly7w5z52sfqe3qcf6pjptxcdst \
wh8avc54ko4gp4ddlaq2y9s4jgsb7swcer07w2n83msgrsju4flttlfnh8kvitofoz0beay3vy5x08qhn65zzxdqio4phlg8752fpdvl 26 \
8py9e8eu3vfj46wb75rngmolkx4n32nb4611mypv5bt4g8pwy2opvcyy9ynbmdvf2z3v7akcv6ukneembw3hy025ajzj2regdfocjv28 \
atqrmg1piw1hkdggj3kozf9dihlfqlms4x02movqp7lhl9im1h79xv57tquyi9w58bo3srndandz02wtvq1zzz4ku81khv5eqdot8gmj 27 \
-cc54l7x1jtjxi53km8rraaqrxh2tqw8bl7jrdcnze6ne0umifbz5o16b0xpu2ogbn1skik6cypnzfoujvkozfl9t4g55nd2f76cyam183rgsn40 \
ma40yt0z94z946f7ccbxjhgymgdqjm3iq9v3h1xz019hpk3si87s0pyt6q7jtrpdesr9k6mh3lncxczao7u88mtgz79gv9zg7qumu2isy9oypdp @1y,1 @29,1 52sk2p17grn 2aq1j3ws2ygw \
@18,1 a8lz53oipg0lb5g27mkg @y,1 uqkd6vg5q9rkvnfg2phamo1vlzkfl8iin18g @u,1 da2irfarzzcz2mxaim07yhribdfkmyckexnqth91c @n,1 \
4c751dgbf0zuaf9fyg5goznukik03fwgwkzzgcr56q8z88abkz8yw3w4t77e31mx50srzdvp36ympwvre0t4l0mhl7n42rxce8 @g,1 \
9r8f2y0v52pyklve1zb3qheurupotaph504x16p4sjfgmdfi6cp7ci93t19mhcmwvri4tdfk8jwu1irn1s7q1i8e8m2hox5pd5je7d9md4hs @f,1 \
1pote70txrjlczogttxuspvqloqxpiruvfbk29eoroj4wbn3v3k2cc5df4o42thvqwi4wycwnkfqigpocria2pfuxrllm7hgc78xo4nwhji7x9q0uveo \
ymtcx4savmpw1yw6xr9z77uw3tqjdc68kyao6df8kapkqrbqoveb24gaqhw4s18nhuyy2verbzrrndptfn7xdzd5ou4ices1fophcyflgkwqvw5aoemnc5 \
2cn199hhfs3v11icoc74ail2b837lx5l4al700xvnhxa0q2579w92mtorxp9594uj69o4j2szfpetip6jbxx63nstghesbnnq3231sqmcjlv3fx5fvlxdovtla8 @dk,6 -e1yhv tro8w -5vn19n \
@4,2 @5f,1 @dk,6 -12trkr @c2,1 -255iud @c,1 49nxef 0 @dk,a qpvab @dk,5 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v 2bg3uyiqeabpqt668 \
6m386i327vfeo33nl bl8jaslnzfmkq1uv4 db9ar34msbg8n1luz 99sffu2xl5auz8oow 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg 31oakp @129,9 31 5k @rt,4 e p 1a 2 elhj1h \
@db,4 4 1fokj ntc74 2 3e5a4z @7h,3 @rd,5 96nt1 @9,2 vwmmj @6k,2 bz8ot 0 1 apan1 @9,2 awsy9 @ee,2 ra0hf @dh,2 4k8k7 @120,2 40ah3 ntc74 1 2s7vof @1mg,f \
@rd,8 9 0 1 gjdgvp 0 1 15 0 @dw,4 @z3,h w @10i,4 @10u,2 3ymusr @113,2 15v84q @6,2 7 @1d2,6 @110,a x 8039m @1x,2 gbddo0 @1f,7 bs9dul @32,1 -44i8 15v1h \
1kle7t @30,1 996z 2dqf4 1us6i3 @2v,1 2ebc7 @8q,1 -2xcff @c,1 o 9 @c,1 1dx8t9f i -m34fu771 uteru99c r 54444y582sj psujalunxtc 19 \
1d1rn5gci3otyipj8gj2g2eropswbglft 304oomj4ka9l2yyf3b6wf5jykmo6txt3ls j 1q8ca0uusup945 y1infx7g8hjls s 15ccg08coto3vsx0hd co0xvp46txittfif4 1a \
-5i1rxzwvoszbhyn8ltj894cthtbblu14fdesdxf 9yc8ys79nwrdwv7z18cbbonghsonh4hcifygt8g t 5nbf80rbgfrionyv7faku0x t9mlr8yqaf6s2ih7a8ncr1k 12 \
-12zcoyliq5k0417yxjfuo 1imblzyhdiu7lufr3bvyh 1b 9mlpj6ne8f1r2hpv2o1xsq2gg4jigul2yirs4oe47yxj41 fyy84wtm6my7ueq0l6bsl5o3h5gst242aukq8fzsjoix0k 1k \
-imgx0cgqinsamlkudfy8 @6,1 13 -21ewsrax7vjkeyqufo637p4wtf6qpjwfny4u8 7n8l4b2h0t4x9kflog5z0b4mg702blihfp2zl 1c \
1f1sj3lj8eyzq4vc6uft0c6b00h43a9xepjtrd3adekddcjwknahuajc728 2eif7u0kjdw3gu38msm2qvwcdxsog2n4elg5l1fig2rr07d3ifbqwxz9p7l 1l \
5wwyqaj7zacu7wcl9g425u41ky82cm55gpvk 2jqv1foto9pn36t785dzo3pjhec0rv65t8czv 23 -1rnex11dt6ioo5396l37bv6c5hyndd0s1mqdc 0 1d \
15h1kgyjhk27htkubbgq3xp2griyetorka9niicjnilrew9iq8pfpr9ysylqon54yb2b 5fg4y64nquno0r0jwgojmmic3fv290le4xq9wmyrs8j933t0qadt8qul6p4buutrjqks 1m \
-4hjjv0eyxs64w5h04qhyfvmbnwv2v5sff4xcpzdxxc ikfhb1wwxv3d6tv7hbc54w0idqvu9h1b5v8y6j5e5v 24 -3r4isonctknfg4747fc0h8egwnsxkzcjyh8dou1og0 0 1n \
grpxdl0a4ot17cxw2rrl0ajlizs65lmclmjrddsprw70ztxfs0dqpjqckwmrio2430fiq38jkuvnlsd8321d58ccktzu9trvpj4 \
1nxnbecxk4e9b4jibhj07t2p81wt483oh3gos3ao2u5mf1c9lc2ymwye4jeey8pvqi6wse71mndql3gzp0v7voow9onea3r5b3ad 1w \
-zqtqwzwy5smybn7sy1fvifbcv1zr4tf6w69o485grbsllcy7e2xsh51h3u54ia6i5a6jquu23pyvgfqw4pzkeh7wxpn1noonhfk 0 25 \
-mlzk7vi4veph7o0igdclzlo5vfr94c0c7wa8rd9b9tgwlnfj4gie5zoxijztz27co7kua906skuj6ue01dwrjdfiigokbsao 0 1x \
-1g00te7gck5woojym26od2kitb4gmq372qwa0ma4ojn4b64zym9zegr263za38rr91ochbc1frkze0f9mhg5v55gnz9v1jy81h2sq5xb8kpud \
1nd80zzl72cn6trevzepi420fucpobdjcntagewap11dw7s3o2yianlux9zzm6qexsahs8wtzkuvjrxypom0vo9kmflgxme87cjjqzzc8ayxe 26 \
p1ll63xv0xxlbqqe6gof1auunk8g67naz4lmieu2vm2srlb2nv2weya7n1cdnwan44oribqm56a1473hr5cvzicb9f18n0u69wmk1p6cdm2o \
tom0hzslj6blevpfzpcr2107x6cu5orobwn87g5ciioy3w1u1h95bsxgmzzt3d7gw58w4gezsffrvyzcub0fu4sb7sqgt743o9rvhzo45hgp 27 \
-1hlrttnwtpfqj2uy1m2ckjmdigqg9ulorfhcnvqtpmfyshyuu2grgbn2lpy3jc9rfo0ghcouqnuea1hsanc6p7kolwwfetuh5j1cvuizr8tc59gf4lc0 \
2fplnqa4e6g338m7hkv3n497a2sr2u7g73aisrsrzmz6xrmnlhdytlawbggvspkvce99gdbcyp9ux2y40zenhneif9on0rucfrxnu6c2vovolcvlyyqd @1y,1 @27,1 dsc1xmmmyeb 5qesacutbiio \
@18,1 9nj06u7oixb095en9ojy8 @17,1 1bnqr082ozwpd6er7qidznhka0gq3igrrkag3k @u,1 3ifxwnvttj4asio4to0uf88nb69fytkaluonsagn9xc @q,1 \
dt43om2rgcj5mv7y7tz08vjbw7un0yy6wrolj3cyy7nvyxfwqpcgo7w1imioouky73b419jf5hz6k0eol30zy33teq2l3ib55iww @g,1 \
totj7zm7l4p0b5q4lnpuu5ubos1gusfwohjsh61k17d22q5i87lmn7b4sjxfukk4qvnzudzjjfirm911lmu1m1lm8qe5ra7k0jad3kxz4hwftu68 @f,1 \
69it4nctq6lrah4tgspkmxrxri2fsdgsw148e0phu1ykpgmqe698vxwr34w51jpt1l763s05u641dnfhdbuterv55uf0x8smbo46bb1x1fdbdog4bo8rfsao \
c6y0eq2vm88laswwg80m9hiffpg49akudnqwebt2dzf6fyoqu383gghxmxon5h5j47p0nppm7slde9nizcbx5wqgacytwqmb9r74dv37mhe28iottnfa1dhf3 \
tzjrgagwdi1cotx59nvrylx8k4viqybu3pgyq5jakf0nv2zgnl3d0ywsqofepip3u0jk355r57qc0qxkt7a8f6hyyszlvenjke23h4rv3l026lh2as9f3zpm2baa8 @109,4 -6kjz8p @2x,1 \
-19ca5z @2r,1 eurlr @64,1 @4,1 @6,1 @109,4 -5hjxb3 @6,1 -3ak1m5 @10,1 548acx 0 o7ftv @6c,1 @109,a @8q,e 23judgfucdmtvzlz5 1uraad7sbfgklg4xs @8q,4 @109,6 \
5v 5k 2j @nq,3 57 4g 1b 2s 1v 0 @2tl,3 174pld @fy,2 2t @7q,2 dn7md @1mg,2 11a1ap 0 @8t,7 3afsr @9b,2 13ghr3 @8t,2 53xpz 0 1 17qof @r,2 7t6nv @c,2 z5bp \
@2tl,2 1a5dj 9awbs 1 2a1uad @fv,4 @106,c @1az,8 @7n,2 d @7k,2 89oqfz @18q,2 3 @7q,3 @f,3 @1ui,a 19 @2rc,c @1jp,3 7 0 1 e @9,2 2q1405 @9,2 6wo6fd @6,2 x \
@6,2 5 @6,2 5 @6,2 @im,4 @1kd,j l @1dk,a @25b,3 @2i,2 kg5i2 @6,2 2dlh5b @1bn,2 @1dh,3 @1xc,h @3,6 1xgx2x @7e,1 -g0ynj @6k,1 -1gjfwz @4i,1 c4o5x @6,1 \
2bzwr @6,1 43cvl @4x,1 -1ustb 0 k 9 @c,1 jzugqw i -1518ckk1 18fnp7r4 r syr0jcsr4h 3legdvuuqkg j gks3gy9p 6vtugg5rk s -6sg8ox1gvu3b ct3hmwtbavjb4 t \
1b23alxuhav9umd2am33 330132me08o2ekq5wqm8 12 -2h8i3uj9hjh8gw0 11acxkgnci3gq557 1k -8dteyrth0t2vnuo 0 13 -h01m9zah12snj4y3iu2ajnb3kthrw1s \
7nfmpqlwfqqt2ir46km1xwpxnqy0tiwb 1l 2frb5o5tkhl78f5qsquojxss3bx9x79c 0 23 -8g9k0ahw3o5n0qvm9h4t2agt1bvholj4 myaw57tpb88f7k9cjpu5tq5sz8u2gkox 1d \
-1ecc7v4nuw7r64kgwyvs914uy15ox9ksoprki 5ersz2n59fqpfebxrqybsttl9sax2ep26d1ch 1m -n21ybsf4xi6xyzpsnbyltz61gvkqz1zw1s0 a91iwcl4aavnjp9ctu87794wq4d3wzf9t3uz \
24 -94obbx1unat9zds8d0zndktoqj2yd0ow70u8 @6,1 1n -k0n3e427jg6exhio8eisgyamv31y9mnl72mybk00 13564dykayoughm3dwxvp21cwkvxns3t82ifcicamv 1w \
-wv9qyjy1w0urfllcnbm73d23d0xcn5fni0av27rnf 26ac8rx4lxdowz86rtvre42pt5rvbk7mg50up0ol9q 25 -giyrrjl3ytasv9edf8r0jm5jjggloc856ffb0tvhq @6,1 1x \
-2mzcezncztd5z5drmm9hgbk5uzrx2rifg34m08j2ovtlzwbcd9oc 31gcrd9f897zog68tevkqefonorn8q4pw371s92oiqikj4njum57 26 \
5lf0oljtfjzni0mbt5rt6luncfkbs4a3pi735ngan25szcya680 5rdxnfnjdqy36j9xrb4vpe36xii9xl399n3vswcnq0z6ovjzpsp 27 \
-l5tz3funheg2p5fnr5r1f07ooax2w99c3t7wyvupmisal3pntw38tuv9p3 13jt9khutu5whyjyxzpquae83s7863i4dgnqvrha06swwblurgx0kpi00dn 2hzb3d @1x,1 33itwlo7 \
iddvqytp3shs @18,1 3ii1kuqbaqj0xam8 @y,1 78acxh285pkvyshm6hho1pit3l4ev2uww @r,1 3ij6enzq041whou5k6ccshy5gtk3mrki3km77k @k,1 \
mdalw2atjpsrwtv3ok5f12hsj30vw1dcdcsbhhribk @j,1 89e7ojf1lh1gcyjeef3jb40uy0g94zuw6fikgd02h7tcwt9vvsfeo @f,1 \
2vy4cge5zv8x0q7lz3hmwota9aq95p3sikg62o37l46uwgblmyplkdx8s2quykg 1sv1oybdazrm4tdae0iwxqr149o5fuodhbwvpx4ewmafoghm6x169eevbwzyw1zowt \
468qc4tcrhfneyn3i9xeghzaif94452bt6gvfvfzxh9nckbryl13l2856ksxpku3bxaqyo @iv,4 -rc9l5 ntc74 1muk8r @2h,1 -3epq49 @2p,1 79jpb @7f,1 @iv,4 -gr6gjx @8,1 \
5e4tvt 0 -1s1vh 0 2x9g4j @14,1 @a3,2 @25a,2 13542d @c,1 @iv,2 @ad,2 pc2t9 @89,1 -7ut061 @u,1 -5z9cit 0 @1wi,8 8rrm5xy1o5ws0cund 549m2c942qd9avbi8 @1wi,2 \
dnvme9 @wf,3 @it,4 5v 5k @1wi,4 @wl,4 1q 2 ix2q0n @2sf,5 6rej3 @a2,2 n2qu5 @9k,2 @a2,6 1awd 2bq2y 1 55jj 1hl0g 1 aavd3 @o,2 ogl67 0 1 no9sx 0 1 4qgd5 \
@2sf,2 bj98h @az,2 2d092p 0 1 h1pt9 @9,1 @iv,c 4 @1wf,6 bwu8wl 0 1 4mj80l 0 @92,4 @im,e 14 @7e,a @7t,2 @im,3 b @7w,2 5ighm1 @9,2 b @88,3 @1wf,2 @2e1,q r \
@1f,a @u,2 576qrz @u,2",
  "bc6q4d 0 @9,4 @1c,n 4apue1 @6j,1 -wb4kl @51,1 2cdahr @49,1 v56ul @4,1 gem1t @4,1 1gvu3 @g4,1 -3xkl ntc74 o 9 @c,1 133r99m i -hzyu93vr o4zhpxkw r \
bge35h1xcez wc342gi71fk 19 4tl87jw49pbur7it3wpren30ea55xhlxr b7pafh6pdrpicf9amcc3wxce9s3z59x98g j rzdep2p3ufor7 83570x9qlgops s 9dwemrhmlcbnm8p5 \
3905nt7cea6wwxxc 1a -1wmjcrs70jw2b0hs645nwoc8ficlvwel458iior 3r97yrnzb7wz3liikq1a6zi8y4dh11exppv7g8w t 3tu2jqgjcz4i9amf3367t1n 312ktjyi8ftmmscxqcgnyrw0 \
12 -29wg47zxlg1yjphkdukg kcskpnptsuii591dpfqr 1b 9ssxqaxtub212aojcwj7it2bpubmrpmlw03u8zpnrcw59 11tq7umma6byetf2svvhgepvfcp0qt74qh9wq1ye4dt654 1k \
-7xvsz1t66uhxj99fmt4w @6,1 13 -1x4wdq8qnsrwdb0jc3rjk553guyv2ejca1vk 52jylh37oxvpkvxd7icgn0pnqep76s88etcj 1c \
ya9eolvdwo62l2zkd6s4l6mzvdmqjch2t1qd9j7plg2wuo9env59ruc00 19kzbwzod2djf5xkm3v26u0cimkfuxjjtgp40hpuj5s31tgobz61gmrrb7 1l \
cfo58moy2furbx8fxh20ledi8nb5u9gbaww @6,1 23 -4jccqdckng93e4imu4y1vrp4l03qsws0we80 0 1d nz6snfdnttpvwkg58b2qf5rcf4zeq6uxhkwem9db4dyanb71flfwzwvq6h7bvuxor3 \
65lr2prq5rpjkapqd1adi00q1tub6f5hyxch2wvzgwgis5d0ssykgny4xe6tgq0yy3s 1m -c96ua9pd4pbdajasi9mpv85o3gxaqyw9jh7d7ri8 \
1w57dbxsu14b1p0ax44jxusbea8r6h8nomnh0pf4z 24 -484njqsgg5ju6ubc7hh5906rgztkou3hasud0k2yo d90flbklu7u5bv24fsvvkzi7rzpa9colsekb4xxyt 1n \
5gshhyn5a1uvdpjl4b50davkqxqjsurp7pf36y3767vwbeev8s36vn4i6wxjze1c1oe65ym78fsagwfb42ab63ko53ioz4ivu5ts \
cza2p7dqojlcmnofsrly30njrlky7636zp2shrv6n3yajkeugep1vvvaw0df6ij94pst5x526ynko0sd6ubw1s4usom0i59bodpp 1w \
-9lfr1qdm17wrb0em3sdz96dpl7g01ng2hhu48e3ij64sg6vh2c82icxcnbabnlip1tbycmffmkdd5p88t98uelahvq03wtchua68 0 25 \
-ch4ha68qbnv6slxwaaau7hwx42r516azl1e7k0oo5507dwqvwfqxdg4j7obm3wmjmu63mmqff4axuwvf2q17joh3xqtkalw5c 0 1x \
-se4am39r2h5l7pb1f9nlunsw3uhabm67iqk1bpvrfq5lp6m82frevut5bowyhmbsb95u0l48cealv7gocuzxn50px81m0svasyq507w84w5 \
ypxvoaataiu5kljhkumi386aat1swtk1gfq7n4r6azx8b7kig5twhsvjis020tmuajzhgi57xdbtu1kxlsck5hezh0e163d07gy685d3lhf 26 \
9vzh4nftruu3ydf4hk2c1z0151dkwyct5l1bj2115caqpw8n494rhxzji3luhkk3szitu9kxa7vpzolwts4qxagn6prlbgawhsf4qdhslc0 \
bknak3flria1uv6huy7i12q3flolmxuohh8qjpl23nz2rqiu5dxytxmii9c0o9vm3intti1qn4fxy0iz79g6ptszto4oe14c2hne2psd75t 27 \
-8fbaspbc4i9sw381o73gscji2jseimh9alszh02ihqwrivbxx76bx7xhoidrz2dy7sdbg0cqo1onyszu20ntikd6romjnffbpnuaitge4l36hombk0 \
fs4dixhlydtrpu5ikeuwkhyr83v47g2fhtrvmgxykt60lpy357e13k1qxbat7gdsycopupk6g6pv86hvc61ucteubelqpz9w2a8si2k56zkvtbjl85 jjvmmt @27,1 13aylwkkouvf zxfgiqc7tla8 \
@18,1 2ak7vo0ahh56tspcy64u8 @11,1 2ub008xxhzg9oubld2392dg3snrrtvx6mby80 @r,1 6zlcnpql7hdwxf017ronzh0jko0crbt7g24y25k9hc @q,1 \
6hjxkary1vuw1gea1zkion3vuq5z72yo619i5lz7x06biloxwdr8qtkmk3u0filksn19zh1o2jm99hzd5yun9hgaby9eie7056wow @j,1 \
jq18x406h24ank07ygftytmpsupx1j2i4uia6pagvd9k6c8p4p1wo7kqq2p54mwy5q0ztk1kfmnzr3g0pgiy2a0srooe697bpznvveltdcyqhog @f,1 \
17yqsrjq7p76v4rlw6wuczvm98ilvf23y1w7ulplz3hajusv9v91jtqfnr5qijlia20iktjehs3tfuvyy9rq7ezyir2n0xz86d12oeoasd5bibspex6vfuo \
6893keua2kh4gszl3ckaxvbbtwg4jqvqt2v0tr39lrt258xwy9z6k30280ykhxwu5qyd6exspy19by3ifwl10khwtbop95xfeuxy9e03h83jpi6ld7arcrxyp \
ezjg108lo3my61kyvh75nnj22kgluon36jo22ziikqrpjnsc1mdz66whi81ebygpjrxmh6w5rlpq7fmqb1d3m0ipvn4a49osguplke4yxz7238wt6k56kk2lswveo @a2,6 -5e4tvt @o,1 -2jdo3d \
@2z,1 -7xn6r @26k,5 @a2,2 -1muk8r @a,1 -1ptnxz @4,1 d98nz tro8w @a2,4 0 @sx,3 @a2,2 8ye7 yakg @a2,4 @1kg,8 6c3llli9typ9dg60x 44r39rdgd958o5zwg @1kg,2 \
18zbg3 tro8w @9s,4 5v 5k @1v6,4 @8,2 @c,2 31 5k 15 2 2ap7i1 @16h,5 @kd,3 3flyy1 @1v3,8 i8421 @9w,2 u4f1d 0 1 1vokb @f,2 74fhn @sx,2 5583v @16h,2 155s73 \
@f,1 7 fllh7 0 4 lhuw9 @c,2 16ztpd @32h,d 9 @a2,6 b 0 1 gjdgwz @f,3 @26k,3 @32n,7 12 @tl,6 5 0 1 684xnu 0 1 ab8j9f @9,5 @at,8 w @jd,3 7b00dz 0 1 98dgjn \
@c,3 @js,3 @c,1 lyuy2l @2h,1 -6bm7h @d9,1 1iztzt @2c,1 1g0fy7 @6,1 cwbnx @4,1 bck8l @4,1 -cx9p3 0 o 9 @c,1 ocudnl i -11u98jyh 20620gjk r 16jfh3cc7ihz \
28ka1fzi1iio 19 1xojucmfjevdi3kao0lc95mnlwe906li5 4nmuykn6yzkedn54ob22f4vti06qh8r08w j 95tlq2icgkdxf 385l77yyfhvwg s 2lkxetwqslpfn0tiv lm042sxwszl5ofsw \
1a -bwqh13ow2afly6r8jnxiwke4z5e6921r2rmk8r kr5y7wkac4jhx150l73gnsdnmptpefsjgk1rls t 1kfmoq5gwpqgd1upgs3b7gp lj2lza49o3embtvlhyui5fk 12 \
-bk5kpa04bmz2zj4lmo wjn3qt41onf9rilo45 1b 24kep26hgexf6ol3llq4i5scprdrjlyx3rn77gxrlke9l 4772cr8zqgtd7udnge1hqp4lw8ywlwunpdgwdb1jvucgg 1k \
-dhyk1gw5ro41hm7fsw @6,1 13 -4mizbusavs36an23838dlmbtft1ml963pxc 11ckpbez76f0z4tnbkhbjroa5z62k05m7bj5 1c \
odd4xbozf90bf0caa7vyplpmd2r9fwxxrnlaawokb17rw75kps0iqrnq8 1amnwerg6notgat6z5k8w2w8yxfca9h9elyx5t866p50n6o270mlfw9kqd 1l \
12kckmhz5osjepo2te7qdrp68anl76u2y9s @6,1 23 -qezreibzl3ljo33dfy16mg5w5645tgbrrpc 0 1d -97g12e7pfs5vtbo1r8pb95kgomf2uzr0lfnu6safmdgrgikicw4twrxzlph14dzl1 \
1i9iyxln9g75yxxje03tchnyzj63g9qhx62l3hqkff3vhqfcdamltpryqaou0b1s04w 1m -2pd6lrb4ef5f22sd7yfus0khh118osrcmdw8dfk0 boi5wj81x714v1kajs16dlep6lgr2cm6n04nwczj \
24 -1qjnc0fz8occdyjdafkth95x28hcy2cyr0jyebk0 0 1n 4v0rx9bbctg94s1i3qwnh9tmpvy6yvglpefcz7g5t3qeufeo5pjx28wkgce4pcxnvxb341e7p380095ezocgw2f2dpm5m98y7sw \
eqikelredp18mazyebzpe9xuj0wq5hoho1i5n622ngzs757gxmrm8is15m260y5vt5blww7ty9l654gl2a40uhdey2jv8vf6ohp 1w \
-9updqxgkqwpn8jnn6ioydix0eyriir5azvhk87jari24iavqk0640ra57toqdeag80jzfa521o2ihjq4lpxxmzjs7cbvofip14w 0 25 \
-cux4m02pxqgzjftgrh3kycr1ei8an2glco70e8pd7y4mi6ahhzvvuwlyzfmqsxoycrbysijzewghujc7n46zodrcwjhtwwzk 0 1x \
-v6gdb89l5iinckl2vrbmsghsgds96tn8knpmz4pb329rqukfqsx2h8npqdbwxwkdb7xjasvwjoll8v4leq5nojwzsivk1up0ya2wrordhx \
zw40ygdb228ifqzss8uz9lunpm6z0ws4lwkt3bcr171nllltsyp4artgwhp3vbq1t05kdo8ok74der3u23nvnalnkdboji5u8zj2q5mqkq 26 \
gkufwndof0ba91xpzlp92t4vptupyygknbuqu6nj554yz484hubuyexa1bepi7ibvpc1596jz426nrojt14ineat1sjr0pddo3j4l3bm68 \
hy20h86nj1497vhwe4fhmsxbut3hige2ayaejnodilitssswwhck5dwqg8ujxnv0wi2s6u4ca3k6pdjx11txtnats6nu9r2x4hrjd2tdad 27 \
-1n5sniypuuukv08qkqm3jlkgphrybrfskhvodhuiqjvyzekfx1b3idjz9txpcg7gx6iphbcc6yaujxo1ndyr68lmmh56gjqie4243ytad7ea47ssu8 \
2tomkuk4zwbpqwj2q5ae1m6rpdjgt4srydl1u6c5k06j00j2v3cyfz5169d8vviu58qs2imgpap6m5ie1wab208005pk7ya9ofsbzubfgxtttegyrd @1y,1 @25,1 2m334rp2osj @1v,1 @18,1 \
7esz6ce73o3srfxrbi8 @11,1 82sot1vdohl2ymk37047upc2lerdgd8di3nk @u,1 4af7bmwf51h73anhkdzt8udajqxh417pljud5w6m8 @q,1 \
5pvx15ba68hht3cr9bmuqwc9t6a2frbu302qukdbz5qv4lf7cftfs9ngs15ovyig5guhrin49yk8agxrl5ugag6agmtn28pnyfwg @g,1 \
b7271jnwlpcp7trtgui568tpx0shbozp23qptm0rjhaj3fqzm7aoc9n8mhea5uvesskmm1tyunvseg5unavzz6gic00rzir258nclpp47xutq8 @f,1 \
7kouymc31k95bl4o6od7932nf4wqefoe2cz7pzh1t2pf5xhwwufmhlox9oucuvsby3tbr2rbob67o4on7qlkeehh71jci11he15heudojynw5ruy9eig3k \
4ldkpu9867tpcnj5zbdamna3i5i679odymsad72u648gyrbciakchkr0l90vpmu6t9rzc96c92tw70olyoiu5hbqqco4mx427sjg37oz70epbsobybym8y90x \
aq9v4jz8wxfsv18fagpgsoijj8jtgdekrd9qufrcrecc966x4lukvhrsb9aczbnqqd7otnguwuxn1yvkjnmew4mv7lasabt7m2nh4uz6ucj8robechxzp90mjfrwg @2nl,4 @1sr,4 h42hl 0 \
-avpox @6,1 @su,4 @1sr,4 hfh4n @61,1 7x5rpl @2nl,3 @si,4 @89,2 @8d,2 @8b,e 5dyrcbrk8ns20qo0v @8b,5 @81,4 @id,4 @1sr,4 @2nr,4 @si,3 @i7,2 opmsj @2mo,2 1f \
@7b,2 ecfeh 0 2 9jwnp @8e,8 5irl3 @8e,2 1486nv 0 1 4keqn 0 1 ankkd 0 1 eeue5 0 1 77f6x @1so,2 160e51 0 1 2c0ku5 @jj,3 @9,1 @si,c 7 @fa,4 @fg,2 @hg,3 \
44ud7a @pr,2 z 0 @10b,i 1a @g4,a @24h,8 5 @ig,2 1c4t3d @6,2 3qa2tt @c,2 @9,3 @tu,3 @ip,q k @2px,5 @3,4 3 0 @l1,4 11 0 1 gjdgun 0 1 12 0 @14b,4 4 @an,a \
@3,9 7us9kh @4e,1 -gjqwf @5a,1 -1781xx @4,1 18vq9h 0 1w825 @6,1 39023 @4l,1 -z1rz @1ox,3 @c,1 kdm3p2 i -nidxn0j mn4k3u8 r 98ah7u3nuld 1veiynbioqv4 j \
80ip01dd 3i55dmf2w s -3ou0byodjz9f afieyihc7iqkg t 474goqdjzwkk7sjpcmz by5yo1bp9onlhema1uo 12 -ig1gntat2jslwg 8106sa0kmjv4yff 1k -26b41byxknanan4 0 13 \
-3v9e9c8ujiqb42erusvc1gusgflybk 1ls7cbqg0520pmseg43rc3gvm6sb7wp 1l h8men19r25zw6j40nm1ejvt6wavgn4 0 23 -mbxhqs7mzpv3zxlsutv2lwpx53yjuo 0 1d \
-2ycgsit0kq5fspdrqb5gausx6ylskzvutrp b2bh0vz3fn5npm3ff3ft81xykayjrrl85xi 1m -1aue5jsl0ofcqr1x7t3ziwm8wlwhcdj9b1s glh7jbyn5gqhkf554n5pu2wxugftnndu8w9 24 \
-zepdx6z0flm71uqq76312xg8w5xt228we8 0 1n -4sfddujnd7nxxsdorho20937ihb85wd5peqdazk 7r1ktjgspu7w6tru2m1bt2o7gdbzsklbc5ax6nxf 1w \
-13anv9df9dgjnz266hold0nd4uxg4zigwo4ms916 2l0ixuhlkm2mq9xa0vcfxow2hgfzxiv3s1rn27z5 25 -3bzu3re9f4ual7ois4bdu2qf2o3p9q24m2i1mm9y @6,1 1x \
-gwvsf6hnyw7x4jipcjxn2jfzu4478tj4vfgzxk7p9zk8hsvdsc j4bp9rrh4jubbgezz2snlb93iibqiqfrczxzju2r2wy9wn1xpn 26 \
ifysgi2itk4p628w2hi3lcxi5wus8076me358dsuy4x46uk1og 0 27 -3qymjfsqbsh2w24mmjn2f38ostn1zg1uaoiokeltury9yqkueawkvhmu9 \
74qcpoggdggphbnuh7hkkir0a15zyjde893kqrvb3d8nr60zxl66qkww7 2xn1z 4rgu8 35j18nrz iq19mh76vgn4 @18,1 w6zi62tikjlzzls @14,1 k69kp00va0r9icqgne7dgrxrk7tr2tc \
@u,1 d9tdv28853jr5s04lzx1zvqs9m76awpwrm68 @n,1 1oztjz7w68gnfexq1xx5p0v27u2hp7f01kfgeq3uo @j,1 1mw1lehdt4ozh46cw33r7pep85nh4uu3y8ce6l6smxaupe7isxs0 @f,1 \
i5p2idpoy6yzglrbr9pqb57i3h4teb8gtxrqhzvzttekggzl2y8nqrkddlgqo 1xd33wo0mr3ygm2jos4fnivqle6ohzo4z6kxwbhqswcbbiy16z02hf34lmwnlccub \
4ijl74dpo2aegh3oerpw6cmiomm8seuv3l8aq3fmtgljjt1jj1qa9oll5h1authckeuio @ig,4 -9a3usn @2f,1 1daax 4ng5w -307do7 @2p,1 227wn 7fx28 @ig,4 -g80e8f @8,1 1s1ewh \
@2r,1 r5n39 @4,1 cq4dix @1bd,3 @a7,2 1plfjf @si,5 iow5f @t6,1 -3u8iwn @i,1 -q1vv5 @4,1 @1ox,8 2310wjlb0ibgdzrj3 @1ox,3 72c201 @g,1 @si,8 31 @12n,5 e p 33 \
0 @ia,3 j9absl 0 @ij,4 1pgyd @1p0,2 6b4ofv @22t,8 93e67 @9,2 bp5gf @ah,2 5pqfd @12h,2 qwicf @9,2 p4bnf 0 1 ck6fj @1bg,2 8bsm3 0 4 ak1t9 @is,2 167ts3 \
@3l0,e @1ox,3 9 0 1 hzyec 0 1 g1dihp 0 1 k @7n,5 @1ox,15 @3,3 r @22n,2 @9,4 @1zk,9 f 0 1 1i 0 1 59uhzx 0 1 b9iyr7 0 1 28 0 @252,4 c 0 @1dp,4 @222,18 @3,o \
@22q,7 @30,6 @1rf,3 i @f,2 1p 0 1 1i4hvm @1rr,2 4u @9,2 10 @3f,5 8 @3o,5 @2x,1q h2gje5 @8e,1 -1cpzcj 0 f1uo1 @86,1 1ub5sd @6,1 s6of tro8w 668l 9awbs \
-17l8z @2h1,3 1o7eo4 jewxw5 i -ibl2pxd1 nyuw2ce8 r 63ghv5s65bzj hu5jxto7k35s 19 aaj3zbt3zy0p2gmnzs5hymcpfkhsyrdr fro7dz3gg4ad5apsod3pjyo9smanv7368 j \
d6fq7xy57giy5 52x3eyqgmunw0 s 127g3p92zzj9odpab h0lckz1nsrj0gew0 1a -h2kq5o3jkxn3h4k13m1k1ecnvxkx8bc9hqlyt 1443tsigxv7qebz8lk6hjfkvfa3m8kkj4svzjo t \
2htrhb7yre97ajfime09dsf5 27popm34rgf80lkhc3xsncs28 12 -awwiajofux4h1d5s4qo0 2z3z66nlqob9x0l77z6p1 1b 27kmfuiki9jykwio73rc4a0koa89tpojvbg8aat3rfkcjo \
7tvcqt8m64claxwxnic5b63l7vu40g3v2qyq4sxnb431qd 1k -14rp9y0mjsrfinnif1mo0 @6,1 13 -jr0aum2r66nl1gt1aeo8nu0nm9m0b4dawhs0 \
1kghpbbpn0cywfzjf7yvzharbsq09c45gsr4b 1c dwi0b51jd5077munnsivc4l15v2srbt6y935sxjndtvo1fo5mykcinnaww \
hqudh6dyf1fdqn96o2os2glkck7swov362b62dwfpskmzgzzg9trrxidhn 1l 3g5ya44c5zj9w8300cu8guncbn2e5yml0w74 @6,1 23 -1fvsqhr93f34tphkaorjpco67zc8pucwy9n9c 0 1d \
2x77npy9utk3yw435oblw27j8r1abnme8q9pm75tbrzufeo135n1ahodcxlbfyyfun p58xhre18txi7cykdkfyg3ukiix9ipvrtwvp39parqbgqj5ks7nq291hjte4an89oh 1m \
-8cc4f16uswdnq190l4jidfef6zwzkqfq29zikq2o0 1bryop918z5hnitdjbsx135op78uf90ey81js7xxd1 24 -f3z3oljsjel9z200ovnvsjf1icnuyl99iq1gw7400 0 1n \
hl94e4v80fr8drv6a9cwkoaj5avqb82kxxufwu3v3dhgwdzvuh66lj1geq21bkr1p26o3vhbon2l8tltjegjjjn6c9o69n5dpw5c \
15el7s031j73lxqi7bfy1rcypwf7n2yoycnh6hxu94qtpqi6n7kcigy79kfxddx14liphimvk48g1tdjnt3migi8klasm1z7nv9wv 1w \
-u5d1y0gb25f0mb6vuav1gn19d008w89xtemtc5xreei0p0pzh6brml25oswuyewa42e248qo6ppjztezu5as9ztfzq3x5pd9q39c 0 25 \
-nxpbiegwddtcwqrzbpyueio2lf2pk66i19f4xwo9wv1x3kqjfb20e5fj0fk5x1zjdnah4drv7014dcehd65r34p52bfdxlkhs 0 1x \
-8ap479rr8ij55h9mtfmx3aj1trgpaxduyxu1e0lq75a37ncs6qyo3s1iih2qelbu9dexf2jqghw2jfdpgme2b18pppu61lob7mdydv9urafq \
aenu3ma0rbmggicgsc3i3vaaqzb96vf1imajg8fsoz4exs4brh2wv6lbgmpy32owvxpoowj17wy0psyzqdya8v2t1zbd8xv199i4nm7nc5ir 26 \
juvx5z4x5lssvul3sn4vutmkpyejih0zu05r8pbq7q714sf4lqy5i0avs5nf82sj7is8gcqfwrq6a8z4bhtlpjnooc5viac7dsieglmu58g \
oz6t1hgumdhwatmpw08enoopsr5euw7auaawa5upnxw71vhl14zsh8md3wxh06glbuig262hbso1pxj6k4ool9sc4r5olggvtflwrvpk0d9 27 \
-eo13izs72pvu5wkiokui0dr2umeubuybxtuun4jwoixf9yekt4vmt3ss0m77suqkddcly10chqp2ksgjccftg19rhdwxf63mme48ucsbcb9kz66uneo \
s08z9me98ypgau9hrftectpmeeb7etgcewikrhnhbzkgu30tmpnsgekqnuhkpawmuizb5nl8sdmgnshhf8n4cxipg84rnar2k556kq16l420a7f2yvn 3vs6s1 @az,1 ggnpgt0rz5r 8x2rywu3s1kw \
@18,1 biz0la5jmooaim3i6uww0 4pdh3xz4x12wpbym9nwnyfw9ze60s0cgee9cx 2lgl6fibu26n6h4ijzpo77325a9pbvrspx9gcg @u,1 pxpp437yzu7bptmnu9upum4an3fvigwlztybdu3xfk \
@q,1 ij7gy2gbvmckw2j39pcqt56ppwn4ff3acxko277wxdxkzx11uzofvoa4sphthw1tf0u83z9rbe1e0pgvjag03hjkpng4qxl9fr0u8 \
22xkf4gejv4howgw5o0p7z225e9g8kolwiuwouhk4ztol5mgr3ezdfpv3bqsf0jdrzjjc6i7fze055sljoe21rtd0e9h1sdengatqbn4o13r \
1qwyjvqiaiqv65kkv3t37sj8wxztky7jth7ye5hgbz4quxncrkne8l70r0dp6um76afzxf8ji6lksznnk7x29mg0qh9fwv9ca1a4ld9se11uan7k @f,1 \
272i97owa1p8qvi104xmv3m9glihoo20978xz001ayem8tf0ubrzt3pj178jm1lmm5jfctems8cep42x8z711syr41kykihu8kgz5afcw15xhlme1j1hpxc0 \
cf52n773v2qlxa1ty7c08hhxybjg2sdt3e0ft8hbnv659iq1lrx8603bgozxxv94bw3x63zyekd34j5kwiw13ppxb7gj09ucuvn2tjprb3g67195xhicansyi7 \
uebciuubb64z02itptcmk3e4v8qmnu2r6he67m8d1hsz287w6nt70frb05evi510qqi1e46xrlfxlq9jyzxnfqwe3a4n0b9fxuqc80nfa0skg267q6ux6ic19ukw74 @e5,6 -1s1ewh @cv,1 \
-1cm4qj 0 -pdsc9 @15h,3 0 @e5,3 -1daax 4ng5w -qldl 7fx28 6qf8bb @2rr,3 @wl,8 4fd8vd @c,1 @e5,4 @1gs,8 3ikpfnqu5c01g2rzv @4,1 @1gs,2 69unix @e5,5 @wl,4 31 \
5k @ok,4 e p 2u 2 ckqzpx @dt,4 3 @1vn,4 @oj,2 hkpi3d @6,2 2t 0 @3ox,4 1zn8v @16z,2 xbbcr @c,2 2qjbd @w9,2 wq98b @6,2 mhxc3 @eb,2 mhy7j 0 7 60ebv @c,1 4 \
170nar @9,2 2dyslz @fe,2 1 0 @3ox,c 4 @49m,6 @3wz,6 a @6,3 @48y,2 5cdp6j @i,2 b6zrmv 0 1 18 0 @49d,7 2 @497,2 4 @10,3 @49d,8 @9b,18 f @9,6 @2l,6 b @c,3 \
g3a6r 1 u2w6z @20,2 4odlew @9,5 5 @9,2 @2l,1q e @rj,3 b @rj,2 gjdgv1 0 1 1d @2l,5 @3gm,4 @2wl,v @3,6 2biq7f @7w,1 -16yttj @7a,1 4mwmcl 0 1lnisb 0 r70bv 0 \
27gyd @b9,1 -cuzpp @22w,3 1jmvg7 h25prs i -5r5smdwl aj3z0pa8 r qhp0adspyi1 1gwg6dclh1xc 19 z63ozi8q6uk8d91xh52ikjw92hs1hwrb \
1jfbrfulypgu8dgcvpdhjiaewmoyvgaghs j 17jlfk67cjdhcp kqer5ncjys5gg s 6ed262ok3p3zcfbcp 1xfpm20ie0iphnzgg 1a -7crh2zhcq45l604ak1j5r7gse2xudpa440nuc5 \
fl7nzvpdc54h1brqvg005j7ktnup4zutebltq8 t 2qd96oyg9dxe50b8panuq3pj 17bjgc8v93rd48b8egsfuofsw 12 -9sehsiwukurf9cdya4 tgv9vvpia970v9dur1 1b \
111brnren3opld2xl1grhwzj6db2g5ufgkd3qg7eaanyz 1wxkpyiocjntj14n104e9hk5lfqlcz2ikiur3rnciryjk 1k -bzpc0c3fg9w6tinjf0 @6,1 13 \
-j34psr0up7pg4xla5753p165dpaphy9d1u680 4k70p77gb36ly09rss9q84u0e3qkey0c3f5ash 1c soe0azlddylmt40jty5mhvp1y1sxn7spv0jyzmyvvdg3z7vjc9rp4l178qo \
1flxb3they9uhcztz2gzq292u5cwy4kk1q3j5oy34hp01tsh91tvuz75ds9t 1l 4avsnbrmyqq6nisly6ru8fics6qgeeb514w00 @6,1 23 -3agm3obclqb9m8fhrzab7jzocjt9wjwi7y5mo0 0 \
1d -2n2x0cttn1okpm616kf1a4ysx7uqy9iawtckhkeib0q6b4d1p5jx32jjz3himiwzvtx w0nfziut0d33vmn7z8kekij3pknrgy5njkrtd2962eio8imfm9fl70wa3w3gb5qx9xy4 1m \
-ooh2hb8j9gcz3g1juk83gi7tjroz4nmlwin3kywao0 31i1rudiq9uetxm4bwe8g3zy6xa13rymjn3te9mtew7 24 -fc621frwxwxl7tmh5ilvbgylm9wpo50liotjtyps00 0 1n \
lgemgvgr3vsp5tjywjps6jm7igtp4k77nmb57fzc2ko9r5krggnvvmras6qhvnmfd0utcgghf92z2stutd4218hmz0kehzqp2juo0 \
1s538l083gljxtrr6r99f83g3fwe1idd6fwdi84jrlosq8439iyy1qdcilyfa71wcdyg9i2diyemc3kaudpdv3zmrofcw988tmfhc5 1w \
-1615ljw1bulutepp64ul2dsxanl4y7hof6lyy1sa9ftr9uo0rvgb3hppprh49j3gnckq0elqdzcduq3quly98s28fdwpk0zrs631fk 0 25 \
-arzton78b83o0s2c0wzk2mimfnn8tay4lh1e4nwo4e3x7fiq9iig4kqzlj86a60p9nayqzbsf0sssxbxdcd8n1m0szk7z277k \
mf26htsce6u1c5i8ni9l1s486ydztu6pbhyfggyvbfb382tsueb78v87whmgufccpukd3v8klt85mkdkr5q5zapfm62erowfy1wz 1x \
-10de3otrmummgj4ag6w60kjrtdromuxscv0e75c7g4mqp1d7nbb6l864qkis0b3nsdhqaxsa7eej5bm8sf5hfiwn60obsdrvieri3328f34q9 \
17rujjnit2rrcbhejc49qph7gk73xs79k9gzpr6sy7fnp03f2oruekt2dronyxhk4g5qvvgdr69jnbwsbhljx783d4y5w007ba0wmwjgid5tq 26 \
i9rtxhjvjkamvy19htal70o68h5wq5m5brejv8ftwh5hvppisza4msoqdkz41fsyo5i8pmnc8y4gmee2g5cj3fuxzqhp99o646y6vdl9w000 \
lvx9rtrejdvo5qp9o24vcqlqa3jyw3ms4qhuvleh3ptui1pjcdx7aej6vubzgqs282vfxq6vl4rtnye5qsrylm1okh2y003nn0gbg9q96kwv 27 \
-gxqkerzfjljnedpfemw4ni819h6hnks2evbfng1qi5pixcn4yw2uxkvdj2qcca34k7rh7djdhnie457cloikkblp34i8nusukopkjxmqtxf9lcsv400 \
uayguluwp6g9gwnqkxkyqqnzm9b6li93aa2akvll4tzd4jdzih54n4c6wq1d0rnwtkrd0djd11atg6b9clzdfbgv7hgwszw2few94d4kbd2n9b305p7 6eb55x @9t,1 xl6me6v4zgt foa4jyed1wjk \
@18,1 5yb5punsr95qoawzn5s @11,1 xuzww9houghms766hn0gq6y99a5tgvgzh5cbuo @u,1 11pqq6gu1jc5j68izof2xrrozno5pgaexcxcyroueiv4 @q,1 \
l8lkd5ceodegwjgvu4nj4d1f16k1tm92lc3csxu77397t5phljz26vh1u54irydqfdz9z25y7ezmej2bfagg9tuu9rijiquohx8xds @g,1 \
kaz2ofvi9ely2cf7e176c15cgnlaqv825dbkn22hvy34kq1dyo7wjld2axui0ihckyglitjfr24bbxzwpqlxpgtc9ina3cqjsqvja50c1e1495c0 @f,1 \
2b550mbp0fs4lqjkgar61lz4sbvzzjomsgjo45hqq9ee8fzr2xpajxgw533zn7hi54p2uxdbawtlbj1krnablp7oid94po1ld1y0o9ss70mamqfs74tky800 \
vnh6w3sq81b786zjm352zzf1tqllelj6ps4pjz6jabv7evqg5hl5gsslz950n3xiycsm8mrkss0vh4i51zfsortmz0zo2eh3hzqhhuzpipzmtd9jje575h1ptd",
  "24quzxr7eb1a9hffg0nv65v379z8sqwnjh8q7nhpizujd5azzblu9hb2movj1c10kn28mf4gbphl7wrjxafs2is61pjuba991nydmuyqxfdm9okz4ciybgkves7lybk @11o,4 @1u6,4 cyypj \
@4,1 -32hl5 @4,1 @11o,4 @1u6,4 1yn3vp @4,1 3sj1nr 0 @11o,a @de,e 5xzoo4uvu6ig2807d 4mw7px1gsknfhmccg @de,4 @d4,4 @4cg,4 b p @42i,4 1b 2s 2p 0 @29g,2 2 \
rbpyxh @cn,2 l @1j1,2 2kh4l @rj,2 4ddub 0 1 @rj,6 3xapf @i,2 1s44bj 0 1 709r @22k,2 1zzh5 @rp,2 6f8z5 @d5,2 egb7 ilsnk b 2m37w7 @i,2 2m3c3p @u,3 @f,1 \
@4nr,e @11o,5 d @6,2 1dm4ep @1iv,2 h @3or,6 @109,j v @19e,2 d @85,d @1to,5 @1ul,3 @qg,4 @3f4,5 m 0 1 7g 0 1 89oq5v 0 1 2j @l,2 r 0 1 7 @l,2 @4mo,3 @4m9,9 \
@1v3,a @3,3 @3fj,m b @462,f @2fa,3 @45h,3 7 @c,2 b @9,2 2wfacd 0 1 8vtdd @17x,2 3 @3vo,2 9 @f,2 @2gm,3 @2g4,j @2g1,v 2a02px @6t,1 -2lew71 @y,1 -98zjr \
@1f,1 1bfd3v @4,1 642e3 0 9c0p @1x,1 -3270r @4p3,3 @c,1 701sqw i -m5r76nhz hacfva4g r eq77n4xvtr 59h3c1rx5a8 j 127yodbu7 nuzb66glc s -aj2fmbxclwt \
27wpjgm2m4glc t 1wtj6ct8lmoakr7my0ln 8l5wvaf93xpdisy56i6k 12 -904oz9jt3dkrnk0 98c5arz9scz8lxqb 1k -2mfkmdcsc5qmoq2o 0 13 -3e74yxyl9gqnzapwc0gbgjfcbd7j1xq8 \
1dop87lamqeq34u8i1fz15b9u5nqb7idl 1l hdmficzg4721nei8m0qy7ms7tk0x6ubk 0 23 -jdci3lb76e8yovhdlred98o3m92nasxs 0 1d -5f0ir0tq8y082r2td1615x40tw2k51ot6wx8r \
j3684r8wov5q5f627r5v1o9pyljpjnq2a0iky 1m -ixgln1qhdbq05l1on2fmajdtt3u7int140e8 9jl42dmgcfkv2pl13vkxiu4uzarurtv1509ah 24 \
-qzz3819jh4i8en7n85goj56qo3i2n7r8ny0w 0 1n -1dj4gbu3hgr52ckm9a363avw3mn20f65ltecphibk 3zrmnn24zvqis6sfptrjuww3w1uacj4x9st10chc1z 1w \
-5auc97cc6b2icjqngw2zp64ucq6ptmjihtu8z1bmtm bzavyx6ezn7kckdb5hankqobo5iv1lertef311g05x 25 -5core7cxew2iibha38mp3kimye1hlhglbs3cs1xtem 0 1x \
-1tjl7nipeo84lujklmufcxev3h16zvyscgbxqab702hlzitp2olo 27cp2w0yo94kj89lur0l0n25e56yvxdihmswtawttvf42k3q6sn7 26 \
1zfhht3wnlooi7wdg89n0yrbrc058i5c1ro9w7a6uqzj2z1rjxmo 0 27 -gczew2a6fecse909iu23r4uwdlb9xkedcppevrfwhusd6eugs92n9yd6fh \
y5wmf5ohmotscpxhvxwh4w89ya0x5m2oinflqor056vvuu7ggoxthq3aka vi83d @1t,1 9nvxv4f 1lw80ojj4m4g @18,1 ocwtt81flsr7zjeo @14,1 k4yq0jxl07xyd5goa7mmyh9j97ha48su8 \
@u,1 beux4pgugox5ntvmd9tfa1a55vmq4h0i3vnjeo @n,1 8rol0z2uhbeuuchrhus2w5f1722y9tkdthyi4210rgg @j,1 62gefrj9osbobxwgv3vorqal86c9i0eraeoqze54ut23d330enxmo \
h2yb7ku8tcew6cyqxyy8kg44z50gkt1c9bpsvcdi2lfxxf3q8cgwqv1na5 197sdg1kz303fz46z2ghrqtobzc0c94av48egt4qveo8j42hs8eholeok2r3wqo \
5ii8wikmewxylswu6enprdmjowvdowo3ob2xl7b4eohc97lt5kfou6kma2xzkpkp9 cz7nfvbt94x80d1frkhm45djadlf92fq4ih5avi8z3lbzralxaalfa5q8tevke4p8a48w @4ev,4 @3hs,2 \
@1wo,2 -59yot3 @2h,1 6wdun @s,1 @qd,4 @q1,2 @2t3,2 krvub @4,1 1jzf0n @4o,1 @4ev,4 1vrkiv @4p3,5 as5jxb @6,1 -7fo65t @u,1 -1y2xdz @2t3,9 2c6elfzrt3bjkkugv \
@146,3 tw3l7p @4ev,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0261Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0261Rows : Rows :=
  SourceModel.build half0261Geometry HalfCapacityData.lines
def half0261 : Input :=
  mkInput 87 0 .bound
    (827985015729098175392987729092878355650045961659097 / 4464285674107142946428571375000000000000000000000000)
    half0261Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0262Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0262Rows : Rows :=
  SourceModel.build half0262Geometry HalfCapacityData.lines
def half0262 : Input :=
  mkInput 87 1 .bound
    (24529188479579421736298788702824876297793179795228796796402904062192637671 /
      142406458907531062689484463121045195190742347607500000000000000000000000000)
    half0262Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0263Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0263Rows : Rows :=
  SourceModel.build half0263Geometry HalfCapacityData.lines
def half0263 : Input :=
  mkInput 87 2 .bound
    (817785709328265529471104179977899330130857019994285815251198624043556357 / 4944668741735063183848344708713162947840419488750000000000000000000000000)
    half0263Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0264Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0264Rows : Rows :=
  SourceModel.build half0264Geometry HalfCapacityData.lines
def half0264 : Input :=
  mkInput 88 0 .bound
    (50788239885117104047327722868862239642018142538931 / 249999997250000009499999990000000000000000000000000)
    half0264Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0265Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0265Rows : Rows :=
  SourceModel.build half0265Geometry HalfCapacityData.lines
def half0265 : Input :=
  mkInput 88 1 .bound
    (44437584853841365186425547257359887804585278666076892049525102867328545397059371526853 /
      270360794453716485345152380185114706763686966225640243668597500000000000000000000000000)
    half0265Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0266Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0266Rows : Rows :=
  SourceModel.build half0266Geometry HalfCapacityData.lines
def half0266 : Input :=
  mkInput 88 2 .bound
    (803512998716277353198372362825558288654079838182801145572931670638370642436521 /
      5407215910703193360530252899672988016575244037988415000000000000000000000000000)
    half0266Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0267Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0267Rows : Rows :=
  SourceModel.build half0267Geometry HalfCapacityData.lines
def half0267 : Input :=
  mkInput 89 0 .bound
    (105527391919819601578503575530268960775086809545736107 / 500000000499999995499999995500000000000000000000000000)
    half0267Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0268Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0268Rows : Rows :=
  SourceModel.build half0268Geometry HalfCapacityData.lines
def half0268 : Input :=
  mkInput 89 1 .bound
    (1248837060931188351277934158994649710269158499013719087476730287297669459741 /
      8055159900208533777966888019205539020285274886893250000000000000000000000000)
    half0268Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0269Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0269Rows : Rows :=
  SourceModel.build half0269Geometry HalfCapacityData.lines
def half0269 : Input :=
  mkInput 89 2 .bound
    (966979417793018298761055052129840247478743566518522682705869535670303477043 /
      7090218835044958852118766363194357560999741804480015625000000000000000000000)
    half0269Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0270Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0270Rows : Rows :=
  SourceModel.build half0270Geometry HalfCapacityData.lines
def half0270 : Input :=
  mkInput 90 0 .bound
    (12739317967036294278726086501936287253274509 / 62499999625000000500000000000000000000000000)
    half0270Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0271Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0271Rows : Rows :=
  SourceModel.build half0271Geometry HalfCapacityData.lines
def half0271 : Input :=
  mkInput 90 1 .bound
    (90894843023025025490171857726637486760891972920924881520396729592870987776029 /
      540721589988876150668057061706343536940061006331402500000000000000000000000000)
    half0271Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0272Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0272Rows : Rows :=
  SourceModel.build half0272Geometry HalfCapacityData.lines
def half0272 : Input :=
  mkInput 90 2 .bound
    (347826767160965835131711368970575812225923109040165749322563813584812960762044911491559 /
      2162886357792618247042496381367246055135726988019542712011585000000000000000000000000000)
    half0272Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0273Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0273Rows : Rows :=
  SourceModel.build half0273Geometry HalfCapacityData.lines
def half0273 : Input :=
  mkInput 91 0 .bound
    (1051803242431145477537917765928470184267843 / 4999999955000000100000000000000000000000000)
    half0273Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0274Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0274Rows : Rows :=
  SourceModel.build half0274Geometry HalfCapacityData.lines
def half0274 : Input :=
  mkInput 91 1 .bound
    (166501863766448446136742046193057845061923705792471093517880139734943321556350747574851 /
      1047170790168621752217023615903806400127245953207379705888367500000000000000000000000000)
    half0274Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0275Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0275Rows : Rows :=
  SourceModel.build half0275Geometry HalfCapacityData.lines
def half0275 : Input :=
  mkInput 91 2 .bound
    (42655298871263749895168894970272888999265726076177963353495755572501139994301 /
      283608753969015862589999888213023312551285307393066875000000000000000000000000)
    half0275Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0276Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0276Rows : Rows :=
  SourceModel.build half0276Geometry HalfCapacityData.lines
def half0276 : Input :=
  mkInput 92 0 .bound
    (620479198950285658301350571446889662019197 / 3124999981250000025000000000000000000000000)
    half0276Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0261, half0261Geometry⟩,
  ⟨half0262, half0262Geometry⟩,
  ⟨half0263, half0263Geometry⟩,
  ⟨half0264, half0264Geometry⟩,
  ⟨half0265, half0265Geometry⟩,
  ⟨half0266, half0266Geometry⟩,
  ⟨half0267, half0267Geometry⟩,
  ⟨half0268, half0268Geometry⟩,
  ⟨half0269, half0269Geometry⟩,
  ⟨half0270, half0270Geometry⟩,
  ⟨half0271, half0271Geometry⟩,
  ⟨half0272, half0272Geometry⟩,
  ⟨half0273, half0273Geometry⟩,
  ⟨half0274, half0274Geometry⟩,
  ⟨half0275, half0275Geometry⟩,
  ⟨half0276, half0276Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0261_accepted : GramData.Row.Accepts ⟨half0261, half0261Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0261_check : half0261.check = true := half0261_accepted.1
theorem half0261_source_check : SourceModel.check half0261Geometry HalfCapacityData.lines half0261Rows = true := half0261_accepted.2.1
theorem half0261_box_check : SourceModel.checkBox half0261Geometry half0261 = true := half0261_accepted.2.2.1
theorem half0261_geometry_check : SourceModel.checkGeometry half0261Geometry = true := half0261_accepted.2.2.2.1
theorem half0261_role_check : RoleBinding.checkInput PartitionData.boxes half0261 = true := half0261_accepted.2.2.2.2
theorem half0261_source_rows : half0261Rows = SourceModel.build half0261Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0261_source_check

private theorem half0262_accepted : GramData.Row.Accepts ⟨half0262, half0262Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0262_check : half0262.check = true := half0262_accepted.1
theorem half0262_source_check : SourceModel.check half0262Geometry HalfCapacityData.lines half0262Rows = true := half0262_accepted.2.1
theorem half0262_box_check : SourceModel.checkBox half0262Geometry half0262 = true := half0262_accepted.2.2.1
theorem half0262_geometry_check : SourceModel.checkGeometry half0262Geometry = true := half0262_accepted.2.2.2.1
theorem half0262_role_check : RoleBinding.checkInput PartitionData.boxes half0262 = true := half0262_accepted.2.2.2.2
theorem half0262_source_rows : half0262Rows = SourceModel.build half0262Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0262_source_check

private theorem half0263_accepted : GramData.Row.Accepts ⟨half0263, half0263Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0263_check : half0263.check = true := half0263_accepted.1
theorem half0263_source_check : SourceModel.check half0263Geometry HalfCapacityData.lines half0263Rows = true := half0263_accepted.2.1
theorem half0263_box_check : SourceModel.checkBox half0263Geometry half0263 = true := half0263_accepted.2.2.1
theorem half0263_geometry_check : SourceModel.checkGeometry half0263Geometry = true := half0263_accepted.2.2.2.1
theorem half0263_role_check : RoleBinding.checkInput PartitionData.boxes half0263 = true := half0263_accepted.2.2.2.2
theorem half0263_source_rows : half0263Rows = SourceModel.build half0263Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0263_source_check

private theorem half0264_accepted : GramData.Row.Accepts ⟨half0264, half0264Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0264_check : half0264.check = true := half0264_accepted.1
theorem half0264_source_check : SourceModel.check half0264Geometry HalfCapacityData.lines half0264Rows = true := half0264_accepted.2.1
theorem half0264_box_check : SourceModel.checkBox half0264Geometry half0264 = true := half0264_accepted.2.2.1
theorem half0264_geometry_check : SourceModel.checkGeometry half0264Geometry = true := half0264_accepted.2.2.2.1
theorem half0264_role_check : RoleBinding.checkInput PartitionData.boxes half0264 = true := half0264_accepted.2.2.2.2
theorem half0264_source_rows : half0264Rows = SourceModel.build half0264Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0264_source_check

private theorem half0265_accepted : GramData.Row.Accepts ⟨half0265, half0265Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0265_check : half0265.check = true := half0265_accepted.1
theorem half0265_source_check : SourceModel.check half0265Geometry HalfCapacityData.lines half0265Rows = true := half0265_accepted.2.1
theorem half0265_box_check : SourceModel.checkBox half0265Geometry half0265 = true := half0265_accepted.2.2.1
theorem half0265_geometry_check : SourceModel.checkGeometry half0265Geometry = true := half0265_accepted.2.2.2.1
theorem half0265_role_check : RoleBinding.checkInput PartitionData.boxes half0265 = true := half0265_accepted.2.2.2.2
theorem half0265_source_rows : half0265Rows = SourceModel.build half0265Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0265_source_check

private theorem half0266_accepted : GramData.Row.Accepts ⟨half0266, half0266Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0266_check : half0266.check = true := half0266_accepted.1
theorem half0266_source_check : SourceModel.check half0266Geometry HalfCapacityData.lines half0266Rows = true := half0266_accepted.2.1
theorem half0266_box_check : SourceModel.checkBox half0266Geometry half0266 = true := half0266_accepted.2.2.1
theorem half0266_geometry_check : SourceModel.checkGeometry half0266Geometry = true := half0266_accepted.2.2.2.1
theorem half0266_role_check : RoleBinding.checkInput PartitionData.boxes half0266 = true := half0266_accepted.2.2.2.2
theorem half0266_source_rows : half0266Rows = SourceModel.build half0266Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0266_source_check

private theorem half0267_accepted : GramData.Row.Accepts ⟨half0267, half0267Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0267_check : half0267.check = true := half0267_accepted.1
theorem half0267_source_check : SourceModel.check half0267Geometry HalfCapacityData.lines half0267Rows = true := half0267_accepted.2.1
theorem half0267_box_check : SourceModel.checkBox half0267Geometry half0267 = true := half0267_accepted.2.2.1
theorem half0267_geometry_check : SourceModel.checkGeometry half0267Geometry = true := half0267_accepted.2.2.2.1
theorem half0267_role_check : RoleBinding.checkInput PartitionData.boxes half0267 = true := half0267_accepted.2.2.2.2
theorem half0267_source_rows : half0267Rows = SourceModel.build half0267Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0267_source_check

private theorem half0268_accepted : GramData.Row.Accepts ⟨half0268, half0268Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0268_check : half0268.check = true := half0268_accepted.1
theorem half0268_source_check : SourceModel.check half0268Geometry HalfCapacityData.lines half0268Rows = true := half0268_accepted.2.1
theorem half0268_box_check : SourceModel.checkBox half0268Geometry half0268 = true := half0268_accepted.2.2.1
theorem half0268_geometry_check : SourceModel.checkGeometry half0268Geometry = true := half0268_accepted.2.2.2.1
theorem half0268_role_check : RoleBinding.checkInput PartitionData.boxes half0268 = true := half0268_accepted.2.2.2.2
theorem half0268_source_rows : half0268Rows = SourceModel.build half0268Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0268_source_check

private theorem half0269_accepted : GramData.Row.Accepts ⟨half0269, half0269Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0269_check : half0269.check = true := half0269_accepted.1
theorem half0269_source_check : SourceModel.check half0269Geometry HalfCapacityData.lines half0269Rows = true := half0269_accepted.2.1
theorem half0269_box_check : SourceModel.checkBox half0269Geometry half0269 = true := half0269_accepted.2.2.1
theorem half0269_geometry_check : SourceModel.checkGeometry half0269Geometry = true := half0269_accepted.2.2.2.1
theorem half0269_role_check : RoleBinding.checkInput PartitionData.boxes half0269 = true := half0269_accepted.2.2.2.2
theorem half0269_source_rows : half0269Rows = SourceModel.build half0269Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0269_source_check

private theorem half0270_accepted : GramData.Row.Accepts ⟨half0270, half0270Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0270_check : half0270.check = true := half0270_accepted.1
theorem half0270_source_check : SourceModel.check half0270Geometry HalfCapacityData.lines half0270Rows = true := half0270_accepted.2.1
theorem half0270_box_check : SourceModel.checkBox half0270Geometry half0270 = true := half0270_accepted.2.2.1
theorem half0270_geometry_check : SourceModel.checkGeometry half0270Geometry = true := half0270_accepted.2.2.2.1
theorem half0270_role_check : RoleBinding.checkInput PartitionData.boxes half0270 = true := half0270_accepted.2.2.2.2
theorem half0270_source_rows : half0270Rows = SourceModel.build half0270Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0270_source_check

private theorem half0271_accepted : GramData.Row.Accepts ⟨half0271, half0271Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0271_check : half0271.check = true := half0271_accepted.1
theorem half0271_source_check : SourceModel.check half0271Geometry HalfCapacityData.lines half0271Rows = true := half0271_accepted.2.1
theorem half0271_box_check : SourceModel.checkBox half0271Geometry half0271 = true := half0271_accepted.2.2.1
theorem half0271_geometry_check : SourceModel.checkGeometry half0271Geometry = true := half0271_accepted.2.2.2.1
theorem half0271_role_check : RoleBinding.checkInput PartitionData.boxes half0271 = true := half0271_accepted.2.2.2.2
theorem half0271_source_rows : half0271Rows = SourceModel.build half0271Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0271_source_check

private theorem half0272_accepted : GramData.Row.Accepts ⟨half0272, half0272Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0272_check : half0272.check = true := half0272_accepted.1
theorem half0272_source_check : SourceModel.check half0272Geometry HalfCapacityData.lines half0272Rows = true := half0272_accepted.2.1
theorem half0272_box_check : SourceModel.checkBox half0272Geometry half0272 = true := half0272_accepted.2.2.1
theorem half0272_geometry_check : SourceModel.checkGeometry half0272Geometry = true := half0272_accepted.2.2.2.1
theorem half0272_role_check : RoleBinding.checkInput PartitionData.boxes half0272 = true := half0272_accepted.2.2.2.2
theorem half0272_source_rows : half0272Rows = SourceModel.build half0272Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0272_source_check

private theorem half0273_accepted : GramData.Row.Accepts ⟨half0273, half0273Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0273_check : half0273.check = true := half0273_accepted.1
theorem half0273_source_check : SourceModel.check half0273Geometry HalfCapacityData.lines half0273Rows = true := half0273_accepted.2.1
theorem half0273_box_check : SourceModel.checkBox half0273Geometry half0273 = true := half0273_accepted.2.2.1
theorem half0273_geometry_check : SourceModel.checkGeometry half0273Geometry = true := half0273_accepted.2.2.2.1
theorem half0273_role_check : RoleBinding.checkInput PartitionData.boxes half0273 = true := half0273_accepted.2.2.2.2
theorem half0273_source_rows : half0273Rows = SourceModel.build half0273Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0273_source_check

private theorem half0274_accepted : GramData.Row.Accepts ⟨half0274, half0274Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0274_check : half0274.check = true := half0274_accepted.1
theorem half0274_source_check : SourceModel.check half0274Geometry HalfCapacityData.lines half0274Rows = true := half0274_accepted.2.1
theorem half0274_box_check : SourceModel.checkBox half0274Geometry half0274 = true := half0274_accepted.2.2.1
theorem half0274_geometry_check : SourceModel.checkGeometry half0274Geometry = true := half0274_accepted.2.2.2.1
theorem half0274_role_check : RoleBinding.checkInput PartitionData.boxes half0274 = true := half0274_accepted.2.2.2.2
theorem half0274_source_rows : half0274Rows = SourceModel.build half0274Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0274_source_check

private theorem half0275_accepted : GramData.Row.Accepts ⟨half0275, half0275Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0275_check : half0275.check = true := half0275_accepted.1
theorem half0275_source_check : SourceModel.check half0275Geometry HalfCapacityData.lines half0275Rows = true := half0275_accepted.2.1
theorem half0275_box_check : SourceModel.checkBox half0275Geometry half0275 = true := half0275_accepted.2.2.1
theorem half0275_geometry_check : SourceModel.checkGeometry half0275Geometry = true := half0275_accepted.2.2.2.1
theorem half0275_role_check : RoleBinding.checkInput PartitionData.boxes half0275 = true := half0275_accepted.2.2.2.2
theorem half0275_source_rows : half0275Rows = SourceModel.build half0275Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0275_source_check

private theorem half0276_accepted : GramData.Row.Accepts ⟨half0276, half0276Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0276_check : half0276.check = true := half0276_accepted.1
theorem half0276_source_check : SourceModel.check half0276Geometry HalfCapacityData.lines half0276Rows = true := half0276_accepted.2.1
theorem half0276_box_check : SourceModel.checkBox half0276Geometry half0276 = true := half0276_accepted.2.2.1
theorem half0276_geometry_check : SourceModel.checkGeometry half0276Geometry = true := half0276_accepted.2.2.2.1
theorem half0276_role_check : RoleBinding.checkInput PartitionData.boxes half0276 = true := half0276_accepted.2.2.2.2
theorem half0276_source_rows : half0276Rows = SourceModel.build half0276Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0276_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0261_check, half0262_check, half0263_check, half0264_check, half0265_check, half0266_check, half0267_check, half0268_check, half0269_check,
    half0270_check, half0271_check, half0272_check, half0273_check, half0274_check, half0275_check, half0276_check]

end DiskCovering.N19.Hexagon.GramData.Block015
