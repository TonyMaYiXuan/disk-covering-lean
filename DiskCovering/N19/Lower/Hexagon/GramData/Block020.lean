module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block020
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7512, String.intercalate " " [
  "g 18d 18g kx m8 5n b4 5v 5k @8,2 2v 5k 3a 1 1 89oqgw 1 dz5lxb 0 1 1 5yc1s 1 1 gjdgxs 1 1 0 2 kykd7 0 2 9ikgsf @i,2 @f,2 6 3 @f,3 5yc1s 4 i1fpj @6,2 \
uqa7t 0 1 1yynz 44ud8g 1 6yex 4rgu8 1 70di5 @6,2 s1ij5 @f,1 7 1cn49 @6,1 4 cbrwr 22f6m8 1 zi2d @r,2 1 0 1 @3,8 5 @1o,5 @23,4 1 @10,2 9 @c,3 ntc74 1 29 \
@c,2 3b2oxn 3b2ozk 1 1x @c,2 b @9,2 b @6,2 7 @u,3 @f,2 @u,3 @2f,4 @13,3 @1l,6 @1i,6 @3,y f 1 gjdgxv @9,4 2 0 1 3 0 1 4 0 1 8 0 1 g 0 1 1i 0 1 4v68bn 0 1 \
bo78fi @l,3 pvw1h 1 o @x,2 d @o,5 6 @x,5 3 @3,5 2 @3,b @2x,12 @3,6 7 1 gjdgxp @1f,4 6 0 1 l 0 1 1yo90k 0 1 ekp7u5 0 1 y 0 1 c 0 @5i,4 @2l,6 @2f,18 9tu5v \
3pyj4 -15w7d 7fx28 1ceup evu4g czz5t @6z,1 abcbp 0 udein @6o,1 -2f2vl @6z,1 q 9 6q29h blt2by i -732ld52n bgndewow r 37cbdzejsk7 82xr84u5szk 10 -l6zz9 \
anvjf8dsnqww 19 mogle67h2tp1bwsolblbw14phu3n76lr 9oly5ng73588mu6ijfiv27zng6idso9b0g j offpsxltxk1r 2wwg17ts5zwg s 6zkhnp6jcoaegaoo1 r3v7x1u44v6nx24g 11 \
-b4x6yg5ul0r 5f68s7kf868j6m0w 1a -4vrrrx2vgrevgz6zoi43nhxbuopr77dn0o7cr 6tevra1x56n0sr7oo19p15sbj80urz0hpyw3k t 4of7lfu9g0p9b0wktmeo7n \
rku5ezd5bx4l9k3gn0qek6 12 -32gqskgk595dyf2d0qartpn 64mp7bux6nd0q4grp45v8hc 1b 6kaemnqfssckgm8vywqixc8to2tr5tulry7b2b8a6snr \
gp313ny4dnrxeoi8cuwn2fidjk2idx9u91dkaehziar8 1k -m3ygkwlwit27y1jj0g 1naicomzh4krjxia5q3 13 -90ys05baho3gc0xza3ld9zagg7vxr04tvdjb \
hjyqyzdyleuto9g7qat772qi5yfjzzc6323m 1c y7watv2r24wtbvk106kt4v37x9go0xmcmkti6tnyzfo7hub2rv63i0qo0 \
1le2cvrnz0oq8by4e0m2r2nrh7a778pv45hby5fk2sahq7tql4zhw7irlt 1l 108m2em0g7jujgg541cxv4qv47m4l0i85vr4 8rzdhhozapfeu4q3v5elljd92z7rzzo31j1t 23 \
-6ckl9skspsfn20n1e1qvttweorh950k09qtc 0 1d ikm4xh2d0x3gvgkw8r6ytkg0t9h62qy55x63l49zhfi5a2xd5u6brap41e6itvh8hjqnyks \
2fdaf8uj9sk2btuy9catur0csjfrucf27xgttqbpqa9nlj6ra3s5fq6nm5m3561syez101nf 1m -lg2ir0gkuadrf65su58wwji5kkcdtr5z81bsfay90memk2g2w \
2o7h5l1sghs9ek6srah5jid8fwk7cmvk3t2vt6k1ub61xd0773 24 -sjew71ul82x2c1exfyml910yxclk4aw8qtdd1h0u0ebsrv8sg 0 1n \
9b9jmvfj7khgapydzovl9tuiltymhivacq6n3zs6l7fsi3vo6womddlgiq8u603u4fbbdkf3286bmady9vjtkzkm68njde77vrr3u17r5kw \
sjebm4emyz6wuioozx0g18sakavlmq667mecsywws1rb94h45z54nyawg75xjf01eerpi8r6zgp17juzug1xirvg48mhq6eyh2c7vksu8gv 1w \
-93l3v1eogm3uohzid2x3nh0jjs1he4b91lim97x6c2dfp8cpfobukmfejtqvx2nffb1lpy4feahppxkh7x4uqk9tuv3tkb6yd5ki8x0969s0 \
dh5rhg2wuim9ietnsyl7kl5czl4x7qcwxlks1ohjh8twbb42ytlf7b75bndsu630nsz31m4uaqvtkkdmxdkwtv5um02mdd12a23rpwtm9zyn 25 \
-2hq0nvz7uq4ienhiefuxxu0s6fvbzu372g1b3lqjpfqg7e7ulc4x322xcw4k6xx2uweb3ijbw0l7fqb3nz884ruiqi8hdu8htqs1zlayv4 0 1x \
-r05fiosrwg7a9fzwsy11n0igxlmeoqid9wcdz5dq2k4rrxgndq31fp6jmkj0obwgvuoll7ddofzg3yn9wxs9pvmj19wfs91f3wcaezidkat6u7tp98g \
t718jedi8mdnt69gku6mj1yjsjnc7yesx3pxbri4svbo03zpf2t2wl588oidob1pg4kclv4al50geqj7n0frwa9wbx59t4wess021qk741iz6sx51st 26 \
uvfal6rismny8ra8zji0pud2o5rdpiu3oi7hvaelgvvxrxrdo04xcddaycyttu2g157flajctw4gmma1n3cyuyse2cnfgbt9ktmivmy4n01c5t3ry0w 0 27 \
-p6yixg6l4d51u8d2pt1udqskc6pd6di10g80jxgz69xy25bdb4wxky0pdrzinbgubh9n35xuhdcal6wpizj2amuci7qyhx6ql3zr5j3sr78pv4sl8s0hm0yhmv4 \
143rqg809trgztqc1imlvcmcgmeolqlwl6accueatgqzndolml45mwgq4nwulgodvf33vowhjuca9sfxa478gzhe6ymq6yj1mdvnpsipcen06cegt7n0pqwnww6f 5swj5z @az,1 2y7nfmrwkh \
9lhl2wqte68 @18,1 bwd40oics0gcvauw0e8 @11,1 36yvs5j2kkjjwsprrbe54nsyzar9p3sdif8qo @u,1 rwzcizdnjrrlzf8do8qdocr6pzdkk4uzie3o3ca8suu863va4g @n,1 \
68b60kjirt8fh6w6f8xpcwgfbct2vlu66luhwu9rs6w330kj870np22cqei4doeueahxjbs4oto63mihtsn06x94lnqth8cg83ycfri158wlc @j,1 \
30eudbbesesnvnb2ebdw5if78arqgo3s3t8w1t05zpfc39vhxsa4u2zmqelk08fv6sufmr0mt056eyom35db0g515s98k9t809oe8qyuh17l4je5ah2jmrk @f,1 \
2wqtj1dvl5ah92ggmqkbm1il3ca0ba53vjvbikiprlwv5ct3fci57n562wp7s6us9wa9flr73624yxti58bty0wxtnn1minpqran9yhbjqwuprgpgp7foqdgkowr4z5s \
8cx7hbegfmlasyszo0vwgy3crojj2isyzn5eh845tra470lqunsz5rkb0j1i3e5nxwfu18w6hdkrzd1jtmoh803falagzprmn6q129n25u8rf9ugzhifpnqya6oofl5jbz \
j1kgcfdqqqd4fmwvrexb7yi1ygs714rqf02o5bbqttcyrxr4bumq6pjj1nqluppgr7naqi1jo0qkyih1mlevhtm235ne9rnjr0n1kc4betrcr65crsnxld0997ho8viahiileo @d2,2 0 1 -ghlj7h \
@2x,1 -1jxaad 0 -6ugo7 0 -ryn57 0 5v 5k 0 1 -7qycyl @37,1 -d762p 0 z3sn7 @g,1 8z0yj 117lb4 1inwp 1ivb4 c5i9 dpts 0 1 ycp uv4 @8,2 12ieqh @e,1 -1qmhhl \
1njchs -fgv27b @4,1 -9ve9nptyzah fcbocvl9ve1 bqsmceh9gqo 0 1lludeohixfpnln4z 1rflwx0h1ep5s9fgg 4stj481gksb4ysxex 8t61kl2d71hsxb5a8 8eg4cn01dw9phfg1r \
71qfno1w5msn51pts 2y87xbuy859ads0f9 6efdhmpy3pqumekjw kqso2t @e,1 @em,4 kx m8 kx 0 5h b4 @8,2 18d 0 1 2 34 2 90xom5 @ee,4 4 7spl 7fx28 2 8qhiiz @en,5 \
8usuf @en,5 dwwgp @6,2 fr8bn @f,2 6zscl @6,2 4yzu1 @cq,2 pn7qn @6,2 pn7tz 0 7 bocf 0 4 2ijawx 0 1 91xkn @29,1 4 @g2,4 @6q,7 5 1 gjdgxq @9,5 89oqgv 1 3 \
@9,2 7 0 1 9 @9,2 19 0 1 89oqdb 0 1 10 0 1 l @i,2 5 @o,3 @8t,5 @u,3 @10,3 @1i,7 @1f,6 @3,s k 1 gjdgxu @c,8 89oqgx 1 1 5ighna 1 5 @f,2 3 @6,2 j @6,2 w \
@f,2 aoc7b5 @6,2 5v19fb 0 1 p @f,2 d @c,2 7 0 @o,4 1 2r88tn 1 2 @13,5 @1c,7 @1l,6 @1u,9 @3,y 5 @ee,3 @9,3 2 0 @dw,4 b 0 1 1d 0 1 gjdgsa 0 1 20 0 1 j 0 1 \
9 0 1 5 @o,5 @ek,9 @26,w uu3i19 @8e,1 -2hl9ot 0 -st7kp @8r,1 1b3ejj @6,1 p2fph 0 8dghj @6,1 -5o5g1 @6,1 q 9 @c,1 xcmsy6 i -llznco8z 1569himio r \
3w0npcglo49p 7ns52swjt91c 10 -fs0ezqrud a7pirqjef01s 19 7lhknfb91p3bd4pk37s2pr6hpd7amh 12l6cas6uyekf2bq4ip7d3mwf1cxv8ge8 j 9mwa4xcnxrwl1 ahfxee1khni8 s \
1t5ltg4u8mmve7u3j 1y83e1w625bpen0g 11 -1nr3onwteyy1hmdv3 7swdk7ko8latmk1s 1a -r5ptivu69fey823b8ox24fbj2xd1a47oqkil th7s8m5gthbz41fl8xorxrsbou38ndd4wwe8 t \
7qewkz0gmala2bbqov348s jgcfawdigxj0incbhyg1jl 12 aju27g1tk4ic00d98iy1z1j pxskej60mkpcov4fbxxe240 1b 2nbonnt6u31ahlcn8ksl07hplnbq4qm9o06fv11lt4z \
wnxlrij1d3z0xoiogdfeyka0o0ftl5b7h7vlo8fg2mo 1k -bbwavu2dur997fkb8jk yuqc6zozpfxne9hlrtr 13 k292hl7rexszh5hlisqnraoyibm8tpxrvqd \
15rk1875u82xivivg22atp1u3f4iwtrk8zi3 1c poarh1v4t8nm0rnz56vnp81voo15bu97ltz0n86x8f8wybxje258bs aiorra7ds9tgl3n8ullog0xy5e4yfji0segtth264inndcreujr09sp 1l \
7ofymdi0veaomuym82tiordd1sciimbbqww @6,1 23 -6ech88s18e04frpq0i78c071rkepkevcow0 dx6oeqdy2oz6aiahcorlwcm151iaxx6qzu1 1d \
-1fa8fi1x5p3fnlgtehyaxuq341luk9mptq1qwws5ezzzs29ysleitet7qdhwidqy5b6o3 17fhsojm59amhdsk100w16r62v1o2n9cr0qr9f0808ltypqmyl49ynbebc4rl90syhurj 1m \
4db8p37lr0uystslsy20za6mhhhhyokpgs5q9fupjb9riw80 bhuluzss79pjvlslkhhe3gtx1qotbud6iopi4xrmuxsuswwz 24 9nz5d830betbl41nanh5tr1y1dh0vsubiph78vcpvs4g9340 0 \
1n uc8yiqrttwi2642v8ld4ggj2h0eofmetg9vc09nw4adzzbnece8kl8fec9u3xhnrdkh1017mb7hkw5r4pjy8ns3d1ql92fnyk60kxs0 \
2f0ap9esqdc8cd1qr25cpqbhu3xn88ou8otxi6agykdhjqpobgipxhy60pyglwp2winx1cr6akuudtx84mdu3fi44idd6lsmle88q4ph 1w \
-1pzbf16g7nxr9mbqfqfclu6kx1eyst1kwrdqy3kx5ave56c1dhgtulyn6b1hk0vz468ytb7hxgxxzclsumws9ebad38kksa5yivbki68 0 25 \
-9th2gjvgzynyu6q04znjfxm3muamvd2f4wrwqizwmq5o9v6ym8hxlqkhf38iktitz6vu27qw02w4vsg5grpsnlwd8mxwnfcct6g0e8 0 1x \
-72bjl9q9s7hye1axpzdhrpmnmaczei216rytxiyt2wsslapsv9bwlgctnlb8595pfu5d31k61et7gc4pitvb7wyw5ooycpuequz8wbzokciwec32i \
7yftbcyje39hpbgvdbyz8yjgr6h4r6zlqjtg7t8k0t5k4sm862lwl31jdq6br2899ezw4hwz1wggnax43szjyonzlqh8oqi7bt64ekff6dorbjnzv 26 \
fxlnytj910g42ao0tgfvuwkz3njsaxyutkczfsr0oh097mqq2oaxssjgq36mjibdwxdh5ipx9lqmj18f79owqhhjjxy7e5xa1bt07wy88q7cxvk0 \
f2q6a5lv22e70lqa6bbbu8lq28hawktkcet9vurkvulwgnwn215i5uea72873wn82omj6mksire50kouiktgzeixcrfm56n4esqrajrbpco6aibd 27 \
-4hh32dzewxwxtmg0cltdilmnc507bwy7lw40royjr5sc99v0x9n2fxktp74f8wiadizgj2zy2quzk9omxkoftcvidiahr1eb57q12gz50at88walow3acd8g \
7hex1nge0p67wn0jlj4ftxcdgae64u281whekit7wm993uvm5sflg1d7ahdlbxgkef7t3hvjb6dluy682vgjyuquj7apwcd96vk9wky9kjxexifrjpda180f o0gf3 bwo3k 8hq7z20ju5 \
fbka5lt3mi2o @18,1 5y2fgjr3uyiy40dk2xvk @y,1 3dnc4bkqntfqd6nxlq1t8hi15bg65g63tiww @u,1 amkbph3tn0itfvsv1wt5l4rr7icgxdoziw9nxjlfkesxk1g5c @q,1 \
1fjg8bvlfxnc21frjnxgv3e5xun9mhvkifxlac7jrq0yj88uf26mg14tc9p7pvocp6snakp9a4xhias6cmhw51nfohgf0hzdntw219lvk @j,1 \
1j356f9o62679fhq2klvy5t9bjxm0z7i7lfgby65flx3e47i7acp4fjtm2ibuwo4so0chpt7xohcc4hx179bpw4ni7o6mf2a7njr0qby4nwhvnnafytc @f,1 \
k5erz0rwbnz4c7xpz84k9jza3pzbn6k2z5wqtk5roby02l9q8eqb1h7l806wspn489mnrpoinr98i75bjboe3u0eg9z23zbrz9nn7kekwiepw1ql676h5tfwi4n4 \
pfx9dafmbfdajos26nnkaot7olfnum990k8gia155rufvvia93u7cg6n209z7t6f0zlw2k3nryl9sop5zr4bbhhw39a1lvxyft0mhm8dfla49skn78f8sejwzuo85nb \
1kuvtxegp4aumog7lmxxw2dtnzo26bhi5h3cohe4ebng5gl93uev0mkzsveshaywoi8u1crm6wxuns2412lfcgztp6o545jml93450057ve48gh3ahcd72kvfvel9giii3uo kx m8 0 1 -gi9a6h \
@2v,1 -1 0 -gxiil 0 4ak41 @f6,1 @eq,4 -fjruw5 @c,1 rzrf3 0 286zb @bp,1 1kxk2z @c6,1 @ec,2 c5i9 0 28asz @c,1 @ec,2 1inwp 0 26jb35 @6,1 -gh564t 0 -3npzff \
@g,1 -izg9m9ktx5 vajfovj9fd ovjbbw4vpc 0 36tbvpfg57opp6yb 3ldq6um1kp0y1aps 9kfzn4acfn253kux hywmy927vh4q6hkw iztbkqb50zkeqavp ediwreg6as3s56v4 \
1nn3ckhb8l3vpb0a @7,1 1eq4in @f8,1 @e4,4 @ee,4 1 2 @a,4 5n b4 2j 2 iaa04t @dz,5 iutbz @6,1 2 gs2j01 0 @9,3 6 4r9o9 @f,5 dqyth @6,2 fzovv @ee,2 3nf1p 0 1 \
22eat @2a,1 1 cryjb @9,2 36zur @2q,1 7 ilnl @rg,1 4 190ni1 @9,2 2i24sz @o,1 @ee,c 6 1 gjdgxr @7t,5 5ighn9 1 7 @9,2 n 0 1 49rznz 0 1 c9lh6z 0 1 t @98,5 2 \
@l,2 4 @l,2 @r,3 2 @10,6 @3,m q @c,9 @20,6 @az,6 14 @1f,2 1eh3f4 @c,2 1dbsq7 1u5hvr 1 1b @9,2 h @o,3 @9,2 @26,f @b2,w e 1 gjdgxo 1 1 89oqgu 1 1 44ud8f 1 \
1 1dm4et 1 3n @c,2 89oqdz @c,2 9 5ighn8 @cq,4 5 @o,3 @9,2 @r,4 0 1 @10,4 @1o,j ufdk2n @6b,1 -2g9aaf 0 -15sn 7fx28 4strb @6w,1 6crdx @8q,1 2511x @6u,1 \
-5chxp @cn,3 -1aftk wxev2p i -17s3w9i7n 29ay167i8 r 7gy634shtdjb f4kk7pll9r0g 10 mgwlzrvnr u954ff76ji0w 19 11qu78bqfyefji6xp833gofp140wux \
n7ek7efyeqw9ati8ww2y1r39eatdfcw j 1bdlx42qe45jv 3npfuofpl1a8 s a72o5o8uhewetusj3 r86n0qw5brpug6ps 11 -sal4b6hjbuxijlbr 1igda1hsanjfowdfk 1a \
-12r0w25dkcbwutblm7htbx3xhp6p4whjs0x 11lambee7l6b8nyhj9f2oddl8yfh6snfegw t gujh5l3dmwnlbt99z021kp wq5h5dupulnlr9vjt3jlcno 12 -44zenxwgg262qdoc562rmj5 \
ltfnfl8h8efqi6l17ed28fs 1b 5xdyl2z8d27bxh9ldjcowoe7l72oc9js4xgjvpbkl3 gqg9hn41hq5au3n220w93l0nkfvywgv41p31rxnf3s 1k -2894r4606lnqgpw0raww \
4vwaqbsnbil30184ij9l 13 -zpegdz3dmtbth3favqcwjnzz43h46zpskobl 8782cwqkr7np6e8fgtmjpe4o83psj9ie8z7ua 1c \
23ovdtmzxcrycqrdb44q9t9vt0l6vcu9hnr7rdhnv70vidc20rfh98w0 3580r1sov0al5ouiziyfq0dg2a5qe0ilzd5xei67cbpgqn7bv2e1x195 1l 1vwx53ou2b9rbrf0unqrl6s6qkh18zint8n4 \
43m16gdadltul747qet9up2c41uw9mr74hlx5 23 -3jgiv2phoqpm01iupumynqbkwp3ce5x9c8ydc 0 1d \
-1jqe5rumiuooptclpawtaxdvdpr8ga6hwu05n0p51exwoc5nq36klnrfhqzxz1q6r2kn cit2uaicgyhku9tu8og7vb69h9jdr8zjaocby46pktdlnajuslqcflpw0h63gji9nopi 1m \
-a8lfvg4eo1f45688op6vllke3qng0j1b7ts758kxe3tb0vvs 2pye2l2gr6r1y54ygg1o8h6anea5g23j3sigvclf9ss41j449 24 -6d6080z5dal8qq8ig52t3xlsgmdsjwbqpzlfynlsbpm0mohk \
0 1n 36n5prd3fxtzeqcq7qtk6vk7qq258xliym9a1un3ue09r3g784v2ntq6elg6lp7evv445li69nhjcu1rm9xa050hbizndz5d5tg5c \
90stkjgoad0pe90i2yp7o1zfht4nno68qe45gu6fpbbu7n76p1hst9v00ih8565npi9c4e21kvo9ttd20tw7x4soikqyvya0cna07 1w \
-6ehcm2rto6asa7wuwqor2ic6aj9fzzhd2kgj9o3cdgm4jzcj5323u01zvpa32vb2yzktygh9ba68q8femjyj75m535nv25jmc0lc0 0 25 \
-3z94ibhqtyap7kz53z0fyge4he7nvi15crdd5u9wlohdavjipi6g339tdtk2ldfra121y1uj9tmv2b9ueners3dmdmf1gwpgt1c 0 1x \
-qbl4w4n5lmv60j6pi2hf5r76ncmw53wvcbok3v4xudft9dk33di022ob8xippgiwlq1at1nbstom43g2k9j8pw5nhlfgfghkytjedynoz685k9 \
tg444gtmz63lfk90jfpkpp79rn5e2ud8q38ce7qchw89vqzbf19orggdgztml71qgveujy4n0p6jbuh4mr2jr37j2fhba2mu8el4rmvsmtiwm5 26 \
urekkrahxc4fca8nuq1ahfa340ru239vzm4l1tx9h7540x3ymqkgihvf8hicg6tfvjg5a2figzlo8e7wgxk3vbiku5uxp1zr7vvr8h4mc0j2di 0 27 \
-16tefd5q8pbrp1pg29uzf6w8md5fq39se4z5z9lxwc5umydtnjqbzvzkrabugu2pjbv14ytzxrsxqzlqeifzv4kmdzlhzdfgwv842dzq19d7kismgwbdi \
1zeicnnj2jz7wbfaoz6v5pi2l6lv2lge16zu36k35761sajqin4atmeu9ibxqw0x6uw2brj0ninjn39rn2y9cxx7gdhyc4jdnlhmg2fhiu1evo5pu2qr5 @24,1 @29,1 eteu01rmm7 3s551xeebfr4 \
@18,1 15hyervr5z1wtph6s1qf4 @11,1 1w7penumjezjsvgo29pvegzsuyfnh50o5272tc 85v67r7e9k95ufevdc50pfivy6ugc6albdjem1s9tecc4lccr \
2ci87i23bzb0hs0qe72ph16hx9t3d1k4vdzgb1axdnqm383xfk @q,1 \
54g2j67cdpkwrocy8b3nnmg4nanguqxsx875oiezyu8jedv8cj1fgbkk9qbzxgctebtcwuz57ar4xmx66v8iewt3ryl62dwmmi0ao0 @j,1 \
1eghl8r4vvobk9ky25inrw8xrrpjdbp9rsf84j5mqxq37gyblydwfim9o8it7pg15syx31zresqvwopnqpvukch98pohotz2ecds96p1xqfw5t7400 \
dvtkglkphvuja7z2uuc23yii4a91i66q8cyum9wm0e6ci1u5mhu3rcvvukbk886gc08gacp4kmkthmwdhkntilgg6mhocvrnl6fd4h0enu9w5p40uj79z \
11adiavfu7q8ots3rp8eroxgzpsufs3h8rrispbbytoovmk3z5qiysd3p1gg45kut0kfq67gpa6l8iuoreyhyskvotovh7p8z9uhtj53eutxdm4n5qbr1679c0 \
3ceqjtqkrz1p4ywj8w32jwylf3wgqu7er691ofp8jljty5eu507y9emu8ozvkklxdi0970ve46m4qdtn13bk2s5bzdzjpzim76lkm5n958yomdu4j0ryv32niv6v \
7j8ri64tthcud0kd2ma4vav8cmqs0oero0pj5wgrkt2jof0zz4ggi3hif7ys4532uumgjjjsl70md6d9eoiauzpmdqaqvhgnljk80sab8y05dvtc5scevvgk3z9pleyo @cn,6 -rzrf3 0 -lyqoh 0 \
engp bwo3k @cn,6 1 0 8mctl @a1,1 5xqcmd @6,1 @cn,4 0 1 @cn,4 h4dt1 @3t,1 @cn,1 @e,1 @cn,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 3599k9zi52cr6if5 2ewkwbjdekvey29s 9k3gry4x423jqh5 @7,1 m5ax99 @g,1 @cn,cv 2p @13w,3 @a,2 5h b4 3k 2 \
ru45v tro8w @c8,4 ce1q9 @1m,1 2 elj847 @ch,4 6 7 @cn,5 d6b99 @6,2 1kx1r @o,2 3dno5 @c8,2 9j4gv 0 1 pctzn @c,2 cof0r @9,1 b lw63v @13x,2 2fk82h @ck,d 5 1 \
gjdgxt @an,7 3 0 @1cn,4 2 2d1x9z 1 1e @i,2 1dhjmt 1i4hwj 1 4my96 0 1 1s @9,2 2 @9,2 c @6,2 8 0 @yc,a @1cz,1b @3,c 6 1 gjdgxx 6 @dt,c @1u,4 5ighnb 1 1 \
3b2ozl 1 8 @o,1 1 1 13owbv 1 b @c,2 p @c,2 5ighgc @6,2 3i 0 1 21 @i,2 t 0 @1je,4 b 0 @3i,4 2 @13,5 4 @13,3 @9,3 @f,3 @9,2 @3o,18 4 @iw,3 @36,6 4 0 1 a \
@6,3 @gh,2 dwy76y @i,2 2mf9m5 0 @14o,4 2 @c,2 a @gk,3 @gw,8 @13,4 @gz,11 @3,f 6ff9wp @9k,1 -lbtc5 0 -2dxcd evu4g pflor @9t,1 pa7wp @9p,1 hcldz 0 -61frt 0 \
m 9 @c,1 1enw04 i -1uncst71 3h3fgpvk r 2ldz89xrjohp 5672b8dfa60w 10 -lzy7t 6gqtw1gs3pj4 j 1ah0fr4n hc1idy4g s 37f71w5kx3p5 3l08ba283qhvk 11 -k387f94yxzz \
w922tik0xmgw t db5u3k66r7eb26xg8b2x g0x2czadb0nq8zids3q8 12 -1jxg24vce2molg702bd7 k15by83ymrtnt8dz84ns 1k -11lf83wb6cbzhts0 arlme10k7bn2ejjn 13 \
1quq6188pxys8uouoyhbr3daktn0b0ge 1979mbacuhd7ls4q82sgtrlajqx7zbi43 1l 27kfjalqp36w6ior5qgl21s45d2x0kcg0 7ya0xbhld1zo5y5y35oakiqut2iejoupv 23 \
-7xcy61qfhtsdlslzot5dk4it7v3gf4qv4 nuu2rygs35z0huhu9h0vpk8kf7j7n2k5l 1d -6d2agyfsb3jnmetjscx33w67d4nlc3fyg0hejzu0im6dc0 \
pxqph4lnyofieh5075l26rlkt6ijimcfokvp6qlybmevlj 1m -1o9u0j838oq7kqry4x9uu4zrdmlshi19drha42vuwu1g00 0 24 l30dslvsbtg9ym85bqx5bswpgbsokvtax5ibhuagteosg 0 1n \
-7cpfw8r0d2cvpe42yndkj0djebv0xesj9mw8l00yttf1lx4c00 bls5z6vd5c1hnb98uvkhgd2o1lmbrwjl6nonbmnztahiyao4eid 1w \
-dqfeq1w4z1bv3jsvr2ct9nrn3jeak2v83jepjw5jm6fzxd2jryq ytchxkm3g04gxxrqkmpgd3804suzbpmrjz1xyvzzfvgkuw0d7j3 25 \
-4kfmdo1bqgue2v6kvzjmyufgj4rzvyk3cukzeqm38ui7v4s5wia @6,1 1x -11tkpb30fayare6cn3x1z290vre52bsxc8ikzbk13vgzii2tab244mpzmvvzqq \
16p38ge7ntfz02xe5trn42c7u7aud408xied67j77tx38lpmd0j4prjq1midj5 26 ewvzu23a2g945wyv2oepzancb87013gdhs84rqp538z5jk25x9ojt9uqj0g0 \
e3nuv6cfsjt2c72d5jd8xst0eaui79nr91rsswrhg5n74ux5aewlpxxdf145 27 -1zsmcfxpqvm0jskn8mv36i425fxu8au358lfn2pi6ewxnjl3vn02chy7tdowquzjdffdo \
3cwsqi11aws8301n4q27efhno0f852pqaizoixztzuan42celllgt6gfxehdl1mtitd2v cnz01 7fx28 4dykyt q6m9gd4ym8 @15,1 jnuqy4xqmyv82328 @y,1 \
46baxxhi7tg160fmt5xyxctyhqtvh0i5fk @x,1 7zj1d4skj78lf700ymnq6y4gogxgl6lxm7cfo77c53wndhc @n,1 bwydt19ahfzef15waaiwcyo7zwypn3ps6veqfqtq6svpoxewyr5s @j,1 \
2g644pduwesxsuwjprzovhkdcn05c1db3mwnyondbamutd4or6li5hx800jy8e8 @f,1 90e36am75yltaerio4p2mwox7fdsqq58pu4po9115va7w1j31kdr8lhaq5pw77d7102e5xatc \
61ivmqngi7tmd5ztfb0rxdamrm8hegoyzxfib2skq36ecsovtgt1tqe7uo0qko9zgyy7qjwmru0yb \
dgtvvuiasn43rr2ixx1om8tguth44z4vgt0lvzh488mvep33o0u6ypuz4an423nj4x265aekeyhv2sg00 @fe,4 @1j2,2 d762p @2r,1 -3xlqn @2z,1 1dxwud @e8,3 0 @1j2,3 1jxaad @8,1 \
3jdbb @ir,1 6r4i35 @fe,5 29e49 @c,1 @fe,4 bb37t @e,1 -bul7r bwo3k -el4qql @g,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 \
g0yl8wqltc43frfvf uhc1abc6envz42tj4 21ufbkuky6sma8qif 1iv79ikepxlecsxvk 2xq8qshidcmjnqsxx @7,1 mzg9s1 @fe,9 5n @1j2,5 2v 5k 1n 2 9t9wjz @1j2,5 53xvt \
@1y,1 2 gjzscn @fe,5 a9ql @1vg,3 @f,2 77oy7 @l,2 8ghrx @ez,2 80bwh @i,2 5mq0l @6,2 obhh evu4g 1 6r75h @6,1 7 549jf @fb,2 91vyl @sd,2 3mj8v ntc74 @fh,c 7 \
@ns,9 7 @na,2 gjdgw5 @c,2 4 @9,2 @nm,4 @i,3 @ng,a 11 @9,7 @13,5 d @o,2 3skj3t @9,2 2zesw7 @19,2 @16,3 1 2r88tm 1 @os,7 @op,d q @1ua,9 90pjxp 0 1 7inwzb 0 \
@dq,4 @gz,6 @x,8 7upohn @3w,1 -anr21 @60,1 5qygl 0 1fahxb @3z,1 r0r5n 0 92wb9 @4l,1 -61vp ilsnk q 9 bhwx6 gyoss7 i -nhucp1ht 15vvgei68 r 2xwqa3ei4uq5 \
68fqplx3s9vk 10 1ce6p12ll 347vcsyjw4xs 19 2iov3nr28kyk0hxymxypsdgafy70dn1x9 sb3b6q7e0f2ocib14omf2720mks8jxxrsw j b7m92y2gybaxh 1fpgkqzws1cf4 s \
hkcprc2uzbej4hiy5 24ynw75zfeamyaups 11 -736xq6zn7vrghal 3uj70cwddbby454w 1a -ptkugnwkj3bjaewl4o2ngl76ajeqcjytl8x129 \
yy28yi1g5pq6h41ebzstzj6w58ghbmya4n3x8g t",
  "3vi0y669oavpagvv8fby3gz 1c7nz4n5yo39r1ac714u0keo 12 -d7vsk097ud79ikppuk9jq21 17e3ktdnd7a56byi6btjtb60 1b g2l9ng719yao2cul951cmfu73esgseni4703kg2c0dwmj \
17s7mbb3apr4ughzvtxinhzz12fg8e9vhgggefuh3sbvdc 1k -27znov15qzdxukbkh14w 5eclszk2u9hjkrpx5sgr 13 -ldvh5zr1jynmabfivhxlboxs99dl7vxh90xs \
1ptpif1n3idigtm9tq5fb2zpuehh5o1f2aj89 1c su4fvd2u8goi2k1jjzpe9kjsebrzp603z73s24uw6xtjbzprjzew6hmu8 \
18wzjwev39qo4qo19jaqvtyv6ezytlbpprvhnub4oj9ctktopunxi7fhsx 1l 1dkio78uec5zvm1pbgnac3uxiigxy958t2ww klwi50jp64i5lvf9wpt3ozwm4ttpw0h0rier 23 \
-genz6zgm2m4ven5wo7nc8mirw70vohdum41s 0 1d xqhtn58688apqfvbp8zad1oiv0pb12swgpz5z30rzaanv5q00xes168w0r70d4qwkuzkpr \
ckoola4mlnn0ffh6t9k504kitofwocmn1uk4h32bzawm4khcgchz9zljg5x3ln2sg624ckm 1m -9mdtnkdsan680enm3gz7gwbsbkqe0x1qv3koqaoa2rlic99c \
1duj3hxq0ue03i5r0v1tflomfpbf7yreuixlr2mgsokjebpqz 24 -bihiyr4w71hy5mkuu59fyoakdsa7048qkz568ienhz9xmj9c 0 1n \
2yjssr4k6the29rn1f4g23gskp85v08xr04ox9r1dniisb922txqwmbbz5lo2tv3qfsac2zn0i5x2k7layham5r4ywbz2w1ntjrltxe6b5s \
8br3nuyhhvczhyahzbdllylucr7aejpwd5ktsiemah7ahi2pdvocsdt90tebvw778lhklqv9d3lb4nbutrjotvc6q86cedukfpsw22t8e5n 1w \
-5v216fzd0kjalx1s3xfocue5fpd5tltse4sfs1d0sznn0fcx882323bwjpgepwuz2vte6oblm8wqc5fccmalszjpcitp85w9nbhraju7ugw 0 25 \
-1a9rbbfx7yu3ekdvy4939znq79u1wiamt4xtlxu6ofs8cyx8j7sel8ldkn5iz3lmrkb2jrb604ynkspk8roe6o47kjkroxtwamtlitdkw 0 1x \
-cn0tcjyiqfv0idn2muecoiklipci61p99p0y02lez1894sj1etwlsnj28jjyrsp456q61gqwblffblpda5q9a5sqqlt87zr266uyn6qfkmz1ncdz6fo \
e57lpdbdoc4ha4p4o0f91pbb0gdqvkzjyskayc8rt1n1x9un3esgcey2x4k0anbe34z1fzt85vl4546gm8gfhuvz7xkwhgtddsdfm6zn6jzn8xouizp 26 \
eg3a5dz5m5zj8y74l1cshifp5knyc2zfjb4r3j4uw56x6ztmtooftl07mj8qjf03gzx6ajrjlko2v9xhups2r79ucxzr74ffs1jg4dlzcfl5obmoe80 0 27 \
-nvkmwz3tj8i8fl5uggr8csvpb0nhxrmg8ri2ecpo1nwf53p9tdphm31u4bbkpnxx2gz6l6pw4snf1q0vddny6xn5b8xxwr7zlogbwib0wfvvceinxzyc068e80 \
1427ybcwysl80ahgwscdur3zk6e8adlc0rbvk91hbdvihzth2w6qmitx0122tmjupjb1joco3q1qf8ne0dc4yixf3am64k4npv9pbdipsgxy75r45nglfl3rq25 @24,1 @2b,1 o4hdydoud \
28spgf3a03k g71teyo8isgmqb5rhde9 39axg0mn286wo20g8sef4 @11,1 8dhbaym1v55939zr7ibthwib3ydjwysig07wg @u,1 gzm34xwwn7sl7menvhpf8qqzye4mvx5obadki8o89i8yjnk00 \
oz9azkvghm2yhuvhxy4stvtj29lv7n5p3gqhdj7uvflvgi845n12d5fr2g6znollpsgpt8ls3arxdxzkhan2hm0k6oj175jpb5eo68fp6gx \
cwvxtog8x8238kzawkt7mnvis8xtxutjdh4zl9zm75adldep8s01atxaunr638i1jn20nnubp32tzp59am7ka9j43k9td1ablga5cnh77egw @j,1 \
1r9dqcbftbrtbvhck9byyoti0f22fbxuwymlk8qgn4r2xvrj0irg614m9kr5nw927vf5m1t72d3v27k0dr61uhha2ihrvwh7awedrejh15g4ddkr4nexclc @f,1 \
2zgqx9uylmcdnifgvxyoix5b1dvdxqefmemzrgnute9er6uai1y6v16b872e6zb1s3uh6awb0osxgn8g6690h1n44f90awmojp5bf89rqtkvyt1o1tcjthsjwnekyyo \
b3a3aukqf0nf77t5ssustnjlp7fctcpcx2qi68w7a9hvdlwrv2n9ff7p1abwk84b8w1j4tj1rio30aho6xggbs4ikm502n0j2j5nixon9v446xkl3q55r5gfuhq8xz07lv \
pd3ydynko12f3l1qwesv0hq3dqx8qqzpr80kocc7kusdz1bilv78fzhhvj9b70r46h3ojhkptymghko5ya8mph2suzu81ckb0yh106sx2p2yzzghfuv6j9h31w5e461udvpyio @9z,6 @1t1,2 \
-qqbev 0 4e1t9 @s,1 @9z,6 @1t1,2 hb225 @g,1 41ewb bwo3k @pd,a 1wly4z @e,1 @9z,4 @1t1,8 92y8zgzr9o06guzj3 @1t1,3 m5hff9 @9z,a4 @4,4 1b 2s 5v 5k 5v 0 2p 0 \
4z 0 @2fn,3 cwcgf 0 1 7nasp3 0 1 d @2gq,2 61h0h @c,2 j5yjl 0 @1yc,4 2ijrh @c,2 @2fn,3 7j1hdr @f,2 @l,3 1l @ab,2 h @9,2 b 0 1 13 @6q,5 l @i,2 8b @f,5 \
dff1f @2gk,5 1rmzb @ak,2 dhfqf @x,2 5vjf7 @i,2 ja46f 0 1 mnou9 0 1 bbuj3 @c5,3 @1e2,2 1 0 @x,4 @8t,b @i,4 14397r @r,2 50cwz 117lb4 @1f,4 @c,3 5j @1c,2 1h \
@f,2 2t @d5,4 @f,4 k gjdh0n @95,4 8 0 1 e 0 @1dz,4 z 0 @2gw,4 2c 0 1 3t 0 1 6k 0 1 co 0 1 uj 0 1 3zd 0 1 gjd2uj 0 1 515 0 1 16a 0 1 k1 0 1 c2 0 1 87 0 1 \
61 0 1 4p 0 1 3s 0 1 35 0 1 2n 0 1 2a 0 @210,4 1s 0 1 1m 0 1 1g 0 1 1c 0 1 18 0 1 14 0 1 11 @2c,5 x 0 1 v 0 @106,4 r 0 1 q 0 1 p 0 1 o 0 1 m @3,5 l 0 1 k \
0 1 s gjdh0p @cw,5 3b2p05 1 9 @9,2 1 19sq8d 1 i @f,3 @6,2 10 @6,2 a @i,2 e @x,5 45 @c,2 6g 0 1 av 0 1 46 @i,2 ag 0 1 86x @f,2 gjcv65 0 1 6i5 0 1 ak @f,2 \
ow @c,2 f2 0 1 ab 0 1 7m 0 1 5w 0 1 4r 0 1 3x 0 1 3b 0 1 2v 0 1 i @u,2 27 @u,2 1z @49,8 1h 0 @113,4 9 @l,2 16 @l,2 3 @2o,2 11 @6,2 y @4c,b s 0 1 g gjdh0l \
1 1 5igho7 1 b @6,2 m 0 1 d @9,2 1v @9,2 @20,3 6b 0 1 e4 0 1 1aw 0 1 dg7nw7 0 1 111vnm @l,2 1rn @l,2 mp 0 1 ca 0 1 2n @c,2 1w 0 1 4b @f,2 15 @9,2 2t @6,2 \
2e 0 1 22 @2x,5 j @f,2 h 0 1 1a @i,2 e @9,2 d 0 @2n5,4 b 0 1 v @f,2 t 0 1 9 @i,2 q @9,2 p 0 @a3,4 m 0 1 7 @f,2 k @f,2 j 0 @3,4 6 @1i,3 @c,2 h 0 1 g 0 \
6rs4wp @bk,1 -22c2vx @bj,1 -34ll09 0 rguh3 @6,1 111kvr 0 1sijon @8,1 -h2sb @dw,1 q 9 @c,1 vjhkhs i -cz654hx phkdngg r 1gbzd5pmbn51 2wbs1v343c3k 10 f7jjx \
5xe9x9l3gn4 19 -2eisbnlb25j1w8m1dxj6t5epgo8ox0h36f9me8265ufxr jjej3xwm092jy28u81wmq2tlgm9xmsq1rfzl3iqnh6bdi9v8xs j -imyhtjq15xwf 3r4m23ns9d4w s \
-zawf9tq1hys9yisv 6zetsity0mgrwmps 11 -2z9v7o6xuqcl 6a9qt9qy7rf3ikg 1a 2zvwokt74rign1ntsn6i3nj2iwu0ns9stlcw6k6g9d25gzyfjs9 \
9f0net2zusm4rso03q6ap753istpe5g84lno5siu893z6ytqdgur5s t 5ibr9rwhferlkttfcbzgn51 6xosfa4ev6vvkq44w7owycw 12 -fyw6177rfbrq7v2tdqn51e \
1atebv5bscjh64w9x1fx6fx 1b 1vk6jk4as1aotwaxcg51hwhc3dwd0hva3fw65xf0n0883jppps3flxud tphzeesl18624psvxc17r4r92xwr1n5laz83ge31qlb5xr554hgmp2hv9ipo 1k \
-8bxq8bhwkhg3evxbls 1v3mu4xdn1oixr7g67z 13 -8x1d7m4d45imkm4e7xsiy7xz7vl5xp9cy40 3bipkgcln4d8ctfxoi4ktja7p8lcni3kl8oz 1c \
49pfumb8dl3amzg921t8bw1yzqt5totafqbhbwzz34bs3rn2r20b9i8nv5y30m6ajyakg 1sgt2nv6k4z7qn1ig1t7ox904xpys25iwvrab4x2yn04x713l4j5foug4e3p5bgq2eq3bt6ku5 1l \
xpe4tmhve61l9z9uuyqr6tvhhp2hxcq3pxc @6,1 23 -15mfjepaa77711j5a5ntamrae5194jzzvfnk 0 1d \
-1fd5qgtot4z33qm85r84chcirzp7bgevwufnlyf2mok06f5oy6z4y6h6gs79tuxjt9facd4iqjo59sl9o94l9bv \
ajg5ep1cccy2k3o2ua62uqqlcfdxvtwbdf12177wn9hykh8aa2vw5dt1tscjga67ik2r5gpmbhlqlopea538ubk 1m -21pc9n8sbrpjt7k39ab29b4uqoae3cvam0bqatp1x0t67cxl \
z69xxmy256g0unsl466r1z4x0zyiouyyf0u1lrbt1rq0bbog 24 -1729v9jta5hjovsw6nwt1cz64dmz02ko1aw5dmp3u7vylcr 2754dcommtni1wzjbidx6vg22b8wo1xonfsvllyhkczdipha 1n \
-4qioe71l4mexa2e3cfpb6ygb7pz0cqjdiiq3t5nr3xzptyn1xl5ztuit6kzw3rzej52ti70ncz9nhdygbn5lfmjj1gbbpbx490gvo98htfiytlq2dtp02scrvhghedkld3zuz7591c \
6tyk4zoq09bpgxjqchr558rz4sm2awspjen8thkpowvjp9uz5s3hdnr8hyx9i1xrqmsdvxo93wl67ug6thparaoy8zfm0xmq4zlci7yvpipo7uhkq0nv36eoogl6mdodwtan01ita51 1w \
-1augd10lfol7nu1iy5brow95dwctwqlnwkz1y4hfgnrftcn63909b9t49h593p3sgft6bqhlolqeypoyczsoz5ccrx3qm1sdoengo9w6r83jebk34ok5dcsnog1ibyw07olo13m0pxxc \
3lt8mmu1q4x6fxpewldbprmrjj3n7rb5h8q9nk9xk5cnec7ck1tu67jdhhfk0j0tn20zburst276a52jlkccoen62qp8mhqzsms9lm7eqgvjs539xqcleodr0wr6ht7vcbgm50sxgcnj 25 \
-1ah9plma1ve8rcpenvv29tjv71pr583tgfndbkuzj9v7odyocio4jk8ifymx90j0nnu2rbl4o0qczm9y2cq88zhf5x9myet679lamixgxbnl33uz10w2j9948l4fx8zipxp6vzmuz9c0 0 1x \
-8pqk1pygqu36yvuws9b8on4wruy2doykyano4yivdf4qbn8lx11e44lggmtpx6upiwsqqs068e4cdcn4lieb9lpbavgbsbt6pgazjvtzynl0vrcvpb5fcyotrblx0xl8bkyovmaiht4tfatq9mtpjk \
8t28p64s78pqqv434ga99jod540oqby5zt1vn8he9nrl3l0xt0bamgosfy0nqia9kyg5vck6q65vz6ozhth8v4sl0l7l9ii4v9j4jliuuzxaz06zizz0elv6sha3wpwzbhinr7aoek0s2azb3wrg3f 26 \
gomb2ilqhv3hd4usr1uc8a2kzgmkdtyfmuozek706t8h9w494dfjwr9ekd65s3t0qwehk1gnv080pcrwo3pqczys7cwryzh0lyt04imwfpoiqlbwsl0hd75jv8iggziekdiq7y2lyj0z9ta3f11hs \
f3j9rpxwwziezrmfn27aqng1yh6bjfca9ydi8z43vzlkqprbo0jd2ibn1mbez5mqpn1zs0yltfpitgm9f48zrnnabanaqlfnrvrn7vr6ma5nyam9h53g4gww7ohbudkjejqufrxqeo1c3y93m4qhb 27 \
-1wie8dgcnlzn5bmlw6upfp7a88pxe5fh9blrpk1mlfgcam74vgm6qaj5d7rsy4fbxd2s12hgx0aknhgm4ox0m982mhnotweyqsaaowymaozo319mzgtge4yzjmkvqr9ef0dscmlo0meksk1pxykfvnm9h\
e91dc \
36jomsvbrk41b1qrqxbgwq39olizc61u8s5ybx36pamspes347j1wafmhwcavkju0zvmwxms7wqq67h1no8b9nkea63jzbkofwoigx52gpf64ww4onkcwuprrfok1x25vqav87s5wbu67c3tv3a84ccpsg\
jm2n 4foep 4ng5w f79ojb84nj sz9simv4xczk 5lawies4x51kt9mcinx fbsn46ke0of38292jgg @11,1 q0sqttj3obshl0tp2zwjbyx06d27fyxmxx4w \
13kk6ocbbetr0yhrnr6ylfq115mgc0yubpwfssz8s6horcqn 50ewx7vbdt7ib9esbpmjs7cc3ptrnqdipx7q55tk0ip9awko @n,1 \
146joty6nxk2tqgcgp1mo47lnidl9hckdhlwz0w68pk1gddgpvrw8pwzaeoxoqdzn1my4kpd0qwjmvrybzkmhixjf9b55f2c6tyt1j74kunc99zlmg01qv6a7do7c5ij0xrmq14aepou8 @j,1 \
n2j0rr3al673amrbe90d66uonzyyw6xbk0yi71ss13f53rk5enwezichbcbchw1sqosget3hftvgs77n8k3bmjqejkw5mcr07iwkqmrdex3athnfgcfy8bpmvj27w0huvcm7h8yykvc4yi1thrbhce8 \
@f,1 \
729s90ypf59xaha4kf9mol1spzxx1is3ybu2xtkeybzo8c9gckmpm7iviu817orng6x3wyewp3abxwo3vcv8mj8z6k8p7pmsx35l7e70dycyi8i32a6czcwrcjrs6s3pf05v4x0ffkbqrk3v3j32nwzznr\
ud75brpc \
25nhlrxrrwj5pzizyrxd19b5br7hgsa0klydo42attp64j6zkknp1jajv4luxmk77ev2z85wkb43r2ixliav8nzbkprxibtheoyxrkwf4rabhize5b5n4krq0v575ma67r28v15ddf7qyvp7zr0cryj3wl\
v2v6tlvrou1 \
4u1yq3visct9kava6igaxfarw6r1ftw2e6leili8or67crgzblyq7scnf1272igwicb24vyk3p0dxihk5oidyakx6nofkdcuyc9w033rurnpn1ti1ygtln0is4ltc7r6dsrcxuwggr4iy9wsqmzfezwjzo\
t1dnq6zsoaffmdc @jn,4 -8onz89 @31,1 1jxaab @2z,1 -fjc51 0 ryn55 @2mz,5 -g7qck5 @a,1 epn27 @39,1 ef06h @g,1 3lk5lx @28f,5 0 @2mz,3 ycp 0 qqvgx @c,1 \
-ibq44t 0 -83bh1n @i,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 6nyod4pwv6ibg4dbh \
@4,1 2wtc3xf2nakudswof @7,1 2i71kd @y,1 @jp,4 @ts,6 5v 0 5v 0 1h 2s 2i 1 3 @gz,2 3xqq79t @gn,5 d @31v,5 @3,3 48ahtx @he,3 @f,2 1lv6aj @1m,1 5 @i2,4 @hb,3 \
@iq,5 t9fx7 0 1 hi46t @9,2 1wwht @jn,2 wipzh @13,2 f9x7j @9,2 1wqlj @1i,1 7 bfh51 @ug,2 18f2et @16,2 jxth 1uz9k @1jw,e gjdgxn @9,4 @s7,6 4 3b2ozj 1 \
bmnjwe @f,2 4wpwyt 0 @fz,4 2 @c,2 @o,3 3 @f,2 @1d5,w o @2jt,c 9 0 @hz,4 gjdgsl 0 1 2d 0 1 i 0 @1lh,7 @2jq,z m @1u,9 g 0 1 gjdgtn 0 @dh,4 f @43,6 @1o,v \
jos98f @81,1 -wnk3j @6a,1 1lcyu5 @66,1 1hporn @62,1 gdgq7 @px,1 ihktt @a,1 -16s1h @1vv,3 @c,1 4ifybik i -1zuss71sx 287vm4pvk r sey1lqrayvb 7gng1it0vdvk \
10 -5jd inmm3t0k6gow 19 1pyrv81ye6mqu0asl7c89jzummur 19eueaepi7ggzb6j80js57hjl1haps j 4uc2h66180ys3h tvarsfdcbaao0 s 5purqu7nylm5roxzn xcdv3q8ywq04xfk0 \
11 1ihk78q6i61 ku8nxtwltg932w80 1a -buj2m4u0ytenz7of7tkh16dv99nwe083p mjn6ovfrl3xc0aie4vwlq0gnh9lg7tvz4 t 6rpgrpgv1ye3waid42hjr87u \
ejssd73ljbmc6osa8csk2qaj 12 -chd25jixtxsvg5q66ekj5a6x bn1fhra2tuw9qy886omugl18 1b 8nhuh2d3jysodqy2vbvcsiv5ktr0nu1pgke7kjnf0 \
sc07qnsk4hv4m1ecc7k5ipc9dag16xn25qjltd3l7 1k -2v9rqa35g1a2l8e53pc0 cig5ay5llglar7w6jenz 13 -d5hpfmplat2xhvzmuw8njfelvz1ggc8be5lr9 \
boizsvvjotxusvv4tmrxfowozemumnxxdsz6q 1c 3rwcq07smxr7nhtmn7nav5kxna9s4v9jwzcidfa9y0ox1jq0urw5c0 bdg8m4ajugqzqogtqf41jh6yxoycdkygzedr07yvzphwsfq14egkg1 1l \
1hrfe1hmzmw9d8gyvsa02qxxoy3536tgood1c 5u9hwfxrueyxefxketdypugchpbfbbyyowhld 23 -2wriwgovbr59fajw657aehl4426yk7ifb99mo 0 1d \
ug63ylqu1ok48xfxvv1e1eziejdh6wt2ykzc2l1gafqpfwo16h8ukabhp4en35s9eww 1lsusjcldf19b1htxbjnr3x5pztkq864n8gkv0chb37nugsnq8ldl9wxiqwi135c1l7h 1m \
-1cixk3v7oage63j3y1frz4scpuva06nwz8m52cmgu6yvhoq8po 5xpq8wvfnlu7n9rft2cr3xsxbitu9u91gf0vw3pz9ajzndyea1 24 \
-2ibcrwe9jexmhh8orncz49z6i162mliyophktew8mld84gfwx0 0 1n \
63hf77lj7n34nyw0yr7zzw6zqm4w95l4hs5otjgiey8o4ged6nwn3p6q44o1ubpzjzt3uu2cd3b0i8a0gobrfvg4psrdyp6efuv4 \
kpzj6km6xj7rmyxkvry8fplj4i59ptakdfi8pwe1rgouzsex8mie4j1m0ljyhdnlcxzmwyuc3w54v8o1jxm5cdk22pc43tty6b7z 1w \
-12mhyckktiyy6y0anksingmdxukutc0so18014gcakf1is3sv9t8wpuv3wrcckx163p7k4yk8gz62h11hw2o1nikelebxshdnzbi8 \
1q5yljpukslnawwsqnbupb4sldift5fvp4aiq5p65ae2kzd8rpvj6dl4u1snvg4ys2tywqwj0bofelq04nsug14o6840cbhhuixnx 25 \
-1n0rv8rksygg9dsekhv02u8tih12bo33ohegjwv09drs4tyxrpbmzfp9excmfsp57j9x1wb8rgn84w95ysee7csq7qwyilfn5s @6,1 1x \
-lwkex55pm41b9s2nh6dzwv8ygy70sn6qw0oukyhqghrxwmf291ooj4zjfv2on5vz3bhuu0jkopkfk32vktfkky2k7f6rbmefzjoja1jkjdmx \
mbrviryp28h78xcbeebeouqljo1nsfv4xpiz2fz2vdjxdivxwf4k2qi6ojo3rjtkladsrpbwfnckrhuluxt9v6jrabq82vzuu17zr0yd5y2d 26 \
nr8gdraexe9f04g6p4tkxrclnta8ijflqukpx8ire401o5zqqm6jnofzwhm9e2vaoaf7pmfh0cf7pq8v2ebfh2unt6ufr67n77ssy5n8s4t6 0 27 \
-1x0awy3m7ykfc46h8z7hb0ltx4cy0qxfn54shq9f6c2yi7khcwks35db8ukrnr92pnd5dbl266ask77jgwxmsv9ty3xyhipefecdt661xf30nkzxqjmx \
2uz9wxmvrhibbuin6o9fc2qyjazyuc1p49cncxd2egxegkqqydm8pllpt5j1a9sgkeoh2grnylaqm64zhwusjpurgmefudkv7indtqu41fjh56alozin 84ebdj tro8w 1ohhb9v4imur \
22migf828purk @18,1 1cse5u8a86j1w8y7txxc0 @11,1 1il85y66ttvc06npkf2wagdqgv1i1cog6ubn5s @u,1 15so7zymuacrrifxcgjoo8os6j1ztfnjl1oywy487kj7eb4pgjk @n,1 \
jn54k1xw7s3ap6u9yivfbqslqjmlp7u5n1efrwazklncsc0blohgv5cbwyo1qqyek5p0ai5odnzogxr43z7h43xzskjfaqek0m7ls @j,1 \
4dfnqwlt0ij60ul6dba122r6a7kw7huxy6m01susjyed7d258bwjxx6n4zkotrlhbiiom9fxfr8il75c4ln4qzk11ogd9ww4qg9jx5rywii1miv4 @f,1 \
72g1tp79oi6hric74kr5c0fop7dfu6a85xah5bzbxkg8tk20aobp4uu2hyzhqai581ipkspljv5fa1rl7gb0w6xk9o349bunj5f6p8wt0f4zd2afy9l8qcqo \
96s8kr9b2i0ruophwdah87o3ayt1bi9y84ob86268tagexr2otrel6xriqwnu5g1lu5mw4mz374zgfzawx8nmobsf6dj0qgr1d4jabitgvqt104iue4uwr0wlcz \
lqe522f61wc8ejm80nia2iohg6kre4t03hoyhtx8tvibc77dewtq4uqk4bkbjj7tg11h7qh4wkl8cx7jxw1774b9sbtrfpldflp4k78oj1x5q9ep3zxpvowma1d5ou8 @ck,6 -epn27 @2z,1 -b36l5 \
@4,2 @96,1 @ck,6 -1jxaab 0 27wbz @3f,1 16qy7z @ck,b 6d9f9 @q,1 @ck,1 @e,1 @ck,2 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk \
5amfffguvtmkerf 9m6cnv4zsomv1ts 22o3x7kz67nktwx @4,1 1izrb9ovcd1r0bx 3j2yaab8l7r1lua iyge7r @2zj,3 @ck,co kx m8 5b @3qz,5 2p 5k 17 2 d8chzx @280,5 jn3yx \
@28f,2 1sb7g1 @1iw,4 7 1 0 4 3k08f @be,2 5dtkb @c,2 62ghd @o,2 4k9q9 @9,2 4xorx @9,2 oohit @9,1 b 2bo0pb 0 1 2bplrn 0 @bw,c b @a2,3 3 0 1 1a 0 1 gjdgw1 \
@7w,5 @7q,8 16 @8t,6 7 0 1 50kq12 0 1 bisqw0 @ae,5 @8h,b t @u,6 c4b9m5 0 1 4f27bc 0 @1r,4 @l,5 4uvjd1 @2t,1 -29agpp @2p,1 -17jey1 @3i,1 avguj @2w,1 6778l \
0 2sk95 @5o,1 -1igdv @c,1 k 9 @c,1 lr665f i -28hs1hhr 3kx0kg3k r sg02d898c07 1zyg09v2uolc j 10at0xd3f u0mif4rcw s -4lao3gbjsu3n 5l1zg5us2yups t \
3pa24h7qfa168vlav89t 4duqd41zf8q6gziiy81e 12 -6drhqhc7ohyfcfeo 1b4ursth42bbuz3q5 1k -5jipxfvmougik9og 0 13 repqrfshn8ztsiim8bxviu2wmrtcrnk \
hprfeb8in2c93jfqtumea64f4ypqdt5t 1l n9700fwe2jh2j61slujby3mm0gfkt8g 2j3x21lsdkwlvd28z4dhgvqcg4yj745z 23 -643k7tzo51khl66vsj6n2dm5iq8buo00 @6,1 1d \
-2bzm7syeibg0lz1newz79d718k8ujgdoxsl5g ad9af1xfg59jx5ng2fjo8f0ovhoo7tdztzxij 1m -29vnjlud0g4ie9mtrzmshqnzdqa8al0cfby0w \
v3rv95sacfsnrgyc7an0p922mh20ng5zhzsjl 24 7sri18r5fuqipugejy53guq1gxrcl5p24g00 @6,1 1n -as6rt5g5px62wlmny53junis5oew2h2pogi2xr5z4 \
dso94qxhnh2zlvsiooz19101wwk102yiattoyzat9f 1w -1r2xl9luzuq1tazqv8l71jbxdx8rpijbqk3f1n60h0 4lk31kz5vtozvali88bof0c0myuoc0zi3lxwbnrlr5 25 \
-5a2970esfd4gb980ndjdu39cofaj3koqm5eygygrwn @6,1 1x -14z074pyugfg2844d2mys6nx54l7hlspy0jbxqdhtvd4qcax6xtif \
188utno2vh01l4pfh5zfqk364yutmmn8ma454bbhkrzno4pis8nv7 26 1wu7lw6y3a26sbtr5y6uf1t093cwyxeazajt3grmlpje0jfn8rgg \
1rppnziu24bl06rz8vno3olufslcfb0cesyrj67wiedwn87y8zij 27 -28knrdw1azt1koqinz02bx9spg15lq3dlh21e0xybffdv4vbyu1gk1uzx6jw \
3mbmkq1i0pgy9xfa6tbd3a2lsblspm81y5wosqdxwbosqh1qxy1jatm9xd1t 4cmu13 @1x,1 1os9l3n5 9zs81dbe9eyo @18,1 3ekqdhi1a9xn8kykg @y,1 \
3ag668cr0snums4mbzeev4fm0uh486sxs @u,1 84zeygown95ubhbmp2mdbzhkay03d3w9tjiw3k @k,1 4rh075wro5rv4uu2zfdut9r63m31i8losczaynvrhts @g,1 \
46xtxgs8tsng6ois1oe947twx4omm1rdn4uat0ek66l7wkfoxmi2o @f,1 9c5rw2u8ws92721wfo28mkw38q3wc0qnpoc44rakdg7h7ffq1mztx7lhqpqmp8n4 \
10r22w620uqwafilyaoq1mcinsjau1v21fmxrkzsw3x0z398kzea4glw33bg4v7v4szd 2aieckroysexjcgu0dcmdlkbsi5cpzudclb5wdel45sxplad0xo0mm2qtpda5mb5lhigqi2o @85,4 \
-gfmc6v @2n,1 1gqkc9 0 5xmh @2j,1 6lbjj @85,5 -feszlj @c,1 2bqc8j 0 1bn22z 0 5lv0f1 0 @3k8,a we3x5 @3f,1 -130cxj @i7,1 -1jdjxx @8n,1 -77imoultqsh \
cog1e0d4mw1 afhnsau40lc 0 109i6w6xgegngxcqz 15xr6aw30ot758irk 30sikoksd7dyes28x 5torvigf3g1zq6lts xhlc98g6aka2usyv q7lhft1vxi8yrtq8 2xbhlz2kudbdyp8sg \
51biygyna0b9cmrqv 276d5t @e,1 @7v,4 @85,4 @kp,4 @8,2 5t b4 1t 2 cwml 6uww @85,4 538nx @2o,1 2 ik15uj @1r7,5 @3w4,4 @f,2 jy9dd @6,2 6n6yn @7z,2 4gmv1 \
@k1,2 6saaf @88,2 7q1sh 0 1 fg3k9 @9,1 7 4f3td 0 4 k4hgj @i,2 a215t @3k8,d 6 @k7,c 7 @jv,2 gjdgvd @f,2 l @c,5 @1p1,e @3,6 x @1qj,7 @1qs,2 @1s7,3 5 @1r1,2 \
2aidzp @1r7,2 xfpn9 @6,2 j @c,2 @3zv,4 @1rm,3 @2q7,j @1rj,7 @x,3 gjdg62 0 1 qs 0 @2d2,5 @2i,j n6hkqj @4e,1 -2g3kqr @4v,1 2xwrzx 0 babnt @4e,1 18j0wh @6,1 \
w5nd3 0 -8ze5 tro8w q 9 @c,1 2qb75je i -35l8nb59 4urwpugw r 87gspp70metp mkxxro6k5ngg 10 -qzqiv 195vvjcd4baww 19 5nipxf563yfn9fl6fahp0yazi2yv \
1iytpm4fxt4cm138lo45r80focx5kw j gw5m9d143tmt5 2xna4ixysqkzk s hkni32fndjsjrqmvz 2qa34bsq19mf3mhvk 11 -6wdoxl4kdjkn rasv79z8co8708yrk 1a \
-hz1objmklfvb5o36lld1lsl59n8uyxpcq3 x856oixc2gkrlbf53qd3p55errim29kpfk t 76xcrgeokbhtk7s534gaen 17pmthldy3azc0nusulraca 12 -o0g499neix7crsrj54m5a29 \
1ckhcrjrhvo79cqi8206bhn4 1b c72yq8s27i7cocqt658zdn49lzbl6a157rj3xtll tk0mgr2as1y97mvbrbzxodvcu1fbv7khat7dfzat 1k -4tbi5typsl3fwkiv5kw d1vudre2ll2vytvyfs1 \
13 -1weat1lq2lexckdjyp7o07xym0fg9o8s0j3h 3r0045ztejdm2otz3ij9v552qoswgb953iw4 1c 5kpt7uuwnd309mqnlwifwtaitxw0ysc9dag4xtre0fpuh2d0um7i8",
  "94lzc3hqp4de533y1pfy9pechrlemveo2jab1btr6htwq9k22hdrh 1l 3riks4eua0jgj87txwsxqy3siyu7d192ark xr011hycmueio7hrvmtgsa9oo7842ta9vq1 23 \
-opn1g8itgyfztzjhc11rf3c3iuwpoxg9wcg 0 1d x4tsc2w5lpc1ppuuc47e1cjn21pexwqhi17p9084ga169xd60ct910sk3ie5qx32gr4 \
479kooznfjlp5p9is3bs4tsgcy11uoel3o9onq28cnhk7qmmwp934oxfgwenak9x6jot 1m -3f3gqhtp2anmrcj50y16cvbb966xnv4vjd6325ykffdosolma8 \
fjaefj6zt9s5hfced5k1egpxk3eaozkzkp8rd82lrockjcccgp 24 -4jw8e9rpt1j5ol8f7d4dexl664rr401u50tvwu1j92sa3z1wu8 0 1n \
krk98b0262rcya69x1r71tv92x9d1dcezbmrso9eshh45g44w4vbw4oawcj0e2v5lfkdgcopvsjqq7vbj8ut1rut1byjvi7fo64g \
1r64b7536nh5rh7bnprvccp8w6bcvojcoxwerbl53tq524ujbac4fyh9vmwg2ff36r2n6dgc0zyje4ux16obfcqxsp7c4ctn2racp 1w \
-166m1pljvw1t709szuxwi03xj52zrgxlaa35gzgleok9d7tuuyjov78nf33c54bbkm3kkiz80m3dc0a8ftgoctz1rgni2ha3ff4lc 0 25 \
-575ar0jsik7z2cdl1dtm2d15qjf12s5njoqdviwfdmlk0os1yi8iva2k2u04i3hk63qr3nidtve6sl4nrdjf13ggbv2145qb5s 0 1x \
-cqadywav4vhm0ib03th5e9l7i1ji6ftynkq5ktprktr0g42w2vg6ubplzzvwmbbdsyyci66m8eprnxk0mid16jyhhb1cpcg2fhnm6as6fpn \
dtmy1v6r4zfu5gfusmb50x5toymd7z7t2sb9dueqcbi2u5v68fpfj9jhxomoisj905u06i6x2fu5bz76dtrlc90ggnb9lcx8j63l14v5ry7 26 \
6ozgd0th917174g7z8kkeezxi4wegf6a8jizsd2xyvyflwb6lj6h06dppmlik1x5mdkot9qdpcypqhpr966ne1ucyy9y9frq37x18ckas8v0 \
6izu2vq6tcqh8krhjij9dfnr0sck8rmoqbdbfjcyftfjc8rpxzf0c3i7gwmpkvh392r632l9m5h8inme0j212s97rv0bj33p11voxjapq75b 27 \
-p0c4141l6idojboejec700hncwby8w0p6pv3ilnv1oz2cg0os07aj302sss3f4tz0nt7ofjjpjq3u1xzj7q4pm6r8upy83jjj2tz9hv5i7ov8xtp40 \
1432p8enwd96onvrhv48oceu8ccu7kb29cgygve5wxtmrhuk86ngdo5kia6308inkyz1x6g0hm4es75t58wvxn8y4490aet57w3hcxqh0y4ykh307zh 1d5lkrp @2d,1 1nfcg1nltnyb \
2ibrr2oq8mlts @18,1 2ea50e3zcm9wkd8c3j7k @11,1 be05vsb3zmnvocwoqkcfyh6w1o6t4lvbp5og @u,1 4533c5danjwhcgs0sm4zs90d4qfurbdrfltoanp13197k3etvr4 @q,1 \
ppai5icz3n38qqfkvj5rr0y4fr4e1ben2a9nfqcqvs4b3e7jrdoxzrhwjtx2sxffngy0aewpml30un6fnw8z04kt96shurpwx3f28 @g,1 \
1bzrpcudfecgevolxtro9j2dj5t1g66mpjmoob3k18bncwjgnxrtlhrdzpa44omxo54t9gsqmvfth8qbcpoyj8mv9tuhagtrrhn4xalmdcsnk9a8 @f,1 \
2x0tcxz5wfi3y3zmrd1tuxj8qkdt9h4hszffs3mad5hqptl2p321z9nrtobzw1z9vdv7hhvyx44hxlzzyw0qp991t0ci74lzbx7k14vrga37nqoyo5aj6yo \
x1p7vthfy19e2794dnaiv8u0g3ya0d94nt1jguk70onj4605a4gvjqdwqlbxjan125s9a64hq10nk4rci5mp6tb9hqnjl6sslqy5qlc1u96tqhuhou1q8bagh \
244y9mhgjnb4lpgxt26j198xmlc7red8anxs2i5rscwr9qq5vgpihgfoeqt4awmyyiwfvnolol1z6fikqzp3mzbe1qrdy2ev9anvgmiww193uxijxs7ta956jpz2ww @ah,6 -2bqc8j 0 -4tyn3 \
@3b,1 -kxl25 @17q,5 @ah,2 -1gqkc9 0 10nnt1 0 3pmk4n @ah,b 45sjv @86,1 @ah,4 @im,8 29mukjzed40drwn @im,3 1b1q9l @g,1 @3up,6 @49f,4 @4,2 @c,2 5t b4 3t 1 \
@a2,3 cgi0pn @21r,4 @9,4 1 0 2 j4epf 0 2 hujd4l 0 @f,6 5 @v0,4 5yc1s 2 @v3,3 h0m3z 0 1 2anf7 @w9,2 vr81 @1r4,2 pcy15 @10,2 r5mip 0 1 dktbd @aw,2 bpht \
@21x,2 9iqel @f,2 4rddv tro8w @aw,c 4 @473,6 @2rg,6 d 0 1 1f 0 1 gjdgh3 0 1 bo 0 1 15 0 @ru,4 9 @o,5 @3ps,f @2rg,1h @3,3 7 1 gjdgxy @4d6,8 89oqgz 1 3 \
@c,1 @2f,5 @9,2 j @9,2 13 @6,2 1vwwon @6,2 engk0h 0 1 2r 0 @1k1,4 f @3c,5 7 @3c,5 2 @16,5 @ly,4 @9,2 @23,a @i,2 @3i,1e @6i,4 @2rm,9 z 0 1 9do5km 0 1 \
75pb8j 0 @6o,4 h @33,5 @6f,6 @4d9,1q @3,3 jckdjf @9z,1 -15ahkd 0 n1w6b @gf,1 1r56p ilsnk 13cg77 @ad,1 7enj3 @lb,1 -fzgx @1o7,3 379gvj 2aoo69c i -ttu97ejp \
1f1g973eo r 46ffvjuehstd 9hv6c6jpi6tc 10 990j 49u892y2h6o 19 1p5qk6jz9s5xk987fazqg8lm6lud esktd7ee2tttqejhv0np8d4xo2ayo j z0lbytgvfovdb 5w64j5nq7zejk s \
ws4l3s6w23i3xdy85 5hdjagrnllpbmzpfk 11 -6evt60tfryb cc3gejq83ltz6qc8 1a -wyd8jfphh6vwtktnz2tqqxcf7znmx3snz 1phvq23fyr5yqktgfwv0zohdwlkqa30um8 t \
a73lk70qt5scs9orvub6z5yz 21mhd0fkcq3fuzka81gj6puww 12 -5br1j6s3u552oec6k857irb d934i2sv399c22xiq6kqeqg 1b 2mjexea9iq3k8wdspfm8cfp9nu0eb6vqknknit4jd \
762es1o4vc9nqrm0dr1z7hkk1nntzc3c83yzyyg34 1k -9a3fiaucimc0ggmd4pog oqcwldz0an29t2tydv5j 13 -s1m1fr2czgsro3oj4ok1rwa1xqfd5gd86950o \
1bwtfkzkjyxxnci3b9w0xjtmk8mtjeor3m5gnt 1c 1n9rawg0o90qnzfbj0zoulv91t0fgjs4errxxlfbems5hb5hhy847wg 2lartybc04rpjc1x4zl48f50mkfqdo51qhei8sy0y9rvty4bg61w9l5 \
1l 5wg005qh8iw3b69qktzjlqyxg9aqw1zqfixa8 @6,1 23 -zma2xwaaug3um38yli2arnvebq3jmkj02lukg 0 1d \
88n8747h4490m3n02rzas4ih7w40t7g7fh5iv489zjee32oax2iuwb1trk6cdfeke5 106rpvxmwlvitpuxnlq1y8p07yya45vfdkxwmdbdprp5jzfc90ez4eyiix4ivpdrcw0 1m \
-jshuszc9bp679hw3bcegn5luu2zz8v41yhxqcu94j98qvkq 2m2ueotwxfirjvyv4brttfit8xiegnvrqj1xlxvph5c6mukr 24 -a27tbvd1nwmbqzwir9k2o3r2puq4zvah20kavvwwwu22xkn \
vcy4w9yz5696mnmdfx9xt69qz64tjyl8ucn7bakhps27m6x 1n 9pviv4vtfpxwaafui6mipl9lkv7jywz6826eiemx6m4dkz0zvoodlo5hrnm1g0h0d4m2cbg34bghfv7tfwlojt9tervle6kn4 \
ry0s7r5fcvxiu7m43hdnzuupnjugi81zc6x49xo08sd2vjot8r2qx2yzw2d05qef1ppivab338hrz4td3qgwk6616huemcqgb 1w \
-j3cv0ze8h2t2rsgj7h89vy86an3pqomrlj4wquns63c9bv53rfwyt19sf8tfkw1jd21iu3eib6nvkqtq00g4ltw5nqx5wfls0 0 25 \
-2dbxlt2bpctku8q31wwtr8lf0t71wvs0r71wlnlsesfmemh0rq4dfn1ijbrpcjsnf9prxz83b0c85pz3y5sx3r79u6gdkao 0 1x \
-1tbh2jm6r21prz5ajdawf23qpyxjtfsmmwnr83i1471e0f3tp2cn5zn2n0e012mc6onqcnxaqdql27xm2jjpcwrfz963p76m6c66k0wjc9 \
20ae04y5k006oo949qq9ibnfbqcbardghm93fut6v4p0hthec7g93yy873zjoixyldioi2n262y4ozsmdfx4zjw0rgwwn3fqr49pcqlenm 26 \
10c8m3wdosvceqxokwix9vbrjqp22p8ohla6aeepzs9qux4adpz2u7x58x14uft2w0rj3z3xex7w6zftwox1yx49szwkyofttoyf7l2n1k \
105702h2s003cc4k4vd4r5tpnv65ndoq8t4jpxelfkci8wqp63q4jzh43jzru9gzaorc91bj31h2chwb6pykhry0dqggbjpvdk4uodapbt 27 \
-1qn5m8gcjhhe87fv63jicr6scpbhr9c03thb82mkdipw7x1d2gu7g3h9c9gyqfjbzgo1sjx2d0serl1xcgif2uudmenzydsbe7le0t6vcwrq7galc \
2vgujw3v0w5qf2qa21pqeafw5uzz0bo6jyopg0wwozpbk7ctljbzeep6xfk7nfkfry44fah21w4rxe3a2tzrue14sts6nicni7a7mwe7vjgsrbezd 561ie3 @29,1 1bqktidfssnz 23yxepgdo1iio \
@18,1 46ez96s4r0py5bv3ukef4 @11,1 j6kn6n66ww118nensxm9i1wn7itjyjhe9n3pq8 @u,1 rrs6qa779gfeis07dbkj7w3eue3ki0z8hcryo1wnnvr85fz4 @q,1 \
cg99zewi8fmmyst4aail9cm6ozzlrv3dapjzjtyfcgssnzb64giurmz1url45fi2ybtgaqlhaklidnic4e67soh04pf3h337k0 @g,1 \
7de3oivsdr5thqx7iqjkaa1wuu3r939q2fxheuz7qj8k5b57659cjqoypwa4e8klfvzweewrwspt0fjz738s1lp73l3zgcqtpx4rb7ta86tts @f,1 \
7mlv64fxvtqowu4rodk1rc88rmasz0wn3c4a6euuaa7n494ts41bh46g927c6u137kyj7zltxvj3822go5n7vedudya6iwzvsjep3j6jf1q6g1kwzw3cw \
4p0gtzmh6lmolabxkr3cb9d44qp1ivkaewkvfrk9akflco2590e7b3xw3aafzwxneuwxx4pa4ezyhy9gymsfd6dh0n6o0zneaguirtmqtsvrakhz3rnj2p7j \
ax1trv9m9oygetjoxvxfk80waazmbsf490ia6iuhl9vzvwmugs2h5nda78na9g1ptzxglyjhrafyu1lsvdr6h2pj9d4ceikncob133khd0733hjrywpdbx8fvwu8 @286,4 @z3,2 -7yqz 1hl0g \
-182s0z @33,1 -7yqz 2z60w @gt,4 -865xep @c,1 @z3,1 @a,1 2ypoj 0 x04eh @3ws,3 @gb,2 0 @286,3 @gj,2 @gh,e 4oa3ztjc4mvu14b 3ugxv59749uqtj4 @gh,4 @g7,4 @gj,4 \
@286,4 @8,2 5b b4 3m 1 @g8,3 27svj1 @1b8,5 @gh,6 a60pl @2ie,2 6q0cov @r7,a @ge,4 co57d 0 1 d20nl @gq,2 2se2l 0 1 8cvvt 0 1 n28db @l,2 15if3 tro8w b \
27y387 @6,2 13ys1v @i,1 @r7,e gjdgxw @9,5 89oqgy 1 3 @9,3 44ud8h @8t,4 h @9,2 1n 0 1 3l1b39 @i,2 4onfa7 0 1 21 @c,2 6 @l,2 d @6,2 2 @6,2 3 @i,2 @x,3 \
@13,3 @d5,4 @c,3 @8w,9 @1u,6 @3,11 4 @4a9,2 7 @i,d @4b6,5 @4bc,4 @4bi,2 5 @6,2 a 0 1 1h @4b6,2 5e @9,2 5ighg3 @l,2 27 @6,2 @209,4 @9,2 d @4d3,5 @x,4 @9,2 \
@4ci,j @3,6 @4co,s 4 @4we,9 @4vh,3 7 0 @22c,4 d @nn,2 89oqcp @f,2 7 @6,2 l @2fr,5 @4we,6 @u,3 @63,4 @4we,1a 6h3kgj @1b,1 -24i1c5 @14,1 -17adk5 @4,1 5706z \
@22,1 6s7kn @am,1 jiwfd @8,1 -63esl 0 m 9 @c,1 f65859 i -14gdzebh 1vfb87c0 r 2ybs9qgybpdh 6yw8qhgu45c0 10 -4qhsb 15tdgewt0ow0 j 6vqt95an 576zzly0w s \
-1lqe4h0d8mjrj 12p4tw2yfwwxz4 11 -dwlsj8j4jlf 4u53qidazm48w t ifgow9ed4mooycvfl6ot nc3h626uu6i99rduaz8g 12 -g7d3ky7sfrx0cknlg6p 2x0fn99uurta5px8adek 1k \
-grgn186y9r9h05c 34vslax7k352fb7b 13 51gyb4hqmcz76mv1b3cxjj0h3iivvbt0 63irew8i2pjc5ffjl9xnsp8zfcfy9ci4h 1l 1il4coysyt70s9fovazefabo1nkb94mio 0 23 \
-256fa4he14q4dlly7hzpxbesi21g6k8w0 0 1d -ap4yw5q9lteworl4l3g8f2fc1fczjp4ba2irkmx97uhq8 1aissulev66cbg2318ccjstzceeu87p81lbql46ej59431 1m \
-jjwqp2pf3mw13jvft3vn46zclwoecd2lz8fddl90c86o 6n999ihjvqmbx5fv16wneekh779glo6aih3sqb77vlvfv 24 kcmscscmqaru9ymkibk00uwhyka5c0wt9wjpj0h5zk00 @6,1 1n \
-g23155e518tysyto6ffenfej3t62xgbfr4cnjvetlptmiud68 ipn65ijm2i0523ogexgeelrk8hmj88kc8q0no9xxoq8hsyymo7 1w \
-llnqlrhntapz2ury97r6sc5o9mqg5qgi08o2map4fvvbnnlilm 1k4xigjmu7i0f6b1d8sd77taopgvlopp0q61z0ttt26phewvw0l 25 \
-lq6wzj3echoiodrtcib12lgdky5p6m7mx0fjrh1u79y2nli7qq 0 1x -8x23lzb3ucnxmc56lnxkdmg0vo4umcsn9sgylv3bzs8ckne2nz6vugv2zm24m \
9im6d36hnqvm56kq8ndi2xc0xnsgisbwb6i6gti3gbhfrdtmtc8w98x3uu8l3 26 aaxrxppmlolbneznn1dddpp59xe2s2b4hi00lpeyl5bck6wkhr6t6p7lm9ecg 0 27 \
-5v7kuld1xd8rz3z3sbpdt4t33zl8s63m2ldmoevs72q51odxsit9wftsb109rapkrmq0 9ilt1xez6iwmp0l3d9dc8lf0y6kst2lgpsilepns57s6kb5yjtlg8xj4b9lrqz2zbpi7 @1s,1 @1z,1 \
aj2h2t5 1qq26md7j1c0 @15,1 am7clfyza2f5c3y8 @14,1 17ryr6vgtquqzf4mcutl89rp1mttwi2z28 @r,1 dyozpx6p00oava30vnfp4kf4fukcvuzyzz7mvfkei3lczk @n,1 \
lde4p8asvkd6rcmk40322w2upvap84hkivqeulu8dsbbz9vje9s @j,1 oojofc6q0pzbhmr9fsba57cckwhe92s5nv2251w5j24bv7dbtvh6euixiuapkw @f,1 \
o3ofiics7r0whsafvomimm5zhlzocv566x5in9r8jtszjbe475wkysm2fk1lc4n5qu9o1g5c 6fa20o9xu1e3cbjnsuph9fwcno2wdwuibladtsof3zohjqv50q66co4trdn4dirfrbp6w03x0uj \
eglaokjfmhzs42sos1gua7hv9crrm9bmn9f05fsa555y0v9xy88tqa0gu9jwol7rmta9l40j33rh2ww @f8,4 -432ypd @2n,1 26yks3 @o,1 1hcu9 @2v,1 13hae1 @1dh,3 0 1 -7n8gfd \
@8,1 dx35n @gk,1 qxlvl @4,1 6400sb @1en,3 @w1,8 12u5n3 @e,1 -h8oqxl @e,1 -1ixz4d @3n,1 @23r,8 3n06jxxqmhmtn77tz 2sauw3gbav078m9ds @23r,2 2tawht @23r,3 \
@16i,6 5t @1en,5 1h 2s 2w @5t,4 7gbign @fk,7 3 colj @4qw,2 223qu9 @2nk,3 @fh,3 @2ya,5 1yhm3 @7e,2 3d3qj 0 1 98n31 @x,2 rxifv 0 1 1xa8r @w1,2 18cap ntc74 \
7 5zg1h @fb,2 2ppz5h @f,2 2pncft @1ez,d @3gz,d 8 0 @2ew,4 3nq8g5 0 1 cvn8dz 0 1 12 0 @2i5,4 @1p4,6 @3gw,c @8w,z j @bh,c @at,3 @57g,3 11 0 1 4h9cur 0 1 \
c243yd 0 @1w4,4 @2rq,3 9 @9,3 @58p,5 @bk,1e @40j,5 @19x,2 7 @6,2 h @19r,2 5ighlx @9,2 1h @9,2 7 @9,2 @f,3 @1a9,4 @40j,v @3,9 171vi4t @2w,1 -jbpwj @3g,1 \
3vgh7p @4,1 71vsp @8e,1 leyyj @3d,1 unmcf @6,1 -39rt bwo3k q 9 @c,1 2jj6ykk i -3s0u3xpz 5nengtog r wk2t5u03p0r 2mm12bxz7se8 10 -2oaff 23otngr6kmps 19 \
7gqc8xjtg7s56s8s6ogn70c9teyam9x 1cs92fwm2u2vgterknnapb3lufqtpa4u8 j nhpepeki47777 5gkn6bi82sddc s q8fcy1rv1ewmte3z 5dmg9sbob2ksmstc 11 -5rl0f8pdqbz \
odrdrkeizshh05ts 1a -196ip79lfijvo6yihrco5x7yy66xnhkqom8vd 2ru6bz7oifgjq8jk1opzy7fvof81ttqcvw9hc t 8ujl7a5xraq3p8v0d8gumqb 1l22w4x7no5l2ccj3w4i4jrs 12 \
-1hpy87f3z9ee0avyp3estfvf 3645s9ufbcb64op27s9093jk 1b 346wjxzwu7p4bt0zzxmnkrrbcz1z9ojimd2mq2fipajb 7csbak0saxtr6e86byvxp0q8ecd03e2jpo4ouy4sgagg 1k \
-bc6xklyyuyn748royyo uo0rgqjbfj19o14643n 13 -jfe0nnaoyspb0owwfnw27thwsk8tok50mcn 12khyxbrvavlxdb2dtrhoc8vejtco675wz6a 1c \
5msorv81dq9w4s8xdvw6s5x7322g3dupr78w5qij30mn51kegrho8bk 8y6fb44cj0jy7ebab2gcklg00j8gal8j9yadb6f6cavbg1xjrs7y5yh 1l jynig8fko7039mmaduz4yna0f5al23tvk \
52fhzncuwymuntkjoo3wd65paqzaso2cqp 23 -eakrtuo562cpjems55rumzrrj9miekguwhs ja8zgnvxnfsyonj6wvqu64fp9woc33kyhl5 1d \
39r1b2yv7zhgqvbsb03pglvv4w3s3ezufdn7dza90lkkf75loezz8pgvfqbkwq7bbr8n9 ejabuzxpfontmwtj86ipkbinwikew7wpd4uw63o3su7orv85x9e4l1ifzwhs8pjw4x04e 1m \
-ohr7plh42qszqcsyo50en4zgfw1mjkj8boiklzartjb6jgz4 34rea2sl6g8ikois0eaqgjtlye3ratl79mv2k11kdsyct5f2b 24 -x0778u1lwn9v4btecn8s90svdenw78x2ukrpysy9jtuvpi8w \
0 1n 28dsq3knpnv7mqeqszymgsyaar08e9p75rycbjmw7tfaw13nrnil8nkposioagbel9zkecqlp96iult5sflwbp2s0dqt2yu4wa9xh05c \
6r0bbkqhbe5dkujp59mjsi6nhp1vskn0n8lplixtw9vrq2df0nmdb0e5lfozszinlp4o0dkrg4o89v8j3cqrj2rc6zxfmio6l5so2fon 1w \
-4h1d5atyjkugce0i7f22r1vfp10zcqt0arc9mhyi64qva5ifqepuar7riovpiwzv9jy78rw15om3qiqovjygmw206rxdwyiufo5lbw1s 0 25 \
-blmj30tlmvd0wxf4vcuxqhg9uffgud9ievahxbqo1ttbmfxgbfwyu28wwiyomzqt9oy0e2xtjbmbfubxk2m9q6xyurbda8611ts00 0 1x \
-3u75ll91wve69arnjuk3yu6rgmowvgcm91btjy6k3lu9xtwu32nlpx1240t18v1aihlqtyg77e9j76ut7gkswcx8tqbw638heb5ae6u6vu55qob9 \
47qknb963f59diahfkjn4gazolpp0bei8jvywriuwuhry3bb1as3513dj4zs4ogcbkj996tij99sulkdm39xuk32gbdymjw0bdayfy44qyq7x565 26 \
467dp0yfx8jzmxpeddi9jp2zzpznt60nunjjmu6a9v3xgi5679tpr3xbuf8lpvzpqw8llvvh4i8gc330rl7mfjhutmsq46bvmg0xski8l2bk6ti0 0 27 \
-7iv0twjao5kf7juufqoh114kfp7txk22vfgfgmyd3pbnh98pqoq24ta3r3xxxfphvbrk38ryh5vojjlmlihh36yhhshcisd209b8o8dqwdzumncdk3o5c00 \
c74hnchwhcsy1gmowh49ox7vkbeex5nfdecenky5bj044vpdksremgujsjmdfi046ulb27qqg7h6omva7j347xw6729qwz7wveiq3zbtk1ruxlv8y3aik5v 4krcj1 @ah,1 2gghmn6efnkf \
2c3ky2m7ax8n4 @18,1 5kod7yqlht8tfnpakdmo @y,1 6otysgwbpc2mcehoaflbw3au584mpqk43xfk @u,1 uo126falqsnssidgtn7l5sdsmj0ijl3nmgmrv06jjeppg4pvk @q,1 \
2ncoh13jfwy1ylpiz6fi9v822sau1ilutoqv3writ4k2o5uuybaneqgzlqowz6x359a8gzbzh81sfj4xouoo2ltcfgyuqfnhyaml7in0g @j,1 \
1fa9lbcy7i4gxvguhe5l4s0h0w4e5uvp1lxqlifq7wc2flwj0xmdtv33ymzsixrv4s24ine8vecuvx78r8wku0jsk8hczvgrvm47oi0qlo60x92izk00 @f,1 \
w0u2mfo0n1mb7bngbltch0gijo0l6f898jqkfb2cutqg5ur79eyi0vasyvo5pu9eof83qac4p81bhxrxzedq7fbazykoubdw9nsdb02z7ux23va4ff68f4ohfcw \
d5xvl0d3e89hjp1yl1ob4ifjf4c04az5ub4apehbk1pruzmgxmxs7seuzgxo2sk00yh7rgim51o8oqyxoerecr84adsmcszba69q29dyroh2srxutwlo7yvt5l5ev1 \
uw35yrg3ipmw15x7uzqh6vuonlwmm4bknuihyx0cxcpl8c1gens7xhoz6ineyerr1nutbe9ow324i2elsch7cecyzxfh0hxr3tv2nbzvy9ldx9yacif0ozkjyks4yb8zcw @dq,6 -dx35n @33,1 \
-c2sw9 @31,1 @4,1 @1k8,5 @dq,2 -26yks3 @a,1 12tp6f 0 chfrz @14,1 @dq,a 4lddf @c,1 @dq,4 -gnah56n30x oiv82j94b5 i0b4xiudj4 0 2lz9e81t5y7r9yl7 \
2te93rii4f2z7728 7txs6o5fhun9tvrl e2z9itkim3evzzb4 d5mc2ml6mgdh4km1 b9l0f220hobwss8w 489g3j9lafw1el53 afx1kw78nsv13ucs l4r0zz @54g,7 @1k2,4 @tk,4 1h 2s \
1h 2 poom6n @1jt,5 4nsld @1k8,2 1mivwn @d8,2 @1sd,6 4e9f1 @8z,2 9fgn5 0 1 9g5gf @o,2 ditbv @8z,2 e5c3p 0 1 72odb @3bc,2 5ox9f @dh,2 y113 @db,2 ivxe3 \
@4di,2 @sy,d @7k,5 5 0 1 318e2n @7z,2 agwort @1in,6 @8b,3 @3b9,l @1jn,2 1t @o,2 44ud7q @3c9,3 @x,3 @1jn,6 @13,a v @10,9 gjdgw1 @l,2 a @3d9,g 11n4bh7 \
@3q,1 -210agz 0 12yf2r @3l,1 t1v5b @3k,1 13hmad @8,1 5uqxp @3i,1 -3edll @4,1 o 9 25wu5i 149n6hj i -1phyls68h 2rfd8gm0w r 2v5huqnct5d 70d23nomlfk 19 \
79051juij2j0lijdpo237m91g5j7rf9 16x8syz528e13inctwxrhqyi9izwplvy8 j 2yo0sw465ryfnn nt03lbl93ozr4 s mff6kckcxny1n7hv 4wmcb9mnpqn0qz28 1a \
-4lrax2hrel0djqob8hajilhk09vzu3xcrgpn3 a9z4g4zjg53znk9vtynvksa86nz3xsd2dawhs t ta6dan125ay81ew7yy3ppf5 65abod76hj3z6cwp1h0o9xw8 12 -4bbhxhvr56vbtp5jcow \
b1xg3wezfth04j2ca3z 1b dogmli9n5mg4pqb13t330s3gri2zt1yx1danro2b60sx znndioav9jhdyjnbtb5e098xas1sx9x5u951vxyi5nrg 1k -usiqmcw1eetjcfjx8mbk \
2alexd57yt781xughrjoj 13 -1v26jieref66o1soz2j90kblyz4syc4vcljwg 392danj4t98ma7ffj9t6c37fxkr3w05bt076p 1c \
zg9j368n57z4cvmiqm07qew2ilfyfhiyo8f2f2zksd7ux90ig2m5rmo0 1ibr0vuxkx28a25dwwn35yoir6bx435t3hymjvubzbwlnfd164vjjn91d 1l \
dx4nvz6pnkxfzjve610mx5c5cpce6pk59szk @6,1 23 -2geg2vbj22kvhmeqc8w4e37zkopnpyo0nltkw 0 1d \
1fj8m9uaxgmlfum2v3tnqfu44j21lzdrnr6v4f6rswtm8zuocmpskq7b8bk50rpqb 6679ylytywfmbnlxdt15558mg1xd836y6pjby590usm4rlfe9jhcibmdwzv0riti0 1m \
-pptqlnkcqtg2cp74geg55eesmabetfg7my5ut81s 3fwrk2g9kjwuofpkuauwoslhzdh6gys7t5kq6rdvx 24 -tisxvjmd7i8l5onn7bvpddkzgp0f3mzb6her5n30g \
2kxko1u76exn0bs6mq56ilg4hj3vuq35uv6jn2jexr 1n 1ucshf8f4qp4rc6vrh8zovr9r2gnebqukckh36u8vahri4n0pb3meadebmttdzonl4h40grsvbrjjmlrhj6g4l8cfflv5n9c0 \
59y8c0y72nk1xcjxhqahqs5tnsmfe1uoglgut0kfpxo30quuw68b7slh6u3jx98f44dh6150vzhyqavm9b9lm9sw3szp0ras5 1w \
-3kifjeifrt13a1vhmg5epr2zpoq4kf9eaw7n4ixhkc0nng171fi4ffbi247ozsknequ58gp98ld6rt59j86ca1vktvon37k00 0 25 \
-99qhaabkboo5afs0a2p1bl3tb3z9erggip5v3q7cpi6373jqflqigre0q3ba10takyq8gp26zlp7sp029xaq7r8ak7fi0w 0 1x \
-93kny6urlszga33trhu1z64ejwy93niwo7bj9rkyhdnjt1q32yrplq2yuzreiyxj25iq7puj5wxaf2otjdrq02arw9kkum548e5btjaf \
a5dd5yjozjgz7aahsxjt3phydtiojz1wwlez71qly5n7mncn5xmzh918cmh6doe1bflihpd7jj7qjj3op0yqt9c65ywxi9fcukkcydin 26 \
9v5lxul02qwdv29lz4iorv4r0v7xh7emkbze4dnzytrwi6oj0rt8kjrrzehzuct70c2zjotcrr7ep4nn1m9t88jiow5wwgpk5j39v1ts 0 27 \
-he2pu31lorcr0w8rnbx8gjcl7e9l1s05dhsh7q28kz0p1pgtks6dkz8l155ia0ntlg13mu7ih5rz72p51p7s57ug7j57x73pn8hq8n6cp95fhmo \
swq9xbt889s8x3xqfnktardowuhb3ynt634dvursceyoirnexudm9ucq0axbns0mi39o5nywxerj0dozin6t481vifs4taq5qgd7u8525ip2mv7 @1y,1 @23,1 hcr6i8ruad gnd0hoqznwg @18,1 \
di1umd3fx3lq3kigak4xs @11,1 1a4h6l4peq75n90ow5tgp1ierdm9bduwhiwpog @r,1 qw0zcdy90bmjje875vgs6is0q69f89uzqj0cjrvf28 @q,1 \
26l28b0sog907lmct8ica1aap16ostu9c9srrwghpzit0110pysjz8ho0wprbkl8651c30duxrcfj5zlo7wb1rle976bvocg00 @j,1 \
3c9h13sdq7vro5ugei02pxgvetnb1pijii30lzq5lprtju6h0tjhl5oiomhy33ceznzhdqb9i2rrq50c8g2wzsr366aqky5xmt29u4uggs1s @f,1 \
253x3t4oh2mzsa7rdqcxmm0odin7vq89mriqf90of1w31yyq8tr1ekaruidd5fdi9gy40jq9j6e6tfedfi7tp2fpf11wbkkm6m3qd4j4nkt31a1e639c \
1akvs9ku1rchqhf629uta46nmxnm3advxkh2b4w1wpr1nsne3rqzgspxioli9uws7g7x7ozqywmhwfgbzjztrhueexrvs3whoqnynnphgss7iz6u0ny9uxn \
31thljqiqevb38n25q0dabk4yoyuv41gql4f4tjaa9r05hxn7njo03vh6jn2i1z84g0k5y9tc7jqbe6balee2ttr14ir7sjfvhsliz0jjrco1uevz964reo95hc @12l,4 -7ru0x",
  "7fx28 @21o,2 -9bpyz @2v,1 @21o,2 @9n,4 @21o,2 -2bqc8h 0 iy2x @7m,1 3eeuwf @3up,3 @12l,8 @9b,e 7ihk71zpt9cg3iv 68mppib31hcot8g @9b,4 @91,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0344Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0344Rows : Rows :=
  SourceModel.build half0344Geometry HalfCapacityData.lines
def half0344 : Input :=
  mkInput 114 2 .bound
    (2785679028927535059489350843321485753285070067512117385942328689839549223830877 /
      15732704969261096260076630128037737384961226337511555000000000000000000000000000)
    half0344Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0345Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0345Rows : Rows :=
  SourceModel.build half0345Geometry HalfCapacityData.lines
def half0345 : Input :=
  mkInput 115 0 .bound
    (1183977883238036587623364394559624418279041263291118606833167350142442488830617398487 /
      6312671256814152598256681013602418326518660836563884717807500000000000000000000000000)
    half0345Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0346Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0346Rows : Rows :=
  SourceModel.build half0346Geometry HalfCapacityData.lines
def half0346 : Input :=
  mkInput 115 1 .bound
    (2180420685792870627393365324075887667952300235074212200733503732605330797 / 11867204944562536771946802115781959542341496613500000000000000000000000000)
    half0346Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0347Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0347Rows : Rows :=
  SourceModel.build half0347Geometry HalfCapacityData.lines
def half0347 : Input :=
  mkInput 115 2 .bound
    (2180420685792870627393365324075887667952300235074212200733503732605330797 / 11867204944562536771946802115781959542341496613500000000000000000000000000)
    half0347Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0348Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0348Rows : Rows :=
  SourceModel.build half0348Geometry HalfCapacityData.lines
def half0348 : Input :=
  mkInput 116 0 .bound
    (2552364483301662383809647043760127885005596193992897 / 13333333399999999986666666600000000000000000000000000)
    half0348Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0349Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0349Rows : Rows :=
  SourceModel.build half0349Geometry HalfCapacityData.lines
def half0349 : Input :=
  mkInput 116 1 .bound
    (235790184667475169835138217894933948936009450921639853204755835675583078423499 /
      1311058738261013483802979972568661488361538601387605000000000000000000000000000)
    half0349Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0350Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0350Rows : Rows :=
  SourceModel.build half0350Geometry HalfCapacityData.lines
def half0350 : Input :=
  mkInput 116 2 .bound
    (235790184667475169835138217894933948936009450921639853204755835675583078423499 /
      1311058738261013483802979972568661488361538601387605000000000000000000000000000)
    half0350Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0351Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0351Rows : Rows :=
  SourceModel.build half0351Geometry HalfCapacityData.lines
def half0351 : Input :=
  mkInput 117 0 .bound
    (9927217352434348006285705530336143001004367765252669106577826232174153745769276587537 /
      50429699844770130989318963450167266669438783470933123720285000000000000000000000000000)
    half0351Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0352Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0352Rows : Rows :=
  SourceModel.build half0352Geometry HalfCapacityData.lines
def half0352 : Input :=
  mkInput 117 1 .bound
    (23086855064063482265824576583976338795123848405560040046617518465749083 / 139482594236325646639229811616938988467232103750000000000000000000000000)
    half0352Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0353Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0353Rows : Rows :=
  SourceModel.build half0353Geometry HalfCapacityData.lines
def half0353 : Input :=
  mkInput 117 2 .bound
    (23086855064063482265824576583976338795123848405560040046617518465749083 / 139482594236325646639229811616938988467232103750000000000000000000000000)
    half0353Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0354Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0354Rows : Rows :=
  SourceModel.build half0354Geometry HalfCapacityData.lines
def half0354 : Input :=
  mkInput 118 0 .bound
    (9720683303765812430451338693945753 / 49999999850000000000000000000000000)
    half0354Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0355Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0355Rows : Rows :=
  SourceModel.build half0355Geometry HalfCapacityData.lines
def half0355 : Input :=
  mkInput 118 1 .bound
    (250721898840115686959070264231317800813673180546345227581725437777406541539003 /
      1452943684149950725978408594375205645827876561261162343750000000000000000000000)
    half0355Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0356Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0356Rows : Rows :=
  SourceModel.build half0356Geometry HalfCapacityData.lines
def half0356 : Input :=
  mkInput 118 2 .bound
    (2429341584498224607568531604705067628366571812300768812639671761319633 / 13948259660752976804484652286969459481067852450000000000000000000000000)
    half0356Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0357Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0357Rows : Rows :=
  SourceModel.build half0357Geometry HalfCapacityData.lines
def half0357 : Input :=
  mkInput 119 0 .bound
    (8285639126188627684853395507798371736211651 / 41666666916666667000000000000000000000000000)
    half0357Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0358Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0358Rows : Rows :=
  SourceModel.build half0358Geometry HalfCapacityData.lines
def half0358 : Input :=
  mkInput 119 1 .bound
    (216882380046619020295401705290611212083313094316344158538014304050499627121 /
      1292378348193343416528264108946516004371998120667500000000000000000000000000)
    half0358Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0359Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0359Rows : Rows :=
  SourceModel.build half0359Geometry HalfCapacityData.lines
def half0359 : Input :=
  mkInput 119 2 .bound
    (97240203479208546710599885684053007635911581432328254009443407 / 573540687641592499710348761077145804437500000000000000000000000)
    half0359Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0344, half0344Geometry⟩,
  ⟨half0345, half0345Geometry⟩,
  ⟨half0346, half0346Geometry⟩,
  ⟨half0347, half0347Geometry⟩,
  ⟨half0348, half0348Geometry⟩,
  ⟨half0349, half0349Geometry⟩,
  ⟨half0350, half0350Geometry⟩,
  ⟨half0351, half0351Geometry⟩,
  ⟨half0352, half0352Geometry⟩,
  ⟨half0353, half0353Geometry⟩,
  ⟨half0354, half0354Geometry⟩,
  ⟨half0355, half0355Geometry⟩,
  ⟨half0356, half0356Geometry⟩,
  ⟨half0357, half0357Geometry⟩,
  ⟨half0358, half0358Geometry⟩,
  ⟨half0359, half0359Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0344_accepted : GramData.Row.Accepts ⟨half0344, half0344Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0344_check : half0344.check = true := half0344_accepted.1
theorem half0344_source_check : SourceModel.check half0344Geometry HalfCapacityData.lines half0344Rows = true := half0344_accepted.2.1
theorem half0344_box_check : SourceModel.checkBox half0344Geometry half0344 = true := half0344_accepted.2.2.1
theorem half0344_geometry_check : SourceModel.checkGeometry half0344Geometry = true := half0344_accepted.2.2.2.1
theorem half0344_role_check : RoleBinding.checkInput PartitionData.boxes half0344 = true := half0344_accepted.2.2.2.2
theorem half0344_source_rows : half0344Rows = SourceModel.build half0344Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0344_source_check

private theorem half0345_accepted : GramData.Row.Accepts ⟨half0345, half0345Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0345_check : half0345.check = true := half0345_accepted.1
theorem half0345_source_check : SourceModel.check half0345Geometry HalfCapacityData.lines half0345Rows = true := half0345_accepted.2.1
theorem half0345_box_check : SourceModel.checkBox half0345Geometry half0345 = true := half0345_accepted.2.2.1
theorem half0345_geometry_check : SourceModel.checkGeometry half0345Geometry = true := half0345_accepted.2.2.2.1
theorem half0345_role_check : RoleBinding.checkInput PartitionData.boxes half0345 = true := half0345_accepted.2.2.2.2
theorem half0345_source_rows : half0345Rows = SourceModel.build half0345Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0345_source_check

private theorem half0346_accepted : GramData.Row.Accepts ⟨half0346, half0346Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0346_check : half0346.check = true := half0346_accepted.1
theorem half0346_source_check : SourceModel.check half0346Geometry HalfCapacityData.lines half0346Rows = true := half0346_accepted.2.1
theorem half0346_box_check : SourceModel.checkBox half0346Geometry half0346 = true := half0346_accepted.2.2.1
theorem half0346_geometry_check : SourceModel.checkGeometry half0346Geometry = true := half0346_accepted.2.2.2.1
theorem half0346_role_check : RoleBinding.checkInput PartitionData.boxes half0346 = true := half0346_accepted.2.2.2.2
theorem half0346_source_rows : half0346Rows = SourceModel.build half0346Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0346_source_check

private theorem half0347_accepted : GramData.Row.Accepts ⟨half0347, half0347Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0347_check : half0347.check = true := half0347_accepted.1
theorem half0347_source_check : SourceModel.check half0347Geometry HalfCapacityData.lines half0347Rows = true := half0347_accepted.2.1
theorem half0347_box_check : SourceModel.checkBox half0347Geometry half0347 = true := half0347_accepted.2.2.1
theorem half0347_geometry_check : SourceModel.checkGeometry half0347Geometry = true := half0347_accepted.2.2.2.1
theorem half0347_role_check : RoleBinding.checkInput PartitionData.boxes half0347 = true := half0347_accepted.2.2.2.2
theorem half0347_source_rows : half0347Rows = SourceModel.build half0347Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0347_source_check

private theorem half0348_accepted : GramData.Row.Accepts ⟨half0348, half0348Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0348_check : half0348.check = true := half0348_accepted.1
theorem half0348_source_check : SourceModel.check half0348Geometry HalfCapacityData.lines half0348Rows = true := half0348_accepted.2.1
theorem half0348_box_check : SourceModel.checkBox half0348Geometry half0348 = true := half0348_accepted.2.2.1
theorem half0348_geometry_check : SourceModel.checkGeometry half0348Geometry = true := half0348_accepted.2.2.2.1
theorem half0348_role_check : RoleBinding.checkInput PartitionData.boxes half0348 = true := half0348_accepted.2.2.2.2
theorem half0348_source_rows : half0348Rows = SourceModel.build half0348Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0348_source_check

private theorem half0349_accepted : GramData.Row.Accepts ⟨half0349, half0349Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0349_check : half0349.check = true := half0349_accepted.1
theorem half0349_source_check : SourceModel.check half0349Geometry HalfCapacityData.lines half0349Rows = true := half0349_accepted.2.1
theorem half0349_box_check : SourceModel.checkBox half0349Geometry half0349 = true := half0349_accepted.2.2.1
theorem half0349_geometry_check : SourceModel.checkGeometry half0349Geometry = true := half0349_accepted.2.2.2.1
theorem half0349_role_check : RoleBinding.checkInput PartitionData.boxes half0349 = true := half0349_accepted.2.2.2.2
theorem half0349_source_rows : half0349Rows = SourceModel.build half0349Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0349_source_check

private theorem half0350_accepted : GramData.Row.Accepts ⟨half0350, half0350Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0350_check : half0350.check = true := half0350_accepted.1
theorem half0350_source_check : SourceModel.check half0350Geometry HalfCapacityData.lines half0350Rows = true := half0350_accepted.2.1
theorem half0350_box_check : SourceModel.checkBox half0350Geometry half0350 = true := half0350_accepted.2.2.1
theorem half0350_geometry_check : SourceModel.checkGeometry half0350Geometry = true := half0350_accepted.2.2.2.1
theorem half0350_role_check : RoleBinding.checkInput PartitionData.boxes half0350 = true := half0350_accepted.2.2.2.2
theorem half0350_source_rows : half0350Rows = SourceModel.build half0350Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0350_source_check

private theorem half0351_accepted : GramData.Row.Accepts ⟨half0351, half0351Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0351_check : half0351.check = true := half0351_accepted.1
theorem half0351_source_check : SourceModel.check half0351Geometry HalfCapacityData.lines half0351Rows = true := half0351_accepted.2.1
theorem half0351_box_check : SourceModel.checkBox half0351Geometry half0351 = true := half0351_accepted.2.2.1
theorem half0351_geometry_check : SourceModel.checkGeometry half0351Geometry = true := half0351_accepted.2.2.2.1
theorem half0351_role_check : RoleBinding.checkInput PartitionData.boxes half0351 = true := half0351_accepted.2.2.2.2
theorem half0351_source_rows : half0351Rows = SourceModel.build half0351Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0351_source_check

private theorem half0352_accepted : GramData.Row.Accepts ⟨half0352, half0352Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0352_check : half0352.check = true := half0352_accepted.1
theorem half0352_source_check : SourceModel.check half0352Geometry HalfCapacityData.lines half0352Rows = true := half0352_accepted.2.1
theorem half0352_box_check : SourceModel.checkBox half0352Geometry half0352 = true := half0352_accepted.2.2.1
theorem half0352_geometry_check : SourceModel.checkGeometry half0352Geometry = true := half0352_accepted.2.2.2.1
theorem half0352_role_check : RoleBinding.checkInput PartitionData.boxes half0352 = true := half0352_accepted.2.2.2.2
theorem half0352_source_rows : half0352Rows = SourceModel.build half0352Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0352_source_check

private theorem half0353_accepted : GramData.Row.Accepts ⟨half0353, half0353Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0353_check : half0353.check = true := half0353_accepted.1
theorem half0353_source_check : SourceModel.check half0353Geometry HalfCapacityData.lines half0353Rows = true := half0353_accepted.2.1
theorem half0353_box_check : SourceModel.checkBox half0353Geometry half0353 = true := half0353_accepted.2.2.1
theorem half0353_geometry_check : SourceModel.checkGeometry half0353Geometry = true := half0353_accepted.2.2.2.1
theorem half0353_role_check : RoleBinding.checkInput PartitionData.boxes half0353 = true := half0353_accepted.2.2.2.2
theorem half0353_source_rows : half0353Rows = SourceModel.build half0353Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0353_source_check

private theorem half0354_accepted : GramData.Row.Accepts ⟨half0354, half0354Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0354_check : half0354.check = true := half0354_accepted.1
theorem half0354_source_check : SourceModel.check half0354Geometry HalfCapacityData.lines half0354Rows = true := half0354_accepted.2.1
theorem half0354_box_check : SourceModel.checkBox half0354Geometry half0354 = true := half0354_accepted.2.2.1
theorem half0354_geometry_check : SourceModel.checkGeometry half0354Geometry = true := half0354_accepted.2.2.2.1
theorem half0354_role_check : RoleBinding.checkInput PartitionData.boxes half0354 = true := half0354_accepted.2.2.2.2
theorem half0354_source_rows : half0354Rows = SourceModel.build half0354Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0354_source_check

private theorem half0355_accepted : GramData.Row.Accepts ⟨half0355, half0355Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0355_check : half0355.check = true := half0355_accepted.1
theorem half0355_source_check : SourceModel.check half0355Geometry HalfCapacityData.lines half0355Rows = true := half0355_accepted.2.1
theorem half0355_box_check : SourceModel.checkBox half0355Geometry half0355 = true := half0355_accepted.2.2.1
theorem half0355_geometry_check : SourceModel.checkGeometry half0355Geometry = true := half0355_accepted.2.2.2.1
theorem half0355_role_check : RoleBinding.checkInput PartitionData.boxes half0355 = true := half0355_accepted.2.2.2.2
theorem half0355_source_rows : half0355Rows = SourceModel.build half0355Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0355_source_check

private theorem half0356_accepted : GramData.Row.Accepts ⟨half0356, half0356Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0356_check : half0356.check = true := half0356_accepted.1
theorem half0356_source_check : SourceModel.check half0356Geometry HalfCapacityData.lines half0356Rows = true := half0356_accepted.2.1
theorem half0356_box_check : SourceModel.checkBox half0356Geometry half0356 = true := half0356_accepted.2.2.1
theorem half0356_geometry_check : SourceModel.checkGeometry half0356Geometry = true := half0356_accepted.2.2.2.1
theorem half0356_role_check : RoleBinding.checkInput PartitionData.boxes half0356 = true := half0356_accepted.2.2.2.2
theorem half0356_source_rows : half0356Rows = SourceModel.build half0356Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0356_source_check

private theorem half0357_accepted : GramData.Row.Accepts ⟨half0357, half0357Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0357_check : half0357.check = true := half0357_accepted.1
theorem half0357_source_check : SourceModel.check half0357Geometry HalfCapacityData.lines half0357Rows = true := half0357_accepted.2.1
theorem half0357_box_check : SourceModel.checkBox half0357Geometry half0357 = true := half0357_accepted.2.2.1
theorem half0357_geometry_check : SourceModel.checkGeometry half0357Geometry = true := half0357_accepted.2.2.2.1
theorem half0357_role_check : RoleBinding.checkInput PartitionData.boxes half0357 = true := half0357_accepted.2.2.2.2
theorem half0357_source_rows : half0357Rows = SourceModel.build half0357Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0357_source_check

private theorem half0358_accepted : GramData.Row.Accepts ⟨half0358, half0358Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0358_check : half0358.check = true := half0358_accepted.1
theorem half0358_source_check : SourceModel.check half0358Geometry HalfCapacityData.lines half0358Rows = true := half0358_accepted.2.1
theorem half0358_box_check : SourceModel.checkBox half0358Geometry half0358 = true := half0358_accepted.2.2.1
theorem half0358_geometry_check : SourceModel.checkGeometry half0358Geometry = true := half0358_accepted.2.2.2.1
theorem half0358_role_check : RoleBinding.checkInput PartitionData.boxes half0358 = true := half0358_accepted.2.2.2.2
theorem half0358_source_rows : half0358Rows = SourceModel.build half0358Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0358_source_check

private theorem half0359_accepted : GramData.Row.Accepts ⟨half0359, half0359Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0359_check : half0359.check = true := half0359_accepted.1
theorem half0359_source_check : SourceModel.check half0359Geometry HalfCapacityData.lines half0359Rows = true := half0359_accepted.2.1
theorem half0359_box_check : SourceModel.checkBox half0359Geometry half0359 = true := half0359_accepted.2.2.1
theorem half0359_geometry_check : SourceModel.checkGeometry half0359Geometry = true := half0359_accepted.2.2.2.1
theorem half0359_role_check : RoleBinding.checkInput PartitionData.boxes half0359 = true := half0359_accepted.2.2.2.2
theorem half0359_source_rows : half0359Rows = SourceModel.build half0359Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0359_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0344_check, half0345_check, half0346_check, half0347_check, half0348_check, half0349_check, half0350_check, half0351_check, half0352_check,
    half0353_check, half0354_check, half0355_check, half0356_check, half0357_check, half0358_check, half0359_check]

end DiskCovering.N19.Hexagon.GramData.Block020
