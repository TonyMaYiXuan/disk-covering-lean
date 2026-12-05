module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block007
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6177, String.intercalate " " [
  "g 5v 5k 97 b4 e p 57 4g kx m8 n 14 2y 1 1 gjdgxs 1 3py12v 3b2ozk 1 1 5yc1s 4 ucmdv @9,1 2 9cv9ev 0 @9,3 7 1 0 4 6erf7 44ud8g 1 12hhj5 @o,2 2lc9n @o,2 \
2thz 15v1h 1 16eda7 @9,2 2neg1 117lb4 7 14aquh @6,1 4 2g69uz 0 1 676a 15v1h 4 @x,2 1 1 0 @3,6 4 1 gjdgxt 1 2 0 1 5 @c,3 19sq85 1 1m @c,2 gjdgq7 0 1 37 0 \
1 2 @c,2 c @c,2 1 2d1x9z 1 5 @6,2 4 0 1 3 @i,3 @3,b @1o,8 @3,10 d 1 gjdgxp @9,4 3 0 1 7 0 1 s 0 1 5l5r3b 0 1 ay7pqm 0 1 14 0 1 f 0 1 8 @3c,5 @2o,f @2l,18 \
f 2 0 1 9 0 1 8cxml7 0 1 86fuam 0 1 n @29,8 @26,1b d9gkx5 89oqgw -3hgh 1uz9k 3mbahl @7u,1 1b447 bwo3k 19m3sj @4,1 rehmb 0 -2vl5p @c,1 o 9 17frhv jbeagu i \
-53v4ncid 75jyjkg0 r 1qdtuh7h15d 6nlg1rm59og 19 tajacdrj3mxdq378adby1fihav6x3 v818c4mz0sjht4l65snhfkei8ffif4 j ahwirsweg3qsv 71cxw4m4n93xc s \
9zdk0y46t0g59gi6r 4d4mzm4b0ex5dhe68 1a -177u68ezzoziq5omu7orw35u7yuffhwyy0tr 2k56g5hndks02w4ajanasw7deep7ho3bc2kg t 6trxoz8eue0sssxbzxfferx9 \
1k2dp9uvz7pqpd7dgu6ilk4cg 12 -xftt47jb7uv53ye8q0 249zfypua9jk8rv8bnj 1b 50zhsgkj1btn3q9ns6ya7fj1ga2k9ydxn7adie6vb9 \
98w6qtedv9cd4dtxfidwdnw4b6eqqmragxma4wxisg 1k -s7p8igqz8kntgvaim0 @6,1 13 -5k2xn04cvdjxe4gkebg5af2x0qif51e6n3ls fugx0yw6d244ii4mdmv3n201e9umkmxs6qf5 1c \
6f0r0nob0s7br1toqjbedlb7z57xjm242c5007u1zbhuus29jbcxpc0 9ajb1knndxem0m2cn7rpz9xitxfvaqzn3ukiswsakpco26ig51frxx1 1l 16x0fofk03tn5sfpcjadblnqcuqt8lo62v40 \
@6,1 23 -c8zzmv9enn49u72mwtujuf9700fjttyh222o 0 1d 2u5hfyv07cgr1eldjfv07a03rd9fmjv3b89gc1xetvmvjgth7tm737trvx5fez \
e52foa4bmqanm3e8iwvogo8zf1i6v9iyhz0ok3uf62toi6guluw2xbssxc531s 1m -3cnnj8fr342a8z6sdgcvs7gkw5tk8wwb3vrstgqo0 fmitcpjt6t5f9inxpiw9ca2llmcsh8ev8e72bkp57 24 \
-3pti7iyuq6xdhxzqelvvyvgczm8xim2uodzat67eo 0 1n pelmerag4o2vdaxogwnm0zvh4dy70com86vq8yz1w2kgjnu1m8hpjzhqff6n5tmr7449kermcojrf9ijvaioamdyc0740 \
26kytons7egc5mj2igbdz1l13ounah99uwpx3gqpr1as4vg7dqwulbtklvh6ktos55ii4go0xb6fhc4l4n33ud8fgjz7rt 1w \
-43c02wkjlghxig9yuc80urrbj63lo2nxgh91fxuf3gca3ub3yquvh74ew95x34gof0ov6stvleiok6trqru0zonhwtyccg \
6jqwh1zcm7d0gvl7jcy5x4r3b2jxvfrtkq5rae8593wcemcm58qjrzgptmfjqh2cfgjide02rxjag0drdx9bj3padnxnbf 25 \
-1uppnf5f0ybhiv1ybx94pwwh7vdbkdac5fmz9uz4vrquvkqunm1nel5tebpg97oj0vjr4xq858glleiswy2vjd2msjk 0 1x \
-1is6rrabr8lgcisau62ydwfayyh0zmnj962pbywrobp0v2p7f7jm354fjag5h1lu37wlhp7708an52fygshm0promiah46opw7nfd \
1v04lm6flvb0pfrg6icupzoearae2yki9xcwnhkcc1j4v4tmbvxouelkk2x6484djqluf5om63j0vyr9ltb420z68clk3q0zr0ca7 26 \
1dtphhcmktfx8p9pgsdsw3csnjen2na362vdwjm422csx4mjshajccwkbv86wey0nd2lwte6wf9if11x85hkkiy58dw7q7tjw1ds0 0 27 \
-fh8kvby3hiv2az21g5l01zf6a55i3epm9o5i5iqp1qa9u0o4cu2bb5oink6frpl3yc9whz32kwz25hn41ejw93utjs72gtiejn3sb124v4sg \
rmjjkmbyaz44p2gjac7lp0tg5nfsg9fzocdgrb84vunrcwii0jjnew3rkqg04olnzm85oqmatuwgwybavgs69waq41az0e9xyzmcvp5dvdy1 5smac9 @ah,1 j02jicgjqs7 5wz29kjoolq8 @18,1 \
c4gvuxfyl5g2xgbda80 @11,1 47gca7i0wyciq4aibws1l180rz2ih9tb1r20w @u,1 3n19j6uz4xl2az6v9191q8dnkh3l7cho5va7xgztog @n,1 \
1orksqwejx4srrpj1odu1tvuyl46lcbpw1ccbec51zgytartmnnhzyjbwb0c9f0gqhzuvfhfhdsh0ac1i6ltgvi8j0lx5og @j,1 \
2dagah3xg6q2d33mrm0r6n4ju5sx4qgdtdqeere45qjjd4uliyxj89dc9txgovu7u0f4n6ix16mk8a1mq05xyit4gu8r94xfr5ln7d0cg @f,1 \
228kmu2vfl2lk4d21ej4nc3ee85geavelvq08bowkg8mqkctamqk40311sqauayevvn7co0lw4lm9fszhckg87m8o2yndw6n03jld1cgu5vs74qdc \
kl1yckt22r9cl2tpfwwdedpxnidfwemd6a67imoosorv7f3zdz73zpjlxikmpaiig8g1uiwai0tpyt6576anb4g40m5p2452lry9kyl8gi05bj91l7n \
1gh0mun09ao39x3fkwp8nhgv40xodd5xn8pgl3fu38bh61pv4uywy2fyvn7jw6l1r3lpoc11clrhybc5p6cxfevwr9a0ctzsyusnen9x4ixmo8ygvrakjjb4 5v 5k 0 1 -78iruj @2p,1 -72ex3z \
@2v,1 -1nzt bwo3k -1l8r9 7fx28 57 4g 0 1 -63hj7h @c,1 -2iokbx 0 3kfnff @e,1 hna6h 1njchs ycp uv4 2cjd 3fgg 0 1 qzd jr4 c5i9 dpts 3o98g7 @e,1 -8ghfwb @k,1 \
-cv48hl @4,1 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb 8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg t8zrt1iotvjuvl ogu0nbk7ft6h34 \
8yteys382copkef ws0qnhxv8lgsll8 obzfu1 @e,1 @dg,4 97 b4 5v 5k e p @8,2 @c,2 n 14 2b 2 1gnu5l @1e,1 1 @dn,3 1sb1n @cw,1 2 6b80r ilsnk @9,3 @dn,4 3pj27 \
@dn,2 1gq0ht @de,2 38x3l @6,2 y9gqh @6,2 5uq7t @dt,2 3npif 22f6m8 7 g6bhv @20,1 4 ga903 @9,2 14ppxz @6,2 @dn,b 3 @az,3 2 0 1 c 0 1 7cywkj 0 1 96ekbh 0 1 \
l @8h,5 @an,9 @7z,n t @9,6 @x,3 4 0 1 a 0 1 r 0 1 8dvo9 8dvob 1 19 @23,2 h 0 @ak,4 6 @1u,b @a8,t m @1x,9 b 0 1 1c 0 1 gjdgtu 0 1 y @3x,5 7 @1u,14 6ynob \
7fx28 -crdxv @5s,1 2ibu7 bwo3k 1vzxr1 @6b,1 3q7s7 @67,1 lyqz1 @4,1 -nr61 @bt,3 cjn6z 3jorsz i -bhze1w3 fri3krk r 5vjzmbltlt9 ibwxv7wrskg 19 \
kx1a84r46apg5g24bx9xtwfqvuoj3 fmw594r1jcesjt7whjz9idtxot4jr4 j 6zgm7igm3gkh 4ctzrlqn8s4g s 9yrrw9y23qquodd 5p6280rtb9x6q2v 1a \
-478q2y93jiycx7x5ujr8xs9y5xg565zbin 98zb2z1ij660tr1jkwv8e5uiv0acw3iw3k t 65dyrs7kbr6lkrvvrzhlfz 2giwkmnyyn0osd1gfjy8jg8 12 -206pjys6d893ts5tds \
9iksoedesy61igl40z 1b 1169ovybjscu53v924j5hrztxc19x2p9c4teep11 2qafmtb3tdwom3y5z5tj323lc2xfd7xtu75qxpgw 1k -3jlp1lgstbh7fu72ps @6,1 13 \
-18y1dic7tvxsl7byo0wianp85i1cjubj7k 29m3oklsca6zmh8h2b1gvdduolnd3axkkh 1c 11cch70ybe1ou7i25ho3mzxy8bnhx84irwetqf6x45jrmij9uvxo7 \
1buyvipsaraya7fmsgx254h7kg1an7dcpr0mis4jkkk6ui9x4dxjp 1l 89w7zyrgodydecn1vebkzg9uhawd9xyww @6,1 23 -1x3x7cte0flngaabu959edsnjqn445cpa8 0 1d \
7eddoi61huq8u26lilpejd44yatk0i2pqj00vr4d9ozgy0km54wnrp2bi2kmp ujfxlzscudktb5l5f4ju5jlobuo56ulxvevzesie5szqgztig0tra9f21nufm 1m \
-km2m9pi4kat75yzl467z8q2gz18q6iahvr5log 33ypq1bcfc96gm1mfmxfkdn7dlq3os59a0fk1ad 24 -126t0y1xvekscwqu1jdpuoww0kbrpqicxrvey9s 0 1n \
4wasjx31jbcbn5o95a8cab4hkrd9kty164fx1ktgbyj4ncbe2ah3vipgn4v0alza9lc60gxbfsmjlpcxiwis26kt708w \
cwzh3ggj8lbk819v7nnoqb9bmkn3s7onvqq6z2s7hm2ih6eql55v5h5scw0vo8u2c0u086ys90cp5zz8s4w9p103y9wv 1w \
-8p7v3k0tb2s0zvvautp4ckaehp9f3xtjc2ge6cynyzqx3musz0ej1771fm9ni983r9qgtij1dauixacpw9p2w1l5z2f4 0 25 \
-43da825cqxrwhoj7otnft5uoute420godpq9xyir7skwkwrvjap0x98bowh32biid5dfd9k75h1lxrt07jtb5y8e8 0 1x \
-1p6d6ep63ps7yz1i0enkphu7q34bxakbf0jiptdpkx527nvfef6bkgq7b81br8qgo9gx1g1mkiob8oqe983nhgzfm2du2vqx1guk \
24hklywx5zxcupxpr3d3hqgsyp6h8chiu126ik36a48ewpcayw2equr9b6bmxy7ttj6axmwud9wazwyl2bmbgi635f0k5rpyby0v 26 \
540fmxswgvwwmhj3helzqil0thrips1b6ka1sjwj6syfk6h7a7b3p63tf03d5o9ki5cfyzru18qjjqyn4aoyssxukxhbdv40nb4 \
6ybowmmngcumfg5m3ktrsl5wlxbdul899wxbi6u0x41cshhczn4m2snr74bwjh2pldnwig2rdznwpwljuie4ru0ab6lgvz34cwt 27 \
-3798wxsmk7naixm4k0qa0xy4mrdakwskoq2al7p2v9cl1eaxyiwkc6u1ewowgeiixw9pf4l50i87ouygfh01pk6zutyzopn6rj4doe4bx1c \
5vwm6bznxafgmb8a8yi5wqzjbtrjbceilsqqdyopmdjwgxjz8lkhfbhjkj9x8qymksjhb23a5aa7ctujcfgg559flg18e2zymd5kguk091v @1y,1 @88,1 4wfqqjyh5dn 1mnq7kpb9qm8 @18,1 \
140yo7cl4jjd2xj96gw @11,1 11d57tnmxay5svwm1m26h5r2p7zakwsqvwg @u,1 11hqu8ut0txil5e5d2c2io5zbyifsuoyg5as7bi8 @q,1 \
476ol352iz30fwzx008wt4ess1apdbczeb7gxw9euulnawmg6urpklx3g3pl6r8z5tji0kr1nhsa9bsp8xum5c75kyt4w @j,1 \
2q4qok3b8x5yagiui5yhouxpdzva0sjbv5vs1qt3h4posi6hjhhll5z3cikpz813r2inihhq5ywh32s6ug59tloincovsyn21s6ot81s @f,1 \
g54cpewojawu3r65o7bz44w1xpjlu2gg47l4mzpnbxwwayrnx9cxdr02h342x1v48zfbop5e6r9ooacs945e85q5sogoqfqgh79hc1n8ejq8dts \
4frvyml4xzdt1tfs6qwd0j5v1kt4gb4chv8kr8zb0y7u8dm7cordfrxcza2yc3q4wyyhxeforjn8p1qqt1h1xx8uz6nxlws083etq2trtgtycv8n8j \
b6hntvupg9tbhxbhncs0dqumrt9oq32qpkm87j1bcd416yz4d1n3dy5j1vzuqdetk3xognh6kqpou2c0482bujrlrcl8d1bgkeawaa8z9jkn3nuf383ukg 97 b4 0 1 -hyz8rx @2r,1 -8rwmnp 0 \
-5uyvj ntc74 -4dybbv @6,1 kx m8 0 1 -7rtuwl @31,1 -37m2n9 0 d9o3 @a,1 4o4nx ilsnk @br,2 @bv,2 0 1 @br,2 @bv,2 @bt,e 1u2hsw60sj9go3b 1cxo1an4evmcy68 @bt,4 \
@bj,4 @pj,4 15 2s @c3,4 h 14 31 2 ev9tt @b5,2 @bt,3 106g4f @pg,2 1xsh37 0 @bt,7 3fiqt @1i,1 1 3zr9h @l,2 1ednl @6,2 8wnrb @bt,2 hfxmv 0 1 3hl4r @3f,1 b \
271a9x @9,2 13ikmn @bq,d 1 @pd,2 b @c,9 @7n,6 3 0 @k7,4 9 0 1 i 0 1 1m 0 1 f11lhv 0 1 7rer2 @pm,2 @f,3 n @pp,2 c 0 1 @py,l @92,q @3,b @3f,1 e @i,g @49,2 \
@6,3 3 @43,2 1 @um,3 @9y,1 1 d @9,2 7 @4u,2 b @9,2 1rsk5 @6,2 865581 @r,2 h @l,3 @he,3 @hk,1 1 1 @ht,2 7 @10,6 @o,2 @19,3 3 @1l,8 @2c,5 @26,9 7 1 gjdgxm \
@9,5 89oqgt 1 3 @9,3 2d1x9y @13,4 3y @c,2 gjdgmh @c,2 15 @l,3 16iymz @i,4 2 @r,6 @6,2 @13,4 @19,6 @3,j 3ljk9 @32,1 -20o0rl @2d,1 -5et09 @4,1 fjzz3 @2q,1 \
2vxi7 @34,1 a3f7t @8,1 -41xpt @6,1 k 9 -90ocf 12c8mt i -6sx4vyp btzzxe8 r gfh2ekgl1hd z85aawu30n4 j vdneqx3 6y3gr4v4 s -aozgq7mgdqdz 2veirqrauyy9s t \
13dg4pq5pbrb1x6q7cr 1u7hkgyzcxeqkiqyvr4 12 -uy85tntf4uo2rk 337cem64au7ojed 1k -y8ymglb0lvbm68 0 13 -18bi9kuhnvqgpj2zxoqmn7sc6ha9gxs \
1ekz5kzeeq4i0cjdly0oyfzc2tpqpyxn 1l 7qnxk8tkela3nco9hv30ljgbpx8dmo0 0 23 -ktjgrt1ujdz8x0arirahiisuf0e12bk 0 1d -osklxojifd3i2iqxjy64frtbfviey1yd4td \
2qrtytpbzgrqn4mtgt0euoujuif1x0egc89p 1m -f86djbktndp8hwwd94jfk9g4gnomt9hdgkg 0 24 -fq6scls9tyx92fc1aivqvizwe7cxek7eqrk \
j7etrrxbw9e6hwfq9n2vytxuxkxdf2t6dlvv 1n -d27swhs75ro7lfggex6hdobqv3m5p2c5ivpoa08 80otnfp0orr6vrtwcvtr62r10cy1yldfr3p53a2l 1w \
-ofsl2r9fmzgjyjfa1qot6gqzyefiskp2v3zmcrpn 1s5il7hk5i61j26n6v2m1cm082vkfoqzi0tl4q8ko 25 -q1guuh0u0mycss7nn7wcsek3w8spup7hvncl76r5 0 1x \
-bsmww4kkdute4dlkar0x5t2wgx58jmhi8xk2vogcxad0t38cpe b1j1wnuub9bh85hqx6qmyqn3uvtk603h72w44fc32mq8nu6met 26 \
cgvs842zrnmccsuog00bze8fjqfrw9akb1ezkjuujnaw48pbjs 0 27 -444rfsfuudno8picnqs1qephb9azh622p6i84mfd0rrj8ayd0ytryei3k \
6kij76b723s49gzm1i7be7aiq6vdwl4cdypjlq9d84wyhbqj7je9o4d3x 370pwf @1t,1 b95m3n 1renwy1i5fk @18,1 zgl1yicm2su7tog @14,1 dh5vooy1xp05nq7ygvizrhwkdxybjncw \
@r,1 bm9t7diccy51stwhezvirxdr8lo02dobp8m4g @q,1 5o6vcoir30bvgea4wlitct1fq32mc76w9xqlwsxfk @j,1 1oxbsv58nb4qk9eba3jjqfa3v6lgocv4vozn0dgi6sl60xyk2eio \
jpjllixl6bccseyu4ily6lvk6km5prd15w4mt6s3oeqvfz7lmm6t0d3br 15y4c31eoobw16h4xvhl7ltcszv9xedftp1lj2q9hn6vjdrv1a5vbxtt2m2k1s \
t020xroj7qvp11tbbrnxl9ff2c6inneuntofwo5e5w7395e4ncsida6m3b6u95mt 1ujwkqj5tzo19alq2jz0v387jqpysh78k7cvzw2j0fv31gdryzi5i4skerh9zf7xmgjcw @pg,4 -3gtuj1 \
@5i,1 67o2c1 @o,1 w789v @2h,1 dz959 @6f,1 @pg,4 -bjz5zh @a,1 8c9wm3 0 5ur2vb 0 c00fez 0 @pg,4 bsqbf @c,1 @pg,4 a2bc3 ilsnk -g7kqmd @8,1 -dppnf ilsnk \
-764zwnaz4x jh85z99en5 i3zfjw3hj4 0 6pn1mtywzguymkyn 8y50cpgcbhtbttkw k4x4whwqyekvvqvx 18qp1rj9plh2n53wg 7bbmd1pqnf4or5vh 4h2i6cq65qwnwwsg \
5x18nc47cwj4qkpp @7,1 ecmp3f @18,1 @dd,4 @dn,4 n 14 @a,4 1n 2s 1j 2 j32phn @6w,3 @dn,2 6mbl9 @22,1 2 adixnh @9,4 @dn,4 5fg7p @7z,2 ugfn bwo3k 1 ew7yr \
@f,2 wwvn @6,2 19uq0z @6,2 2v64z @133,2 dfs9b @u,1 4 8x70p @8q,2 18m4t3 @dq,d 4 1 gjdgxn @9,5 3b2ozj 1 1d @9,2 6otpu 6otpv 1 i @f,3 @c,2 3 @6,2 @ck,h w \
@en,6 @u,3 9jj2s0 @u,2 6zue4o 0 1 g 0 @dw,4 @13,j gjdgxo 1 1p 5ighn8 1 44ud72 44ud8f 1 1 2r88tm 1 1 89oqgu 1 @f,3 @r,8 rh50zt @3q,1 -guqz @3j,1 1p41x \
5yc1s 1032mz @3k,1 198eq5 @8,1 2ku25 @8,1 -54uil @4,1 o 9 sajjy 9zgbq9 i -8qdnlvjv cbrplao0 r 2fxlxpjl7cdb 969enr7yqdc0 19 \
u5zar3lixhmw4aq960wdqc75gqgcxtwj o1u31nks92e0illi2acj6eh7unv5bboqo j 7wnfvofu7dwt 6ed7n9yo8osg s 6kzkio6pass8yagzt 3b22w3xh7r06w4e0w 1a \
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
2kv2nquhu87pqhayphmlt4b9c8y5wxqsok2ayaggnxdfpfrdl436iyi5hxkolykdbptttgerg6n2dotn54gamwmroa5x2cck9zhqtphldzofdqly4pfopgo3ih8nf28 @9h,6 -8c9wm3 @o,1 -efsj \
@6s,1 -232h5j @8b,3 @9h,4 -67o2c1 0 1xystl @a,1 4q1fxx @6,1 @yx,a 4w305 @9h,5 -klim782qu89 q2g0wdu1qbt fz6gti8n18g 0 boqe2nb5ma6lcxwv1 bz46077cazzp876rk \
z2767xxguujs2tql3 1nvku100pizyi4zxts vw2i4eqkl3pae1hn qy0dig7ioqzbrg68 2m1mazbr5xlgkvitj @7,1 cibimx @9h,5 @yx,4 n 14 @ne,4 1n 2s 22 2 21er43 @hm,2 @9h,3 \
vhtbz @n4,2 5q1kxd 0 @9h,7 fiexv @95,2 efbwl @hg,2 3ruwb 0 1 13fclf @9,2 39x5n @98,2 gdj9l @1h,1 7 1878rn @1ck,2 ad0y9 @13,2 2awzkd @6,2 @yx,d @82,2 8 0 \
1 33uu9m 0 1 dfimn0 0 1 2 @8h,2 6 @f,2 @yr,q w @106,6 5 0 1 e 0 1 7toj5n 0 1 8poxq2 0 @109,4 9 @i,5 @wl,w q @9q,4 @9w,3 @a5,2 3 @ab,2 1dm4ej 1dm4et 1 h \
@6,2 n @i,2 5 @i,2 5 @o,3 @c,2 @r,4 0 @aq,c @3,c goz9wx @4z,1 -1wrtn @5a,1 42sopl @4,1 22rjp3 0 3qcyr @5a,1 llio9 @6,1 -1jw9 @89,1 o 9 1cxk8j cnwzom i \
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
bmw1qe6ei6m8 @18,1 2d96rqhvjrgd4r0bchs @11,1",
  "8t45je3gma6z9av7hr78nct81rf5p43lsm4g @u,1 8dl49lof6dm93dh70ifdqg73xsh6jfrf7ppxc37k @q,1 \
3g31xfo1xmdm9dkcokmadajomycowt5vqatc0s7czvdqya4gyecbi6mqx89oa2g4b6gvu0etu7s3rmqbz6uu428eprm5dzudwdxq8 @j,1 \
1b76xqddzwv1hl245w41nibxmat6he3felp487g3utp7sj5vss806aulh40j01eaeih3b7ud0sezdqyfjpv3qwb8fk48jkekwzyrw6ar8bhzcwzk @f,1 \
6lqrh05kglxay2v8rtuby9z0vs82msvh8o4qqx64e786hos5u88x53nl27tkmnh5sg5h1ua88flpihm66y3qdepo8ep7k4tdo3q4v289b7jijkvowc3s2dc \
168joq13ij3fmdxln57k3286lxgxqpvurz0f59qeu1u6ei1hy5qsd7n3xw4ve8gr9k2sdr61b5wdmtesvw0tqlnma5ammzkiwsr9yy95q5dsthdxsyuu5cek1b \
2zdqnil5rnlairtqhe0ol303hf4ga8huv6r3wtm5y20zj2q3zx71627kybv3902nc8d6gvyx5n7dmwiow4owya76plspbrcr4vjelzfxuxnkdf94xbssfz67rdxtds @y6,4 -h801id @m,1 -acunpr \
0 -23ssz3 @33,1 -nawzd @2z,1 @y6,4 -d9azh evu4g -zn7zh @8,1 r1ud tro8w xyb71 @93,1 @y6,a @b2,e 812ccff74t813a9if 5zk303lo5hzum3lds @b2,4 @as,4 @2,2 97 b4 \
j 1e e9 @b8,3 15 2s 35 2 96xc7 @y6,5 6b3c1 @kj,2 vqkf9 @kj,8 nch 2dqf4 1 59c35 @s9,2 s0nh 0 1 2nb6t 0 1 ecvr @t6,2 6dq2v @c,1 b 2dnavd @r,2 2dnirf 0 \
@y6,e @9q,1 d @6z,f @yc,9 4 0 @16k,4 b @a8,5 1e 0 1 4l 0 1 gjdgfo 0 1 6k 0 1 1o 0 1 q 0 @b2,4 9 @x,5 @1lv,9 @1om,o 3 gjdgxq h @9t,j 89oqgv @r,6 1 2 @9,2 \
5 @6,2 4 @6,2 d @6,2 n 0 1 19 @30,3 @c,2 2s7h7t 0 1 ayyi4l @f,2 20 @9,2 r 0 1 p @9,2 f 0 1 5 @c,2 7 @9,2 3 @19,5 @1f,3 @1l,2 8 1 gjdgxu @23,8 89oqgx 1 1 \
5ighna 1 2 @6,2 7 @i,2 7 @6,2 q 0 1 2ah 0 1 gjdc6v @c,2 v @c,2 b 0 1 b @l,3 @4l,5 @x,3 @13,3 @19,4 @1i,6 @1r,9 @3,p -45k8r @98,1 -ga4j7 @th,1 -y8s5h \
@8i,1 b6esf @8n,1 5zn7b 0 4ll3x 0 -3l68x 0 k 9 @c,1 3u23sq i -dwqa19b lazp3kg r 29ax7rtkr 6kq4mvn5s j j6wx3s05 3iiha5rso s -fxueiir2tbvb 58b1s9myxmcqo t \
1dz4dukowbptwa0qho3p 2odfg75b2yu2wmnso3y8 12 -1mh32td52yxo2lc 41okswswr5wdz2t 1k -1fc9hs9dq5rcy5c 0 13 -14t8h6c9qb4dic29gzilzbbnoqscbfnk \
gywl9lp47ylhzfo520zbtc7t0p9e5ji9 1l 22j8wcijso55dqpaijtfmi3x4xmebn5s 0 23 -4gsjiamskspkn26pm9tf452pis7d1j4 a0j8f3yar4heqtbanmey4bxiwa6q239 1d \
-127mgspr8sf9ug9bihnjawhpj9wyk3ts8dm99 4vf7f3gnhpu6uwlke634xybxr3nnlsfio2cfn 1m -wqbflvtr418oc8hdgpkxwa8kr1w6s0s1c4cg 0 24 \
-bavdn0nhyyi03bsc5ey7716vuhon45n8i5fk 0 1n -2awz45zwfqi55bvzz393eau44psif1h6m11ucrww 13haxky30ekc6idzvi58efcbgm7unuxx2ff619b9t 1w \
-cwfndy8hthxfwhxjqh5xfjbmsh68yloaap5kufnfj z3dpumaocy2tscfw04ngtmy6rqz97i5e5phd4a0ps 25 -ebf7rmohltlfbc8j40l9kxw5cu173afiup5j42nnh 0 1x \
-xu15m8ghcvylwbvtcfrcyznqfwfdlsbf6jdl0dqunrl1exesfm su9xx6210gcukbj863t4ox0jtqel5sotvymcj5iiix0nhjemmj 26 \
31aorsqnbefg1a26b8xvomusz7oc5b5f400wvo9b5nrh7zyctc 2mdzt73ggeksykonngpk29jopm1bqpimcq2150i1ommyv1rif5 27 \
-gm51rygrwdjkp3e4r1z2zk3bfkpgp7qfvlcpmcmt0lyt6la1mm0bcynw6t qcl5umboer4siha8pwofnjth2g97hqzrhcwnx6fv1x9ryzf8mb4c405qyx 1x11wd @1z,1 mrt13x3 3iugwz46jocg \
@18,1 28pyynsahbqau6tc @14,1 69ziuil5sudpzd3wnm44zuv6fwk3xv08w @x,1 3wbmmcja1et8dzb7auzra4ogdza5odsh7jry80 @q,1 \
19bwlqqmyk1lr55hudj2pj3nhnsm987r9mpxbkww6w @j,1 8byed7e3fz9yk5jn1fltgdelkij705uoz1b1q28bhf4i9u3c0xkw @f,1 \
1coyonh0t20mlq2yucoouj32sqelkm6zozoa0gmdkigbcos92y3pcsp76ke3chs 3ihxfxd9o08z86w5y6bb466yebrs8an33aer8p180wrzfgtsqtilevi8njfzwosd7 \
8cadzp7q09x7zdncxpxhqw8tjhlxtyhig4fne1nsor040sqk1e9p6bnhs34l1a2krh9xc @op,4 -7d63ph @2j,1 44hqh 9awbs 2ar2xf @q,1 44hqh ilsnk e9 @eb,3 -4zkkcx @c,1 \
bxz6x9 @a,1 7z2q2p 0 2m2m1f @35,1 @dr,2 @p1,4 5n29 @e5,3 jnxvl tro8w -iw5r5f @i,1 -bnqx6t 0 -2ecyfcfd3l a9xpcp1edt 9zpqgl124g 0 4vqpfj183cr6ln1 \
6sq0oubyy5hwy68 en84al3oa29jsx3 xzm3g7nuqrhkqv4 86zghsopryii1r25 4py2h92b9ptfvqbk 4qb06mazm3kcuow @7,1 3qwqpv @ex,1 @dp,4 @dz,4 1n 2s @a,4 v 1e 16 1 \
@15e,3 1qgogbh 0 @e2,4 2ixaq5 @p4,2 bqicb @16k,3 @e2,5 1ysad1 @l,2 akz9p @yo,2 6c7h 4ng5w 1 k3gcr @et,2 26bh2t @c,2 26b9rd 0 7 9fu4n @r,1 4 3pga3j @9,2 \
3phu6n @e5,d @yl,4 4 0 1 f94by1 0 1 1a94yz 0 @ct,4 @p1,h y @md,3 89oqgn @md,3 @x6,d 12 32u2q @nj,2 g724mp @ns,6 @6,1 19eo1pf @51,1 -sx721 @2d,1 2s5sn \
@45,1 h2z8t @2z,1 3oiutp @6,1 27c7qt 0 -4ap3 tro8w o 9 b4n6k 2misdid i -2miik0xj9 38oz14g1s r u2cfsc3p k9c2y0sb4 19 l7vnc6qv40dbx83yi4838p6gkzxwmc3hl \
iy58f67xyfajol4hxeqdir27s70tpsmlog j 15wv98q0nwqv2z 2cppa8n2e04zxc s naafl72sbcmlslrhn fres6n12ctt94wzuo 1a -3a0gfad7vlgcm7fd32q09gi7z73bx9iu0qrpzmt \
4l2gaxngpvh1a9d9ok2a93gd6u182qpm0z93x5s t a1x7eqqbum8495yhttnsi8ky 1bnfdi4i5n02n2oglteynxvah 12 -le0185n9z763d5hzwhbeo sgg41not2ortxwby7cp9p 1b \
37roaw44b7n7irjxsq3nsznqxpzxahcszadicfv8yc8vtcf 4mcilynxhs71nhzxv1sq77srjccbojfcpjuvccy93y4cncd 1k -57lcvqcbgn2z2x68d62o hd34arvm0f462dmjnegn 13 \
-9n4umymc1s92mybx2x6udpry1561x9y3bot1c jwakibb4a5ss5p8tdd4xdrgwsizg64h3ece8p 1c ai5gxsvfm1hxqv6xl4vyhn8pz25d19vbox6w469bqhcaft4hecbpfd6vwtc \
dw42d40w17y6dm0ub42bbhp8l65wbfrb1zi4369vno5phnpwxs04k0hxzsp 1l 23fcd4jbuqe3q72ortdqrfcowui7jyz1oyvi8 @6,1 23 -f58j6la37ifg8nuzodecgzj259k28sb5lz5kw 0 1d \
5esp5jm41cnpwegqq8jb6u75i9fsdoszhvcy8xfm81af3dcyilwyqsjtxccbfsx57ki2 e6xeul4cc3sn5bveuh8d54jovux4ymco2pmsg5epx2hn1swffl8lhdd1clb3s53cuvab 1m \
-izong4v6jhbjfv0uwsijmf7r1m7l3dq7l5pqrej9c0 2fejb74cqron3s6gh3hayhpjee10tvjv33o1rl3fi8z 24 -lm5wnkujtcu489tvh9g4o1dyew0o82xn5qua5sg2dc 0 1n \
1ggfw04l1bjfqqp0lt5db9rxf0z1tcfzgbj0zhfo9kjf7gdxfq6vt7tyetqj7ykfbroa8c64k0szqhauxckp25r37zy1odhwtndhc0 \
57312c5gii6eb1m2w3ha86wohpt1ol8znbbezev5qt7a3grawkrpncg8wcue74xg3khpbyrnfb9z0h99w6fqngft1usefp8mvdeu4t 1w \
-2tn7qcznxdwzf40mep8xri1xqzfsi44mkg0y32s22sin1fb0eucpe3rnevy6ioh6ad4fcyjajak0oiiw9k741amhmd8s1ww2mmolc0 0 25 \
-eovltt5k1dvmprsye8i7c5ci7i1lnv5c4abff92yuwdlqy6lefhqox2strrrd0vsz1kcvdld30fsqewbwocd20k0upklb2wwsg 0 1x \
-dzopji6d0oigm4zkos119d784x0qbot3sazppzkaitd6mhnb9rfb9lmhjp3v419ckcwzf6rw7eam7zcbqmfiv09ljvet7kidr5ks7sr46070g \
j8hmqa956hibw7hollhq8b4fqpbozplzikrgxtvjm9blbralam2yysv1viw4sto7nkdrv1z2ao6zhwqyvncebjaweo3i5jzj1mo27uytld3cb 26 \
a1ob6x2mnbmsmnypkftnfv2jxmf5njmcv697yy80b6024orewnk6da7epg3f7026139kr9rn26jqhaspzb2h371x4ihdj1oc2f4fwraa6o1kw 0 27 \
-9ks7k7kkja5oxmv8u1e38gp87br2hza76oq0kicmsplmsfas7m85z5chnaz39i1x8y3z9thequ02r4870fr7xavopqaiu3kjf5ak5fc2l7k8uubvp1q8 \
i5ffm3dpgk4whje1rf7cru09d0u5u49mw9vtkw180ikqhqi038y0bn1wu8m0rawci4d5lrizv2ukvi8bgmtnvpl9x3hox4te5xhra5l9cp0o4643tz3l @1y,1 @27,1 3t8in2h7gxcf \
lply4ack5k3k @1e,1 2o3akj62cwmexpz2u042yo @11,1 33qj8bc4cfefh3ajxwyehg9ciidbrgyb394jcw @u,1 9526psvg0k1ew0epjyzpwg5jyvqin5em9irpn56l5og @q,1 \
kwuhx1rkrke5pmwiupe8jv4frs7oyapftufdrym6yvd26si1kxont5tdfvn24bx8whr5f3spwd46yxplblajxxgxe0qzvkyduci5fk @j,1 \
13hdlhrniitl0gkih03thql5oj9i1scz3a2ahdohoog60nkwckh3tv32m06gxbbm1fmcvlxqql5zxppyy88k3xjcjojj80tocpzo6gkbcnpzwk7aps @f,1 \
1cpqjtcepqkjn8if400q3pstjf98mpkk24wr0g1f2687wao8in54tsj8hllk05o60xfztj32qfiaum4p07ki2gl8lol8rn1csnpo89or6wiwlenniinq66n0g \
44x6zp5z81zz7gsnvm66tiwhgo3s3vfjjeekgtmnromivlwk00p97z437brgxi8urga2m2jl5zuq45f0f0psjnrlxjmtoz0aazkackn4nir73gietzmmmq0xsap \
bhpc281h441o82gdw8eq53aq7xpkkifg10akdodcri9p6n8y52j526vg5r8nsrbxc162uolafdst9qkjzc0933zjrtmtxfechghi3nay9972zc5kwssfzzoz3oqlgqo @8e,6 -bxz6x9 @o,1 -23zu7 \
0 -5yzlgn 0 @8e,6 -44hqh 9awbs 5m7nb3 @e,1 3fdp7d 0 @8e,a 4vmjqz @e,1 @8e,1 0 @8e,2 -olzgd0fwq0h u2wv2677m41 haoi130sjk0 0 3eiofvvojfkcpdt8b \
3gdcl6p43u73cl30g a7k1bnn1map245fox h9uqxxhkj6zgqxf28 fi7fc105fkz6o99j3 dthecqsgfcsdecc1s ldsbl5m67wowt1s4 @7,1 piqiwx @i,1 @84,4 97 b4 @x9,4 @8,2 @c,2 v \
1e 1e 2 cktr3b @16w,5 40kbj @4x,1 2 44vgtt @9,4 1 oumjl @6,1 6 @f,3 nmw91 @c,2 41qzz @8q,2 hnl83 @6,2 caux1 @8e,2 y9h01 @6,2 1d8rj ntc74 7 fktpn @x,1 4 \
2fx33x @9,2 5mhtb @8k,2 @xi,d @6t,2 p 0 1 gjdgwp @c,3 @14t,3 @7k,a 13 @6,4 @i,2 363tdd @i,2 2jsgjm @15h,6 @ux,3 @ur,a 10 @9,7 @o,2 1i3rwd @u,2 aiydbh \
@vx,5 @vu,7 @10,a 5yj9r 7fx28 9fz2x @31,1 ecrdf @92,1 cr37r @38,1 1ocnt9 @6,1 cf8j9 @3l,1 2usnv @16h,3 j50hw 587yxb i -2fp7fw1p 386p444g r sct0pltywd \
3367x0acubk 19 gn5ggqrafo9ph0frtxsenp594m9h2dtf 4b8nvve2wn6lmbjaictx4jkzlh2wvthj4 j 1ooxc3zc6u0rf 23iu67g7ibxtk s ebqhxz3w5czig7bvn chn9d7uh2pwdjysjk 1a \
-a7iticrx49980wlhp6nsbhon2lum0kljm2n6pr jmd7l54cheqppaocneyzmp7az8e5l34lgd5j28 t 1hohnpoh69j3jyqvvfq1q13 d0ghu3pu1m5a1rfxqcehdyg 12 -8om7wn5oarytg18clc00 \
s64wnx6d7z8jlgdn86vh 1b 365xp6eh4up9wdx3akezcslooftcl16vb856loep87lwsr 7bh6pfq7d1j682z96i8z0jqoivg4lugcujliujsfwnnjuw 1k -9bjkuqmt3oknvn6l71fk @6,1 13 \
-50eihzl5he35or190bzsto1ivgwczlfiuww0 4zpc3vynnqc5kcsdeq90dbuzwycs8k2xaffd 1c 5beytc151xagetf551s4rhavjkzc81ulzh7607mpmy0wictncdzbfugg0 \
7dp48q466olg0dung8lfxfwoqnz52kl75q7dd9354ndpcctxq0lqcvm95 1l 634m6fvdxi6sr9iuy3hh4mdc0opc4kxm9iio yxxcr7qlm4d2yhilv3r2lb0zeohhnwkh0zzj 23 \
-pp81sg7676kkql2e43rrbcn15tph3h7nbklc 0 1d ytmc1ojx6oj94xzdwigwk0ej42tlpsjpowndbq6po85gca0pfslrp1jmqub5r2jx1kv \
23cwbn3kgeo7oo2q0lxss7p2w5li6qdjwg0aop3uq6vyf3cqsf6vj5ahhaqmcfpip0ls 1m -p5yo2xjmldw9e1em7ijdi4xoi24qh9g33i9t60ao0 \
41116h5mlhzeuqbqgoal29pgzn6lb6bmszmnzsm3qh 24 -1r9c9qasfvmv53ljdx3dxfuvivmnhokoehtnli96o0 0 1n \
rc99lsqlh8x3wq5e9c8vknbp44cfh4ed9b32wlr2mfq7gypwkwozwjgegev95kf5ta67q9rtt3ahe7j1v9jiau8elr7tlc7ikn40 \
2477y4b5t1gm8xojmhgs1qpz16ngbowx0exytokvdcsmbno33ji3bp6y9ri3n6mct50tg902pmwstq74owubxuakvl274oy390yhp 1w \
-96dnz95cwzbc0r01711kfg344a2127cjsdjvj76rnkmr0yeqbd5tg00fa145xoebsbilx4meupwgadwdi3abecjgr5bu1dzgmojr4 \
etejmu64na8bqjrtde9gc71t8ak69uef2wlrrs23lhkc9lolosin9wcnwcipiachnz5q5r0izgdls3dwudwbkw2253fdwummr6pfv 25 \
-c4k0shs9963irdgx7f3vwtylh22yap2hoqlswwzd6ttnkz8aum1gwq1bevhc85sla79nra1jvcpdkrdqd9nvm8p4mo7e32ebk @6,1 1x \
-19pvkr7326aw3p1gyflthfx5wf05sa491qfztq5fe7sypsyqvb03b49e6l8uj7ix1iaxak5wp67fajv4hs7o4k7cp9mbhcoimbhfnuj4jqon0 \
1nnne2c7dc4u6b6zdh36hml7d7myhedtuqds09kq7nwp1g4e263gksvrjp37ayzm3muflcgv1hbvxb9d9vaejiyegubsd2dysfswr3c8a4q3v 26 \
1pb3w2xtrvokz2b94mwv33psx2fcg3uom5hbghucgbrgrkkxrfp4h8evfmezmcnxtqfx15kqmzpkjq64ch4rz6fms7jqd51zqmenrpqij9c0 \
2ldje6shsp94yx68etvl441vvmwsxhtgzky3541511f6bno383a4197gib3g4ngm2k3t3o7lz6rzvskxar273yd5felkwz1igc7onmg0fuvh 27 \
-lvhb0abzea3cn5wfp1okhymoxh3zubq987brqthiyje1n4ob9p0y396k6idpte4b7o65xlze7eqmiqf3k1lyjsom2kan7090zyzjhgv85p288go8nb4 \
12z2tfo06bf3zv94adckq3k6tj4je4a80bdgtj3m2qnwdu2ua1lfv95c901edepeyvmoev8kg84bxl385qjmgm69grecocn3cnsk9lyjgdwfn0vpge75 fonwrx @23,1 dle2k2740pj \
2egu5o81zkzk @18,1 2dnzqdboyqukof9jpxf5s @11,1 dk7xhd053yt5uyza6vyly817u13g68g5isrgg @u,1 x91lfdrra698jwd8qbzbx2z0pte315fopwb19vpxj4 @n,1 \
331fcb93ifv11gmlchffuie43q2843gfo9z7c01zd1uuyzkuymjpk5enphg0r3uf4hwek755durxb0efcaredw5rpj6xj3e52e2y9s @j,1 \
34kjxqc0gsa6rfmfcijc0rr51zm0gec4uw1sya3dh4f9ujg4ej02p02ilffpmu3py1wnosgu9aimvetouqx9ocgvr0qm97c63yadv3x7sbp3uo4qo @f,1 \
2xr9f5jsw044wc3idanavq82p46twgua8jr21ykhbsp66q64lav5f6daqoe411jdrwjra3yorub7uw8p01rew0axrwo8ycmjd0uqzujv0edgodq6egomrgu8 \
tft1nulxcmtb6mmlcu7t406wizj1ykdal5pdkeiymyygp0gfwyciw5niyh0o74pvwq208q9owdntj831l3yp2skrhg47ezs5kvjctsgnc9fcdguebgcbv2hmpb \
220zdlipjgqxfygrgexj96uzstao140ffmc1sorgy5xzqqjcw127addzb8rq43b41ctenplfwl6m7g4uuse8jhdl3azm10kpy80ojfjab98uxj588ghuo3znnvf2s5c @vf,4 -8ycmf7 @8q,1 \
-wo2ix @5z,1 -b75e7 0 @4,1 @33,1 @16t,4 -71mgsh @c,1 -22kj55 @39,1 1ofotb @12,1 cygp7 @4,1 @90,2 @94,2 0 1 @90,2 @94,2 @92,e 14oza2ly2b93cr38f \
v3c5aoa0yjru59r4 @92,4 @8s,4 @4,2 kx m8 j 1e @1tt,4 15 2s 2j 2 dnl1 9awbs @8t,3 2 @hm,2 2 mk6g3 0 2 1bz3xz @hp,4 @hg,4 4y93r @8h,2 da521 0 1 1v2kn 0 1 \
ljdl @16h,2 6dfpp @vr,2 cqvfh @f,1 b 15azin @6,2 15axkp @hd,d g 1 gjdgxr @gv,a @h7,4 5ighn9 @6,4 g @l,2 2 1u5hvr 1 gjdfyh @6,2 vp 0 1 d @i,2 5 0 1 7 @c,2 \
4 @u,6 @r,3 @ia,d @3,c 5 @8z,2 l @l,g @9q,6 @a2,2 @xu,4 @ab,2 g @9,2 9d253z @9z,2 2e3rvt @i,2 h @9,2 b @r,2 @2md,4 @bk,3 @bq,3 @16k,9 @3,3 @aw,4 @1xu,a \
@1u,6 7 @l,2 11 0 1 bag0z7 0 1 2mgpxj @f,2 7 @1f,2 b @c8,3 @r,3 @182,p -pnfj7 @6k,1 -4cdy3 @9g,1 -6tv0n @9e,1 56etx @94,1 cwz55 @8,1 9wnjv 0 -1apgt @6,1 \
k 9 -rbg2k 1kyji3 i -68xhdh d6nuip r hdksiapl0fb q607lpqv2tc j 1dl5qmk3 7iv0a7os s -n87jt1jdyccz 2hl9ysogpq03k t 1pyffzybmrnhjjtr7f3 3m8yesm7s4w7djd68e8 \
12 -3qyybfe6gj8kig axs5tbnhukvskd 1k -3usinyiyxuhy6w 0 13 -8oqohlrm4nu7big4xfbpaysl2c5vr4 2scipt2mn6ht35dkjw973m79vu19x0p 1l \
el1e9vgt818wpxir2d46ot9k17fzeo 0 23 -18eelw1g554dtln6yirw1026ahiark0 0 1d -dsva4l5gearl775itocm0m6594qvqdgz2lr 1s66n25kmlj4uxr5climd39ia8g0qk5r05d7 1m \
-28dxnw943rbcebx2weehmikyovuv8mbei58 cu1bt8bbpwmkl5fgx3q2m93nnaejpmr012n 24 -xf10suzqukahbxxqbjvafm6kpzrezlfr40 0 1n \
-1ja65j3itwsvk5ya6r3tlcq7z0zrehh9jg5l97x0 sr0er6l6022ock7lx549o7yu69ox2ccklz0dsj5t 1w -anxhi8bw1dv6wtckunovx5iezkrn1xw5lr5cpw8u 0 25 \
-bsnjchm5qufds98mx9qcfi0c1ygu8nwehz9r0pcj 0 1x -stsxxcbakk61ygr1l113c2kjih2fsxr5hfhybgubp9utl33i29 p9yvghlnqsu8sff2g953c3r975dym6yefoqgig3h9lhnr8fwqk 26 \
1f60f0mxyv3hz98p0uu3frgqkpmzolgvfv5fa7ebalbue46rk9 19hxz0vol51iftkjx7nnkel5uygwbwqx4du4fblrv2vhdyme8j 27 \
-7fdujdbspbf4h09oourawov7fwvvlsuc6y27xcfzpjkf2d2m385m4uwki c6o5o5gmduft32y3jjddcjsnirwzk0ultpwh5waszrhi0cioos8o4i2o5 2a0s3 ntc74 2pid28j d303suvfjeo \
@18,1 4stlk4fmwq9quww @14,1 126egf3m0bbc1m4eci24n1xrnfeuojr4 @u,1 97ww7sxnv8k5l39fhxlz8w6pc81rbfo1goow @q,1 tha86hh17bzbjwhzd7p5m8f4h5njc2d99wpazfdog \
@g,1 ax6ctqxmx2rmhszkujswjmcm015vofmg7rbyyusu14grq3hx400 @f,1 o06tjh1xo60xii2zmn5x5uy06s47llv5g111xtgavhl1g9xtd8ukiphwwl9mo \
13pgvw8bpeqaa7kp9blvowfbq03sf70gul07iic9qnynk8padv8d44ocereuxrhih 2kktepuz4nr1b5xvgk0755c5vkqyw3pfcu48fcr1wayjbmeity16aslb0qy7l3rtdb9xc @bt,4 @l7,2 \
8c9wm1 @2j,1 1cw1wb 0 11j8kr @f2,1 @lj,4 -a7nrb evu4g @tl,2 6dsu1p 0 375llz @c,1 @bz,2 @17g,2 0 @1im,3 @8,2 a5qgev @g,1 -h7u0kf 0 -5zhmi5 @y,1 @tl,8 \
86jczezuhh8k3x6d @tl,3 er06kb @1im,3 5v 5k @c5,4 1n @25q,3 @tl,4 17 2 xdrhkn @l7,5 1qzkyl @c5,2 2s5wfl @1zh,3 @c2,5 81w7n @tf,2 1ix0d7 @l,2 kjlnd 0 1 \
vymjd @i,2 ef2yj @l7,2 15j17 bwo3k 7 2xfdj1 @1ig,2 pdkj7 @9,2 1eqp6v @1s3,e 2 @ti,2 2eeikk 0 1 2tsl9r @1ig,2 @c5,4 @1sf,6 @3,4 11 1 @13e,5 89oqgi 0 \
@128,4 @155,3 @7k,b 11 @82,3 gjdgwz @aq,5 @lp,b 15qvpwj @2k,1 dslf @ex,1 295hch @4,1 2bzz4f 0 1ieh7 bwo3k 1cf2ld @6,1 -i3qz 0 o 9 4ruo1 58r24e i \
-19tn5dewl 1j0q69m0w r 24tulpi7ay9 loegnuvqz28 19 3byqtk1k0yk8z111yr6uxrie7k65qecvb9 1zh0eg90jucfkfe9bhvup3q2sph2q1tc6ps j 4jjaljtpazbfr 690p40ag63u74 s \
1ocwvkbq08d59d8er 15v6570c7khcz3ce8 1a -48nmhaygbby2er7ucbg9tqkbv1vp2j3ou6akafr 84azw8ubg5oig83w8u42936nf3kqo4dgtphqdq8 t anrq9j4h4mbn0i1macr4rm9 \
26mlxh47mo5p94vzhbhrz128 12 -20vsbkfzqco50pja581s 4eh7c158hcx58kc2fyif 1b cvg0rszmnwdkuzl043rbs9kflpa3vxoonqndmbo2wq29 \
krci44ekrcibfsconr8mo66gnrqhsx31jv8hs36g3j2w 1k -1gz03jgn0ol957efjxfk @6,1 13 -5kz0y2un53hat7do8w6x1seddfcw3pxec1zwg \
agvwgxnq4soovv2k641gz4itjbr4aeb20e4c9 1c nf4ylf782ttwme1sqbcoavaefg26s0e1p6onss1gdkzsj5vdbi82z6pl00 \
t8k6twpdpejmm377ueh6je3e0wofr6h846en8q0j4ktok8rsu18boe53dd 1l 4cshd84r4na0ymonwmblofddxjyg7j9nm29s 15vjlvqmwj6qrjga8og5vwi3a5b0h5l881khd 23 \
-8iavcn28hl45jptvqw7qv9i9ikwwqcpiu8hds @9,1 1d ov2q8pt9hixqhj7qccq8y2vd9qbr1eborsyma55t4a9ely1e69xutapdaah4iq8dr \
20zy07yxmql3ovib2xsgu9sah3e41a7fafn9w3zyz22ab9kbm7dg6a4dfp2at6c6l4 1m -33f4pofawkcch36brvqnuec89ykwnwq17vnhxfnf9c \
fv9rezpruqbt0k6er3cxyr9nyw19ne3tgzi67zx2xp 24 -4iegush9eia7lfsy1vakcd9qsd6aqq09jjw5h52hvk 0 1n \
46r2uuubx7atkhmlwkwwaexnbsvbofof8nhvl91mi9t6awwmrlf06ale1l8ahqv4yz6wgm3gzhqsegwmp6r6zauoss6patcam46io \
d12cdvs0shpqngcle2wbmm96zb4020aua51aump0y257hqtvgk6aplkkmhgclbo6r1j08v3ugmyuino904atmtumushtkem2xp0zj 1w \
-7kodntke3wz1ths22tm19iqi8df5cgqm4prr9swmi8nkzfh4gtehrp8zk23vl4fdyjhjzv6sxjtxei05qbcrywnl0cpjcx17ss83k 0 25 \
-1fu7s814upfwmen2tvxqrwwuv1sqshog8632bvxsnmx4msdzrhof58y4wyl02060jqpv21leguo9h7dlraecy27gr6j2xgq874 0 1x \
-2t4ons8dgufj4hd5qagthvx3cuqt6zjzojyr1qapai73urfs452dr0yh3ik9v7nhwy5irk3h62mjj4ohmhmzq3tufox679585zpf11weicxj6x \
3rixkfbo8wma7ipfh4u8wrmu1q0pqoxxuds66hwvsl8omxw8x4fne77ktoxsnu1e3anc2kqzvytjgcmshncoq9sl29daqhz521cod7o5e6deyg 26 \
a1aa2is0j4az2qywdwcjlppv3qlfcrkf1zatz1u8ols2sjairoia8oj5661huswrf00n9zxomsyqyt85cqxba09jw90tj132964fio9uhqku8 \
gxv71wyj42s9xu6fn3s43gcr7r37u48qaq0rt8lz2nl2v8j451yf9wg3pm82z969etx0bldhhuoxjkuk7f33a82ms65ub8w4r631ngio9sodb 27 \
-jv1n3gh6bv9rgd7s2wu98ef06vjm1tarrpwxh36rz1967eq2ab2o98amskhxt1puwezv4m2t0rj00b51bm4bs4j1hiwcucclh1z2uy6gzpcrkstd8tfk \
116j3cfjj7dguo99lj7zvzki0tz4fdawtt52oryebe5mxk2h8xf5ewluci4bfz17fxgk099d6ty2qpd87bljusb8bsfnkr1sre6vkv6p1vn7gf19fte0d 8wvllv @5h,1 udle1h90tof \
4tf7pav1zshs @18,1 fyahtbybxr34lj5qcni8 @y,1 2f2e8pii5xn8qas925zo15uawr2w0aeelgpfr4 @u,1 2eki597m7456zub0utuqhle8i6ykdsmk9q5u846bsw0 @q,1 \
1yjo36hf7jidhyv7hutuie0oomixre2lwmwxhpfq3aja3mzb1mcffjvoarf9cfng8w8yqowy2qn3yc67ezi3tjdmtb8gfq38nn6e4g @g,1 \
vysfuo4t7fvyieb1pmunyuhrbgamtcjanac8tfihyruh12ye7zu7qdpf54ytew1u7cupk6zs03blpd67vlq7sfd3up99n9afspd1teq2f3lp3jfpc @f,1",
  "2uys87xq2vyj8fqu2xehbcbstv67uici4huokmu4z7d4jcphlwfz87mvawtkalti1rnoee5chn8585jnz94ecegmr3j8zdddnw8mixa0ind5iincas708yjnk \
hols5zeqkhm29b8oskvf0v8potetjwdr8wu2u1cmjxta0lehcx63f0i5suogj2xx20qhn5z3ulthd4nhki1hec21iv7y93vrkxl8wjro20mxsa6l9u6m3m9vww7 \
1b2x5n0repi05c87w1tfxqnk705h7ns9o0fosyex5jkykg20tpbyxttlsg35nxeuw039smqsc9r5dbi7smswscfx29ka2aavgpftavbldpq5icrn8vw2w1kg4wtuuqkg @8h,6 @to,2 -imecb @4,1 \
@to,1 @2ou,3 @8h,4 -8c9wm1 @8,1 76lkn tro8w 3tii9 ntc74 @8h,a 2a73yr @q,1 @8h,1 @i,1 @8h,2 @km,8 7wevv15k2hq0utzu3 6wqp6de87oe6p660w @km,2 2u6bf 1uz9k \
@87,4 @20m,4 @to,4 @c,2 v 1e 1m 2 kxt8nx @8h,5 1fm4e7 @8h,2 20kt4d @8h,4 1 @284,2 @to,4 2hsln @kd,2 1ndpxt @o,2 9fubl @i,2 dh1n7 @88,2 1791jp @9,2 2pbdz \
@20n,2 57ne5 0 4 18ja3h @f,2 18j0xn @kp,d @1r6,4 4 0 1 8hsl6v 0 1 1lwz58 @8n,2 9 @1r3,m y @1p9,7 @1p3,2 89oqg7 @6,2 4 @id,2 @1p0,a @gv,d x @1s0,3 4 0 1 \
4sn9z7 0 1 bqq6xt 0 @145,l @3,6 5jywdx @3z,1 65btx @3y,1 111gen @3r,1 29l0cz @4,1 32git @41,1 8qn2h @a,1 udpt @uc,3 @c,1 ooy5qm i -psvy5cyx uhgu72ps r \
bpilypnh519 29obfw13iq68 19 aw206ygpqdrrtcnkft3lave6dw3crn53 4ch03g8s9maf9q7k9oxxfefb78mqf0gow j 1p3a36vgbxgnc7 27bam3aqzj945c s 7jbrw7tccathfn5gp \
5whuy4z1h54re3aio 1a -9j7flkpdx18m2192u0zwrnoak8yt08zsmk485 jdvmm0aro0smv1rgpnmch2mfsednjj0ur6pfk t fxqoa1i5wh9y83tm7qxus2wd 4rybnzk9v2w0qec83r8cfp11k 12 \
-3pj32uvrgpksrf04ko16o cu3scxawu4uc4bsa6org5 1b y2e09wywnp4cz4hxbamz8otolz5i2bc3kf1ufy45n5ddx 1tvuymwhdilic9ne5y0zgg1y79fp3k9oxjoei7h3hxnj1p 1k \
-4hihr5tr0j0cphgdfq22o @6,1 13 -klfalj37z0bxk4ogyz6hog4clsatqrlfb7lkw xxbb573bsibsnn6kc9dz0mx7tpudaeopwkzcp 1c \
hct51actn7vc5umy0nbrs7deh63epjnw14yurbuddavua0d48disnn7m2o ksq5753ydrpuc34855rfqzxmfl2ra69hf8lzciz0fonv2jnblk63mt5qr5 1l \
3q6mvk044b7vu8ye4flnvkw6wxt8ivim5b94w @6,1 23 -spxxsh3z6au6fjfhmnvjahfu3sth68widy4g0 0 1d \
1qfu86pyijp34v63s8htcnk9s4vo3jst69nfcbov0c4yr7zxho4namwkr6atoy74n9d 54nbf0thcdcp3gg2ycnq1bofkin4htkks8lkvtdqhsfngc00imj2zctxsun0issyrwz 1m \
-6idvceuizlnit3jikw1pnv1tb1hsjjl7rbcg53eg3k zz31wno23x1lmc8ic87qivblncqmlelqjysd8k1mh7 24 -c4p3di0074ks9g9sk0igxa9xh30orcvv9pmgax4ow0 0 1n \
cco2rxjvbsnf8ye1q0x5w456wmxepdofs3u9ve70k2v8x4tbrtimw5uodu0u3xnd23ajhqencci22rqy84yqmrvv0hpry4zqark \
z9bxogjj8osa6949xy7qb8br95et7at6cekbrquz1cozg5pfsjl8lt0azg08u299h9jxj2rkaup6m2alxn9jqwxmuvu2grco4g7 1w \
-lmi89z89omiit7tlwagrvyzlfxcp2fm4itjhd589xzl9pkg1899pqwrpjx9ik02375z07a5y339civnx6o25onndwhbwhbvl0cg 0 25 \
-4mrzc4ptezb9ea0nj8r8327vdanrgc27p2queqn91ok9wrtsdqzlmb6id3wbuolr6lfwjs9zdpre483lv379kho7m8n1gqo0 0 1x \
-1g398h3ul1v6okqimob4hs2oorcay9054q0s9xws7yz4gsfhmbvteekhtstjiuraaqtu00c0fbunutgcch7os2jklxqo2kkp6o29uoku9b1 \
1yabt3f2aud4hx4ffcyoemhnzns7wtbu4pdhmgxp61t1atbrygs5wc6xq1mdzg66z7satxb6hkznbh9a6bjhqn7cmtevphrmmcz798r8yrh 26 \
16s4rakca1nhn392tq6n7ebcrgs3e68rfa8u4dz59kwjrfzzqs1b6uq9opj0pz9mjghbif3wmco4kfvq2vddoiljdobbll4zufowqiqmm80 0 27 \
-cs2ijt023ncx9u3jnvuap3wi36svfsli7ifvf3q7sk03hng5so0t5a0v4hnoktr8ugp87qc4cfnesysuz7v8dnwu91vmv3kb8xpf1o5yz2e5dlhc0 \
nz1qayoaiiai18w3np5oniakmbaakh7pknp6h4qkzlehsg02003naql3itp74p4mxa27yvaf19pt0gyaroa9x2o450vgo85rd2mrfohudifv9va3d 3k0b7 2dqf4 1s8sealb255l bcdl7g5hlmv4 \
@18,1 18zdyxmhki80taqut59p1c @11,1 b77so24eizqswi13a907hfkbt80m8xp8ejvda8 @u,1 7sj5ggfnxu8ibo68wwru9irdro4t8pk658pknyj74e8 @q,1 \
6mw9ozxelafvkt7psfo6gr7pu5jqheqwcivqfkm1lfx5ybqr0c57p4b8chh54800simcx948oskxyuyv91x28no5eangow67124g @j,1 \
3pxw5abkxiixhbzwpykimswdy9srbw9qtv9qy87g09ao37xfda66zxx7k1radveroaepfrezkrz5b50eyypmi5beqykee77trizxdg4n1j3w1z4 @f,1 \
1ur13tuwt9lv4b2c7gokihpxskgwrsrcpwo42sv4qo7v1glhe3wrui3inne3z8czt3ndf99cqu8s3232l9et7e7fmeybobnov2mhjhueospdejgmlo12io \
dwmwmukwy6t0hukyqoq8t9lai0kq86j5w8p6x7hbb8iiyujpndhkg7r1677e8vnv1h2mnnzh9v348sw0ec9ig92mxck6fpz0ye0vqc2deeul2q1k6svwb3p3 \
10fendnv9ksklup4gq6aqjbditm3hj5w92bwuwxmq0u6a0kz5ul3bnzkun1hi7dhknwqaw6yulev8pey7c58l9bu8eg4p219qrptciank5wttu4hgx4n16ru3pszk @1pf,4 -21fu9l @ks,1 \
-d8c5nz @2r,1 -30zf2j 0 -trrcr @uc,5 -cpvnyl @a,1 -9cka5v 0 1pab9 bwo3k it5p9 @39,1 @9o,2 @1pr,4 @4,2 @9s,2 @9q,e gw4yrnk44w5xara8r @13e,3 @9q,2 @9g,4 \
@13g,4 @uc,4 kx m8 15 2s 34 2 1oavjt @9q,5 unel5 @9q,2 i3587 @8t,2 p9ft 0 7 @c,3 4rz1f @i,2 6bglj @c,2 zds1 0 1 34s89 0 1 7fng5 0 1 evavh @u9,2 kepih \
@9w,2 29mryx @x,2 p9ef @l,1 2 @2o0,e c @6z,c @1pr,c @2nf,3 1 1i4hwj 1 r @2ni,2 5h 0 1 7baqoh 0 1 982py3 0 1 21 0 @1n9,4 c 0 @228,4 @2yz,9 @3e7,11 @39,1 g \
@2lo,b @l,9 @6,4 @2o0,4 @1v0,3 @2o3,5 3 @9,2 l @f,2 3 @18e,2 5l @6,2 gjdg2b 0 1 9 7fx28 1 j @10,2 @i,3 @bt,4 @19,3 @10,3 0 @19,4 @2o6,6 @2o9,5 8 @3g1,6 \
@56,6 4 @46,5 9 0 1 2y 0 1 gjdgla 0 1 6p 0 1 v @4u,5 @1pu,6 @4r,c @4l,m @3,a d35vp @2q,1 -26tw6d 0 -wl1bn 0 4m2cl @35,1 2ev0v @31,1 6khip @a,1 -1nea3 \
@w3,3 @c,1 59fzv6 i -rlb5p8p 12zaho74 r 3ve1hncztv7 ei6dm5k80sg j 24yqko6n3 ikzxznzds s -bjt7y34wyzal 6wxukf0soz9j4 t cqdw6b7ph88dy7gvv5f \
ozqbfm1hkptrdbwxyog 12 -roem2jfhhnnzncw 2sqvwqwupiw4eftf 1k -108mdxd0u4mem9z4 0 13 -2xdia3ndw0qsekkxn6rk2d7ji9c3lkw 2ljzf3oqtwv6o2einx9fe4mhzdloazi3 1l \
3svufiq6u7kolzcdityw6q3x15u1e68 v6nt188xyye80su7z354pjhzsj83nu1 23 -14yntw0kjkctsd4p2sztv8c8l27m61og @6,1 1d -1dnnxeu17ll0dhfyzgra8os8p8bimkc3dkuh \
5a63ra3mjzshndro765nypvthdnkgzugyt3w 1m -3252g8jufszqryi5izqxs9fgfvem4za0su8 h45dm5d6u7ypi5qaq43yg0cdfzln4nzd7nr 24 -od0t84kz25iyrd6muinketomfur1u9iccg 0 \
1n -dj67u4stqrfwf0ygyfq8sj4yyn7k72by84t2l4hs 785679bcv7v1hxc84uzdvhfc380846ox6jtroenb3 1w -x3k81e0a45n41i4tfg248wjnt30cswd5eg1fi260 \
2epq2f3saemchz42pmbsmht412o2pe8b26lx84vrp 25 -2zwihgy8g39td5ogmvdzrdeiuvk4z2v6so3ah7jp8 @6,1 1x -1wgud2wio05w5tzihn8beex702vpefzz4gnxco47udrtgdf3ou7i \
1piz3pyn5er14irya4sp3fmdc3fu5shmp3iqf153tka0v39y4xw5 26 1xrvij7mfovth8vlcztk3iaitoybhlb90txn0by5sdhgj7k0whds 0 27 \
-42qdk3ccnb0dktngl0j5vmhjxrk2lgaog7a63nc42s6het6y8mj8tothr0g 6lgu5ej6cyymhurtar5ohd72mg1xgpecodvbl25gp49dhy6r71p2gfmtl5b 2mpzxl @1t,1 u3rzmhz \
4u24jduqo9hc @18,1 1bfeq8ryy4wooesjk @y,1 tawaxmwgx1wmn0m46v5fey4d9i0wlrsw 5pdsjdsea2nki1wrkpdbhc44hbv7pjzsejx 55o19ytrj3s0ekkziwi3q2zju67s772ugpds @n,1 \
2fd21sdywioz6rut28d6r97z1qrcyssx7v20ic1fcw @j,1 dq41p267iw57js9uub1qgylio2gspcutmb7k3g6vv1cb14ff956o0 @f,1 \
czgcbovknxj1r7l58zg6nibvfchkc0srvhgahfpy70lspqzibd3wy8pe2v2blkw 1cmqfkpt2mxec821s8y9qkaj0e4e1t455zv6b3g55zggam92u3u5e1uia2e1qkpwl \
36cjwrgrrykd1keeo6n1p71v5g48fv0xr8mu6cpphd7ndp1r55ygw28j4i6x2hryyxxkw @dk,4 -d55op9 @1pk,2 9awbs 25hb95 @1po,3 @nm,4 @1ha,2 2nwk1n @2v,1 5h6wt bwo3k \
e9dsbx @2ep,5 16dcld @2o6,5 1lw639 @7f,1 -fd04cf @8,1 -aiw8eb @1po,9 8j9ypy2kpcl4bcjb @w3,3 z0jun @16,3 @2o6,6 @w3,4 @a,2 v 1e 1p 2 ax7yzz @nd,4 4 @78,2 \
2 13d5jv @3dv,4 @w3,4 v1d5l @7t,2 9w3p7 @85,2 iac2f @6,2 1i8son 0 1 1jqfdf 0 1 5kn59 @o,1 7 7lfsb 0 4 9a8w5 0 1 2wgbr ilsnk @1h7,g @m1,3 @2bp,3 1zepih 0 \
1 3j1s49 0 1 2 @ms,2 @1gp,7 @mm,g @3,6 u @6,4 @nm,2 t @x,2 gjdgud @u,2 b @98,5 @19,n w @2xq,3 78jr17 0 1 alzu3 @2y5,2 5 @2y5,9 @2y2,g umw5lj @4e,1 4reux \
@4j,1 10ypz7 0 293rf5 @6,1 l37r 7fx28 ndsmd @4,1 -2tz1z @3bs,3 54tlvz 1ufh91u i -4zx8bijj 6u1bw6sg r 8fda1jqc8iv 10mctyu41mv4 19 \
i2csfomv0hparmr3tcydt5udmeiq7f62j anj225zdl3sks70htzz69op0wid151c8ao j omt46d89pp16f oy53gejt3czxs s woxko3wyor57xural ikev2o4lc6y7lcni8 1a \
-578i8potlb2bczm7ntlo90q92kohzsodzpmpgmp cyokxs80b7ps7xghx3jr6fu9sz4f1wx5y2v61a8 t 1q02d8zm4ru8wlr18kz5abwf lqhd5j0xowtul1jnl1hycze8 12 \
-1e4c2cjisc47ng749i4g0 4212v7vieq60aw75smrxn 1b 1azv94cml0hetvmkamm6f99lc2f8sqssox9on3ml5qc57yz 23vmm3nj5lm4w7nfs7ka00020iv3gu7pzwg9nzt4q00rdv4 1k \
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
1aztegb83qo2fpnuiu2v1xjcpyjvjno8a7wx1vx7drvl6rhjdigyv3fntbrz7b33h6xzmblfxuntsjdb0i6q0ha0xb2fbs8ou8aecuwm7pnq9j3oun x7qmix @25,1 b85w5ky43b8z \
1p19dy26qq3uo @18,1 hoq92hec0puhyday9asjk @11,1 19vdcbisreyturuf67iw36ti6vs8nxm81c3y8 @u,1 9it3fwfoc4wlg60n5lgeg11fgh69ohiiitdn2jojk @q,1 \
hn09qjrtf08aylcmt07i5mvlymp3hfo2c42dkc9zkmfcm0kfzmsh4pnwqfd1j2hbk6144kyzdposnmanae3cdo1296wmnoaq5lvk @j,1 \
3d42vpfzxufta3bwvu6blyqb4hlkh30jbto2a2bdyk2ihfvjydwpjz6arh1d76558hcvpgj2jvlc7hxzagbc0f4qx28dzbg9bl2yffhbas3mp6o @f,1 \
3qcntlry1ziqvnewo55yfp77xly1mqq12qhvxi6m09mors05d3tp9qp7vmyi0pvtri7z4qxbsbs59cx5qbseqqzia7l9t9icohjeqau2k3r904n82sqi2o \
rxvr6almpwjod3fd9et39ivu0v1ykkjik4635cniyz971okgxr0vg7vncu01qquotz3dn5wq5p580kfgov94zu0khddj2bj55pgkk0nazlb489um99y7l8h \
21g6b8nk47eevrvuwp8aysyiui15nhxufkrguyfu7fakdfnqqfyul27dhdm4t2bfkw3673sbzauylzhhijrz5byhvbb4kqcyaxaiokbrg80m7cnab9r5b84ndbsw @9z,6 -2nwk1n @9n,1 -s1o15 \
@4,2 @2oo,5 @1r9,4 4ocm9z @c,1 11wzcb @3h,1 @2oo,a 60h8jh @e,1 @9z,1 0 @9z,2 @nv,8 gvqr8x294f95tti55 @nv,3 qidprx @3nl,9 1n 2s @2dw,4 v 1e 1i 2 jmb1fz \
@nv,5 4lig7 @1r9,2 ztjp1 0 @9z,7 365kx @9w,2 1tc63f @l,2 4gx9h @i1,2 1fty3 @2dj,2 116r77 @9,2 1uxu7 tro8w 7 1m7qih @162,2 lgv3r @f,2 2du3hv @2oo,f @1pc,5 \
89oqgh 0 1 2 @1es,6 @8e,a 12 @6,4 @1ze,5 e51yd7 @l,2 175r9v @9,2 @1ep,3 @1s6,e @3,6 @x9,4 2 0 @jj,4 gjdgvy 0 1 w 0 @3o0,4 @2yt,k 4kl571 @3e,1 4v5qb @63,1 \
u91d3 @4,1 2bgn6j @3h,1 ru2ud 0 9m5dj @8,1 -ged evu4g o 9 u91d3 ac40lk i -4a8csck5 53rben7k r 5s1efz612v9 rcnasdvfp4w 19 \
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
2vmkfi2ddwgurph29os671uja4kf75cuazuaiyos3di8dy59400uetlx95g5c43l9et8p4b00rq9q5tdkmwsjuver68kbsk3234t8l1fujfx29nmb 1aii2p @p3,1 d0hoo25macz 2dh0t7pcqk1s \
@18,1 ahw5f17g0w5xfxcp5b0g @11,1 283qrvffbei8hkgz1z4wk99q9juoikgciqoe8 1xy1ncc2sn0acq2vzcpystqguijzuchluikeg9q5r \
mrwgt234vhjoj2j83v7gr1xr54dkvo9ltdf9xfkhs @q,1 7frkinhoiezesqs0e2954d43bnxod5pv4n3vzxd0uqa66g5d66he8djd4ra3kwmfz569h8lf1xcmu6hzaw4ful32rkmum9oxgl4w0 \
pv70zn3gg1msbk6uek29snpgqejk9xaxu7h56yb4rx70b3g7npjuowlpoaz47pif5g3676ke0wnu5hrzc4tij9r3qicx523rwapavhl39f \
18yz1u153clhjh0qijuwe77pahbe16wcao56ez4xc69pcodjtz5e459wshg7c3jf1sbi9ztknvgyeqshpha2snvtaxcd0342pdtbj7mlczgal0g @f,1 \
86s6da4fnrpoac9smne3lxq7kidz5l58b0r0ofhbimk8p8s5u4zvenk6pelb0lrsadmepeta19moy7cvg1f99vjtnqzit3x61lef1uv772jg5hnj29gqo \
49izktys7a0bkptsclzblwlm9y3ah85d2rw24sryjp2nieknahay96l26na1l1ibjoh4keo1fhnye44cjcbaq0qovktochagjwxlf2sczvqfpt1bfvt8f3r9 \
axnjuq6mouujtewm9al8kg9vx2kdv0ilyg5hpzcezlzlix8r005oe0nr4jrcp5ljdgjf83w1hydl5qcbolsy94m1fe57dl75egm2zulddf7nnsbpwjjypdjotekg @1rl,4 @x9,4 -4yggh5 @x9,3 \
@xl,4 @x9,4 10wm1 bwo3k ifpr1 @c,1 @2n0,a @9e,e j6ch9wfqly6kmq2l5 @9e,5 @2n0,6 fv @x3,3 e9 b4 97 0 b p 19 2 9t3ah @2y2,5 9m5p5 @2n0,2 26bo7h @8t,2 5xfjl \
@x9,5 e1m1 tro8w 1 uh0t @s6,2 2ukd3 @f,2 9tlq9 0 1 nr0nd 0 1 49wj 2z60w b 27qvt9 @c,2 27qvzh 0 2 5xfgt 0 @x9,c l @16w,3 @36d,6 cvezpw @9,2 3nyh79 0 @rx,4 \
@7h,8 13 @so,6 @sl,6 k 0 1 gjdgwg @8e,5 @15q,b k @1t9,3 @c,3 5ighn5 @1s6,2 @1sf,3 @i,5 2089vr @2q,1 -240fml 0 -5yf39 @3u,1 u5g5d @6,1 1fyst @me,1 91dil \
@4,1 -1b8hf @4,1 k 9 -ntod 47z5p i -eu9o9g1 ngbbmw0 r ggex9js0yed 1ajlyvnbs8ao j 69q1wef 1u75bg4g s -k5y1lc96r7 9ups4yj4g74 t eczwqvursbcpn6q7imx \
j97uzr353hrxyf3jzls 12 -97surosfzbj340 t3wmxi9nqf536p 1k -8nazlnk0ass1s0 0 13 iv61acfxsad2g7o08q376p86yyt3b40 rtvelbnhv00cys9x7x7lz5eu3gna4qjd 1l \
32b691vp71q91c29sr1u3bjku5n6q8lc 0 23 -b6og4j1kc5lwsagygroc6mzyetm4tlvk 0 1d -6159fie9y8onme5x8t28xh2g7zzhd49suuln8 kmav5w84qizh8bom380yvcbvt3km6mhnwerqn \
1m -3gmw9ylul7x6mhp7byx6ozwluqdp2xqcadq80 0 24 jblz2pife6bjrxw70cwa544fv2zaf397p4w0 0 1n -1cmhg83fxeyxxfh7zr3e75o51hdg3xwo7ev9imm80 \
qrybcddwvo0axf5od0uza4acnnxr98ptcuk1k0olz 1w -5mj4l6enkxt3b01qhh6p13dm2kjy7eoknk4f05sl9r evj2avfq9lc62kf5j8h7lmdr15ar54ucb4z4v4do7g 25 \
-5yzinrwcuh1lgt93ff7t87k075zav9fmsllxchspxh 0 1x -2qqjw7x5r7y22kj5xb8srbjsbmii5qa4bnz5ayy69yh3jmzync5 2jeprritkz0h6q3de30iupe3vnvbvl7habvyojivb8mxq44gqep \
26 2zrlrlqgerdy63tha0d7yo7y70cbuxpe057dwjs8sjsubovq2v4 0 27 -3dkhof14l18ta4b01wgy99wbr8q9q0313eb4dtuarsgnircr2yzn4yg5tl3 \
551r53zd7z32qdis224adqyt4r4fp0tw7jyzsl6h52rft5o8cq7yqtter4b 11zsf9 @5n,1 2z8p6b hgcqkv8x34 @18,1 ak51bs7s0kgkjk0 @14,1 50m5oyo9uafq0ruxtaudj54d53i0nlzwg \
@x,1 cs94xwostriwdqvzu6bmgtvpuhzkgu942vb5z4 @q,1 h1td7ne8eqss92wi7kgqip1bptibgdmrop21k3awsg 7m85bakgqx1fk6a4691kk46bmzlzmrmfuznw1mklxpwt6cde783 \
14oqdtnnpeamkxxnmj1f06m3dnfgxtv3c48kjecls8zu9jq9jcb28 @f,1 aptmbs3cls9n65w9melt1wj49uf5a0jz98j1m8ynb3bwxwdiaasb33w9lpoeq68 \
3hes6z43kiqiw72l26pd1stp5b3hwlmdo78zrvth21u4asiaqpup3u5aj5gfchm0mn 7t6krcoe72sltd7ws85wthyr2m7y6l4jx09sju6b9h41yz07xsevchjiisgmwig3gucg00 @hd,4 -cq2p5n \
@2f,1 267t69 @b4,1 1nfx11 0 @4,1 @27s,3 0 1 -mfagd @66,1 7bzj29 @8,1 1u04e5 @12,1 2wao73 @28y,3 6zkp dpts sexr @31,1 @1zu,2 2cjd 0 9a3uer @g,1 -1mqxk1 \
@8,1 -bncbwd @4,1 -4ai79u0w9 b7qqfsvih ad0cdd51s 0 yanqxw8ilmahq7 1adahect2w3o8zk 2uvz8topjsuvh6l 6fugezs1egid8xs 41orymszmex970j 2kqkyspm5s7chz4 \
v7gc7v6kn0i3kh @7,1 sxdknr @16,3 97 0 @8b,4 e p @a,4 1n 2s 18 2 vld16l @hp,5 d @ro,2 1piwkx @8k,4 @hp,4 l5drx @s6,2 1rrjj @8e,2 e0xfr @o,2 2fl55 @6,2 \
flj2t @hg,2 1qe3ft @9,1 7 1geik3 0 4 1fta6x @l,2 kp8up @291,2 @8b,b 6 @fv,6 6 0 1 5dw4t9 0 1 b5hc3o @7h,g @3,6 @3fo,7 z 0 1 gjdgwc @98,d @3,3 10 36v76d \
@i4,2 a5n2kv @2hi,7 p3k759 @2k,1 -a9zgj @2v,1 1x6xml @4,1 ykxi9 0 hgwnb @6,1 8xqfr 0 -1i2av @3q,1 o 9 n2b7j howzk4 i -fxnjn57b lube4dts r cxcp09sm3hl \
215cvtmg5pts 19",
  "33imjz7iare7q7xk1k57v01u1pn0yf 4rl1f13rheu0viktzgv3u4abcx48lq8 j 1flwjy4kk22lff 10c5itkmyvt6ps s 949lewzcqp2nbqkqv 3doz96kg8rsnfrips 1a \
-42dl78r2q2m275ifzf4s7t3u4jogjhljr0jf 7xgezenun816zu4ai670llp3sus0ox4s2ku8 t 71pp65h2bbofw8qup7qy0lu 17rsyydnpsiyzmdkiig2f3q5 12 -2f2u4zhqifbuhp44sgyrk \
3mpbsscun75senblnyjg5 1b ipcigig8dnnx6qosmj1nc8052hpcf6v8cta4mzd8x8r sirhe4ekg787kkdopxbsvnh2643c5a9bwirbq8r5z54 1k -1857l24lr0dsajdx9smww @6,1 13 \
-168eo2sgx4ibq1m9fa1yjni62cnuzxlo34glc 4zlil9z4ta354hv6ca7k35pgmju2gsrjg5rmz 1c da1gpr49usuiuoyveotkwgyrfnffevpo4ciech98mcbdg27pdvs96eo \
l2aysqq4rlwu7zyin8l4itwaeuiluwb6n287c96lhime9wih97lvapn 1l 9tzo410pp9ewbe7dclktfbk07qmp1uw4xiio @6,1 23 -3k9x44ji4038sj20yiv66p299tvc7w3mslkow 0 1d \
55v4y2vc43i31qn8mrfh9l0wd8chk16us60afycew124e70fwoo5425t47a47uaf q0r13rnzt7qxk49z5e0mun6iqcy478ab1mynvz2ya036jx7poi8ongj363p1k3s4 1m \
-b3s97vhxuk1kjt9qphppqbeif815v1q39nkfl569s 1bp4qk5h7l03flt391ud107y601ttixbakymvqm5et 24 -8q8pesrrtyv0r63vqz7shverehsusvp3mzdmgaxhc 0 1n \
7hrvs1qnqdjd7wwc0xptxh0w1jl3c8nq4487349qyvr9obh4xeif11mi9lul6w0aqerwqcosbqhhqv8gdgnjptv0ep7zeo \
pzxx92228tjzbmn8og4u87m30zfjknp54o2ovcv8ml327djpyq5rdfi6oweo5zin6hyvfznhvrpbakq8jemyq7knjgvpmv 1w \
-f5rjgjod6rcirqz8oim6ws2p05cv9n4brhtjugimfgdml8io9q66arby4ty7yy2kawvw2b8qeuxamrv5knkavw7kmd6n7k 0 25 \
-6ax2bh9uye7sikx4028a963cgm5v4i3e000b7ugm6dsw4wubfxm2pkpm12p3839rn7e26w125mbqq4c7v1q7990jk00 0 1x \
-3lddyu6bzlfv7vu96j9smuw5dbm53yww8hqr2vtmo5h7ljqpswlgcuqohegjp7v3ka7mgfw9fduuy3w60s49if7vr1daodx0cwzsml \
4budqrp3n51dyiqrchfnr07jwy07ffpg2d6hn6pfmvxmfie7kvv3p9723fezwnymrnz5p4n5f05y4ckhlucl2203acf44nnafvm254 26 \
2y1xv8sslgnqoj86qvaexkf5cmwq3ys1xy69sfe3wftwy3qaik0zvg7cq21nto2zrwk6xv07ygx5ubocbhrobbwuuy3bvs5ponwg0 \
3w9cdaizofc1rgva7mw3di6sq1szhhqi24nua2fovec9dyjzme9zqbvjvvvhwzyrowdn4m6foay5ibb8n9bbr1svrb6eila5sounj 27 \
-768x8fmcqfdpxbvuknpvmf0u74qwecuvvp9n6t520uh26wesu6so3c7qqrryhn40maieb49i078v0ybd6smkrjksu88xv4nh5olbawwext6o0 \
cc77dywpf0rifkvm1y5jipd8s3ddpxcky7x5inozi8dw1fv4wx5up9o7ls0scob1cmksw74xtfl1jxw1mvhelq53czovfs2in19j8qx9p9k8p d9oqo3 @27,1 tflr4iilrxd 84lfjahsmvb4 @18,1 \
klx7t5880hxl6osrrw9og @11,1 sifbawydbwc0rn4my94cjidqtirpp1wxrlybk @u,1 890s5jmg9hxtznovwsy41o85pdex3rggukubwzo0e8 @q,1 \
55hpadfhnbf1e83j2renlt2iiz15l1af9j4ae5kzdac4p3i0n4msfyjt09bkfr4nnnb9y61l1643j30x8q36fskdfw2cpvk @g,1 \
4xrrkkqdo3ecar7o8xitwuz9di4pkd5palx184m9nvn4rynpbin16qla6q83euyvjgmza6mybmej8pmf9etedjcozx3bgad2gyw7vaksg @f,1 \
ww11t7sis1n6h7soz3jtog2e94fbaxu11d4d3hji2qpb8pqefh1suf26v7x7cf9i0h3d3lf6eea1il54w88upequ15g8plf6zaled9l6fb092w6ps \
cbyt3yzdo06qygba82po2bq9llektdmks2icllr0raiim4eumcn0xl3tfy10v8izaemzs387dlthi57o042g1vzq3cs2583vbazat3bm3e1i0p710wuj \
v8xw5qeg7a6yzy3j6qe7mug4xb173ukqe89ooiyg5jthdbc8cart0wuz7nf6bulvujjet10ah2a9e2k04uhqcu508i0lgmfwskteicjyvc4we4g8p9k6ornk @8k,6 -7bzj29 0 smm9b @31,1 \
-3nzrj5 @8k,7 -267t69 @a,1 paqi5 @35,1 2vhk1h @4,1 @8k,4 0 @2hi,3 @8k,2 4w151f @8k,5 @421,8 jl28o3g8py1o9d5 gzoug7115z9hv5s @421,2 pj3y7t @8k,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0124Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0124Rows : Rows :=
  SourceModel.build half0124Geometry HalfCapacityData.lines
def half0124 : Input :=
  mkInput 41 1 .bound
    (3094227465050434730436086271665170179954052252298735106271416385566098117 / 21774992093055934878524429756559753147816266198500000000000000000000000000)
    half0124Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0125Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0125Rows : Rows :=
  SourceModel.build half0125Geometry HalfCapacityData.lines
def half0125 : Input :=
  mkInput 41 2 .bound
    (102622297554028824909943253328536347265374137021481964954784801 / 680468502227529462726358967166133318703125000000000000000000000)
    half0125Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0126Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0126Rows : Rows :=
  SourceModel.build half0126Geometry HalfCapacityData.lines
def half0126 : Input :=
  mkInput 42 0 .bound
    (2313766622363073345968000158578346486907703 / 10204081581632653000000000000000000000000000)
    half0126Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0127Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0127Rows : Rows :=
  SourceModel.build half0127Geometry HalfCapacityData.lines
def half0127 : Input :=
  mkInput 42 1 .bound
    (292576768305839080329626722094672377653733090599000784457248291639025318096657 /
      2270925025878495096969433649454457169396236524778005000000000000000000000000000)
    half0127Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0128Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0128Rows : Rows :=
  SourceModel.build half0128Geometry HalfCapacityData.lines
def half0128 : Input :=
  mkInput 42 2 .bound
    (157996100485316167284036407815484433146032068212728408626919020617814063121868765610841 /
      1135462509532860009666974179273078110516432508294647712832992500000000000000000000000000)
    half0128Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0129Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0129Rows : Rows :=
  SourceModel.build half0129Geometry HalfCapacityData.lines
def half0129 : Input :=
  mkInput 43 0 .bound
    (70517625853003635157845935636571978747362337905683 / 290697673546511626744186050000000000000000000000000)
    half0129Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0130Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0130Rows : Rows :=
  SourceModel.build half0130Geometry HalfCapacityData.lines
def half0130 : Input :=
  mkInput 43 1 .bound
    (33912475063184498557849110289730107669799880981496609432479975153459735907901 /
      377991514097926380090608391819300823054170960493100625000000000000000000000000)
    half0130Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0131Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0131Rows : Rows :=
  SourceModel.build half0131Geometry HalfCapacityData.lines
def half0131 : Input :=
  mkInput 43 2 .bound
    (94376398523308855241676759740897694511464212543684332770100144619941 / 755983031975767920060056383938883565802759750000000000000000000000000)
    half0131Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0132Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0132Rows : Rows :=
  SourceModel.build half0132Geometry HalfCapacityData.lines
def half0132 : Input :=
  mkInput 44 0 .bound
    (20123901033076329981433620726189744037731647 / 83333332916666667000000000000000000000000000)
    half0132Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0133Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0133Rows : Rows :=
  SourceModel.build half0133Geometry HalfCapacityData.lines
def half0133 : Input :=
  mkInput 44 1 .bound
    (27278356257602056300445515295778754685278237586323665028100709556105963330106731064327 /
      251994342227962234596503754425389359610379542923172469342532500000000000000000000000000)
    half0133Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0134Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0134Rows : Rows :=
  SourceModel.build half0134Geometry HalfCapacityData.lines
def half0134 : Input :=
  mkInput 44 2 .bound
    (179288525906604212294224026864381578687452460777780463592011805788649300178198589325039 /
      1511966051855807351187317006189902590385073965322350974082792500000000000000000000000000)
    half0134Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0135Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0135Rows : Rows :=
  SourceModel.build half0135Geometry HalfCapacityData.lines
def half0135 : Input :=
  mkInput 45 0 .bound
    (4561125101201024943204269361476399318339893 / 19230769192307692250000000000000000000000000)
    half0135Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0136Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0136Rows : Rows :=
  SourceModel.build half0136Geometry HalfCapacityData.lines
def half0136 : Input :=
  mkInput 45 1 .bound
    (6280258812868310958975972661854485161300849557660353328051443260860741718709 /
      53998787674276409157532061684181804440675596798817250000000000000000000000000)
    half0136Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0137Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0137Rows : Rows :=
  SourceModel.build half0137Geometry HalfCapacityData.lines
def half0137 : Input :=
  mkInput 45 2 .bound
    (651621825971640608172213607520101561101945708231051226431205073451417843976163 /
      5039886864718792160885017491724762759907393683944805000000000000000000000000000)
    half0137Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0138Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0138Rows : Rows :=
  SourceModel.build half0138Geometry HalfCapacityData.lines
def half0138 : Input :=
  mkInput 46 0 .bound
    (7330987458182045976149423061504310872123573246466097 / 33333333033333334099999999500000000000000000000000000)
    half0138Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0139Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0139Rows : Rows :=
  SourceModel.build half0139Geometry HalfCapacityData.lines
def half0139 : Input :=
  mkInput 46 1 .bound
    (17621216041482422074535055119935123470613460864628569850939926743471871 / 141764270730344886211716899220978635424706609414062500000000000000000000)
    half0139Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0124, half0124Geometry⟩,
  ⟨half0125, half0125Geometry⟩,
  ⟨half0126, half0126Geometry⟩,
  ⟨half0127, half0127Geometry⟩,
  ⟨half0128, half0128Geometry⟩,
  ⟨half0129, half0129Geometry⟩,
  ⟨half0130, half0130Geometry⟩,
  ⟨half0131, half0131Geometry⟩,
  ⟨half0132, half0132Geometry⟩,
  ⟨half0133, half0133Geometry⟩,
  ⟨half0134, half0134Geometry⟩,
  ⟨half0135, half0135Geometry⟩,
  ⟨half0136, half0136Geometry⟩,
  ⟨half0137, half0137Geometry⟩,
  ⟨half0138, half0138Geometry⟩,
  ⟨half0139, half0139Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0124_accepted : GramData.Row.Accepts ⟨half0124, half0124Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0124_check : half0124.check = true := half0124_accepted.1
theorem half0124_source_check : SourceModel.check half0124Geometry HalfCapacityData.lines half0124Rows = true := half0124_accepted.2.1
theorem half0124_box_check : SourceModel.checkBox half0124Geometry half0124 = true := half0124_accepted.2.2.1
theorem half0124_geometry_check : SourceModel.checkGeometry half0124Geometry = true := half0124_accepted.2.2.2.1
theorem half0124_role_check : RoleBinding.checkInput PartitionData.boxes half0124 = true := half0124_accepted.2.2.2.2
theorem half0124_source_rows : half0124Rows = SourceModel.build half0124Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0124_source_check

private theorem half0125_accepted : GramData.Row.Accepts ⟨half0125, half0125Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0125_check : half0125.check = true := half0125_accepted.1
theorem half0125_source_check : SourceModel.check half0125Geometry HalfCapacityData.lines half0125Rows = true := half0125_accepted.2.1
theorem half0125_box_check : SourceModel.checkBox half0125Geometry half0125 = true := half0125_accepted.2.2.1
theorem half0125_geometry_check : SourceModel.checkGeometry half0125Geometry = true := half0125_accepted.2.2.2.1
theorem half0125_role_check : RoleBinding.checkInput PartitionData.boxes half0125 = true := half0125_accepted.2.2.2.2
theorem half0125_source_rows : half0125Rows = SourceModel.build half0125Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0125_source_check

private theorem half0126_accepted : GramData.Row.Accepts ⟨half0126, half0126Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0126_check : half0126.check = true := half0126_accepted.1
theorem half0126_source_check : SourceModel.check half0126Geometry HalfCapacityData.lines half0126Rows = true := half0126_accepted.2.1
theorem half0126_box_check : SourceModel.checkBox half0126Geometry half0126 = true := half0126_accepted.2.2.1
theorem half0126_geometry_check : SourceModel.checkGeometry half0126Geometry = true := half0126_accepted.2.2.2.1
theorem half0126_role_check : RoleBinding.checkInput PartitionData.boxes half0126 = true := half0126_accepted.2.2.2.2
theorem half0126_source_rows : half0126Rows = SourceModel.build half0126Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0126_source_check

private theorem half0127_accepted : GramData.Row.Accepts ⟨half0127, half0127Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0127_check : half0127.check = true := half0127_accepted.1
theorem half0127_source_check : SourceModel.check half0127Geometry HalfCapacityData.lines half0127Rows = true := half0127_accepted.2.1
theorem half0127_box_check : SourceModel.checkBox half0127Geometry half0127 = true := half0127_accepted.2.2.1
theorem half0127_geometry_check : SourceModel.checkGeometry half0127Geometry = true := half0127_accepted.2.2.2.1
theorem half0127_role_check : RoleBinding.checkInput PartitionData.boxes half0127 = true := half0127_accepted.2.2.2.2
theorem half0127_source_rows : half0127Rows = SourceModel.build half0127Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0127_source_check

private theorem half0128_accepted : GramData.Row.Accepts ⟨half0128, half0128Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0128_check : half0128.check = true := half0128_accepted.1
theorem half0128_source_check : SourceModel.check half0128Geometry HalfCapacityData.lines half0128Rows = true := half0128_accepted.2.1
theorem half0128_box_check : SourceModel.checkBox half0128Geometry half0128 = true := half0128_accepted.2.2.1
theorem half0128_geometry_check : SourceModel.checkGeometry half0128Geometry = true := half0128_accepted.2.2.2.1
theorem half0128_role_check : RoleBinding.checkInput PartitionData.boxes half0128 = true := half0128_accepted.2.2.2.2
theorem half0128_source_rows : half0128Rows = SourceModel.build half0128Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0128_source_check

private theorem half0129_accepted : GramData.Row.Accepts ⟨half0129, half0129Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0129_check : half0129.check = true := half0129_accepted.1
theorem half0129_source_check : SourceModel.check half0129Geometry HalfCapacityData.lines half0129Rows = true := half0129_accepted.2.1
theorem half0129_box_check : SourceModel.checkBox half0129Geometry half0129 = true := half0129_accepted.2.2.1
theorem half0129_geometry_check : SourceModel.checkGeometry half0129Geometry = true := half0129_accepted.2.2.2.1
theorem half0129_role_check : RoleBinding.checkInput PartitionData.boxes half0129 = true := half0129_accepted.2.2.2.2
theorem half0129_source_rows : half0129Rows = SourceModel.build half0129Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0129_source_check

private theorem half0130_accepted : GramData.Row.Accepts ⟨half0130, half0130Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0130_check : half0130.check = true := half0130_accepted.1
theorem half0130_source_check : SourceModel.check half0130Geometry HalfCapacityData.lines half0130Rows = true := half0130_accepted.2.1
theorem half0130_box_check : SourceModel.checkBox half0130Geometry half0130 = true := half0130_accepted.2.2.1
theorem half0130_geometry_check : SourceModel.checkGeometry half0130Geometry = true := half0130_accepted.2.2.2.1
theorem half0130_role_check : RoleBinding.checkInput PartitionData.boxes half0130 = true := half0130_accepted.2.2.2.2
theorem half0130_source_rows : half0130Rows = SourceModel.build half0130Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0130_source_check

private theorem half0131_accepted : GramData.Row.Accepts ⟨half0131, half0131Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0131_check : half0131.check = true := half0131_accepted.1
theorem half0131_source_check : SourceModel.check half0131Geometry HalfCapacityData.lines half0131Rows = true := half0131_accepted.2.1
theorem half0131_box_check : SourceModel.checkBox half0131Geometry half0131 = true := half0131_accepted.2.2.1
theorem half0131_geometry_check : SourceModel.checkGeometry half0131Geometry = true := half0131_accepted.2.2.2.1
theorem half0131_role_check : RoleBinding.checkInput PartitionData.boxes half0131 = true := half0131_accepted.2.2.2.2
theorem half0131_source_rows : half0131Rows = SourceModel.build half0131Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0131_source_check

private theorem half0132_accepted : GramData.Row.Accepts ⟨half0132, half0132Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0132_check : half0132.check = true := half0132_accepted.1
theorem half0132_source_check : SourceModel.check half0132Geometry HalfCapacityData.lines half0132Rows = true := half0132_accepted.2.1
theorem half0132_box_check : SourceModel.checkBox half0132Geometry half0132 = true := half0132_accepted.2.2.1
theorem half0132_geometry_check : SourceModel.checkGeometry half0132Geometry = true := half0132_accepted.2.2.2.1
theorem half0132_role_check : RoleBinding.checkInput PartitionData.boxes half0132 = true := half0132_accepted.2.2.2.2
theorem half0132_source_rows : half0132Rows = SourceModel.build half0132Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0132_source_check

private theorem half0133_accepted : GramData.Row.Accepts ⟨half0133, half0133Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0133_check : half0133.check = true := half0133_accepted.1
theorem half0133_source_check : SourceModel.check half0133Geometry HalfCapacityData.lines half0133Rows = true := half0133_accepted.2.1
theorem half0133_box_check : SourceModel.checkBox half0133Geometry half0133 = true := half0133_accepted.2.2.1
theorem half0133_geometry_check : SourceModel.checkGeometry half0133Geometry = true := half0133_accepted.2.2.2.1
theorem half0133_role_check : RoleBinding.checkInput PartitionData.boxes half0133 = true := half0133_accepted.2.2.2.2
theorem half0133_source_rows : half0133Rows = SourceModel.build half0133Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0133_source_check

private theorem half0134_accepted : GramData.Row.Accepts ⟨half0134, half0134Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0134_check : half0134.check = true := half0134_accepted.1
theorem half0134_source_check : SourceModel.check half0134Geometry HalfCapacityData.lines half0134Rows = true := half0134_accepted.2.1
theorem half0134_box_check : SourceModel.checkBox half0134Geometry half0134 = true := half0134_accepted.2.2.1
theorem half0134_geometry_check : SourceModel.checkGeometry half0134Geometry = true := half0134_accepted.2.2.2.1
theorem half0134_role_check : RoleBinding.checkInput PartitionData.boxes half0134 = true := half0134_accepted.2.2.2.2
theorem half0134_source_rows : half0134Rows = SourceModel.build half0134Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0134_source_check

private theorem half0135_accepted : GramData.Row.Accepts ⟨half0135, half0135Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0135_check : half0135.check = true := half0135_accepted.1
theorem half0135_source_check : SourceModel.check half0135Geometry HalfCapacityData.lines half0135Rows = true := half0135_accepted.2.1
theorem half0135_box_check : SourceModel.checkBox half0135Geometry half0135 = true := half0135_accepted.2.2.1
theorem half0135_geometry_check : SourceModel.checkGeometry half0135Geometry = true := half0135_accepted.2.2.2.1
theorem half0135_role_check : RoleBinding.checkInput PartitionData.boxes half0135 = true := half0135_accepted.2.2.2.2
theorem half0135_source_rows : half0135Rows = SourceModel.build half0135Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0135_source_check

private theorem half0136_accepted : GramData.Row.Accepts ⟨half0136, half0136Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0136_check : half0136.check = true := half0136_accepted.1
theorem half0136_source_check : SourceModel.check half0136Geometry HalfCapacityData.lines half0136Rows = true := half0136_accepted.2.1
theorem half0136_box_check : SourceModel.checkBox half0136Geometry half0136 = true := half0136_accepted.2.2.1
theorem half0136_geometry_check : SourceModel.checkGeometry half0136Geometry = true := half0136_accepted.2.2.2.1
theorem half0136_role_check : RoleBinding.checkInput PartitionData.boxes half0136 = true := half0136_accepted.2.2.2.2
theorem half0136_source_rows : half0136Rows = SourceModel.build half0136Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0136_source_check

private theorem half0137_accepted : GramData.Row.Accepts ⟨half0137, half0137Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0137_check : half0137.check = true := half0137_accepted.1
theorem half0137_source_check : SourceModel.check half0137Geometry HalfCapacityData.lines half0137Rows = true := half0137_accepted.2.1
theorem half0137_box_check : SourceModel.checkBox half0137Geometry half0137 = true := half0137_accepted.2.2.1
theorem half0137_geometry_check : SourceModel.checkGeometry half0137Geometry = true := half0137_accepted.2.2.2.1
theorem half0137_role_check : RoleBinding.checkInput PartitionData.boxes half0137 = true := half0137_accepted.2.2.2.2
theorem half0137_source_rows : half0137Rows = SourceModel.build half0137Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0137_source_check

private theorem half0138_accepted : GramData.Row.Accepts ⟨half0138, half0138Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0138_check : half0138.check = true := half0138_accepted.1
theorem half0138_source_check : SourceModel.check half0138Geometry HalfCapacityData.lines half0138Rows = true := half0138_accepted.2.1
theorem half0138_box_check : SourceModel.checkBox half0138Geometry half0138 = true := half0138_accepted.2.2.1
theorem half0138_geometry_check : SourceModel.checkGeometry half0138Geometry = true := half0138_accepted.2.2.2.1
theorem half0138_role_check : RoleBinding.checkInput PartitionData.boxes half0138 = true := half0138_accepted.2.2.2.2
theorem half0138_source_rows : half0138Rows = SourceModel.build half0138Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0138_source_check

private theorem half0139_accepted : GramData.Row.Accepts ⟨half0139, half0139Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0139_check : half0139.check = true := half0139_accepted.1
theorem half0139_source_check : SourceModel.check half0139Geometry HalfCapacityData.lines half0139Rows = true := half0139_accepted.2.1
theorem half0139_box_check : SourceModel.checkBox half0139Geometry half0139 = true := half0139_accepted.2.2.1
theorem half0139_geometry_check : SourceModel.checkGeometry half0139Geometry = true := half0139_accepted.2.2.2.1
theorem half0139_role_check : RoleBinding.checkInput PartitionData.boxes half0139 = true := half0139_accepted.2.2.2.2
theorem half0139_source_rows : half0139Rows = SourceModel.build half0139Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0139_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0124_check, half0125_check, half0126_check, half0127_check, half0128_check, half0129_check, half0130_check, half0131_check, half0132_check,
    half0133_check, half0134_check, half0135_check, half0136_check, half0137_check, half0138_check, half0139_check]

end DiskCovering.N19.Hexagon.GramData.Block007
