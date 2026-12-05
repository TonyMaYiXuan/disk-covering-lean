module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block031
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6642, String.intercalate " " [
  "g 97 b4 kx m8 1h 2s 7v 8w 18d 18g 31 5k 1y 2 eea9rt 89oqgw 1 1 5yc1s 3 1 gjdgxs 1 1 0 2 2yf54b 3b2ozk @c,3 6 1z6m9 1njchs @6,3 4 4o969 @o,2 1aundv \
@l,2 2juar 44ud8g 1 2gizx @f,2 t5yjb @9,2 t5z1x 0 7 4906t @i,1 4 ipymt @x,2 2ll2x3 @c,1 4 @u,2 1 1 0 @3,6 4 1 gjdgxo 1 1 89oqgu 1 7 @6,2 52fsl5 0 1 \
bgxobn 0 1 b @l,3 44ud8f @i,4 @o,4 @10,7 @3,3 10 1 gjdgxp @c,7 3 0 1 6 0 1 i 0 1 tj 0 1 gjdg1w 0 1 p 0 1 9 0 1 5 @o,5 2 @3,5 @1i,b @3,6 o @1l,9 d 0 1 \
gjdgu4 0 1 2c @2u,5 @1f,9 @1c,h 85vt5d @4z,1 -cyydp @4m,1 2dw0uh @4r,1 v0e9n 0 6dvn5 0 3a033 0 -619ov @4t,1 q 9 @c,1 z951rh i -ufcvhijf 17iu8eczk r \
1a27eel5cglt 38luo0qvs0sg 10 6em0ph0car 0 19 1o9y1qaue9jfs14226tygte6ejb2ygbu9 a3y8x2fdatbc9sbsu9nhuj15v0w9sdkl4w j 32311r5d9dawdv rph0ll4ri5vls s \
7u2jzhp7dvo3awkd9 228eutm2w5puxfda8 11 -1zsisvtq98a8glsr 7f8ook7hm66oxxq8 1a -1swlzmatxx8im1ifw60c9bvvknsvfzr56j2zcmx \
6fp2u0q1anyb7w1k97zr8qs3erqlfau1il5o4cg t 1fcdjxqt8p9zu7s7gq5nmj3 10bv7abi7j7adc3d4sy12kje 12 x7g9lbmqso7gt8h9bek3ob7 82mxmak1o9mayoqx2fk8kkb4 1b \
39jxqrlplvn1f0gf6sov3ervn1qtha9oempbxwo2q0y9kx clkcft8t71ldinhg5z5ubn21eq0s3uj7ugv1kmqmwkz504 1k -m9bifbe3ja25cyox2rcw 1i8mueib1xk6e98bjl6vp 13 \
1fav9azm8oo2eiatn6jhgvy6pakr41t55iqr 43jpbqludidf48sdc4wx90ykcauplps5xd62 1c 8m2s7s2qwsammrryilwut7jct13cby8ahgh6ss5qgrptlc3cu8mhdgkw0 \
if5fv3l0mjj9ll7i2m9ibo3aaw2qlxwweta5rlserituw615kmrissn7p 1l ltu5f7vf8w06cdf1cts6wpstph8k2vz2tc er64ruzfr1cb82u4tahq3p218a9rddm6xpt 23 \
-blrud0u3r25j3pnnr8orjheb3lbpgbjaw3k 0 1d -esa8x8v91d0oqprcvpzon2v86uemky4fsoqhonzo16kn903qdy8z29wchwno0c88wm30k \
r4qrssjyu4bab3c7t1o25p5zarxv8os2a2557c1m7zu4ck41pmi31zqdjcsdg2hl2ptl5 1m 7pc6xm3jqujaz3jwhlrcdssinn84alveq8xnofyu90fr8ls \
1t71ymacifd2p0smxh2vrkhk7ckt2jgex87b9nfotnamm773 24 6o1t1gnzi3l8ru3wmcn5k1ppeeedm0yqe9256g2z8qv93pc lqcnjfg654cwc9jn5oyl6tuqg6xouhgz2qfr7t89vrjjeed 1n \
4geujsk2gkkva12z00bqnqgxbd2ubdkpq1qv9cv0377zx15240774mzuelcytpp4e10f5tk1g8jqe2rxfuvebjkrjkhand4xsets3uwlq8 \
aql3dvmmgmigukvv4n627nxdn1fw6v16ujrm4o9j3j3ptykf93rhv9uhtrx27zgfoevu098894e9iuye922f5rx6mq13hpdfa8c4j3414x 1w \
-2mxfiymrjqkjfh28o1gd130uz3q1jnvwzzqiod9wesyj5sjhyzoxnuc77roghmddodrwj3tbbivc37cx6er80vtibo5vj3x1czflolz9j4 \
3kv14mjjhji5m6ymdjq0qjz4johaqacea6l7dk36d6d8lzit3195yfa5xxb0qnth84ym032qr1gr6abgr0ot1xb27kod5wgh3es1id1cdn 25 \
-dg6aqexypdl3czmzmx04v82ljj2h8jyd43hd9suk62h5lp8l8zj6b7lkbbfttzcn3b8jqlub9u3qz2jo5rgz0ed2q4gx46htszu0zy8 @6,1 1x \
-1rpskmkgf2v1gpn2j4b8pa3pw4ckrtxi8hp3htw6cxn37bwgmejs4ns5302h4p9yu7ftjycg08e1m01qs7bv02zfrwolczuaqsl3utk0h7wmh7dylo \
2609u6rilvne9ssifm2u62jok7n9zn77e7fqv61mhh89ytmuum5zctkvbd9r8ry0ylciolbpyl5rstqniszbsj7ebj36aju4qdpkpz8y5wvkbxsckb 26 \
1xupvh1l7lxca9c9skgcmcq757gk9xq0442i2rc7nlmm7d1zrxb03vbec7tcwiqwdnwatdbwaelfmz3pfuap34q88kbyr6a9iu45dqenlptgnpd2zk 0 27 \
-dme96gl6a57kkddqm38jt0wpkpjkkilbkh7nswe91n1fjuuujrgqmxsyh1wp4dmlfnzzleeqoj5va9js7lamxtpew90dctnkv9722qfmxpibmih6zrkv0i0g \
pqbrc3xckv9zu54bkrcixuwa7q0ulw7gsash4igjmenpth3va5wz8xbtfi1hc3ilob7bqhrin0hqt6o9zq0vz3mgsuyc8n3ln31zokwuwltgfj7f1zwn6hd1 @24,1 @29,1 mfyaxbpth8d \
g719c3qew3y8 @18,1 7uuy3m382f0ng9wiyf7y8 @11,1 5g9zw4lc6kgwxa3fnivmuwee8gwleiq8q8zk @u,1 r133s5ekhwt5rtsh62a9ib9p31teehiuu2zlz2g52ft10hz4 @k,1 \
5biyl3qfym9md587gqvsrmlrl4f3f3ofcapoygjj7qi11vd4vhtha8osbjhu7v2lw7xe2uvn2kh6vh0i0q6qb7z9sg6wxmbwcnvvbes46ww @j,1 \
xzshc13wnwvdvysyiqxeoxzujalqnfk59jrfy6dtvcilrvi4qgvbzpdjtd8xgfjpdzyhpn6achqgrjm59aex96xvn7nes2oths7bghf99r9erkpf4cveo @f,1 \
222zqwmivhbt6shozffcxs9yq10fvm8cjvic7th6d4xskm6tnl7xnxqg501lrfmub8yp6bjcl9zpn4241be5gdeclzk0rhar3zbh4vsgthzji7bshzf1fqr37apj4 \
1pzolcf4742xpew827kwiuos2l47kcb2g5i6sjwh2r1pkj285vaxzz8vb2bj7ar02y631jrtu2hvkebhfns23ziokn2cm9n14113r6ij73hcxehq48nxfnjbgipa0ded \
42mchays7guyvrxyb1qzvk9ui8k0j7k1ikpvramsnwkfbayzbms17f2iusp3qzkt8pa1x6uc263q0o1dzt42i9hbq7p7urgyhm6oq5c5tq22k83tmbigj046n2n4epbezhxc 97 b4 0 1 -g7qck7 \
@m,1 -4lsja7 0 -19mqm7 @37,1 313wvj @6,1 7v 8w 0 1 -ey57in @6,1 -2x0a0l 0 -pd4hx 0 mu6j 1hl0g 2cjd 3fgg c5i9 dpts 0 1 1psp 270g 1inwp 1ivb4 tf773 @41,1 \
-w9j9r 117lb4 -66nny1 @u,1 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 \
5u5f8syiy8g8q8z3r 44r39rdgd958o5zwg 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg by1fj7 @e,1 @am,4 kx m8 97 b4 1h 2s @8,2 @c,2 31 5k 25 2 3yjlwt @ak,4 3 2p @aw,5 \
jrp867 0 1 h 22f6m8 6 dj3c9 @be,4 4 su2x @1o,1 1 10hidp @l,2 1xp5n @u,2 7a5f 4ng5w 1 hbzy5 @i,2 hc05d 0 7 2aa8v @28,1 4 2j400l @i,2 2j2f7t 0 2 9 @9,1 2 \
@az,b 5 @az,6 @an,3 d @9,2 tm94b 0 1 1b59nb 1dm4et 1 j @9,2 7 @b5,9 @9,3 @b8,d @3,6 u 1 gjdgxq @9,5 89oqgv 1 3 @9,2 7 @b5,5 6uxbsh 0 1 9og52b 0 1 v @9z,5 \
3 @o,2 2 @6,3 @10,3 @9,2 @13,4 @19,6 @3,g k @2i,4 @3c,3 @2u,2 5ighmn 5ighn8 1 4 @9,2 5 @f,3 @9,2 @ee,h @3,3 m1tvz bwo3k -1oalrb @57,1 1a174p @53,1 bf3aj \
@5q,1 43e9j @4,1 6yjyv @8,1 -9eyaj 0 q 9 2k2e9e x5nif7 i -9hak5mnn gdghzi4g r gztaz39je2p y9sw1bpgrts 10 -96tyjrdx39 f8cu8l7bgd8g 19 \
1y3xsq5r909vctapiz00n88mmihyrx5l ap3b1z9pzsygsrbrslwwg5ud84w8mg6hk j 1ox5u9llzg435 hm8we7fk7q0w s 156g4azyuut4arnbbf a0khubdacc540lpfk 11 \
-1tcu4bkxmgoae9179 50a8x5on662k0aups 1a -zt25ml2uluj25s3dj6y045jji5rou6rbfdlpt 3ilvj59g69ucfhl8qqy9fsd6kwql6sal4lmuo8 t 1dz03f6ue3wxhsdzuquit9j \
iituw06desao8iwcnhnqlsk 12 2x0dt8ipnc61gp8pi42osu7 0 1b dgmnxtv50h5ay3mckms77akk3qhsgk719lrjw3d0op1s 15mj51pq4bpk6nozlcsire414hbxbet5c3fwm74pbur9h 1k \
-1rhkja4g6rwnmp4ie4g 3zd1fjpwmgbx4vl5xld 13 1yxv68r5xzqkf97yqhg0mxviowtkso1k0tbck 4w8qg2jy3l31jw61h2str2km7vkrv436ebc2h 1c \
eg6rsxgdc2a25s6upe09iwhef5nvmha0v68qxt0gnlgw1nna9oxslwedj4 1808skvwjszp22jvym799dqfyvrt9zvs0sb5mhx5ul4u0f5ooqa7gcjj63t 1l \
70s1860yt8wrlvg6hi88zaeptnpt52mi5wxs @6,1 23 -357agphd8ws2f7iz3o3m59ed0qyg00fgsjy80 0 1d \
-f2tkmbhltyvtxbxjzzjjvotr0hfcbio060dz4i96ksu0nyrmsqdzpibv8h7f46r12ity2io ottm8tf5ozuu77o71755fwh8q804jhxe2xy1cshctnsf1tttnrrst9eqkbnycyq7r6jqfw7 1m \
1yukf2ljulxadftwva55ta844ekojgckh39qvum1nzx183pji jvxlun0huw185boahz5e281t4svwna9h3zkpjwa9gqlispisb 24 7imr8gomtzylcae1n10puuebswcymq0lyb5ehz1vt763m8dk0 \
0 1n 20psknj6ybi91z7h2k4miewftqceyqr6hmil405lulzhxet1qe1q6xspyq5rcpbjjahhrwe6shqxikcjcauy6fezu33fmzq1f78xgs10c3cw \
5ei1p93wojd0rxcmmw4bhrjr40rte5btrm10lip6e7lbk074nqxw5egta4ln8ockeijw879w3rt84cpc42raessel3opeycrjj2ta02fyxvh 1w \
-3t70ogcdpeeeu7ujrmuwbd1dtd125ua3pnzjolpfw4oahy7ax1fj57f94knq26n738x5j8b0bz3aqrwn9ehfbgaxzkw5fprw179qxr5t0veo 0 25 \
-61kyhy2nqijgix0gbm8bxxjhqgx2b5uyl8rbjqs1l154tesug47vd97izalsji9xgqp87xju692pswtxl2q9mwrn5lzhf9qbyhpqdwjk0 0 1x \
-9ltkoaq365gx9dhxcpxfv89v77i5w3z8zo06932ey208prz263wn1tc7k0nw2e9nc5vdoyw15otjyg10sd17avr6gpljghjnd1zywpe38ry5hv8gqrvo \
bft9d9k6josv4zal2bw8upqrpe3pq2dd9l1btlc3tfaxff0uce8e6u4yo7jwjbuk5zhi4xqcqj4wi47rv251xkpzobkgix22mqapkmgq6ze53ezegrej 26 \
ajtl0bvgt8j3qcqtzn6ddbz8rallvg6pvrdeyfrgxo9y7xqglhgvhsam6p67v36joa02745gyylsx74kny4zozxg1cjs1h3r4e3cm43ffolxdiikp600 0 27 \
-h57am51ulyh78iqcjk2lcv9k2w9gslb93newnvdu5b0kfibadvp7x0urufsl57f0xilmoou0b09th7vwoi84zsxuq0d9iy6j4kf2kokk9u8i4ygiukw03e5yuo0 \
usnddb312u5ca5t6sxlbtvbpwexsgawnx6tgk9ftefp1ol54ua1o2etj1wn1nc1s62c2ln4uvgcwjyntt4mg9t2sal2i0cb6j2hruagij46nbydjcrrh4dt011d @24,1 @2b,1 awfuue1r4s1 \
7m6f4alnq6m8 @18,1 srz91hihzz09fu03n5s @11,1 16gwtfrfo9ue4u6mu4rnh5rtq7byhpj89otce8 @u,1 708qgm0mgvyxmtneelxr5p7qmhpbt3dp67rsv6lq8o3tnaff28 @q,1 \
2fmszvqfez8rqsww8irpxgmphqqdjrvqe67naybav0jk5z8l9ce2cwhkpxv491kr52o1sphz93kjuomnq6lwm78iiozmrj1h3dq7p25r8w3y8 @j,1 \
5p8nd06od9piqwa4k63m4exhz8ylwq4o9o39y9m2dxewszetsd1ll1rtxpwgf88rpopepb6dsl3tlmajvz7jvw9mlda4kg6zet4gf5835blin5tl5x3vx62o @f,1 \
2ewrdkbjzc902vdyy1s2twppuznket5oeynnoag37gdetao05unyah1ygdk6kdonkfaxp11pgclp767ktk1vleva6vfg61a4sr4stirxl26572lozojojdhtmnfqe1a8 \
ch4l2xlv3s7j2eq586hfkac3jszzjbtadvup0ypea7qyw4s4wtsa8v6h53cyfrurdv1vbb95j6jol8qif9vmdylhuh9q1wd8rzzvnel4ocgk65c8uamh8q3qzftesmlt1p \
t8vhhsjs9z5mlcgkdpx8qg0j3zl6pdvre55uebszzspj3e7i4eczpsatzo5dugzzp8akalxk1dmfhy4adyp01vkvyowiy6jciop9w9sthw6foatikv8q79hhvt8sk8lzkbvv9c kx m8 0 1 -wbptl \
@8x,1 -42wc7t @o,1 -4qcgb @33,1 3b21jp @4,1 @a1,2 0 1 -tkhwl @c,1 -2kbfjp @8,1 17dmg9 0 1g34x7 @3j,1 @bf,2 @bj,2 0 1 @bf,2 @bj,2 @bh,e 2rdvshhgqdeykdftv \
@4,1 @bh,4 @b7,4 @bl,4 b p kx m8 5v 5k 2j 0 2w 0 1 @1e,1 2 5ei3kl @ak,2 2v @l7,2 z82ll 0 2 40url @b5,2 @ae,2 7 1 0 4 1id3r @b8,2 sbwyl @aw,2 2gvj 9awbs 1 \
2bys1 @9,2 8l74t @u,2 4alkj @22,1 b 2i8yh ilsnk 1 g1wr3 @c,2 3 @l,1 3 @bb,b 7 @l7,9 2 0 1 4 0 @kv,4 v 0 1 gjdgjp 0 1 at 0 1 t @9w,5 6 @o,5 @ld,q @3,9 f \
@py,2 c @i,d @f5,3 0 @33,3 1 @4f,2 1 9 @6,2 9 @f,2 1n @6,2 1tu8an 0 1 3odt3z @qd,2 15 @r,3 ntc74 1 d @r,3 @g8,1 @u,4 1 @i,2 @13,3 3 @1f,8 @3,4 @h5,4 @3,l \
8 @4x,6 @dz,4 0 @o7,4 a 0 1 10 0 1 gjdgi6 0 1 c1 0 1 u 0 1 c @4x,17 8padv5 @2t,1 -13du37 @34,1 -1cj8r1 @4,1 17snej 0 3lcu5 @3j,1 4gwt 7fx28 -5d50f @8,1 k \
9 @c,1 lv0p0i i -c6dqjq0t dhtbfv40 r 17234xbcmvv 7j5w88a656o j 354jsh7c7 238hu0thls s -222dhy4x2zpx 3hzcj66jna5sw t 2977u3l7900brgzstzxn \
4g9r1naz98x6vpm73epm 12 -ijiaoc0e1gql15og 3zkik2vq7b86w3xg3 1k -c6kylj7sihujb0u8 1buu6oykqfqqapb5d 13 -50pq7bg5t4cfz3zt21ucwcnk79dssg0 \
32j1nhuj6odt1mspzjzo5nkazw37e00h 1l r6jop5ho8m6mdimfaox74qyine3zg8w 0 23 -3k2ftih66dq420zvis3p2oi2eb1pdjb4 97l4yhjlk15f4we5ynz0gyowzo9m601f 1d \
-1xjo11v6mp49wwnfj64zoqkbchllii1fbktk9 7n7qcvsxtbsse16sja5i8ccbv3xhe9x95cm75 1m -rp36pyg90aj8p1n2ck5giais7echenqwuy2o 0 24 \
-9fhdb6mwyav8c3gkudsqcl29rdcsiwb7mdc0 0 1n -agffiv006gym0swy6ykbghppx6no39ojzu1vr400 b4oaputj2bctotra500mg0vf7m0drar47n2diqlwj 1w \
-htwpc97idy09mvvhiq02o0o2tv0fnhtmm46idvw35 18ip6vfa499farb14k02hs3houg1j170guk9i2yfm4 25 -igg2b0zx29kyqv5kwcpf847xslh3rng2daa6ss9q7 0 1x \
-nzvlze0vxk0dw1zs3buo3tzwf0g74ohf211udmcdqhc9po214cg pfvmrjly7qrw9hqobkyurqbhlwocbx6v6d6j01ahs0l51pyuf8j 26 \
3qs76axhcg28rcva0axmj0cphe0etatly00reppdqv76kcq47b4 3mu8e7xzqtjew7odrda4e8whxziwm9vu61vsffm2jfig5dzu26d 27 \
-29ynrsu97zf9rwvrfvcz1cs0vk1gpk0k1iubybs96za0q53hj2aqkgo28w 3z0pg8t0ix2wo6uc1quvr42tn44xo4m43xrxsljbmy1rbtmcn7wojgwrjt 26p9p9 @5h,1 3dvrg8iz k33pxy34dts0 \
@18,1 lc2che5ki430343y8 @y,1 2lyeaity0j73xzzpy7g63g7pomc6sy4n4 @x,1 48buflawkmhfwrhr3bwk8i1gjllg5zgcw6qzuo @q,1 \
6bkse97hfsqtwham878a8glp3c497e8dk8hi4qnngg @j,1 2ck51usbf8esqujpulxi2o3onx4cgupgjwhn2dnqc9ngul52qoikg @f,1 \
9nx5eqku0ch98l9q3bx39j49a6pxxt10iz704kkd10m067oq40nbpgdvln2nsw 4bhhzel0230afpqfgklr0bc844pecjjjbd21isr8ohu7novgzvdh9ihy8sens6lw3n \
a275jgvyo3w0qjie928p20xrom5qgjkt82yfhtwq0f6ol75qvctv4k8fgxenmqq97b3cao @od,4 -gr6gjz @2d,1 4lsja5 0 -ph243 0 4mittj 0 @dk,4 -7o9hhd @2z,1 1lt1bn @2v,1 \
prys9 @4,1 9v8psz @i,1 @oj,4 a2krx @de,3 ycp uv4 1d3dwt @g,1 -3xxom9 0 -c7ryx evu4g -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf \
l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1tru0fbf3wxo3ffzv 16i9gt9q5d58gz30g 494szcu1gd207yxy 5nyd7j8tbbfl51y5 d0nia3 @w,1 @cy,4 @zf,6 @a,4 e \
p 1s 2 4uk2t7 @op,4 4 1av27 @yu,1 2 29enj9 @zi,5 @7t,4 @f,2 embxr @6,2 5yfed @8q,2 2zmxt @8n,2 e8qd 7fx28 1 v7tpb @c,2 7sygv @9,1 7 5bgor 0 4 18mio3 \
@8t,2 2h8hyx @zi,f @8b,2 2 @7k,5 9v6zgs 0 1 6o6hg2 0 @ct,4 4 @7n,j z @lj,7 @pp,5 5 @m1,2 44ud5z @6,2 87 @i,2 @mg,3 1 2r88tm 1 @mg,7 @u,3 @mj,d s @1c,6 2 \
@10,2 2vj8yp 0 1 u7eub @13,2 @r7,3 5 @1u,6 @16,g swoxul @42,1 -m0xr 9awbs 2quu4l @49,1 1wvr6r @6,1 q8bzd 0 27ihx @4x,1 -3gk2r @z3,3 wya1j agnbq9 i \
-axff42sz fhzw1k00 r 82dmldb4uvh n2jizzawow0 10 4zq71 1in2o5mzb400 19 15k8fcukf57v9u6d9d4kd8tv71khfs0r 2in5kq0fb8uaanqgysbqw1803weubo41s j ey2bpw1v8309h \
5y1x61c1jomio s yhvwql5ppnmrzzef d9wne20dh7mt1r0g 11 -jbzk1ln6ap5 5j4lquu5m66i3q96o 1a -9asf3p0bcgly9746xj9743i0fy1b7xznjzzcxr \
q2u1ya9o498utizf2chzgp2l2ullrqodfb7tog t 25vxkflfmnbdkmbdcacsu2z xn4iekoehh2hchlubjr8x7m 12 -ztqddkx60oaw6r75l75u9g7 4o7mk0ve0fdceqg17lqs8m22 1b \
1equdjp6j80drhc9pnmuutrhgkn6qdusind49sebpaqf6r 3o6fz3joj41gesatatgyjecqgy9bp58nrqzgybq1apsl2h 1k -3vwxb85ht17stqzm9n9c a1n1jlepwp418lqt7red 13 \
-29blct4nvs93vlv4zlk4aqgjrpo3pw7vkn9np 5sjsknzelo5wefqctim3mu35ygvzzbck3rket 1c 4eortoqugf8s8szc038lwha1t5jf7adadoqbxoca86ume0njnsg1zxk000 \
5yj194wnoic5zw0emk3c0yu8yo71nw9bbhlhue13boog8qixty7jnavwm7 1l 349fd5jhcou4z5oevwcyvcf3qfsga04h4k5c 15pk44soiqfkvoqvd3q0q60mshrzzv2if5ihd 23 \
-zadsg4lq38sba1bm0jhtbnd4ap4c6p0p7bpc 0 1d 1pvx1ei24mfucw5drkn7rte99q7u6p9f387xr28w75hdm3lwt6q532dhsjixbwysunwb30 \
b1ecwn3zr4arjmziyypdmhit28h4ruier2r2jgkffyjvia438m9l0cwgvbmmo2hc5v5w4z 1m -t35fe1fxzrosr58x9zvhapvg81cxk9on1s9j15kkgvthwow \
47pwqsdosuq9dmzacnve7aozvzovz6yjd08ek8cmaek0ma0x 24 -17xfibbytxu1unemg1t7r5ezh3jrjd3cwt74o3d5a7zy9cbb 0 1n \
abznndk9k060czi8kyemhnvca9pd4qc53dxnnvy43w6gv9oaycvydgbw7aw0din6t3a0h47jeqxt2tepzlzsa020mvc6s039lwtbna96o0 \
rcgrygoc1l7zdpgdzhiarujflpyvrz0qpghrwllo4yziiaipi3hg3ro6zulsx9ujoe7q8d44qsbc8httozfjmf3yns1m4oszc9gmk2dns1 1w \
-irt2o4ymmj4munqivly5kzu6mhu6dc0cihhvw69xh7n93ncq8b8247yhz2i3m173ejv338bb3u5pwzn2vjucx9hjeagskzfdkjihq5q6f4 0 25 \
-f1bhimak2ylcyjkz4htrcngqx1f66cedt9rkconheg4gmbpdtgtleyt5qjqbu634gro43nquc6ib7da7z32agc61g13cl17tdwgvfgg 0 1x \
-hp2ym1v4kmo688w85jwltpm6y5dakgab3uqnhfbc2pi7amt7a2qnmuomh5yadptsmychgrke6y338gzrsoimr82vn98x2izr0dc6l5t3ok2wi3rjdo \
ldz3opslquzjfv524vjdnzqvbdwh3qqlflqeyusr6wkfzyapcj0bbldnryfyi03yfd3fufxp6z15zsv14pnz1t0cihrntrdhm80iak69eht44xtxoj 26 \
hu4yxrtidktarzlg40gk5a1ypbcaf0j71t4nzay5wg5idjnr1myl1jzqxfgx20mwzozz8miaz8z6pt6dta8qbd2dmq638a6pkme9bm3x0y8ty0y81s 0 27 \
-wh9z81hinjdyfbrq15k1x9726qazklilgf9h31eamspwmia3p844q9jrpreagmup2251wcuehsnwtjydrqptjtsx0r1qhh25n1toh7174d3rzsebd3szqkg00 \
1mpi969rzg0wgb9ljacjsrv4g0rrk728md9o2pqan0x0kb43nydhbn4n8reb4tg79gqouygfb19q079oe1tamdkqnjwia6hxvbzanvhjwy8yzpyrwq30rtuuwj 69zlfr @7n,1 208qxzjtbld \
su6eqz4mv40 @18,1 1ck68vxcg488hwan96zuo @11,1 gtv3zhm4jjjwipq8x36mmpk3x1cert38t8phc @u,1 1hq5r94sab9wkgg5eoa8n7kion744xhcyqn9pc91cy6tfwfls @q,1 \
9t4ou7i7jod6kmigld3j3ozk5uha30gjnube1v17idr0qsnqpfma42elnd9lf01ujh3xl933omsn7h6wvm1zvx7isxr13288z0pt1umx728 @j,1 \
hbaj7pfc4ak9epiwm93mep2icywupyaqoor9va3zbat4zpu78hqw0f57v9non5mgqevxhgprzhlj3k14qlhqf2szd4drp4je9d0vwkpj0co7xxqswj5jpc @f,1 \
4ihwqsgwez18o670mxv2t7zk4pi2zkap8udonvrhk2er2qvact3av80448b7tlzgpxlkkrknqco1dbcuw01mb5f4sv7bw3i9oaqzizo3k1gtyfpn6f4sj0ixc67qio \
beuns4f0jj1uq6p4rc9xngvxrxctuq6ft8yxmckfi92w4fjvmrilkytk6fpo1d9w4amkkoac93fdspfqy7414bp7v60xln0tw51p48upvzlmvoj7m6sgie1wvj4l7yk7 \
rvl8b1dk471knlxuwfyg80s2thefk1r3rk2duxpkzf5irhu44ugjyqku8cu3mbb3no5p5dl9k36u3hwigjzyuof3003ltdh0xb537yjx1qgwugvvday1tvku30u1eiqq6kqo @ae,6 -1lt1bn @7k,1 \
-16yycj @37,1 -vzigt @6,1 @ae,6 -4lsja5 @8,1 -1s6lp @12,1 fo8jv @8u,1 @ae,4 0 1 @ae,4 2c08qb @g,1 @ae,1 @u,1 @ae,2 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 \
27d2q610qmh4w117v 2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 5yj5sq1glqmpmhder 4mw7px1gsknfhmccg 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg mr0k3f \
@16,3 5v 5k @yx,6 5v @bw,3 e p 17 2 5zhvir @9n,2 @9z,3 68uef @q,1 2 fz2i65 0 @9,3 @nj,4 qr4h @j4,2 13codb @a2,2 bnr75 0 1 xjyvl 0 1 il577 @a2,2 1169m5 \
@c,1 7 4oepf @2g,1 4 2kzumr @i,2 bmv95 @5z,1 @ab,c 7 @vf,6 1dm4eo @yl,2 n @7h,2 @vc,4 @v9,7 12 @ja,6 5 0 1 81kbnx 0 1 8ht599 0 @y3,4 @aw,b y @c,3 871jaf \
0 1 8cbxn3 0 @lg,5 @3,4 yw61pv @2h,1 -13qieb 0 33ahf9 @2u,1 whggp 0 v7t4b @8,1 ijscv 0 -ozr 1uz9k o 9 @c,1 11h5wcm i -318t896r 4mka7s1s r 3ia5uffqypb \
9j9sz83hlvk 19 4drlkiiln7d1qdpnhnz2bm31krpdo2rx9 atmgibvgspywpg8815ovhb6juetynyjmrk j dk0sa08jygkm7 5ocaf1wvobqjk s 6ck5h0hjwt836s58t 241c99ijdj9r0rm68 \
1a -4ns0d2czatrrzgxrz15h51isuehx574upy9xpvl d9zrtglseszakyjxbfr8w5sh5jud7emxodc5af4 t 8u5lv4u3r81zigpm25adzcd 2wl6lv4qj2qoscst6bv66cio 12 \
-lvip3ob7uouo5z0f3ls 1y9mi08k27wpmcdpz3lf 1b 2c05mf23947gkip3qg881rjoncf0eqorpdgy0pmicfpub 4zb7nres7iar0oo7d22pqktus30bhxicvbhwlqumvv2ow 1k \
-rkqz5bltn7jv7cc0vls @6,1 13 -11r5br1jxuabh9yykd4253kyb0n7zhhyyakg 3lkslt7ccihymf5nelbkj9nd1dhbt6h4npip 1c \
rmlrwey8c3ncrspgkcel0bjyu5k3n6weiieyplt8r676k2un1qqlg9cio 14q7trhxrf5eiq0iunv8epkrsq4ymcxhq7zfvx3ks4zybtq91ah2htyohd 1l \
7w165naakhluzmk5gdqi33670fqkltmxe68 @6,1 23 -2uuflgopmtdg4xbrk3zrzd8zoklmmnp2t79c 0 1d \
1ll4af3mg4ymqy1yc5j5expohr5z491a2oanpv3dsbwq2tdm9xbejjb5l2dyymrsgxn cml0gulinj7fadqa22p1cgqpxzyzybiftiqggrf3zr0tgohmsivzymtp6tbuee1lpsw 1m \
-84dtz9b8uolo6zy1ycmk0zw2fps7s54wrgb0e77k 12v7a4516t5gw5v4rxj3kvk3f94eeovybax5wz6ln 24 -93aie1pzdfaqnc1a4ysthgcjoocx3mvsd7gpcf0g 0 1n \
6f693r2nqsw7puoywrsm9q4ljmrtywqzgiftsmodx3hcwcujgobtnxf3v3swwiuxk7a3nstjuk5guowvk9ekylikronrkk1ifwg \
ihagsfz0nl262qo0jo8n4koich8mnfaa7x6qlqxkv3yv81c7o1dfx7k1atixrntf00c9t0kp4l2bfdy5vzvnp60mpgzhib7vk61 1w",
  "-c8i2mmnseoxikvv4loi5673xc7d46httvwxu37mbl6vfou7d4x8625fs0dw1rh01tsg6zmsl6pshayh1y20ekj55zf4k1746l1c 0 25 \
-a07gthcj1cuhue2ex6zc8hmupw3vr9oxi59qt0mv0tfcm4ookk4kt7hyrwbg8ykp2xkv8y4mfgrlp79li12gk890skl6coao 0 1x \
-4270qh4i9azuzba5hjsnwsy9tn5ygxzyvoh1ebplztxi0j3vpoopjgjeurutzd0r205ysfqux1i1r4zy5d22zb2gy8r0syeyeqaccv649gc \
4t6xx7idquntajhidk2logfjrickguyho60o6b1b73s4d0frt8azyfqricidb8ndqa4a1pvvjbdnkjwbbgy7m8jsdftbfscipubfa2jka65 26 \
4418zf38tbp5yvdajsna5r1vgbhynbl4prw5i87lzp81klmj1g5ydegflzi27an0yelcpzo7o4v87j6mnc9ygvcy9mydmkape0vki7ps2dc 0 27 \
-3t709gk8ki0x9hrmxhi7wbh3ohfsskcmrch8k7hdl76z8npm653soin2eq9vs5ri5tmq9ix7faw6dv4rxk16zeeoj81515btsj8e94js6r5784uqyo \
6p1xlignqcj6fukpg4ve82q4f4w7rmkmb2jlha5l1iisfbltg2bk8bjrsqk4bngahca8zni2zz4efnebxt2xj558wsw7g2nj6gic1i1v2sv4wk9tcj 3qwzmv @7d,1 19z5xzj3iz1h h7spblmashz4 \
@18,1 bl7p8bbhvcr15jiztiww @11,1 138nacx1xfohe089e8et5scfciosv815orl6o @u,1 bwlfnj0ssgftsy63tht1xdqzyxelkj8jlk12bu0ow @q,1 \
6140370zwwi70tuxub71supqsz2afrmps5hzxbr9nwg7nwy4p8quln169oqspqzy6mdq0zx4i1vffq0f4krlfzicngy80tkc3z0g @j,1 \
3wekexea0qyxt9gprfs62w9v2bprfbh4p75zm22909b199vyhix1px06qq766cmb15vy740nbaahh8wg2icbr5i8tnerdui2dfqn5u3jooy756o @f,1 \
i9x313ovavm5s0se7jxlgo8a3wey4inbbshqb02tslcb4xfnkut4waj85o31bwumzon381ak3hq3sfl1wcdj5pwz3rie5jgu0710a7d5psqay3knt330n4 \
ahfdo9gd4sfk6v3mhtwqhn5llsvld2lq7xw3bvftclzybvouqxgvmps7c9e1daeqk1moqxbkrmgowl0t0iiqh525m2fwo9a2lnhlil0ysks2mfu4mexn4ie6z \
pfpfmr01acvgpgtkc66gka2f473brx2ygu5j6hdjgjn7xei8v69s8b4ktz166icbr092ie6tw1slnjsgjqb044zr1zq5jwglhlyfnpqkkqvbd97nbagqtmueecsu8 @vr,4 -xmtpx @tv,1 -1fknqt \
@6n,1 -eff3j @2x,1 -3twbt @5r,1 5v 5k 0 1 -6ss27n @39,1 -42wc7r @a,1 1lw90t 0 xchcp @c,1 @vx,4 0 1 @8f,2 @8j,2 @8h,e b7oc27yxwdc3cdp0v 99sffu2xl5auz8oow \
@8h,4 5v @in,3 7v 8w @4,2 @w3,4 @1u,2 2j 5k 1k 0 @qi,2 2 cdyqr evu4g 1 2t @hs,2 58ip 2dqf4 2 6ofrj @1hv,2 6cjr 0 7 @8w,3 3cpof @88,2 sb4xx @82,2 4h5hx 0 \
1 2bd8d @jg,2 4kq83 @9e,2 156az @2w,1 b gbgkx @9,2 29kde1 @rf,5 6cjh @k1,2 @8n,b b @iy,6 9 0 1 gjdgwb 0 1 s @88,5 @7z,b 18 @gg,9 3 @8q,5 1d 0 1 gjdguv 0 \
1 o @c,5 @1gm,h n @6,3 @l1,6 ecigv0 0 1 26v021 @2c,5 @9h,8 @3,3 b4ojan @3h,1 -28ikyz 0 -18zy1x 0 167b9r 0 awal5 0 7jf1 ilsnk -6gv0l @s3,3 @c,1 qsjoeg i \
-rx540ej trpv41s r 1emtth4ezz3 b2snj3v9s74 j 775wgbhl 4l9kjk2l4 s -iag0t1q5cb5 1phvyt1wtj4cg t 41c6449wvm1m0iurys9 7rnyr3a3ounl57vdsjk 12 -rsi8bw240ebpb4 \
7tu6th6uuzweyql 1k -o2eh9owtbu944g 2ly29tqaabyszkv 13 -etrabc0x1976vbirov0x6fax1ebr4 pfz5msg7cf77o7nsjq8gmfg3qjeh97 1l 5u0ki0nendtop10goo4ibtmudfitc0 0 \
23 -9tknuujjmzs9t1h4sfthfkl87o0xz4 0 1d -e7wf8nudv6znnd2tt9uktza1ppdtxe7j2zi 1d7xnp4zqpxv3h7q2rmamo9u21k91hvi3r2j 1m -12zbpyvrpgcy91m3q4oua7wj889ychq3thc \
9udxjfecjl67w8qtcq24j960epnep6atjtb 24 -64c7jxwaqoee4sc5tcs6y2lvzibm4gnklc 0 1n -61ulehqj5o72sn5i0tse0omy0y4pkyoa4usgydc \
6f6xzss2xwe8n0amqdb5zvgnntzrw3xacbglum4v 1w -ftwxhnb1ri0fopf4ynb1h7tl5kut7wdf57tvfzob 12j5nysohnedfu1rse7uzz8rxyzyncnjq1wrn3ot6 25 \
-5g2kel111l7k0ta6f03uvzv9264ienl67x4pk4dr cudvzlk5vssha0l9gqmbzqxbbnzjs7ukomx7p89q 1x -e3mlawdgqplzw7k9rmu9dxxkwqk9vflitd49gwcb3h6s9zbob3 \
fa8rnng1bc43y4rzqyezhorboqt3n5yynji0bd5kb8jbsf1dyk 26 3xb77dq53ib8xnwd7x2qvz33qolb0hbcdtha0r1eme10264uio \
3tk6wwv0bu10zj6zxqlqvf6tx6p9wshqnvvi2uae2t4ty3rchn 27 -26z7mfkn78lld5wr7gsczf1qxirpx09c8c35ipr6bk6yqt41h2dlxxj1mi \
3wztqrxks9plq4siyrf1jg4sugzznemwhgakznno1da8qa82r08w30yqoh 3ckgjt @5t,1 44qm379j om7oaglhqnsw @18,1 166fwezkz9lw6tq8 @14,1 \
6k32q0xh9er4mz4lxo4fzgwr0dnwy68 @u,1 70h5a29d1as6c5uq1sopnuikprg0myu10kqo j9ktzec8tp6px0vw73xhzmdyzhzbobrv0ydtjuel \
bb0a5rs2t47ai5wmwj9swzi8kxwouidwz1snquwow @g,1 c74ggh4z5d7oakhf414s6bdvbh07bu8c657jhg5j2epxyu2gvwg @f,1 \
9odh7aa31cjv15g2d3mam17oomxd59tykf54qnr6nqa9kustum5uex96xts4qo pvbejmvz5n4nxu9d37n212i1c4fs0ioxv08qfwpugv48s2yzq0b03sseig4picpv1 \
1nifhugxk8kd4x3ujan9pu8kks3l4uf9rye5ev4xriiltzwk2n2wqp7o4cfmlmly7uytj4 @hp,4 -znzml @6c,1 2667vh @6t,1 d4v3 0 6ewe8n @hp,5 -3m9dx9 @y,1 2qfxd 7fx28 eqigz \
@6p,1 aslub9 @s3,3 @92,2 omzst @c,1 @4,2 @9g,2 6k8qrz @c,1 -gs9zt ilsnk -csspel @4,1 @s3,8 xi1wxyvc9n5u9gvt @4,1 @s3,2 qyet65 @16,3 @hn,4 @6,2 @s3,4 @a,2 \
e p 1c 2 ny97b7 @ro,5 @ru,2 2 emen1p 0 @9,3 6 8mku7 @f,5 c62j3 @6,2 18p21f 0 1 1538p @9n,2 t5aj9 @9,2 372ob @6,2 vyq0d @hs,2 1qn5d @6,1 4 2ift5t @c,2 \
mlwdp @1gv,2 @1gm,d @95,2 3 0 1 1umu6x 0 1 eoqmqf @92,d 15 @7q,6 7 0 1 1smvk7 0 1 eqqlcv @r,5 @8q,e x @1fg,3 @i,3 gjdguf 0 1 1g @1gs,3 @l,6 @1fy,7 fbeig7 \
@5t,1 -ipqd1 0 3aishz 0 gc1j3 @2w,1 ib2ix @31,1 2295x @5p,1 -ayp yakg q 9 @c,1 x58u27 i -1hzegq7az 29ua9c328 r 32uu7coamhel 7m31r8bigr28 10 iz5usb5s0n \
ugc70xa1v08w 19 db3750p76rrrsfik2xcty6n7op8e96l 10paiuuovtafslf6c8vq6dt3lqk4ka70g j 6zzw44uh7lnt0d 2lqex3py0u3fcw s 1dv3igt7e80d5ll7zt hftovxvhpsgqww6ps \
11 -1jnsgdsvd8141kuo3 yvndrvqzfkxhtsdfk 1a -cq1cyfobk1fp3bjf89qcc7jm16rsb3telhkmj 161ahqc9n0b43gm0qd5oboaz7ah52c3a4ove9s t 1og3mvgrnwmkx848n39e7mi7 \
3laci33451z1d4yzmtwblpsu0 12 -3w429xejf8mk4cqfv8z89cav wbl4irs19hrca8qwph2wfg7i 1b 1nskd88jf5iwrd6aa82oh0zgshioyj04nuyk3v7734ywb \
4btcs6prmnhksc7o9d61pk3s2u6ix5ergdgnnncl02qf0 1k -1bw315q4y4uaieeyk2nls 37tcb6hl952xbfe684mu9 13 -kzaqmuyno8owmw8shlvn28k1i1x2cfkyqbacn \
4ps2u0pwq23ojmp2pgeas44q523c30q053p1p5 1c 89chytf65ndqnu2pbeswnuqrkln1abcj111phv8hqvy8waq2t4zcd16q68 \
bd8dvxejl7t264307gw4olyqt9qy87dp8rvwwmiks5ea66t37ok9u0okz5 1l 2d4lzst47riatj33hhq0t153tbjiqe5fsw9hc @6,1 23 -47r13gtejthvwnq7yexdetegloubotamk21hc0 0 1d \
-1986t87u2nyjqnnvmxzvym4j12w26jp5nl9tpnrjmui2p8ri3jmniex8d3z80vtq8yrx2m eu4wm3nqvlt7rf2qccvi06z1unh065iv4nloi292xxv2vtcz3sxt7igsjyfatjb65wtsc7 1m \
-oyu1nb7bek3emumrrkujd1xvgghg4xt13zbd03ogyyxedtae0 65lke608zkk1nplmrpurjtpqp9curb2ua2qbn0ovez36sr0oy7 24 \
-ln6cwetmolneft2f9l36kxujh6tm3j8syms6z8od065h5o328 0 1n \
3bszipn9q6hnkpauyvc6smi8tnn0mpygl90b8iqtfa8p4cs9cb388gxhqv7spvbm4nai72wkx76th8tboesdb9muml83ih21n073j8x5vk \
8hy6tedj4che5vlmmoj0xtxl890p4mlgxss3lt6vqf01imcs8g5b722hxod6mlvh2j7onw5f5kmhpko3k1rh1ushyi902f4iiefhcu040p 1w \
-5yhk3ci8lmfixwfwc3tgerot02gk6cm0s9c3mbz5epf67dkg79jnplam33putysyihv6lvrfjxux5fz234h57okao2ac490xrmd844k2yo 0 25 \
-fmsar3kkqjfx7d3p0mtj2ntpjvzee4ntqonv5f7hisu6otn31zh27uyvoolr3q3gl2ghjchwyqj7cisfc9spk9kzarfwck905l5mfb4 \
phukg74ld1g6hmsvw1l2thsror23dvsetecatfkn7904jv2cpcfxl67ht13jvtmf7ln1zog9gpvh4q0ao5af5kdhvir079djj7ag2i0c23 1x \
-8zuj1gclvoyq63aidgtf5mnxw4f7kpjk87ylwrcgzvo77rwivdsn0nr51tsvryt7i6o5qzibls5qwc7f47zu69dmj0fw9uxzhtc61paqs84hvy85 \
b12hh3zw2n4n7r0y9m5jlinvmwqpt1a1b98kz9nl42pdwm4lwrsuh9xwfqclbb094nhlxiwyyng94gt40cchif6p1usnt4ql29lfr91x83nu2pq5 26 \
4wai2yq12wfyb5xeqbbp91jtho2cuzzl7qgx4mljb8zzmfjecf16emr9v9zcy37xsyly21vb670ewx830u54787hkyk7zb9pmr5h2zbcfc9540mu1k \
5v3gkghhwuknwbc97u1042u70hgnbwph34ft9izsf2zrv57i7c833cn9tt3azxdnuq1k0qn1156u2mhp5qkaz5kn5giejojot4dnakk9sw236lyd9p 27 \
-7yfxxb4p3g5sapjh8ioaj7nvs0xhmasaio29hjlowu6dt5xingyb7xni0ozmbg2a52wi0g4shr16mb8d5qk4u01he6fs7jb8l7epxt4c3rbf9cz3sen4omg \
et3tdoxdm1vpvp5adcza6e0qzkqc0pksg31566te558y5r3aw0nkoaxb7xfuisclxyyupz11nhal93l0ef4gcqfizb3w1c4pkfuw36fu7lltvxvcj4z19qp 6mnd7n @2b,1 11ymynabss11 \
f863ign0xi4g 9ng0xjgrrf8rya6iodwir 1h5t3ccfv6nmypldnvngu8 @11,1 1vdcgrsh1xcmduyn9jntu70sf1ztbtcf1n2qyo0 @u,1 \
25ra3v79kmy7segnp8qv2saxymmtpniglaa4rilyko5dux6u58g @k,1 \
a53rb5l6o3z8fcp73dir6rpzrjyfrp90fao11nqszky26mllx5zlnql0c8b92gj8guqql7bf6qqeljwf1cjewdnukw3279r0oif35x6e2v4 @g,1 \
4hf5m7tplnx0c1iuda6kskm5xe4otuik965u9pvnrd53w7arskbpcz24ui8a9whs65yrl247cgjg44f9s16vyvdix6kbzhdvn3gyl7q5905kmkg1d512ps @f,1 \
15wdedfpfek0nczzfr6vpuqe7fv10x7t84jypxnvhztxdqhamftbx98ihv5lo9e6tnpxj6etvxyjdzhg5o57w3veed7wc6r7ph33g1fcobmlxnm5l4bjus7qpl34 \
21wkspndrxw790p0evsoqj8icmpi9ag286savai13khc2diesoxl651oppkuhyaqt4uux1ewd9j1pm7zi0nay33cvyfagdb77n7u88gmh2do1fjwpuc7tee5ark3xk7q5 \
4zfu4cpqcb388o9w097fwyb9nuyz4nda3ize0qbybv3zxoqx9wzp93f909b4kwvpkr280fac6winybdf3ia0zoqz9biqd6o8dnxqyi0t99w7vthmznjnfh0fwvltiq7qxxlhc @92,6 -2qfxd 7fx28 \
-242il9 @33,1 lo8nd @zz,3 @92,4 -2667vh @8,1 -s1zn @4,1 2ih2f 7fx28 @92,4 0 @qr,3 @92,2 2m9dfz @92,5 @ia,8 ca1f9kiyk2sp3c4bh @ia,3 bk4vqb @16,3 @1pu,4 \
@qr,4 @8,4 e p 1k 2 llf961 @92,8 8h02vt @1pl,4 6 9xwdl @f,5 e72h7 @6,2 44a8l @8t,2 bf2gr @6,2 unl6h 0 1 z6219 0 1 hl1bn @r,1 7 ir5bd @j7,2 mnecf @ij,2 \
19bgqv @20t,2 @92,d @1n6,5 3 0 1 63nyaz @9,2 57urb0 @9,2 9 @7w,5 @i,3 @1nl,b @20k,7 @o,3 a 0 1 9498pt 0 1 7f486q 0 @1z5,4 @1yw,k t @ak,6 8 0 1 gjdgws \
@10,5 @138,e 7t410v @3h,1 -hx5b1 @3g,1 3e5fhr 0 cx5e3 @7b,1 ac60d @6,1 25zdt @4,1 -6tdxr @10h,3 @c,1 xr1ph4 i -1fpdlv6k7 2bc47sgzk r o6p6ulfuvgn \
1jtgsc2x6874 10 8tgauv3zl 33mxko5ucge8 19 1eqm42hh1yzvx2e0a1znip6309vopspcf 3qyiepzykqe8guvdrjen6o15m1own7y1og j 2bekyh3yf8tz3n wt11xnwgujjb4 s \
1u5r0djpygf6qhusp lz1r0ps661cqmz28 11 -b34d3thbua1lhc41 63qhi75tpodjedqm8 1a -1dgbncu2nd0dxesyeenyoi12ej60qdkz82knxtt \
4fdtivhqt9n9orf2zpo2wlrj5ta2ry7uiavmi2o t 3mnfvb87xdds00fluvgenqb 83orziuczjz9z7so7p7kz4eo 12 -6cq2mcuigmagvlocrh35s335 14ifvxm7sxrwdw2zd2i1wvm1c 1b \
11q22x3ct27cyr99tbyk5iivkf5x9sxqz6zi7fmykeuny7 2g5m2dmokh72wrn5f3lghyi5culu51tjx5wnji6szc74vc 1k -7q1m4kgf1ojq7vanobnk i58d51gnbq21xqr8plqb 13 \
-12qs57dswjgkaow9uqdxik7reebho2e3pez6d ckrtktzasm0zetelj939bb2ouhewf8cw34xvb 1c 1hxbi7o9nfas6b3y8sczpl10ujtrvq77uqa83b5kr2tg3aqm4suxyddzds \
26tigp0qwkr2zp8fpv8nmch6f1ho6xr218bp0we87a9yaxq6m78jfddrg7 1l xwuzh9ssgdudp6dbm3wfxfr5h9r2eoy17uo 2ijyprlgk4elhd2x3um929exrp2za8vdm86rv 23 \
-2569g4zvf07hhaa9rdc61ahsyrue52cehz8qo 0 1d -txdcz4e9figk6958wu9rmz381ts4cpzor57lbbwf87bmbpvroer8qorgf8k573ykc8t4p \
803nolfjqmdpuf0s4bxnu0g3lcuvf0c1355xuyi7in69ko9jo2ocsvbnpvu437gdmuwx8e 1m -40sy1qnfre2ytp58zuit22ojn44adtp4o1vqxtfti6r0snko \
x3kvm9ao6vt4k4eu8hthtq3arsyghp105cuxt8q4iceikkdz 24 -29326varg1lfzphk6hipt90pzncei15upg9o8tbrwlf21v9s 0 1n \
ghbjde63p01l6arhs7ztp3iyjmovnet7lbc57opg2ctv0lewnqf8c7inhdshxvjl0uhikvst3faq06e3me3rjxv49u81d20t53sias64g0 \
188xf2m4swz4gul38uw1cetsx2kzffw14o4b25r87w16lov9rinr9vi8wx9bjoyiy99cpzp3zbzm24qln34meof9lx8uf6c75a95cyikk3h 1w \
-uf363pat0kyu8v0u0cme855usrpxqd4d1bjkwsau6qexpvwzfrekx39h50n13300oizu4tbb1odndzys3a1h2c3d108qjt1keck9gdfthc 0 25 \
-ph1gdlnitkb1mpa8bcocgu41kmzohu9xcmfnxkgys8ymybb6o5mxdxdx9wh7rtoom1cl5vubunkq6mx5sl9285orgmjwoahvaeapz40 0 1x \
-1lyzgfypiobnmwos6u70xt843tax3h4usu2ra16z4ayb08gzrm21kay3vihy1ikeooyk02hlg0pflul9nvmstoaesepxcu7zrpwy1du7nvlf4wmxkr \
1yg86ei75azexqoowfuwt0r55e7hcnorcs7bdhxhw8a5hx47cqljpl2liftb79mjycork038gfu3poleap94j3mum60cnxednpx4c12u0yzsnh9kxk 26 \
1hg3bxe13odrey0hmscams55zdm9scxrbdngbo6dz2k9s1nknbogxh0exi0uurqk7641efz9l33u2a2bebsleox9pbg11sz183fb9oqxcr9ierhix \
1relrd1z8dhh1kf0t72mbpvmmusc0lbhf3s6my4y3t1xqxel0nxsjfd4ylfkvqnwcx0ossvplzuoxwxno14m2sgyr5epsqgjhqxep865f9w7sbxtn 27 \
-bldwa09eovf617gbil0zik1lzuh7evjewt3ajyf6048a6nij8zdtjgovqvawlgkhf5hrqjhppy10764vl3bzufdawultmasgm9k9svyx4p3cw2udscf48aw8 \
l7lijlzw21ajkm9x5kq9czeuhvdra4g7alxyt8wbkba84nwdujyrkwl8als0gyffo0f0rzmbv6j687eyukh0vjv1k4acmunmj025yq5ccjsanpy3i9bvvs1v 47vpon @wt,1 13uy7xis3wsf \
fi6nvct7q9z4 1ifp3f4dxz665t89q4t6x 9awtvvpesoeg24fb1smww @11,1 ueditogqujrfowqi7y57d122zx16o8zceboqo @u,1 \
ad9brg74sx6z8wz4tqx45bybatfuts6qv3zl6r5ppobjo3egw @q,1 \
gesdq2bd7bj8mjqt49ed2m2tbmmzi7nbdu1bm44goex94lwlmwrrrkw0sv5339659wftfzfhyadzuk8fh3am2dr4b79jiprn594wxx83vuo \
5a7ta35xp4gf4p92fl7uz5mvwkd01ryg9bcjwueubf5t8s7r1ztdma3evsaqn7zp2r22een4tzk2tqsz03du8dew9g85e7dmh8s83oig9toncztgx \
47a1mf2k6dsk021cszo2hjwjpecfzn9abhcyawlznbkwm3otx6p3qowewp0nsd6soy9w7b1mrdzf0ooiuw23ovgh0gtngvaka8vg08t3oftksdtivada8 \
5awdmwhz0ibmw5khae6kc8upmguftj41tnhhpb82w2tk15z3gmzow85b2ng048lux03r6zwkysmsk1uqpn497vyre12l5pnwmr0jhojc34y2nxhivkbyyy0gr \
ev92c4j05i3ap7rtm59opadeurqqak1ri4vrkvaoppuime920fjwht9hsz0xkmej3vl994se6cdq9now0lnj7cdtg4hngeafmnkqoqbny8asu7207g1pvbwfc6d4w \
3bqivdyow2cch4a0l3jzypqdvhpbfnsrd38348eyfp248d6qw8nash7czbyw0g8he1ybc45p69wds66cwhn4untlhgamvboxymkvoqgl1ut8q8nxo4c47t1cm7ntirb \
822memjynw9lp77lgxqnl1q76qbxtw7xn1r67xi3lriiwmqsxotqgd8aaa1rsgi1p2fyqdp26bnn0z7dio0g0ufufdl5nh6j6y6iu3dqfjoijvs7lokpi31jj5ju1vqq6ww @9e,4 @s0,4 -7ykwv \
@31,1 1dxc63 @1o3,5 @s0,4 66pu5 @c,1 5q3xbb @4,1 @9k,2 @s0,4 @9o,2 @8,2 @9q,e 2dtxq668xif18l7hb 1uraad7sbfgklg4xs @9q,4 @1zi,6 @s0,4 7v 8w @1o3,4 1z 0 \
@1o3,3 kdw8cx @92,2 2v 0 4 45xrd @2r,1 2 e7k25 @10t,4 @10k,4 5witd @i,2 xigjf 0 1 21ld @1as,2 5k605 @ab,2 21709 @1b4,2 g9k1n @f,1 b 2eih8j 0 1 atgex @9,2 \
@1o3,e 8 @17m,7 @197,2 5 @10e,2 44ud7k @10t,2 f @18g,2 3 @c,2 @2ag,h 16 @1p6,9 @8w,6 4 @8z,5 p 0 1 anj0t4 0 1 5vug1t 0 @1p9,4 a @a8,b @1k9,k h 1 gjdgxn \
@c,7 @u0,6 11 0 1 3b2oz1 3b2ozj 1 n @l,2 @u0,k @3,3 3m9siv @5k,1 -2dtwq1 @4p,1 -kuatn @56,1 173e9x @4,1 9m62r 0 1jj09 @a,1 -2k91h @8,1 k 9 @c,1 gvlnbz i \
-17317bskj 15o90a074 r 2gr0tctdsmz rwv0j79bgu8 j 3wopbkou7 38yh1d0jk0 s -837pjqtpl1z 3mk9h6yh186io t 15eh45foc389raauiozel 2n7qdi4jqrr6isy4lrbhm 12 \
-254w2g7098x5iww00 sfik2ci1kyj1zkcfd 1k -7gtye1r4lb0j7vuo0 0 13 -qugk3piohj1k7tc4rwy967zbuo3a7ls0 ktr2iy6wga5gcnh4f6ltb0d7ztcz1yj21 1l \
5gqb7q290yprvd4vs95n60rs2f2sx14w0 0 23 -80s1wgkecmgltq5uygv1nnei4cvbap91c 0 1d -3ey39wemwy0k12qpo2w8lag5hyp0ti48pzq0jd \
c34oms8hp0amh7vuojsbyo26ged0rr7xkddkrw 1m -234bb9duprpu603ml1hpr5zpvqg7ufzgncw00 lr8fjetonexiuzsj86tec03x7x1u6rea0o2u7 24 \
-spnkapanl7n8fxejfjg4avpb1re8t2yp0qo0 0 1n -2a4f4ah46wf1s0di9qeqi5s3i2eixusvwarzg47pc0 2yr3pp8tkv1f05wibhovtweljdd8q7afisgf25d5nr5 1w \
-3qet6m8mlrlz28wasb6vx6ork31n9gnbfb3mn0imfqw 8w9b53qgql490hpiyh2nhp7sm43q6lvakdd96g3gz9f 25 -3t9p2we9bktc8xusxlswtmumzqakbthcts693r55ezs 0 1x \
-7tbsx4b3cpesbj0brro5r8jgyljmn2s9qqsqvma1ukelylg6ksrk 8omk8pn2ct6uf5kzjvihas69k9ijyi6832b8kmmii408xzybla31 26 \
8npeaimkusoxzghf2qrdsax4ttk4f2rxvay5h1al2vwa4hcg2dc0 0 27 -8jtk0xrcnejheg584ctt03xln36pgk0usdsd0348h0vae6ltsam7kaxj5xs \
fs5hnly0pm8njrohlljs69uxcqgntx93hs1drcm4t9890j2xr0aos8y6atv @1m,1 @1x,1 5x5l5g9 yw2ro02nc1s @18,1 3onyn3lc6jkq5ze9s0 @14,1 \
679qy9ctabnuxvy2qbldp1jzhujh8zcpog @u,1 h7z5bbwgkhy7htjbefbuoct63j3vlvmvjg120w @n,1 5jw98jtkw43in65htdlv844v49cvavqd3rvt7zl1jy0w @j,1 \
r19pqydduajmx4ayq5rv0mkd65h401jchfhmfh08qyd0s6xjink74 @f,1 13l44rufg9g9ydnhfzs1xt62haxz4ur8d0x18bv1a0stutrtr507bbbajiz3ne2o \
ab4qjt7owj7j8ssvycz1y490qfr3w0sbb8zeid5fdg3j1k6ri6s6jkdl3lmjmi0m5l nzb7f63s3654xvcilrk93nbn5v9k7nut5vq8pplizlq7z9byf2jkoovp088g4wb0ria134 @2a1,4 @1ay,2 \
@t9,2 -6huv5 @8p,1 1rijn 4ng5w @kj,4 @k7,2 1lt1bn 0 1wn8lv @g,1 62sie1 @g,1 @2a1,4 2rml65 @tf,3 @12j,2 8rv97 ilsnk -7epv23 @e,1 -1hw8ez @8d,1 @t9,8 \
e8nraqvv7m3ypf2x 8i1w5uqtvfg3e7sw @t9,2 5kugs9 @18,1 @a7,4 @ah,4 31 @1li,3 @1lc,4 3k 0 @k1,3 63dvn1 @11h,2 @12h,2 3 1 0 1 jtyt @cp,1 2 4fg19d @kd,5 3pfn \
@1lx,5 4v0bn @c,2 p4lr9 0 1 bhv1t @at,2 rvhsd 0 1 tftfv 0 1 tfuo5 0 7 g6wz7 0 4 n0eof @bh,2 iei5r @u,3 @aq,d 3 @rx,6 d 0 1 28 @k4,2 gjdgqh @c,2 h @6,2 6 \
0 1 7 @9,2 @9b,6 @ks,7 @19,6 @28j,m @3,i g 1 gjdgxy @43,4 @3,7 89oqgz @21b,a t 0 1 4y3eql 0 1 3blbmo 0 1 12 0 1 r @10,1 1 7 @r,2 9 @6,2 3 @6,2 5 @6,2 2 \
@6,2 3 @c,3 @1c,5 @1o,a @i,2 @36,12 @3,f 4 1 gjdgxu 1 1 89oqgx @3c,4 5 0 1 j 0 1 5igh8v 5ighna 1 ct 0 1 8 2r88tn @208,5 @o,2 7 @u,2 @o,3 2 @9,2 1 @o,2 \
@13,3 @1l,a @1i,3 @2u,17 sqdehj @95,1 -dnnof @9d,1 1xiofr @a0,1 3cazx tro8w 1gsmr @ue,1 1qa3x @9i,1 -4pr99 @q7,3 @c,1 vaf177 i -cvnky8s7 fg979bwg r \
rnuf77nm43r 2vhrzndqpbsw 10 d2ymskfh 56aedroqgsg 19 49c6ftql031953suzyvqfs1a7d24gm0bx bamddxesupkznvap8jztniqlk8836v0a9s j d2klwmpqprzob 4qghy4egsmn0g s \
zs7qoqghok438xo8d d7pua8ugdbd14n6dc 11 -fa0t2u6flg2ssv 36679nq11r7g3zsw 1a -3pdlk5t42fwc22hb20pxi5zlo73ukrh87pi148b \
adtam4ulghh7l2u0e38hsy2k54pbm3kkexcok5c t 7pnxggc8ngq5axkbr1lne6v 7oazbwkr7dmhfwyqxagllcq4 12 -4gytrrinijhx0c7rn38h87 13sd5ghyqemtl0fddpzidfy 1b \
20j3lwbngw55s8xmg1c6cvfh3wnsh4o7yc3a5enns9rauv 614864cao2bxlkqpzsl3b160nkmuiurn8orwe2903hyoby 1k -39idn79k0lz4c62vta80 890jslbsr9t96mc0htvv 13 \
-ad168zbx6tgyb01zh65gcanjrhstaljhcqpr 1e73007yupus4uuw78zp8p1iq8efhvib3zw2h 1c bcej7o2p7kubdh26pm2axcr5whgkvqsjao66jum3161c6oegsyd125zw8w \
frzsp3v0459yg06x5n0uh94x38houe80uxzcrbt96198t0olczs7gmpk7t 1l 1ty9bko1evij49avzf7vmga6y3ebi5uo4qo0 @6,1 23 -18lqk1zxw6cyxtctwo1d33sgdrn2ehc9a6y2o 0 1d \
1xhe8m65ej6vr9ztb3y0h26yy0d3otjqnlo7w1qd2dqw0xhiz0c4p93py9qki5bmnhgwp2 2arskuyq44mosnv6kslaokp2fmrc9aali1ivz1107m8fbby28l141xyloj2its37i5t5emj 1m \
-dencgguilxx19gf2zb1ivuckysenoj448flv1y7benhrva0 23ubd4un118q7fuqi5qgjgr92mebml0pbqnuvgyau0947mcn 24 -hn47woewjd5iz5yjxy8jp9gx6nhwn6ik6suh0dq8g6x8s80 0 \
1n iv1vmqb0jn7w9aytd3s6c5tgmb8eb7aw2zg19iqn1s9frvjimjyyemansrdfnshu4kv838h3un1o88h1zugxav6lm4ufrvgitj5404z3eo",
  "19qjzg38xie72gbbjenahrzznscy7li4ok13pdgft5vpqx9q2ek0wk81gfm2o1i9h9lle6joxegnn0h14uyz6ggwo7zf41hs0ajn85gvzq7 1w \
-2r6c6o328k7v6l3rc3mr7b5cy3eq2kjkwbs6hv9z4iklkf40akhndokwir01r50q7qn7wz3vqhdnzblsbxsp9lr0gfgb0d3j87gzysc660w \
3t7nyc9qsj6l7cxym7xvhbzyzd2umsie1o3b44dbfhn58rt677o2poo4dau804isfsss6jn2s7dyx1f3ekwxjdeq0ny9c4hc0vmxogenz6l 25 \
-2ewjslotvsqao83lhkngiel8e7h0iniba3h9k8epbuafkdrzny84v5tnpoji71kodydwqex6c9oq47x4521aq94069syv0zq6ilypc74 0 1x \
-56l23668v24jqa4ibfgivppqib59xsjvo9pkpa2hjpz9qzp2ciwdz9yj6a9w0qfns3myug4bfcvacrdvrr4nm55sdbb8gpp4a05l96guxdkxub13v5 \
6gkiilpckgfmiprbuyb201kt62gwhp1n6pun6fygy9fgzfli2osdxyv4e05g1xbzkrge6vpzlc4dqzea5y7doxw9koegtiw3a4tiv8n4muc2denod8 26 \
1bsxl8joxa7wdpwtc768g4v0inr124qh8igj6f6k4qdy5jqk8uya7jtgvzxiaimzlnufybvmls5fhgx14yh6pf4tofr9ocnuf4gjtinw8wl7e2hiyc \
1m54mnfc543wmoftyqkri0e7aim84f9esognslzm8kcv8uwdio73hhps3i1d0hbzw6v3jpxhwc13fqukjhjuf8h2e63m7dq0tj7dpt5s5pl0lcnx3b 27 \
-2pu7hzr18aaaag6jsghkkjfxhsq2x3b8ffoxe4aji5tg4ul3nwoqdpmp4gnpztx5bettzdapmy7vmsnh4djl7jt26are56vd5o1uz3aczknja7gr7sv9dr3zk \
575aev5a7spw18rneq3d6zlo3r520uhntsnytx53w2m0s7qfo4k8x8c0dyuvw5xqpsutqsdh4gp9ldms7fepvj3ifmm91bcsbg30l5feqwzeiq46iw75pims5 @24,1 @29,1 76vt23j9ra3 \
3ld7zk86dnr4 @18,1 12o4rumhuh0a0pb5e2vwg @11,1 llhtcpj6unuree3kqmoedh1a9i0kj6qqzec5c @u,1 15dqcxut8d08jdmp1a4huztk5hh3qd6d78yz8mdxwea8746bk @n,1 \
1muaafsi1s0nsqwnh6one4wwj0hvhnwg995d0mn84w1eq3txt4s2iv91y5x0lwritvfiwx8a24wyp8pa2fla49nunlp8jar4q3omb0bgjv28 @g,1 \
17fpw4uwcis3heelbsx6bgl4zwktzh20ndpsq7xxi19ost99punuhequ9jhempx21zsjtd2pjs1jla6oxhawrlmhl0pf4vgmrl78m7eeus6c2skmypf3wg @f,1 \
eq34qsybs3ejv25wiyqhusnpev5zi4j36b6nr2nwbkca0pzn13bjjuypulso06d9nt1xjdb2eoefzcv6dxexuruf3ysabvk7ssk745at48vfm4ieo9vet4il0bsao \
5f485cw7hd9v2rbhud6tv2p8sd109z8py22yzns41hbzzcjeiwiu2sxfv0uszyhmx7zfvgush5ywvbkf5ypbzuyn9j9wvetdnp6b131v4ep113iagjqjo0kce74sg1db \
d5y96lr00klz482cmnnlg33dj3l7imrhdbyz6r897eo7z2ctvbj0or97hhj9s4hvh6a84fy73yzqky3nglc58uxpdmy98hki2uupz7xjy81arp5hcelgmwqbjcli2k2bz94w @fq,6 @1qo,2 -f56w3 \
@ew,1 w1nb1 @2pr,5 @zx,4 -b9kd 9awbs 6rsq9b @c,1 @2pr,8 @fq,2 3iir9h @c,1 @fq,4 @q7,8 1nlwu7a6einak9ujn 15q1xh9d755uvel34 @q7,2 30q8v1 @e,1 @fg,4 @q9,4 \
@1qo,4 @c,2 e p 2b 2 bn53gp @zi,4 3 1j65b @fh,3 @fz,2 2heam7 @pd,2 @2ej,2 6 akpr tro8w @i,3 4 2timh @ez,2 zmod @1iv,2 bg2pz @u,2 v1ig3 0 1 12ie7p 0 1 \
j971f @100,2 am2jx 0 4 lo7n3 @fn,2 2eowvp @13,2 3 0 @1ia,c 4 1 gjdgxr @9,4 @oa,4 5ighn9 @p4,4 g3a6n g3a6r 1 21 @i,2 5 @c,2 7 @6,2 4 @x,3 @9,2 2 @9,2 \
@29a,q q @2q0,f c @9,2 5481gd 0 1 35goz1 0 1 v @f,2 @2q0,15 @3,3 @2q3,5 @34h,5 37oedp @ts,2 187ygl @ty,2 7 @1uu,6 @2q6,m @3,3 bkvueh @5t,1 -sjmap @5m,1 \
73xh67 0 64c7f @bx,1 ixgbl @6,1 bwa1 ntc74 -9idfj @bz,3 @c,1 1f4x2qk i -echl2nl1 vkdb0u4g r 6moemrxxd2n akkfz9e6f0g 10 -5gej88529 l54vyiscu0w 19 \
ali1hphm88ckqwjkbo9srq4odu6ixsfrr igjogubpmxyhxkeestymib85iawp4n3pq8 j 4bnsouffaly1vv 1yrsx33il3ghr4 s 9olwagmcqpp6jhr3n 3ai9r1dbdt7dnenvk 11 \
-1qqb978wc84fs9l9 1beiatciybojuyny8 1a -g8810on65yyumdv3y4pko5ubgvpcqzcbqiumgs9 15dy7hwn6rz96dv3q1skbaxhvg25gwxn5c9blwjk t uueeuwfbp73qxwuptmqldb \
1qi7twey9tc3puxwta9dyyes 12 -8j8fqcyde83b1142oj6yx1b 1e069iqd0ngvrvybumlwryq8 1b 2gawahdchignqsgtjxq2faobgjz75yxiczlcqbwe3l4pvx \
5ggs71jkyelh19413x0dqtwtdjpjj45tk1iimkvhyfpamg 1k -c0di0gvmnvbofoaoaubk rzv7nwpdnt5163xzzdxf 13 -fsznr0qpsqzyj4c6jp4rv18lov6rmcf6vqb \
7en5p4zhmu4lhocyhb5mg343izqxyynzydrg 1c cszz48l2635vq2tkpskrzw5bmgspx6uamvi3cyq1h9y0isvoxp9vludz0 \
kyahbii5goz3q5cfccrwfv9djf4gzhwervbl9jog2cal1d17u73qy03ij 1l ln45jqo440mfgnx9quqw1vvdq8ybf00t8g 1unsfa8vepj5df38mbsem0s0vqxqhqnzzlfv 23 \
-1h766q0ypxvlihcy2g2a29rd57tntg222ubk 0 1d -3xiix3jpmt1dgq5rarf99g2uwrjfwii6g89ls641km6z5f3mniul34z4dzn9g57uo6py7 \
w2eghm1qo2grllezdg22jlrkxx3o3o2y5lg2b72sf1t19a5gsgqih4alrlwebwfndixiy 1m -b675kq3fe6l7ghld5icumzop0twlbivw5jluz7tecve3w0 \
21gdm7a00q72dwe5e0168wv2hm4hv1x96ir3wtblh0sh8yt 24 -4q91w4z43nue0wnf4xmk9j7h3m3ru1gjxpt31la0nkc5ry 0 1n \
43f83n9lbuhlk2toxhzvclncrlb5gmhegmcfejr2xv0nmib7uz22o36a56eebif0vvfx6qsemh9demh3hsz8g4v5hrohk15yih40vxd6o \
b3t3wcay7qcsi88zji9kka06m6rpt73b0qfumtn2sgopxy6yf5n78o3pg411nlhvqroaxvpf3seh146ghrdk2s8lfr8wrnlfnhotkbvcv 1w \
-1hhfgpbwj2uigml6kx5aqvkfb5jhrdts9c6544hytw9d6jz2711joglld0v8zbx73cfyokt8ts0j8044lewo8vxwsi2iw0xesoabmozthc \
25qnrae4ni4hjjlqwsjuzxy1abbe0odn5552yfrhjj8t1lncoy3ieoopy4s7bl6h67dq4l5xxqitb7t97gbmwjho62aqddl61kftqyb3i1 25 \
-10zwm6b7jnkfu8hdt2v5ke770kw9pr5ef6snafcnbslr5c4dxtubx3v0yf9ok77v6vygtyaerlrrf48c1miigty2boz2qffu2i23p4w 0 1x \
-20ytqf2eka5gkfxo47b24ovqyqpdhqyih8k2hpnxco9bhcuq8toik2h67w27hpiiippizw6ebw05ilhxtq80giefpgd672qa18dzjh462nyh3w1fr \
2hqz2zxl9ne7j1d0kefvrqu9ghhnjyy702vn4gmui7px9j9xekejovtfav6b3kv0zkhdchufrkmha79uvw3kp4qxiat7d5rnhgvsli09db7f2zerq 26 \
10gqzj7gddpgad64ksd1ga3n3nyd3wk8nhrd6yrqdm18avq3fw7acvopyzkzb7s16vihruejxiymp69rs3lglwnlwo7j6zdm6dsgrgsl4fqq8lmmi \
18vhjhysmtp3rioia77xvvf4q8qtrzh3i1ftk8bf93uymrmypa79ufwpnfl5jsfihs8oo8x7vsb8n3mxfy1sckdgr5elokvtqqfwar04onlpjhpdv 27 \
-11wacilm27cr2inxfp15x9awc4nyuwu5mk4jhjtoh7d7qi87ej55i1qcihvcneuhak3jsan651jyumrl50qddrcywn49dbe9wcz5jngnu720i6g53r5dx0qv \
1ywvbykdajt1vwtsbqwr7gxcuo4gzajjp5zak75x9yvwqllwdzxx3qqwkgd18gmq0fmyado2hai8zgbwaciu8nxykjnpwhgooju6chy6iy8yf4rw7n7155g7 cs89on @2l,1 36nfvzz7seyn \
1azev0pr0ipz4 @18,1 50mgxpchyqnpad53z3im8 @11,1 ibkkvymaox4v8gz9ntwke4cy9n806g0qla0w @u,1 rh6az5xzqhsni384n5g2f4xvudxp6mjxaq36bqe0u47sxkw @n,1 \
sht0pa3xrykge2itsn9y6bvsz5xfdm5mfhlfqlmav1no9kv6e2ltvuoixd8noslt0m7juw1etqw5gzuhepzza5351kze55ryrsl54avq4g @g,1 \
166s1loe3zjnfjtgdnpajrzmp25aik6vhq13vhjkhxqgvb3g9ra8yraabue4olnusbfrr8jx73x48mesg70hv6boa9ji06rak29jh3e5eu7a63uf5u800 \
5wqlzvp3vnf5nqhcz8q9mes2k0dexvmn3hxvolhrtwnq7stp5ztrb88ppd33pdw61awuv507fviqyczov1kipztvpmz5pge21nij1hujkuqv9ebomxl3fgcl \
gkn01c9nns01vsand8fbaa2u9m59owhiavbxnuei6czresw5rx9f8zxmyodmewham95yktiaufnf1ixmo413ck8npj284qdo7emu1e8oigbmxpn9b8yg1955fvnk \
idajmiijynuaoz4a01a0ya7b5xg77oghrgan2bbhjuge9vqovbebap9haw87ar5h3hlcnimkksxzpq8o7x9op09isilxwgro89415utt806a7yfpb21dqnm60sxtxl \
18wajag9hs3gf30wsoq37l8cxq6ukrnexwp40i3yc7zs5z1z8xe3u2mt4fxikij9eyx9jtiq5drrltmn88sgrkouozdw3bun0k8ne7le83uq4hxuit32h859dp4ruepnlkw @126,4 -e1ml01 @2v,1 \
-o88h7 @9t,1 -ruvk3 @4,1 5566l @37,1 @1u6,4 -cq2p5l @8,1 -6veu1 tro8w 1t01fl @4,1 1rljwv @1ks,3 @2q9,4 @bx,2 @c1,2 @bz,e cat29lddym455r4lf @1bw,3 @bz,2 \
@2cz,4 97 b4 97 0 2j @c5,3 kx 0 1b 2s 35 0 @1u6,3 8nb55z @b8,2 2t 0 4 hk04z @9,2 3guzf7 @9,2 2zksl @1u6,5 68p2p @9,2 7lksf @be,2 2kxa7 @ck,2 el7b @2q0,2 \
ark25 @6,2 lj44z @126,2 js3ej @f,2 2745ux @1u6,5 2zkpt @bw,d @2ed,5 @9,3 @10,2 @2nx,6 b @6,2 @32k,2 1 gjdfnl @6,2 8d @c,2 9 @o,3 @2si,2 @2of,3 @2nr,9 \
@2no,z @3,6 c 1 0 a @i,d @2qo,9 @20,2 7 @6,2 3 @6,2 d @i,2 2h @9,2 4lx4nh @6,2 7bj7d1 @6,2 d @h2,2 x @6,2 h 0 @db,4 @352,4 @2qu,l @39,p 5 @hb,9 @gq,4 0 1 \
h @f,2 2h 0 1 gjdgrk @9,3 @f,2 @c,3 1 1u5hvr 1 5 @hk,11 @3,9 1j74yn @3k,1 -9lybh @41,1 -e3c21 @3l,1 4dbyb @ba,1 26e1j @4,1 295uz @3i,1 -86emn @1yx,3 \
-s6o42 9v42fb i -1vz8llp9 2fok5k1s r zi1qt7kykj 39gi2m7fyf4 j 6zwfqw9n 3equunaao s -pygubw9chen1 pdhx0ch9nivpc t 78oir2r05pno4dqrybe7 \
bx32w7kgie3zale7aoc8 12 -2xlb7iz273monpc 1a4hnmtcan6izfez 1k -a8ie147saityww0 0 13 48cg8bqb9c599sg0dfyoypvmjlisjdog cbs0k1r1st5y0noor61i94eo10sfaov69 1l \
xaftq4atzck0kksamkqve01jpxd4f8cg 43xc6ol0llpzc7w8920i31gw0c9h3kae3 23 -4gnwezc7n1tr8arbxczvjrn7g1tnwbchs @6,1 1d -24xvf4vb108d3faupy1z9tpti9x55o9qgcc8u9 \
6gz46kcwutyq2mmejhylnxv7g4igqck5y5ng3b 1m -pzz3dw10qc1g9l4ygizoa9tpy05zxgicv9edc 0 24 6m7n03dt4ikkzkatniils472km9p5ktvlo1s \
c9fdlww1mf39m16g6mnvkq9v5x6kc127hclot 1n -9jn6yx9ig9vo2hrq5otnbguhc6iho18qgvmkd2neo bm048102a9gmlogh2022snsvs6map0wtvhv80e3bbz 1w \
-4xpvk0joa54i5fs99t02xpywh01d3hgiydjaj7rhgg 0 25 -2dt4gragbj8eyh7y6u71vd58ep3ycje28e8wholkual 5he1zsh12uguo8js1y0zbj8n0b4j1tfi3vfqs6nkcnj 1x \
-cby2site5hknis5hwl8ry1x6478bgap1nwkovd7ly4hnlwg1log e15uc4x9rgb410egoijril2io1piq04bingyjgtkgezolllgakf 26 \
2a4azxi61syawnj5nwe65gdtb4vzx3q6jegmodr0z69q6x0vnsow 27il3wrwjbkeytq9yix3zxbe9s9om3coh9p03qbbjx0y7eedkbvp 27 \
-2m0pegkmsyl0prbdm4drwo2itzdebmjh9rpeluw2bvz27q0qdj4t2cfteyo 4tgocw5znget1l068gxufgomlxiccai6t1fy8z1ejgmmacfab0iq7heishh @1m,1 @1r,1 rm8qp1f 4j4x3muc5szk \
@18,1 5khrcdelrtvehxxc @y,1 2hfqsg852przoq593lcbekva1i9uns4ykg @x,1 5nva34e9x41ea5xyon5q22pbyy7yz2db3ayxz40 @k,1 \
2z0zkf83u0ynllqkj69hsqipf7qo2sez8cnmvvm1ffnk @j,1 11d1hzdzyxy3qnbnkw0u7wtqsxp72bzw2a0z6csukezoguxu7i03k \
a7c0raxv0yr4btnnsixjyv3g4372u9jgj568zxyqk1bwdfq0nbou353811 qnhvkamx5soh3jan4qj624db28xzdq5dzhudo34a1wl063g9czuhe60nhvlbeo \
3uwq3e17u309rgpudsnyn1jaqqu02np3crkjbwnwalgxn2za10anx01src0pn2jbjcp 8n632cag8bvk4xiplmcxamuoplncneiygvfiwlof94e74qbbli9ywjtx3i3es3sba8gvk00 @py,4 -3tm87p \
@2h,1 2kbfjp @o,1 -bp8i5 0 91jop ntc74 @eb,4 @348,2 7tf6r tro8w camjf @33,1 1ap1ov @31,1 @dx,2 2cjd 0 3ax4n ilsnk @e5,2 c5i9 0 1pdk2n @3j,1 -kq3ud ntc74 \
-5fqz0f @3d,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 8mi8zkfoy180wqxtp \
549m2c942qd9avbi8 pw5sillrohzracxp @7,1 setj5j @1yx,3 kx 0 @dz,4 1h 2s @a,4 31 5k 2u 2 dfcjed @py,5 @7n,3 3 0 2 c3o4mv 0 @c,3 6 3auyf @3fp,5 1oc4b @8t,2 \
52z6j @9b,2 9dinp @o,2 2azm5 @1q4,2 tpksl @6,2 5xxbb @f,1 7 9cmxr @1py,2 15kkdx @r,2 gmp6t @2gy,2 @3ql,i @1ft,3 b @9,2 t @9,2 gjdgt7 @6,2 15 0 @ma,4 \
@mm,3 @l,3 @2q3,a @3,3 @mj,j @3,9 o @103,a @11r,5 1 @11f,2 7 @9,2 1 dugau 1 b1 @6,2 5ighe1 @119,2 l 0 1 a @9,2 b @10,2 7 0 @11u,k @11r,14 a @2cz,6 5 0 \
@3u6,4 6zi5ov 0 1 9jvb67 0 @3is,7 @33z,15 @3,3 3n1r2v @75,1 -34a4p tro8w 2yv6qt @7f,1 24fcd ntc74 1cfxh @7y,1 afgl @ab,1 -88prv @rj,3 @c,1 150rsca i \
-2xjnkhw7 52bfhykg r 3fvfka45baf 6s8bgnsxpts 10 2mdq8iwg09 4plrykj3exog 19 7qfqhudkzy9aigo9d8441yrymhqvqw8fr nizk1cbdb1vhuwbfuupuz5nu0buz9s5n28 j \
5e16zvc3xhbap 1l30ss612ljfk s xft5hklt7dnm7uvg5 8umdo1i8kvwfpudxc 11 -lms8n7vc6xiuaop 4320rpm9hy3w6e0w 1a -38sc8xbpc98mwczkdr9cip3v33oqn587u5eus29 \
7d6ynknfik3rs57wil2r4xwmwewsk8js6x8ycxs t -h26x67a9vi1788o1l80eov 3pzgz73lq7870a2vqwuyxpuo 12 -rw4mtjetin2s0bv9lhvt0p xhv8srwfjt1r2ipxq7qqfgo 1b \
1rrduhpzchlposp1728e3pds3te499h3erjs05o7oo2k9 5kqd00o9n2zovf4l660g8ahmvgztf0991kg7j263x865s 1k -1lb80krh2j0oe6vez28 3lmid4fjizwj892qixx 13 \
1xt7h22jmwm1sy92yr3r1r6p7fupzprairng jtq0afy3cfvdgp6lkmk1mhp3wmjwicv0qwa3 1c ve1cs7o99tkxxoxcogofqt7j12n9cngyf0g72cc0reo1786ma9nb2pi00 \
1nejs0kcubcwh4g1yvao15lwm40uv9xldooocem03pwii7xi4esxddq8y1 1l -26oti6tykn442fez5gky6l5fz4eo59dxcsg @6,1 23 -5c9wl3c2acat9d710s7h1xtj1m9itv2qeark \
6lwo3hbd45aghke76viojhwdavimu4ac8yrd 1d -286k7q31aqewzev8f0qn8tm05xefxm3zm7t5ygd6p1lytksl36jlluyfujn2g1mq0d38kap9 \
5urqncx7kuszxrom97iwyeq0d0zhyd8zol6x2ofzo8ser5w4g6dttk05ny0j9a18w5flclas 1m -1bopn0wqi9d8mdn3zlwojkcc9jxcdl8qtonndzzh0jlrel0rk \
167elw73bitas492riddooyawqyeo5oet2j41vnkf33q6m8tlt 24 5b2zgn70abazra4ye3lzx0f46ef28j7mudr8ryu1qcx5eex6o 0 1n \
fsjqrbnh658l6fq6g7hdpvnk1ig3pu2jj8c3cbyd68ezmp58arrtjl5b20gjkyiyrxyrypmi6qeecsg5kuvfd0x9h89dfoba33ptfb3p1af4 \
12u14aworqc5fodxzew2q4cvk5k1zpulfa9an0t6bgmls0enrj64iz1lav89ycoqsucmogf8sh88wdswkl4tev0syegz0ita05109kd9dk9d3 1w \
-ssyo3ogwrgbxzuu2161o7hsolse6sfemdmvcqum7xz20903usvv75hqzg0j9l3b1f4mxadfas8bm0xdy33lq2760591lru4n2licyyn4yl8g 0 25 \
-15wi2o3dez2xor8f3vwmk23wcpdjds2vd1xjzmbt1f6y5yz3rcj3cr51do2cyg224ef7pmbztt84pq1ltsksxyaes6m6d82fggcbesowsg 0 1x \
-430zao6p3vu287k61wb3fhu7n6pzo0leiaf6i8zkxq7khrvkgm3y5wn3ubyyyas7gwbom8nm77i5g8fslobd9q55ggvz7yc408qv5k4p9g0w7nkxobp8 \
4yy0f9di3ednmgp5ez70txp168ut7ojkn240g5niwmi4d1xsd3pd92n6hq3cgclipbo86c163dh9hz1qae4ojsd2gl6mji7pri1nrttthougkxp2vnar 26 \
4dwwwmhttg4ych7zl2ocx7jv1wqwnex63kcicnhoa2irxvyxpwm1j4vklfw8vk19evvtjw73wxgx9omzj2tvdmuua5csszr8l1yrsh18cvlahq71escg 0 27 \
-vefh8u0n1cggfhtvlj7zp7ure439vs4nechs1kwn7usk5fy245viw5ibamm8syvdbikvorxp4hobsrr3b2fv771e6a0vply6rsdmeovmf8c3ygnx16g17i5c74 \
1o8f9h7x0wivfa1dx859w9b4wnroem9u3wo2vr2wnux2wejk5bq7fbjtm1mtmvvhgrktmpo09vrlvjyxgamfdgyqm38ox1j94ey8z6hcb64rno4ic9hvnrr4z1t kidw65 @29,1 12j51fevbnjf \
11ou7ok8rbhfk @18,1 nb61x8uulizcsyegdts @y,1 2bs65floy9ccyhdjnoxgjr7zx8evscc02thj4 @u,1 nn8w98cmr95ik9fmu0226m2o4dmpsygf60qituzeoplot10xs0 @q,1 \
knxf89njw5x9v682532qz5455dgtxd9te1rwdj1lpulrmg0uerh6yib2hi9pj2yt4wod7uow190t30qm12b7f2lf6tx5k9u42ovcu09695iww \
1nnc534i14sjvhkdszqc9z8ce2y9qk6ivopc5dvuavi1gcn9gd8gf0vq5wp45g768fw2q40e14hr5zokrgpk6lgctj27ii2kl60jx9xxtwa5iz8cyjrl \
ws6c7qpgaid1g5vpm47eknwlyi6lhnqqvifwtalf20n9zv5dg4m0glzqjvbvwcupk7lksvj6qauyoh8xkm2rbmleu7xa56hx7nymu0grx2mk7op3iu4ny0w @f,1 \
4pxx8g31fs7ixqeva9ymzxjjcrs12bipukhvm9abz171zmzcjdm6qqo4jp1x2ky2r37swl8hekdjbzpke98m0ie60sfjnnhnrsbiecfu1cbfrciet1l01tk1892qqo0 \
40wrds25g904lxxc70cgremmzcs0kc60iyv3s853wmhen0spz2d7mvcydxuif0lgmv7jgusjpgvxap2yzhin3v2eu0niox27hklj2gira0fgn3ua85p9c3vxoupqglkdyd \
9j8021l26k9nkzosx71ye0klal1saqoxhlw2jywf7z4vy2vw5h8f6tlzc4j19hlenscxsqt0q36uvgcf8vwcyoy7hbyi02xbnlgoh6zxs8quzjt5d8chu9tpxhr5uo4bl8jyio @dk,6 -7tf6r tro8w \
-2bm7v5 @q,1 cpub9 @35,1 @dk,6 @3hs,2 qg0yb 0 4rb9mn @1j8,3 @dk,2 0 @23f,3 @dk,2 4vevn9 @g,1 @dk,4 @3hs,8 chj4uez3zsqnjufyx 89i6jiqwqiahcbzsw @3hs,2 \
pijgnn @dk,dt @2z9,4 kx @159,3 38 0 @z6,2 2 w82mj @cq,2 1f @2fw,2 yw8z3 @1fz,2 234vnx 0 1 26tb5 @1ge,2 @dh,3 hy3p @i,2 5odgt @dk,2 4fl8n @db,2 ay1wl 0 1 \
3y0bt @9,2 seh3 ntc74 b 9yu9j @dw,2 fy61f @9,2 @106,3 26t9r @153,f @1dz,9 @1en,5 @1wg,3 f 0 1 1h 0 1 89oqas @f,2 3o 0 1 11 @f,5 4 @c,2 5 @9,2 2 @1g8,5 \
@1x1,18 a 1 gjdgxt b @l,f @3tf,6 4 0 @bw,4 8 0 @2l,4 3 1i4hwj 1 3n @13,1 1 425xa4 0 1 ch7jb7 0 1 c @c,2 2 vc2sb @13,4 c @i,2 @u,3 6 @13,5 @ch,6 @ck,9 \
@cq,k @5i,8 @5f,8 j 0 1 18 @c,2 gjdgqb @9,2 27 0 1 n 0 @1kt,d @22g,a @5c,y 1or1ld @9n,1 -269x1p @8y,1 -5g15h @8o,1 j8dmr @8k,1 1cc5r @8p,1 2xjj evu4g \
-8e5j5 @15c,3 @c,1 28oq4f i -2cftjoj 2nmmykg r j92i29m02br 2quflpo45f5s j almiyo3 5lgmlcn4 s -3uy9e50g8l5r 5s8kp7sf0hssg t fus9czkri7fb2pipt79 \
u6zlrxzq5s0l8ofh9b4 12 -1ushxq9m4hzwg0 t7m7s48f6bkidj 1k -7uebfd4qtlryf4 0 13 ap81n2jrzz5qergi7ihnsfpcxlog 29za60r23d1chjupo3y58cn6dj6o95 1l \
gjfzaj464pm87ur2yprx7vvwykn40 0 23 -v7821ryvpu1fsd83rfqiue2fmz0n4 0 1d -bcp7d5whveytwh9vpr0vwq25j8o9j0h9mq x33i439iov8w0j62pspnt0u01toa5rqc2p 1m \
-4886wqlv5w6psclvo9yw33vucxfiae8bs0 0 24 8cv9avlkt21n876ay1a011z69xgmbffnk 0 1n -l2wq7tht75h0yjf3lkp3y0qgxaekgwbeb834g0 \
nhdrzl2zeswtim5qar6si7xkl6bzampnq7sioub 1w -a25nde6zh41u5wug68zx5tv2224d8bbv1wes4sl 0 25 -adpuzuhj6oj8ora34igztlxjq93kt6h425qay8c 0 1x \
-pdtjja0acefuoho302105yaxgtxtsnpae1ucbd4q1mjj4twrv scl9y4wpyuwsxoz36i7ns9rhf9hcmtetctvhz9qrjl2nskzc8 26 q8g4m3pbmrn4rzrjor5pdwww7ocz1y8ofn2ct11v85uzvx40 \
pij5cq0nddf4fx9z9ge3en6qhc4tdc2j7y35dqrosfd70ivt 27 -19hm4iyt3ek68f90e1a7g2nfbsozz1s5u1fxuka1ilwvxcpevfjxi83s0 \
2d3pgwc3jtbx3hswxgex2gy7pwty0e6rl6lzvwmqyy409mgmhlw2i6gdn @1m,1 @23,1 35blpid ij7fbk9s0lc @18,1 4kj7wt9kb22ax34 @14,1 icoac2izxky6xlkyg2tfs86uplem0w @x,1 \
11nstcs7x4q0fdre2z8ywmgop3cw45vragow @q,1 f76kl2a3nn5zskaou01k692ou5ua8lga1li8rz0g @g,1 28a9phcgsahfj9exbod1d2i40z9w1b16d99lwr38btclww3znk @f,1 \
5zdyzr5af4uqabjw86idjl28k252amk5tehfv1xmdclj1ocjxo3o9my2lfdog huiwpqyxxlpceyjhbwbxxbo2vy9xe018tarfh8ckdwm9ycgg566m1kc36k7n0qd \
14esdntpwli6l7avknimv4y31l167hw69y9we3ga7q18p7txsc1807vzrcx55qbt5bgg @e8,4 @2lh,2 6veu1 tro8w 40sg9 @2h,1 1rgb0l @s,1 @e8,4 @1jb,2 1fknqt @8,1 1qjddh \
@2z,1 1q3eb3 @33,1 @e8,4 3p4oy9 @2ln,3 @e8,2 5jy4v 9awbs -3imran @i,1 -aj21wz @349,9 1zq2xh72kbfr2ub7 15cwk90pfx80gikg @2b0,2 enpe91 @2v7,3 @e8,6 @349,4 \
kx 0 e p 16 2 2xq8vh @3w3,5 lxo1d @1uy,4 6 fukn @44q,3 @e5,2 84ad3 @dz,2 18uo0n 0 1 5g6ul @dn,2 qpj2r @9,2 96qf 4rgu8 1 6dol5 @rm,2 49jv 4ng5w 4 15yixf \
@f,2 2bxa79 @3w9,d @8k,4 @7q,3 89oqgn 0 @d8,4 @2uv,8 17 @s7,7 @2lq,2 f0zu3h @9,2 r6tet @ry,6 @1rp,a w 2 @o7,2 10hag3 0 1 fiw6hf @b2,5 @i,5 ixsxhj @2b,1 \
-2tmer @5f,1 4arbnh @4,1 u2xar @2k,1 bo4f ilsnk 283kt @4,1 -20xvh @4t,1 q 9 @c,1 16jfyoq i -n35bren 11ta6tz4 r gv0ai186h09 z6d3dpfvnr4 10 7y9xuxdx9 \
lzh6m2efacg 19 2vgf0xejd5yh9ea5dwy601ea8jv58vr 5d0i5ulgsmnorlz7fahclpo17h0tn0v8 j 4ifxt3zmdi4hv 1szupee3ok4f4 s p02psd673nyfgrgt 8myggovifr26vngg 11 \
-1huz4xn0yodo8snz 11sfr10tv5ww33h4g 1a -i5xv6s6x075wvszufxp8sc0ilzclpnae8urx 1be7oz1kqbdi9r09ohag4640ax5s6e94mluhe t eqfknjp5rg64t4h2n2clj \
4czxacchb0hs48b6m5k2w18 12 -2ohsce39yps0bt9efq840p 138zbl34br4g122snje0q0b 1b 3p8rfk7tm33yd254harakajqe7xd48scox21o34onweo \
amv3ea3acoxjp5rfo6mzhzphi603qqm2894vt4pxm2kv 1k -1zza0m026uuppfsfoxs 4ork68c1tsaoo1pmnez 13 -74kdy9sauoauw1epjkg0g0l7v7j46wkb",
  "9m8rd487xwtsdce15xsexy5cfso5ayjdt 1c 1k7n3dyuh68ckqa08s8zyia1n94qx161pwc1l3gyuixlbd591f9rb40 2ltgzyhboeh6en476k8qls5qt287x19s7331wartltk91t88sxyk8gd 1l \
ucxs9srf218x8a3r9ngxn96qu532igw @6,1 23 -80j4ealuk4ounwmxoxpz2f5f2j3nnulmo 0 1d -fi8bqqanfg0ww0y95edjr8pgxnlonh7knqb96zrf2s3lhxtcc2yle7ss4h7e1pb8mxo \
2113n9wairu3qrbnc5kkivtxejqw5vrnli6dd8kgfnmpxmdgda12pg5o0wy8lipons47 1m -4f7px9g5yokdujvwo0a58ps6qi7bjyg17rz9te9t6s5q4r \
11fm9kxh8r3ouq74qqxn52vm8r7q6z2pq15vcylsw4akv4v 24 -16u3expipqd2pqtlt657rqftltd7i4sycehogm5kreffpo 0 1n \
bbyx5ths6jlayxgjwi6mlkvyijq7tm5ykkw1ci3bja89ackpf7o2l4sxfdbh0usj4lej8g6mrw30b2suindy8phdld3rjennwnnd6o \
rrrfr47yg2jcb5qe9hnilqp6bax7u0p44c73i758m08j4vtu8wlnyxfhqpan747fp3hixctb3frkdb28w3gzfrrdhdiihtnut10mk5 1w \
-kbu1rm21lufsohahs02upzicjzqoy1inxblk0yjixlue64dn3ead6qvxx79x3j9w1bda9qqaisyqj02bvex74onrqhbq9einod9r40 0 25 \
-fy1cpwfn3wxpibk2e4zc583hrl90w7e0xaenj50zsii71ch284hp8sihh5o22qvq5pmqwoik266j13xhk71drkfveng06m7ssjk 0 1x \
-3mblk5atszp2dj600pbkawokl4hiaip7l16q5m6z6a4xpyo17ocyw54oioalmwzfyfvf5hmmfjffm1axz5r0gc0amu465xfoiq3ovzbexb1a94 \
4kg86vu4bpk5tvyxf6oj36sjwwc3kf223gbt1g3sg9aep6n4k1eimxc71s98ndkworzq5vf3o3dfaj5cjf39frrg09fvmxtz2ggoh85x02x2y5 26 \
3p1690ycadb6ibuzzf7panioxvhzpc8quduenegv0g559qtdz7oxpvtasa6x90pdvw2oq2l2jcajb1xivhqch6yin2numgaz9m5rhdwdiwwl6s 0 27 \
-665f9mvkp9ipdyzbk6owns0q7ikkiojrhs97p61x05njf7nwyse5gdfwhv1k1hfnyolrrl4x0h4mk4bbt2ubw7oqzod985y8ihfk7wgo8kj3ljb0dgyw0 \
c66j513udwa83ev8chdmykfjz2rhc5pr38fw68oe2v20557guaqpnlvwx3s42o5wd26xcdp0nwl062ok0tgw76kafzy0qyn1qbu5xkii1yo8v48bdfbgb 49572h @55,1 214c1kov54mz \
1332jr89n6e4g @18,1 qjh8gpv74eeqdejm5fk @11,1 3ba2fbljbk3p5pv2awy1pf5hel2va1x1q8 @u,1 nwbzbc62fdgo4xigm6rdvkg0cihvn5iil39q1nkivgb8um8 @q,1 \
cl5bzhuteiqpogc7i79wurorhswednwzlsv02e2ag9j6e0vtfs8gogv0o6ciizt2ru9owvneyo0zcb1p2rgxxrnckli9y3hetigbda8 \
dpcoknicz4ohhnws9k1l9kdnqp0ap966aczf4cbdcrv83jxdo47jws0l5crpy4qq2bz6hm9b0a49vlg1m99sbbac0sbmwthx7de1fohr08r8uf \
bpzg4z00i0h9aorqf6zfghpqfberg4fbcnhqwvadklkd260v885mkchw2z527mwl8q000mr8su3li61t2cohotmm82k1t6eexnwq1a5rsu7o884ni8 @f,1 \
ypf42n9yo6fzxd7gixosrwln6jr3z85n1knzsdsu4ixmesom1acbp3d6rkod5z4w4dkvlrz9gzhgnr7j132bezdyfln1abx1rlbyyrjaxeqfmltx0snm4b4lc \
4qydikhznv01g6ob9lb4ur6llfx6tw6mmqv5stxe2yfagyj3tkis3gr4k3pevb8wvz6e587k8dw61aaz05iko6x5i5j9xbnx9stijeh44lsbe0rzjhkahn3ssekl \
bk4xqc46c3bc86eunwpbjxfxn82q6rnu20eiix1qbl0a10zys17c97lukxq3pyfdxuahopkymkiprilvszldlxflqk6qqn3nqtt5mibu3g65q6csksvobsl49oh483b4 @8k,6 @2u1,2 -1cbqhf \
@31,1 54d0j @6,1 @8k,6 @1rv,2 c78nx @c,1 297xnp @g,1 @ms,a jcqb 1uz9k @8k,4 @1rv,8 6wzjeonlqdndpi26r @3ui,3 532yj9 @1y,1 @8a,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0520Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0520Rows : Rows :=
  SourceModel.build half0520Geometry HalfCapacityData.lines
def half0520 : Input :=
  mkInput 173 1 .bound
    (37141778122215881788301724548864406217819800623930322132173249828015915045487 /
      225300662945966390022093870819707834023968501582850625000000000000000000000000)
    half0520Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0521Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0521Rows : Rows :=
  SourceModel.build half0521Geometry HalfCapacityData.lines
def half0521 : Input :=
  mkInput 173 2 .bound
    (146557326692586466361162434230088462997711114830753474782760471111055169331177 /
      901202652685068214575849006829627390027093504220935000000000000000000000000000)
    half0521Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0522Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0522Rows : Rows :=
  SourceModel.build half0522Geometry HalfCapacityData.lines
def half0522 : Input :=
  mkInput 174 0 .bound
    (1675378992524116313620564323235823 / 7812499976562500000000000000000000)
    half0522Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0523Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0523Rows : Rows :=
  SourceModel.build half0523Geometry HalfCapacityData.lines
def half0523 : Input :=
  mkInput 174 1 .bound
    (178475756175022620051943109271932893995225029361397551098594010312353819822003 /
      1134435013607193416339002618111097209759958688716802500000000000000000000000000)
    half0523Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0524Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0524Rows : Rows :=
  SourceModel.build half0524Geometry HalfCapacityData.lines
def half0524 : Input :=
  mkInput 174 2 .bound
    (8723151371033005196338406969483502136931739752537620060300161593574589561691 /
      56721750680359670816950130905554860487997934435840125000000000000000000000000)
    half0524Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0525Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0525Rows : Rows :=
  SourceModel.build half0525Geometry HalfCapacityData.lines
def half0525 : Input :=
  mkInput 175 0 .bound
    (5320774536827308314271008494374577 / 24999999925000000000000000000000000)
    half0525Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0526Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0526Rows : Rows :=
  SourceModel.build half0526Geometry HalfCapacityData.lines
def half0526 : Input :=
  mkInput 175 1 .bound
    (8228841570678475419383037457490458248067841858810623273932539545231682334971 /
      52358539194279851659793981351472478030709801470387750000000000000000000000000)
    half0526Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0527Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0527Rows : Rows :=
  SourceModel.build half0527Geometry HalfCapacityData.lines
def half0527 : Input :=
  mkInput 175 2 .bound
    (16304511187137327512678414882085796195927215910957661359889912055781376287299 /
      104717078388559703319587962702944956061419602940775500000000000000000000000000)
    half0527Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0528Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0528Rows : Rows :=
  SourceModel.build half0528Geometry HalfCapacityData.lines
def half0528 : Input :=
  mkInput 176 0 .bound
    (1324090843526847402783779858192217038706829124957627 / 6249999925000000293749999625000000000000000000000000)
    half0528Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0529Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0529Rows : Rows :=
  SourceModel.build half0529Geometry HalfCapacityData.lines
def half0529 : Input :=
  mkInput 176 1 .bound
    (180993474206524106405951732553125002698944820647762761977307960038721897728751862536953 /
      1134435028354848678315143442437718883780200359904878872566395000000000000000000000000000)
    half0529Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0530Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0530Rows : Rows :=
  SourceModel.build half0530Geometry HalfCapacityData.lines
def half0530 : Input :=
  mkInput 176 2 .bound
    (14724205534282565362183162724685054262632482528232970795012343827632057492590558170447 /
      94536251133932784883989387677674512041746227430165420071288750000000000000000000000000)
    half0530Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0531Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0531Rows : Rows :=
  SourceModel.build half0531Geometry HalfCapacityData.lines
def half0531 : Input :=
  mkInput 177 0 .bound
    (50966209094091522070760403663782591 / 249999999750000000000000000000000000)
    half0531Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0532Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0532Rows : Rows :=
  SourceModel.build half0532Geometry HalfCapacityData.lines
def half0532 : Input :=
  mkInput 177 1 .bound
    (76139570183788736004025265165793362915744925355578507294861399160080798082720886916173 /
      450601326793135431828053301727791151326768339261575256331402500000000000000000000000000)
    half0532Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0533Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0533Rows : Rows :=
  SourceModel.build half0533Geometry HalfCapacityData.lines
def half0533 : Input :=
  mkInput 177 2 .bound
    (76139570183788736004025265165793362915744925355578507294861399160080798082720886916173 /
      450601326793135431828053301727791151326768339261575256331402500000000000000000000000000)
    half0533Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0534Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0534Rows : Rows :=
  SourceModel.build half0534Geometry HalfCapacityData.lines
def half0534 : Input :=
  mkInput 178 0 .bound
    (234463532240252458304930618123357862451939 / 1116071427455357140625000000000000000000000)
    half0534Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0535Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0535Rows : Rows :=
  SourceModel.build half0535Geometry HalfCapacityData.lines
def half0535 : Input :=
  mkInput 178 1 .bound
    (22709255873411446079832415976865922933059243998620533368575603208875533599951381941327 /
      141804376417290423640576973179136496692220533649610640320799375000000000000000000000000)
    half0535Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0520, half0520Geometry⟩,
  ⟨half0521, half0521Geometry⟩,
  ⟨half0522, half0522Geometry⟩,
  ⟨half0523, half0523Geometry⟩,
  ⟨half0524, half0524Geometry⟩,
  ⟨half0525, half0525Geometry⟩,
  ⟨half0526, half0526Geometry⟩,
  ⟨half0527, half0527Geometry⟩,
  ⟨half0528, half0528Geometry⟩,
  ⟨half0529, half0529Geometry⟩,
  ⟨half0530, half0530Geometry⟩,
  ⟨half0531, half0531Geometry⟩,
  ⟨half0532, half0532Geometry⟩,
  ⟨half0533, half0533Geometry⟩,
  ⟨half0534, half0534Geometry⟩,
  ⟨half0535, half0535Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0520_accepted : GramData.Row.Accepts ⟨half0520, half0520Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0520_check : half0520.check = true := half0520_accepted.1
theorem half0520_source_check : SourceModel.check half0520Geometry HalfCapacityData.lines half0520Rows = true := half0520_accepted.2.1
theorem half0520_box_check : SourceModel.checkBox half0520Geometry half0520 = true := half0520_accepted.2.2.1
theorem half0520_geometry_check : SourceModel.checkGeometry half0520Geometry = true := half0520_accepted.2.2.2.1
theorem half0520_role_check : RoleBinding.checkInput PartitionData.boxes half0520 = true := half0520_accepted.2.2.2.2
theorem half0520_source_rows : half0520Rows = SourceModel.build half0520Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0520_source_check

private theorem half0521_accepted : GramData.Row.Accepts ⟨half0521, half0521Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0521_check : half0521.check = true := half0521_accepted.1
theorem half0521_source_check : SourceModel.check half0521Geometry HalfCapacityData.lines half0521Rows = true := half0521_accepted.2.1
theorem half0521_box_check : SourceModel.checkBox half0521Geometry half0521 = true := half0521_accepted.2.2.1
theorem half0521_geometry_check : SourceModel.checkGeometry half0521Geometry = true := half0521_accepted.2.2.2.1
theorem half0521_role_check : RoleBinding.checkInput PartitionData.boxes half0521 = true := half0521_accepted.2.2.2.2
theorem half0521_source_rows : half0521Rows = SourceModel.build half0521Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0521_source_check

private theorem half0522_accepted : GramData.Row.Accepts ⟨half0522, half0522Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0522_check : half0522.check = true := half0522_accepted.1
theorem half0522_source_check : SourceModel.check half0522Geometry HalfCapacityData.lines half0522Rows = true := half0522_accepted.2.1
theorem half0522_box_check : SourceModel.checkBox half0522Geometry half0522 = true := half0522_accepted.2.2.1
theorem half0522_geometry_check : SourceModel.checkGeometry half0522Geometry = true := half0522_accepted.2.2.2.1
theorem half0522_role_check : RoleBinding.checkInput PartitionData.boxes half0522 = true := half0522_accepted.2.2.2.2
theorem half0522_source_rows : half0522Rows = SourceModel.build half0522Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0522_source_check

private theorem half0523_accepted : GramData.Row.Accepts ⟨half0523, half0523Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0523_check : half0523.check = true := half0523_accepted.1
theorem half0523_source_check : SourceModel.check half0523Geometry HalfCapacityData.lines half0523Rows = true := half0523_accepted.2.1
theorem half0523_box_check : SourceModel.checkBox half0523Geometry half0523 = true := half0523_accepted.2.2.1
theorem half0523_geometry_check : SourceModel.checkGeometry half0523Geometry = true := half0523_accepted.2.2.2.1
theorem half0523_role_check : RoleBinding.checkInput PartitionData.boxes half0523 = true := half0523_accepted.2.2.2.2
theorem half0523_source_rows : half0523Rows = SourceModel.build half0523Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0523_source_check

private theorem half0524_accepted : GramData.Row.Accepts ⟨half0524, half0524Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0524_check : half0524.check = true := half0524_accepted.1
theorem half0524_source_check : SourceModel.check half0524Geometry HalfCapacityData.lines half0524Rows = true := half0524_accepted.2.1
theorem half0524_box_check : SourceModel.checkBox half0524Geometry half0524 = true := half0524_accepted.2.2.1
theorem half0524_geometry_check : SourceModel.checkGeometry half0524Geometry = true := half0524_accepted.2.2.2.1
theorem half0524_role_check : RoleBinding.checkInput PartitionData.boxes half0524 = true := half0524_accepted.2.2.2.2
theorem half0524_source_rows : half0524Rows = SourceModel.build half0524Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0524_source_check

private theorem half0525_accepted : GramData.Row.Accepts ⟨half0525, half0525Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0525_check : half0525.check = true := half0525_accepted.1
theorem half0525_source_check : SourceModel.check half0525Geometry HalfCapacityData.lines half0525Rows = true := half0525_accepted.2.1
theorem half0525_box_check : SourceModel.checkBox half0525Geometry half0525 = true := half0525_accepted.2.2.1
theorem half0525_geometry_check : SourceModel.checkGeometry half0525Geometry = true := half0525_accepted.2.2.2.1
theorem half0525_role_check : RoleBinding.checkInput PartitionData.boxes half0525 = true := half0525_accepted.2.2.2.2
theorem half0525_source_rows : half0525Rows = SourceModel.build half0525Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0525_source_check

private theorem half0526_accepted : GramData.Row.Accepts ⟨half0526, half0526Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0526_check : half0526.check = true := half0526_accepted.1
theorem half0526_source_check : SourceModel.check half0526Geometry HalfCapacityData.lines half0526Rows = true := half0526_accepted.2.1
theorem half0526_box_check : SourceModel.checkBox half0526Geometry half0526 = true := half0526_accepted.2.2.1
theorem half0526_geometry_check : SourceModel.checkGeometry half0526Geometry = true := half0526_accepted.2.2.2.1
theorem half0526_role_check : RoleBinding.checkInput PartitionData.boxes half0526 = true := half0526_accepted.2.2.2.2
theorem half0526_source_rows : half0526Rows = SourceModel.build half0526Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0526_source_check

private theorem half0527_accepted : GramData.Row.Accepts ⟨half0527, half0527Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0527_check : half0527.check = true := half0527_accepted.1
theorem half0527_source_check : SourceModel.check half0527Geometry HalfCapacityData.lines half0527Rows = true := half0527_accepted.2.1
theorem half0527_box_check : SourceModel.checkBox half0527Geometry half0527 = true := half0527_accepted.2.2.1
theorem half0527_geometry_check : SourceModel.checkGeometry half0527Geometry = true := half0527_accepted.2.2.2.1
theorem half0527_role_check : RoleBinding.checkInput PartitionData.boxes half0527 = true := half0527_accepted.2.2.2.2
theorem half0527_source_rows : half0527Rows = SourceModel.build half0527Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0527_source_check

private theorem half0528_accepted : GramData.Row.Accepts ⟨half0528, half0528Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0528_check : half0528.check = true := half0528_accepted.1
theorem half0528_source_check : SourceModel.check half0528Geometry HalfCapacityData.lines half0528Rows = true := half0528_accepted.2.1
theorem half0528_box_check : SourceModel.checkBox half0528Geometry half0528 = true := half0528_accepted.2.2.1
theorem half0528_geometry_check : SourceModel.checkGeometry half0528Geometry = true := half0528_accepted.2.2.2.1
theorem half0528_role_check : RoleBinding.checkInput PartitionData.boxes half0528 = true := half0528_accepted.2.2.2.2
theorem half0528_source_rows : half0528Rows = SourceModel.build half0528Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0528_source_check

private theorem half0529_accepted : GramData.Row.Accepts ⟨half0529, half0529Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0529_check : half0529.check = true := half0529_accepted.1
theorem half0529_source_check : SourceModel.check half0529Geometry HalfCapacityData.lines half0529Rows = true := half0529_accepted.2.1
theorem half0529_box_check : SourceModel.checkBox half0529Geometry half0529 = true := half0529_accepted.2.2.1
theorem half0529_geometry_check : SourceModel.checkGeometry half0529Geometry = true := half0529_accepted.2.2.2.1
theorem half0529_role_check : RoleBinding.checkInput PartitionData.boxes half0529 = true := half0529_accepted.2.2.2.2
theorem half0529_source_rows : half0529Rows = SourceModel.build half0529Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0529_source_check

private theorem half0530_accepted : GramData.Row.Accepts ⟨half0530, half0530Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0530_check : half0530.check = true := half0530_accepted.1
theorem half0530_source_check : SourceModel.check half0530Geometry HalfCapacityData.lines half0530Rows = true := half0530_accepted.2.1
theorem half0530_box_check : SourceModel.checkBox half0530Geometry half0530 = true := half0530_accepted.2.2.1
theorem half0530_geometry_check : SourceModel.checkGeometry half0530Geometry = true := half0530_accepted.2.2.2.1
theorem half0530_role_check : RoleBinding.checkInput PartitionData.boxes half0530 = true := half0530_accepted.2.2.2.2
theorem half0530_source_rows : half0530Rows = SourceModel.build half0530Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0530_source_check

private theorem half0531_accepted : GramData.Row.Accepts ⟨half0531, half0531Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0531_check : half0531.check = true := half0531_accepted.1
theorem half0531_source_check : SourceModel.check half0531Geometry HalfCapacityData.lines half0531Rows = true := half0531_accepted.2.1
theorem half0531_box_check : SourceModel.checkBox half0531Geometry half0531 = true := half0531_accepted.2.2.1
theorem half0531_geometry_check : SourceModel.checkGeometry half0531Geometry = true := half0531_accepted.2.2.2.1
theorem half0531_role_check : RoleBinding.checkInput PartitionData.boxes half0531 = true := half0531_accepted.2.2.2.2
theorem half0531_source_rows : half0531Rows = SourceModel.build half0531Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0531_source_check

private theorem half0532_accepted : GramData.Row.Accepts ⟨half0532, half0532Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0532_check : half0532.check = true := half0532_accepted.1
theorem half0532_source_check : SourceModel.check half0532Geometry HalfCapacityData.lines half0532Rows = true := half0532_accepted.2.1
theorem half0532_box_check : SourceModel.checkBox half0532Geometry half0532 = true := half0532_accepted.2.2.1
theorem half0532_geometry_check : SourceModel.checkGeometry half0532Geometry = true := half0532_accepted.2.2.2.1
theorem half0532_role_check : RoleBinding.checkInput PartitionData.boxes half0532 = true := half0532_accepted.2.2.2.2
theorem half0532_source_rows : half0532Rows = SourceModel.build half0532Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0532_source_check

private theorem half0533_accepted : GramData.Row.Accepts ⟨half0533, half0533Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0533_check : half0533.check = true := half0533_accepted.1
theorem half0533_source_check : SourceModel.check half0533Geometry HalfCapacityData.lines half0533Rows = true := half0533_accepted.2.1
theorem half0533_box_check : SourceModel.checkBox half0533Geometry half0533 = true := half0533_accepted.2.2.1
theorem half0533_geometry_check : SourceModel.checkGeometry half0533Geometry = true := half0533_accepted.2.2.2.1
theorem half0533_role_check : RoleBinding.checkInput PartitionData.boxes half0533 = true := half0533_accepted.2.2.2.2
theorem half0533_source_rows : half0533Rows = SourceModel.build half0533Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0533_source_check

private theorem half0534_accepted : GramData.Row.Accepts ⟨half0534, half0534Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0534_check : half0534.check = true := half0534_accepted.1
theorem half0534_source_check : SourceModel.check half0534Geometry HalfCapacityData.lines half0534Rows = true := half0534_accepted.2.1
theorem half0534_box_check : SourceModel.checkBox half0534Geometry half0534 = true := half0534_accepted.2.2.1
theorem half0534_geometry_check : SourceModel.checkGeometry half0534Geometry = true := half0534_accepted.2.2.2.1
theorem half0534_role_check : RoleBinding.checkInput PartitionData.boxes half0534 = true := half0534_accepted.2.2.2.2
theorem half0534_source_rows : half0534Rows = SourceModel.build half0534Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0534_source_check

private theorem half0535_accepted : GramData.Row.Accepts ⟨half0535, half0535Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0535_check : half0535.check = true := half0535_accepted.1
theorem half0535_source_check : SourceModel.check half0535Geometry HalfCapacityData.lines half0535Rows = true := half0535_accepted.2.1
theorem half0535_box_check : SourceModel.checkBox half0535Geometry half0535 = true := half0535_accepted.2.2.1
theorem half0535_geometry_check : SourceModel.checkGeometry half0535Geometry = true := half0535_accepted.2.2.2.1
theorem half0535_role_check : RoleBinding.checkInput PartitionData.boxes half0535 = true := half0535_accepted.2.2.2.2
theorem half0535_source_rows : half0535Rows = SourceModel.build half0535Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0535_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0520_check, half0521_check, half0522_check, half0523_check, half0524_check, half0525_check, half0526_check, half0527_check, half0528_check,
    half0529_check, half0530_check, half0531_check, half0532_check, half0533_check, half0534_check, half0535_check]

end DiskCovering.N19.Hexagon.GramData.Block031
