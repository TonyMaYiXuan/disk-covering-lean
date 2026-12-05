module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block028
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6381, String.intercalate " " [
  "g 18d 18g kx m8 31 5k 5v 0 5v 0 e p 2c 1 1 gjdgxs 1 hd86wx 89oqgw 1 1 5yc1s @9,3 3 10lp9x 0 2 1f23zl 3b2ozk @c,3 7 1 0 4 b5vkf @l,2 132fb9 @r,2 2bw3p \
@f,2 z2sqd @6,2 8p53l 44ud8g 1 yskdd @6,1 7 dyplp @i,1 4 2e4id3 @c,2 16tb3b @6,2 @19,4 0 @3,6 4 1 gjdgxr 1 2 0 1 4 0 1 d 0 1 54 0 1 gjdgqm 0 1 n @o,3 \
1u5hvr 1 5 @o,2 1 5ighn9 1 2 @u,5 @19,8 @3,i q @9,7 @16,3 0 1 h @19,2 gjcyu7 0 1 i0k 0 1 d @f,2 d @c,2 7 @2f,5 @1x,z @3,3 l 1 gjdgxo 1 1 44ud8f @1c,4 \
gjdgut @9,2 p 89oqgu 1 1 1dm4et 1 5 @i,3 5ighn8 1 1 @c,3 @x,3 @c,3 @1i,j jzw23h @5n,1 -1azlfb @5s,1 1ei2ez @4,1 6cxo7 1njchs 2canv tro8w gdwn7 @6,1 \
-1sp69 0 o 9 @c,1 16dwmk1 i -8syei6up agrm0i0w r 8uw92iqir93 1k2uteiczgu8 19 389exzq95hm628yl50jmch03zzbluetd9 7neyrmytkahe9knunlvxvvnzirh1g0b9fk j \
lleqzz1ggj53f aqwc9478cf4ow s 41iukdq81yh2m5bq9 1ll561vycsvfzmvi8 1a -3p2p23num2btru14mflnhwu2mqvxw4jqmv7itwf 7utkxtmvs9zlwwhci6tld6m7q31jnfdsi6yjs3k t \
tqilpl0pl2ql7ptjznwmt1f 5vq11mypeua1r317bbhm2wy8 12 -3g9t2e0y25bdfne0vdvk 7whnyjnasantwldcgw21 1b 2ozv4ico131z2jcv2yyzmryiowgagbyvavmpra4ioxl80r \
5rymqmvfm5jjxhotaneqg80vasm3ejn9q76n6rs653ec9m 1k -2vo4gbw66ladtuycjk00 @6,1 13 -1qwr6p84b47nhev071ck284y7gdr7ajys6ww \
3cjv5t5beovtl5zna1i2o4gx10vv1kzimcy1 1c 1cs450u7ag8qwdnw4dh9ovayuaq8n8qjgp420asy3osugefskmcfeytc0 \
1zsl3qvaa2ezyhcy5csf905ieoe9sxm0rczlifj2urzzggwdludi2doj7 1l d6e4es4051vxpgmf17krzxxcz4bd0gq2o00 @6,1 23 -2k6wlwxkcbap8hzozxdl2awhv36jays8g0sg 0 1d \
2piam94cjb02aczqe2b18mttkp2zcohseg2ec88m0o3arfj0x30i0vov6klv9a4b alu5aq417xaavgcanbvcvgndfzs1zgycz49psx776thfujrwn0tjz1sryfs739qb 1m \
-3yoakea2lm257oruonzqgt0aswnkll4ie2ofpxc0 ix5hk1lshgjvm4hrs2k1gbq9oh5ylsn445s6rsuz 24 -grqsr5rub80qn9uxrvb0d203m6mg2s4lg2jof94w \
1krggo4tdgdnmudhbc7o4cz6t1fhvtdxcchckbekx 1n 81i8xlqsk0kuixjs044sh1fkc0o6mpsskp7jms3g5cagvgb8h73lysjbzzfebyt4qrl721uogmc4etfnlgobu68sm70mfd3b400 \
o7lgx64hkq04b80gjw7siq9kgomqk1zsu343l16ufthgaxkiftarc2tl8vovsxbxhyx2lm071k9ivcva8wtdd59awpektlyhouv 1w \
-fkfvlzpf6ogr4n0hxovkkbpcbq66gzhnmgr5597wmr0y6hwqp428eesgegugq9fo3xcusnv7vx5ifohqjy3wo1bn09bzj54sef4 0 25 \
-aw0bqhr4u9flxjjt7lpr4y7jg7ebyx4xnueb9opvli3sl9d3ffdt7mr7h77o48hc6x1zuosuac2hfekgng34kiu6dmjhh81s 0 1x \
-cmmpv9r8s2e4hyn1947c77fi1wyql0rb71bwq1fy3l2s8svzkqz98e7ppw27v17tduaj6llc95h0fpxxzjuj4eubvm41z1rafe9gqq83b9 \
eqkxjpd8n9t9ppb23brqfxqm67b5qcqgnd3incab0bnlfv8a2m25v1n7im9fvzxyr1iiwvf8jaxkhmqqagfgip3am58gwhikyzqouleyj5 26 \
4djz6xz1py0lfwxlep8ytzr4lrqu0mnoh77vy4utvasynpo9jmymshp6vx6mxmva85v1oq9batmoban1aggotw46e3rixt91fzo8zwqo000 \
5blk445s4ejkia4zr790jr6m08n12ilk0fq9qffpz47iqq9zmxys47ldpq1eqjz9jrjotvci2yy4ed7nhrxkyr26tzw23qbpkmwmz1qegwt 27 \
-omx7h9zotriltfxl9gaecajtpbvvn05ulmet1ezs9l3qx9htp2o29qvffux8pjarjrs8p9n9ytc35s312e1x0ysylx55z1ve24v09hu2pxr6g3k00 \
16forw18gn5n30ipvje5vnwds7sz4l5ckth822r2f5ly1x09vq6tw75pykv3v3njdmnmu3y0sy9sequyxwrhq4ceaqxmj9q6a4en6xsjzj7tqobb21 c7glh 4rgu8 lrgw0gluecn 9qhulror5o8w \
@18,1 17vwd6zhndovniot7fh8g @11,1 13pubb2m2f41nrrld7d00grkngzncfft7y6f4 @r,1 dufczawzzvsrh82wfaj75q4m1k5yeja4vmsodxocg @q,1 \
7c8d5b4g4ll5fo1fw2g0x8m1ak0ejbcnupmtv419ze4z5v429z7e1q43qj7v5v09qw2dx8ggi4tr27adxwuvzn73w0dcji6x6cxs @g,1 \
53xzb1uyimjb7dl9j4uobn8wv43huc46w67l46jqy8mwq3kssfz172v89xooxlr6pynxv3asl4bgxcxui5e0lfkg3yg4jy04y5ds71e5s43og00 @f,1 \
33z3xbepn7pzeqv2njmcmifatmdi6qz0fl4ltl12mjo8wle77mdgvao17vs5vs0yibiuwbfys5quiw6iib4dpdkpj67fpg4iqf15nwbfgx1h1dkr3zvk00 \
1agrp8puamot7p2w5jkkzw852bv4pywan9qvrhk3pjx3pp08zer446aeddrap1he69jcjyjkmzzb7t5uefwol6s8pg7qqcxgik7pllpwd28ghyvakpdtyzd7ov \
38fak81pw8rq7wddg4f3ybbkk2j3llewp4bg9sa9jgtsmfdki245km6f4hr76zpqqvhkclis5xza33c59mugqnpvpulrbp938nvq9k437guji26cgwcstgxwcw78qo @aa,2 0 1 -gr6gjz @2z,1 \
-1lt1bn @92,1 -namx 9awbs @4,1 @2x,1 5v 5k 0 1 -3m9dx9 @a,1 -2667vh @8,1 qrovn 0 y5pt 4rgu8 1inwp 1ivb4 c5i9 dpts 0 1 ycp uv4 ycp 0 11njot @g,1 -3z6gx \
3pyj4 -7816s3 @4,1 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v 2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 66vqz837uwezseax \
57r8ono5e58cxbmw 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg 2sw1j7 22f6m8 5v @bo,3 kx m8 @1o,2 @bw,8 28 2 6vr62z @bt,4 4 50ckf @1q,1 2 5aopfd @c2,7 6 @f,3 qia3 \
ntc74 1 15d269 @bb,2 151kl @5i,1 1 ws2uh @6,2 vbxcf 0 1 vbwzp 0 7 3bjdd @1n,1 4 15x20x @x,2 2bv4ct @f,1 @bt,m e 0 1 2ir4jk @9h,2 8z4395 @f,2 m 0 1 8 \
@9w,11 r 1 gjdgxp @9,4 3 0 1 6 0 1 k 0 1 5gm2yj 0 1 b2rdwk 0 1 t 0 1 a 0 1 5 @1u,5 @r,3 2 @3,5 @1u,n n 1 gjdgxn @u,4 6 0 1 16 0 1 3b2oyy 3b2ozj 1 r @f,2 \
9 @1l,y 1bn2t7 117lb4 -xx1sb @5g,1 514qjt 0 cfzx3 @hv,1 7qner 0 rrt23 @8,1 -osw9 @6t,1 o 9 pvj7z 6pqoak i -8hao8tun eia2pgzk r 4q1ld4t4ar61 asou5lo893wg \
19 1hgmujerv5h1k5kwz0hffc75hry78sr 216zuvq3ln4jwbbkfoaeqgqk2mk2jo28 j 9oear3cqt2q6p 4muk1ql9lpte8 s c1cxnosokb0ujnp9 4yt2g4url5uoah34 1a \
-afjsthressbv09njg7v4g9mnl2e06zdggg9x nds5tyjdywzmiwnve5mcfgos7e6uxoeexc9w t 58q8q3mwoiue3qzy8ajvbek5 19xs8d2g99t6j6kc5sn9t09ts 12 -5drgpbim0kklfbkm1wg0 \
ffjlnrm05stguzzq03vb 1b 3pekko2qwe2krwlznci9hkznjljb216yrsndiauqc12c 8nfadmj7hj6ophth1q2bzy1yjoflwizbgdlvrzw9pian 1k -5r354dpuru4u5pst90g0 @6,1 13 \
-2o2xifngcnxjxq5znq3m18ftcyc2eugzkcn4 4ylw14p90rofd2p14jy5q8r2frtsh1z35kbt 1c 4g2xg6knlw8xppi1wh0mu7fthajfro7b7mre1b1kfc83bqbqq816yp2ps \
6b7q58g8ckkxh9abcwqosszgy9ydc6sdeb5qx88l99fq11exgek6hnhub 1l a8y6pmvi3j2h6z7sg10zm3i9fwpr6922ysqo 2m9jwlhbrelw3wf7lej10umaaboq101inxq8b 23 \
-660xdyvdilgde3qkxkgro9nov27i74kofqlts 7usnpsfza7tobp9ms7l32juuuz26304jzt6ox 1d 84v9s8n9fjvhc1dqsm2600h2r4poh689knasila9yfmwicxk63vab1hmyu2iv4el \
wpucsylk1l75z9vhdfv8mk3y7pwh9y2dqmau0lwjbq498rga2g2ppvfz7dhnz1n1 1m -1mz5qosww76hr4b93xooye1i0099kj3tuxl3rxts0 83tnqhwx6zx2dfqrhf2fi6xpelb55784a4v9mcw3t \
24 -2iz43re5nfdgobzyo036ydniyzezomtybb6p4229s 0 1n plfyszss1nxjl7048i2l22pz2cc5f06vct9guph30s1h6k34ktpx0zelvh95wv66a75dkplmm4mds81t8ff905slfwe9wirk0 \
21ldzb6ni53mk1fvdy6kntmhn2z37fxxb0crn3ls0iehgj4vevsxe0ki0j36ug04e7jgs3gpxjc7cvduh1mlxkw948g0375vmb 1w \
-1cd1t8emcrs1onkep36pd2wsssrn1319a0iam1eo8ngurq23hro56qyc0twtmfvgtl89d9rqlpe3r7z00ro03ypd2piq3dor28 0 25 \
-yrusg37qpil3fs7szwd2derk10nrobttisy53ie4wyklihl7887yll0ep6m8n3lz0wab1hwx1hc0zi52q405r0hz77ypds 0 1x \
-dnrloyzxtdrtvfpiv2meexfjiigxlgqhlpp8sp7jlf344wwy82gmh5biq9xaa94ru9by7cl4xwbmqdcqvfprc124qflageh9piqodjkmi \
g308vok40xwqnmu1nyjdo1jo5zu2fu0t4vm8bq4z5hzkovhlrf3jihonx8x56r6n8wbigvm7ioay8la65gbx6481h9b11jtzgd4gdh55v 26 \
d8460aosxes1cymr803migot4t8h4sac2fma1dtb143ecb706cuwyqiljcjg0t496fv1ohiip4i67gbo273fnopzdt78qj4cjowqsqo00 0 27 \
-q2ezkgy0ge28fvqc0sr22hab52ndsqtauxtqohbzxztu3etqoo344jawgorb0p4pt9jdmw7weoquppyd05i5pi1d108m3w0ag80efibaqc6cerr4 \
19l8hu8i5bdaug2a74wrbhujo8gt24cashdu9hn3f2kabjrqi3lhdv00ybni3hdfakzdtk5rlqxn7dwukeuwai4r0zugjrom3hsjgj52sgdn5uwph br1oih @7w,1 f0l8so8f9vt 663wnrt9ux34 \
@18,1 2asszswk07r3r2y28tl34 @y,1 2zpziwpkwxw4dg9gsbfu0bz8eva5rhk7mly2v4 @u,1 2a1umckbx9djyrh0ksfwaxti0h1bq36ehgs345oirk @q,1 \
oee8v9g2qdlm0xul5msidrjnhz8lwjb25ydxml64wvwi3g0pe4fsneflrgxy5avr8jndqf4pb5utsut5ilmkyo3vsf01nimb5s @j,1 \
fj4t6lsfv5mv1e3kymwfw892ifmhway6fioqjszavm9hv9scbd7ifroyjn7cwc7ep9rnwqa8t0ie8qrdfemixpxr8z6g5jyiildn19h87q800 @f,1 \
3e70taj9jhxe9aal3lxnq22qbcz75k64ukqc6oosoq3gy0gk7ek9eejcwitdvepnzzpuudupt04z2gxxfoe0kvs2hmuledw9lp76aava7a10zprd8641s \
bnbdrbfi02dbk1djd3szbowwi23qxn7b88sjpldcqkvozxhh5ewbiuh8pc7psfewt6ypg78uxwhzgc5d3uztvkm3vr5pzctv2i2p0ygcgznbi2jipgmaa3wd \
sv40vwr99cx6orwte0m9rpdo83mokw9lgw19wui20c45dz7zqncvdn9yl8j8ofivybrdt82igyk5vgj7u4q82mzdsmimlhrfdqqjx0ghw3v847tz9bflzp7gyj9c kx m8 0 @bk,5 -el3tb 0 @bk,6 \
-7o9hhd @6,1 -4lsja5 @e,1 11so4f 0 sgy7j @g,1 @bi,2 @bm,2 0 @bk,j 2sc2jitt2jjd8e11r @4,1 @bk,c b p @4,2 @c,2 2j 0 1s 2 2i2xu9 @aq,2 @b5,3 prrf9 @6,1 2 \
42o3cj 0 @9,3 @na,4 8va1t @i,2 o6j11 0 1 tqln @na,2 2e1h7 0 1 4by1j @na,2 9qvl 9awbs b 24j8p5 @i,2 129gax @n7,d b 1 gjdgxq @9,5 89oqgv @lg,5 @c,2 gjdgw1 \
0 1 l 0 1 3 @f,2 3 @o,3 @6,2 @u,7 @3,4 12 @7w,a @u,5 5 0 1 9 @9,2 299w9m 0 1 60eu6b 0 1 l @f,5 3 @r,5 @1f,b @3,6 k @ld,7 @lp,2 7 @9,2 1uzrxl @ly,2 2qlja1 \
@mj,2 3 @m4,3 @i,5 @m4,b 73k4z tro8w -1qjc6x @4d,1 -32kkxd 0 m3mkz @4e,1 9wsgv 0 2xtkz @4x,1 -127kx 0 k 9 @c,1 c50ux6 i -1zw6gy4l 4zufe3cw r 3msildgkti77 \
5krkpzrkx4ao j 1lbzn3a3 ht6qytz4 s -56vzmfvdnfe9n wybvwcbc9uubk t pv8aq38ajwu1447cn87 192s2h2ydodfucb0l18w 12 -hfmjoeg7x37lkw 2f7y0ral6gev17p 1k \
-l9o1t1dabjutj4 0 13 -ngrwisbs2nekd3713wso8hn0jh0woo3k0 bhw4wdybenlfkuwheq2a6zv18hq6dasfbt 1l 2pzw8nkwg3lxztuvm38otk1oe376joewhs 0 23 \
-4fugl8v76c0ty44eqyb7v7sfz4moweoutc 0 1d -2tyrb3nnt3842grbjy3owjvud7ch41mkdqckqbd cj46gag2hskfja70shicbqjvpudjr0cuvmkxiwy 1m \
-n9ghq1dm6t1lptmxmz8uihfailxuj315bixgjk 69k385818wa7rn3ie8r65v9xux6rvi6fftagrgh 24 -7dkg2sitnaszttw1c08ne70frua5dkc3k8feo0 0 1n \
-bgmlv9gg2txoocldc4y7unt0vmke12ek9u60pe44um8 aqe18tw9ux3bnxmfqgjktjkaf71g2xvekp6m917hgood 1w -45qwhyxc4iz7g5hzx8usjt8pupumwmvtlpriueymxwb2 0 25 \
-4a9duh7cq8t5zn0in1p1wtcaky23fo9mbb2bzcwc6qjy 0 1x -b21naw0qf4uns40yh4w4ygexrrd1o2r84hv5mmar01ty4bn0sx001h \
b9m7p72wyiophgszm44b44fm0qymbnpjbabqj510oo1phevjllxmyb 26 bzh7hgvhqhaytr32jdsfv90rlij09ituffgbv1bupqmtb92luda8sg 0 27 \
-l6bulrrsxpv4btkkrcavefl6pnv3hoj9dm28s8vp230064h5nz6gyapnyd05g zku05x4pf402bu4r8h91ae4jupytq1hsszy1q22ej4tng6xyykj0efjf0p6v5 62ifgl @21,1 1zqdrsib \
b5j5fzj5u8lc @18,1 ejnodxfc5d3lqf4 @14,1 38slqau892m8g864pmmez9gy01i12px883k @u,1 2n2ii5ufjtabpiglmptbggu2jygh1oaverrextds @q,1 \
5r8mvep3rmdjp3fbfwkebuszyjwcx6iha9xfgpbz9c0sg @j,1 14rsyl31zyx5qoya4n1tsd2joa48air44fe023n01ze3jczrwum3o2kg @f,1 \
2dlorwnmuiv30yzw5gm4y0n7c2icrv91o131cqmqxs8w5qfm7z8dfxpqr6utzyn18g 4wq66203j0vjtijtn75ublgrt3ch9x9zyoyalx8j5uye4j1ibaa64haxtv6pjikkgzt7 \
b9gralsq8in3wrl2sm1fsxxy5iqpphbtea4ojtywgv7xisngpv1odyv6k0v8vxq1kvvatfcw @9w,6 4lsja5 0 -2emx 1uz9k 15g4tj @2p,1 @ls,4 @9w,2 1lt1bn @7k,1 gngr 4rgu8 \
24qtwv @9w,7 @4,2 @9y,2 ttckt @39,1 -8d0vex @k,1 @9w,1 0 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 \
2y9no16bdev36fpj4 71hv1hz8bc9d32h 4s5kcajlaxfswqw 494szcu1gd207yxy 5nyd7j8tbbfl51y5 otaky1 @1c,1 @9m,4 @lg,6 @a,4 e p 1a 2 p1ken9 @9w,5 4psav @18,1 2 \
2kah3r @9b,2 @9w,6 14rh5 @fb,1 1 33f7 15v1h 1 qovx @6,2 4qbd 2bq2y 1 w7ihj @u,2 w7iqd 0 7 oroeh 0 4 190xxx @ld,2 2i65kr @ld,d 6 @7q,3 2 @7w,2 gjdgor @6,2 \
4a @6,2 5 @9n,d 12 @im,3 @9,4 @ig,2 1yn6u7 0 1 1cfi58 0 1 7 @f,2 @95,4 @3,7 y @13,3 @f,3 1e7r21 @1c,2 dqxytb @9w,5 @1l,8 fby1vv @2q,1 -5t7d 2bq2y z3o55 \
@3r,1 gruyv @3q,1 igftj @8,1 1ncy1 @3f,1 -1f8f5 @4,1 o 9 4vicpp 1ubvzb4 i -1nym1ye0r 29w0dd9ts r 2aat9thb503r 7m8trnruelts 19 \
1ftjho2pfg489q7orrnb48ht3vfb88gkr 2zqz88lttz5iog8nq9uwsvuc4ygbik543k j 2gzn8btknbhsbn 12kqanddiqk4ao s 19xqc6hx2v5xfl0aet hxy5fbmmyfh4dnlhc 1a \
-6g134jk1gqnujh6toh8wch89ascs2ymx6zj8s1 gx3f7gylywhvyxjp02sh8c8ufvxmde0jn61hr4 t i9wc0nalngkr3er2fwa8cf5 4yc4zu87zq2dm8l21zbrok6s 12 \
-6s5vyxphdre1pi5woxbeo lg54j4bumpg7m481ufuf1 1b tdg3hny88n5f1ao2v2lni5qhr73q8tydltnoc36r4cqou 1y2fpxy64aev4gk7dhg9j9nf6esx8mffn8pomaaj1l3tdt 1k \
-835tg33mkycqlqg8kdreo @6,1 13 -akyt17jnhdthpqxvyzo5g87vgmteamdlfksg kl4xzvatc4tp21s3df8vojirc4f4myug5jov 1c \
4n5hqeq22ubhbwpfqa6s4dqiykb08l573v02tdpd0683wuutehynl0fd34 6gy8gxc2mc1il16t6q3wy8b61yigm4ndwf7ggrxjdgfjwdjmoqodj8rdrj 1l \
wl6orf9nkzpdy7ommp67mlru3bha3ldf08w 8tmousuckmn0gb1r5r3t08d6kmgrp9sh7iq3 23 -1d8tiv7o4lswmduv73x4usf549iacshtwr0n4 1pretzlwg0eh365ca49qn1mka0d9dwwjcgn2l \
1d a7owb34ztzd9aaxiovfg4hckpdbzsskr0m5pvr5h9z35rpj4231o0680mpgrai0a7q 17qgqy92akycx1zxk2ae56st19lg9z6tmtmajibtmn5tq1z5xa75iogdatvinrvz1rr 1m \
-2o6yu9kra54ke9y3b462mbhoiahdw2njptkf561iww ddyj0ctdlz21v4b05b40wqv67mn6ids60pyqo98dcr 24 -45f1quuryjk2m08hz6xqlhfqqa7fzgsxw2jtk4pse8 0 1n \
b9aonnptatxozhlalh6dvdd9hg6zp8zaysrg3lpcgnezfxswu1rwnrw8908z2lgl23r0ptiqyhb9jejwe7mtwg4zsr8mqgdc24jy8 \
vxg0sjwz4xp3eixyo7i75xrmw4zzjw9zdobp3w37gabdli7gciyf24tzs5ux9u44c2m1q83q4dm1zhkdbbkvbviuupuixww6pm3iz 1w \
-l4nbva4elbsgllbx4oio5qirqssv96sqjunoolct7p4xhq8gpf2m7fzgmou5e8d4yct00w1oojqw92bj2wkngjl49eb0mggs2ayo0 0 25 \
-gcoe8u9b0bnnassi82o6tpb8rvt7rwv1wrxp3mrcqob4bhf8qoq6eg0p247cxlk78m9jq47lnhgqhxc5kjj49y6h03yag6uccg 0 1x \
-jx27wxoi089fbar7z82bfioxod0iktv0qfxhar3w4ea39rvhnmvbxm1zvmxc7ssb4bvigo8vxtdqan2cp1ilfvc5ewofgbg26qwgcgstoltuo \
nig0vu2ahg62hru8o7vg2vnqdpg4u0nli0az9qap2c31iinl3aixan9tddomgswrmlfs2r7o40ow8x6m8z9xryff4vdupu49lasqvhr89gll7 26 \
kcmcn8z6zreukji6ojgusz5ntllee823o1z3usf5yednv3u8gdri4ypicm2p8woi3szmqnioey112p4iwt2o30ixgmj8rehckv8dn8dsf6rk \
o6mnjdfq7ntwe608x50gjf2t6wchbbzl33edndodfruwexl69k30ay81esh3kda1o9phkbj7bc0x639w54ec42hx1xb5vpu3ozsjewnw5m7t 27 \
-19lb5seylw580jfxvq2q11zy81kl9c8l1rmkel11tkpf6sxmo0ybo93fta9ub81btwvt1fzjp7tbh1fbs8te4t292d223dwufdrye4dxeumhv8balngg \
27e3grlnjqgsgyfhh7anb7lax0ywqj6hgd6yammzoseww69sry9gnde13hlpsc7n0xycmi66snywhzy5ckinnxpnsxw5wohd01g2p0qz7n50q4ib7209 inldb 9awbs 4c8cwburrad3 \
1oxym5a6r8um8 @18,1 31e3zngd0qhkbgtkswg2dc @y,1 n8ddvlnez3s0s5pbr8n12xx8ph3u97ts48em8 @u,1 3t4vbk0pqi7tn3opi7pyx4trxuv1gun2zcyc8zptaf4 @q,1 \
adx7vyxx8hs2vv34j28ey5dw0vdsn9ad8i9l5wgn4l2f9n5m6l6eoinyh72c8baylkqlaimzzw13mu10lrdkngkty91avvr5bzqio0 \
4paekrm23hmtar61qfz37rxjocafd7bx3lnsnjnqm2f0awj47uwl24nk9vjboykybpvyey8qf7c6g6mx8zuscshhfdh6560upuyjrwcn93bin \
41jrlratctsvehtwilwmwpqyzt7zdv2ocd2lfjxtosf9xu8qjo7nb5sx174u2eyfmennxkyw6swrpf4w4gyt1c9z2nsqgiwlenluxsr5hjrmwx4ao \
6m6aeasyn7edevagflvxxmrwr2wq7ljgd3kuvvwz2d8qoitebusdy463agt5d0mx2tv1viikdzwphzug1pjyzt4zetohq1g304c8328xmxf26dixl60r \
hv37rea7o9u9n5hcumigjv1liuhi1o4sg6uoovhdyksdg0pnx4fn8myrfjwp407pe17w9tfvp7ncufk6l5l4arq968751im6xfns3007esft8uciva7kp8u8 \
29vs3v44f5nlk42ehb4oy24ofb5zm4fp46lhxdbpz4yds1t04eje2njpocid02vvrtmjcdtyompzlqjb2lxeti97wnt3on8r5zqadcy1nsdt58sw0w0mbwqbhrn \
5l25pf5ovbqmx13qmc3bryhdw7l0j8qaay4dcgz3ivs2i6sm9ij71azk4mxu9a1e57w0c9uo50m5wwnegsfkzaut5751c7kiub1qerwbxzh34a84dg3332f67vl12io @im,c @8q,6 @im,2 kv5lv 0 \
dk4f5 @hs,1 @8q,a @im,2 @8q,1 0 @8q,2 @im,8 2rtdmmpkw8f6e16tr @im,5 @8g,4 @162,8 @8,2 e p 1l 2 t8eb9n @8q,5 5u7h 3pyj4 2 b1z6zv @9,4 @8q,4 22zxz @tx,2 \
jls9j @88,2 6isb 9awbs 1 yonnt @i,2 yricx 0 1 yridj 0 7 11989 ntc74 4 2m1fvh @c,2 1b1j7p @ip,d 5 @f7,7 @fm,2 h @9,2 1dm4eo @122,2 n @f,3 2r88tm @f,4 \
@fy,e y @ti,9 a 0 1 e4dcu3 0 1 2f042e 0 @vf,4 @id,6 @rl,h t @b2,6 2c3pk 0 1 gep9i1 @9,2 4 @ks,g 117ocfr @3n,1 -5t6ch @5c,1 4nmkvb @4,1 6htf7 @4e,1 abdux \
@6s,1 s7evb @6,1 -e3yf @6,1 o 9 @c,1 27nfkmg i -eti97mwr jo0afbi8 r bz0xnhbjmel 1b1n9eyef4sg 19 4ue4pi13psrrp73iaui892meu9wb7sb9 \
btvddrcfbx5gifybajutrsppk5evuhbsw j 2whiwbi6sk1y0t 1anmm6phnyz0e8 s 1ngv1uq1cxhw1dffin lp97deuajzzyerdz4 1a -22u8nt43yv6qv9if9hkpuxf8uhgsnh9krftktb9 \
5gg5fq33mlc1dgwaixvj92v81ctj7q82nh4efi8 t 7o9hmk1cg42t81h01blzeez1 1qajk40cnn70825fbshizfmuo 12 -27899h56awcrw1g5xy4g 5kvw6z6oykibk9cj6ykt 1b \
axvhdqw5j6d40512h7rxy7mkvhp744knsvprp2vgvrmcr nhu7wm3vpnp3m9l51r0n0mjlluilymetbs7nhaztr2p1k 1k -69upc8xb1y65rnvlnlz4 gqnokxk2vpiyos1lkvqf 13 \
-4jdpl0bpt64vdpths2v325vn2pt5wvhnkf9xc 9rmshrlqz44khmurqvf7qt3xxqs2j630ajmp5 1c 24ghz5w5geriur11tlwf6ujt50ofmrwwsohf7an2fu209zyl5bzrgj86s00 \
32iuru4e6a0qthqnq7gs0ko4ahnqv13l249sk0qin4gj37i3e6lfin351yh 1l y4pzq8azgs0rzj248f8zx50g7yjzuj79cvls @6,1 23 -7lc21q17koeyx8ez63lhoinqw4tbhc7b1b2tc 0 1d \
43tzsfa8q1kwqdgwblj3euooz9tpw1lvx8u65lmfmv020v6xb637yyyi1d335nugw2z i2olyr9mg57qp88951ri0e4hyne1ix5a3w5cysdzi2im1gcdhfzb2d4qu9qdo0em0aa 1m \
-3l4n7yh79lps4qf437f73cpdir991a7mc5784ijh8g h65a0vm4ioouuv2qjjn5wg9khvqff4txgedksnxbwd 24 -4vk5p5at9py1m4fhuw2vpkwyzllp979h99jfsv5g5c 0 1n \
ksbvp2iynlpo5felyf8zmx6dbhgxbf2lr23guxipbl3zcn9oseirsvb3crjfv8po127b2hvv3se7hbwz038qvdk6r5jnozo8ahog \
1q6ptjkio2wdy8rqofwtd82l5gnfka9fl09l3bxai75pf2al9ig5mekkcmunpf9ur5m4r02g47rri4ow1emvltyjm6dgeujawvrql 1w \
-148d907oovphh5w9blhrhb8s331s72qmoi5v8f0x0nfclindmvtid68sku6xanrbv99qh15kopfrfjjrp4zojzbihvhp7pjh255a8 0 25 \
-ad2xu3s0kr4y0pukktscjv8mjug8nt57oe9x3i0zsxevkzakv17bkuqvjnocxm99frl2zmi3lngv36kn1bpl46kc4fqe9bkzk \
kq8luiu80ysnex8w5axseov1tjt6rf5703713z3i2dwh0rj365dvguus7m7wh3a91vdl00tdel961kaogvmj9zije4hgy6fmyl8v 1x \
-4a569wqiph012rvcv1oxqaxvhaocha4mvr4d82k86pwo173mc0obmghgshuky2i3bbpxqaor50880mzz9tavhkhdgu68d51be3gbnk6erf28 \
50exaqlextxz1cwunzm51apb4bubk2t905aaihenbxhiryrbwp5m7ttdcocryjhxjsons0qi1s8en1o1gs4z41era5w7llglaj8b5kdws113 26 \
a70nm6yjskyud1300ss43g64c2egnxggnkb68shzaijsw7yf8sh98tiu15s451o73iaq298crpcarv1rh9z1jrp8b4bk0z91edtloc9e9ds \
c0ztikmlge9jagl8srvjabacae0rql5eer33mrdjztyunx0skvkoiscw1mg9i3lfpwudv8ysx2ykqiehx2qc9ozf2sjpftwmavr565q6o2h 27",
  "-ci2ih3udci6p511nai87qeyrvb0joauzqgsqwegkldqahod44s89dta5x3agvx174x9efhqt8iz3ld2fq6i0nht00oingldl8vqmdngjjpec8b10a2o \
ld3f5h9alsp6hcojrfhr7ct1ism4nac19y887lo37dhidhfqrjz7xpajwy9qpcg32zs8i1l2v9yc8vg0hygq20micojz87tf8g3wh3hdbe2zi1fhysn 1zootd tro8w 58yhsnkfqvu7 \
216k6n9ifjg8w @18,1 2n9dot1ovipdl0qsgfz7k @11,1 38uv1n3z9o6ihc85emm3smolcm5c686dabpslc @u,1 4hjd9lzp6ewa9azlzyid4ocmiv94s805l67vjb01x4w @q,1 \
j6ljs1akyj2sraafeg79r1ff4f0my5r6cyw7rr40s7bfcrx8kf71o04bnzu65vxhsajxhky7ne4evhf67dcdt4u8gjmm4c8l1ww74 @g,1 \
ahyz913vmwlej7vhph28promszdwvutdqzt0vat8h8zhgufqdjsg7jhkr5sqow55y8w3gvz47egv8z523yd3uaopfwh1hhcnd38th9mmza3kvls @f,1 \
1l423bdwt30ackbkswsrqgpf1k3bern30z73lf8ke6xu03or4v9kbhi3sdhr9djqrd78ypv6qaodv7zgj7lzhh51jcbolw35hcg00m20fmm4nokfkkhnmm80 \
x4gt0ksf241ptu2ad12k78u4kwl0fvh0p0bgvppwo3vevbtpkser2o9l9aezn2z99vc3wypantlaomfcipb7floyatgugnrilyw6050hq36c4d81z2u30j5jr9 \
295m0s39ii0z1dpsa1a7n1tf8855sxz1n5v08hmw5b16ssqkxw5yiwcmggmx61cua9j10kbhiwrxxtxw19v7gip8mu1i3l5wc0n7dymgwm8lbpckhop2t3a92ol9ibk @9b,4 -znzml @ce,1 -2qfxd \
7fx28 -n5vnf @2v,1 @4,1 evu4g @13t,a 1kpdsz 0 @13t,8 @8,2 @9n,e aqs4g8yefyj1vk8jf 99sffu2xl5auz8oow @s9,6 @9l,4 kx 0 @s9,4 18d 0 2j 5k 27 0 @13e,2 2 \
6445vb 0 @9q,4 7a8mt @ig,2 28mc93 @9q,8 41bd5 @9n,2 318dj @18,1 1 45vh7 @f,2 2y64d @iy,2 4j5mr 0 1 i4mjn @9,1 b 24v84h 0 1 24u5i3 0 @9n,c a @sc,9 @75,3 7 \
0 @s9,4 gjdgqj 0 1 53 0 1 a @i,2 7 @82,5 @16,7 @r6,g x @a5,6 @3,3 2 @9t,5 5 0 1 b 0 1 z 0 1 171bul 0 1 fcc4zd 0 1 12 0 @1hs,4 @1fm,6 @12b,t e @vx,c d \
@c,2 2z @9,2 gjdgq5 @6,2 j @1o,5 @ul,7 @3i,g 5mhuar @5k,1 -2273l9 0 -1ibfqr 0 1nre9 ntc74 1kh8f @bd,1 c705 ilsnk -322tx @6b,1 k 9 @c,1 fiq4ug i -en0qtw4p \
j5s9jd34 r gz7gw7ewxjr 1s62r3p10p34 j 2lm4k31l3 zup07kxfk s -9scpsawlbrsn a07j3d03ipsao t 8m1qybb96eb0hd3rcy27 esjkkibeyq62a0xm0qts 12 -37qhd3o2hukbsqgw \
jvkpachv6lfgpnsh 1k -ex7n6rpk4dokp9fk 1nmq3v1hljsae4zdf 13 -16xixh3z7zr3gqxzjiaei1julnlp3tjpc 188fnv6bgnrc2pxp38t6si65zy745juu7n 1l \
9vpc31zqaax1qz06hh7zdhofv2oosjoqo 0 23 -gy7hqgerd23zc1t2soj3fjfmu98cfctmo 0 1d -4yjxt3oro7syvtgb3i7wwnemkdqx8y5v1w5zd7 \
jo56wb2ar9wyawtm5keuovvl57vo86f3rpxelu 1m -137atktqezdb8gm1t9jisckrld45pbgrygn4sg 9u2lg5j5dmyh5get2s7fcfxsklxu437jvuypax 24 \
-2eqh4j30d5kuz7lfagiecby14htmqgbejigow 3a0v5dudsjnhptgxoxeh45b9ivba1d2immbkfn 1n -1rapneqiuf302hrehh8jnpxbzhois0mejzzu2a14ow \
1mpm6xucz2x287dpcfd07ouo4k4r6iu7z15lawvjnat 1w -380vdx57dwpj6w6cjigdi8tkc3tnkqysekho8xlbefo 85k2yp7svelb50wiq4t12g9cmsnrwm73v5ryikdq8i1 25 \
-nyd51e72v6od2iafgvr0i0fpqi0eu2l2mzizj4l5nu @6,1 1x -a5g75m7j3226g7xatg7qrmu4qeabz4lpncfkak7emxg99id5pnss6 \
ai04uvd9ncb1r4q92gp86fr5qkts7vnciq1jaiu06rtv4aw8zfto1 26 b6tmxdshn4ovj6u742t2dqzi2cvkdm2sq93z2nde4wlh9js0c45c0 0 27 \
-ceukpaq5te19724mmkcoodrdetrod9x16cpt8amc55y8zbtmimji6vzdirrx kvoze6p16uzzcp5urlarbf1nm49jkaja0291e7z8lxvvbca06eybkwjd6vre 1xu9lt @7t,1 hf9zqq3 \
2uo4ekb8twxs @15,1 a60dj7dnt1x67spog @14,1 bk98xj5ja59xtcsx1b0tnzdvkiyum2bmdc @u,1 52vzol8swuyjssvyke02asb9pq5t0fjf5licfi8 @k,1 \
wj52t0po5hx75v9bpoagswhxknfcyizxzui78fhzo5c @j,1 1166su1yt80v3f9emrpt2u5v297fk1td51jtmoxorm4ex4grax63x1c \
afuhp3cilfhzockxdsndnpitt24rs59n014ip3zmayxxno5037h5sg9olfvp oxgtkufco9bpdaohma0rg26ky9ao08mb05uvmngrp66zk7yzq32u7mayvwcm1i8w \
fgr6nq00evhxwk4de7zlk161cwfqxoprlhwiw7enjrjppt1jf5dxmaox2xlpfxj7wx zoz8yzk6xnjz3vnep2z5vfzluo4zwjlg77p7q0a2pdznztv3gsrgkiqse76ottq0omzikg @ks,4 @b5,2 \
2667vh @2f,1 700sd @2t,1 4i3n0x @ja,3 0 @b5,3 2qfxd 7fx28 19y0t 9awbs ax2jn ilsnk @b3,2 c5i9 0 1cmgcz @k,1 @b3,2 1inwp 0 1cq9p1 @i,1 -ftlbbt @8,1 -dmfjhd \
@ti,9 1sbhwvm0coqekeiiz 16i9gt9q5d58gz30g @ti,2 577g7j @ac,1 @av,4 @b5,4 @ti,4 @a,2 e p 1o 2 5n1tg7 @t9,4 4 1c621 @an,1 2 cuwnef @b2,8 40d0j @i,2 9i8n \
3pyj4 1 1fwyl @b5,2 1lbj7 tro8w 1 6lwkn @13k,2 6lw6j 0 7 lvnh5 @tc,2 2hepnx 0 1 18lzzj @ks,i @10n,5 2hmsb1 @10k,2 6kubop @6,2 5 @kj,3 @9,2 @kp,e @3,3 \
@ks,7 2 @ah,5 j 0 1 gjdgv0 0 1 1b 0 @1cj,7 @a5,k s @1r,6 5 0 1 1o0jnp @26,2 9vbaa7 @c,2 @132,k 2zvp0d @9c,1 -136nth @41,1 5kvm4t 0 d2ju3 @4b,1 rwgzb @6,1 \
8vm5h @43,1 -4jjjp @4,1 o 9 @c,1 1swfbj2 i -di5tpevd k14a83q8 r 2phfglmzcnnr 7gc1v3j2x2ww 19 kxphb6rya1a6wzr6062gj9axwe41bz339 \
1auu34edr9lddag2tjsgy665bozdoij5ssg j 33pvj907pntbyt 1a2n5itjjq4lgw s nquhlhvhby8m2e0ht 8kliw0gxlmymr00xs 1a -12oszshlrwf2v1dfuxt9e0nag6tibu9hqi926ggx \
2zrvuiq6rl4s1q03z53632oi3uxvb21knjrwve9s t 4pywxyjplfw1l4mw02pf1r71 1rh15qovckqac9bo6qdm8m8o0 12 -b0rs2ox3o2ccc8yj4sn4 16n6v3k7aosx3ckswsj3r 1b \
e3z6l668lx8bvdrgxxy4cdane2vdrcrfxcixrzhcypw2kv x919m9ugosge344khbtotibzl6z9i36a9xssmh0lgtep40 1k -gotuvc4c438ex88rin0g @6,1 13 \
-3x4h758un9hqwrzj19aufsquew6wd9mxzfxts bfxxfzn38pzogppwfjqgxniursfkmjeefc4u1 1c 2jx5cf28v7qdswwhct48tdyluuzzg5qkhc4o3iyxdplk0qujdvhdwlq550o \
3lh9z2lafx9yp7uls65re2xo8d9kkmkd0ewr367c2zxqk7gctfek9kvabcp 1l sa99q8h1v7b0ma94h2sogto40e9io485kc8w @6,1 23 -9e8r9ji7tx3b9ijn7a8xiejz281c6lidu6800 0 1d \
55kek1ml967no7dkt8u5f0cq7bm3ta1vs2qdi0920yno340sh2tzwvjhyaulr4ap295p 10io4ft9csosrxeiamlwn7x3zmbferopsrp561rvu42dw5rv44lm2x73w8ap7gme5jig0 1m \
-34mw3sxq1h0guq4um28ee9tcol87ccjoafkm80i9ds fm0oi7f9pts1uubmg9zamr8ukgh5kn4ashnfplm3s9 24 -1d3zosv3iu046sb8lx4yi6k6113g0lhanzhlt0k64g \
57c862h38lxcma3vhfbrjl2y6thpuvpflhvt8j7d9f 1n cijhfsqn9xuvwz91zd8dtg2zxbetgxg58kqjr2cgwepo6rb62pi8sevvzjgn37a2ifoqqkfux85cy6tc8iuuzesaw0d50iiivc2rk \
yjnj1jzct7g7zfwbh1uzxjlwru527vfw0a30ydrjwij8w4bc9s3l91boirl9pkff2pldpiei4ghnvwk6oqpdag8avhqp3qr7ymw7t 1w \
-nbljgrw7h6c5xkbwml7lnnctpizt9zvrxhzdx8f8yq7uy9q861uwrdeh9czwmv8ubco6s99g5bj8ok6kq3ttwtflha6kszxber5s0 0 25 \
-j1sko0s0bk9ysaabgdizgtq6akxcx2xrmh6c1f4544g0ewzziaov92ptpgzys047cx8t93tc559grx67peafxe6bjc8593zv9c 0 1x \
-2gzspcvbvfgqe1t7kgiyx5htrk04jk4kcpsobxxnletwpm3zrll8m1q5g674jbilro162kj5h1qrbiqqczl0ldabeidybbl9p5aijg46jx5wg \
2yhveudaw5ztdu46txruqoelv3mjisf6xgr50fozkc89ykk37yq2cer580prdzoypgcxh9m8z42vwfy49o6v5yojdlgpu41b5saq4fxkygw31 26 \
2hrt551xe8xhmfu3ijotam51rm4745wz723ilef7rgf809g2t39e2oo20nzyin5meqjl5jt9b8tbnovojel9bz81i6ntd6xa2z5o0kk7q9pmo 0 27 \
-1j3ufzvanhvekb9obk8tcsomx8mxwiipete25hhdmu9yrv9f86mjygaah5pbil9eph35l0xbo4xhwcrni12xn41n26vt85ynhir9qldsughcjwtozxfk \
2q4gxdp5531fxpvrca1cs8pcajy13omklnt0u9h5hla9hxuemlmlrewa2jge3stsltr7zcg67iqxhqh7pn02hf5kge00eugp8j0ieb6yn9jot44nzcqr wg7nrj @23,1 45a04xma1zoz \
1nmoews8ncnb4 @18,1 6j6c22pucb416m1lqornk @11,1 44u7ldwlj85qjj7lxj1bs2wymmhute5qcmgao0 @u,1 598rwty7nfp1wajwz5ryepa36vj7vkkc1yesipkkq9s @q,1 \
c41b0le88qm2l99z04g87333l0lkc1zqn3v35cbfsfn9j9yrxnh3y8q12bvar458sac83r611y52c8v2yvyqif3woq8mt9qcqz8jk0 @j,1 \
2fhkd1bmfb368ssh0cdehlv1rq1i6jpzuwthgrs5nfa2s7u4wa2he97nnimizfvc069z4lw8st75y9cb7b38b808n2ceni31z26amj5x9z6illb0g \
86des53ff94bt5na0u42cq40vnu3b1vpszf2isfggrushtj7vsvta8ou7md6behdth9ny1cimk8sh7fn4x07g9gpd6018je3pl1j6xkvxsn2fcdzy289 \
mh3ysbdx8pqe83n5mgzp7781mkm3v4w2utvhltp33ostb9c38lx4unjs9rjjfmcpqzyudczvq3yaeiwyuwj3wqxkwinag1tfoix4dlz5v3pr49ea5jhukrgg \
5n3sp4ydkoyj0dtu9a6cnntc98vmkv0861hzy64ehd8wc03idc6typ330bzvnghu0v52lq7k7ikwz0so76jhuycn1rfz92bvtmjkt4t94m74wb853mc1yw8yth \
dt019ad6kbi898l60zfmwwx894zmucyg4vzkbbne08l6yeyz85g2eb41ieny90h7uqg4syna84ek6vid69adzf2me1s0nrfpnavhumcefkh0sb1enc9v1etpdi7ugw @9w,6 @l1,2 -1e7emt @q,1 \
-6d2h9 @7o,1 @9w,6 @l1,2 oh20d @c,1 6h1xv ntc74 @9w,4 0 @uo,3 @9w,2 2a3mpf @e,1 @9w,1 0 @9w,2 @l1,8 bkf5ea14etvmu3dhx @l1,3 wnphv ntc74 @9w,a0 @4,2 7v 8w \
11 28 @1di,4 1b 2s 3s 1 @2am,3 62u4dx 0 @9q,3 3 @9,3 17kwpl 0 2 69euej 0 1 2t 0 6 @5n,4 @ah,2 1el05 @9z,2 1rvc @1dj,2 5ar5f @o,2 fqbpz 0 1 4q317 @a5,2 \
bt7g3 @2o,1 b 258zyt @c,2 jbdpz @1zw,2 @wc,3 @a5,b 1 1 gjdgxw 5 @c,a 89oqgy 1 3 @f,1 1 3 @6,2 5 0 1 l @9,2 1p 0 1 6uk8kl @c,2 2u8zj1 @9,2 1r @6,2 9 \
44ud8h 1 9 @6,2 b @c,2 2 @9,2 @x,3 1 @6,2 1 0 @19,5 @1i,5 @26,b @ae,f @3,t gjdgxu 7 @f,d 89oqgx @6,5 5ighna 1 2 @9,3 2r88tn 1 5 @6,2 8 0 @17n,4 1z @13,1 \
1 gjdg0z 0 1 9t @f,2 1n @r,2 q @6,2 d 0 @o,4 b @l,2 4 @13,6 @9,2 @1c,4 @r,2 @1x,d @2r,a @39,f 4 1 gjdgxv @9,4 @fq,6 d 0 1 1g 0 1 4y8h09 0 1 bl4zsn 0 1 10 \
0 1 i 0 @1az,4 7 @r,5 @109,c @2fy,w @3,i 15npaj @ak,1 -i4k9r @a1,1 -hodqt @ac,1 1cd94p @a2,1 ajzb9 @ad,1 e2it1 @4,1 -7hpib 0 m 9 -2gdwq1 mt18m2 i \
-32xrq285 5mq30k1s r 6ll8imtsdap dgxybp4l2bk 10 -3xx6t 0 j 2nm4wtuz 19b9q8b7k s -uqt5lc5d913 fhww5yd75i9s 11 -d2wkdan44an 2xdt9xahr1g8w t \
3kprej88wwzyc1sbedb 4mcker8cuqurrbuh98g 12 -1wnu7hoqsiw2frhqkth cunp9jhm90ftydtn8t4 1k -1840mswi4r47myo 6wo23zubruuq4gb 13 \
5xm8wvs8kxjrcnbvh6565loc2nf1l40 6bq53cogslamb8z3brdoyyapftmxq0td 1l 1f60wec97392uh7sfyfu2p5rigxsqc5c 0 23 -29jiat30k3eyxblkr5dbvri21gpl3jsw 0 1d \
-121600canajvn0six01ozx5z21e7490czrjzgqwka41uow 429ggldnhwc8603bqu72n8piqpduqs79zfa2iqbicc6uar 1m -2xdgymd8b4ix215ssw8rf1u9ueah5ns9aw783r0h5yps \
tqxutz462wztwcvodgoy0ju1rqm486d0hr2ccob1wdlf 24 4c9lv4c670mldq4uabnnfkt754igoan8ctuffa7y1z4 6fg5h5qqwa15en3aa13od1imjbag7khufpd5ys74w6mp 1n \
-4hrq4cujzyms21jeqzrggq53umi7ceb57hvgcoqksilb7o3hmo 4j8uion8ozaf4uy4po8oizmb093vsn7r0vezdfd5jnr3phkvdrp 1w \
-1rwwb7otpkuidzsufkychthqm3s3c6seith2ar42ge6cowvh679 0 25 -1soik7f8gdkpcba7h0w37ocolfwegzw2mrv2zhplxfv3n15sab0 0 1x \
-5yx9d7o02vjv1i0cxytqh18q2l3i3u4ycbdpqsehr6mjyfka8e6wwd620pkbi 6cpe8g4dxqfurn12k7t12kv2hryeb8ujafsuxm0svp01mzc4r9tur0ex3tftj 26 \
6wpb5i4m889yavnjakuak5j1o6c3hebv1j6t37l69e8lurbntouks8i3vycqo 0 27 -5v2ch4y8ky1rfqjpkwym7i97dt9hk1v4xm1nzmuru79fdoxg3c6fanif6ehlz66m3ef0 \
9liga2neykjb94hhkiqxkx10m7cl5fhxxjay2y9i4itpxyjptvbq0i348nlwstnpor9p beimb1 @1z,1 phl806b 46vd2u7tr4e8 @15,1 swtrd4syvic0ohs @14,1 \
17carqkwga12ytidxvaqd5opbfoftfbb4 @x,1 1jyerxoxtn1m1pqzaqcow729xbe9z9aq73tafmkh3edpqm8 @q,1 1v6x1an36svjvg5oo8243fsh77jp1gywbn0dibj075d3q8fcmf40 @j,1 \
h84rm70u66f6sspcb73b950z60obejx9lse1tgi1weirstjjajghgeuzmybwn4 @f,1 o4sqm2uvoo8hqhqt82tm19zzlk0a9cgg347yits7895uerj9pvx22u9rv5nlbsahz8iwca2o \
42p68lwgi8ukzbdcqgbnd6oabdzlv0bp8r1k6btvh6x8ll2gfgp9u2736maebrkrb3d7in0pbwh \
944ovorqx28z0jhsw0baqipoplsv9pp8x7ec9ore2l15dboxlq99bh19apdq376kr8u90x8epwa9tq8 @fq,4 -3tm87p @2t,1 2qnus5 @o,1 1dezf tro8w 33nysl @4,1 @1az,4 -7zzpp \
9awbs 3mtl3l @8,1 56lcn @gi,1 81eo2j @zo,3 1psp 270g pq5lt @6,1 @1az,2 @ga,2 6u9a3 tro8w -g4qucb @8,1 -e70xjx 0 -18tjpqy6x 2cp5i2aah 1zv8jkgm8 0 \
866xp7zh0jkwaz 9q6upso4wv91fk oikt3nyf1mqowx 1cmy9kzcokc975s 2p7srcq9rpayxh 1y1dccxmkz1t34 l3tx8ubk7r1uyz worqsvxw26bl7w ogrv4r @16,3 @1ta,4 7v 8w 1h 2s \
@a,4 17 28 28 2 nix6jr @1km,5 pd6m1 @et,2 ijrsvn 0 @9,3 6 1 @qd,5 93k0b @1az,2 i2ks5 0 1 2jt0r @c,2 to6nj @u,2 130n7 ilsnk 1 hcaex @f,1 7 3rkkh @c,1 4 \
2lxht7 @c,2 4p293 tro8w @q1,e @2d4,b n 0 1 gjdgrr 0 1 3q 0 @p7,4 @2ev,6 @2d1,w q @1uf,6 @2gm,6 2 @1ul,2 13 @f,2 3b2oyl @6,2 d 0 1 i @9,2 8 @x,3 @c,2 3 \
@2dy,5 @1x,t l @3l,6 b 0 1 gjdgtg 0 1 2y 0 1 c @1l,e @1c,h iirc3j @5n,1 -frlun @5m,1 532v3j @5l,1 eyv8j @4,1 g193f @8,1 jtyon @6,1 -3abn1 @4,1 q 9 @c,1 \
27awc0i i -1bpdaa1r 26bnhn5s r 3suxlyvyqijj 93vp5ves7y80 10 -7xc9 1gglb0pelfk 19 g0f1g0thm1mfnnd4n6adcot8p5dgu5pv 1w83i2ls95x9983qetessxnnxia3bn6dmo j \
2l7tw0f4tp1kc9 r6ht409tal134 s td3g4j8gad7kvzph 740g36yxooeyfsl2 11 -aazivvz5jk99 cn4sloe3vvel82tfk 1a -37z60vfzkkllxipapy1dtx6k6p3bafvy86rmal3 \
7w3z4n86rouha15oo13b98594n96ei1jgvaxz28 t 35atusgebct31ftv5i8f6ygv vt5kx6sv7ht4o5hyajt6shvk 12 -2s3xn0g4zrc8prk7puriww23 7yae8ap7svga61dhkmyap4gw 1b \
4y7u4njcroiapjr8wnyvc9x6ib03l8mr3ne21ydmyau73 b63nbhpkpo0kg9jaumwv4a27bcx65req82xw1vx5rt44z 1k -f5rq7xnek5lxk04npq8 12gv2c59jkgw915huyyv 13 \
-1o3z87owtww0mugwoxpnqporxswei4tpo23o4 5c7gqfx2vvjsnn9ab8ffx8c0086eyil0nx4dd 1c utj3jhgatb5jos2xa4gqjb1ba4y9or3bpb6t0rwo4ycdwp3tq0m5y2f0u8 \
1bzr1hv4gqscdhuan7i59s19fpbltlut2uil2mstl88pun2cxmq175atl81 1l cwi52u4izxeiis644madtnydppkjr7phbdvk @6,1 23 -44v052480hnn1hdr8wy4nl3ju9e462v6mw54w 0 1d \
1xpwudnzboeqntrr9z8ly94bz1u60xmhuy1esgs34qiadm6jsnfsnkffoxtutd7p0f3plsa fhbynur7lc4ts4sgzwk4r321rlmvhyhxhcmit05q5osfiq78vu9jgmgorpb2qiqby214tlj 1m \
-2nt87p8i9iaua03xcqzzkr5gtgkejbzsyaf97bwrcu2wuy4r8 ceeti7jx1xi6tfju3t48nbymcgex3mmy4pjvt6zmixtuc33qz 24 \
-2zb2li2pwyxjjh7uwypwjh8a6cvus1eb5hn7lbqgxth4jspts 0 1n \
gp85vqu2fbzsir90xfpe2jmhbkuoxelo8w87280o09msyyw6tjt9vpezc9x8p7nqn37o7uk67x91psm81n6s1syf00asrmemfcpi3lj3dvk \
1ckyl2kkpr39wnqda6x3sogizty6fb2dlmns5zpx1vngt42cixzjhia5wgzb1wtpiikjepkkje02o6a9itex7v3bcnsknrqqde0l88m16eld 1w \
-2q1bqwjcvvass5x8c8w98wg6122qt01b2pr4ldlse2f6uoivi1fkakubctggz91pu5c5ksqig5nscjxg7b6eicmhkrdqb3mtq59kd9chkjcw \
41qvr7pq599tpz73ukrbe1dkzhuj9x74svzchz5r5myefc71ktymgiuhpexx5qh4jjpm84ppm6080iuskg8rnl9y1zdpzb87461ropu3j7s3 25 \
-1fm2pn8tbpowo8to79vkpb41ai4rcvf96nl67x7jd9vtkax2d9uird3po5b3q4zho1zw91fvcj25rigwp4tlvi0zcqzlmzkfy92gqzocg @6,1 1x \
-2jue0qayxsbkr305jfxy2jtrq8gtxworbrjo07n3jxu7q5bjxzglokssmi7whi80t2rwy1zbpgcc7udddhdxtzalb64zz4o6t64kk27zs3n41k097fqk \
2whfg63tfufromz3h8dfbcnktsnpcbg8fagpn6bvf998nowh3snav0k1eczy0xh9uomiajnhswe0qxcep6mskvjamc55hngxqa2swbc117nik03dw9tj 26 \
2qdru2nc559y6urpn59sf2gatfyf0hppcbdnme42ftgzn5x06wvi5lv4og46boehbj37zw524hjnvpkvspoaspf0uswedahof3j3ycaz1vcip9nt6dog 0 27 \
-78x3iczdn2fehoxkjskzpgbadn2r7aynczs3b3orelvh9qre2h61gekaxhwt8poefu9fhw2iq4uffenzol7fheo6476javzef2g4bxkd0hfq6br3a4h0cit6xs0 \
caf8lm2sw9yv6mwun6gx7lo5fp3e3m0kqxxtbktdwy28ej4jtnffg77kq99r21rivpkf0woegjcavrsn5itnru07rj6iqmhjb9p15jg3swhv6zba6ryr9x0805d 13ng609 @2b,1 322wiwfi58nz \
20v1laza9rls0 @18,1 6xqa9fb5cawsmswjlhq8 @11,1 1no8gcd9qyw9u6juukk2ot17ddroz1d14194hs @u,1 3tjng33f7s8x217feg4iipp5bdk9c57bywok8kszpgpkrehgjk @n,1 \
1in529bcohjjak2vn7vhx3w73yttfq814qytf1ohi2j7mrto9slykjo6gwzsixzuzssxf8ssymeosudqjgleagsgysuaidceb57yhdcm5kqgw @j,1 \
1f9ix0ragvqu7vol0279t4wzjxxbi7a6c1a7f2iykumpswhu4f7jf2jyoowh692iodkq3963slx12gpjvtgs5amk18dfy3yxwt6rrxlank03113z1pb754ow @f,1 \
x2qd1yrssku3ly98o0tyqhlkm482bqv5763h1ln6axg01lrv9je9v8lmd2n2jkkzlhyv3ymm7poc6m8wcgg1hgse5v3a21q9rt0revo2du5tn6739psa28g927yrrpc \
jt2it0rnmbpchr9qex4a5aomr4o069xopog8llfs163jk6mm4rrj0jgz8wyp656jujundydghzrmw7ni8abt3a6jj9zkgzrfdhvxpfytwoxhjfzg7czjguwyqjz88u634f \
1aonuhi1lzn2r0t46nqpb60b0dd0k9uo77s8o3i24kdrfi7oepflx4xitkmax5uoqer9027109ce1k4h91qhhfor260lasvj5sg7j9sxbkfa1hexlvz8tcx6t3ivrkn72pmalts @bq,6 -3mtl3l \
@o,1 -1hg3f @2z,1 -1jdkn 0 @bq,6 -2qnus5 @c,1 1gi9r3 0 ltzrl @f3,1 @bq,4 0 @1mp,3 @bq,2 1txb5 evu4g @bq,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 \
1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 50lvdmaod2uajbnkj 44r39rdgd958o5zwg 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 28f5a9 \
@w5,1 @bg,4 7v 8w @1o,2 1h 2s @8,2 @c,2 17 28 1b 2 azh6f1 @2qi,5 bs9rd @6,1 2 dl9tx7 @11o,8 dxtxz @9,2 aosjv @bk,2 a34bb @6,2 qtdrb 0 1 dx85h @u,2 rug87 \
@328,2 1ndg3 @2qf,2 2h36b5 @f,2 2h3a9x @1mp,d 6 @bn,3 3 0 1 927l27 0 1 7h5vv4 0 @bq,4 @7n,8 15 @1is,4 @25k,5 1i @6,2 gjdgu5 @2e4,j x @302,6 ahlxwd @6,2 \
10al65 @1xo,2 @13f,3 @10o,b ew2rop @32,1 -bzp9h @kb,1 am88l @h6,1 f5z7j @3h,1 qd1pb @31,1 i9pdb 0 -6j17 tro8w o 9 2cxtwo w98poj i -orcktpc5 13tmr9e4g r \
fuwblgg2sw 11ic78nl63z 19 17ttlk1lh6kkx36d7kp3kkn5vzohse5ur 4mi62awalz2vuge3mmsz8jjckahawyn2bk j bhvid708hrt21 363azpy85urz4 s xpbs1t163mjb3zjy1 \
9fmx1f0tptvj83j7k 1a -5fac9asdu1jym5xv5d8wcownehxt7raoyle6pr d912w5nubxnwlq7ksbn0mv1nohuv1s4jhqy14w t bz0zsq3um0abr8cblre8med 4fj1g5gq1rw7to2c7wb4rhl0 12 \
-5qaie62z7m1i0gmbpvr4 ntfizd16s5kp4w8ngez9 1b 3yxekjeaymffph8td54hkxo88xh35ob37gfw5wfymz2bp b2c1nl6sy1q5rslpj6pu3th74b4w6ziq3zt4ubzl720fu 1k \
-9akdgsnvxa52pstcncow @6,1 13 -93jqaw46t26rcpmcy52ej8inpuazvmfjhm1vk lelgyxmh1lklmgchger7jrxqd1ev8kuvx9lc1 1c \
af2w3f8g9b7okioacn1840z1svm9perjlch4mbe9tn15i9nf14064dw1s0 esu5gtsn8tyifpk9o1gizxy0h499pthj5nkhuxm7io6mfs1eggxg7folud 1l \
1sim5sd992fi9scwsfxd6g29hajsfzo31fqbk @6,1 23 -hksnls6vgtrm871r0hk4d15p5907048x88w00 0 1d \
hdc9dh24eauhw62qpc2kmnir5eqd2ugvne8zkuq1gc7nxx0ivn61cxbhlhp53kcow2h 34moxegu824v36sh3u3syrfdn76re6pz7p7n8zm2x0m2fo0ezqc6lg1hmr858m64xzsi 1m \
-1exink1xwaj04nt078beoixxtokvzcsjqfo2evhfk 76lqxqzkwbbvjgzhcrpid64dytad1hwn4bge83qpb 24 -j39c6ibiigteqy7r38e06ny3pi87a8ioj2dk0gohs \
1snfqfqw82tyvv8vc6xdlaj3hpbl9dh5s2v3k0xobr 1n adl9tme2sehc8cgy4glpvqj5di1n6w32sn9gf037bze57rklnwnuadeduyr2ty0bg77tt28u1zqjufhbt5bw0k17vz84ca9emtc0 \
rla5enp0bo4mueiiwgj8oce8h2bvizy09jkgkhk6een4mzbj119fn9xyok9v9r0510hry1ywrpqnbnflrf6xt38lehubrruif2on 1w \
-j8wpdimmmg5hz84mp0qql8h3w00bg7byh105qzyh1s5ydo7lsdb2y95ry2qkr7d0m00jthso1jxnlsboy8v875cvkut60czbcao0 0 25 \
-uwouwq2sjw3s06ospiz4ytr3z5uxhllavktph28vzcznheqcq33pemhr4qrd2qb6kppb614faj6f098xpko347yvecb48vh1c 0 1x \
-a9x1th6hm8mht4qwrgk4ynf05jvnvh25wpvj1ri0hwfefd9fqv26y0x94679kub99fon2adrk6gpc4h2p2uog3jbjku3pygi6lce5l432c5p",
  "bzr3zcd00w51wlu9wrh9tmhow4eeppqarecwmq0907g88s2wr2yikqmo1vjlkuqbnnq60i1zbvfw588fs60bzabeh92op6cfyu1sncxwwrdy 26 \
5gu03562nlbo5dnruue7wtp94yiodpn3gkrz5mm5oqy9burbry5b5sobicme4i4ezbciwl0lcgwt39aw6gibf3y0qs5ka2m82cfs66wj6ayo \
5zvjzo6i0g2iyax4ydqmwt8ug277cuv5dp6gbd04i3q44e1gdjh9adbc0xrssfd5ttv3090znxpy2m47w305zn5p8mjccl67zf0wbogygdoz 27 \
-2d1f954c5w11qq2ydt0me5bzex07lt1m0ch3p1macp6u7uj5lc63851ty5dcjoxuz00h44a0y4od47f4plsc3hn5eyddn9qaerisk6061lk98avmp6o \
45tb0w95vuy3rvjodo30jb2mh8kjmrequ73usmc835qunokxz6b5m7i5e3dwqanbvmq5qehi23dmwqtcknk97cj0e7o5hsamj0ny9i396ddv45xydvd @1y,1 @27,1 54tu1phacd5 3pd7dqrv9q4g \
@18,1 3lexs2ukibb1zwwv7owzk @11,1 98imhpzwb4mi6shrwhbmpb7hjx74cqgxmizuo0 5dyb7b8oo8hwnlqm0ks4rvlah3yrs4fhc8lao2t0z9 \
1ysun5tdvebaf10pm4wjlye4p27aacmhludgff057nk @q,1 bvbzrmukmihcqlr8mqhh5oeunw7qkue0akwmzn2kr4xh5dz88uoo0xdl66r9nvg60t1d7ac84d9d073emcmuvyf2gh28seohl5hc0 \
@g,1 2wt8tw1jdrd56vyt3gz1pjan5xa659bc4xsvaelm6pq3s2r8kshuuxlflk46a698n8snerewsu8gag75us9qcvgpqfw877r8uhho5prct2uo1vr4 @f,1 \
be15pb5i3b10ybtqrda1m7scjzj5bl21neg7x7738lnm2asvxiy3sr3ic0b8ux04mi6uab2hw5qwuts8yimnxatuq38q54dnez0e068hho6e6z0sapmhy4g \
ewm2m2cyfmi4dpsqxwyyjdiu76hc7squuaj75udtmfa88ru9b7asxcfco1s0rlmqpxlnpgdne24rg00ny54dx1p3fqxo2zml8427smxdu6v5bgxdw6o1azi9n \
zkhse9mubq5iupl31zwh7c0xwtp8ihjvmd95qu3uqmq0b67c03nhwu40urmsm8rmkicmc7o11tl7heccsnkdf7i00qdqjyltv25b9her5fnd9ibnstsfzqyica2tc 7v 8w 0 1 -cc8hh bwo3k \
-7bxqb tro8w -213j21 @q,1 -2rs4z @31,1 @10x,4 -80x3bn @3d,1 -1jocmj 0 -ezuhh @c,1 xm9hh @3h,1 @8r,2 @255,4 @8r,2 @8v,2 @8t,e an8r7a8fpqqepmxkx \
89i6jiqwqiahcbzsw @8t,4 @8j,4 @kj,4 2j @2nz,5 11 28 2i 2 yo1m1 @3as,4 4 189bsb @kj,2 2la0if @92,4 @8t,4 5cmrl @9,2 2yqzz @10f,2 4xxq5 @8e,2 emql1 0 1 \
bf9zt @c,2 bf9yr 0 b 24ibqv @c,2 b0ml 2dqf4 @8q,c 8 @1qu,a @1rx,5 @2ze,6 6gyra 0 1 g6fjc3 @o,2 f @i,2 b @6,2 @2o3,3 @o,3 @23e,7 0 @8q,9 @3,f r @13u,3 \
@c,7 @2x,2 3 @c,3 @c5,2 7 @6,2 3 @43,2 1d @6,2 89op99 @i,2 a9 @3r,2 d @i,2 9 @9,2 9 @l,3 @4f,3 @c,2 @10,4 @9,3 @1f,6 @1o,9 @3,g a @n1,9 @kv,4 0 1 ffja6m \
@f,2 13u6p2 0 @p1,4 @os,c @1l,k vk6ld @35,1 -1ytxs7 @2d,1 -177z3b @2o,1 1ar61l @4,1 jx5sh 0 d2etb 0 -7q5ot 0 k 9 @c,1 94zshr i -1yar9o1 3lz118g r \
bxshg2yicv nv3ksawayo j 67ukyxu9 2jxrfkkxs s -uusnj08hb7l cksh9cxp3abk t henerbv4gaqr8hva4p9 nlwp7yxasa44gt9pova 12 -50w0rm7i0xae58g ugc2ah7opaloekl 1k \
-5zek2grillf0f7k 0 13 v9a9fk2rwhekddos0p3akjag98xzwg 181atb7erd7r3q0gr3xj9mk91xm0greb 1l 9d8ogdn1yssu2hf463d7zctk0x9h4w0 0 23 \
-gdixzhfid10wdhnbxlqoh478hxnaark 0 1d -jmwcmsmz97sohtkxy1431oorll50tdnn7as9 222ok6upci2spn5301ijos92o72g812rlztdv 1m \
-7tbhb07kll1z0twixmv1yy46p5vm2zo97ev4 0 24 13tkxkc1r6s4wapt617makq98al8rybp4d1c 0 1n -15tb4uziv2icldlesrsnv97wj9c6z6l3af5uxtg5c \
12palwqfjhtac3fqr6pmmc2fmw4blmhu1b5cg9c8zb 1w -u3tw2d4132sxfjgqqe26y7ozrjk3lo2c9ydt93agv 25el7tgv2zmko6vhidf98o4v9s8n78zo2maowiohym 25 \
-usbsily6zpuxtha3ufm4cl2hfyy2svra6duljkp7z 0 1x -1bud6ikdzet3qczrg8b2e5znuiv2iz2gw7b0z23puag5ei3q81np \
1eazeb16795yy916wl6cwc0dlh0uulbscfbb0mvxh69ooli0ktfd 26 1ie907kmuqzanv3x7k02sdhvnsqmccbkkjzw0y68qforpnr846ww 0 27 \
-4nhjxnc25pwwdlfg9yhx3jr2rannkzrl5j7hr9suq2gcy2fkde2isbp7i8 7oqx0t8qqv6ft1ys3bt2nsjwfvj1qrz4a0mp5ptgr7zhlfyzml403k2y3j 1tsrar @5h,1 6gpu2ah 11s8nwt95cw0 \
@18,1 4665wsl497l5ko3k @14,1 8uvh4rpbt3qsubo8xf43hm00xyc10fls @x,1 uceydvk7c0k1sqkf62t69zmboljb3flht7ytc @q,1 h0j0vmrrc7ipvv24s3iwkpeu0jinphbqeh9x4oko3k \
@j,1 430ssnuuk0knlzyjqch2of4jqgln8plja62delwbf2zf5hsm7dhq8 @f,1 j3y7bf1slcifumnjpal0vy06cwunu18pvteh6qqmqh12dd24u2hhkbmxnkpgjk \
1g0iighsukyemgo20dpwquf9h7vo8jrsa99s28q9b9m8huj3jeqa1p2f5wlu9a0bcn 38t75d2ceyvrpkjie6yn4lw8xy7dxk5yi0wmttcexilkc8vgfmvzl1yago6u6eaxkdgmps @kv,4 -f4wu5x \
@2j,1 1pgi65 @2n,1 4mdz 2bq2y 3qs28j @wl,5 -e1mkzz @6,1 7tf6r tro8w 2jo9p7 @4,1 8igui9 @27k,3 @c4,2 4ltjf @3d,1 @kv,4 25g5sx @s,1 -3zpxvj @6b,1 -2sxov5 \
@1k,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 10nyaeb30sonrkoh pwunycj4vtzmca2 \
pw5sillrohzracxp @7,1 oz1zkn @wl,9 17 @1cn,5 31 5k 2g @6w,4 bnszj1 @ky,5 o1jf9 @c5,2 hzw1ul 0 @9,3 6 @7q,4 @f,2 91faj @l,2 4hf79 @8h,2 agx7f @c,2 7lcwv \
@88,2 8nb5l 0 1 yl8jv @l1,2 i5l55 0 4 1ap9s9 @l,2 594n xhms @3bg,e @245,8 @kg,3 j 0 1 u11iv 0 1 7uo7o6 @c,2 @2gd,6 @i,3 @27q,3 @c5,w @3,3 o @e5,9 @19,3 \
@2gy,3 r @6,2 61kpp7 0 1 58wdkl @9,2 i 0 @26h,4 7 0 @20,e @23,s @3,3 j @p4,3 4 0 @3f7,4 gjdgv4 0 @19n,4 @3dm,6 @10i,w 91e15b @6e,1 -1lfvt ilsnk do8yd \
@oa,1 1o30qf @6e,1 685ur @8h,1 9fbh7 @6c,1 -322dn 0 q 9 1ioztg jdhc2v i -5wtg0edp 9kfo6qv4 r 3naml6txw5rx 8wf2i2s50sn4 10 -e6t5f 3k6101420bgg 19 \
4seyw057vseluqyu2swmw3lp6w9mbdl g7m5dnll5uw4t6qkg601a7v5agz5fxfk j 38rf4xfr7nnsp 14dixmdcty7ls s 16f276gg3p4h6ra5l c0p1wb84i5kk854w 11 -3jrs2cw6tgef \
8chebfsn4lva1nke8 1a -23p35exsyoymlnlwkmfp1682e0kfrtr3s3jxxlb 5u1jpb2lp9v2z1xwvz6qjsflci9ls13juiuu60w t 4fy7j4xvmct4zubwz8i9ku9 1b9dgfbj2wqjwabe3l6zmtnk \
12 -g1h8dqwlxvtoql31t3cxwif 0 1b f7we5cjmrc0j2eeq6t2p89l67xq9hk11xrj859ncly38t x1afajbqdo92v5t3dlfquji6x2lqcmbkc1vdirbhnamq8 1k -2hejdo0cw4zsua9tkw0 \
6cm1mrbs91rfs1b62np 13 -1q30rkagc2vs3p4nh994woqjfdlg2rgk75zt 5mgcp4vu5nnv24aqzv2xqhbkmsxij2cytgsb 1c \
bf035ey17a5a4jp3z6sntd8izc6r4pp3il4t0vskoxi8a8dal2a3dqsnao haolyi0ghsiabl4g4wglqgzarzxwpg9lccnmugry7089svxl0b11ab2je1 1l \
40mmaebiewfnw61rd7pwadlk56nhjg5jwg00 1puzvohq7q8ahnba8yhwb3ajayu8ntpyn04nd 23 -4ep3js3ae4me1zaidn9rih7sbnuue4ts5pfk @9,1 1d \
er0enwlfle9xrmwji6uj5y8ct6o9y3fzmxkuxivud2a4cdicaitbo2817dychotrxatq4z 36jxbocrdt7u7e0yawz4b3qhunwch13t5rthaeu3wwajuplcghtpjb3pmcet7cc9y8luzuu 1m \
-2w3vqtkb9l6nkgo04k40hkae9ewefyoca9z13oa5f0qb0fk0 dnmtd7s9ryi2sa64bkqk3e5minvigso16fngowq540wpqh4d 24 -9pwz8gujjstp9mtvmrygdmyv5n5ip9rg7p05pf2bnrwovccg \
14ywg3nctbvi8cuicyq7oa6gvjzmjee03jaye2q6fc2q57fd3 1n \
38zvfwpwavlvy3chtknilrh5sknh0i16cubv4j22yjb0d4npi2y3hiessrnc93eex57xb9lfzs3b6wx0qka23pn4h14uwjtvn0bcqydk93400 \
9ff0rhc9o93sr0lrgh21ximpigrusbudddevdhrwfgi8cl2ig1o2ds5tcsl8uxgii7crv22fn1y66o38d64nu67k2h81173u9i3mukc220b5h 1w \
-69ueadhys17koj8w1qt7fetsrbia1rq9kip55ruq71g5y3rye5q200702r0whj1i6aw0vq36wmke2id7dru27ojkeeoz4qfcq99ptu5ehlt6o 0 25 \
-7gqk3oyvvxbdel0nt5i4ilsjditaauhosb9avfem0fos6b81xaqqa194txbtmodwvocs6n4fpi18x1kx8zmjjn19zgdqp7ramd7fhdilts 0 1x \
-y4en9j366f3h3tya45rdtn8wyj9wnt8wkmy3xip2mc8lkjbylrls76agc17q6uom4h2jhw89876pq467c1zksbb7ivmengpzwj7b03yinyza0d8vppj7l \
13io89tlc5fpgv2doyja5gg86m29tf2havbuvp4c9ieyt9vab7edkug5ygqerfizpt2wxjnauwquv4t88fjzthv5th7gnay7shlscxybj5xzj2wu0g6a35 26 \
zq726nsavllryxc7fl7vqoingzhgl0n36f5wuj03ccviuikf3s87zw6x0nd79cv0w6ozevy0mvcz49r7kzbnf7ofye6lb0feck7n2chf3o7sx4z9kzf40 0 27 \
-1s6xh5yk999wfm6qbbfcklkj4rngdgjbcsyqbldkzakmxncbsab3ptl39c76vj86wzrd3vbe6na3sd7yi6ricyqdheccgjdn47jw36ytenl79sxpprx4176leycu8 \
32kv41fdadpshapzvt096o5sejbnvop53yzfte0wb4we0myl425c93hqji0rotkizs79x1udua3tbevyhaw5y9g3cz52h8uz009n6vgwbpygsbiui1ilqav1gsatr @24,1 @2b,1 53ymlc5i6v \
2i48ku15wuk @18,1 157v8xdk3zn3spy5lse8 @11,1 jp9bbev8mp6cz4ramt97dfb80zis8bkvjij28 @r,1 cvm0sf8ijkedn3va08h3xfni3jazgd33jxfihw4blo596rlkw @q,1 \
3eyzrdi1yoj5q1kxvs3c895fb4knlv0no2rhl6y8l0g0mw7y230doy10egcr3gkbfmhgxt7ykleiy6sg2ene71pwmwz6zsgxp80mamcsulxgqo @j,1 \
ove5xj27xhct3lswavluce6hji6wkfw0l2imq30pb3v3mzepj3dwkzc4tsngh2qdafbzhb55rxk5sdi3r1qkvsnky3room9onx6s0ubwejfw3orfr5m851ji8 @f,1 \
8c8swhm78ltji59v9ktprwoonaet1s0vfkfuzw1ot54uk2pf8qzzjs5w6ny8fu5uwy8hsl55wqdsn2fpvacvv9qp15xi6olelawtc50gbue8vqvzprcunsdw1pgjorlz4 \
9r8h939mximnjnc221z411xcsutgrjunutsfbp3q40s3ang9y0jor200jlyawpoledbea2uwvbqrknteixnf1y8qyr2qi0iyi58sjynzkup5xy0b70dcawhd5akr5ue4b6j5 \
nc4qn38zseejj86au43577s13js5pkjumj4g4mbidffveo5f1lh815ugf08d1lswzn09wmxf6xymd4lenzgppm5zpur65tyvn4nm4ua4aqpgwzwodwe00hfhjftwi7j6q8tnqm80 @ce,6 -7tf6r \
tro8w -pwbn @9v,1 -6ad lfls @ce,6 -1pgi65 @10,1 qixvl 0 2bf28b @ce,5 0 @x9,5 22c5qf @i,1 @ce,4 -dkdafdgcfbl j1ap4j7nbf5 dcr9psor08w 0 891cqh0m0a613kru9 \
8qtk8kr5pdpni4zcw or427f1u0ui3aqbir 17q3t6vrsiwk9iowsg 1bcycxj0dt62lstoz 13cp12le7o7pfrmf4 yrqv2p3163i7rux8 2r0g8to7c3e0d6xa3 mdr2gb @ce,5 @x9,4 17 28 \
@oq,4 31 0 1q 2 meqtz5 @bw,5 qb7j3 @cb,2 2m7civ @op,4 6 @jp,4 @f,2 ebk1d @6,2 mapln @bt,2 au7ih @6,2 eibiz @6,2 sv0zn @6,2 sv11d 0 7 u2kj @18t,2 2h4w0x \
@9,2 b5361 @xi,2 @1z0,g @2tl,5 89oqg5 @vl,2 @6,3 @30w,4 @1yx,g 10 @9,7 @1zr,5 @1zx,3 1b0m4x @2ur,2 ae131 @1f,2 7 @i,3 @2uu,9 @c,3 @1f,d r @1c,6 @3xw,3 2n \
0 1 2r88t1 @13,3 @1f,2 @21f,k tf05x5 @3z,1 -1xqwb ntc74 5k4jf5 @4,1 1sl1mj 0 qj6rz 0 icbal 0 -3e487 0 q 9 10kkd bnmhw i -1eiaf684p 26qwx8z5s r \
2dvj9de70oov 5uz99a1511q8 10 2ilng1 tawaae5p58n4 19 2b2hg6ummcxol57cd1wx1wosnrcnamk9 6pbt28q9s1smzibd7wqj11xf3ysiygb28 j 254jjofhi0en9 pk91n0cjw7gg s \
5qye2e0ts5vwy9hh 1whisw3iqpimbmrk 11 -1d7kz82rj25 9ifm0ghlpjl3m5ts 1a -8t19a19yajm5cu112kben17rq6m7y1qwkyo3r nxpyroy3e4dh9l096xp88qcnuldkry58vkx34 t \
1gu291036y6ewz35rk9r0ebn kfnhs2yi3jzc6pnv87mtdqrw 12 -1bd22xeqrxwd3dvjqesov1oj9 5ocixstl0zjtdv4moa4c5tfqw 1b \
5b2a3hdcbjitlai0j00b456yaapgd3xwxg7dmvl2r1rjfr ea8f263y5zkdwt4pz6cg57mrzn2p2ky47z73gwz18eifr2 1k -5xxe8a4wfg9fvkt3a6gow f95tln57rxok8m4htt9qz 13 \
-24739xzegz3y75rawklkuifkx6snch5mlrsum 500q4ty76mt14oa7we9eap6m0y7t8ljn5ho6h 1c 1gb4ybo3odcrd3lg4h4s7wh3ezame10xq065sep6e52ql5gq2bno0jmlc0 \
20hcyol3svlzsgx3wjveneif0m48c95umrkq7p953f93ic87djm0fhia0h 1l ldpu9xu1swgteaxd6j0pun24y3zqfl4yjnk 7788tzxenya4i91r7rqhphjlmyveqs58uy35 23 \
-5zbe38zyj682kspmr9llwm2e2hvkytecjwn4 0 1d ps9avd50eumqrr8tfpabab03hfpykh2p6bb5vq5c1u0uxqwitqfroj6akm8gr8vmqp1c78 \
4gm28k2jjrt0ocpq9o17idctsdp1lcm24vtrl96tw6ug8p49oo3swv5ejhafoztpmlxnkcd 1m -33x9vvbuxyb0dexiejdu7yoxblwrill88i9tuhygxa9mw2bl4 \
fyf96higighgipf19qd1ajby62gebonq7b2j7pt2yn6yewu1p 24 -4q5eigunudxfm0wfctr5ddq47t3lxozwlcck2b53dyq0r6k1s 0 1n \
7ftucu5pnm43g9x7yxprg65uwhb5xmhoyejw0rehxl4yqcrf8ymlfsmu01fbq2zn4uydinpi96whlp5n8oqme30u9xchzk6zohdjyvr81qf4 \
jx1lwyo4q5je3mekzfn2901jv75cro4cd0ij97rw84798qhfl5riulbercnrfnyf6i1d2zq3d46wjs3jymr8jpi0qga8eq3y0weetnqc4l3r 1w \
-dr17x4qnyq9lahy81y2kam4c405vr2g81b854fxmizdbhtdb02f84f3netnwr469ptdtkdbx3knxf6h5gsw3mbjoqwhsngxq2sl3qjumfta8 0 25 \
-fi2rat0xz8q03fzllbqd1ko6zo945fysl078of9dd75mx3kxvojlcan22ekzz85qgjxym859ia4lhzuplfqrfu8srrp4xnin49nah4ikg 0 1x \
-xd6n18uihdzfrarwpeh52godogqfilqwzirgpeyu7lu26wcnlwa6cxzl8rumv34unrg35retpiwvzh56h6gsiz7wfxjhynkbnrjo4ir5phnda9bw4qe \
13jgb7guntcsrjimo33hidtqqo5y0k50mlwmim9fqxetl7mdu1vp3f5r90fctld347b29qikd0ulggqk0vqzj1zu3xllrpd8v9c1x7vyfb7xq4rubyvp 26 \
yoz02tfzo8u6o4jtf1myxzu7g6n9nh044o9c3sat65s6mgfagd949appm420b8n6vhirmihfdefxt657x2ow6qyo1opwmxy9pn2hdw0l9srlbwktam8 0 27 \
-7ovpntbebqu9s3lacbivcwkrvfm5vuqzc0380g6vb9eo5lu4rl11tkl8day2jornw5mxlt6gwzqt6sevbnid7v6aqyhw0kpiwor12h5rjukgvyxup8b23jv5a8 \
dnlj50ktn8waxvf75yts2em8nrw7clwf4snhcp9sky60ohsm7oropnej65k3q66um7xedf4wmi38ccs4yf35nofp2lnp49kq37jlgpblohs047wczddd46czhv 36tazt @wq,1 kpeiyu5uij \
apjnog508hs @18,1 27c2tlvry9wl2jz0y0bw8w @11,1 32ei2rtfkgwe5pv3mvxvd0t21avz9gybefhfk @u,1 5q4amn5dq9pmmiq4jo5iccxtvabr4kh2w1zi2iqfsnflm450xs @q,1 \
7u4vxe8v9ma05hk41dvyj5oqb7mwvtmdhigyyyoxydbfnyisbn1a673yelsorl9tv6rm88viemstj2mjifhl2aibaefkns2sgqsl5451h648w @j,1 \
p7ym6j6nvjgip04m7ye5b7m92utsryk6ly8oy0pz23o61rwud002ii8ei8hlwe5ubzoig8hj74839jq67yyd47z1ns242v033zhn22j9fpml1n53spca2o0 @f,1 \
11jua4t3ue4e5cbjtc8shydjw3hq00nufz3llm6ntdwjagepbg6w49rypgenmmnajjhgyicvhx600ze3qfg9ja1277xtu65kc2dj9v4gq1p6qdwg5vjxj4ycmfp0d1c \
175obg9kwmbzcystmhy4p1mav043s7qddurrxgfvle3qs6t1tdorbal7hjrrmtx7lo98m6id010esi0ei8fqnbll4w4sdm9zpkwz15slzmjmiqfyr2tp23gggm0bg3g1dj \
2vqxjqcvhpod0z54sv86q96rcq2yztt7ob9othsdv12vm5gqgek4i5nt1v9g2g1cqkaomv5hzfo5mqllw6cv7kt6b5s3ijjfhcwmvfru4xh2om26fideo8l76lqxwxhg97x62o @yo,4 -gyrj4r \
@33,1 -2fmbep @7k,1 -123yvv 0 -78ltx @x6,3 0 1 -7xbx0n @a,1 -yojgp @9q,1 -edpob @g,1 27a7v7 @6,1 @yo,a @a8,e 5l6kalfv4wwfxqf0r 4des4adkuoutr2hog @a8,4 \
@yo,6 97 b4 @yo,4 7v 8w 1b 2s 2y 2 2qzhv5 @mj,5 7urhr @2u3,2 4w72bh @9b,2 4bdy1 0 7 @c,3 4r0un @i,2 n8qgt @c,2 4x2un 0 1 ptt5 @295,2 ceme5 @c,2 cemgp 0 b \
242wz3 @f,2 121ehd @18e,2 4bdv9 @1z0,d @yr,d @3lc,6 6 @9,2 11 @9,2 azsb5n 0 1 5jl5lj 0 1 1p @c,2 9 0 @2uf,7 @u,3 @2r3,a @3,3 @ks,s @3,3 9 @1vc,2 a @i,d \
@1y3,b 7 @1w3,2 j 0 1 x @c,2 3jobdp 0 1 2y698e @f,2 y @1xf,2 h @6,2 d @l,2 @1vc,6 @1xo,a @1xl,9 @1xf,g @3,f 5 @3zw,6 3 0 @1u,4 3v 0 1 3b2oyc @100,2 w \
@i,3 @6,2 @u,3 @1l4,q @3,9 1t0rcj @9t,1 -77vpx @bd,1 -78bjb 0 ol93 9awbs f7mbv @7v,1 8qiev 0 -9qa6l 0 k 9 @c,1 1v8e2n i -1e6ht1a9 2b04xha8 r 47gtigylhlf \
9nh0ggz7xls j 31d5ivyx 1aulh6lz4 s -162m545bn9l p3qnmt2kmps t 7ctgxs2idr10p35ykgpr 9fgqlk3h6mvj4f3yb98g 12 -1izmjqz98q05log beitrpas2nxhzvn 1k \
-2c0rkfx76sxvm68 0 13 3cj7w5rrfa98vr8aqgugzte6levozpj4 2tqnwhnqenc17g69tx735nhi00ia3b46x 1l 6gq3f22w3ulah19cngtt90rrhuu500lc \
xwvytvwsvs0ehe39z2d1vtu0063d3peb 23 -10y30km5vczjto8dhiuye12q3tl23zhts @6,1 1d -1x1q0nekzipqxm7tpdu9okdz8nxwmguaw1rzl \
6bizjaf4delh9hb6x7tgxhfx4d5r86cuc4932 1m -2md5z4cyghxcm1fomqx4xzmjlw3mzwm75qqyo m4cgdigxax36f6l689d5971pxa25am8y6evsp 24 \
44p4lu21841wxs61i8mmpqf8nqh9hm6rsc8w 35rhrn7k6paqmqnlglwqgqpyk6kvm36f624jj 1n -1s1jdvasypg61znugv25mw7snd15farv5svx380lc \
1kyjkmp0ptudjdi070kvdnmgo062wvhck340uxumtb 1w -mo6xol6ugasek3qrfblf1l35msqkrdo1ceojqso6e 0 25 -1akkga5ow6vdd8bh8y63xcw2fd0nuwjout165k00yb \
35x359e1fnor2r00e15qrb8xc0c5tqyp4681pvp9mm 1x -dnj62b71cci2n3jkvxafp0vka9xklky61ddfyh1f0dfqja0w9x3d ekgoywh4s38f4l1bzvrxeet4wmcg8smlosn4kp6k8h65wrtsgjzq \
26 7ylvdbwsd63irgiqzwfyfjmqwkyh3w10wn87jjm0xldvulhazxfk 7a8chg8ke1m7kainzxvyp7ekgb684ebauebkacla48l2ydww89zv 27 \
-dbizza7pmkl1yzb6syh74zgrgqaq5z9rxp16rc0htfb8adkxmh6ozpmdpsc m5tvye6rffrvla2cuixgp3crftv55x9nyq43libfirhxj614w9434oybud5 @1m,1 @aq,1 59qps6z uvwu9ibwl4w \
@18,1 1ns96efx77u5hhj4 @y,1 hotam9vpcr310xzouic84acoi1t98jv28 @u,1 bonfvzg6k5smeo6kodjkw3qeq3xcwqe25vvbeo @q,1 q4pzk535f3r02bk8tfi6fwqxp1zn68wnms7pudofsw \
@g,1 l1bddz5jirk48oqd1gctaw1akmyh0tq62h0nw94ivqf1zitaplips @f,1 1jcbbuvayjnrpm71gd2wyg85yow22yidnpfn3t69s4gh0sohjkg2z9d3q93ffpxc \
48aslu7iv2t0z6s34g57mh06w38xfqhm9u5jy2do5crjlb7x727zjf2iul44azewcrb 9cr2vees31u5t9orvvcyc5kyom9njz924s3f9nmlkrfhru4svsi75rqtfntkfrbuyukw1kw @nm,4 -wbptl \
@qp,1 2kbfjp @2j,1 phtmz @aj,1 2n50vr @1kv,5 -tkhwl @c,1 42wc7t @c,1 34abbr 0 2e5otp @37,1 @dc,2 2cjd 3fgg 11av31 @k,1 @dc,2 @dm,2 5gjgi5 @g,1 -7ktrut \
@8,1 -3a207f @g,1 @100,8 3q0rt6wb6u951gx45 2k4t164k1d6mnfnr4 @100,2 q1g5u5 @nm,3 @nk,4 97 b4 @1wl,4 @a,2 31 5k 1n 2 2cwmfz @z9,2 @2ck,6 1 0 2 j7wqip 0 \
@c,3 6 28zzn @i,4 4 350v7 @o1,2 1cevl @4bj,2 6w37 bwo3k 1 1pdrn @3q6,2 8u1t5 @103,2 ho2l9 @1wo,2 2vzk1 @1wo,2 2ig0cd @13,2 2ii2w1 @1l1,f @3hd,8 3 0 1 \
vqb71 @l4,2 d0g84j @f,3 @ld,m y @9,7 @16,2 2 @u,2 1b @r,2 89oqfh @x,2 7 @nv,3 @4kr,9 @np,f @3rc,5 pk90y @a2,2 2lifyi 0 1 6 @a2,5 @r,8 3wicwh @4e,1 -fc8qz \
@3s,1 17a5rv 0 rzl87 @3z,1 m6oi3 @3v,1 1d6xp @a,1 -8sfbf @4,1 q 9 2ekbjq xqivk5 i -171jdlhr 22yxy4r4 r gist9r14lfj yvdizp6gkrk 10 -bwkkiysud aq9p87qwsjk \
19 23vtncbxbjquu56p8duyv6ikltooqosar 9oaepgmvw51pwhhbd1nuh3qr5emppw46bk j 28w5aob0phpm5 nx4597748b0o s 8fq9cdufq2strlclj 1z7ffknm0xsgktslc 11 \
-1pbc4q24lbmv29en 8wffg2y94822lq2o 1a -d2plvb8nn581iibn303j9k5zxkp8lp1bk5flrv 111hir7uw62ew0ewimkx0l7m1xiky1k3gal3tz4 t -ay72rjngs2duvhxn27gy7n \
lz46xgnjlu1ujwuxur1u374 12 -17hwgig0wwnlkznb47xpb4z azk3gqbrsx0x9yfgxdix1lk 1b 13gqk3395mn6gt00cls5bff5v3bgvfytqn3u947yi341f \
2hsffaxeutzjoobzflpqp9ly4pucl3546ee0bz4ju30wg 1k -2ra6ylfaz866q0yji80 5wlq4sefa6pajzmcnaj 13 a7zgwnn5pkw1a4kq2qle3cr8nvu2370mqb4 \
1y84m9gk7ujcia7wg58aipfnbrnd10iqt6xd 1c 9tedq6mkw2adgqkw52aem1uf8wsz84dg0btudhcwsn3wrnend90hhx8dc \
hj9c24sf1tjs2ojxa8a8osjm3f4ursbvnkgatgc9ng48mwpep4ugr3l41 1l -kvnc4re94p6mmik8glu5a3qvvh0g40h4ao @6,1 23 -1izwja92g60chpp7qujnj0k99wxucj58kh6o 0 1d \
-7qj8qs2gn0es95ygn0c7jx9wcy8k1s8ohel65hewra0vx4ei1q4e5ah80nzcc01rjdk2t5 qxt1ryog31vb8iostbxvvrf94h9z7kke070crle4aqgsy5wjuxja0xpgoh7w7aed1tm3mw 1m \
-4et2zwtqoy8egsyrz0099uwbr2vosikmo6tzvrdyngrdk7l 25ogo6ixb4ah5nwxvh0rvh6l4n8duzzmz2a8md9i6ztpgxg4 24 1y9gbi8zk3oftqxjsiusz5w84uc3er0f0rjiyjbbq5enf1c \
jf461mqbs2maez8gv96yvana5t3gqzwqrkk5lbdjqyfd8d1 1n \
o4zwt41j6kov50uc22nqzv97dbnjfbkemb90rj0u1jdbj7wamo571jy1gayvb2obs1ff2jwmg3xc82z9ok7m3mcg1xjq19fxfhnj1oocg \
1wt1usph6oamgyv7e4djp3va2sxtahae4jevnh5w8ktb80821q9to7w18t0w11te4hprto8mp1vtzhpb1yv7irgdr9grpihmaqwi9thaof 1w \
-3x5v4p1ohpd970q6dgjy5k064q69pzinju1mku4yckfmphhvrb1lv3lki19058fcqhijcknwxv8ymecunwfrh8hj5qemttsfqkexs0yeww",
  "5qf5ke4fk0vvewlm6d4n3blu8etfvfv6dm8myfhopqfxo0o656th0no3qf2o35g6dh5bh0pw35nhyh3x5wlmkad59seb4jguw8pitgfw19 25 \
-66579zp3nhpgcmblaasyz5tzlhrce3c6f5qhd92gyx7m93gxoskpc0mqjysou1tmbomrpzzag3fkbvs6a2xax01l82mb9vr8pxf4mww 0 1x \
-2ldb2wkyp62dw3x6ea58aamfgppv41f2gqf3zepkl0zidpxf8xff0n15p2y8yu4z7rnrhbpighe9abc9wagx1lb4j9d5tpuhmsx18fj559s8n49j4 \
308vx33hyfcv7dv6xfhpxplbxgay54di7z41qsek2054r50f570k28rwgy5vwfib5daiz7k0fra5yo459kxex1avd1wahx67y1opqnw12md3ivmw1 26 \
2t4gzbepycb9kdyfsmhfsq2jlf1w7iv9n4ua0nbbysrtyaorltskso1pzspimwdls4wbl18m583q40qhxvku6x6mlh965awmocdcnrzhm2z97x668 0 27 \
-1bbg0re3tpb5b4hjpp58moskxn9p886y8jf8fkezthu4fchvos6x03v39hiw2tztz5xj0xt26zx551lsa0qts2gdk1pprv1f4es0fs53mutk8ofcowooan7k \
29qdr64hk8p8e68pp3o402gocmq4drcketq7stjdg9rm8q91fiumtrlv6xkcaspvm50e5iyt9qh09ooa0ewfn2l0ge6ptwqt2in5zesl3nfgzmvg1ev93zv7 @24,1 @29,1 lj04qa2t09x \
fhy0fv6vd88w @18,1 1cu6j9vcsaqc28hfrmyo @11,1 km1h43u2m1klag03ec6y5ljwaak2m86skfls @r,1 50wyympyukn4svy1ob8xh0e5iohjazh3y2zhrvt2uqo0lpfk @n,1 \
2dkp3b8t2uh0o6mp5basqgtbfxzsbsqb7cjke7qdrbzahdw7d2tfxlfscwvv9xs99uh86613y39qg53f696t9lov9rnmh0m8h95z0riapz4 @j,1 \
1jresect6zv6c7si87m5kz0peqox984io8allb1ubtpayp9l47ontre7m0mz3nmascekkrbv2194itba4577wrm1nr4e6t4bvhobksc7l8xupg0d0yayo \
oz27avdd6npkbwnuo4d80r3fuxzc7cu8j30dt0x3yzfso0rfqrcz3foj497rarwnrj4bosmxz372yjf24jws1sf50c1w506vrp2ttiqg45q6vzlwfjjs7yj5 \
1wj85iast14e3p8wjt01l2xql15vy698f7d15ontex6grt0cfcpqougah8s2rdsggnbuor5sq0jnxkcqj1qv9r6bahxzr06jkqcx3g3dtlcst6avfwqseisu89vk0 \
4apx1ymwijgw4taf8jofln3vq3pvap548v81sfco55ys50i9eyrpejf8flfu51avrn1n7cgqutlqdvtg30z4wi7ftr4q0a2bgvt6ltidrdwn6eyr6dvi6pk59whxj \
a1p2dlmrpaimpjjpllpphtdhgt59ovy3jwbg18zncaj7mjjhcpukc0vff7xzgdhbezhhwy02ifhizh1qu5nw1itg1e8t3b3uvwlxi38ywmqmxnhucgdlp9ti074drd534 @9z,6 -42wc7t @o,1 3qrjx \
0 1yo5vr @9z,7 -2kbfjp @c,1 wipsv @3h,1 690vf1 @26k,3 @9z,2 0 @xl,3 @9z,2 653p5 @i,1 @9z,4 @1m1,8 agy9i7budw3g9u3kr @1m1,3 n9960p @9z,5"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0472Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0472Rows : Rows :=
  SourceModel.build half0472Geometry HalfCapacityData.lines
def half0472 : Input :=
  mkInput 157 1 .bound
    (29189366273029504814547987740379095103340521457153268840424134787860452953103 /
      189072502646010575059999925475348875034190204928711250000000000000000000000000)
    half0472Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0473Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0473Rows : Rows :=
  SourceModel.build half0473Geometry HalfCapacityData.lines
def half0473 : Input :=
  mkInput 157 2 .bound
    (1257467513649713366273686021541960180413144343326423478751524168826811759251901640947 /
      8055159843822414573169070279277809515608671345600624434466250000000000000000000000000)
    half0473Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0474Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0474Rows : Rows :=
  SourceModel.build half0474Geometry HalfCapacityData.lines
def half0474 : Input :=
  mkInput 158 0 .bound
    (4490655290650181055006163160039514315036319 / 20833333208333333500000000000000000000000000)
    half0474Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0475Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0475Rows : Rows :=
  SourceModel.build half0475Geometry HalfCapacityData.lines
def half0475 : Input :=
  mkInput 158 1 .bound
    (52668795399787857923741827513463055768435749701872012037224559149433594266971 /
      340330504082158024221039772504386030789916265929200625000000000000000000000000)
    half0475Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0476Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0476Rows : Rows :=
  SourceModel.build half0476Geometry HalfCapacityData.lines
def half0476 : Input :=
  mkInput 158 2 .bound
    (8648553799843433626558225088275686944723272837208114528101388984490678468355429178551 /
      56721750566916169456230789271654598676888213459844256128319750000000000000000000000000)
    half0476Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0477Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0477Rows : Rows :=
  SourceModel.build half0477Geometry HalfCapacityData.lines
def half0477 : Input :=
  mkInput 159 0 .bound
    (13404237875317879108983663200222956469414759 / 62499999687500000375000000000000000000000000)
    half0477Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0478Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0478Rows : Rows :=
  SourceModel.build half0478Geometry HalfCapacityData.lines
def half0478 : Input :=
  mkInput 159 1 .bound
    (266327485467490538669915302927188159244123464286915501270666378886994120831487 /
      1701652520410790124508503927166645814639938033075203750000000000000000000000000)
    half0478Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0479Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0479Rows : Rows :=
  SourceModel.build half0479Geometry HalfCapacityData.lines
def half0479 : Input :=
  mkInput 159 2 .bound
    (266327485467490538669915302927188159244123464286915501270666378886994120831487 /
      1701652520410790124508503927166645814639938033075203750000000000000000000000000)
    half0479Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0480Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0480Rows : Rows :=
  SourceModel.build half0480Geometry HalfCapacityData.lines
def half0480 : Input :=
  mkInput 160 0 .bound
    (12629191559437332922667712265768859336229111917152319 / 62500000562500001625000001500000000000000000000000000)
    half0480Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0481Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0481Rows : Rows :=
  SourceModel.build half0481Geometry HalfCapacityData.lines
def half0481 : Input :=
  mkInput 160 1 .bound
    (709569203649655299300795057869764973321372281434921928801549575482764678980599 /
      4325772724236781942558556647851605405974664787988415000000000000000000000000000)
    half0481Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0482Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0482Rows : Rows :=
  SourceModel.build half0482Geometry HalfCapacityData.lines
def half0482 : Input :=
  mkInput 160 2 .bound
    (37632086217389261882180473718061725014191578122968917033422441736559201934232194441511 /
      225300662495365064130161090775520092384552833534913621834298750000000000000000000000000)
    half0482Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0483Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0483Rows : Rows :=
  SourceModel.build half0483Geometry HalfCapacityData.lines
def half0483 : Input :=
  mkInput 161 0 .bound
    (10295316000354891753356745591365996460435407 / 49999999650000000500000000000000000000000000)
    half0483Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0484Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0484Rows : Rows :=
  SourceModel.build half0484Geometry HalfCapacityData.lines
def half0484 : Input :=
  mkInput 161 1 .bound
    (1923249207633388629953533335708472932574820188639332226907561011172230505475703 /
      12109965079030073575458012194412010902080291662527215000000000000000000000000000)
    half0484Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0485Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0485Rows : Rows :=
  SourceModel.build half0485Geometry HalfCapacityData.lines
def half0485 : Input :=
  mkInput 161 2 .bound
    (49032508640432832461595620763874379870985336474570099953670261097603 / 302749127278500966059453013940758326457879750000000000000000000000000)
    half0485Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0486Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0486Rows : Rows :=
  SourceModel.build half0486Geometry HalfCapacityData.lines
def half0486 : Input :=
  mkInput 162 0 .bound
    (10173628632272757359964699333608249391061553539349903 / 49999999749999999800000001000000000000000000000000000)
    half0486Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0487Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0487Rows : Rows :=
  SourceModel.build half0487Geometry HalfCapacityData.lines
def half0487 : Input :=
  mkInput 162 1 .bound
    (175827359799546666812017211125298481104121275797636926270494288965598398289743 /
      1081443179977752301336114123412687073880122012662805000000000000000000000000000)
    half0487Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0472, half0472Geometry⟩,
  ⟨half0473, half0473Geometry⟩,
  ⟨half0474, half0474Geometry⟩,
  ⟨half0475, half0475Geometry⟩,
  ⟨half0476, half0476Geometry⟩,
  ⟨half0477, half0477Geometry⟩,
  ⟨half0478, half0478Geometry⟩,
  ⟨half0479, half0479Geometry⟩,
  ⟨half0480, half0480Geometry⟩,
  ⟨half0481, half0481Geometry⟩,
  ⟨half0482, half0482Geometry⟩,
  ⟨half0483, half0483Geometry⟩,
  ⟨half0484, half0484Geometry⟩,
  ⟨half0485, half0485Geometry⟩,
  ⟨half0486, half0486Geometry⟩,
  ⟨half0487, half0487Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0472_accepted : GramData.Row.Accepts ⟨half0472, half0472Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0472_check : half0472.check = true := half0472_accepted.1
theorem half0472_source_check : SourceModel.check half0472Geometry HalfCapacityData.lines half0472Rows = true := half0472_accepted.2.1
theorem half0472_box_check : SourceModel.checkBox half0472Geometry half0472 = true := half0472_accepted.2.2.1
theorem half0472_geometry_check : SourceModel.checkGeometry half0472Geometry = true := half0472_accepted.2.2.2.1
theorem half0472_role_check : RoleBinding.checkInput PartitionData.boxes half0472 = true := half0472_accepted.2.2.2.2
theorem half0472_source_rows : half0472Rows = SourceModel.build half0472Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0472_source_check

private theorem half0473_accepted : GramData.Row.Accepts ⟨half0473, half0473Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0473_check : half0473.check = true := half0473_accepted.1
theorem half0473_source_check : SourceModel.check half0473Geometry HalfCapacityData.lines half0473Rows = true := half0473_accepted.2.1
theorem half0473_box_check : SourceModel.checkBox half0473Geometry half0473 = true := half0473_accepted.2.2.1
theorem half0473_geometry_check : SourceModel.checkGeometry half0473Geometry = true := half0473_accepted.2.2.2.1
theorem half0473_role_check : RoleBinding.checkInput PartitionData.boxes half0473 = true := half0473_accepted.2.2.2.2
theorem half0473_source_rows : half0473Rows = SourceModel.build half0473Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0473_source_check

private theorem half0474_accepted : GramData.Row.Accepts ⟨half0474, half0474Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0474_check : half0474.check = true := half0474_accepted.1
theorem half0474_source_check : SourceModel.check half0474Geometry HalfCapacityData.lines half0474Rows = true := half0474_accepted.2.1
theorem half0474_box_check : SourceModel.checkBox half0474Geometry half0474 = true := half0474_accepted.2.2.1
theorem half0474_geometry_check : SourceModel.checkGeometry half0474Geometry = true := half0474_accepted.2.2.2.1
theorem half0474_role_check : RoleBinding.checkInput PartitionData.boxes half0474 = true := half0474_accepted.2.2.2.2
theorem half0474_source_rows : half0474Rows = SourceModel.build half0474Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0474_source_check

private theorem half0475_accepted : GramData.Row.Accepts ⟨half0475, half0475Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0475_check : half0475.check = true := half0475_accepted.1
theorem half0475_source_check : SourceModel.check half0475Geometry HalfCapacityData.lines half0475Rows = true := half0475_accepted.2.1
theorem half0475_box_check : SourceModel.checkBox half0475Geometry half0475 = true := half0475_accepted.2.2.1
theorem half0475_geometry_check : SourceModel.checkGeometry half0475Geometry = true := half0475_accepted.2.2.2.1
theorem half0475_role_check : RoleBinding.checkInput PartitionData.boxes half0475 = true := half0475_accepted.2.2.2.2
theorem half0475_source_rows : half0475Rows = SourceModel.build half0475Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0475_source_check

private theorem half0476_accepted : GramData.Row.Accepts ⟨half0476, half0476Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0476_check : half0476.check = true := half0476_accepted.1
theorem half0476_source_check : SourceModel.check half0476Geometry HalfCapacityData.lines half0476Rows = true := half0476_accepted.2.1
theorem half0476_box_check : SourceModel.checkBox half0476Geometry half0476 = true := half0476_accepted.2.2.1
theorem half0476_geometry_check : SourceModel.checkGeometry half0476Geometry = true := half0476_accepted.2.2.2.1
theorem half0476_role_check : RoleBinding.checkInput PartitionData.boxes half0476 = true := half0476_accepted.2.2.2.2
theorem half0476_source_rows : half0476Rows = SourceModel.build half0476Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0476_source_check

private theorem half0477_accepted : GramData.Row.Accepts ⟨half0477, half0477Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0477_check : half0477.check = true := half0477_accepted.1
theorem half0477_source_check : SourceModel.check half0477Geometry HalfCapacityData.lines half0477Rows = true := half0477_accepted.2.1
theorem half0477_box_check : SourceModel.checkBox half0477Geometry half0477 = true := half0477_accepted.2.2.1
theorem half0477_geometry_check : SourceModel.checkGeometry half0477Geometry = true := half0477_accepted.2.2.2.1
theorem half0477_role_check : RoleBinding.checkInput PartitionData.boxes half0477 = true := half0477_accepted.2.2.2.2
theorem half0477_source_rows : half0477Rows = SourceModel.build half0477Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0477_source_check

private theorem half0478_accepted : GramData.Row.Accepts ⟨half0478, half0478Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0478_check : half0478.check = true := half0478_accepted.1
theorem half0478_source_check : SourceModel.check half0478Geometry HalfCapacityData.lines half0478Rows = true := half0478_accepted.2.1
theorem half0478_box_check : SourceModel.checkBox half0478Geometry half0478 = true := half0478_accepted.2.2.1
theorem half0478_geometry_check : SourceModel.checkGeometry half0478Geometry = true := half0478_accepted.2.2.2.1
theorem half0478_role_check : RoleBinding.checkInput PartitionData.boxes half0478 = true := half0478_accepted.2.2.2.2
theorem half0478_source_rows : half0478Rows = SourceModel.build half0478Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0478_source_check

private theorem half0479_accepted : GramData.Row.Accepts ⟨half0479, half0479Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0479_check : half0479.check = true := half0479_accepted.1
theorem half0479_source_check : SourceModel.check half0479Geometry HalfCapacityData.lines half0479Rows = true := half0479_accepted.2.1
theorem half0479_box_check : SourceModel.checkBox half0479Geometry half0479 = true := half0479_accepted.2.2.1
theorem half0479_geometry_check : SourceModel.checkGeometry half0479Geometry = true := half0479_accepted.2.2.2.1
theorem half0479_role_check : RoleBinding.checkInput PartitionData.boxes half0479 = true := half0479_accepted.2.2.2.2
theorem half0479_source_rows : half0479Rows = SourceModel.build half0479Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0479_source_check

private theorem half0480_accepted : GramData.Row.Accepts ⟨half0480, half0480Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0480_check : half0480.check = true := half0480_accepted.1
theorem half0480_source_check : SourceModel.check half0480Geometry HalfCapacityData.lines half0480Rows = true := half0480_accepted.2.1
theorem half0480_box_check : SourceModel.checkBox half0480Geometry half0480 = true := half0480_accepted.2.2.1
theorem half0480_geometry_check : SourceModel.checkGeometry half0480Geometry = true := half0480_accepted.2.2.2.1
theorem half0480_role_check : RoleBinding.checkInput PartitionData.boxes half0480 = true := half0480_accepted.2.2.2.2
theorem half0480_source_rows : half0480Rows = SourceModel.build half0480Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0480_source_check

private theorem half0481_accepted : GramData.Row.Accepts ⟨half0481, half0481Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0481_check : half0481.check = true := half0481_accepted.1
theorem half0481_source_check : SourceModel.check half0481Geometry HalfCapacityData.lines half0481Rows = true := half0481_accepted.2.1
theorem half0481_box_check : SourceModel.checkBox half0481Geometry half0481 = true := half0481_accepted.2.2.1
theorem half0481_geometry_check : SourceModel.checkGeometry half0481Geometry = true := half0481_accepted.2.2.2.1
theorem half0481_role_check : RoleBinding.checkInput PartitionData.boxes half0481 = true := half0481_accepted.2.2.2.2
theorem half0481_source_rows : half0481Rows = SourceModel.build half0481Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0481_source_check

private theorem half0482_accepted : GramData.Row.Accepts ⟨half0482, half0482Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0482_check : half0482.check = true := half0482_accepted.1
theorem half0482_source_check : SourceModel.check half0482Geometry HalfCapacityData.lines half0482Rows = true := half0482_accepted.2.1
theorem half0482_box_check : SourceModel.checkBox half0482Geometry half0482 = true := half0482_accepted.2.2.1
theorem half0482_geometry_check : SourceModel.checkGeometry half0482Geometry = true := half0482_accepted.2.2.2.1
theorem half0482_role_check : RoleBinding.checkInput PartitionData.boxes half0482 = true := half0482_accepted.2.2.2.2
theorem half0482_source_rows : half0482Rows = SourceModel.build half0482Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0482_source_check

private theorem half0483_accepted : GramData.Row.Accepts ⟨half0483, half0483Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0483_check : half0483.check = true := half0483_accepted.1
theorem half0483_source_check : SourceModel.check half0483Geometry HalfCapacityData.lines half0483Rows = true := half0483_accepted.2.1
theorem half0483_box_check : SourceModel.checkBox half0483Geometry half0483 = true := half0483_accepted.2.2.1
theorem half0483_geometry_check : SourceModel.checkGeometry half0483Geometry = true := half0483_accepted.2.2.2.1
theorem half0483_role_check : RoleBinding.checkInput PartitionData.boxes half0483 = true := half0483_accepted.2.2.2.2
theorem half0483_source_rows : half0483Rows = SourceModel.build half0483Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0483_source_check

private theorem half0484_accepted : GramData.Row.Accepts ⟨half0484, half0484Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0484_check : half0484.check = true := half0484_accepted.1
theorem half0484_source_check : SourceModel.check half0484Geometry HalfCapacityData.lines half0484Rows = true := half0484_accepted.2.1
theorem half0484_box_check : SourceModel.checkBox half0484Geometry half0484 = true := half0484_accepted.2.2.1
theorem half0484_geometry_check : SourceModel.checkGeometry half0484Geometry = true := half0484_accepted.2.2.2.1
theorem half0484_role_check : RoleBinding.checkInput PartitionData.boxes half0484 = true := half0484_accepted.2.2.2.2
theorem half0484_source_rows : half0484Rows = SourceModel.build half0484Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0484_source_check

private theorem half0485_accepted : GramData.Row.Accepts ⟨half0485, half0485Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0485_check : half0485.check = true := half0485_accepted.1
theorem half0485_source_check : SourceModel.check half0485Geometry HalfCapacityData.lines half0485Rows = true := half0485_accepted.2.1
theorem half0485_box_check : SourceModel.checkBox half0485Geometry half0485 = true := half0485_accepted.2.2.1
theorem half0485_geometry_check : SourceModel.checkGeometry half0485Geometry = true := half0485_accepted.2.2.2.1
theorem half0485_role_check : RoleBinding.checkInput PartitionData.boxes half0485 = true := half0485_accepted.2.2.2.2
theorem half0485_source_rows : half0485Rows = SourceModel.build half0485Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0485_source_check

private theorem half0486_accepted : GramData.Row.Accepts ⟨half0486, half0486Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0486_check : half0486.check = true := half0486_accepted.1
theorem half0486_source_check : SourceModel.check half0486Geometry HalfCapacityData.lines half0486Rows = true := half0486_accepted.2.1
theorem half0486_box_check : SourceModel.checkBox half0486Geometry half0486 = true := half0486_accepted.2.2.1
theorem half0486_geometry_check : SourceModel.checkGeometry half0486Geometry = true := half0486_accepted.2.2.2.1
theorem half0486_role_check : RoleBinding.checkInput PartitionData.boxes half0486 = true := half0486_accepted.2.2.2.2
theorem half0486_source_rows : half0486Rows = SourceModel.build half0486Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0486_source_check

private theorem half0487_accepted : GramData.Row.Accepts ⟨half0487, half0487Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0487_check : half0487.check = true := half0487_accepted.1
theorem half0487_source_check : SourceModel.check half0487Geometry HalfCapacityData.lines half0487Rows = true := half0487_accepted.2.1
theorem half0487_box_check : SourceModel.checkBox half0487Geometry half0487 = true := half0487_accepted.2.2.1
theorem half0487_geometry_check : SourceModel.checkGeometry half0487Geometry = true := half0487_accepted.2.2.2.1
theorem half0487_role_check : RoleBinding.checkInput PartitionData.boxes half0487 = true := half0487_accepted.2.2.2.2
theorem half0487_source_rows : half0487Rows = SourceModel.build half0487Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0487_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0472_check, half0473_check, half0474_check, half0475_check, half0476_check, half0477_check, half0478_check, half0479_check, half0480_check,
    half0481_check, half0482_check, half0483_check, half0484_check, half0485_check, half0486_check, half0487_check]

end DiskCovering.N19.Hexagon.GramData.Block028
