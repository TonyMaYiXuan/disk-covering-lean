module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block026
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7122, String.intercalate " " [
  "g 18d 18g 97 b4 2v 5k 5v 0 7v 8w 1h 2s 14 2 918ja5 89oqgw 1 1 5yc1s 6 k7dlt1 gjdgxs @6,4 rjgp9 @6,4 4 hv0v ilsnk 1 vlmwh @9,2 8jy1p 0 1 op95v 0 1 \
yc5pz 0 1 4aipv 22f6m8 7 c0gt 117lb4 4 19hwmd @13,2 bdi2f @9,1 4 @u,2 1 1 0 @3,6 9 1 gjdgxq 1 3 0 1 2s2n0w 89oqgv 1 5hm3fu 0 1 2 @i,3 @f,2 1 0 15 1 \
gjdgxp @u,4 4 0 1 9rsyvt 0 1 6rki1h 0 1 5 @r,6 @3,4 w 1 @16,2 gjdgxh @10,2 @i,3 @f,5 7v0msf 44ud8g -26qpat @2s,1 1cv5od @2c,1 1gbt5l @4,1 b2dul @4,1 \
b041l @4,1 -xot7 1njchs q 9 @c,1 xz2cee i -4kvkrw19 8dzou7wg r 3xgd7ltm9b8v 7sxmp4g9bj0g 10 -u18zojug3r flv9e8win20w 19 1tf12l2lucqvo52bc1x7uafq07kz \
izu3q5qo9hqoum8e6k00qxudme8ow j cba42g3bnq5ix 2egf94ms87ha8 s dvbzic5qmsm8rlsfz 28fefunikdpchjgu8 11 -3a455ukniuxex12m9 4gusvpb14reoz2xog 1a \
-20hq0v5vmq6fiu52etza7aky0tbbxfz6tz 5frud47swzdv0vmaymjgj6kmoxk7640j0g t 28xbt7efzlirfc8bwt5z7af iy53jr1dyktk7mbk7ibvzbe 12 owom1k0jq63nqzmr29d6ux \
3154vykdr4rrpp6642xkyg8 1b snmklyyxhdp45kvkx277e4po4ni3qza3jf2ujmlx 2k8vdcjpljfcpoymmz8ulat3zw3q6z32momdb4szt 1k -iqld15fouzqca4izw8w \
14qjiiqz3krnjwnpma91 13 f26snx54ffec9f0wq35k5mgncvj3l5ako5l vpmnag09hhbt4xd3pgmiymrbrw3cufkurq5 1c 2c1zybrn2b52a0ja49xslrej2qb2xbq2e60ficqfhcsyeqaju2kg \
8tl6f9yjj3hdejlcy0tqivsrj9fbl9ekvjhiyehbw7xsol5boxxn 1l 2dxh92902cxsq95cwdz8gsto6vggs5gqo 1aywytpe970a32z6j2gbb9adqd92dodp07 23 \
-5equ6tazpkfba20itr71p4ph7f1isxjklc 94serrxrsd1ylku9ph676t0o4krgnqnv1d 1d -r2cxda90cniwk8u54gb3giu28r3crzlbng0z87jsyejk8weed63l8pya3bqs6x89g8 \
15vjbf0btwnnghl5ml15va0myuzb3o0uv8fh73uc650qnk3js2mvjvola0pcwtbk19l 1m rlp7lf7wbi1shrz2vgq4daybywy04yc6ogoj1mmo9zel6r88 \
761wu79liau3bgm1wl3tzmhr6j1a0mcq9sqrntnfw8jf81f4j 24 2xgsnqyimvybz1mk46miz3nqhl749vulue1fafxbmcas7z2io 0 1n \
3bep10nql415bnql80wqm36zcrcssj56kdfn0njoszcq4p3k18ueu6y9tx77fqei1y6usbjddovnw416zt1vclfyh2zhy4ydlhc \
9kv7p7z3oh1x0b2nyhrw2fkfxaxi8fegya3cxxxlsp1nynywcb20mmmxnmjq8mbihva8ykkmukphomsa6dub7cab9xvtrpxgn05 1w \
-6n4dp7opikotdr41jojrz7vijeaj741gw9l7d0z371ru1ob0mi898t64fb0rlh9fxj9mt0215ewujpv4slyl5uevnaduhgrn11c 0 25 \
-p3tt7somqelneq4acvouikhspshwax2tp2jfq28fscwjl6h21kg9ycvgr8zr6l25mcl59tpr9if61hky72gb2vbczaxb8lxc 0 1x \
-c2np877s24anoms0yb86rdrksrkb1xdvz7142dbztxfzgf2ponbponabmpk0xi077kr4ffq5dha87fww3tky92nnk5movp3bupxvkjyi71 \
dm7ntesz58zlexib9rqrqnc2a06pw5k8s0cfoseln9kuw3sl79dh7c283bgbmptrdvxmb7kik9ewvbdoi05rfmb9l7ego5vn9021i72sl2 26 \
23tna9jxmwc3vs2ahl7pkidbponrjsdi21go09b2ek8t4907dct6favgnphfqjfbdpwj2ihgzg9szivhoh7uv39ma2bey4mha39wm67pu8o \
22w64zrfdavfrs4apzql8kkccj10yeulca1weac8b1yopwkv8lxk4mcc8i8zryy1omdmwpnmu3fs0s8l8r0vovwpyqmpjowc1vib8a2xd7t 27 \
-mpkzj0cg1om9hois98bb07lpzi3wueqc72169sq6ssdhid7bkf8ahhyj99m4lpyr8jwq62mf4h6qy0nk5gwpy2z16z8khprlxoyk0ng45g609v6uo \
12372kw0ok0i2cc8sihenmie46daz8tlx36k86l8f02pd4v3na9ezwx8svrss6djhk3dmt5z0r2huy9dp0aw833sdvh1nnejjnoja52nwk8c4mpcw1 4w4db 2dqf4 9q5bdkk9x8p @1y,1 @18,1 \
9t1kv9daqcnczijhy2v4 @y,1 21phjh5uigh01d9k0qan8x3zl2w4wl4wcn4 li5qilssiwi9ydu5prbhyvh9jl3u1v26te8azgybopm9o49dl \
705dc4mybkjynnj58p99ivzcd73hbode2saxvh09s9lv9rlv5s @q,1 \
4g3hk3fkm96m4s0thrdmbkkazp90kmc7wg9688labptd0i5mmf2golejyec4y0n9ngv5ezyl77zn017qlbu94l761bjkitew28lc @g,1 \
i718rsiyjlqny45whcphpyse11dcg87rvuaeb8dl3izfvsl9a8igz5zi5591hf5jbz8rlaw86u2g6uj590bw0re8b36llv8cjhl74x96qkgtts @f,1 \
2vgenpwedwripw801nrxnb0bg1m7u4v3gmkkl8gurz1mwgirb0tbdvb8tt6s1vl8g7clm35zytb5i9adu6kfix4jipvirafvyi67tfqvnlo40qx8ztxdkw \
1y1oxxgw5mxwtigs8lao1yacjjmw3cdntj7w44jypz3nehd2w9m2weae1dflwdnwamwxbwb9ydhnmp1pp95in3f4uvn18g6gohcojp8rf5iv4x0xv3caqmofr \
4f5qm0s4czq89ikvx79rjzk7kuekmw62cpvtkhxcv8hhcgm0lxtbwdb6vr20pd4rjbigp7eyjgiyv3qasahnpqo6qwyhuhwde6ae7kt5fveqihiyshzki3q8ncge8 @6s,2 0 1 -ek73nl @2x,1 \
-2qnus7 0 2h5cf 3b2ozk 2h03mn @6,1 5v 5k 0 1 -dfy1fv @6,1 -1ad4g5 0 1u4zi3 0 6pc6s5 0 1inwp 1ivb4 2cjd 3fgg 0 1 ycp uv4 1psp 270g 2sglmp @i,1 -1jawfz \
@3r,1 -df1dgb @4,1 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts zqf81h2gw6yxft rozkmnftnkjri8 \
1izrb9ovcd1r0bx 3j2yaab8l7r1lua 4nzk73 @18,1 5v 5k 7v 8w 97 b4 kx m8 1b 2s @8,2 @1u,2 2p 5k 2l 0 3 @y,1 2 inroyz 0 1 1f @51,1 4 vkzy7 @9,2 4mxatl 0 1 \
2cypb 0 6 @5q,4 @8k,2 1serh @5r,1 1 zb2wn @8k,2 60fzr 0 1 emwkv 0 1 l759z 0 1 5asdv @f,1 b 2biqt1 @f,2 2bg6ar @r,3 @8n,2 2cymj @16,2 @8n,b 5 1 gjdgxo \
@9,5 89oqgu 1 1 44ud8f 1 7 @6,2 2j 5ighn8 1 44ud61 @9,2 2 1dm4et 1 2 @6,2 @o,4 @f,2 @r,4 @9,3 @13,6 @3,a y 1 gjdgxr @c,7 @9e,4 5ighn9 1 4 @f,2 7 0 1 5 \
@9,2 1d @9,2 8znvn1 0 1 2ikj1q @9,2 1m @9,2 k 0 1 a @x,3 @u,5 @10,3 2 @6,2 2 @aq,a @3,o a @30,a @3i,3 2r88tm 1 b @3l,2 nz07m @40,2 24xcky @4f,3 0 1 5 \
@c,2 5 @u,3 @46,p @3,6 n92dt ntc74 -87k7z @8s,1 -1nw0o1 @6f,1 6h383 @f4,1 qka 15v1h 5zuxl @6,1 -somn @6,1 m 9 @c,1 10xmssc i -d58tc9p7 f769rt34 r \
1d17tc07mgm3 5nlwg7gh0kcg 10 gfjx cq4a0gs2a9s j c1d7p7kgf 7235xgcfy8 s -1vrh3sgac33f 2mjqoeqvehkfsw 11 -218ezq1f6epl btgu1ucxb71z4 t \
oxyomxgia8bq59nmqw4nl 13oduv1nmdbjdq7vjm76nk 12 -y0xwsjibm53n2t37lb3d ju6xfitt6nrov3xrt3lbs 1k -8jnnrek04kfatzshs 1hbb6gi5aelvi25rn7 13 \
12yh18j8d0c3hnuq5xvgn7otdk0lxhor6 3zb6mbnnpi0tgp03hnxwuvzmpn9s5q6zp5 1l 1ljhgbpz39dc9aqkbtt8dtiyy3hnbal1c 5qd83cgsdoigia30pfr8fogqy1txckftt 23 \
-1zh8uncn6b1z4gwpl1jr6pu0ispboegow 0 1d -2grb0bayiv3t63kj4mrnas2ntbepgijzyi0vpjbb3dbacg 7z0m8v5hoefqbxj8ohzvixw511larwo2ekvlyostvoze5t 1m \
-mxvud4ypd9vn7dlu309lbwbwno10vutcr25tay6c5w0aa 0 24 2kyk1exqebzqahsc5hk7hhii2egp1zdw2nr92y6hrgv9c 0 1n \
-2a3al83hn1oa2h2t7bp18jj9h3y2oc6myh9kzihh7s6m8c7gpg 3t5a5130fji5oy8q9bx0phbd8c3re0f25doo5rtgbwpckwx8xkj 1w \
-38ourwsy0446gqwr8u949m7ge6rnj5jggpo2l5wmgv0mojl873z 7maka260v30bdwhginu1eymqgo7is0u4ardcbjmwntep5tuhv52 25 \
-39oc67d4dqf9oyjhdqzqoc7jfbba8fej5ucrp4yomneh7mad3tb 0 1x -rdc89p42b93459gimdozowwpwdbh0qacx8jvemdcxmehi12le07q6vhspygc6 \
wijwjuphwhdlj64oip5gflc9geu4j9ek4obhyeq7bs4a526bp23g697tw8f9v 26 wmxlidpoiyuh7dytf6uxgbruokjikmq10i1gzbjgn2cfzmrciaxbm77c3xjvc 0 27 \
-3kkm7f9znhayx4cdkpqsqm0o4wtd8aybvo8z9xazf4rxb019o2gf6qudxjtlvawuxfzx 6pgejox9wyzbczeqb433a2w1szgc8w5yry3ppu0737ie0k0fxgyxuyq8e1bwk1zaxrbj 98ep73 @8n,1 \
155u9iuj 6sbvqnckf2tc @15,1 403u74hfgmepa4z4zk @11,1 16vf9blp08qsd45if7aqxqwe1ai5fu80sg @x,1 5p3y2urjo8mkcgff9x5530dfsnzuqw4v7luyftny5xz3ncw @q,1 \
1txdaz2dwps9rpggedbfmlyybu2vc6fs7glfoyw7al2og46aa41s @j,1 20cxvm0mdeynbb0l2vgcbin1r3n9df923ruuceilvx2t9lqld0ccfc2mqlwjhmo @f,1 \
iarhyo784ja22ia5drc7njmyt9oqnxdsi9x41sjkkvlp4lg6deywxvhdcd1k1jz7duri3l6o 5okhp5585p9dn2p1071vpu90yjwc7qp0lzx5u1lmxzf5kq3ecp0gaoffs8vxkx1yv2wpdsym767 \
cqm7apwcffbp1uh2s5til4x1tm0kr17knv9s1lgb1qomvbvdn9yzt3yxz34a4vet66a8410eup1o2yo 97 b4 0 1 -gfmc6v @2l,1 1gqkc9 0 -9zao5 @9m,1 5zb8p5 @6,1 7v 8w 0 1 \
-7n8gfd @y,1 dx35n @2x,1 4i415 @c,1 9wq3ux @c,1 @cf,2 c5i9 dpts 2fyvrn @6,1 @cf,2 @cp,2 5cvyzz @6,1 -ej7put 0 -19jukz @3r,1 -6nqp1yblf89 c4o3r42wbbt \
a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 2540tjf2dh94yrvct 1e5fg1q5nfi3mb4ow 2wtc3xf2nakudswof @7,1 argd \
6uww @c7,4 @ch,4 2v @cp,3 @a,2 1h 2s 1l 2 da0kwl @kv,5 1ssb87 @1o,1 @6,4 qnw57 @kv,5 9jmsx @6,2 170pgf 0 1 8o4z1 0 1 lbf57 0 1 d7hv9 @u,2 qf0fp @f,1 7 \
uv0v @2g,1 4 2jtf8d @l,2 2jsly3 0 @kv,c @c8,7 5 0 1 6c1ko1 0 1 a7bw8z 0 1 3 @7n,3 @cn,6 @7n,7 14 @16,7 @d5,5 1 @8w,2 e @6,2 gjdgup @r,2 @de,3 7 @8w,9 \
@8t,d q @19,6 @u,3 48cgn @u,2 g6ofiz @6,2 @a2,3 @13,e 674zq1 @hr,1 -282cox @3p,1 lvnzl @3u,1 b2qfx @6,1 cxxxr @6,1 ugm3 @4u,1 -qc0n 0 q 9 7ajzv 5l92b3 i \
-34908q47 4ln0kdq8 r j13zllphibp 1a8621xq356o 10 2c4wkitsbd yo4jjgakcw0 19 2ilq453tdbocx5axoczxru0hbvnz 11ia1hfjvqw450df2fv5kms1d10sg0 j 3nx9c5caaf57r \
nc340cdaqzgg s 2uvbz72z5kqq4cqf jjcw424tnwji2v4 11 -1h9antm9wld3ojs7 1mm2oc6egzpmi8lc 1a -ggvbwk0cfdioa1sjgor277xxstvutv6k5 \
1rerty7ca4rduy5f3ko98b3ye88pephuyo t 1au2ahnfuv6ggc4wyz5mfvu 4ykq7hf8svoldovzwuny8fz 12 1ij6e6t7zk18jdspjel2oxa 0 1b \
bwfpy9h0n50sbng95vnnnu0ellcyd7ruejnnib51 2olfyf3ekkzdj1s7gzr7fsslj69xsblji0tu3yu52 1k -yfdjvqhoicsgw9v9gqo 2yn7rnsobhgvyhbmypp7 13 \
a6hw5olv1wiole1kzvg15v9h34v83onywcw l18c3ddx5u36cb52kgkibxc3u8vplicofir 1c 14vyw8to6o248bv3ckocm3rvc45whcmbvxtpkesrr9ld9pps8t5s \
86wx953dggjhjps9epe1w4bslmn7s7dmz3yea9snxptkrp82tg3r 1l 1gnmme5kjfhpvy5ghnmezwiz4oyazzrb4 82ryvtmc5p38hecw38yddi9tzio9tuy8t 23 \
-11ndue72ftd31s6m40fhwj2ajgve44gkjk 20ozpyel1f9t4cl80t8lcdkghvo2ggqk79 1d -7szd7h9161mib3fpx52avcezzz06n0ey3k36m0j4tlys8ikxkwfa7n6eoxdd0r2qp \
7kripsma1syc87d03rzi6r441mej9whunu4bgfvn2coip8op8emfpx4o0q6ny7qie 1m q778g8497itsskfkacmrp1pylh0m0zju81g0nhz43vy7l7i \
1y1afjcog56rwjs6meqoo1zx933sfq22e09jzek9cjmkp1yj 24 1hb0aivulof2plqbx5q83ajtp8y0sgecaz249ezfdk14729c 0 1n \
14sd0nmg8zphdibjzlgk9sug4qsw1c36nudu0e1d4mqgac4mgrz25bj0o6h6r6gpxh8pbwxj12ovzgf2bm6tq97wf6ywi1vk00 \
2saq4il0y62ecooj8xox3jz67ypc93ufym7poa3rilrpx9dkkyqi5hcjnjsmeb8lsbihd4g3iz604roicay2rbcbpwgbyqnibp 1w \
-22ob11k39i6fp0jb8sryorpv44lijm0wgejd9dxotgkdpi1oy5d8g587mbjhbk959653kut6b5lfy3901hjsumulj3hsnjdfr4 0 25 \
-95lt6358yuy2wrjo5hgibm6s6ankdmr7qy0741snk9u64uhehm4nn0mkg9e6e1fv1cyar47oqleiodtkqeubtt1crgowyrk 0 1x \
-2h6ozdv958k93rwmwbvfxpopci9dcpu810dubz7r254valukaby3idax7x94tnnxw6nj3f3xg0ea3l1q9t1kv6d4t3a62pp3p06htjyc1o \
2zjn3pmzn5lexcd9d7v3p0j4sku6vqvazi7cfrbljbfcu086cp95tpclo3uul47atwwow56gkojvqr4v2goklcadm5for1ms5jnjhie6lz 26 \
2v8fz68gjne3c76eignfphjd4p3xsxjnrb3o2q6h59n334bxr9rfm4elr79woj8z6fds271mo2t8l262066t9ztdgv05myt3v58uqbzhc0 0 27 \
-4cdo5kfd9qnnujgjn2vmnayaaakpttn5dza5s9czppqsfyy1rep0bx1373ghvyat0xwjab79s415kaw8us9ponpl9pkqnk9hazb7byyw4t2en9kao \
7yvjqz1nhfwcaev1spbt2vcsfcpusjwtk5su3ekl1awgdd5cddsvwcjzbile3dy61wcsnq817wi48w6jvy7x6awvpzh01qjrzlp6dx2bi04p16277 grr6x9 @6h,1 16j22jcgod 1xc932wl4ps \
@18,1 d8gglpb241ry0716sav4 @y,1 janc8zgq0jgafmkkcytjja58pcon06ults @u,1 1kg2brf13uf5m9zsyf947z0ftqvactvwp4yugsyorrn4kv400 @q,1 \
1lxmc0beimdxwu4gu7dhe18z24xje86uxt00j3bd2oqjscbf5txz0m6ic5aslfdbdji1bxgzn3y685165shhb76batz9c03wgsg @j,1 \
l60lmz49dx3ixxssu7gr879vfr9ucnzc3uqve18jcqpth2njih2y8riuokqorqk9vrbwo544mo4vlpwvzisrx59w9c23tdj1f4u5pl8db4iyo @f,1 \
mp2x2tza0doigse6pfgg964ee8963hu01bky8ysd24ddtuns1gelw7lu4959u0hms05y76kalr9g2zup271ym1bvq6oll6wu7riwpmeac9m521gyw7dhc \
2mepy0yk6hl9vkyt1ckmz1kpinqlo4lm0e55o9k1v3va8r3ng1rox00l69my9pzz4rbl35hik9fga1o88ro0798kb02pdy2v0ufk0qwsjh9ubfmz4xgcvrt7 \
61ydxu5bm5kofxn7hqxz8km9rgsv675giaiu7mubg84e854vuwyz9tea1l20zb8x8rs8n8w65n2s710ztmnm7g4shdz4vgnrs4fijiejxegaptxi373z6yvp2gao @9t,6 -dx35n @2z,1 -jv39f \
@37,1 45xb5 ilsnk @9t,6 -1gqkc9 @e,1 -5dok5 @c,1 1pswn 3pyj4 @9t,4 j4r71 @9t,5 1q0x7p @i,1 @9t,1 @8,1 @9t,2 @ma,8 1dni4lmu3hb4ux7 ym8gsbas2gopds @ma,2 \
60s9if @w,1 @9j,4 kx m8 @uo,4 @8,2 @uo,4 1s 2 ix04tr @9h,4 3 @mg,2 3 kqo54r 0 1 d @26,1 6 iwelt @a8,4 4 7htt 9awbs 1 yasjz @o,2 4b9cd @c,2 ndn0x @6,2 \
23v2j @ul,1 1 47q1l @ur,2 3iq1d @9,1 4 2j3wmf 0 1 43kl qsi8 2 1 @1w,1 @m7,c 6 @u9,6 3 0 @js,4 3opwju 0 1 cunkcq 0 1 c @ae,5 @i,3 @js,e z @lp,9 @r,3 9 0 1 \
15 0 1 gjdgu9 0 1 14 0 1 b @1c,m @3,6 o @9q,3 @u,3 67b3sp @9z,2 44r9bn @9,2 @oj,4 @be,g uvgz4d @48,1 -251drt 0 qfj77 @43,1 qghqh @4q,1 46nq5 @4,1 74f9n \
@a,1 -9vse9 0 q 9 qfj77 gpafve i -19aiqk0a9 2ahc05o8w r 417fnoa5m04x 7o88k0c0oc8w 10 -k3rdb41o5l fcgh40o1cohs 19 9y0w6mrc4678u4n67dg9ps2vb5zj \
45f27fbmvd4yk06wjugysv9kfkz2m8 j 1rkakqeq7teseb dftemq3t07jeo s 28refw1z8a1882t51 f03ii0ki0mfn96gw 11 -2tcobog7z2wznd2e7 2i0l303f03qlvj2tc 1a \
-5fpqohfvh70bbb2kehxtosiyeqvwf1v70d ocgarbkq55wcx1sdy6bdmr1an63c18xiio t 8b3wwp50hx0xqtvmqia6zs1l ickv7zx1ez8cbgv5m1mlikne 12 33am2aerl830hbvta745tw2j \
7c8chlkeyshqizjnuf1u7fgk 1b 19gffomna7mafjt8bnqntff6vwmg1rzqp3vhzspl15 9xblrpuo3a8behupz9jw60sr68dl7p4usvgql2opb8 1k -1r8drbyn68to0vhuxwlxc \
5h8xfvqp4ohtvrvgbh0l5 13 54227oca9nk9w7yt29zcxeavz6a0owfwjkuhb bxjuloarfanhw447ozzhvkkpnofvmvvmqrbsa 1c \
5hkjjdj09iki6hcvj1a6eijcwiwqk7l9cgx6aooivir6dcory7olc 2bnb2pw1bryrxsacd81iz181v1afbr43jw3vtm5amrqsbq9s1voiqp 1l 6gqtt34cu0cql3qc94qirf4qu59s8scbbfuo \
16yduytvjj2cl7m0rp75dyggyrn6rhl5vh4s1 23 -i5dn17gc9jndoo6g87rl02vbzvvud570xn9c 0 1d -ciqe72bvje2ccoq3z1fzk1cr7yhzl2ayq4n798a4cclxv4gq5jqd1celp8y7pd7rk2 \
b5iszvz36w8gdfao2vuf0scung5pr3t5krdatvck6fmj05dtzw07wg684m9pn0u4v7 1m 20f136194pnys6w6jhf1srgfdpg6s9slcmxfvtl2tpnukwlc4 \
5q6x3qawu0o61dzf7gidii6gequbfsk6lhnkyyd6byg1k78wj 24 39xfmcuxl27zcgzyroucir61p6f3oogd46sforx4l707e5y6 3w1ze2x81dd0pe947s71ph3perqpfhd131sx9h89qglrju1z 1n \
1z9e1lrwfpim38hb4mmb94qaiddiy3mkd93u9tw9137lp03vg96gxxeeqzq9mdgogsdenl1k9xwvsu1b4jksakqn5j9xxlexyps \
5d6di3rjbr2jrjrvyrpdtbb53i5jgictm9hyd1miqlvsmzvifgdz9rnz2pdmypfcsce7krjcfzik7wiagcag9hvppyxhewzby05 1w \
-qsgamet4hjp2e3abj8t5bw6g856av86okvtlc8vniyrwwnpjmgu10yk8vl44a3t4gu0i7k7lpft2iif5zo93r1fe49791hhxuyo \
11k8miqcra9hucuf7rdxop75zoj2s7khrbuhojbdn696kgz4l06puwdntixngqxzhierh1crf3wlxjbk16e15uh601sidwevbm0z 25 \
-2whnil1qxepczyqt7n8j29onl0nc0va2jh80ugbk6qwtl7wzc3kh72wmdnxoymvabsijmvc3atqjnw7zmlfth0lsie4kz90xs 0 1x \
-24b382wgvj8trydogqc5cq4t21rvz05awf0bq67m96awi7p92mk6ymxdd8pxa79a83fzgsqckyyljh6i2h6prfuqjsk1n8grs6d2rxenb4t \
2gqz4nt2pbelvy23bgkug4ch01sp6o4szz8ztjgr4bk5nta9k1fvrdqnd1cdwt47vbx9bfu0r0wogi6nmyc47u34nexf3s9kqrp8q3w9lfa 26 \
2gdmtc1wo5ytky3adh26iz6tifvlx4tj1d058fcdcbrc69jptf73iaguam4hj2vnww7lsxzfpq7yhzc1s0eqpf5xicc8dz0zlovgxfjyykn 0 27 \
-detvgfsccqtlvdt0w2r0f44ywzvzg2sld3j1lbfuqvqlg5407deeu29qfo19t4d1nyu6q2vyqxpt82ak9dhnyern5mbfn1bxh0mjszrdnqg8yk31tj \
neism3zeaiz1imruuejffenmb1bmhhwisr2rtn9l1gvui0xpv5721zhp2ofy0fp2m3w0l8szw91b4kan1nna9cs15nnee2hloqoyc7ook9lqhxk05n 8cn7xp @2d,1 1czig2jwy9l 1x2250306328 \
@18,1 uhlbapvqh1an1f9q1wveo @11,1 6vu9kdi6873u1yo3z5tlimptyatr8fxmj5tkw @u,1 49p22h38lam8o0nj9ijbc159b1d910uk789spt594qqiq29zwg @n,1 \
iy92fxy921gzd641gbjeo92e1m8eqrbs1vjldtwrxenyamp0anlebsvfi4c86fcacrxb27oyyei9z5s0sgroxuwyc4mo15wqanls \
18dhkbwjcnpaxz11nqaf8268i0wclc2ehzmhwrqdk5s2twn4s0pxvovboio6yek3xnymnpx0digc893bth623x1kbpgpjw4sddumd1y4spn \
a6x0qdlc71g1k31t0ywk7om14gnhqvbnqa6b5hpj02uwp4vdby9h4boozkfr7xxd329idxb1jirkklqmfwf4kts3uf3gvqlmt7bzswlix20znk @f,1 \
1tjyqz11etm89klesj2croyd979rd2nlv7xv3dwbm1btawnd6lc0d54o74dc8aw5cmy3hk2n2hicj9wx8g9ztqn9xg3vxiek04h3568x0j43nhh85fm63nk \
26epgy9f7nuaiynuqatog4oiffj53h357toxzc8y53ev4p2agzo15t8q56nqqkzic12r9lgj9boxd9hmrzxdceukdl44r0y55imp8vv6kto52vkgx0gtgnkbhn \
4xt35puctx9g1b1fvam4rhfmxsuqzaroo4dlyvhj6c26asluy6ytgdtm9ih1v39qt2npv0dja92suy688xxnf89xpt3647xonxlgxqdau4qrhpwb6o2z1luiyic0lc kx m8 0 @wo,5 -1237v @7m,1 \
8qm65 @7r,1 @x0,4 @wo,4 1aralt 0 7py3vt 0 @ac,2 @ag,2 @ae,2 @ac,2 @ag,2 @ae,e nj6kv48rxd3z1v hb48e5ne18ccow @ae,4 @a4,4 97 b4 97 0 2p 5k kx m8 kx 0 1 2 \
2h 2 22hpjj @fb,1 @9z,4 7y25 7fx28 2 2jtt6d @w9,2 @ka,3 743fd @ka,5 1069h @km,2 6v1s7 @o,2 6nsuv @c,2 8c7vd @ah,2 prvuz @6,2 cvxxn @6,1 b 14srzr 0 1 \
29lh39 @ah,2 @a8,l 7 0 1 i 0 1 cjopb1 0 1 3zorjt 0 1 11 0 1 e 0 1 6 0 @155,4 @u9,t t 1 @2x,3 @c,6 @dk,3 @6,3 @3i,3 @39,2 h @l,2 n @f,2 131j6x @c,2 63lo0z \
@6,2 9 @l,3 @5a,1 1 9 @i,2 3 @x,3 @3x,2 @ew,2 @30,4 @19,7 @1o,9 @3,j b 1 gjdgxn @49,7 9 0 1 y 0 1 gjdgue 0 1 v 0 1 g @4o,5 @46,t 39njj 3pyj4 -27kc11 \
@2g,1 -5qf2x @36,1 1b8ns7 @4,1 5hgjz @2s,1 5fkwj @4,1 -ur1t @8,1 m 9 -so3el gsi6ry i -g9l7sid tuoc1og r 118a7o6h8fbb 1xfcp8w80hz4 10 -1vr0xjnmh9 \
7ppeszkw1zwg j 6mrpyonm2xbz k271295jv7k s 326dlirnrv9qnho9 9bx34aab3927o1s 11 -dhghfd6yjc445t8j 2lb6v6uv2wim4ohs t 59dmfxbvp3aop0rzusyd7j \
95lk3zlj7cbxmd9kau6cw0 12 34qazysshv19j0m3jicz1t encw6dr94jqale0whca680 1k -128ok0xwn27udp08w 4ffpwo57fqqzcb3jr 13 7m94gxpewv98slog9t5ov3duxzvc2khn1v \
12cfhbua0hx5movx43hl74ywk1ea7ni36iw 1l 10uqhwcvl6hmw36zijcvmdrbt0awzll2bk 4sjxnza928n7c3zn0fp5e4d2i6a9yfrebd 23 -1s5d7r3lnt0x9u00zab6am25l1ls8u5mo0 0 1d \
-2kmglvr333lualk5lye10l7wle4bksxmoor2dkwvxjrcv9j4 10pbu4wwdtd1njnvzosyfw26fbft9l6j3ngotf2npf2o2mz3 1m 13dsac34qw9qmumssr8evp19omgefyfhkeic50jiikpv1ss4 0 \
24 q6oe8a42ay55o7p4h0ovsuqqbgo3ux64523ne8atc81q4u8 c8fy1myslscjujynw9nhaoq53t9r726d7tk9t0vwh0w0vnp 1n \
8sl3kr4pdfco7plkdrxxd434z0mzcjkabox7nskq6d9mhsg5ua74 m3581hx1yu6ncsn1mr4cj1h5z0gocmtffi3pjipbbpelpdcow8gh 1w \
-h06730aor2a16r5jclmts0r0mp90ookqau3d5ngrcbv8ktbl46i6 0 25 -108mfykx0nghnxsdqamtp2wn7hoahe0h36tbnywxjfyevueann3 0 1x \
-tyl86tpv1jfe02c1hd5cvbpb7dfq91jdveb1yd7wqqr93gkppwa2qp00tpjn0 z8cysfh7cqon9yh8rx997trvc79uo967janispnj8o1kr1wlvh58aavm5g84h 26 \
105teo60c98un159lxjoczwdn5ewgurhz8k5fgh2d1akwmuwzuu2dq8yiwunpc 0 27 -hgo9jy1nidk1swtmuvj6xp5t7ui4al1tfa9pouk6cj6rtjff2lhv1plf3apq48kdbz7k \
w58px5fab14sszrx2ug6mcpp6l2qkfp8m8j8w4c6a9o0dcyxcalugagqnxhzjnp5s5on 8e93dz @21,1 ba8gcindfb @1m,1 @15,1 ifjktsrh0n8dda6f4 @11,1",
  "uwy7886pjqp3bq86rmf3e462ypty88lq80 @x,1 5ak31b03lma03wj3kmj4rnev10yxpvm0yij8a392kbcp6zev4 @q,1 gv0d224h4lnmy811zd9bbfrql7dvjgxz112ityc6qk0na2jglsd1c \
@j,1 in8k3ul2lmdylv2t83fbfndh5zi9uonh07q69mt3zk2v96fl4r1s1wa4l0t01ou8 2ofq5rg9ux3eeezbr8jcjv253jr87pb3puplqod0iut0142ws0vtjcve7zshymz3hch1x \
7foem6jz83752p7atirv74av6qwkbkfoo35l0qenxua1le1kn7wghjgw2g18haqbku3rpfv28 1j2y82sh7f1oydda9vj090fndlqox3p1lahf2vlxrd2gaox3xe7co8zhimhihga8ausvwv6aldqt \
3e43b4jm2aiecyfm1trqaebhpm5ukc71udcf3eos5fzh2mwpklru8h9f294kxykh6vrkhlnw2kvyrbi8 @mj,4 -fke95d @2l,1 -1 0 -xv115 0 5if4b ilsnk @ch,4 -jmarx ntc74 1gqkcb \
@e,1 1gwqzn 0 bbxvs3 0 @c3,2 2cjd 0 gz431 @6u,1 @cb,2 c5i9 0 33ncb5 @1g,1 -3nv95f @8,1 -b9vkf1 @k,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 \
5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 9ogk09msch3oc86oh @4,1 2xq8qshidcmjnqsxx @7,1 qnznth @e,1 @bv,4 @c5,4 1 2 @a,4 2v \
5k 1m 2 62hyun @m4,5 1p2qj @6,1 2 1v5kt 2dqf4 @c5,4 fqrot @c5,5 976uv @6,2 4j9jh @8z,2 7fw8h @6,2 9d63z @u,2 rum31 @6,2 rulpt 0 7 d7t @l,2 15rdfd @c,2 \
15s9gd @wf,d 7 @j7,4 @u6,5 4dmmph @6,2 7s47hz @6,2 @wf,u @v0,3 2h @o,2 gjdgt5 0 1 j @wf,c @u,3 @l4,a o @9,6 5 0 1 3d0axv @1c,2 11431v @x,2 @m4,h i3tt9l \
@3w,1 -28b35z 0 -2ycp @is,1 14oil evu4g 1fqdb @4d,1 4x0dl @a,1 -1qzyr @cp,1 q 9 -nmtk kfck4b i -1bpn8yut 2is7tf4w r r85y2daqjj 1cn8b8muz28 10 gla24xc7x \
1685yr8udxog 19 24ukapu2s1nvzq0h5yki1hjiqld 1tbzjjkic7vrxvjtbnnju7n3clz7k j 70jzka17t5kj 110fphaitgus s up5ngra1uv0cd63 4enqw1hgbnk6jnk 11 \
-3nwdrb9i5iylh00vr 1p7lth0mepv8awz5s 1a -1cj7hhtqd9tx9y0ivvfcxewuwa5qn7vck7 5a5fpwlgg70ib0jb0vwgfg71bovee3oljk t 6o32c2g56dos2ni9uyl2d \
e4hqh7r4wu091scanfnag 12 144hyudhb9qkp8huwwzvd7 3ydxmgrnam2vkdya56att8 1b 6ajam9y0l6roog5sbrsk1owae372gf7d4ucyeyqr \
3rfd152xhrvtz5veysuqc94vt1oq8q9md8f90xygk 1k -7d93b497uffv44fyf4 qcyw8zunm2m71tqy01 13 8jcdbbrt7341elpscnixueah5fnrhf7z7 \
sxzlml7mdswbit8ltuftlwpizc8ajj54k 1c 87kcvzg3a379lx93o54i084c3d54x8eygljjkfb5ug3qgzs074 7zq3qvlcjqrdmepr584lzjfdlotgsywv1uffngpnb3fzpv9epqt 1l \
2ufun13e7vupg27npx321vyiyg3lekg f060hxin0au03j4qzegdqi81rxtcs3h 23 -5wyfoeh0wtuxva9d0qod9gb96pa03k elkg1vn00ajgmw8igxiuvmlgbm75mh 1d \
-bhkm2x2mw70kjoxvxp1k3aqrf0nlbjgdwwkf8qcm1zv3ynapbxxv8zf5a0agdwxoo 6vc2emvknp6hzqeavmi25he0csd9brlwmpian3uopwo1n2e2dyref97keilvl29bd 1m \
5r99apta7530ns2ue9gxk4w6v8ik52dlzfiizy3o62gm80 8ygi4ndqq2n50xqdbzmide7nutf72184jitg9new6os0nd 24 c0nll8tf3byldr9q39bfxrjcoq5potlgaqdb3bzjkkrri8 0 1n \
8v92ixzdafiq7f0btjk8yld443ypkarn7e7s324j2dp8ee4rklpkg1d04lr0r238ij5f27jhy0pids2kygtbqp88bclx4jv5ds \
mc01fkhn55iyghbuji15wbbxad1xgzpu1wtzh0mlzospy6fv79pbcphpcwhlau6fcnh6kmu5bpcrwg9b2lqk9j2h7kk9ayth0p 1w \
-gvh4z2txkdfxrds77aurr92zgwv7lccl09dsf49cnu5c3ntl50mwfytxzekw9qzsk1425uwku14b86rcdar95jut384n6h2o74 0 25 \
-5p34gt2wg9q7qtffqalu1enlew1g4y25qswqevbb3nrfpny9zou78aex97adqqf50nl3zjhcyfnu7iutonybdhbrxjndq0w0 0 1x \
-1bsh49paxdtucota6zayoxh5a1i9z4vwvi7v0bc14pv81w0j57aabgejlr4vvhfk0gzuzdw6p49am35kv4s1dpxo9fw3z27zptsz22evh5o \
1kdy8fy1yztohi5j7g0cxbt2t80aa71ehesrd8lm3qobq4u6olpcw8r8imvn1jzfp8w2496gzp8yundghy2euwudbt9koafrsgz4ahbww3p 26 \
1kr8jybz8dvqi3t5fy8mlw1le9jn1nkqti0azgnvfd091mqnzt65rlkgq7doqbogtczyb57cefcst8zc9lyrlkgg9d5imr59roshoiovqio 0 27 \
-15r7w2y4ui4o5pd2tds9kyv1kjg2k33gf0b9yffz3rsc8h1yavxhsh30bzs9b6xgwdk8ndb5ezy00cn65l96afossxnk16f64z7tyvz1t575p29z40 \
24c4ve9t9tn3vhg3fuyx17lekzhxqljdq5bh25sotp99csfmeqntdfaxmt3zpo23u8bv25qwulj6unj7art2nu9xqcicfjv1njiu0yml6js9wovh3p @24,1 @2b,1 1umdvgq52n5 9dtbq1yr3hfk \
@18,1 3cwsvju49ingug90av4 @11,1 2qweneldbvuy5gu8n08gg5xmhi5cgohs @u,1 iet3x1g3c5kk2pnd9p95jdttnmr5xwxxf7ft8gj7vpulo8w @q,1 \
ewc9a5m3auz6t57gp94zvkrgnr2hs6mqi5jxb1qeonsevt0xs2jg78xxuysn24nt43totnuxp6j9ace6z7iyfnlgyc8jmb27tog @j,1 \
4pof8sezhpiaiucyzwq86jcgvy8kypblr4c1s8ygfeu8tqtf99lu5ci4lxxqbfranrhi7o0rqs55x4gll94vfznk2jqzqe143tcuvkraz48tmo @f,1 \
5y7b2y4mk1l46hw21ux9nk4wfpyy1b08z5hj9x78heahdu3zatcplhjvobe0zqstfu3luu6oxtm3up3uwx7q7v3b73aks72j43jpeharyejoxlj14d26tc \
3l4knje8o67gdp0aghsw0epbx2y7z0lt5kjwoy5jkllwdrmj36dgme9et9d5iuzvazxcftd7636i55qautem5b7qqvuf5ux135cr2subfv7wsz3p3871affqh \
81zisevc4npixeas9miijrux9wkvs6cu3emnv69brsbuhhveoj1zfitz49q84hk3zblqvxylc7l18vq2dos4af5db2zn7sn93bq71gaibyfjitm9h6bg2p28uu6tc @9w,6 -1gqkcb 0 -pwp2j \
@6y,1 4605nn @8q,3 @9w,4 @fj,2 hh6xv @c,1 5asasz @9w,5 1d3ul ntc74 @9w,4 1bdh4p @9u,1 @9w,1 0 @9w,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 1vjtv78ymvmo92ij 17gag5ropafph14w 9k3gry4x423jqh5 @7,1 38eoq9 @4b,1 @9w,a0 @vz,4 1b 2s @a,4 2p 5k 3t 0 \
@14z,3 fghvr5 @92,2 @1sl,2 3 @r6,3 8gf5x @c,2 5j2wvt @6,2 363 1uz9k 6 @ro,4 @16w,2 @i,3 e23d tro8w 1 vpx8j @6,2 49tr bwo3k 1 3sqzz @sx,2 5vqgd 0 1 1gxlr \
@68,1 b 2avjdl @f,2 15fnl9 @si,5 1ep7 tro8w @1sr,e gjdgxu @9,5 89oqgx @rf,4 7 @c,2 8 @9,2 1j @6,2 bmbz1t 0 1 2giqum @9,2 z 0 1 p @c,2 d 0 1 4 @c,2 1 \
2r88tn 1 5 @c,2 2 @9,3 5ighna @19,4 @sc,a @1r,6 @3,17 4 @245,2 7 @i,d @23n,2 @6,3 3 @23q,2 2 @9,2 7 @6,2 5 @6,2 9 0 1 j 0 1 3d @c,2 dofteb 0 1 2uxn57 0 1 \
23 @i,2 p 0 @3r,4 8 0 1 b @l,2 4 @f,2 3 0 1 5 @1c,5 @1ah,4 @26q,5 @1x,6 @3,a @26w,4 @39,e gjdgxv @9,4 2 0 @y0,4 9 0 1 q 0 1 4n 0 1 gjdgni 0 1 26 0 @2l,a \
@130,6 3 @3,5 @z0,6 @1xi,w @3,l 7p9h51 @9z,1 -29e01h @a4,1 -cae9j @g9,1 kb3 6uww 28z2b @4,1 31ia7 @a,1 -zqw9 @1w9,3 -1pfzbn zeszba i -yu9ixc2x 17pu01h8g \
r mv2h8b9jcvt 2bnukk5vi6f4 10 -1r6g63 84tgzykk9mgw j 2g4sxiwkx 1cmgi92kzk s -6u8q920qt0p7 2igt04zae9wzr4 11 -z0izaozcs8h 2nsdrobyavocg t \
h865lqrw2mi8n7tfpno1 o5ik93xaidezjbm74ojc 12 -p4dlprsdbnig99jax0n c2ra4jyn96phrnt3kc9o 1k -1gw50jsii8dylu7sw 90jma2fqm54f5um8f 13 \
4lvxyq7milhm233pjalszern0sibsvlcg 61tco4ce25pjezy96xb1hulsz6rqmjtd0h 1l 1hsyzs0k90yjzvs9qvnoyoe9r71ihjdkhs 0 23 -22ubdwcck1fxv8bzz6df918xtqxftkhs00 0 1d \
-2csqgmjj61gferw4i7wavxuy5ny8jujxco8y23z90mlog 7dgl434v2n5cuip44kzc7sxprzu6sce9xkjjz7bkn4nkj 1m -p3hyoup7al75sw6fct0swrbbx6ggyejh0xel9pt9kwrw 0 24 \
7883whdjaebgd78gzksztcq8czo6upsu91rjhu8qmtc0 0 1n -c90wjxvdpmxck0hhjzhx5v6d7pssja5po84701rvrj3c3f67 gmtaltm3mz9bufgndwjfo5zwny71fxrkq9qdu38s1a4eezax4 1w \
-s0dqzwg4x7aqhadjkw04j26qgag7i691fxe07einonlyl1lfh 1uj96fagejx1bdpuljm5qonzmnss5rr2ax2xjccz454hlnx7og 25 \
-sc0abgebpu27t5h5bndv23tvi7lmnipzpidzmw4pt7dzvro5d 0 1x -4zssd0pvs72flrhh7o3gd8piqfkbh8490cgzih77q4eo8ew6mlxnhh18d3 \
5t0xxbwq2pa4mkzoukkapda2cqdg32va6aldc0hbba3984rusi156cvle5 26 60jwqy2rlh6v7hc4llftio867r5son9b1xzzpm9udramgjhkumcp46eirl 0 27 \
-2a3xru2jwtjpx5qfa7crdcuu480sb4i19fze2gat0iwiy4wq35tvlzjl0p292fllzt 44vbrfsw5zbc119amsmocbuy0fe8qg4mub74vi1rpn4y3cx47aux7ja6snklirushn hpehnn @27,1 \
13dvdcdz 6i96ed990hz4 @15,1 rkrz9v3i51wqbsc8w @14,1 13bxjsz2gw8z5l4t4ev0ic90j7jwjcrwidc @x,1 4zkaik1rxprdhew7nycsitxzpyyhv3nvpdbzkr89yle5fk \
22untq79gdenzaxkx8kfgiqzkzrvohpy3a7sq9eli5rjsvev5 yar4qm1adj74jluh179kd6t7iq8rrjvpc5ac25rl7l0ywo8vw @j,1 \
d83zzhvg9mscdq5kkitixnlu2je9i5s9fb94189dby6l7qfbsrxzzk5w2yo 26kj7hc8z5mzcjnwm13yui9by84ilyig1zwrkmixmj7lzrth7uqbiz6dl4fvcwp91b5 \
5uri9b2bezpletymmir6zyd4nat6err7llocb8vx3vnol1sdw16le7vo456wr8o9szsa874 e7kko3v65watnocq5ngdx08dp84hwu5k4d8771j8i4skgct06lpmd6x1qr6nsm74gpyks5qwf \
vf1nh3lojgtwk6a9mm45n3gqa67flvwfjiu1u1p6qrzhfebrvm6mecks8520my7h5190hi5uy1r7k @1m4,4 -5kuhz 5yc1s 1ad4g5 @o,1 -7aerb 0 2v3vw9 @2r,1 @g5,4 @1c2,2 2x0a0n 0 \
z8fgp @a,1 5hxx7b 0 @1bu,2 @g7,2 16jqrj @8,1 @g5,4 6c2ywl @i,1 -el4qqn 0 -5xzt3l @a,1 @1w9,8 ifr1zjoxyedsozsf bst1np7okl77d7gg @1w9,2 qrvkrh @zx,5 @g5,4 \
2v @1c2,5 1h 2s 3e 0 @fe,2 2 2thlwl @1w6,4 @fn,4 2zcdj @q7,2 bwymg9 @2hd,5 gjjah @q7,5 212h7 @188,2 im5kl @fk,2 u879 @18n,2 lgmw5 @f,2 t6l21 0 1 t6md9 0 \
7 43c5p 0 4 2h27qn 0 1 18iszr @29z,2 @fz,b 4 @e8,4 @et,5 @f8,3 d 0 1 1x @fb,2 2r88r1 @98,5 h @o,2 3 @fe,3 @f,2 @fn,7 0 @13,5 @1i,6 @fn,14 c 1 gjdgxy 5 \
@f,a 89oqgz @6,4 @1oa,6 b @o,1 1 c @f,2 23 @6,2 f0yfqj 0 1 1if0yb 0 1 2j 0 1 g @f,2 h @f,2 b 0 @1be,4 3 @c,2 @cb,6 3 @i,2 @ez,4 @1l,5 @3,7 @i,2 @3f,12 4 \
@7l,3 @1i8,6 3 @80,2 2agnap @7c,2 5z834h 0 1 11 @i,2 7 @9,2 7 @7x,3 @1kn,3 @nq,2 @1g5,3 @1g2,7 @3,3 @1g5,s @3,9 594t5b @1k,1 -27vs8z @14,1 de2r5 @1l,1 \
1fr71x @4,1 d3klj 0 6227f 0 -10ylh @2e,1 q 9 de2r5 edd4ql i -6cqpqcmd 8vcztaqo r 9kubq40cb0nz qep2hxcvtjpc 10 8bhcdra7xv 0 19 7t740nxjpavuotw2tny84fwqqmp \
2anbjx6ol9vqcu5ojo8exzgxu13eo j 5jv96x3td0b4t 11k9wndavf39s s hj4w1cul5zpj0b8ot 33tjr2x8jywwj9kow 11 -gjxdp9vvgp9ejtvv md3y7s8wskzb1wxs 1a \
-pbmqu71r6kgck74bwdzsem7q1dc84mafb 1w1p505en2tuy5gleh0unojgigeqdsgdog t 99jsdlw6ehsxdtfg36wicjv 1mkt6xrzbir5zv1p306lweyo 12 d25b06w8gbl17z4hqk4a827 0 1b \
lu376u2touhi10mwx981vd9xhjokw47flohbcfxd 2yxvfj51wb601fbhe82yg40c6xphbd9167qd2lrp0 1k -7zrbo10plxb4wwqicxs joecgtr0cval2xkrwj3 13 \
8zwqcj6izdq27qpt5zbklf5vxr6wulw3grd m7ut91m4653hdoyhnhm3x83w3jrek5lg915 1c rzh4yxw0gxe4kqcn4pjr2xmonlrmkkr77ak3jnvvzv9mya9i8s68 \
3lsq7kjyt9wxc4hs422h333ktjyqd2ge5cfr40ti8ixwjbkm9h0jf 1l 21d5op94vrmknggpe2rm28ytrrbr3wraccg @6,1 23 -cxx0qaszkwxxebgtlupicvvbtmwl0jgzu9s 0 1d \
-66988vj7z7uzat8udzbfd1mp8wqsnku7eix7lkxz13ucj57eyag226lw1bubtm9478 78u6dt6rdxtew6d02ox89p57glq1gcyn0dy7d7x40kvpm74x72728asy65mgdrfvor 1m \
20sp17zmxvombjjew69h9n985h89w4jeixfbbsp8ylt13i74 8xh1ipij7tdgtdsmbpnqxpcisafav3e7xi2t6ddy0wrzo6b9 24 56d4eokaei9anm93tdr7hbwr3nv16r7jnip64ae88tft4w74 0 \
1n 52vcv9nqcj16uems3thf86beuamxthg05at0km16f11wqme7ripcqwsyd5bf18q7n89p7yn38ivzsty6akx456sqwwrw9665d6o \
czhxxj8itvo0ywv9inoovtimpecfl63vpjb3p83wadflxvzq6sbksqc2ryoo4qjdq5kfqv39bb5br3ow5d3j6o03mq0cpqg7c8p 1w \
-9l3izs4nj0mjlf9zrahykofk3han0rpzhqsqgsw5xjo1takajb8zrk3ktpppp1umg1b7kln1thso732pj9xeazybppxicmps000 0 25 \
-11ht76pssikx8rpr5gtxg6qvq1ptaqlrhf21p5xif4n2fk3c5h4rkorzji0flgs3ewchk24ws7eknrlx2cfub9fqmj0ystatc 0 1x \
-a0ysc0epstk8ugis92cenjlcp0nsmzjj5wggflpdjcwyfvis0xaflazupv7039mkbmaj08obd4kjatfjusn0eqrohk81urrv4hedlo8rt50 \
bvdwz2gciaarudrhjoqit6th5stfyc7tt1ovi06644k1l3dv0gyfmq80wowl24dwxz9100ebza3udn3difv7w93z84sxa8qkq0q178pcwih 26 \
biqmw8hewfdcseglz1zs3urzf2elnh8xwlfckdr82ibtxjyclqaksa14qvicjoc8bu0z5tea8r5uy7qtxn69kalef8o3byfjnxg7p0llw00 0 27 \
-4fl9vp6p1g2ghjqsfhrscvg4fwwbulpnbbdleahdl6prvuhkh3csj9od51ctd7uo6j1rwj5wx33jg6lh9s9lu1jtofx2xhq6d1uk7cnz9q9o1442tc \
81i9m31r9xutbfgwxtdbwh09n9xftxqv4yh859h5b1a3gbbp5adsjjq8uo6n3z0nbgrhcw94ov16dq4e7rczy8nzrt2l91nsuvw7n96o6lf3a9q4ut @24,1 @3w,1 3dpddmfql5p 6lo9mhc7ydxc \
1n171eh912lvr8sqbpl9 anh1bfswasytawqihla8 @11,1 5q1h9zozkqmudalmkswow6forzgd1tajkhds @u,1 5nijnebzlyae55fhzj3vshawayzwfjytage9tbmhju7l2fy0w @q,1 \
7dx9i77r1l7dtn0rh6htpzdc39jo0d6eu9lnmhsygbunnijl7cgtf40wnl1ofe54ae1ftbx2bsc5zi9bp3sdcjk43cvd7zkzk000 @j,1 \
2qnu0hn8xgfguhshinlp1pl1jso807mq7svog7l9jwm5w8tf3nn6vyla7d1qwkck0d2y5jbxz3ensrn2b9xklqfm5hfxgy6oc4r915y3jr86l1c @f,1 \
mjrqsjfgy9xz8dbyhq8rwllnc1ygqpq2teyqcpeafym8mmlubb6h799hjnjs86unvvd2a94jefdxy9bfet84412ixy7h4ep1c7urk5yc5xgt2xc8ia12ww \
12bhf67djz85hlkwuf8cgt9jiwnd8v9kcaslxud9a8pu8eshfm3rkb3msflsjgox4p48jcixeoc1j53swnfi2o8uab6g9941my4gu0fnyvtyloer2yxi8a4a5 \
2fzc8kz5giticxmn6xo46er0zvovgsrivhq3cp4230d1sqxpb3uit4pmdz7p4ut3mu519k0qb5q5pkyno4tlj6lppjgpzfmlrpxlz5r79btz9hur98dzkvageq328 @f8,6 -2x0a0n @33,1 -nyqzl \
@q,1 6iybt tro8w @f8,6 @1ra,2 ttrpj 0 k0g2n @sq,1 @f8,4 4rt0l @f8,5 249jpd @6,1 @f8,1 @k,1 @f8,2 @1ra,8 2suo812vhsk3b95 @4,1 @1ra,2 4zcf9r @4j,1 @159,6 \
7v 8w @f8,8 1p 2 63vhyb @us,7 3 gotupx 0 @9,3 6 2cs9r @fk,4 4 2gng5 @75,2 12z0ef @6t,2 8in85 0 1 lkazr 0 1 sgebt 0 1 e87j3 @10,1 7 4qts1 @1r7,2 16ixal \
@16,2 16j3dt @159,d 6 @159,6 @2jj,3 kzg1b @2ak,2 36iphr @12u,2 @b2,4 @3,3 @1z0,d 12 @1sd,6 @3,3 @u,3 6 0 @2mm,4 gjdgu4 0 1 1w 0 @ge,4 @21f,u @153,3 \
@2pv,3 gjdgwb @9,2 b @i,3 @15i,3 @2f,d lnjiy9 @3z,1 -20n2ap 0 2l4rox 0 1fjbpp 0 ndnr tro8w 61nal @a,1 -7n35t 0 q 9 v1l8b g0e90y i -1c0gm4oh 2yqn06ao r \
6x7oqt6whdfd b16staj02zuo 10 150h3er5or x3kefvl08zk 19 73p67jxtzyv4vkecf4mpuy2c2wlz 1hpmvlj886byre0a4jpa84aix17jeo j 127j2nv08u4t 83v7fc5q8xc s \
9ypwfhxhv2sckgiqj 20wnfdw91ju8wgu80 11 -aimh5788tye2wyl ekxhh6g7id8zakg 1a -3r489z31dia2wrdukxo3m7ij8nmdeud74d 9uxlbretj371o7rpzyh91qfcuqy7r3k0w0 t \
1grtuau4j6927covgox89b 9zuud741vkf7es0cef1l5s 12 1icjw8uhg4hxcna8hv1k9 6x4qk7oyj327wdup77n94 1b yu2b5b4taziedplpmocnul4ko96lbbnj1ow107 \
4v6t4gap1friu9d3lu4cjpty5f4jj4v1i8cshp4 1k -asvqocwxn5fa8u80 qs3jd3mjwu45tbdv 13 1gg6m3xdwpdw69giokcxyoddf107107sanr0 \
3ggac2nbc0hbpgc7pq7bgdo9ypadq0kauamp 1c 1j1szzcwp1oec2vj1nj59bpa02isibl3gegee9kgisrgpvf4jiaow 6qck0rug7yfn0xxu5bvo4z10m866ounirmqcx5cxabb5ogt6tw3pd 1l \
bqubu5ny5kepdlg8nuv8c11y73xtwydzpc0 @6,1 23 -226mmocz6lasqafjvop1u9bduzdr44jdbsw0 0 1d \
-i990mrbd7soyfmuez7po6a74n3mt04vnrh9l0musmpsi63hfve8puwocl8k29n21u1 m0q46stqap1f7ps58le1nybr4y4wi4djmjylxaq6fetc41tzow26xzjruzf4bsqruc 1m \
1ribcxzpuaplgi5s2n5aeiff6vc1j1ypbri3v5ya634ev4i 7vn9t38hoc04sgigy6xmdhhetsuhm0md6q5i2bca2vjig0t 24 3sjeeqysrlugqsrpp3xpy9vwo6odtte5cdkmyp5yw9kkzkc0 \
6s91g1sb7yc44i7wlfyy9m1zrnu95yj9csiqjzrkoh5svsoz 1n 1aue1a1y2yreoi0uuzviza66x15g4ehwudfjir6ggzq26z7abce9xenfnu7xm4t4j0k38lu3xo5p5hlr2u4ls54rynbtgju0ao0 \
3alsu7e29z59fro4i9n4a5flhcg05l1nbp2qrtmsspll1tysj06s3m6ewx62upwunpoumzblscpah3reld36t5rzn20z53v6215 1w \
-2ftcojdbyy190opj9331h6gtcujce5ttn2xit8jhvc0qzjrs1rq3tpysjlzqdvxlamx65g17tlywa5nlk8kj84gsr1yx2z42dc0 0 25 \
-7lnpkfotgu2he28ky6mxha07kd0567kxfh5bvnpgjiitbdpi2hqrrrg9ez5936eehwgfaebjp3q4w51zd9afs0nngjh6a1hc 0 1x \
-ok2sr2sqsjzjs525zm27jvarnwkmur2uhptevn5ulwyn7h800swf6otp2p3cprn7kctrhu5n3b074o4ddp3ppq9z75umkgbyr1f2e1w64k \
t2rvf4dqmvi1d9z1o5n2ytc1qkwozifyvb68qh4zexvjlw3nrziwpgkxka1vlzzaxpbdxhnf4ndlxuakj4ux7b0vwpuhpki3x97ln84qcj 26 \
5k5j5oo6c47czlwvw191x2d13rdmrwu3zwkvysmx1vdmovh8qqy93sxqbwbjqd2mgje6nvezver35yuzw33gwgmea07hn27bgq8yxmowo0 \
5tcrvtociz3lvge7j8bte5v7jps4zwhldgmujp0zvsdibktj5li6jhpsb97kpzzuzjgodwbvtq9x6rnppfddu9eks563jii0s91iq8tqvb 27 \
-lsgpovjyw1w4hzo5bhxtnntbcchx5x2wiuwxk8296hesmn1kv4yvimf9baayrfkkdzcp84llqcz9n3eivi3pys7gzqsvh3yweyn8ul48ae1z0zc0 \
13vlylfi9fncffeigqadrhunewgqdrw60qm6my1vw7f245hvp3lbs93jc17s1secoslocpzvrfkyg8el7jo53tceahhpuos6k78mm5ctzai5rbx77 o0ldjf @2b,1 8tel4j2mp09 epl2f21c3zsw \
9o59zqb56uvi3l407 1nlb3paenm20dnxatc @11,1 xzk5c1hho67e0rlmvyo05d00tebcek4rt340 kcr4c5cxnv0cdinpsbwusu5zazirhvls2dk7nzaq1fhene2x \
cdaqen705d0l73h0ucg888shl8mqjzv02nty6sw8k1ndl6874 @q,1 \
1vcjmpdms95vnfns55br356wia5q7baw60rwmybzdsl637qu87y82meerovzmt5ijaykiv9c9qbbidtbhaltbfwfagz2h2k7d7uo @g,1 \
1o2nvegb8oaxypdt65o4wdtis96owjenmsbw4mt7ump0tjgzt258xn2t8n9ovjckfoedqnt5jn5y09amunow6cj93ftftv2stejrrbl3nfy4u8 @f,1 \
340gfdif4rckvp9si9esc2nudsywe28cyaodz660r9xgp0fq8r94ti8m4adx3adzlo5g6chxoeqsg9hj1g41a70izqx98zkuw3rlmd29xw5amm65t2lfk \
wg9v8mdsmzphqb2bg6xgedkp35fc5xmsv6anjlscuolwae7q1213p9na4dkfw9a8yl6k4chtvib33d9mmx97lm8ccwouypkofb749adnhi7fhtv0c39ao3tj \
22owfv6ewusw30t0vudeaz5ga2y7ji7am6lym0w0x58g2koyyy9tmldif812y1fnpb7jdhnytaldiavd0d4zyivztyxep36czudosd2i11j6ays32cm90xrxp7cao @15i,4 @a5,4 -wfi8v @77,1 \
1t7kvn 0 @a5,4 -76lqkn @8,1 -1djue7 @c,1 2iur7 @99,1 8uls77 @2lm,3 @a7,2 @a5,k 2u0jjkzdq96lc07 @a5,b 97 0 @2y3,4 @c,2 2p 5k 2g 0 @15i,3 mqkcdv @15i,4 4 \
xvl2j @pm,2 2gflrd @9b,2 1vn57 0 6 @gs,4 @a8,2 t4n @1ft,2 91h01 @ab,2 33kwn @i,2 3mgv1 @6,2 nsbs9 @i,2 2z1d5 @at,1 b auj5x 0 1 17df05 @hs,5 1vn3t 0 \
@2bw,e @ab,6 @1ek,3 @7z,2 40d0mt @c,2 69i84j @c,2 5 @c,2 @1ek,4 @29k,j @3,9 @2y0,d @10l,6 7 0 @233,4 5 1u5hvr 1 6ivpyq @r,2 3c5wxz @2xi,2 1g @6,2 2 @c,2 \
@x,4 @2y0,17 @21c,7 2 @d5,5 j 0 1 3b2oy0 3b2ozj @2eq,4 i @l,2 @21c,6 @d8,n @3,3 qzuh1 ntc74 -2drmel @6d,1 -ax111 @7z,1 p3tyn @68,1 3k2at 0 349af @8,1 \
-1rosh @8,1 m 9 -1il555 16bcua2 i -1c1z5u5nt 1g8oqpqww r 1z3asg61ifz3 9pwrmf2vgtts 10 -hmcon 0 j 2jwd6de0z 1m4xcp996o s 1vpfm1ngn1bz 1i2zomd43qyjuo 11 \
-58zq6vjjwz1 pyk0aqgdbi0w t 7c0lkdnotbeyw8dphs2j1 b748ynmh2n4mbrgjvzrvg 12 -d71gj65spwjtixeun8xf 0 1k -a0i055vie1vr0v9xc 1o6o0n1a10nwb6rf8z 13 \
181t97y3jf8ht5cybvioyxnzq2zetnv00 23s65oznr6lb2mmky5bn5y48lwka7heco1 1l 2op3svcc9gc5q578z8zfqfv7yp4ynuwow atqldut3vsransxulby5zqbik2wbcrriv 23 \
-pwkphd3nj3g8ahxf496qjav9beqdvhzb4 @6,1 1d -eqnhgk06ts433dvgyuq13mw24bomi94o120eu443houow 14wpb09ir93yg8ic8y5uv3x8m8wyfwp7n9okzk19a9stcp 1m \
-43wrkl0aj7js9p984ux92pg7d1dzvjuix652j230e9j2o 0 24 1drbkwac194x34d7z0q8lghih1stx930yqojhg8wf3k00 0 1n -bjjwrob72gz88aljka1zu961cv9vxv3x5bp4vj2i44cd7hzao \
irn8hfpo01wi0pgj7774z39aicgyafqo63f300bmvebdmz19ip 1w -88iicl3czwunj7fwbksrg3gu9suqmrggu36nebtanpz11xzpre 0 25 \
-8dq7382tswm1e7ymfxihgdhavnre2xcwu0cf2pxe7g7yk7bp7m 0 1x -6y48hss7ewqbc4u4x1wmsqvtjlt2b7u0gvzxy6nmm1t1e2536n4ettsghhtl",
  "8h40kqp9lv0k4fybbhgm40jlbv7ponw03jf022eguogtzmcugxzrqtl3skky 26 4974isfcjw5bz3s1jpz6vwhtop2wuxx7kau1i3x29jfovotety3u06pra5yo \
48k0adcmsxia27z5nqqb209snxluuby01rpi1178fc8ezt6f8gzvvesjwaah 27 -hn801zqxue6dd20i7x69dwjcdwjdglumytonhvcnw6le10sm8vthfqgy9wjms2vrai \
yuv7smuct90aoqj6byn0f23agppnlx284u10l5xzj2b7048lrljivno5c9d3mykcyn l5of51 @1z,1 6jgcofw3 12vn2hobhvbb4 @15,1 4kv1l5yu1aradamhhc @y,1 \
d4n0ctlawuclr83ft96euqxzz2olkkegow @x,1 17dukpl3ryskqyihcogpjbe67w0oxlewr13aimvc3li7yf4 @q,1 9e9wnhozo4c781rj9gdb2ld8cova3qtw6y6vo2oldcrx9lfhse8 @g,1 \
8wts7tas2ewe4xqtyrs627jis70ou9y20hoq57phrdmd8wubi3mn1xdgisjuo @f,1 2ol53tjcaq0cwrweazu0c35scstc7f47toges8e6z4eoj6oko73uqw2jsepf7dp76r6eqo0 \
1nta6nwbdgccfpwojuw9oyb4tfv3qut8eiakhikko0r38146jx9jtgivs5pt5d19qa6w983421 3oey22fv1rt53rguz30h21rv4z3w2xwghkemccoj5vjmuxr83frp1wxkyjz5rdwhteq0q38x9g7ny8 \
@c2,6 @11f,2 -4fokf @2n,1 1oruqj @2mp,3 0 @11f,5 1lf47d 0 2ye8zp @c,1 @1hk,4 7gbf9 @md,3 @c4,2 20sez 4ng5w -dpef9x @k,1 -b4gqkl 0 @11f,8 \
1swsxd3s9t1owg2br 144ccu6ix57a3g3r4 @11f,2 rfwv89 @2yu,3 @2nt,4 97 @1ra,3 @a,4 1h 2s 1r 2 5w5fvf @2dh,5 3hy9 @1e,1 2 cl9y1z @119,5 1zxl9 @m7,5 6ppv evu4g \
1 2o229 @2nm,2 3vk3 7fx28 1 a9gnp @bn,2 eben1 0 1 37yr 1uz9k 7 efhz @3ig,2 5t2sh @i,2 2kvgu9 @2dk,d 5 @1bb,4 @1ce,5 4rbxcn @9,2 5w0rs6 @9,2 9 @1cb,9 \
@1bz,a 13 @8z,6 @92,6 1 @8w,2 j @f,2 76hryd 0 1 9cvox9 0 1 n @bn,5 @2ae,q m @2l,9 g0 0 1 89oq0i @a8,6 @i,5 @2l,b evau5x @4e,1 -15qem5 0 eb1cx @6q,1 3bgp1 \
@48,1 4dh49 @8,1 1pqj7 0 -8jn4t @4b,1 q 9 eb1cx g5rghp i -cgd5yna9 fykwad4w r a4dzwklmrssx tp160tu9gmps 10 n4ub7v2v9 qq4nf598ikg 19 \
184t4p3q16ff525w2ostf6yid4fh i2jod7teuf57wokz7thqeuy15xi0w j au1fffj8nzxtt 1xgf1ktl6irnk s k2adeeedoqo39fh2b 3l84z7l8oihcdwp34 11 -cx9tw24ch4huw199 \
g5imeg5l2b61ql4w 1a -myiab7d43mukiwup61ei4qclkifgtmeh9 26n028qtvw68xo08u8l0gt847dl4vs5f7k t 3kor0sfubmlnopqixtk94p8v cq5x2rsdu9bxbptcoxni2g94 12 \
dpzac3m6ttql3ov87yxp0fr 1l9qmuh1qa5znyq6347frb15 1b 1wyaeag5kk1wlgilkwr1z5b62csr344mcfe5yov5i fhmce5oz2dejv7bi4a8w3op8sve7m2rw3ibnuyawd 1k \
-29cmaai4daa4kbz56o00 6u93qr5klojqp6wzxrjt 13 9kp5dur0ypaba9x4fzhomd8zgdawc2iuwkpk rn9zhana0u96yjtwu2lkhp6gb8eec5fp1t69 1c \
4g4tz7p8k8ilb9jxh806smabrw1ybwxybiro36qadx6oxt0pfv28 12035q75rxkq9j7lwbl1dsd3hgphckzmw74xcwnlhi3l1ljbnesrf 1l 10nodylbj5ms7o16kc79a1yhz9tka4qsqo0 \
6i6l1y9pnhpggllv0q0u8ee82n5i73ea4nt 23 -df1owhszc0cju57dfnktkyratd0t2fj3er5s @9,1 1d -tweiidgdy0axbhxbj0j8s7qgjvu6jpby8d6897r30eo9ali11bodyjrbppcy7rvdu \
ogvvolfuemt7xwg8bpndjct09c533tetj3gwhj4itimetk3t4e3d6kb9iof5gfeqv 1m 14vu8xnrg420fl0jxfnswxmzsx5h5g24m0y88qpxmig84w90 \
2igz47r1fzmdcc4uf7944i4dh3gi69k9ud3uioyk8fz0zzxn 24 2en8zndr8v6qy7711cod2yrsl1utp9anddw1ppvfc7ai0m1b 0 1n \
y37wpe7g34tmdl9r1m1p6l7e4sryxcb15vso83wbm6aoy0g3fam934y2wruaaohhotu0ochjfocczmpvlr7z2fcdo5ixbsw0 \
298ism8fsxmty652vt585pml2seuxbdppmpgxzi6smb4g2393r06i89rfgvool6alpx4sjrak23nelqox4wqbp2k9se2ailhj 1w \
-1afw121anht2y9erpyl0gh8nwa56jmfeh0pm6gf9qs6xwlx8spabngp30wmesxl53j5hmiiuedom4nigf5wu8bimeuko1rylfk \
1oxe3gobup84gmlt5uux4a7xt3b56zjaa813phmn3gqcc1kftt94vo7bklnrifvpyafuletgx1kqjyb0ouojqrsx7cajpvy459 25 \
-5ni5ahz614dh9phschh17r85mwbtkcu01ad09jtx0qmp9s549jaz11u9vowmowbfvnxmx346ir2td7uuhm30prtu40bh5a8 0 1x \
-bspcqgfra31mwfarvjl1n88vkb2mygzv60sbchyehkzargxiu6cr70len9g61crgpofraprvd77s39bbdn44m9ot67qolohog6wh91ow \
ei1ysh84y1xp5vffi4ub7obk15989l93ak6gcenal0ik22injf2aoa0rqxu39023umzsf8rr25kvpf3pfukfc1jrqlo5xued7vpuhcn5 26 \
dx7gedmnvlenmmfvw1tshvdq7s8o3qgh8pjsptog447ikxgsqp6bkk7whd9lfmofxc48rwec68549dd33fu5b45exc8iqc8umv17bz1c 0 27 \
-f08yhmx8g59bln013l6ss6zd3vfzk0lm6oodj6fuq7twxhex6j4t3l5j4krfavw5n86kqvfuh9ptf12w5tx3090ya8a4ujnvsfc96oyt6wo25m9s \
sjwtjxb4xqnf08jw5n2u671xhli6oruf3wl7p0li5ontnkc86zv5k1dcmigeyqnm8h76wdnvpgn6dtuy3dt3999eonke0ultu9nukozmccsgoyft @24,1 @2d,1 s4o3c7nvmd 1hg9auaih14w \
@18,1 vihtfjh1oxntkx0xfpj4 @y,1 5yvdh04d0p16tzfvbcdurjgioye6d040ox88w @u,1 33ab1moudp0rfvh3i7mnb53jkc5736lfixxrx0h94yv4anrk0 @n,1 \
11f3a64ufvvq5b1t8eiz292tlwoot53di4x2vtjs4dkyy7ffsfb5eh6zxszd66yfuat4efyh962kdn8yggt4rc6ezfm5sgyll34 \
17i5wdfoeu5t3hmaaieixn0yo3frosrr9vojd17xvr1jo67jym96w0u2b8ti9r06bjwzd9qb96gqn49b4bjpa04nb7t0htj73nn5jg1xf \
8klknp3e1pcplveke7ofq1st6b6ij03gqxdnduo9quasqg9saj6bxq6t8tdwgs4i5c9dnonlzz8cs7byvrm82eakrwzjey9wd28mqzp4oxz4 @f,1 \
2amqt4fnm1wf0jzroro9y303uxw7lovvmlnlbyvjmbb48jwxbrpon4ua82bdmqrx28bslm9cn64u7g2nqbhtgshtv6f6xqqabs47si7qtmzqxxa8pv9c0 \
npigcgc114g21t3zxp19z6n048tjofcc0lxdusxn036fcth1xfumhpl3vradecyhmimake1p8g7lu3rnkpy3wmalir5pt0hdvmzo6pzaejx32whpduq3uhz \
1i8ebiwkwrc7fazktplq08zo6odyiviim6l8xz4wdxo67tps3ub75p1rulqx7n4d1w0a0qd7s7oepvaempiekyls86ljyixf0he3396r73tu53a91ok3jbcqr9j4 @md,8 -66qb 1hl0g 2bpcuv \
@s,1 @ab,6 @wi,2 265cn @8v,1 4uy5d7 @c,1 @ab,4 7m5cx @8,1 @ab,4 hrgxb 1njchs @ab,4 @md,8 iwohmk0j2nt5n cgn7he5bjluhs @md,2 pkkrdx @ab,b @8,2 @2y6,4 3n 0 \
@1bq,3 ctq9zl 0 @9z,3 3 @2k4,3 @138,2 2 jgwov1 @6,2 1ryo1 0 6 m6r6v @i,5 @mm,3 2m4n 4rgu8 1 ji4x9 @ae,2 4b1j9 0 1 asnod 0 1 fqcrt 0 1 fqcp5 0 7 3xp6f \
@ae,2 hb7z9 @bq,2 ln83j @nv,2 1ryl9 @3km,d 4 1 gjdgxw 1 1 89oqgy 1 1 44ud8h 1 b @9,2 j @9,2 3k77kf 0 1 9ez1nv @9,2 1j 0 1 5 @i,5 @3gp,4 0 @u,4 3 @c,2 \
@bb,4 @16,3 @1l,6 @1i,3 @a8,j @3,r 8 @1od,2 @1c8,a @1c2,6 5 0 @1et,4 f 0 1 x 0 1 30 0 1 gjdg59 0 1 ht 0 1 2h 0 @1v7,4 j 0 @326,4 9 0 @ms,4 5 0 @c8,4 \
@1p1,i @1p7,15 @7l,4 @1bb,3 3 0 1 n @9,2 1bz673 0 1 f7ean5 0 1 13 0 @1c8,4 @2sy,3 @1c8,j @3,3 @1cb,11 @3,6 mkciz1 @18,1 -10ggtj @1m,1 2qnjht @4,1 pquaf \
@4,1 5brif 0 3lqlh @6,1 -a69k9 0 q 9 @c,1 1dxt9qk i -2stpkiln 65ya3a0w r 3sb1ux07o6zb 5qh4vckefg8w 10 did1k75j7t mxwjhe9lpszk 19 \
5yh24wkycqe8mx7ifm4c4jfw6rbl 1judhsd09ane3mgmakupnzqfgj6fb4 j ghre7fyz7fit7 3r4plxhhos21s s gtpaczh6trd3ishul 3hpi76d5zsu10kwhs 11 -ce2a6gys2gude3y8l \
dyu0spgnz7c42blz4 1a -9tslsz8zqbdkc60khrr6zfetv9hk3dj7sx xzz1z2k3dwpl3ody3xky99sq777snzmum8 t wdndehmddujkslp7o07h1v7 2qk4yhtarte3sb3at8apknps 12 \
337vcy8wpugvk6t3mr6057eb ay8jtz9739kf58d78x6uamv4 1b vr1vo0pgv7vehjuejg0n4we1p49f56qw9rzabifx 6nwpayneaj027tjzbjlvjma7cron2k4l856tkbdck 1k \
-91dmghpm92yw2paghs0 qhirrjd84raps5xf9mp 13 ac9put1q0icacmo69boi0ok8viexgmxdz3n t4lnebmthg773ycs9bjgo4s8mmgr66okzqk 1c \
1brx4i00viw9hi5jg1ro3ze41rx5x0w06nplxt58oowl77d3sls0 e6ho3kx08kg6og35ywxq604zv3pbw27v9qcgrite6z7wm4kz14qz 1l 1fkqekeapebjkcnqaqls1eodiwpxxy2y9s0 \
a70dl7o6pwo4adtoagn0fn9vtinv3yqlqwp 23 -4nkv6o0cby75jhniv3t968j8b5bvw8qgjcw 0 1d -q5vhxayqxbl1uurqyw8bv7m3p1y4pgbcqasd863go4ydzfd5vvxp6s1islc94ia6w \
m8jn2bk2uq6cghlgnvz4cq2uv34qe7nejftkh717gniekj4kb8f9yo1r9fsau0djx 1m 1i8jva7nlyubqgs6aha30acdi150ahg5a9rejow60vg6355c \
3t17n6vp1fm9w0tei7po9nf5n9jjjist3yvbaqb2dosnz49b 24 acmbnizmvd7p3ejjrakgm168ys3jn9zxqafgngpo5x32rz0w bf3mxkn34auto2g7in50sy9gxsmmmkefbwlxw6x752dzxcrx 1n \
qemforwmlh0ym7o2ybhq92lez71667k9sd3s0ogrcdzjjfcsmiewcobvm2z93p0nijvpye37k51zfyat4vy7i9zl5fkjp9gcg0 \
1u7apfc77sx8bvfksmkixks7mtlua0mnwnlhsxwxemj4jd7u9cf2fomoeclfoxd6z8pkkroxrnx7h3vse1f0ay8xpawwsoo0xyj 1w \
-1dbxudec7w0p07gwucrbfli7eiqxnmy0y983dn59h5zjzm50b315cva6a4l7k6cyqr4odiflejbtoq27ow14kskky9eqsluafpc 0 25 \
-4cdp4d5qv5w2q1l9qnyn0qw1qk3s87iy01cqu8bvu0l6oii0ar25hb3rxsgrroyl8t9yn6w8euhr6m6tiry4u5jes1gfblds 0 1x \
-53m9p7ozk3inkezh57drrvzc9fqgmfht1rvwhyv17232n29e8o7mbhnzpk5pu7dl9yvmy9v2nes51vzw8surnwyozggfw91efia1l2s0tr9 \
6501mk99hkqt9b9hd0djgs2g5mzltjnz6r3nqypeu852njb8yoizkwzgtuoqy2c6c8f4lh1vxxwbb8qn22l1bq5h7k9utbn6sx28ocbk6pm 26 \
2yibrutvls6wbjkc1wqv80wbk9w0kt0fv29nakdio96vmusfmza54ul6i45cqaafx2ofif3chlztigcj41icw752zks9kff1cimd87aj5fr \
32i0ta4mqsdemnmqoi6rqe182thswrtzldjtvhcpf42jbrnmhc9hsghqexcdh163647kaqixyyy5nmdbj1ainv2qls4xentlegj4c65s3ct 27 \
-275dzwcnrg59tl2w3bh15xz48hhvcqj19o8e7i00law1yfg9hqi7y7819cs38i7a5bq7ff0zr9nn1dzn0hc5pwnunnjyb07u0r662d8ak0tb2dljkn \
42ugk0ns1fbo6zn9cjr8zlxlwhihh1316fpkpngveo5pzfpteq3wjmvorzlat4pi8ffx4112sxv3orbj5sqla2hahn0up27km4yda7sgfrxcuu4i1a chgbfn @2f,1 uek5u18h9wv 19vt2ysj7flz4 \
@18,1 3ty9ejj1hpgwit5s5fy8 @11,1 1uk6ofe5k0aq63phet5gwo8gp40l9krb60ow @r,1 bkvtyqoui8h31ay2jd8wi2p8cd33i7iw9of1c8u5uvvaq02rk @q,1 \
11s99f12qlgnmqxmrb6uoq21bkhum3wcqj0tpl8cs39an8ytb04nbh9vc0v7c2ewxyzmuffm5c5xpvnpkbor20pd00oew0rtrcao @g,1 \
uk9g50sl1x9mxe4gc7okvdlx3yxcmkt65rnvr1xxaqrtez3h4rv4a554cntjsp984zc7cr85xplk1b7d2dvghm6ybpe32bw5uo458c07ykp8cg \
21f8a0bw0pnu3htmo9vmhsysy8r8qijil7usctqfpc2uzpuwpd1y9tfudzsnekcr47pyk0ijegxjudnrkwdan18n8tifcj3sb2h6n3w87vyoff290n \
5tvscv38mj75tunncmm4ch2of00bl03avw6qspgqco7fjj54i4nkh8rmu7xj07dav42ivfrvcn1o2mfzaugc6w1vi9djqk8i3fk9j7zmxxaldtnuts4sjk \
3et6lw14xdc4cs9gg2s7xg0pa0fmgc4n6c1ygi5iwofnid2v0mi7tlivv3mc74c1bx9npf5dquw6s8lhuiocqkzbd6xyfkmyspo2xarjyyohekj93ffr9assr \
7qx0e7ztvcizp9a6oil6rgfhfrugu3qwjosfnxo3hmj9xmqrabcyvkr0oarkqvyoachh5kvnps29hjqs4xb753i97zhclhmlu934kewd5cbg89r9w59r6zczyyosg @fz,4 @33r,4 -oup27 @q,1 \
4qkxbz @27u,5 @fz,4 5k1ur @5g,1 2fhjfn @qa,5 @fz,2 @fx,2 @g1,2 @fz,e 2vl0dmyqkqy78w7 @12c,3 @fz,2 @fp,4 @33v,2 18d 0 2j @48t,3 5v @12i,3 50 0 b @6b,2 \
2d70t @6w,2 532esh @6,2 l @75,2 4f1pl @6,2 4tx0r @7b,3 @7h,2 d0pi7 @85,5 2ddspf 0 1 1h 0 1 1 @3eh,2 l @7b,3 @1rv,2 v @1l1,5 n @x,2 5x @9,2 7 0 1 d7fj9 \
@r,3 @c,2 6namv @16,2 pnuxr @f,2 2ha91 @6,2 fqftd @6,2 jtk9z 0 @3,4 @7n,9 @1ah,4 @3,6 @9e,3 @h8,3 0 1 7u0zt @1x,2 1364y9 @32c,6 @6,2 35 @36,5 2t @6,2 2t \
0 @3,4 s gjdh1d @ck,4 8 0 @12f,4 n 0 1 2 z0sj5 1 1e @i,2 22 0 1 33 0 1 4s 0 1 7x 0 1 ek 0 1 wp 0 1 384 0 1 z0qov @r,2 jg2 @r,2 2zb 0 1 12i 0 1 kp 0 1 d9 \
0 1 9e 0 1 74 0 1 5m 0 1 4l 0 1 3v 0 1 7 @x,2 2v @x,2 2j 0 1 29 0 1 21 0 1 1v 0 1 1p 0 1 1k 0 1 1g 0 1 1c 0 1 19 0 1 16 0 @3hh,4 12 0 1 10 @2x,5 w @19,2 \
v 0 1 t @3,5 1d gjdh1g 1 1 89oqiq 1 5 @6,2 2 44ud9d 1 b @6,2 4 @6,2 l @6,2 r 0 @i2,4 n @o,2 f @f,2 k 0 @f,4 11 0 1 5v @o,2 4d @i,2 6z 0 1 ch 0 1 dq @o,2 \
1b0 0 1 44t8ln 0 1 1zsd @i,2 53h @o,2 1oj 0 1 fl @9,2 jl @9,2 dp 0 1 2k @r,2 20 0 1 6h @c,2 2p @i,2 4l @6,2 1z @6,2 v @i,2 1j @6,2 2r @c,2 @kh,3 @4i,3 11 \
@c,2 h @i,2 1r @f,2 1n 0 @oe,4 1f 0 1 p @i,2 m gjdh1j @a3,4 c 0 @7f,4 @4o,3 1r 0 1 2v 0 1 4x 0 1 98 0 1 ki 0 1 1xw 0 1 2dir9y 0 1 e5ugsa 0 1 2o7 0 1 x8 0 \
1 3h 3b2p0b 1 b0 @1c,2 1k @6,2 5w @6,2 4o 0 1 3u 0 1 38 0 1 2r 0 1 2f 0 1 25 0 1 1x 0 1 1q 0 1 1l 0 @73,7 9 @13,2 16 @13,2 @l2,3 @5f,3 7 @c,2 x @c,2 v 0 \
1 6 @9,2 s @9,2 r 0 @2dl,4 5 @c,2 o @c,2 n 0 1 m 0 40e7o7 @bq,1 -z1d1b 0 -1hoqlh 0 dessd @f2,1 47v4h @c7,1 hiowf @a,1 -4hqur @101,3 @c,1 a74pag i \
-2n545jjl 51arllog r ah2kueaqljj l2yifewwo3k 10 tvwlj 3dflo2dwl4w 19 -1jx58lixm2fs7iajk9nr0igck9gwmecak8vm4mvo8q2r \
c7o681fhujbgjid8d1ewhtmsjlpwugwepc5zc13tvyse84av4 j -6t2jwavgd8yd 234jsxw1cakg s -8joai6rs3fncdd 2ikozjmx082ocg 11 -44hvu37maggx 6zlheqjnomffmkg 1a \
4rab6nnad0p1eexdfka3u8vbx0o7a8s0w3ygum7k6vfa4nhcaf zfbybibjhf63mzjud7666i6pogltklt5hnr2ofnelm2mg2gdn7jls t bpmdacsehfdycg8djh7bef gw7c58ocfmb3ydcuxqxrn2 \
12 -20smc69hz1q2pxj75pzbrt 6ra4uw9qknbn6jqqrwdi98 1b tzbsdfjv712h1xrsh3des40xxio900gbu1r0t6apqf5u5ndgaoe5xpv \
h4la8wmd96vnkh3eumuuhgstsdbijan5mxkzoqtz9uvnbz6qda6fv2sfvslg 1k -6m0o3fr1fu7c8qo000 10bkyz2avowr54n7k6v 13 -5jwb66m6966xfwq593yba472mjun49cfox \
1s5yfd283giwqls9m7q7ssi1v6m364nvdvm 1c 6gs980ja7h9ij1uzb7hjqvt8538o8qm6ztypvo2s2zluetou2v1t9v2af9mhbtv2w68 \
3939ecxqarp7u6h2ozbs6xl3slfg4jt34y5qeasycgd380mrz3w6e0xui0x6mb19qguc9gt7 1l i1r6avutlnwkue9s7np63czgrgnj40000 1vxu3k6la0k0s64inirrbfcrdyj5h2tiep 23 \
-bncnfnkeetmdkbkk97pthnzot34s1uy1vk w2z7oj41q9gdaw4t3v3we90xlb1l2bxoxt 1d \
-3qpls70p905ugr178fairz03x2fhecog8vk9ubi0mibl24iszx5g39j57qx5dn5njwt76jt07u8k7m9t2snb \
ls8gktvs27gegt9l5uqq28hz7e48c2fszoqnqkamgvsj1bwqf9saus7n51tbmvq2zxz6vcjf11bmr3zgofw6 1m -439vg52yqwtq9guwzymulsut8wnhntq6xqjfmifng4wmi \
1fkk79h01yw7jxnu24almj4hsiihjs42d0pkgucxdrbr2b 24 -1eh2amuywgbna22agq91pjcgwyfq8u953vj4r0kcmbvzg 0 1n \
-ebz7q5hxbjm9tpqz2sv4ofcyqtdbtcwq3p43orpxx4hlhgpmh7cwb4bc2967fbnre2wcval4kca2pfun8xate52vzxvl2krkk1vna40cuczpfg23hyq6tfbq5n8j19e437eo000 \
fvtdqtrvdadjxh9shssszr092i33bunu7tc1pkh491bvspsoopq6jw180cnxv3xm9badmgf9txjv3569kymptwjexxrumbxrexmg02ubgrlp48nwerxjw8ttv6ux1kfijzrk0rkp 1w \
-5xufwu4pg2v3p8fl3s1f0issum2axet49sl3msmrvl75w7fj1x39m6jq0196kcpiygi5sbq9binnvmfc3318lp312ff8q7i6ddoplj3dk2k9uodg33qfe8ot830r7jqpb92snrpc 0 25 \
-5x8juezz6zevpattf1qrhgox57hasab2xpkp5ye1ubvg3fym7gz0xncvqqyzkfqpea8sb59e2tpsuy39cvf05yzc1ou7p8guizbyrwsnvinhm9sfrq6qfrhm6c3tss337expuayo 0 1x \
-bhphcq70s0ej9lng1k2uee1wh7dg08ieg38awpcuu0l06f13k3z8g15342wy5a0ig6jm3wb5yvazdxkanbq4kn4ruad99zdilzhw63b6goarybw049aof9h8n4jeb8ky0do3gheea1rs671d6q \
bjxnsxz3nl6nklqah89q9ke4go3lwriarlvcnshsa9vf6is68le5yial78r465e0d28d9qc386t5j8xu1kkrx3d9rvmyyf2m4ipjs014ondbodvcsi44zsrd53osygyw1bjtte2i88elpa97vr 26 \
1en2u58fw77oww46feis85jvjd1bksf05f2yhz295y8zm5fhebk3ehlmhg74ghuu6xr97l3jctltm2ssv3mtfshr1xoqxv8zlge53rjm2t6ciauycrmkuysrcqa0ju49x57dynnnjwoozrhv4i \
1a7qn7rwemcqmaex5wx2x29khuoefn2172fhen5z553hoq34oydknu16csz0golk1g8xh2xccwr8m4zrc6ab3odh33ijvtoagi2u7404iqlhapjhf60gjz71gker7tvvk5a7b9ka0wxmet50vj 27 \
-5uava85i6g7ussgeoz8kqscdgnl7a2y3raqdtoeuf1zf94x0q04atiq14edubpcodeycmfv2eusaag1j6zwkgrw64p3fntsbvkykinzf589eg3tdzdmbnnmm2bgf6ldb5fo74m7eyb3vy33p7eem57lf\
0 \
9xeh0t9w8w0oqpzvi4bnq4eizl5z034j9qnrep8wqjwjrsvkas3fweglsscre0mv7m9q59iko3yy38zvs90m9of3hpd27ech77rug3pzllhd0r24mrvr09oacjh30dnt7t9387wdlzb1d4m021u6t2hdh \
19w35t @h2,1 484ppb0z47 4ono3fbb9csg @18,1 49e0i8vwvppg4lu3ev4 @y,1 7x8jsorxk1024hgrm6p32zt1o9fc44ijh8g 4apolsf05womnszi6cvsvldhdjjgncc7324pej2s59z96x \
x26le77jr6gavsksew3jzqts8a77llu4fl30zj8drhepz4 @q,1 \
68roza9eg9y2qq3b7cpcb7fsmo97imp037qlg3kdouy4g5thhy7l6xqsjhepa2lis1zrvfddx7djw20dw7pxoj7js2vhb1at5tf4j1ec436cy31sajzz8r516xb39yoq0jujw9xxc @j,1 \
zhrfvyhv8chg05ngubm5ie8em5wipy3n31liieu3sgihqufytnw8a5i9qsurcofscsomkyfqxl5nif4rjqhtmnuzsb1diwispyj02tfxaq7xi5uqyaw3x9dmuwkcf4rvadu0pgz1d9nl6iyclj4 @f,1 \
ly0puwgyklnuhnbvtyetdp575fnxh103xybwxeqj9cc0fq5hz217ugt6xo5ubeljiukf1sug4cqdtjpaovhbbqum0nh18xhig9fy7j0cny2iaxowwg3xm63vd48q118608o2mhu8howyh1maau3q8kiy38\
1s0 \
xhhhsj8gwlpnuif6x1hhlawz8pdko7i8d8erbvfptcubo6xhn8gpckq5cv9u6qzbkpgbfmlx3qqbtny6x5anr1ulrow50i5iewck9gsh63i3z0s0yexvbyrkaux39efoonziqwvl9bzav13zboxr952zku\
w8q1z7 \
23fdfwrvwib7chw5z0khud85z5f53el0iyw6txcxx211dvp6o2l0ggtr6aud4cv8sr4w92xm46e4auru47pjstmpjb394amngi72zqlfgnuitahfxhj0k63gg7wpzf6rqccd4jpyfh102ejptsl04ceud1\
5kv3g1k1se8 @3nh,4 -cc8hh bwo3k 1jocmj @2z,1 -gdbl ntc74 @4,1 @4kh,5 -7xbx0n @a,1 2fmbep 0 8grn5 @f7,1 7dbk5 ntc74 @3nn,2 1inwp 0 0 @4kh,3 ycp 0 1ih7ol \
@o,1 -4iqcwf @3x,1 -ftlbbr @4,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds \
9elrgwcmibastva9 7dcehrq2zm4owxkw pw5sillrohzracxp @7,1 2oxmb7 @1y,1 5v @ju,3 @k2,4 1h 2s @a,4 31 0 2h 1 3 @jz,2 2pgkcgx @1a6,4 @h5,3 3 @ke,2 2 3e6pn \
3pyj4 @c,4 eafad @c,1 5 @1mk,5 @i5,3 3 t03db @9,2 2bn51 @1a6,2 24qij @hq,2 hnm1p @hz,2 g0oyn 0 1 g0ovn 0 7 rqfv ntc74 4 105xg7 @1i,2 78q37 tro8w @2bx,e \
@4kn,9 @1wy,2 j @c,2 2iigtf @1m8,2 28yilq @1me,2 9 @6,2 @4gh,7 @1mq,9 0 1 @4gk,n @3,3 @31s,5 @1oh,5 @33v,3 d 0 1 5ighln 0 1 h @c,2 h @3y1,5 @4ie,d @1x,s \
m @1di,3 @en,6 18t9sc @1df,2 abb3y9 @c,2 4 @6,2 7 @6,3 0 @zp,a @1l,n 32ujckp @6h,1 -e12gl @80,1 1axmjt @60,1 26lc5 ntc74 1mrrnr @6g,1 2tldh5 @a,1 -486l \
@290,3 2lv93m 36v72dh i -1denbbnox 1kq2lm7i8 r dzvfo3lrnb 2yuuvx1w3v8 10 -xuh9 qduajpstedj4 19 i5hy39hulvzscsnpnux1sduzttuux473 \
59qhw0h7ms1ifk4tf305l6yfhdyfjpn668 j 2dwucsbl3f21q1 o0g07ckv59yio s 9rgq9wtnfbh7lfnh 2igvswotwirvkfpc 11 in9hmci8o37 b631chacwjfwatslc 1a \
-ujil1885isiyr3kwhg19cpz9gelyb737bmoqhj 28bgubj082xrsoa3h2phu5w4sbnj9yuxy8auuio t d9sfsqvm2ywssep8pswd1bk 11i2i0dka9uys15omfykuamn 12 \
-905ncj80tzom9pbufqbykdnb af0p03rmuqlnsbku8flseyae 1b s46y7a91336xultbr08ye4grzw5wpyxmk0m0qu9eg2bqz 22wu5fhnerpediw8ss35wg8uik3acqmulsq9cy1ruz2m7s 1k \
-64enkapgtef27afua1hc me999wpoyeypdyys5l2j 13 -1lf7tmjcw9bl208n9xd1tfby0olbmc1ow5z 1jp351z3q6hdlbuf6kx75we1sdbx56o4snk 1c \
1iwcymh95gpdbojrw7pfffox7nsc8jn5m0hc0pv4hyfm6hbx27taaztl 3h5xhm9cb1nalpm9xdtx5xsip21yernea24drmnj9246mncz0j6fgon8 1l sby49969theq7wmnj4i4d8mtwko8nhs74 \
3hbg2dfzdwl3kzng5t2p49vm0tztko0ash 23 -1z0npdgpaqc8xwvp10jm1i0154r127keps 0 1d 1dv08i5bs0ltmqp3nk27o4o0h4oftyqk1yivjjhovbwmfd8w2rvl3o928x5h5cesil0hw \
2tx4k5axjewbclud0rrn1r00lcc5l37f1q89csrs7f7ivoulit4qj38pjra14253auqh1 1m -2hi47r42hjr0wq9dd1ba6tqvzez8rdomzivgqrxr21q4wlc \
bc6h16k6j3ycjtod114wfq0zs8rcu4ko7wb74gfog3gt9md 24 -4jvo5ackvrmp7sgkbccxolv5mmt0vlfxlne3ef10xln987k 0 1n",
  "8cgk8fxk8vmvhjh5wc58kccr1aadklduv2mudu99kycs99ah82uyxds8zg98un7cq8ptuiw9tv7lpxqznsx6iqndoqysq37hdrq8x35kw \
rnk68ctyimfjab1yzcumckwkcl62yka0z3k6ul849ip2eh0ixmoak3yq1n5b6oeoayfcpubcrv6luhfomcphe8axppf33hlbals040p1b 1w \
-h2h2r5u5397b0fzkmr0kqbc9isz16afaw0q2kc4ddt3lrr5aeh60xy2lonqsft36xpcwird26ml9e7c3qcyed7yhiqfjhps0x9jpc4wzk 0 25 \
-uiimklucnw6julb092cgxmpj2wrjat0hc8ioh40tj9t5etztyhtnzg24s81jjxj8v7vpvn4w160at58ij2n0nx4irtsdq33mzej668 0 1x \
-1prtfze87o62n9p69ptn2pqbcs6ncciujm0qba1kgeyqn4pgpqs5yns3qobkybj0irjwzz7qgd50mk6k5g3p94fofgbkx3fz4mb9tw6nln8djle3v0 \
1tao8d8kl9fm15aezghqndkmb8569fya5937ezqa1nr7bspmebt0uvcx3kzxn4q2jfnhrgw6actqze0mcfx51fpmb1x2ea0rgg7avc19f4i8oxsyjt 26 \
1snrf4zs6e1673urqrny9e0p7yed4rchfydqi0sfo1xddbkyryervl9qyc7hosrnt569726mwmeti6qludb0r6sdad8xvuc7a7si23a6rif64g0mio 0 27 \
-3kv2205ghrcu62gh6malqqrz9fc06l4q9ofp5iwxz6qkybneiq61xncwo0zeelqkn9yksnjrke8mgybt36bcog05v9abr3ap6iu9tn5vre553fxdjru2p6sqo \
5h93ee215lh5qm9vy546qi4zgxnsyfazeil3qav2whpf0u7f8mnhk1xan0rhxwrxehkygw5gv305ndb3vyua1ug651ha6yriaw4qp4ormh76vlk0h64uoj5hz @24,1 @2b,1 31emixhho0f \
1nd55qd1u5cg @18,1 2q1yimy5401le3ay885xc @11,1 zm5djwr0ldojcn7dvjkv5f1wst6d0k6h34 @u,1 27pq85uhlug906wxq51erftighu7tt9o8zz9jxl5uz3wd0jk @q,1 \
7zsc4ug4gqz2v437aubqmwca0q8e52lzkfugda34repufmt3b4jnav18ygyr83gyyeap15sjmtns1lttze3xrc18ft6s8ui5g0j9c9r5z4 @j,1 \
t6j05qznj4gprsljfzp1o6o7uw5q6xd3edksm85ff52liqn992d04nm92o1869tqihfddetuco7xapedekgy1lxto4ilklogdhp1jw417w5ots765bqio @f,1 \
ds3b8qh8yztfhp33pyfasfmaqik389d06tkvkrrvi8f2c595pr4buklb18zgjxtp09e403wiy4prpnfa19i15lco8dxrfr28750fzookotusyt2azlmldzkd7jh1c \
heyrvkrzzgofxalnrrenysf3mj3uozrqm6wpx7mma15zujvuhozu4dbu62dvph5gv5n0w4vtki0sb3bihtf83s7s30w875lfdbkspa25b24kayoorjg366ukif35ax4f \
15mmsawcfbm7rvdmagsewlrpcbc5lsuksljhjhcoejla69p0e7exhz4kvdu8s1fzz57sx1d6z7s56t1ow97kq5yj0sa115l38646ybbuqoxhc1hufgna2kjkg6qsgn7njznr4 @ch,6 -2fmbep @31,1 \
-oyuo5 @q,1 @4,1 0 @ch,6 -1jocmj 0 sq8l5 @c,1 14ycy9 @4wy,3 @ch,8 ps5m1 @ch,5 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 \
5sq2xubv5f51rm45l abvq6efmx4v3oezr4 8wvtdwk1b95eh8fot 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg jz9p0n @dn,3 @ch,cj"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0440Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0440Rows : Rows :=
  SourceModel.build half0440Geometry HalfCapacityData.lines
def half0440 : Input :=
  mkInput 146 2 .bound
    (34627816194356818792016586585808155585120049571091055897023768384951 / 201856142771017990507157272851964895711856500000000000000000000000000)
    half0440Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0441Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0441Rows : Rows :=
  SourceModel.build half0441Geometry HalfCapacityData.lines
def half0441 : Input :=
  mkInput 147 0 .bound
    (16343604115562811962496247355353118201186827 / 83333332916666667000000000000000000000000000)
    half0441Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0442Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0442Rows : Rows :=
  SourceModel.build half0442Geometry HalfCapacityData.lines
def half0442 : Input :=
  mkInput 147 1 .bound
    (235934763252454703843569031524600875441906142250749438389919 / 1362134714787656503473989363203822646484375000000000000000000)
    half0442Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0443Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0443Rows : Rows :=
  SourceModel.build half0443Geometry HalfCapacityData.lines
def half0443 : Input :=
  mkInput 147 2 .bound
    (19894274188464994346959412389476548568298293370379838359326906542669303 / 116235495313173534644140360770718255519821402500000000000000000000000000)
    half0443Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0444Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0444Rows : Rows :=
  SourceModel.build half0444Geometry HalfCapacityData.lines
def half0444 : Input :=
  mkInput 148 0 .bound
    (37907644568208538744508316827166533129912217 / 199999998400000003000000000000000000000000000)
    half0444Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0445Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0445Rows : Rows :=
  SourceModel.build half0445Geometry HalfCapacityData.lines
def half0445 : Input :=
  mkInput 148 1 .bound
    (6506033196757841661572734501947360307532353244732937163438101797 / 35601614869289225185129631532475510159500000000000000000000000000)
    half0445Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0446Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0446Rows : Rows :=
  SourceModel.build half0446Geometry HalfCapacityData.lines
def half0446 : Input :=
  mkInput 148 2 .bound
    (6506033196757841661572734501947360307532353244732937163438101797 / 35601614869289225185129631532475510159500000000000000000000000000)
    half0446Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0447Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0447Rows : Rows :=
  SourceModel.build half0447Geometry HalfCapacityData.lines
def half0447 : Input :=
  mkInput 149 0 .bound
    (49171686239067577870718978430129238971995723464975273 / 250000000749999998999999997000000000000000000000000000)
    half0447Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0448Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0448Rows : Rows :=
  SourceModel.build half0448Geometry HalfCapacityData.lines
def half0448 : Input :=
  mkInput 149 1 .bound
    (121947754417007602220458361947095661428751867402580043801327524064381253 / 697412982340235859278822716960470051868928415000000000000000000000000000)
    half0448Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0449Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0449Rows : Rows :=
  SourceModel.build half0449Geometry HalfCapacityData.lines
def half0449 : Input :=
  mkInput 149 2 .bound
    (40680164992380530283798359107741696945055646452538824258608123115539067 / 232470990626347069288280721541436511039642805000000000000000000000000000)
    half0449Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0450Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0450Rows : Rows :=
  SourceModel.build half0450Geometry HalfCapacityData.lines
def half0450 : Input :=
  mkInput 150 0 .bound
    (3220020394613890615604457917786919559753765847211409 / 16666666500000000483333333000000000000000000000000000)
    half0450Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0451Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0451Rows : Rows :=
  SourceModel.build half0451Geometry HalfCapacityData.lines
def half0451 : Input :=
  mkInput 150 1 .bound
    (9566117519570321849611855477911642898946111918802845300322076240235207 / 55793037750323296517601296888195636757928561000000000000000000000000000)
    half0451Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0452Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0452Rows : Rows :=
  SourceModel.build half0452Geometry HalfCapacityData.lines
def half0452 : Input :=
  mkInput 150 2 .bound
    (14888126359026563876952952948776150561168063851632701644075427326309871 / 87176622705352860314736335017257418827366051875000000000000000000000000)
    half0452Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0453Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0453Rows : Rows :=
  SourceModel.build half0453Geometry HalfCapacityData.lines
def half0453 : Input :=
  mkInput 151 0 .bound
    (343422981503892246679191170001422686351535608119436204635644927637355299781486669107 /
      1659473973895040048586231631197564778639197944765910160791580000000000000000000000000)
    half0453Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0454Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0454Rows : Rows :=
  SourceModel.build half0454Geometry HalfCapacityData.lines
def half0454 : Input :=
  mkInput 151 1 .bound
    (16957013328974559107184513134176264185819122760703547053900221090552717002021 /
      108144317997775230133611412341268707388012201266280500000000000000000000000000)
    half0454Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0455Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0455Rows : Rows :=
  SourceModel.build half0455Geometry HalfCapacityData.lines
def half0455 : Input :=
  mkInput 151 2 .bound
    (16957013328974559107184513134176264185819122760703547053900221090552717002021 /
      108144317997775230133611412341268707388012201266280500000000000000000000000000)
    half0455Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0440, half0440Geometry⟩,
  ⟨half0441, half0441Geometry⟩,
  ⟨half0442, half0442Geometry⟩,
  ⟨half0443, half0443Geometry⟩,
  ⟨half0444, half0444Geometry⟩,
  ⟨half0445, half0445Geometry⟩,
  ⟨half0446, half0446Geometry⟩,
  ⟨half0447, half0447Geometry⟩,
  ⟨half0448, half0448Geometry⟩,
  ⟨half0449, half0449Geometry⟩,
  ⟨half0450, half0450Geometry⟩,
  ⟨half0451, half0451Geometry⟩,
  ⟨half0452, half0452Geometry⟩,
  ⟨half0453, half0453Geometry⟩,
  ⟨half0454, half0454Geometry⟩,
  ⟨half0455, half0455Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0440_accepted : GramData.Row.Accepts ⟨half0440, half0440Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0440_check : half0440.check = true := half0440_accepted.1
theorem half0440_source_check : SourceModel.check half0440Geometry HalfCapacityData.lines half0440Rows = true := half0440_accepted.2.1
theorem half0440_box_check : SourceModel.checkBox half0440Geometry half0440 = true := half0440_accepted.2.2.1
theorem half0440_geometry_check : SourceModel.checkGeometry half0440Geometry = true := half0440_accepted.2.2.2.1
theorem half0440_role_check : RoleBinding.checkInput PartitionData.boxes half0440 = true := half0440_accepted.2.2.2.2
theorem half0440_source_rows : half0440Rows = SourceModel.build half0440Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0440_source_check

private theorem half0441_accepted : GramData.Row.Accepts ⟨half0441, half0441Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0441_check : half0441.check = true := half0441_accepted.1
theorem half0441_source_check : SourceModel.check half0441Geometry HalfCapacityData.lines half0441Rows = true := half0441_accepted.2.1
theorem half0441_box_check : SourceModel.checkBox half0441Geometry half0441 = true := half0441_accepted.2.2.1
theorem half0441_geometry_check : SourceModel.checkGeometry half0441Geometry = true := half0441_accepted.2.2.2.1
theorem half0441_role_check : RoleBinding.checkInput PartitionData.boxes half0441 = true := half0441_accepted.2.2.2.2
theorem half0441_source_rows : half0441Rows = SourceModel.build half0441Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0441_source_check

private theorem half0442_accepted : GramData.Row.Accepts ⟨half0442, half0442Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0442_check : half0442.check = true := half0442_accepted.1
theorem half0442_source_check : SourceModel.check half0442Geometry HalfCapacityData.lines half0442Rows = true := half0442_accepted.2.1
theorem half0442_box_check : SourceModel.checkBox half0442Geometry half0442 = true := half0442_accepted.2.2.1
theorem half0442_geometry_check : SourceModel.checkGeometry half0442Geometry = true := half0442_accepted.2.2.2.1
theorem half0442_role_check : RoleBinding.checkInput PartitionData.boxes half0442 = true := half0442_accepted.2.2.2.2
theorem half0442_source_rows : half0442Rows = SourceModel.build half0442Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0442_source_check

private theorem half0443_accepted : GramData.Row.Accepts ⟨half0443, half0443Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0443_check : half0443.check = true := half0443_accepted.1
theorem half0443_source_check : SourceModel.check half0443Geometry HalfCapacityData.lines half0443Rows = true := half0443_accepted.2.1
theorem half0443_box_check : SourceModel.checkBox half0443Geometry half0443 = true := half0443_accepted.2.2.1
theorem half0443_geometry_check : SourceModel.checkGeometry half0443Geometry = true := half0443_accepted.2.2.2.1
theorem half0443_role_check : RoleBinding.checkInput PartitionData.boxes half0443 = true := half0443_accepted.2.2.2.2
theorem half0443_source_rows : half0443Rows = SourceModel.build half0443Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0443_source_check

private theorem half0444_accepted : GramData.Row.Accepts ⟨half0444, half0444Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0444_check : half0444.check = true := half0444_accepted.1
theorem half0444_source_check : SourceModel.check half0444Geometry HalfCapacityData.lines half0444Rows = true := half0444_accepted.2.1
theorem half0444_box_check : SourceModel.checkBox half0444Geometry half0444 = true := half0444_accepted.2.2.1
theorem half0444_geometry_check : SourceModel.checkGeometry half0444Geometry = true := half0444_accepted.2.2.2.1
theorem half0444_role_check : RoleBinding.checkInput PartitionData.boxes half0444 = true := half0444_accepted.2.2.2.2
theorem half0444_source_rows : half0444Rows = SourceModel.build half0444Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0444_source_check

private theorem half0445_accepted : GramData.Row.Accepts ⟨half0445, half0445Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0445_check : half0445.check = true := half0445_accepted.1
theorem half0445_source_check : SourceModel.check half0445Geometry HalfCapacityData.lines half0445Rows = true := half0445_accepted.2.1
theorem half0445_box_check : SourceModel.checkBox half0445Geometry half0445 = true := half0445_accepted.2.2.1
theorem half0445_geometry_check : SourceModel.checkGeometry half0445Geometry = true := half0445_accepted.2.2.2.1
theorem half0445_role_check : RoleBinding.checkInput PartitionData.boxes half0445 = true := half0445_accepted.2.2.2.2
theorem half0445_source_rows : half0445Rows = SourceModel.build half0445Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0445_source_check

private theorem half0446_accepted : GramData.Row.Accepts ⟨half0446, half0446Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0446_check : half0446.check = true := half0446_accepted.1
theorem half0446_source_check : SourceModel.check half0446Geometry HalfCapacityData.lines half0446Rows = true := half0446_accepted.2.1
theorem half0446_box_check : SourceModel.checkBox half0446Geometry half0446 = true := half0446_accepted.2.2.1
theorem half0446_geometry_check : SourceModel.checkGeometry half0446Geometry = true := half0446_accepted.2.2.2.1
theorem half0446_role_check : RoleBinding.checkInput PartitionData.boxes half0446 = true := half0446_accepted.2.2.2.2
theorem half0446_source_rows : half0446Rows = SourceModel.build half0446Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0446_source_check

private theorem half0447_accepted : GramData.Row.Accepts ⟨half0447, half0447Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0447_check : half0447.check = true := half0447_accepted.1
theorem half0447_source_check : SourceModel.check half0447Geometry HalfCapacityData.lines half0447Rows = true := half0447_accepted.2.1
theorem half0447_box_check : SourceModel.checkBox half0447Geometry half0447 = true := half0447_accepted.2.2.1
theorem half0447_geometry_check : SourceModel.checkGeometry half0447Geometry = true := half0447_accepted.2.2.2.1
theorem half0447_role_check : RoleBinding.checkInput PartitionData.boxes half0447 = true := half0447_accepted.2.2.2.2
theorem half0447_source_rows : half0447Rows = SourceModel.build half0447Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0447_source_check

private theorem half0448_accepted : GramData.Row.Accepts ⟨half0448, half0448Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0448_check : half0448.check = true := half0448_accepted.1
theorem half0448_source_check : SourceModel.check half0448Geometry HalfCapacityData.lines half0448Rows = true := half0448_accepted.2.1
theorem half0448_box_check : SourceModel.checkBox half0448Geometry half0448 = true := half0448_accepted.2.2.1
theorem half0448_geometry_check : SourceModel.checkGeometry half0448Geometry = true := half0448_accepted.2.2.2.1
theorem half0448_role_check : RoleBinding.checkInput PartitionData.boxes half0448 = true := half0448_accepted.2.2.2.2
theorem half0448_source_rows : half0448Rows = SourceModel.build half0448Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0448_source_check

private theorem half0449_accepted : GramData.Row.Accepts ⟨half0449, half0449Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0449_check : half0449.check = true := half0449_accepted.1
theorem half0449_source_check : SourceModel.check half0449Geometry HalfCapacityData.lines half0449Rows = true := half0449_accepted.2.1
theorem half0449_box_check : SourceModel.checkBox half0449Geometry half0449 = true := half0449_accepted.2.2.1
theorem half0449_geometry_check : SourceModel.checkGeometry half0449Geometry = true := half0449_accepted.2.2.2.1
theorem half0449_role_check : RoleBinding.checkInput PartitionData.boxes half0449 = true := half0449_accepted.2.2.2.2
theorem half0449_source_rows : half0449Rows = SourceModel.build half0449Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0449_source_check

private theorem half0450_accepted : GramData.Row.Accepts ⟨half0450, half0450Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0450_check : half0450.check = true := half0450_accepted.1
theorem half0450_source_check : SourceModel.check half0450Geometry HalfCapacityData.lines half0450Rows = true := half0450_accepted.2.1
theorem half0450_box_check : SourceModel.checkBox half0450Geometry half0450 = true := half0450_accepted.2.2.1
theorem half0450_geometry_check : SourceModel.checkGeometry half0450Geometry = true := half0450_accepted.2.2.2.1
theorem half0450_role_check : RoleBinding.checkInput PartitionData.boxes half0450 = true := half0450_accepted.2.2.2.2
theorem half0450_source_rows : half0450Rows = SourceModel.build half0450Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0450_source_check

private theorem half0451_accepted : GramData.Row.Accepts ⟨half0451, half0451Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0451_check : half0451.check = true := half0451_accepted.1
theorem half0451_source_check : SourceModel.check half0451Geometry HalfCapacityData.lines half0451Rows = true := half0451_accepted.2.1
theorem half0451_box_check : SourceModel.checkBox half0451Geometry half0451 = true := half0451_accepted.2.2.1
theorem half0451_geometry_check : SourceModel.checkGeometry half0451Geometry = true := half0451_accepted.2.2.2.1
theorem half0451_role_check : RoleBinding.checkInput PartitionData.boxes half0451 = true := half0451_accepted.2.2.2.2
theorem half0451_source_rows : half0451Rows = SourceModel.build half0451Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0451_source_check

private theorem half0452_accepted : GramData.Row.Accepts ⟨half0452, half0452Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0452_check : half0452.check = true := half0452_accepted.1
theorem half0452_source_check : SourceModel.check half0452Geometry HalfCapacityData.lines half0452Rows = true := half0452_accepted.2.1
theorem half0452_box_check : SourceModel.checkBox half0452Geometry half0452 = true := half0452_accepted.2.2.1
theorem half0452_geometry_check : SourceModel.checkGeometry half0452Geometry = true := half0452_accepted.2.2.2.1
theorem half0452_role_check : RoleBinding.checkInput PartitionData.boxes half0452 = true := half0452_accepted.2.2.2.2
theorem half0452_source_rows : half0452Rows = SourceModel.build half0452Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0452_source_check

private theorem half0453_accepted : GramData.Row.Accepts ⟨half0453, half0453Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0453_check : half0453.check = true := half0453_accepted.1
theorem half0453_source_check : SourceModel.check half0453Geometry HalfCapacityData.lines half0453Rows = true := half0453_accepted.2.1
theorem half0453_box_check : SourceModel.checkBox half0453Geometry half0453 = true := half0453_accepted.2.2.1
theorem half0453_geometry_check : SourceModel.checkGeometry half0453Geometry = true := half0453_accepted.2.2.2.1
theorem half0453_role_check : RoleBinding.checkInput PartitionData.boxes half0453 = true := half0453_accepted.2.2.2.2
theorem half0453_source_rows : half0453Rows = SourceModel.build half0453Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0453_source_check

private theorem half0454_accepted : GramData.Row.Accepts ⟨half0454, half0454Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0454_check : half0454.check = true := half0454_accepted.1
theorem half0454_source_check : SourceModel.check half0454Geometry HalfCapacityData.lines half0454Rows = true := half0454_accepted.2.1
theorem half0454_box_check : SourceModel.checkBox half0454Geometry half0454 = true := half0454_accepted.2.2.1
theorem half0454_geometry_check : SourceModel.checkGeometry half0454Geometry = true := half0454_accepted.2.2.2.1
theorem half0454_role_check : RoleBinding.checkInput PartitionData.boxes half0454 = true := half0454_accepted.2.2.2.2
theorem half0454_source_rows : half0454Rows = SourceModel.build half0454Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0454_source_check

private theorem half0455_accepted : GramData.Row.Accepts ⟨half0455, half0455Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0455_check : half0455.check = true := half0455_accepted.1
theorem half0455_source_check : SourceModel.check half0455Geometry HalfCapacityData.lines half0455Rows = true := half0455_accepted.2.1
theorem half0455_box_check : SourceModel.checkBox half0455Geometry half0455 = true := half0455_accepted.2.2.1
theorem half0455_geometry_check : SourceModel.checkGeometry half0455Geometry = true := half0455_accepted.2.2.2.1
theorem half0455_role_check : RoleBinding.checkInput PartitionData.boxes half0455 = true := half0455_accepted.2.2.2.2
theorem half0455_source_rows : half0455Rows = SourceModel.build half0455Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0455_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0440_check, half0441_check, half0442_check, half0443_check, half0444_check, half0445_check, half0446_check, half0447_check, half0448_check,
    half0449_check, half0450_check, half0451_check, half0452_check, half0453_check, half0454_check, half0455_check]

end DiskCovering.N19.Hexagon.GramData.Block026
