module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block013
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6864, String.intercalate " " [
  "g 97 b4 1df 18g 1h 2s 7v 8w 57 4g 31 5k 1g 2 orwmw5 gjdgxs 1 1 5yc1s 4 ds8p 1njchs 2 bgk9nh @9,4 1 koun @9,1 6 @f,3 7owf5 89oqgw 1 cobc5 44ud8g 1 \
apny1 @i,2 sama1 0 1 6evgb @9,2 pnha7 @9,1 7 1smi3 22f6m8 4 mmsnh @9,2 2ih6g7 @9,1 4 @10,3 1 0 @3,6 5 1 gjdgxo 1 7 0 1 5ighn1 5ighn8 1 2 44ud8f 1 1 \
89oqgu 1 @f,3 @o,5 15 1 gjdgxp @9,4 3 0 1 8 0 1 cijlpq 0 1 40tv71 0 1 b 0 1 4 0 1 2 @1l,7 @3,6 w @1c,4 @1i,3 2r88tm 1 1fgi5x 0 1 7ymfxh @c,2 @1x,4 @23,2 \
@20,b tmruw3 @32,1 -bvtrd 3b2ozk 4vjx33 @4,1 1tt3xr 0 i9gy5 @3y,1 wr5n ilsnk -1e8zx @8,1 o 9 @c,1 1sam2zy i -1gcz81r8f 27djph9j4 r 5tz5o2s9b7iz \
ernqjacvl728 19 bvw6ly4u9g0l8voucnzefzjc10rfjcc9 15hgoywlsam1j4fwzg1u5t4czlwa5nvy74 j b4fpdit69hjpy9 2zlgm91ofs9iv4 s 1zit67ly343t6o7u1 mirbpkjt1hhmjv6g \
1a -nik56qocfgp34y3emmzige6uav082j304jr3t3 1k8f3hoadbajz0yay3mk2j952yyikd74bhv1gj4 t c0j4ij45wowlv7k9akggwjhz 3hy8aifkibf96fcfuv131m9pc 12 \
-1vdyz2rs9wkjgc1vtsu0w 71ux2zvatohfqmx9244mr 1b ivkdepz5u3w3vfvvydxn0k8vds76ov4ai51nppbavlu8c 1mytl0wm6jgcw3i1ie2tobjqn5u025oso63p54eene51nv 1k \
-2ljgysswvjdmov5mzsdts @6,1 13 -42gy23slt5ds73brgunha9rru1tl1pf3idfy8 5kpogwsq5m4cnst2laryafxju01c6h1bdvmwr 1c \
3w79f3u07qyymoyn1qq99loyxsfrayoasoxsh7ddvzpnn9eb428zk2xkhs 5kguf8btk3smksliayk85dnw5gyzwiuse7rpbmfxoe7uj7ax26ag25khoz 1l \
rn0jfpw2r0do3vdvckuz4g1cknobm02fozcw @6,1 23 -1fiuj4i5144nilzd1s0z0tmztgncvansre8zk 1uwk5mxkpvdg7xlov3lbfhb6m00g25ofsmjmx 1d \
6wvhk6zuhjnqd8lzi8n7h6m8mtz48ixqbfgdqetzkevsr02vlt8r9oppjyphr06k9qr pk20kxfzxofodo4agkumnhiuwt2p7y46chdkm6sgnoxbs89h4fjdu1bvfoet5s0mk28 1m \
-qowl39uiif4efxqs3lb4h8eyqyjqt3cw3u0fkdfk 3xglslb467axp1z0p2a9uotqcuq4jelplafhd0l4n 24 -abewff4t0a0dajmq7oisn5pmzmuoumq303v8xgetc \
ri88k55t7f4jvdt4vfzwyts4hz2vru7z510dj43wh 1n 1kxaz3x9iq1thilwkvkgyb518sm8ktk6plwor17phczjxxbaba7qpd6cvk1r0ck361oj3dupes0bjzn0u2t9af6n9n7jbkw22g3k \
46cxtq1g443vbybysukqxzbwst5b51vlmtx7kbgv7b2ocavipmzea8aoe9bgw3xwead3jmfwg40z8rva8rwsddlcto7zg4xu1wfn 1w \
-2voqgm835fkt4g0p0u5wia57uqdjdfyb7pcuz0tqtzcj83aqe6l6jvygp5patxmuq6rwsnwerw2r0prc4zh40qy3aebkk9csbh8g 0 25 \
-4eo4b4j6isse37k32258ige3puhw8uh2ndnu748pnh51s3wufgny54zln3gj2hmd919mp3itaq44df7muwjbxu2l0ynj68we8 0 1x \
-1jujy2pcm1o1z2cghg7smctk22mgzkkpy8a22l9sjr8zrp5ay1fko4uj92d6pbop4915ydub7qwiw04ivj1kuqi35z67xj9ychj7t63lmwt0 \
1t53dkrb24vlfkqctoho9pvo58t1dddpw5oohy0io2wwsd4tbwr4o8kvo8hjcb3dbk1dzg35xnruonhk3vwd8ge5ffyt9bm954wg4k3cqbdd 26 \
1mxnq2bepm4c40gcf14vh3uj93nto6pazsvfncbtvdiwn5knz5gqlp6dyquobsn1r15eaoilpadncskwfrxx2wsfwn9ef5whi9rfhztjpc00 0 27 \
-qddjgxoaj63ofwaqsmqvuk1a8eu22nqh4rox247dp52o5gtiml2wse3i8szuocj94vhe1fmlt3t2eveihhg0asfnzz1y6ovs3av0zuqg7xs1im62v4 \
19gr5bzb9xd3f3z1hb0qef4i5mpaqmh898nxm769w56eygai5nwrro5i6jymx60at5usa05d9wpqs9mzp2x7m8qw0c3thp89hxzbui7dlwin4c77ejh w5b1hz @23,1 hfi10ggzodn btbsffhi2k1s \
@18,1 uif6yjyonmatshj6x2rcw @y,1 vi4e4zkro4uqnryrs7f2bhvtmhcing2th9a0w @r,1 8n72x3mn89rckrm2p77wn1pvsxp097xgu984m1ayc0 @q,1 \
1olr31qwp6u3h1pgy0ix6noou743dxfow6s1ywa8fr7t0nbbslyoetx1k3288lb3xa4p1wcat8u3v1oljmmprp02bna5fevh3nksg @j,1 \
vqcz6juavkryu7suo2t0lnsa392zaw43z7wsngv4ovbiwt3ckvmdchgvkba7s91t7j9ryi10mbwt0iwi1rbvukp2e5qp9zbogk64nw37wmol79c @f,1 \
3fq8b5dqh3pjhza24j2crdqo8amyi0n6kw7so98ulskut9q0un9wpcpdljeeri7p6gxcke44w0uw48n0ic1d96lyzgyzhodqdqob4ug9nno0q2l6nkv1ocg \
76z7nr55c4elcxfw070kyvvj4o5z9p90ub8nfj6u8uym84mlf3l2clv1iwatl5nc1ql7p1p1wgzlx46d9pcu024b1x4rr4zmhhl253nxhrfk6svjpmj7nnmov \
h9rites293e9sq2w2uje0dxpu90owdqd4nu2qzn0xy6fyoapd41wubyhchfr5njrazfldj4rvsqy7zy5mlpmb4hrbxrkppmgyzhb6xkz4djg7czjn3s5bbpil7oqo 97 b4 0 1 -rc9l5 ntc74 \
-5e4tvt @o,1 -33a9x evu4g -2p2exx @4,1 7v 8w 0 1 -hnp32l @6,1 -1q0ruz @37,1 -5ghqx @7d,1 3k5u9 ilsnk 2cjd 3fgg 1vu09 1ivb4 0 1 1psp 270g qzd jr4 2602j \
ilsnk -gshigt @k,1 -gfsl1 ilsnk -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 \
9j8u5t4let5bupbh 7fr5vyvf299flwe8 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg 5jmy47 @7i,1 @8y,4 @96,2 97 b4 1h 2s @8,2 @c,2 31 5k 3q 1 3 @8n,2 1dgndbz @92,5 3 \
@6,1 3 aai0b @c,1 2 27kblb @8k,1 @c,3 6 1 @9t,5 tenjj @6,2 fr2d5 @u,2 an033 @6,2 hvllj @6,2 18jv89 @6,2 18judl 0 7 2cq3 1uz9k 4 366uhz @9,2 sj2rn @1z,1 \
@9e,c 1 1 gjdgxx 3 @9,6 2 @8h,5 8 0 1 6 5ighnb 1 1m @l,1 1 bxkypn 0 1 1j9i06 @9,2 r 0 1 t @c,2 1 13owbv 1 2 3b2ozl 1 7 @9,3 @6,2 4 @6,3 @o,2 @1f,7 @c,2 2 \
@1l,5 @9z,e @3,19 3 1 gjdgxw @9,5 89oqgy 1 1 44ud8h 1 9 @c,2 d @9,2 49 @6,2 89oqbh @6,2 o @f,2 t @9,2 f 0 1 9 0 1 3 @f,2 5 @13,3 @i,2 3 @6,2 3 @19,6 \
@1u,9 @1r,6 @3,1g 5 1 89oqgv 1 6 0 1 fgd1jf gjdgxq 1 130fbv 0 @6i,4 b 0 1 3 @i,2 2 @6,3 @i,2 @r,3 @16,a @f,3 @2c,14 i1lgdn @9q,1 -2c3tvv @9v,1 ti4wd \
@g4,1 ub78p @ab,1 xxlt 9awbs 134tv3 @8,1 -8hy1d 0 q 9 ti4wd u512em i -3v9kkulxb 561pp2mww r 1webe3du88x 9qh5sb62v3w 10 -2973oj ym50knpm6lts 19 \
s1mywcvcxsi27ysshc7ge1bqd5k52g9 4v0v7ozqgpsdpewyq2pn4eqvo6qcjm6ig j 4wslgjji3cs4dv 1lwasv8kehjydc s lf6a8ia676snhu7v 4ui912ujat09h69c 11 -32ya9hu96n \
1ij7bl51j4kbym7f 1a -8aezqq9p1flbbdm6jlokah3legu9wvpsh8apz i5lmwru4efz35ztzk9g5b42wk28t5sv4hydr8 t 8gjuqxbqjo9a8828hoff364p 167c9uqjk93mchdq5ubi4qfkj 12 \
-cdpc0sk8oh337q19zsx0zhnfp ir9gdnsp01lxjq3mlh423qx4g 1b 5jldmjku92dksguk7hqeqi3v0jmtx1v0ylns6gntizjfqo ajdcl07rf0vh2r19wegeapazpslolia7r4hru5hst872v7 1k \
-8or3isseg3kpyxef02ayo p7cftrn8z0zivx543a7pb 13 -zyjplansvlot9696pw1l6jibrmvj94mx82jfd 2reqg3ighq2y0hrg51hpem15no8x8rozy79kwg 1c \
x98m6t1qzcz1ac70z21imajk5rpz8flads4lfnk4b49tyvmgs46lqsfxmo 1jukrqbuxfd3ityg15mkrrcw1fa5v4i0sv7jet4hl7yqa5uk4q8d4ljhoip 1l \
iw6x08fjd4mkxxzq9cyikng5bhe6g7yi1iww 67o5i7wj3vomj3yrbccu5vklq9k2sqb8vyck1 23 -4eq3rk68sf19vc0vbodetcxfnz5ss01pbn08w 0 1d \
fu7yredn7u8fj9inwnjdt7aw542owwde5fkjcik6zty9w2upls652878v4ta96e17nl9nnk 1w3ym8y5c0o1zjybny2b3wde45o1gf44u1bhbix90an1ijo78we7p3dzdxqnbpov65i21ysd 1m \
-4wdurb9vh1ebnlfg88cn8sgft2br6cqk751fo4kodoc1zh1mo kzdfso56is9823yloqne18v8qr5d77i086e5ofwjf28oa679d 24 \
-1u1a7j90c4mde4d87kze0cptqeoo2tlppzp0wtrcysui5yh9r4 7krupcpvcs7bwrfhtxmg2g7a5nsxrlpi2yb41tqr0ft4ro8mdp 1n \
fjvz4ex0giu9rn8mmqzwtacmnh4sgkg5mujfbvrbtvos9etvtctwcawogo1jwenxmz48cedgoww278716o6ksl3v81iy6tceclkblo8q7eo \
1g9sgc029rowq3baonu1gld1ba5doync1jcvbcw30z7lfopd2psdk5qv5s6addwtk7n9abqhwb9y74jyqdiae94acwyuohcolfzkzgck6pg7 1w \
-whf5khq88x7w925rwpgro9bg9i1sa8qgwakh5klhu4yjxp8gvhiqk8dkabo5cg9vllic5f4k0yy6qnqj50eu20f4yt99igpzhjhtm8v7a4g 0 25 \
-1bcj4ni6cxnr07e6r0p1h7n9vqov335n5mygwj4arsia5p9y463aj5fonqqtvfl7dvnb23jonzt17dvnyjgil85le2o5cm9aw2yacg9hc 0 1x \
-3vev7w9d4ur9nes4boccxr84z9ojwe34v3dqjw5yjv4sy2cjq91s3r6jsu51v7q7g02n5urcvy3e4x0dquv9j9kievaz1ylo6nvl3hrkepij5whq589 \
46wc1dgz4dfiwnd6kehkvnh1bb2apj67et2pvcsk79d3z02fhzfb4xr2eqvbm5861kdarfedmn0mpz0qdzncu5ae1stp7hzkay1f8bui0an9zwftjrv 26 \
436t777bdddfh4o8u9hu2vtb80rzwluh9rna5htr55dnbi4zrxpn5wak18i5ragwhcbdu8dfmm3b4blnuttp3bsm8ns36bjjpuuvcx5c3mvnzn1xwmo 0 27 \
-1b20bv7dquzkq505qg2c6q0jyr312p1ln5vu0hrx2hrdmago7nzzv0ue291yb7408fbz3or8oium666jkua2iujwy2nvpo67yzyphp0bbq4jpo0dput2qimgm8 \
22cny3939se4t7vq4rj1qqwxxfro30kgqozrfz2we5twq7zrb2uyx50ujod90y0uawx9x8g7yo7mcg917r0nq990dujtsk19oi3jup83b54qxrmozb8ftj9rc7 f2ij7b @2h,1 1awa6tmf33f3 \
rowt9broy328 @18,1 4k6kxswmvwc4vp020e8iyo @11,1 1dhd4138k65bny5jgblxqyafmzhfgzwd7xckjk @r,1 1kwsdax578afej0rwyqbt273ighc6j9dhoqntg1aydvracjz3ls @q,1 \
f0wb079654741sbxv8kwk4bx8vlrskze63atrq1s69m487xzbsmxzd1va2r4mafxppk095kcsfqmcirwcgdqrx5ufft90zju0ce8k8r1g9a8 @j,1 \
27fe4c5f2t1z94v73t9sr3g5ke1vlgtabyu7j2ga3mjfhawrwt544onvdlztphvhmynld67rrnbs1mzvuwm2uynjdecj9ttdw7a7l2q9vs96796xl754utc \
671zu9r9td6efnn6eal588qtsbb091pe82zabx8p6hhq6nz9x8kwrf2jn13r2u2iwqrtrpcnw0mv1cr3n91z6rr15jnhdo3t1iank3o9xfe8taw2xxpbglta0l \
fx85xxnl4fytzorpwm5q034kb5u212zho9v3w4cclmbrb0zi9hikll6qzdia6jcdacia41ujaxw3hn27mpbt74s465xpgm0gqz26nbhaz775oe8pnvzpjvl1hndyps \
6nvrrw21yhtmqii301jydkukr3aymwwdyq6prdjtione1cojtcgppq146v68aehs9qfldige0iyzgfy0kj3fazie58bt264v1kvg8773dseapxp2zkfzd8v2dweccjjuj \
fow1p89m9z1pgcm7650mb00y5sg9wxhuwekkkk7niw0tunnok2boqi168h2w2k5dx58qdgn0zzllwy6hd5vjj79u8161cuhzm72jrr82xbnhh4z137e2ab4mmgu2v4vaj083k @em,2 0 1 -wbptl \
117lb4 -42wc7t @2z,1 53p73 @fw,1 -21g63x @4,1 57 4g 0 1 -tkhwl @c,1 -2kbfjp @8,1 6ykpn @4,1 1t3z1r @3j,1 @g6,2 @ga,2 0 1 @g6,2 @ga,2 @g8,e \
wnd0q7jq3g2p1ol5 tr0njvho911qflkw @g8,4 @fy,4 97 b4 5v 5k 2j 0 @8,2 @1u,2 1b 2s 38 0 1 @fw,2 d314m9 @ez,2 2t 0 2 1 0 2 10am5 ilsnk 2 2dnshb @g2,4 7 1 0 4 \
880nj @9,2 8bywr @p1,2 2kjh1 @g2,2 d42hv @9,2 1qpt5 @2s,1 1 hf619 @6,1 b g7std @3o,1 1 benp 2bq2y 1 @gz,2 3 @pj,d gjdgxr @9,4 @g2,6 1 1u5hvr 1 v @f,2 \
35pdue 0 1 ddo2zp @c,3 g3a6r 1 e @c,2 7 0 1 5 @c,3 5ighn9 @10,5 @f,2 @fh,z f 1 gjdgxt a @i,c @b8,4 @2l,5 6 0 1 a @c,3 2d1x9z 1 1i @x,1 1 hx 0 1 gjdg6f 0 \
1 3f @f,3 19sq85 1 k @f,2 c 0 @jh,5 @13,5 @3,3 3 @1i,5 @in,z 7 @59,6 @5c,9 @4u,4 @4r,2 1a @l,2 f82357 0 1 1bbdn5 @l,3 m1tyl 1 k @c,2 a @9,3 @l,2 4 @16,3 \
@5i,b @l2,12 21ief9 @8h,1 -27dg2t @8d,1 -rz0h7 @8x,1 6a8nh @pm,1 fs5g3 @6,1 5l8p9 @6,1 -13d9d @98,1 k 9 @c,1 cgn072 i -rnhmuadv urr0xf5s r 3batccgyd65 \
ghknbwp44cg j 2zf496q4v 2enpypjuyo s -2686zkkzxfhr 25e3ogg0cvfgg t 4z7wd38xvh106y0ps35vl 9p2g3tod47z19q0u7qhqg 12 -2lswu6uj6eke0z5s0 q22w159lz4u9drl4d 1k \
-5i3p9ah0f2obaneo0 0 13 -48azteo2b7zn9puxfdmvgs20o9fc622o0 28znkanaju6hkbrj2v1yvhiw4hdkijjo2h 1l niycot9ld0xhr443aozhoec05sy2t9mo0 0 23 \
-tyqsi9af7iwqv558s92cedwqqzukdel8g 0 1d -ihymoeex9m6l67dm4c233jeuy6de5aze67ja5z 238sz618xf5iv7v8kvzz1oonr95ap2n2cbez3z4 1m \
-667xnrrzgd1i5ywsftzvepdal3rxfqbggtk00 2cnelkaejljpq4cn5hzyxe9qq5sgj7gy4uuchz 24 -2vqj78ngt76rpmjl4ekdez60r76zukcsc11c0 0 1n \
-90ug6d654d9s8iqug9z4hpskz9u2xgcs6hpb8v7k00 dj04kep97qtgxgb4c82urnhn3d0nzl1v7oioq4pntp7 1w -reonqnc99gtqm0jztvnoll9nyjwabpmltsbt5z1i84g \
1vn0mu1ia2q3cn9jlp4e9u9g7gt3bxx9c2elfmnkb4hz 25 -rusaq2p9n2ehwdbgntcn9ksn5ir62dur0zioumzjcxs 0 1x -xgkkcs9maxun1n6889dh5f6nh9127130o7v1z8p2t8v5o2qmnv34i \
116ojbeskcy3o1vd2jnblusror51p443o0sfieb6nxf9uewrhx1lht 26 11annretq28yc6v2j6uzcm737ercm9w21wzqpas59k7svtb5h1c000 0 27 \
-g699jjtzwykbo8i5j7jkinkbdqah7rzpulhxx590g8szjnhapp3akp2sjmps sxeiae85b3j2sh3qcldx31z545x1rqns1thr5ggbm1qwa1ntfi2cbd19y9yl 18v3mb @aq,1 z3hj9zl \
5q3o3mupxibk @18,1 2qapsgujpy3iob9lhc @14,1 mqj9yeks3zs5287f3z6l8qf9wi1qnoh9ts @u,1 15uv1m9i79nykrb9hs5t61rj7d3fedvayd3568g @q,1 \
6wvqi1kyw7gr883x6ceb97t2gs9zg1hg3pvfs0la00e8 @j,1 2us0vp37wgsr7gf0rer6zcsm142isqhwtsfbtx9873xxka0v5pq1s00 @f,1 \
22chrh32equ1qi2fai81cg82cyq7jfl33gzzfgzywealu2dt3u5y5h6530jonw4jk 7vvdw56dx98gkfmc44t00z8f1b2yuo79jrxtl15dba6brjr056hskn1cvgb05ho8ttj \
ibc9wso33iltmklfrods03orx9weqdawdywnnjenleghndxewnowenvy7mil9ezibqjvs00 @ug,4 -914lzj @2f,1 1muk8r 0 -77ux7 @q,1 1o6waj @6,1 @ug,4 -gr6gjx @2t,1 2kcd6b \
@8,1 -17d79 0 8x6dgf @6,1 @e6,2 ycp uv4 7t6bn @31,1 @e6,2 @eg,2 27vrrz @g,1 -3zrmrt @8,1 -1dwvdj @u,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 \
123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds s4bjaka6kfkzjmmz ifd08fb7h1bqaby8 pw5sillrohzracxp @7,1 p3sf6v @vm,3 @ue,4 5v 5k \
@13o,4 @a,2 31 5k 1f 2 cxeqm1 @de,2 @tv,3 1fud 3pyj4 2 awf3f7 @e2,8 91wh bwo3k 1 cadmv @e2,2 58rw1 @o,2 6nam3 @6,2 da5r1 @6,2 da5i5 0 7 2jxo9 @5l,1 4 \
2hzgtd @u,2 1913gl @c,1 @13l,g @11f,3 bmt8qv @6,2 18521m @11o,2 5 @126,6 @6,3 0 15 @x,7 @12l,5 2b @i,2 2r88t3 @6,2 b @o,3 @14l,d @3,3 w @14o,3 2 @c5,5 \
f78q7b 0 1 1c4qpp 0 @ch,4 @c8,6 @x,8 78kcl3 @3h,1 -1qk6tj @37,1 tvvy9 @3c,1 crbch 0 616dx @8,1 hcafr @8,1 -pt4n @4,1 o 9 3h3pr 1gnur2 i -rblwepy3 \
12tu20t34 r f6iw5em22ah 15m0tcoy5szk 19 hflkx0etlppwa5x6f9839adkz94fs0z9 1sxsqw909tai9thtlvgba4rha04gs4en7k j uidtx7m7g11t 85h7sfzu9uow s \
2tlq4m9vk9zgkfpfd uc23u4zeaoni0rnk 1a -5lle9p9jfa2d2iz7vh4bt73lg2vf8jqajyztr dmtptkr02a7mv82qx91jjt0u3gblisym2blog t ymzre1dznx81nhm8tncvlrj \
ftl9md9gw7a3shhhbix1i2ts 12 -k57pyz2c5q90w8xhzytc 2yarwe9g5k3bzbe6om4yd 1b 1kqgaqo3znacpi3yzjhrfcbm78kyct4m047gkxos3ciy39 \
4xs27elia6vk1l5nakvokrfet42u8su2cr09186yr8zh8k 1k -151814lx4z8x3ck2hxu68 @6,1 13 -tobwbx4ywyfcm40ybrnkrgcuemqedfnkh7gg \
1t3grebc853qu27blpmb6r7ebolvkp8uy7kiz 1c bwh11nwnbeikrtvkktmido9va16x8d2rhjymmmuvtm7o5e3s36m73ipbxc \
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
dtkt2z2qd9su9va7n8htqo81vaf8wfvhde4nlhsf3tqyievn90vsw11rsfgrrbjnouzflttz4dk4ap29zuo5ohil54p1wh0plaxny1e296krabzq4hij142854a9s @95,6 -2kcd6b 0 -76353 \
@n1,1 -ut4tz @13l,5 @95,2 -1muk8r @e,1 -18xjfv @4,1 3ee01 bwo3k @95,4 0 @13l,3 @95,2 h275b @3r,1 @95,4 @nd,8 owdo784krduw89vj ildwpx6jnn5l0qzk @nd,2 \
bed9vb @ab,3 @8v,2 5v 5k @13l,4 @8,2 @13l,4 24 1 @130,3 qm2kpn 0 @98,4 1b @9,1 2 shxs1 ntc74 @9,3 @13i,7 ko4q9 @6,2 wpae5 0 1 a1s2n 0 1 fcjwp @98,2 jeut1 \
0 1 jeuml 0 7 7yqgv 0 4 1cnoyr 0 1 2paein @1cw,d 6 @7w,7 @9e,2 7 @9,2 t 0 1 gjdgtv 0 1 5 1dm4et 1 d @l,3 @8w,2 @8t,4 @1bh,d @3,f q 1 gjdgxn @9,4 @8t,4 \
3b2ozj 1 i @c,2 5gn8sr 0 1 b2q82n 0 1 5 @c,2 9 @o,3 @6,2 3 @6,2 @j7,t m @az,6 8 0 1 gjdgw6 0 1 q 0 @lj,4 @az,e @3,9 l49c7j @5e,1 -4r6v 15v1h 16ei03 @7f,1 \
79b51 @k1,1 hh2yt @8,1 2i6z7 @4,1 -1kf1 2z60w q 9 @c,1 mgx16a i -5h5ib4st 8ja4cd8g r ohy5cxv173 1uw1jyw4pkw 10 -385569 15ag2jre0og74 19 \
2s6jzfo7isu0dnupgfpd8foov33rpz2f3 cvy2qh11qvgy6pr5kff3vbs9fwzx3q0lq8 j 3klp143yg7pv2z 12uu05kllxhfk0 s 4ml229h14vnd0bzv 11h6ltdhabgna4g0 11 -2v9fimm3ojrb \
eginqzz83b77clq80 1a -1vsxt81tick0hvf01bohekruocj0pycugcddahp 4igo657awsa60evhwp8b91w7y9wduylv6jgm4g0 t 9ipr260afrfmbcome9yfj7 2dwljfsgdjwfvpc3pfmumxm 12 \
-1xbf3f5qrl83l540ur8nvlobd 4lpnrtwk1960utnghe9qvkm3s 1b pevqm326rfdz5jc84gd89m1vps6wm80w5i586dgmtclv3d 1fpzmczlbhxv33nofhg3y8q4kiw3g7r8fyksgauoufoxuo2 1k \
-4ub2prwwu2rod33xisxs0 cdc12k84979hiwuhhijyp 13 -obd9tjtb96ihdy6zoy6045y5vg4xjzu13jkn 2o0cqrshlz44094qhqtoxv3ednh5d6lvd340a 1c \
79cfxtdqtg1k75gl5uy0cmvx3e7r7ljgxzexd4widjuu8dsvmttz2aeqkg bzikqj9xlolef600qnjb2b2iyx57sagnykgcbnwkh5ki3zelfcbyswel5h 1l \
jm9redl8kz5ykm83xh3zpiyc4l7y0s5hfy8 9lmvh6g5spm00wvg6a63dwqmyqwxpuzjb401 23 -75b7vq9o6fdzg5v8iyrfckzjpl50zodnmeww 0 1d \
egsp38ouoezzbj07a5bul3q0rccjnybry38m4klejaj9ktqnwvfc4jj6n079zmamng1q4 3mvckdea6qfw86nyj9mimahomwf0k6fkfzfbior0tkpansos0dzpl1uiy3dl475a85igir 1m \
-8hdfde8less0yeqe91kvu8cfdh30xa3zcbh5eloqljz5c3p8 11uq0fhwf12u52u7868jypnevva00cg2pic1w3tlvw59jyqcr 24 -8024xauj52sm7banfk70t2iq2yagu0wwvtsp0y84l08q64ww 0",
  "1n nprz4m3oscjc0ce0n82v3jxwqv10hhsapvd5awsivmzlrxbtfjtf9buoelwettyboc1kqimcacdl7nrr1143mh5wwpor24sb55mhzrg7b4 \
20g55m9txafrr73hfymx8nknbqi56vuxoxuj85e8ewxdmomlfkx4htqzwgkye3kleoq7h3erch7k2gh6p90a31rmleurrtdby9cdm6o33gh 1w \
-1bms0ciekamp2bdpdk9equhwdjdu7icmq3oqk029xetxv9wo2q12nb2b6hilbablrb4sbad5jdsae7ziwsv948lxgjxfwq9pww2ff9zfuo0 0 25 \
-4fsylgnfi4n27wltnd7hbm47dcej2pojqzw9rkeeyigh0ulq8ukt0ka5dkoc0g55aao1wy1fezupnb4934bxmaec9ssf2xvfjajl0cg \
49f4kda8b7a3ptuo8e1ye3bykm8rxmzv43ww8sd78afmie19dxpocc6chwzwldx0v3nqf0v97d5eyunos24ttr1buir1mwjrfdfmhc06k1 1x \
-2gmkk09h9b6nsbshrkymrqnrv29sxcq1gziwu5kl5eyrntx4ts3xwcl8716d6ggewh730q0vnr1mnbpgeabyoab96zmdov92jvu31intj7trd3rxs6l \
2rsdpzcoa7p0dh3zmf2bmvbw9x07vysl9vlzsjzpt9qrcwnriyre04mnhj3rt00crpz1cqfm8kwd1er0wkjm2tiqwrr6b8vmz5xgmmkxoee0jn1ilkz 26 \
2njyjnnxivri2aiwi4h1zd0vx6byv94zntcfk4lajr1p9iifj9r3zqwnn3il55hyfilagqftyfr6rffnjmn01vr3tws8bcmuaxuyckxgt5oczidjb4c 0 27 \
-8jrjoktd21ze53mzdkh8pujuazza2i4coc4g18urisjku0887z7ker5z3iaund0ga4guih7636anj26ll9qqfezisduxb268tvvl4w94dek5vxvag4u8t144d \
e7ka4rnr2unu1b0e2suv8cf3z0jf1ekzh8456n9ao30dsk4qrp9mk1y5n9mq7bku411uullusms1c9chenou94doshiytmb70sesot10gw1i7kn2pxhukdmzk b8gil5 @2h,1 sbqzgqfgqr \
ikwfjoxb3sw @18,1 2g5epdy6tus5g2pyuh9fk0 @11,1 2hj26mlumftu6l0wm6a8yyexg329kv3uf1zb4 @u,1 azqtvt74gynoog4lpwzr6c090jr2g2e8o7i8gypigebu3dzi8 @q,1 \
pnu0y05u84zul1edbv6yxbuws2gn8gtj3zjutiv73v7aryhxp9zlhty1bob967gvoxaqcs135l0igy7ylxyy0xr3qn3thwq62it66bsydc0 @j,1 \
1dow7kx2ywabz53qw5a819qdot8saul9wvqz84bum2ib0z14lyiu5ms7ufdr7mvmj89tlmkr9gjvv81hc8pprvwi5cn0xuybeebpj81m6zijgvnu5xbis5c \
fzibed47yphtagvxu5gq4vyzyw3uf2wlwvmntz5yi3dximnc45xbvk6xcoc2h8ixvj6l7fb357mjiaijkzng19fee1pu6blledyn9wnn101ozipyk66kvxcd \
16n8saxi3jped8sv73rd3ytjrjjlf7n2b1tajw6mi6aykigit704c8zqqeghdxsr9u5u7qzctb3tqq3gff2kahfmhcmfmwmqbkwwxkgeww6z19edi869gjz5r6og4 \
bjhwz5kg2nhwcdrepx6m2cqjk8p0o6ertqwqebfg3h5uv1ik1tkrfy5gdxzmcueb85s2jqxnem5z06wmxa79t2ox9ydvsbglessk8gipanlit3mdu39nqhxkdrbnujrr \
qznkg8dfnjtxili5ge0sqvdhvc9pnf5xi52ghoaldrzx4rra7ujshydxre1ycq57plbh9jpqs2yttxbprvvajkrh7n1b4p61vvngq87bdzx3gitgj5qr0vkfgpc7e2avmvi8 5v 5k 0 @yr,5 dg199 \
@33,1 -5t16x 0 @z3,4 @yr,4 3kitr ntc74 53534n @4,1 @bc,2 @yr,4 @bc,2 @bg,2 @be,e 4wxppnz6rfn61j86z 44r39rdgd958o5zwg @be,4 @b4,4 @bi,4 b p kx m8 57 4g 2j \
5k 2y @be,4 b2uhv @1en,4 2 7sb9x @z0,2 3 @1c,1 2 75tvzf @kp,7 2 @o,2 2 9oe1j 0 1 ug6in 0 1 27oix @be,2 2glzr @yl,2 ersgh @o,2 3oy57 @u,1 b 197kj 9awbs 1 \
146plp @kp,d @cn,5 @9,3 @10,2 @1gq,2 @7w,4 b @9,2 6m65t @9,2 86dncl @6,2 t @6,2 @188,4 @n4,3 @mg,2 @r,3 @x,3 @13,4 @19,6 @3,g i @1bh,2 c @i,d @1c8,2 \
@1ch,3 @1cn,4 @9,3 @6,2 @1dn,3 1b 0 1 gjdglx @i,2 2h @9,2 13 @6,2 h 0 1 5 @9,2 7 @9,2 @119,4 @1dn,5 @1dk,a @1dh,s 9 @y9,c @xc,3 @yf,6 d 0 1 cqmuot @o,2 \
3sqm4m 0 1 e @i,2 5 0 1 8 @c,2 @6,3 @o,3 @x,4 @13o,y 7zdslh @5t,1 -jo02l @61,1 -h9xp 15v1h 1i1xkb @6,1 7ccqr @6d,1 b15b 7fx28 -at5x @a3,1 k 9 -3eunls \
a7r939 i -oyy0fdv 35i6t040 r 3i0oddmkfyj 4i6qwr1f3eo j 24cy1cgv 17xop9xj4 s -1fqn2g5euyn2l 5t9k6vh8kn5kw t 1yhmauyrsmbvduqjmof7 42i9sx6tvyj4cve9cdts 12 \
-1dsdgsu84yxssg0 65gvkj5jmdpc9zp 1k -1fm2zk7036ho8hs 0 13 -2nv17lf9jgrgelu61kvzs3ffffzf0bvgg c9snw80ntaxswd58ablz4vhhzln3lvtep 1l \
3r99oh02b8ajhr3c8crk8tab6wwbn4we8 0 23 -4k3t0x1eqwwob6x8sis0pdtgrc942sykg 0 1d -3arhevqu0os5e9tatl38lyiu358s790d5wzng7 \
inecy9741sbh2wxnqk5ex1k2ub88bwzyjynmon 1m -18zu2b7rqrno9wa18m7cbw0rh1o9824k8n2u4g 0 24 -1bbxn8gkm974190q84wuh3g05s30fl6f5gy4n4 0 1n \
-61pz8e17dcbhvoiti1nr3tou0ozjtividbpnqyv4e8 8asgi3cmxbs5f7dw27bkjy24gvg7k37je6owibrmjst 1w -6diycv04uepoplf3obzd2o98is7rd32fxbbmii4ux79 \
glkx06p9unkauers4en53w48xqwf46f2sddt0nj93lm 25 -6g7uc6us5gb97h8qqhpn71c4r0wqrveamzs41tcyrd5 0 1x -1hhgc5bj1bkxv6w8stgwaci76e8eanwf55u1qd3yks6jleshhwzy8 \
1j5ez19kf2zefuvfq5ot1cirs12w220mx2j4g7ixmp8t1fk6y7g8t 26 4p7zd1d0ipwzfhvxwi3tt3sb8ox6ykjqg89coqp7hbx2s2v2t730g \
4lg8x3sp98y7bkmb6h2f41kbc38o661wr7ldcmksw3qf4aokumcqf 27 -1dl5x04kra4ynziatwu2uona4wtqjenl3ormkk1zf6l3fxe38112uyean4az \
2d2utwlgumfpsb301h5h4ahbmp3y5i0agv5weo39355ycrkuxbriw46xio3h 21jum9 @9w,1 8wahpv 1bikjfsoj50 @18,1 s16tvdh2qfvysjk @14,1 \
48orp1vouqvk461tsjz1kzlzykeeiw8dts @x,1 5myi25gocimt037acu5bnpoy2fc2j7sdjhr9gcg @q,1 4a7us2l92j42yew9jjhbr50yzwj7ebquakyhsilv7q4g @g,1 \
frimr511kae5xww55o9mx8g4klbcvs3gjx8dh333lt7hpmtnp8h88w @f,1 5ti4o4gzf0zdevk1brdory200inv9mt488hhqgw6vfrlirq09bd4tip8jdxsjlkw \
7q1lsqv4byeid0hic138upqko4xx05eyuieh0im2zz4etbvf43v08zac6uw1lpe7huh hye5ali53gqzfvvo05olitewhq399mhcg3frk2duhxyg2uzsi8hb9s5hajd2d8o5udf4w00 @og,4 -9a3usn \
@2n,1 10xqvb @o,1 -1yu8qj @2n,1 2kcd69 0 kx m8 0 1 -h3hti5 @8,1 1s1ewh @2v,1 -zzlr @g,1 1941t 2z60w @om,4 0 1 c5i9 dpts @1c7,2 2r56it @i,1 -vg4dz tro8w \
-30v5wz @w,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1oor9s3bwts0jk6yr \
16i9gt9q5d58gz30g 494szcu1gd207yxy 5nyd7j8tbbfl51y5 nabw7t @i,1 @d4,4 @xr,6 @a,4 e p 3d @aq,4 plmf29 @y0,4 @at,3 3 9lanj @d2,2 50q1r9 @c,5 14eygp @9,1 5 \
@5e,4 @l,3 @1bn,2 beoaf @i,2 18xin evu4g 1 ccdbj @bh,2 zsjw3 0 1 srygb 0 1 edz55 @f,1 7 55vwd @yc,2 1hnz6z @l,2 aqenb @5u,1 @dn,c 3 @ce,4 @23,2 h @6,2 \
1rmnel 0 1 l9pnp @qs,2 v @9,2 @fk,2 1 7 @l,5 @de,3 @1og,4 @dh,6 @3,3 @dk,m @3,i j @1ch,2 @1en,8 1i4hwj 1 11 @c,2 72x0ah 0 1 1cmx7r @1c5,2 1h @9,2 1 vc2sb \
@i,4 1 @c,2 5 @c,2 @1bq,6 @1bt,c @2l,12 @3,c a 1 gjdgxu @9,5 5ighna 1 7 @9,2 4 2r88tn 1 2b @9,2 gjdgmh @9,2 1h 0 1 j 0 1 5 89oqgx 1 1 @i,2 5 @f,2 2 @9,3 \
@o,2 1 @6,3 @1l,9 @1i,6 @3,14 6apgbz @nd,1 -dcaxx @7g,1 ax3hj tro8w 1rmnyl @72,1 24g32z 0 d6li3 @8x,1 pxj9 @6,1 q 9 1ilhfn qohsiv i -1lp7g0815 1tvl9jgjk \
r 75ruzdd2clr zas9zddkc8w 10 osd6d 9szurtprnegw 19 4ollk0okp3g4s6e0bl8hh2vxhz71iz5if ferdpm3c30y1yjfyxj73obt8cauem7ikn4 j nbmxispldmfrz 8qn114bscdg5c s \
2h7sfznsgety6yyrz 10l5hjdo0abyx3t6o 11 dgofz8gi1dn 6i5rx1mo1u4lvvl6o 1a -ovz86ibeqhnttwregltjeif6nhuimn4tvhjm41 21llxrrgd2q1l24i6tb83ipyt4fttxzehyhtpmo t \
1p8thj38uh7pfk8ah4gc2tc7 8osogl5k3dzppvadrqsrltx8 12 -h1vs1l36jaaoishyeyzpcqot yr6pucm8djyuvh5j2z72fbow 1b k368927zbtw0d06cx9c6touyi3n1b2ge4x3ddpkrol1ucn \
1imc4o3egon9h4kxz4ntmasro8ve0x0e1f8e9xlz5nnaxf4 1k -22te7qidsar7icshgsidc 6hi1vmfskgpaoihnud1vb 13 -3vhbk5ieuv1yz3rm0bd2y4ysa8rbe64l5zu54r \
3hxtkp3lqit6q31mspkijhi2auvk4csgkodqqh 1c leipjnq4xxui9njf2v3odzzkqp0koq8cyaxj13xq2e7j259weppn2bhsowg \
13l1thtckrkb1h5urcb8eqvsrb1ocib02md59tmx85imjk36heih7exobuvt 1l qre0z8twj82pd66p1e3502tylm1n6lvzjspog @6,1 23 -24t53rurbn4dhbaxti2gve4z1vh3qjb5f3buv4 0 \
1d 1c0e59vo53atsbl9cxeeljo05davqawwy5zabv7pga9e4hipv78n0pevww05mejo9bjsj6r9 2w4rlcu44vldl8bszrrs3m26bmf5smwtng1xzcm39kriu4h7wci01vmxahxp06nfk37yt0i1 1m \
-209bhv2rf7cdtlrgeuw5ieiq0js5bc2d1ii498zzqmqhvesn4 agmueyrd4wmuo4yfbfbva2xjy6mnjty39rkqxezku9abewohx 24 \
-swd1huczr8kv2aqyfappc5nagb5yvb4igjaxlzxliopbvt79c 1u9coms5b72oq8ve10d363ukichzh5lnwpunejmxbzmtcaez5h 1n \
13faey2i8o5rbr6rtp8sxynvsm43o9gsetupmerwge6sr74hnftz993rsxrgwuznp71yy8xbhlo2ipvh0lhsswlyhm1nzzz6ui63z2jt6mf4 \
36boyaus0riczblw8eyxwgyf3ltlba9xrt67la4ihwbmdc2tmtqfjxudtwvpq1ytjha1u0dfunrdnoig8hg11un3hhvafxdxzqargk31wa5n 1w \
-20tnpvg4hsxq72bxnt70wz01tuerro1kpqttj8r63itxf7baj2fnli4pbpn1nwxfvvpiuzssbt6ljmwfvig65w24jl68ymkuw29rcvmuy7eo 0 25 \
-kf2sygfkkhh0fmsvsua2tq9ylbk40jl29ikh010emkgda5ae7tiu3t1xec8zihsddt76ibk4gyo3w30y4kqpq9wrj0etc5ofjjl3mzpxc \
yxkmhbek8elysjoukkocx6im3o1ig51bhwwbi3dngvju2ov1z32r3ca851ouyln0ya2k643ud9d68hmylbwbkd22cgk6v79dx1ae24xkv3q1 1x \
-l9vfwz0aprdflfatvkxsj36a2hsbaf90see4dx1t2nz2fntp2x8j66flvxhsj3z2p6j1jhs1r7w8pwsts4koxrg8sfoeejmsa2l3orkp9jiksm5mveo \
ofm1ixx2zttcqk3kuzssp0urkmld1mghv9x1ics9m15ppzq1ilnlidlzanp22a4fp7jgnngb7f6w001pgky8a5m0xh2vkyxw8szzaq7hx9fa92nlrsj 26 \
1ydk6m77qfgwupudwy513zliitbgys8u2t7pi4u3nhdbhn9xy7avcett9zx9f3tie6klzp6g4yse9lum0fmuaefcs8eozo5kfjt38830ceonlygfxmo \
27yqbjg3jmchis0bpq5w29w91vib05bbfxmn1o2kid72c6iqbibyokvgasc3gkk1fdry8p1hdrk9gd3feljh472031jwbq32xizzxpahzr1e0tp1z95 27 \
-1xz7hmk4fnip7vjttbj84cyo49di046zra2njm5pe84jwvfq0yf11asj2yf1mplupedksk65y8od2pwpdpbsk5j9ybe5ig9ogf0mkceo2ojglovofuir2efrpc \
36ozcjy2fj28gax5j8nyfkb53czwn3xdtlgm08t7y4wr0k6v6bs75xsw1sxhb2krrdacemp4u38gf9p9w0s42zwhe6e101a2hyp3x3ot5qm15d63xd6shk7tft @24,1 @9q,1 8ukm6zfj8xf \
32b7d71aw29s @18,1 os8rsz6iexlq0jkvlb56o @11,1 199ykq65xefci6tf2d0dsz386378lol94ygeyv4 5is21wcfxl826qm63139ibjpj1hyfgszq5jy7mwrzywg0v8xgf \
1a55tnhwis6t8mu0immvsf8ac6psfsqium2uld7knb5k2z5zjsw @k,1 \
aa4of08a97863w8oau5xwx8w5b0k0brojumvj13z371nzxdbw5oxw723g10xs0bq7aoclns6b1r90k3zn9uvzovmppvkkt75w022m0p7g6vb4 @j,1 \
i3ftvy9hwz4g46mb6od3dd1uhnsdpgkkh5n0sr75kpy76i05sr2tgu5mn1723paxsrd53f4jjnqoa0bxmfj9vbahbpqqj6swdztfwtgidpbo7dybya2bvuo @f,1 \
8frmhp9fyrbj7hi7edmtzh2gj3xur0a2ruqq3rk4al5279kbe2i9mh3b8eglg2vr0ui4yechzgomkaflv842cfyt6lurn7kxup127rjm08xivmzbdjnozrhl0p3sow \
312dj0w5vz4yigf4knhtnl4412atzrpzy2fj1yxhpz4yam296mt7o6w5kxxpm99epsof3pi27k6jcgemarmjva1iw70fru4mk0wj95utovj1xy4qvqx09uvh8cvis2pnjt \
7e9ara4nbzsnjatiehbysg0fnqzww97phi9uys615m9wth1w1t2gyanfrv30j1jj05se9l37tvogm23bd8yoiy6c6wdwjqdxssoom027zcb8v7vo3iz046o9tsjq5q4yz65hxc @f5,6 -1s1ewh \
@37,1 -2oe1pf @2z,1 @4,1 @6,1 @f5,6 -10xqvb @3b,1 -drw37 @a,1 7jtrh @1cw,5 0 @f5,5 a7j2l @g,1 @f5,4 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 \
27d2q610qmh4w117v 2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 tlj2g3ogwdt4j2cv poc9ixgfh0u2pla8 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg ldpe49 \
@f5,5 @13r,6 @8,2 @c,2 e p 2a 1 j @bz,2 ik7tk5 @rm,2 @dn,4 @5c,1 3 n9agj @f5,2 fovb01 0 @c,4 14y8kt @f5,7 4 3ru27 @1r4,2 8mswt @de,2 32zdt 0 1 lzz2l \
@db,2 18wjv5 @16,2 18wnh1 0 7 ij18f @sj,2 t7ku3 @1c,2 41puxb @143,d 4 @2gb,6 @ct,6 c 0 1 1l 0 1 gjdgsm @6,5 g 0 @119,4 5 0 @ck,d @92,t l @14i,3 3 0 @pm,4 \
1scxur 0 1 er0j10 0 1 m @1u,5 @14c,z @3,3 p 3 0 1 81tp0 0 1 gbbn7v 0 1 2 @1c,2 4 @1c,s p40kj3 @5e,1 -18e4ob @5j,1 5xh2rn @5f,1 bt8u1 @6,1 d9vqz @6s,1 \
14jsl3 @8,1 -3cn59 @bw,3 @c,1 7789hno i -1g9f8razp 1s09gcydc r 18sjusnt4ve7 bwpuvpsm9wqo 10 -40hfc1 3b36kt5y6r3eo 19 n2gwk9ehk6jjafi2c8xy4h5p8rloj4d3 \
3wd8apigpqhyurwi1wmki0exdx9tbjse4g j biwxoz65vxmuen 5drqfw1xahah8g s 335zfw73cmndljp481 101v6qq19vxew59mgw 11 bd56fjh4hjbb a0invf8cqva4xgo8ow 1a \
-2u44ackbfypa5oxekk993fksjhbnxv7rojwfjr 7jk2dj4f6b03h6n935m1gg2385ff8d320r7s9s t 11usd0q9r2677rb9f5ag4heez 3bvylfxltj932ijzp427uzx2o 12 \
-el6h15h3blaxt8ttxwjeoe2h5 gnfsz7o13o9fckryhkb3azldc 1b 1zfdyr8y67a20crspolkxvkgplfv8kl7otrgcj94775txa 3xb5fmhqyon09lfw382bdt49mx6ztkx8si95bxi04z1hvp 1k \
-96g6omd4dyk0gv179ibk w7v581arjvaa1eeohr1f 13 -zxqo5wnzh4t5qmbbar3wni0qmirb3y1j5jc3d 1ii6unlvfiag8tmk68rzalxuxzn9x1hdtv79kt 1c \
1z588o1e3f62oo58y35rmf5983zyx8waz4352wuky4ko1xoojbu10ogeadc 3fckso296sp57t5ru4s9qro63j8urdoa589j7rn0vjefdul6rkr0g7hzae1 1l \
1nbb6cvaz01tr5psxi70vacwodi90hjelbs3k awfrqbkop9ag5xb8g5lgisddzxgdt3h5z1gbd 23 -7ai59os3rfhv4j5bh1c13rw9k9vxu740nn85c 0 1d \
l64landigs50nilx9hehf31yztvm6ks094jaquxlfvsusr41583kgt8nrtueqyngmbzfn4 1d3q1n3zsn8xh05a2rjsf5xu2bw4eo6al86c5thfxv7ztyg2467p90gqn6c3xmgo3w3i35n 1m \
-abaeh1vwycankp8140hp9az0ao9dp903z89ghggnhtigy1s 18zq23j7pcodxjddj6gxpkdveb54p0tuc10bhqtmcuncclw7 24 -2rl76yxzxupabo7zgpbev4m0lacq9vmwa5wq50jfk36fj6gw \
8qy2eoqhxgqpirlmq9ajyyp3s5zwv5swc728g7rchyjeg99d 1n \
36ku93ddaxfseo3io9stfykwswuenqq49dbbxidi3onhzcmxyoa0xsisl7aqnyvbp5xs72st2d5xoja29hcx5gsrx1bqy22ik9r1qo4tts \
bctwecjvqwffy6fenplt5kumlzd43e5vdeqgx9mm62xamsixux3hx336aer2xjm4nqjs0uxufs8xu76jcf6egybqedo3b2y5oek5fyscd3 1w \
-fh79g9wala26hoq73g4uz0apnycg52gxz680u2kbutif09hxzth0crfgtc0wq0sceyvgyjz2uqxfzm6o21oatf9lr8gdf2uuq12hey3a4g \
qhxrlhae2ro17qzy7bqw10ngrailjx1p7adrhmgrq6tot6k70585t77eoaf6u9rmvdy5e06z0twuygr94zexrk3dljw7puvp8xz0p964uj 25 \
-111cf91my9s4vn5ecg426zihmtt1eidse382pzgzj0eknpxg33kwv62u87mlwuqf04yk6yj9vz5sz5m1nludxbcosti9w333tzbf98u8 \
27htasfv68b03n8zulz8o31ye9vjsnr53lv5agveb6kh2fjol0fohflm80v9kitawm5ug60kx2hqkve9rey8taoa4snon5kn3qtx23riejl 1x \
-1te80pw8wqu5cuk9h4nulev9hfrd34qiw9msutbp44z81jbh8242eabhfmdahrd3xfjde7s8xtwm8ankw2shy9oiwjw1vz08cnxc49udubbwdcpw0b0 \
1zg3hb1x6pjf8v42ugw5ttsu4f482b1a2khm4hsaw6jeqs6en8cftwmnr5sw263k19vgrphyxna3y8mxn4yo0rvqudx9mc1mue3t73y9j9ydkosjotj 26 \
3spudiy6tm5v5ybryn9tm1v4cvutoyb7efakmcfxhnm478cjfytmywjjizg87eix61sqzpj5xx8k4ct69f2itrx6lwdgdgs34j96v7u8rypfaq983k \
47asjpiw5qjyejar7cha83taujb294b6i59rskq1w5dkmu0v0ho841bzha64d2brlr9ggbn8byh68z8by69vt63p2xpz727p2y3u2clqjn75ga5e5z 27 \
-rhwa3p8apgbabh9qmq9g2u3ctd80ojq1rpd75ba3vse5whv5ahkyhe87958kj37tm7lq0zpuzlax4ucls0ukv81f2zpii5ls42jlmpboulsknzn6on9ejcav4 \
16zvvnwtznwuzwskpneyw2mzl8olkklyrs1hr8t5yexxyd8vac8iybw2xubmjhd7rrjp90ddflgzugyg38ngae9iivc6ruzj8yly0wj2jde3xesiiwqcs3acmv 2lbm4x bwo3k lsrq35m711mn \
6m6d5mbwdi6tc @18,1 4e92x909cj9fqsctaof0g @11,1 2hykyz0zn9b5wcd6udms76y9i7qy9aevubk9hc @r,1 1frh3y71fspcg0if2tzluybnt4ymp58i6khfrvhqqklwe5gcg @k,1 \
hgbm2v96robfqlnixer7ypr85y426f8ee3cuhfoknx31x2kbc0pxhk4ts94lehk17t733u4vpivlkhguu9012rtgpcrrrgp3rpebt2sderk @j,1 \
1nx0kl9xrwxncwc6cwh4kwb0dpebkzwak47yrrigz71snh3fw0908v8t3bt2wgy2ibpjirt6xzewsnoe02lvl24h3szsz9svz5suyoui3qzl5raurwos7pc @f,1 \
30kber781joda95h5j6fi53esi3x9tt386mngnjfg4jucfhmys9v6zdjw0fkegd0lkuhwu7j0h7d5taoxtb0x9g4hv95d4zb9dy24b99vrtst1eu809ziq5b569khs \
11gn4w0z3fjs4qzfj2trykr9k1pgf1iswpoodydfcyo2jzixc8c9edggbursyk2u2ggkf5kkb6jiiieolwakbq0vy9g1tvq6twpypdv4jae2wk050b6p1txiwg8lfdno7 \
2jgtw7y2ldl1mg13eqxe2mu1deeqqik7du7a1iw4jbj2q13myoisc7cl2q4lblx1gbzazvtff6v1snijenulhd8corkspq43axellb938d9w0znb21lgge9owqbq478rwbc3k @143,4 -xmtpx \
117lb4 -1fknqt @95,1 ac2q7 0 @4,1 @33,1 @236,4 -6ss27n @6,1 -42wc7r @39,1 2v54f9 0 1dmtc9 0 @149,4 0 @236,3 @by,2 @bw,e 2bzhciitoyckhxj75 @4,1 @bw,4 \
@bm,4 7v 8w 5v 5k @14f,4 @1u,2 2j 5k 20 0 @236,3 2872sr @236,5 l @9,2 5jzhf @bw,2 7kxlax 0 @bn,3 @1p4,4 4k7o3 @bh,2 e3b17 0 1 25skr 0 1 c8nz9 @u,2 7z20n \
@c,2 7z1wr 0 b 27yzof @9,2 27wt6d @6h,4 @236,c 9 @2b8,7 @2bq,2 @2bw,3 b 0 1 7lyfbc @9,2 1bgm9t @9,2 d 0 @bk,7 @o,3 @2c5,b 13 @8e,a @2db,5 4 0 1 p @u,2 \
5t6jb8 @c,2 2gi74b 0 1 e 0 1 9 @c,2 @1i,a @6,3 @2dq,d j @1l,9 @2x,3 9 0 1 13 @9,2 gjdgu5 @9,2 j 0 @2fe,4 @2fb,7 @1c,d 7b44a1 @4t,1 -46a4n @h3,1 -6cv0nv \
@4,1 1ctymv 0 2we8l @b2,1 ie38j @6,1 -40mzl 0 k 9 @c,1 j267ww i -ptkwabp 3d0nho8w r icih3o7xui9 mikokac0ohs j -4grhw0stt 46sp06y6kg s -1t9tqeuimu853 \
5m08h0354ilts t 3tqwczhs58pcnl9co2tj 7frrd6itk9t5zl9zk65o 12 -13zna82scl7yh3abk 5jw1iylrns37m5mpf 1k -41qxpgftd7u3hof7k gno4kvtazc9mugw49 13 \
-1w3my0sp529w83ljos2dm4eu6don0u80 fgqd9ru0o9fu2d7hmo2zkaenjpncm0iz 1l 1284tcul0k6xau1510oypkjafiwvnnlkw 3v6lbfyi62cyilaveo0qw2lnvxeu5i4qr 23 \
-5uk4675xew6dm491w7j3jzbabptv9n28 @6,1 1d -1b10hcptuuns4wnbuiizx0w7ii0eb5mou7nxy 6hfdjh838h7ccha84fyj0uyuhomxkdi04ztf1 1m \
-4zbab8a7mpvj8mvxhw0hv9gvmipsna76erg1s 1mcudvb0t4au34bk13zmr7qpmf5qe3di18ycr9 24 -cl7r38r37fw21bsulp3rn3pozsczigbnqbk0 @6,1 1n \
-1w5sudw7fmfpers6tclxlzoi6tceem6ps0ebh8nwg 24hguxfc5wdlz9e83comi5t3h9c9a5rt5y03k8gb63 1w -27dbew0z7buusfv28qrck786a98ru9xdvf0lbjdlq9 \
5nykyh4wfqcam11xkxto0fhla0wor3e5ruo9hyjhs8 25 -28jlfc9gwfpcko5l1c2mjnoef84ni0sc7s1zt79wsp 0 1x -3dvlxhp4kjk9qzz0xyy5lkxlogfad9nypt7blm5kix2xq9ffwab9 \
3h8uzn3utbs1mh849s2kcundd204b0u85t949i2e6x9vchc0nv68 26 86j66puv07z4o3yfsch6xqqt2vuqh78eeaqn7oa8sjc4dulzxs0 \
7tsxq6zobzi3nkr9m05rswyl2di9osw0d2tildndxkv7j301hp5 27 -1l19ytczlg9h9za6y6u79a76q9nthlok4nzjk63e4m93aalitakyk4sahir \
2pnmi2mmigsewn2o4fd5ea22qklfkysewyekrhvrkrmelk318co5pkd6au4 16vvzt @1v,1 ofg5acb 3i37tk09perk @15,1 2diwcl5v93l54hscn4 1ae73tbi20sbi73mgw08yov7yn4y1u1kx \
ej914uj7wjhl3beyzeo6pfry6513ikagw jga4mfo9pfm11fuodbvl2kwjh1wsp4i0ezg93 73rc4ten7mp8vljdhib7527lwd50xnmm9jocu8 phtmb541ysjbr4qp487i1xp5r433dx9pzc16qtfq1 \
dek25c1qsz7g7f3h7k3lo6tz3z9q8obmy3qb77uvy8 @g,1 r8lrcl7vc9xwabmehkwzycxfbq7j2fjprtvbbm65fu6u5bpalqk0 \
oewminnmm73q5ro13uackiion5cw8p3q8ln6vgxw6wlne0rb361fe3akpj 1nh0h2jf4lfi4l3g3408gpp2q9dso1nr1cshjak2j5r086ygeb0qc3ovp8n6iv4 \
76agx3idf99ronfz7g9fugww7czzvn8kioeux69o4yftnynixtn01fn9irldaq4bxb ghk21kifjp3762jig61luf3z877tl2sunxsxzeerxd8h25kog0kovanhfxe3jx6at4jpj4 @mg,4 -hnp32n \
@2f,1 1daax 4ng5w -dn8db @am,1 1daax 9awbs @mg,4 -g80e8f @c,1 ugm21 @10,1 3dvtx 0 8oqo1l @6,1 @ai,2 @1qd,4 @ai,2 @as,2 120y4p @q,1 -22skn1 @i,1 -3l4d1p \
@4,1 @11l,8 g0koz8rgkoi7vsxz amkd7bfjcab48rr4 @11l,2 cg5hw5 @nm,3 @me,4 5v 5k 31 @131,3 @a,2 e p 19 2 4o5uzp @md,4 4 jpvyf @ae,2 9fsrb9 @ae,8 3wtwf @m1,2 \
1aurlj @9z,2 bl9rl 0 1 fpu0t @ab,2 sx46v @9,2 15n5z ntc74 7 mmt47 @ly,2 2fxn3b 0 1 2fy0mp 0 @1zi,e @1ms,5 85wsat 0 1 8dgomm @92,5 @o,8 14 @9,6 @i,3 16 0 1",
  "gjdgw0 0 @km,4 @j1,b z @6,3 3 0 1 8v9be 0 1 gai7ly 0 @a2,4 @r,8 r0r3q5 @2q,1 -7u3lh @3s,1 525r6l @4,1 glgyh @3e,1 erd9 7fx28 odq09 @6,1 -1vogr 0 o 9 \
@c,1 1mxdhmw i -aj0jjm7h ejsnwrgg r muby84q1at9 1xlz4gndo4xs 19 32i6hg2653z4j7yzv1ieeazc5fk3bnttf 62so5d6z3f0nylocyr9trg2mcltopqnmkg j 283pwdva5vadp5 \
x3g2du00o02io s oy14ahregbr4g92wb a9gfjfntwjxuc4we8 1a -jdaipsae8uilqzaenj1fyqv9cdqims78ou0vzv 1fzvona2toxiqe0e6zqiwlc2r979o69fuh8zzeo t \
8cinfoecxxm3ds1q92wsy7f 2n7x4h2o48l9s4kzr1qokink 12 -xi6980zi4w30z0gx6o0 3jy2krruej8p5gdr7fn7 1b 3yf015mbvktq1f85ybhmiijg1vn9mkwpzdtaw7px53k3h1 \
ae43uf4c5d7eaym1c8jkgq8x7fh86szggc3zge6jbm49h4 1k -1buziwflmrtlf28s8q2o @6,1 13 -2os6s7bpf5dc650kbbsjgje3xo1d2qwajsao \
4qjv91474zq3mh5g024mq3ow12n272fhgmpn 1c 5nra8ls5u9z1br20j5w5h4wctvmm94v9c1fsgykxn94a835dsum5uxuqo \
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
1bfk2vh3btfij7gy918bp3h8bsivwpjj91mc3wx0yahqfv7i2c8kv9l5k6li30okw75s3z7qddyj4110gfkjtc229bn4i1crnju3f2wr78l2rxsugpa0hy4fmqvjdhc @8n,6 -ugm21 @7t,1 \
-2lh2o3 @4,2 @31,1 @8n,6 -1daax 4ng5w -2d0ib @3f,1 2v9wet @8n,b jq06r @8n,5 @j7,8 bfmk93qgy15pdihdv 99sffu2xl5auz8oow @j7,2 ba1qtb @8n,5 5v 5k @v3,4 @8,2 \
@v3,4 2e 1 @17b,3 116uyst @32l,5 @19n,3 pwpo7 0 2 36lqor @8k,2 @8t,6 1q9b 15v1h 1 z4sq1 @o,2 bf7v7 0 1 hxkid @x,2 12wgyb @9,2 4v243 @23,1 7 6wirv @32c,2 \
2tddjp @9,2 20z4p bwo3k @ux,j 3 0 @26n,4 m 0 1 fiu54 0 1 g3umps 0 1 u 0 @jj,4 @2ja,6 @uu,12 m @9,6 @20,6 l 0 1 3f1u92 0 1 d4bmlu 0 1 v @20,1d @wu,4 4 0 1 \
s 0 1 gjdgvi @20,5 7 @1o,5 @1l,t ovqwrh @68,1 -apdu5 @8n,1 4rmpxl @60,1 1q6obn 0 1c1ijl 0 z5sz ilsnk -3son bwo3k o 9 @c,1 2x5qe5a i -2rhno9ilr 3ltqt0qkg \
r 935vy12qbb9 17h86zlpb7gg 19 8icxi2ydpi9ebm5srzk5k5is04a9phkl qa3tykftjlgukzne3ls6azvhbgbd0hocg j 2rspjaj2col275 199uf65xqppyrk s 4e79flitnv79c93vb \
1h2et2llmaze3xkkg 1a -ogxvxqjgkicqhgkcuibpi70q5w87l6pxl24ckd 1s5i9qwtt24p1zhr5lq8avy2bjfhl2ltwtggiww t u25ugikihorz0f51csahg2n 5ljwqovhkoj7a2qofzvi7gw4 \
12 -ex1m9zmf0p84lrbd3dhc u3aupwn8ibpt8dyu88mt 1b 354lb941nxibympj0eeb6klxzsnu0b0hetoe52gt71cjt 63ajgn45rzef2z2exg6of2dgxwusmzww8ljy3ogtvn63t 1k \
-awqppiaojo90mtgav75s @6,1 13 -1hjkuh7s8l8zrqewsbavl665vprt1rykubif4 3m02vj6d359wxx8yru0yc9f0he47zsmnd2b2x 1c \
p4a0voo5gifezw9qa90472wrjmlflns1h6g0dr7q90dfsa2ep31tqh7r4 11pv6phltp0drwubxhqo7e5bx1vg66dtnp4w4idb23rxo7l5u4s6wsboan 1l \
bna5x0im7lounqgi4ki4qihy4f1szwvqtwjk @6,1 23 -2q6t9e1il02no18qldka4siglycra1ixxdo1s 0 1d \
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
4ujxbnith2b68l46g7sjq62zwhqdlqw35c282di49t12p11ypgttvaqehwmkth6e8lsqnmg3utrpesxv7vwx7d8s7ss0i48uyhqxhx8l3d7jh619ogsb5qb29oykg @1zo,4 @v9,4 614ub @35,1 \
@4,1 @1zo,5 @v9,4 2e7lwp 0 2d0vp bwo3k @c0,2 @v9,4 @c0,2 @c4,2 @c2,e 5738ybzv90bzp1s3h 4mw7px1gsknfhmccg @c2,4 @bs,4 @2k7,4 b p @3ex,4 @v9,5 @1zc,2 \
grfkvj @aw,2 1f @15z,2 f9ayf 0 2 1c410f @2ka,8 1cby3 @la,2 1axr7 @1km,2 26ad5 @bw,2 13fs7 @175,2 dmqr @1m7,2 f5b7x @2yc,2 16ydjp @c,2 h6dj7 @lv,3 @1na,2 \
@bz,b 8 @2az,9 5 @2ab,2 3nims3 @6,2 5ktkkd @f,2 d @f,3 @2jm,g 16 @d2,6 @3,6 @v0,6 9 @9h,5 7oe42v 0 1 8uzcru 0 @bb,a @b8,q i @c,9 @cz,6 o 0 1 gjdguf 0 1 \
1j 0 @1a5,4 @wo,6 @1i,h 2xam0f @5z,1 -2cy8gf @51,1 -lrof7 @4u,1 18cg4r @4,1 cr3p1 0 29bd9 @a,1 -49vml @6,1 k 9 @c,1 e33752 i -zfb6d5st ys2kapds r \
1ahix6qhzadf cxwn7ios05j4 j 3xcd581jd 2oryxvo4g0 s -1ts293zsld91 c04zutgk0o5xc t vtl70v9gh3j3782fsauf 23reoy518q3ijwao5etts 12 -1bm53xjixkk4hq80 \
cq3ldwaucjiuu5wj 1k -3dp93w4qe1lhc8w0 0 13 -4e25l4s0zkjcma8f2y1ixfx8ll3kr8t1c 1nj0s3kmjtamnwsjc1edadc10c7xycdjrd 1l ylrstc18zsbmzfjh410at2xrl8gh5clc \
3i25vz3fzlsv1xfyl9bdbdevs8xrfjut5 23 -n6iz3zx0u0cblub2rtff2f8gv83zi03k0 @6,1 1d -cw1u9god9smqmkfwvlyney87fa6k55dfbay0x \
1fnuyerxflteua81d7prs0x4d6ruj3fd57xap8 1m -ze4vgo2eauci24n9xch02o0asim2ur5wlw5c0 b4dwwoig3y2y0p8alesqa74ou7htlzk2vgf1xh 24 \
-lbgh6rrcln4tjanih7kbnp2ldk0k8zwl67eo0 0 1n -unlvylcuj132vo7zar1xplhpsiocz0qqwih8s8w00 12jx6w73mz3ybxxvpklg4l22w8l1i8kwz29w4fybkkp 1w \
-fpyzdslyebpxd3k2p8ws0swmygoz3uam7hpwg7qb9k 0 25 -g45453exrk4ks3t6cate1g28qy6ipjk0a4ly9c546c 0 1x -hi7ji5aoacjmza9vn854x67cwxmxgwvcz87zv4ae1ys6yhkb0p536 \
iy7aw1ytgc4a827c578xqe2kch0rki5s0o8orrg491jau8awrcg4v 26 iwdysi3684vh33xgdm9wvrjtvy3thhk9drm8uu54zi4j3axz94w00 0 27 \
-asiyhwio62xyixb7iixohgk7cqlri3hs6exgf8ni1f0im2gw85gd0vs9vh94 ji0317mpg3icm5sj4gzc189qgzwctvomp8vi49jdt3kz9jmfihxjy34crrwh 71jlkj @1z,1 1370ahbr \
6gyblrce02rk @18,1 1pqxp6ofj9tmxe680 @y,1 jqm6lfv1f1bycm6rxooat4lq8pcocup7gg @u,1 6u4ey02jrz9g1cb1htokdk2n75hj57yhpuw4k1s @q,1 \
nqeojzg5uq6ax3fhce8411aptwqc5gwbkugieurszy8 @j,1 1r221rph0tqd0nipx87l9470fbfgzkv1myu6vcllktvx9cq6o6bw2yo \
1mi093mw4caj1uhdldey03ot7ezp2hn1w3qmicsm5faqxsmvajhsnu9d2bbpf 3zz22du5woirqmkvbtf2smymvsicmpm87i7o84147vwlbuknsgrddd40fei3p4vls \
1qu5o195add4y32ewmo72w3j70sgmhut4uc8kgyvzba37ie4hqe5caxt9daoq4qaloe3 445hg4erp3v8yt8jbtfrw6bgipxf2j217q3bb0qbifzme4ir95u0bi3i70frysm38haluubk @2lm,4 \
@1hp,2 @v9,2 -2frr93 @vd,2 9awbs @my,4 @mm,2 @1wu,2 nxxif @4,1 22ra5p @80,1 @2lm,4 13st7 @1hv,3 @15v,2 5pa8uf @e,1 -43qkf9 @8,1 -df9oql @4,1 @v9,8 \
1x0vyxo7dfed6fw0v @1wu,3 q8z4dl @2ms,3 57 4g @ak,4 31 @38z,3 @1wu,4 1z 2 qf8fnv @2l4,5 hvkn bwo3k 2 14acod @vi,4 @ah,4 d3l11 @i,2 a37wr @c,2 2a24l 0 1 \
el197 @a8,2 qqfal @c,2 qqfbz 0 7 a2dlh @be,2 2fr38x @9,2 17vqt7 @2a2,d 4 @ig,3 6 0 1 10drgc 0 1 fizpgh @8t,5 @3xi,h @3,6 z @1ig,9 5 @8k,5 3k2yao 0 1 \
czaikj 0 @2ms,4 9 @8n,b @jv,n p @bz,9 7 0 1 p 0 1 gjdgtz 0 1 1w @30,5 @1l,w 2y00mt @hg,1 -d35mj @6y,1 1fem8b @4u,1 wy8a5 0 pybn1 @51,1 4rkbt @8,1 -1wqit \
@400,3 @c,1 pzr8bd i -52rdcc1f 5u1o1qps r 12xd3g4wbie1 4rya30qz0nwg 19 4rl8g6dmlqc0bttt7jsf2egylaofmq89 8ruzbfn68f51g6kzu4warp83kd50qrqps j \
3uhi1frczorsd7 1m3kyg3b85vds0 s 1ygidq6q21wvrx8wd v4qvldizwctljwg0 1a -t9m8i86ib32jexokrnwfa7yx0zbk3ks8plq3gv 1vyb0llj8i9c5sdmdsue4uwcqg97qy0bgexaeps t \
937fyvt9v6szz0fbmgn3scj 3z44vx3qzuolmpft22rhne7s 12 -1fpkxuc6r5uostijzmkg0 7f34duw866bk3re9bngnv 1b qnd2xs5iq0sw1fv3wi5as5on9xpubqa9gnwxi7l5l5em49 \
263g9o82w0r5rrtyi58kpnong58oiyhcjfmtgadfitmlcks 1k -2sigq1bm79uh5u6775s00 @6,1 13 -jmqy4evnt5fc98576uxk14legjhllonrkrnk \
120h5vf4mrtdrtelnjy4k7w2n9vklz1ejgtrd 1c 93dwgzsbv0nctnk1n0505o7odb0eok7bmf51eidi5ds9xidtmagkzrymo0 \
by4t0okwvq4e5zy1mblbck8bkxmxebv56rkl35w02ylrnur34c3xcehmi1 1l 3m0wbqoj35yk4ayvui9js66yfwp1698sagw0 @6,1 23 -wagp3x6epnt9gaa2iz4bsu03h32g9a466q68 0 1d \
2s5rv3c5wqq4w9mymw9m176yl5t3cflnstzd3ob76ld7xc24vtdp2y6cz1bp6d5o68z dm54rybz08lf8ihjrstok9y6zh0k4zhsjk8i2d93f2nlwh8fbmyj47xj0zh7apfs3jc 1m \
-1fea58a4oxc0cn0s5jnrfprbc9858ki5d9ti4o8ao 7rdoh54kzx88aqcq7vtiftsbja2bm92qgneyq4bmn 24 -7t5ucln2ik1yg5yu4t1xb81rje2ke3xgyqso3mghs \
na51ffdqzroow726nngjbhcylu6yur87dy8w6cyvx 1n 8z2nso6s7wo104wud0ybehc45hw04i4yy065bl2hivgdq5sorwgavl5g6bqtv2iohyhgj0aj7edlsfv7spjenrsqtnmegrdd4ow0 \
myv8jkz53e5s9r854gb7wj3qm8o53h6a6d7ul27c4w8nax9pmk46endje54eia2yws668eqq1nnc0oh8249x1w3mn8460656zyvt 1w \
-fxfrjuwzp3cb9ciuesa2kuv45j3lv108dsy74bhrnde1xgbs970fuv3t6pj2yi4fphuuorcq9qi53clknltpflycr53ut3g7gdmo 0 25 \
-cgujlmc91mf6n2ues4k0zaymqdbs7iy2gzw6bzrqmv6hlbkhj0la3vl9mpqc0mw87tch65raucrc1848aj5rz20czs031iw3k 0 1x \
-4k1wz21utgw8ryeamv6i1o5l7v665zjzylv510thinso596nuuez6iziscj5im4r3ll2ianpeuv0tluzjpsi9conov8u2dd2908ripthqs7f \
5jo9ubjxq01qx3wkc9f2cpf2kt6dzoslkzbpr4xpm7bkshbuqwilhzjf4uvafqloybesvqdz0ylxwa9wi9xopwi5c19nxzfjrwl16eehwy8y 26 \
28htm0ko5tfzwx69y0ztf0zr91bfqdt35ueys359ok4ery4tc6wqu7annkgin3sitwpw557s17ft1c6pu0hk46gxdo33swajixbjremc2yo0 \
2ru4x5ryv00vgjya64pj6cpjael6zueashnuvkgut3nse8nxdg9aqzrpkffn7vauh5pefv6zihayy54y94yucy92o0mtyzprvyail778yh4h 27 \
-177uiovmp5oaeoo4vcwvp4mptsc83q8n21ai694w0vs8n1yq3fe7mext7iiv5z1p7j4gaa8z86ua709rqxq1zx6s0bomtc5yhb6kc22kg2ke1c12mm8 \
26pgc2tdray5nbl44bipli8d3ijzww2rvfkhto6xpjsqyb9d0i6mm4pnkswfmru3uip7m1j5p6et1v9bqqtov0sd982tjhpv6r1o8unf611hb4f3l4h @1y,1 @23,1 4pf1xcd42x9 2dz51idhiby8 \
@18,1 wy8vb48gnvvdv8zyckcg0 @11,1 in6ntkuqwskghk1u33me553eh9z6dmv5blou8 @r,1 8qc1v2j1v2nwjhve83jgiartyf6jwwf1af2iarm03k @q,1 \
914pnwaj03xr956d21ii0kms40r1umh5ud72urwagtegb9rduiop196r2s7gui9fckranynbqtygjl7101wtvx199bes5yx7aez9c @g,1 \
2f92r8cq5bwrc57bxmj8a5z47n5836xszcvd08wh0hslf1c4728lbhd6eabvlg8ifschkvjrvoouzwnoxs4klqnt0hdvbe3t9l6khy0mnhjoircw \
fay6cjpob4n3j93su8mz6jmjolvze8jf40zgrpcjyul8o6tj3jaeawzl1mb1feuqxmwhaaq3w8vnd2ta77ru15ikskjqsg12b9bppyjy67ad5uxp3vb \
16514pyyvlm08wz7uwoxxom9btyky97xg5cc3avph89cj40fhwtu5bk4kur6mywcbujp5pciwt0gx4dla92n1tsgax46fmh5cnsaai8futo6wn0e15fpxvr4 \
6wqx9ueu4xcpmqyupxne4a738hwq6mnzxza5qjge6uqztl43bj5wjqcnc3wulnpkq95q78sm1udmi21ahs8f8gg3wsybg7p0qdrjpdkrmq1fwcsc0iy3mtiqz \
h32bfonb9lb9mnchx7sr38noj4c6wpllnk5hx1rxb4ehnonlelsfq9k32mub2be1dgsa4srqymvxjxw7e5c7g0twayy3zx424qck6c81xjn6c0ibh2eqgu3cc5ukg @at,6 @1si,2 -s395x @8g,1 \
@1si,2 @at,6 @xf,2 -5qx0f @c,1 4e39kv @35k,5 0 @400,5 343s77 @at,5 @ld,8 2idez6bd3igawa4px 1uraad7sbfgklg4xs @ld,2 buv0yn @16,3 57 4g @2wf,4 @1si,4 @c,2 \
e p 2n 1 @24h,3 2zj34j @an,4 @25w,4 1af5 @9,1 2 9umps7 @27n,4 @az,4 1l6i @xf,2 zcp77 @i,2 1fsqv @2ls,2 72hvp @u,2 15rr8d @9,2 1azwp ilsnk 7 r63lp @168,2 \
i3jid @c,2 mkwz9 @3zx,d 4 @kp,7 @ky,3 @l4,2 @34w,3 4 @2wc,2 5ighkz @lm,2 1j @f,2 2 @9,2 @f,3 @2wl,d @1f,6 @2wr,m @3,c i @1iy,9 5 @9,2 7 @6,2 y 0 1 gjdgrn \
@9,2 1x 0 @1g4,4 @3yi,4 @3vl,i @3vi,y h @fn,3 7 0 1 7blprh 0 1 1ucr0z @1t9,2 g @fz,5 @y3,w @3,3 syl7b3 @6q,1 -gqjgt @7j,1 6p1ecv @4,1 1q61o9 0 7hf2z \
@6v,1 2m1m1 @7c,1 -tbqd @sr,1 o 9 @c,1 1qy5tps i -43ls7gvd 7rrtw2kg r qdbvcn9chkn 1g1wpmhcyt4w 19 695gwz0xo33mevvf2y6ijp52o5dgaag63 \
bd0yqps7y7sc4l4rv1a9fbwc4b3nh0mhvk j 14vfhffkw4kr47 j0d4hr8uyulpc s 37z91un8xvfpwxpkj 11g6uc2s8jfihj4ao 1a -11ezpwpein68k01dnssi7qb1h3lby2dhrn34npb \
2iyhikpxbyxyrnb91q2j554faxnwkvkvycj4s5c t l3q3hkx7pi3t7dzph7xsq5n 5jqnenhmv15dwzmy2m08ycyg 12 -8s5j3fn3t1je5lqgnpc lgymqod2xl2fveosqo7 1b \
94yba164kd17erf82rwqvp85bs3zhafrpihnuwbu9zj7 hdvsdaprdo16vqik9cdyn9uu4ly21znko2a0phetb4ss 1k -8aoz0qaf8xqbymk7o5c @6,1 13 \
-1bznpg8mm7txo22q3rdl78ydyqvuvybg0zk0 56t77f4keyrvn5v6nk1rgl5u2nd5vtb53mkp 1c 2w43hv7foo9igr9zjqt9yyggkxpmirys2h24x0fma1ozvp8crq7hcsfn4 \
4ilp2sx1rvakkheq8b63hceolxzkyhio9ptiv7whseiv1uotcq9nkq4j1 1l aktivxji2kzkm9rnbjl6frtbamkp5rei48w @6,1 23 -3xdr1yvuyhc8wwucsdiltu993yyvruhqbf9c 0 1d \
xb38w1f3y7l0cpd1chuc3qfooj73o8y3lljxfbzxg8ibh9fkdk7qqjlcg9vqz240j 75cxtrvmygwcjgd7gtrkwq5al4b8np0ibepnd3tg6wpfzzh92j3bz6vebkodreimos 1m \
-1y207tiw3imvoc0mh9xr6gcqwzp0qgfs0ti67a6tc 8tu5cd0cfo8uiyswr8srkhtg0fmlfdu9qpkm6ih57 24 -1ujrgr95chfzfxtq4arwzl37b3nhws22aypayzuo0 0 1n \
7fft6uqbjv2q9c6ups5ma271qfip9x7m1ub9p1n22n83tvktkfyvja22kthzv2wmffhaou0zydl6ifgkf5i03lpq78f07f5xyark \
mt9hz1saywxtv0sgbthx3r76xdrfuqzdmipweh74bls191qaql4qw4rnhw6mnjl701nel34snhuvzjck73wpc4mcp8gi1kosyucn 1w \
-en18ha73jjjhr31zbvescunodpknl4qxhbbb4cc4y4i0aohc13c2ezdgizx5mq0jd4llvu6mjsf28mdcio0r809s8qf4fei4xtkw 0 25 \
-ay7v91beaq1c1939xt14bv31lg1urf5or066j8msse1cbhiu2elt42suehalg5endjn75dx6xu7pa14h46t8llv5nms5z5beo 0 1x \
-6vugbfbx1y7j0zmuop8tf79f6jk95omp72pvgcb3m2i3lb1y3zckxg3ultwd2aeqmmcmxln4tnyu5j30ezas6hszzzmazculgs9wj5hxbx0 \
82lrbdl4jynjfp1x7i3e522ss95nif4eri6m2nsd08brvnhmls8r657umo9w979ugcg5qjnky9hx3kmyztlma4hg0lazrzlxmxnsf91cv9b 26 \
6v9fzuz7ncmu3k4zsjefbntocirj73laney4b8gzf8oxkjluc9deau4wun99hfs5hfngynrug1m0g26e43nz3z1ca13ef7xvh77enaam5mo 0 27 \
-6l46jj57yh6f3tgdgpnofqwcrcoxuiot7gpnvi7us9p8u4u4638nido3m3emw83n87b6ik1gp9dh56bg5g5o6uo97baagiqc0w9n97j6uxtfhki1hc \
bdjfq2lk0hefk2wamy1hr5ljq5qbc229q2zino5ggnclam950s2qe8z0nwhk2t8db5ssn8ql1yejiksj9gtetg9rko1kmp6gj4d6ndoq49w5t6xchz 3xmv3v @25,1 49zcplfhrn33 \
1lu4cgzaeodfk @18,1 3vqa800wnymfciskmz9c @11,1 1au5bkby87ji1blv5j2t49naw61m92qe4lm9s @u,1 2dtiijhyk7e6945ziozz76k604jba79ri3cp4zqn0g @q,1 \
6ul9lt1vxwa90emfysr9h61agvzond0mfhcr0r8uys4q4cqo3ge4lipn7a3x346lxf3qt3ar2nug1jsltxd2c046vuoay7lu5vpj4 @j,1 \
77zd7aumrfv7tnjhjui5n4pnvjxjnnsb9cqw29ujub109jnc2sg4mfeif0wwo44dkjsu0rk2r1vfne8vr2q12y9yz1naynunz6lehiubxg696gw @f,1 \
unxrowwz56bc7j45z57mp8u3n778i9yzgipwfoftwtr87o6djiuuy6ft11ao08v8hi87lc7jcj3tw90ghfv05nqcnlat6wek6drg8rwh0q722muiz998u8 \
zkecfl2jej5fpxjrndcj1yhrha5kwxuiob3varrb90hw1nnohjswp2vvzijpvfguhlyy8n2dmmicu8g1ii62tjgw2lfqbruwf04bwdz46a9cs92bfq59hv6qr \
2efhpxf1rnqvnar6dpdl2xf50uiph1a8wd881fmohkya6a55c7eqtb9ujkc8muctl5w3axqzmxq8bo7381qf946vt5s9cwkvxc7hcg5hzyun7hribkq5yl9xbm5vr4 @y6,4 -e1ml01 @2x,1 -o88h7",
  "@o,1 2o83l 0 @4,1 @3vf,3 0 1 -cq2p5l @c,1 -6veu1 tro8w 5xzpb 0 mank3 @g,1 @2xu,6 @3wl,4 @ct,e 1d6rty2z5y7dfmz27 15q1xh9d755uvel34 @ct,4 @cj,4 3 5 e9 b4 \
1b 2s 97 b4 47 2s 1 2 2i 2 42kze1 @ce,4 2 rsat 7fx28 4 32yb3v @1ae,5 @2ia,2 @4m1,4 5ppmz @l,2 1qozpp @f,2 67psh 0 1 flbir 0 1 6ubiv @c,2 3f5r9 @20,1 7 \
jkw3 @nj,2 2cvpen @i,2 16ftk7 @np,d 3 @1iy,6 c 0 1 gjdgwh 0 @48k,4 @1hj,6 @7z,h 15 @2u3,c @y6,6 7 0 @1t0,4 17 0 1 g4ok9m 0 1 4waud @2to,2 1g @x,2 2 @3y9,2 \
@x,4 @3sf,8 @3sc,z g @2mg,a @31c,5 1 @h5,2 9 @6,2 3 @hq,2 1p @f,2 1njcgz @139,2 d @iq,3 tro8w 1 1 @9,2 @31i,12 @3,6 8a8yql @t,1 -28t2hn 0 -25cvy9 0 53z49 \
@1h,1 d7pmv @1d,1 9rw77 @1r,1 -3ttb 0 o 9 @c,1 la9cag i -1skytbhv 3a8zwa0w r uinh6562hj 1rd2007lla8 19 6a8l2glxr6oas2njsswam3skc70xzbt9 \
2rwnpfye0ztewwfcf4iswknt2af1vn9y4g j 38cgg0lisyw5 4dmjwo5funs s 762tar2aj6p05puv envyo86mkip25s0 1a -l4iw4y4itr3eff9uhe8mug5w1hn7tdfh4xom3 \
3p6bpoogoerdx3xgoz07jh2l9jyvn3jmwvzsw t 3txhydpss7cj3f9uqz9hp tmsvpwnkm5m2cuwiut0s0 12 -755dusidlvwfr0dts nw2m8295zdvbyyvw9 1b \
3wko0vyy8l77l7ohso3l9gav8o791r1suf4v5fvr8z qwvns7uwbb1isfk6wdp96vzmql38v25l5sgik9cr4w 1k -8h0arqq4ssu2rd29s @6,1 13 -m2vh4mmksdm1qdfh0bmcouybqkfn7y1og \
g2i7nvfp3w4byvx5lw5eo8zs8wqe2qfsj 1c s4xblo3wfhdcb8pclnxvvup2hkjgnrwg099pwsy8gk30ok5n5vyef0 1tobhx0zcroifytyqu1v3yx5w4zxwupckglypmzd7d8cgi7ueyk935v 1l \
499h42zwgv5ly1s0vsou9uigirs3806bk @6,1 23 -7gshhe0j3lyjrsc8c8inq6ttfe2t6wow0 0 1d 10a283mtqzl8w9o2nwlscsymc9xux8ddcejeunw2p7kinfm8i09kpra4vluu4htfr \
2ssf13gg2qbsqb3bnl3bo6tyntdgoa562owjupy7bfehwa4kezks6st0uolzaext4 1m -2joivz3sejgrbqsqi8cgsnv0vjkppoja8yb5xj4 d96cj0gftxg61nyn75ms6ydf9g0l8j1g6w20jk5 24 \
-6jf0vvmd4h3pew1fvvn38qsx29bv14g8f8f9xc0 0 1n 5fchb1o14fjm6jfi4j4d4k4hrofs8p5aw168ymcpqgit4d5v8qfyq6c6t2udr03bgi0f9isyocyacv1c0nwjjz9qo73m9xz01s \
do1wah0z69nqgrc4pasqys095cu5xqz0t4mgj3voyu6eweyf5vfwcmhj1649q6yxbz7lzynotrdr4m9gy6w1a3iyuy1d47lif3 1w \
-3df7t0g1ikr1sum2jjzcajer6q4ruo58owijmrvrthhjwpj9sha2qbxf1qcfogmsryhutkjncwjphk4xoois63kum0eybjk740 \
4k0mrhobq37wtl41kflkzlc31sa1z8zo9pjhidakbm24yszh1yhas7huce1f8qbn3zqjbzjw9x4l1jf5neaofd6bmbcgdej651 25 \
-q9zj0xake4mbmjzmy9gh29rh3u4z39pmf54kvuuk7xxmvorzxtcbl7v4i1j8he3tl6ah1xuvvdm1xo35166spk06tv8aelts @6,1 1x \
-5gql3tfw60ly8o7fs5mp7vrf8eqlcm24ycmk93t83lz001l7wpdmoihk454clf4qlfgh6q3sxiewasmqfhgskfji4m3gedny309bf2z5htf \
63hziqsjtk0nopebvpdo75f6nhjvd4622yud3hnxc95knxbxq529wi87cysgdolp16t57hcdz9qa4k4b88miyy07karga4y300ekezzbjbn 26 \
5t9vz6i4on8ixep2tc9nhxow79ud72c6ppprebzhoujxmpjkugroqyspgqqb1c6se2gjlalm6sk7axwkj0xvxnob0d09b0c6xy57uqp6tj4 0 27 \
-ag1n8aa4w23x6teytovvpofihdfzbl8blgi27h1azcq6agvh370jd65wp2jalw2fx6q3z5q4pqijgprvqcbnuc8xyn61k4ymb9xggmddhdyruvgg00 \
hw7pqt5nyxj1rf1336wzmsc4ieixtaua6tz9ia726evalwsi0yy44c4dg6e3p55d7qr2x979ciypekxt530war0rarng8ojtpu398fzfr88d6b0q27 2ns61b @27,1 73crxhiw5r jk1282cfwhkw \
@18,1 28gi59ff9wxna4jif4 @11,1 8op163ib4g4z9oao1jguf9lnlgor1c1kw0 @u,1 5jbkm2f6g3kgmbhl9uqzqe8x3blfin7eek16npc0 @k,1 \
aqd896otesru7wlgnoi0jyj6rlfg5pvmew5ipxodpl0tf8qn5ncw02tiyqhgmzpb0re507s6g1e0o908fn3g3nshlr36uacdl34 @j,1 \
2vudvu1i472jh3uq3e9ni6y4c1hs0imgew9s14h6nyyukjerwevb0h8hltrf8dbw8dfc5weip2qwy49p4s8f9kw89q6pcwxg6ejrcc62qr4d1c @f,1 \
1abnl8xuo7ajx59x2ei3mbt9xl9w7v2yyh1sv4yv93b8aglqk2s2cv1hn3u2n5kf2pjavjfjh5e0o8ntaktvg289n3l3vwxu30w1m7ij7v4dy9ogs46jk00 \
bhzbq2gpoxfk27bpm33me7itits6lbm4cqldxgq18szmpiljocdx2w07mkcd6o8vxs4imis46fd5x1gexypc4jrtcqa46j7tsef9dtllb64np7kvot1af6dux \
r6vyepzd97u60wdihd83kofyeb3aibokw2w7w6kructxpgodv77611mx28jiyhrrva6pl2ivjcufniupawybbktso9s7xn689e1za7j7wvtws0nru3xao7j82ou0w 3 5 0 1 -chi9q9 @40,1 -1 0 \
-3rg44h 0 -1 @37,1 @pj,4 -af0rjn @c,1 2c896l 0 -1cq6gz 0 9i8hsd @c,1 9 p 5n29 @ce,3 @ci,2 hld 7ps 5h1a3v @c,1 -abyttx @k,1 -690giz 0 -6nqp1yblf89 \
c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 4tjoitdundjj6uhix 2sauw3gbav078m9ds 2wtc3xf2nakudswof \
@7,1 d0xtx1 @g,1 @c4,4 @ce,4 1 2 @a,4 1h 0 2g 2 9lav05 @c5,4 6 igtaj @3ab,4 1 deh0n @w,1 @cb,4 2m6oz @6w,2 20n00j @l,2 45j5f @6k,2 kql8v @6,2 fs32n 0 1 \
1kt3v @5o,1 7 81cuv @p1,2 gnlxx @l,2 gnm4j @1v9,d 3 @np,3 3 @o4,2 gjdgw5 @3ld,5 @oj,4 @3l1,j 13 @9t,l h @c,2 1njcf9 @9h,2 kl @9,2 @2sf,6 b @ct,5 @9t,d \
@9w,v h @1ct,9 @pg,4 0 @ns,4 e 0 1 14 0 1 6q 0 1 gjdgmu 0 1 11 0 @gh,4 @l,3 @38q,6 @1o7,12 2h7dad @3k,1 -253psv @37,1 ge5x 117lb4 d4pdh @6,1 1off5l @6,1 \
e08rp @4,1 33fz @11f,3 3n5bc c83iv1 i -484v9r7b 7jnyb5i8 r 489kvo2qcn 93j14n2he8 19 9ppsknp9vnvr3943no1d6ni3uiry2j ljdss9nra4ajhzas4kwfnddmsm2w1kw j \
qp2ekvll5euj 5spy59xmdpds s 3dcnscoj61gp8bah 12u04fj242wvo2rk 1a -inh22gp3zd9050boonoj9w5v7opeda6t53r gjq7ad4vgtm25ts75jgcbmrj0m8wpq7flz4 t \
26bfsy09re6r39lgpy1ct3 hhcgwyv07mt77m40qa2311 12 -304sm3lk54ddw8yyqdc afudd7zyv66ow9eyczt 1b 4yp2qyk1nrx00z0dcn01jsrdjn6asnq5qtmjd9wemz \
tsq6so1rz7dwhkq0o9ddyfng9cufjx9t7l0q14ivm8 1k -3lzebij2q1hdqtsukn4 @6,1 13 -1o48p7bs40jfzuv9q2apkly2jhc9hx1mg3k 16gqaa9pdhu7jzh8sfxhb9e7eggyh4acg09 1c \
e05xdimv2k4ic1qdpeuf2htriswfz85mtaf2pvfdynbq79s1qy88q wkkxic8jlvjd8owih2pjgznksfhi9o4ytpvk94o6jq0ppciozom09 1l 3qfq3s6uu90011uxw2mqgobs4g6gacjzsw \
e5krff8ghy2intqxhb5rr4qgthnhpfg5c3 23 -jg83wafus4nrqxhigyaypvx6xsyfn48s1s @9,1 1d 1o2dlx6thg6xbj6a3aj45slht1yl79j0hcbquupit2mcd60gyggu1hy0wv8d5bn \
42dqt5f0dlnb8ycy1wmxpcd1nevo0jt1n4u7c2ocm57gaasmvo68h3la5ekbn5s 1m -kdbxjjgei4nrtbhdrkp8i6inyl3sivdvmzr6o 31bkwhaabwz7s30c7wbxrzw7ecpl46lbwhmp35 24 \
-1jv53t3ami8of2l2xjshnflbghp715m01wigzk 0 1n 55zbctin6qjshj2fvpku9ums5c43vqroavlzjd8dp2ae9n9bo7jj6643owbwrn5z23tlki0lhxnuamzko8mxzdu6okjk \
cwc3appro1cm14maj2ihmrrgksjprrat5nv76ghwr2qfexlo1tap95lnhxp62a8bced90ksykwu07tzx7yivaepsnl7f 1w \
-9aa6icqnzlq81t744lxdyyjlk4pphxyrjj13fdweisao7macah9ba3s5rvnm1iglntkag75mipcogc20ow4r30brvke8 0 25 \
-oyuqhgcv21hetmjczk11mecw8daxlkatdhhcqt46x6vnhmvgka3pp09k95v13ngk0770nttpqr1tpo28zmz5s7q4g 0 1x \
-283n6rhapqojuvmdv2fjlvji54ekbdk3vqc66uin4faxx35ehfv4mlsza8fju0co5sw3l55mi2c5pyb3gmgr1vzd3jyw6fq642w8 \
2idi7cvyid8ri2y4wlapea2fxrnm7l8ko6n6yo1bloseueb9iynkv0dr7hjqhj7efaitqm7zmtcvarw0yaeoqrws587s0o2tvzqv 26 \
296z25bwryrozcd86gz206c8wq5ysyls5ekcxxclawy49568i8agtqkhb6t3i5ilbgqg7mfwrwvjbvde1pg2iv1b49znsu0pq77k 0 27 \
-n3v8prlb1zm96yfrf0saajzkp3eqfh0to45syiilhi895gg5lilsq83mjws8kif1b7pddl9aovounqkx3a9tyvvhsl4yrbgscggq1dhn28 \
13le477qqmqlfw3b4ttvf4w63988ondmk2jkb5g70xhwui6k6muaa0dx758r9trasgsd0bxbzijmw1nlkylhc2zyp14j2j96nvutd6tudih @1y,1 @23,1 4p2aqld6yv cmwfkg1g5r4 @18,1 \
tle048nwqtnkvlsmh34 @y,1 khvrrb6k40wgap2orjn8a5koobvtplbun7k 1lp4154fgael3tl6g62atrxzwkpi57h9a5az8nn ly2p9uxidflzshh0j4cmqz03upyaexfok4sl1w0 @q,1 \
7ekr2b94c3haksx9601ok90dk6qbmbxcx912hkp3vh0jhp9ixbw5v57ki7yga53byqo2k1k8vlqwuy7frxw88d1sbgmbk @j,1 \
wnxobkdyabp41fncb22x35tgbsrsx6yufg2g76u0ixnawmuv9gl37awjhvtw29t4a0qe713x3x2bru56ox38oxf2elx2qnaykbiixhc @f,1 \
2uzshy7ozaodpbnu9zbmhijljybunubq6vpjq0fj7gknoyazeaq037j9m296uyd1rmmhlyw410pambmxncwdz1uyspfadadp47uhqhohim6awao \
1qi3abiwy2xq7ulwz2rsrjykujderdo3rodkdx6nn3odaidxnkfiwzl9ecqbfr78eciv3v71hazya4b3weij0oleziekch0ufhqntkzivojh8dukor \
46eqat8zwm3f2aan9ktxiu0gx82p3wcsg28zsf5u53j4yt9piwsg7bmma0vyovr5nss7boqnpg9yfqvwsjwtkviu0as6pxyddws3ovcm7en4dbm281jg1s @c8,6 -2c896l 0 -4729nj 0 @4,1 \
@c8,7 1 0 -1scc01 0 7608lt @c8,b 20o9xx @i,1 @c8,1 0 @c8,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg 1mj5w3yxdstvt04x \
30mq4ef7r839oku8 1zxno8sw1aowtsq7 17gag5ropafph14w 9k3gry4x423jqh5 @7,1 4xwq8b @8o,1 @by,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0229Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0229Rows : Rows :=
  SourceModel.build half0229Geometry HalfCapacityData.lines
def half0229 : Input :=
  mkInput 76 1 .bound
    (11811194769182074425670415400958803533021864921264810132149740054168754079157 /
      72096212142709244807070038662306506887669920506512200000000000000000000000000)
    half0229Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0230Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0230Rows : Rows :=
  SourceModel.build half0230Geometry HalfCapacityData.lines
def half0230 : Input :=
  mkInput 76 2 .bound
    (8281069701241174301059220695544120647085883796823123288784587969651412303377051746121 /
      54072159864042165862099622951216456385509034605475598733719500000000000000000000000000)
    half0230Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0231Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0231Rows : Rows :=
  SourceModel.build half0231Geometry HalfCapacityData.lines
def half0231 : Input :=
  mkInput 77 0 .bound
    (14723410251110145517652030327002185599776769 / 71428571428571428500000000000000000000000000)
    half0231Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0232Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0232Rows : Rows :=
  SourceModel.build half0232Geometry HalfCapacityData.lines
def half0232 : Input :=
  mkInput 77 1 .bound
    (89906302473813801194389715616335294381003278908878162761175558599203894824611 /
      540721591070319336053025289967298801657524403798841500000000000000000000000000)
    half0232Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0233Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0233Rows : Rows :=
  SourceModel.build half0233Geometry HalfCapacityData.lines
def half0233 : Input :=
  mkInput 77 2 .bound
    (57636521549592206060949813307945362670293294688725551982307758812908118634971234705777 /
      360481058911140920467619073134781567880686930340812987337195000000000000000000000000000)
    half0233Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0234Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0234Rows : Rows :=
  SourceModel.build half0234Geometry HalfCapacityData.lines
def half0234 : Input :=
  mkInput 78 0 .bound
    (8899725371502883028884673794802052319303933 / 41666666791666666500000000000000000000000000)
    half0234Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0235Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0235Rows : Rows :=
  SourceModel.build half0235Geometry HalfCapacityData.lines
def half0235 : Input :=
  mkInput 78 1 .bound
    (170843633766158973346466001080857488546187190534452161526630867231996929017 /
      1150737134354904771405279396378597483235271439343500000000000000000000000000)
    half0235Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0236Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0236Rows : Rows :=
  SourceModel.build half0236Geometry HalfCapacityData.lines
def half0236 : Input :=
  mkInput 78 2 .bound
    (4154307871154811581324935854001876395480029083048226295706155274947518911811 /
      30591505954321574782761414719793994677948274619667500000000000000000000000000)
    half0236Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0237Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0237Rows : Rows :=
  SourceModel.build half0237Geometry HalfCapacityData.lines
def half0237 : Input :=
  mkInput 79 0 .bound
    (107568075651317747004802737324366489 / 499999999000000000000000000000000000)
    half0237Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0238Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0238Rows : Rows :=
  SourceModel.build half0238Geometry HalfCapacityData.lines
def half0238 : Input :=
  mkInput 79 1 .bound
    (4224109006017143355280208386282058197716439140738089104292565982647303 / 27226440435478403734049677770865044117699185000000000000000000000000000)
    half0238Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0239Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0239Rows : Rows :=
  SourceModel.build half0239Geometry HalfCapacityData.lines
def half0239 : Input :=
  mkInput 79 2 .bound
    (50420506849283754554440147152833665345883469475340834564666711261082379471357 /
      340330503741827519458220738757708190792174555143800937500000000000000000000000)
    half0239Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0240Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0240Rows : Rows :=
  SourceModel.build half0240Geometry HalfCapacityData.lines
def half0240 : Input :=
  mkInput 80 0 .bound
    (26803172473212452665258386057898420297080679 / 124999999125000001500000000000000000000000000)
    half0240Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0241Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0241Rows : Rows :=
  SourceModel.build half0241Geometry HalfCapacityData.lines
def half0241 : Input :=
  mkInput 80 1 .bound
    (86135665756504858039578397437130434982188745316434973805280632173534396839113 /
      544528805986924031133153182012333105267479288230081500000000000000000000000000)
    half0241Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0242Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0242Rows : Rows :=
  SourceModel.build half0242Geometry HalfCapacityData.lines
def half0242 : Input :=
  mkInput 80 2 .bound
    (572922039427709306054927592334027652693560007720826817794003500966368075201072204819 /
      3823938232818382111150648040676707199689574637859950126777500000000000000000000000000)
    half0242Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0243Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0243Rows : Rows :=
  SourceModel.build half0243Geometry HalfCapacityData.lines
def half0243 : Input :=
  mkInput 81 0 .bound
    (468200820540896683649458929761303844140166542644458036464407669528455857727901 /
      2458447097938520925206818542475970837394538844525703750000000000000000000000000)
    half0243Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0244Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0244Rows : Rows :=
  SourceModel.build half0244Geometry HalfCapacityData.lines
def half0244 : Input :=
  mkInput 81 1 .bound
    (1965845933888293537342170856044982682400157856718078657433252521501566341 / 11125504613276368930394361242839567363147959225468750000000000000000000000)
    half0244Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0229, half0229Geometry⟩,
  ⟨half0230, half0230Geometry⟩,
  ⟨half0231, half0231Geometry⟩,
  ⟨half0232, half0232Geometry⟩,
  ⟨half0233, half0233Geometry⟩,
  ⟨half0234, half0234Geometry⟩,
  ⟨half0235, half0235Geometry⟩,
  ⟨half0236, half0236Geometry⟩,
  ⟨half0237, half0237Geometry⟩,
  ⟨half0238, half0238Geometry⟩,
  ⟨half0239, half0239Geometry⟩,
  ⟨half0240, half0240Geometry⟩,
  ⟨half0241, half0241Geometry⟩,
  ⟨half0242, half0242Geometry⟩,
  ⟨half0243, half0243Geometry⟩,
  ⟨half0244, half0244Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0229_accepted : GramData.Row.Accepts ⟨half0229, half0229Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0229_check : half0229.check = true := half0229_accepted.1
theorem half0229_source_check : SourceModel.check half0229Geometry HalfCapacityData.lines half0229Rows = true := half0229_accepted.2.1
theorem half0229_box_check : SourceModel.checkBox half0229Geometry half0229 = true := half0229_accepted.2.2.1
theorem half0229_geometry_check : SourceModel.checkGeometry half0229Geometry = true := half0229_accepted.2.2.2.1
theorem half0229_role_check : RoleBinding.checkInput PartitionData.boxes half0229 = true := half0229_accepted.2.2.2.2
theorem half0229_source_rows : half0229Rows = SourceModel.build half0229Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0229_source_check

private theorem half0230_accepted : GramData.Row.Accepts ⟨half0230, half0230Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0230_check : half0230.check = true := half0230_accepted.1
theorem half0230_source_check : SourceModel.check half0230Geometry HalfCapacityData.lines half0230Rows = true := half0230_accepted.2.1
theorem half0230_box_check : SourceModel.checkBox half0230Geometry half0230 = true := half0230_accepted.2.2.1
theorem half0230_geometry_check : SourceModel.checkGeometry half0230Geometry = true := half0230_accepted.2.2.2.1
theorem half0230_role_check : RoleBinding.checkInput PartitionData.boxes half0230 = true := half0230_accepted.2.2.2.2
theorem half0230_source_rows : half0230Rows = SourceModel.build half0230Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0230_source_check

private theorem half0231_accepted : GramData.Row.Accepts ⟨half0231, half0231Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0231_check : half0231.check = true := half0231_accepted.1
theorem half0231_source_check : SourceModel.check half0231Geometry HalfCapacityData.lines half0231Rows = true := half0231_accepted.2.1
theorem half0231_box_check : SourceModel.checkBox half0231Geometry half0231 = true := half0231_accepted.2.2.1
theorem half0231_geometry_check : SourceModel.checkGeometry half0231Geometry = true := half0231_accepted.2.2.2.1
theorem half0231_role_check : RoleBinding.checkInput PartitionData.boxes half0231 = true := half0231_accepted.2.2.2.2
theorem half0231_source_rows : half0231Rows = SourceModel.build half0231Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0231_source_check

private theorem half0232_accepted : GramData.Row.Accepts ⟨half0232, half0232Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0232_check : half0232.check = true := half0232_accepted.1
theorem half0232_source_check : SourceModel.check half0232Geometry HalfCapacityData.lines half0232Rows = true := half0232_accepted.2.1
theorem half0232_box_check : SourceModel.checkBox half0232Geometry half0232 = true := half0232_accepted.2.2.1
theorem half0232_geometry_check : SourceModel.checkGeometry half0232Geometry = true := half0232_accepted.2.2.2.1
theorem half0232_role_check : RoleBinding.checkInput PartitionData.boxes half0232 = true := half0232_accepted.2.2.2.2
theorem half0232_source_rows : half0232Rows = SourceModel.build half0232Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0232_source_check

private theorem half0233_accepted : GramData.Row.Accepts ⟨half0233, half0233Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0233_check : half0233.check = true := half0233_accepted.1
theorem half0233_source_check : SourceModel.check half0233Geometry HalfCapacityData.lines half0233Rows = true := half0233_accepted.2.1
theorem half0233_box_check : SourceModel.checkBox half0233Geometry half0233 = true := half0233_accepted.2.2.1
theorem half0233_geometry_check : SourceModel.checkGeometry half0233Geometry = true := half0233_accepted.2.2.2.1
theorem half0233_role_check : RoleBinding.checkInput PartitionData.boxes half0233 = true := half0233_accepted.2.2.2.2
theorem half0233_source_rows : half0233Rows = SourceModel.build half0233Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0233_source_check

private theorem half0234_accepted : GramData.Row.Accepts ⟨half0234, half0234Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0234_check : half0234.check = true := half0234_accepted.1
theorem half0234_source_check : SourceModel.check half0234Geometry HalfCapacityData.lines half0234Rows = true := half0234_accepted.2.1
theorem half0234_box_check : SourceModel.checkBox half0234Geometry half0234 = true := half0234_accepted.2.2.1
theorem half0234_geometry_check : SourceModel.checkGeometry half0234Geometry = true := half0234_accepted.2.2.2.1
theorem half0234_role_check : RoleBinding.checkInput PartitionData.boxes half0234 = true := half0234_accepted.2.2.2.2
theorem half0234_source_rows : half0234Rows = SourceModel.build half0234Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0234_source_check

private theorem half0235_accepted : GramData.Row.Accepts ⟨half0235, half0235Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0235_check : half0235.check = true := half0235_accepted.1
theorem half0235_source_check : SourceModel.check half0235Geometry HalfCapacityData.lines half0235Rows = true := half0235_accepted.2.1
theorem half0235_box_check : SourceModel.checkBox half0235Geometry half0235 = true := half0235_accepted.2.2.1
theorem half0235_geometry_check : SourceModel.checkGeometry half0235Geometry = true := half0235_accepted.2.2.2.1
theorem half0235_role_check : RoleBinding.checkInput PartitionData.boxes half0235 = true := half0235_accepted.2.2.2.2
theorem half0235_source_rows : half0235Rows = SourceModel.build half0235Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0235_source_check

private theorem half0236_accepted : GramData.Row.Accepts ⟨half0236, half0236Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0236_check : half0236.check = true := half0236_accepted.1
theorem half0236_source_check : SourceModel.check half0236Geometry HalfCapacityData.lines half0236Rows = true := half0236_accepted.2.1
theorem half0236_box_check : SourceModel.checkBox half0236Geometry half0236 = true := half0236_accepted.2.2.1
theorem half0236_geometry_check : SourceModel.checkGeometry half0236Geometry = true := half0236_accepted.2.2.2.1
theorem half0236_role_check : RoleBinding.checkInput PartitionData.boxes half0236 = true := half0236_accepted.2.2.2.2
theorem half0236_source_rows : half0236Rows = SourceModel.build half0236Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0236_source_check

private theorem half0237_accepted : GramData.Row.Accepts ⟨half0237, half0237Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0237_check : half0237.check = true := half0237_accepted.1
theorem half0237_source_check : SourceModel.check half0237Geometry HalfCapacityData.lines half0237Rows = true := half0237_accepted.2.1
theorem half0237_box_check : SourceModel.checkBox half0237Geometry half0237 = true := half0237_accepted.2.2.1
theorem half0237_geometry_check : SourceModel.checkGeometry half0237Geometry = true := half0237_accepted.2.2.2.1
theorem half0237_role_check : RoleBinding.checkInput PartitionData.boxes half0237 = true := half0237_accepted.2.2.2.2
theorem half0237_source_rows : half0237Rows = SourceModel.build half0237Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0237_source_check

private theorem half0238_accepted : GramData.Row.Accepts ⟨half0238, half0238Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0238_check : half0238.check = true := half0238_accepted.1
theorem half0238_source_check : SourceModel.check half0238Geometry HalfCapacityData.lines half0238Rows = true := half0238_accepted.2.1
theorem half0238_box_check : SourceModel.checkBox half0238Geometry half0238 = true := half0238_accepted.2.2.1
theorem half0238_geometry_check : SourceModel.checkGeometry half0238Geometry = true := half0238_accepted.2.2.2.1
theorem half0238_role_check : RoleBinding.checkInput PartitionData.boxes half0238 = true := half0238_accepted.2.2.2.2
theorem half0238_source_rows : half0238Rows = SourceModel.build half0238Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0238_source_check

private theorem half0239_accepted : GramData.Row.Accepts ⟨half0239, half0239Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0239_check : half0239.check = true := half0239_accepted.1
theorem half0239_source_check : SourceModel.check half0239Geometry HalfCapacityData.lines half0239Rows = true := half0239_accepted.2.1
theorem half0239_box_check : SourceModel.checkBox half0239Geometry half0239 = true := half0239_accepted.2.2.1
theorem half0239_geometry_check : SourceModel.checkGeometry half0239Geometry = true := half0239_accepted.2.2.2.1
theorem half0239_role_check : RoleBinding.checkInput PartitionData.boxes half0239 = true := half0239_accepted.2.2.2.2
theorem half0239_source_rows : half0239Rows = SourceModel.build half0239Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0239_source_check

private theorem half0240_accepted : GramData.Row.Accepts ⟨half0240, half0240Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0240_check : half0240.check = true := half0240_accepted.1
theorem half0240_source_check : SourceModel.check half0240Geometry HalfCapacityData.lines half0240Rows = true := half0240_accepted.2.1
theorem half0240_box_check : SourceModel.checkBox half0240Geometry half0240 = true := half0240_accepted.2.2.1
theorem half0240_geometry_check : SourceModel.checkGeometry half0240Geometry = true := half0240_accepted.2.2.2.1
theorem half0240_role_check : RoleBinding.checkInput PartitionData.boxes half0240 = true := half0240_accepted.2.2.2.2
theorem half0240_source_rows : half0240Rows = SourceModel.build half0240Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0240_source_check

private theorem half0241_accepted : GramData.Row.Accepts ⟨half0241, half0241Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0241_check : half0241.check = true := half0241_accepted.1
theorem half0241_source_check : SourceModel.check half0241Geometry HalfCapacityData.lines half0241Rows = true := half0241_accepted.2.1
theorem half0241_box_check : SourceModel.checkBox half0241Geometry half0241 = true := half0241_accepted.2.2.1
theorem half0241_geometry_check : SourceModel.checkGeometry half0241Geometry = true := half0241_accepted.2.2.2.1
theorem half0241_role_check : RoleBinding.checkInput PartitionData.boxes half0241 = true := half0241_accepted.2.2.2.2
theorem half0241_source_rows : half0241Rows = SourceModel.build half0241Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0241_source_check

private theorem half0242_accepted : GramData.Row.Accepts ⟨half0242, half0242Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0242_check : half0242.check = true := half0242_accepted.1
theorem half0242_source_check : SourceModel.check half0242Geometry HalfCapacityData.lines half0242Rows = true := half0242_accepted.2.1
theorem half0242_box_check : SourceModel.checkBox half0242Geometry half0242 = true := half0242_accepted.2.2.1
theorem half0242_geometry_check : SourceModel.checkGeometry half0242Geometry = true := half0242_accepted.2.2.2.1
theorem half0242_role_check : RoleBinding.checkInput PartitionData.boxes half0242 = true := half0242_accepted.2.2.2.2
theorem half0242_source_rows : half0242Rows = SourceModel.build half0242Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0242_source_check

private theorem half0243_accepted : GramData.Row.Accepts ⟨half0243, half0243Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0243_check : half0243.check = true := half0243_accepted.1
theorem half0243_source_check : SourceModel.check half0243Geometry HalfCapacityData.lines half0243Rows = true := half0243_accepted.2.1
theorem half0243_box_check : SourceModel.checkBox half0243Geometry half0243 = true := half0243_accepted.2.2.1
theorem half0243_geometry_check : SourceModel.checkGeometry half0243Geometry = true := half0243_accepted.2.2.2.1
theorem half0243_role_check : RoleBinding.checkInput PartitionData.boxes half0243 = true := half0243_accepted.2.2.2.2
theorem half0243_source_rows : half0243Rows = SourceModel.build half0243Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0243_source_check

private theorem half0244_accepted : GramData.Row.Accepts ⟨half0244, half0244Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0244_check : half0244.check = true := half0244_accepted.1
theorem half0244_source_check : SourceModel.check half0244Geometry HalfCapacityData.lines half0244Rows = true := half0244_accepted.2.1
theorem half0244_box_check : SourceModel.checkBox half0244Geometry half0244 = true := half0244_accepted.2.2.1
theorem half0244_geometry_check : SourceModel.checkGeometry half0244Geometry = true := half0244_accepted.2.2.2.1
theorem half0244_role_check : RoleBinding.checkInput PartitionData.boxes half0244 = true := half0244_accepted.2.2.2.2
theorem half0244_source_rows : half0244Rows = SourceModel.build half0244Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0244_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0229_check, half0230_check, half0231_check, half0232_check, half0233_check, half0234_check, half0235_check, half0236_check, half0237_check,
    half0238_check, half0239_check, half0240_check, half0241_check, half0242_check, half0243_check, half0244_check]

end DiskCovering.N19.Hexagon.GramData.Block013
