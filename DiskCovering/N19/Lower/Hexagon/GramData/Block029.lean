module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block029
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨6519, String.intercalate " " [
  "g 97 b4 18d 18g 1h 2s 7v 8w 5v 5k 31 0 22 2 q4j1ix gjdgxs 1 1 5yc1s 4 3 89oqgw 2 33sw85 44ud8g @9,3 6 qf2t 117lb4 @f,4 24323 3b2ozk 1 bhs0d @f,2 eah3 \
ntc74 1 655cl @6,2 qlmgx @x,2 qlmjp 0 7 4vd5l @x,1 4 2iqtht @9,2 wnjd @r,2 1 0 1 @3,8 4 1 gjdgxo 1 1 89oqgu 1 2 44ud8f 1 2nb4np @9,2 3h0l28 @6,2 d @6,2 5 \
@o,3 5ighn8 @l,4 @r,4 @16,a z 1 gjdgxn @9,4 2 0 1 3 0 1 7 0 1 5 3b2ozj 1 63pu2 @i,2 gd9r0w 0 1 s @l,3 @c,2 @r,3 3 @f,2 @u,3 @3,3 @1i,b @3,c m @29,7 @2i,2 \
7 @9,2 z 0 1 gjdgup 0 1 h @c,2 5 0 1 5 @o,3 @36,j @3,6 tqeeln @4z,1 -1s8ms9 0 4bvnpz 0 ugmlz @58,1 bybz bwo3k a9ktx @a,1 -45d5v 0 q 9 @c,1 1siag6w i \
-1j7qkt28r 27n0wfm68 r ct1vwsw84bt xc78mjg6a9s 10 44qnr7a0r 2o0kulprv28 19 3rx212yjtvcepygw0y5tz50j5zmvtii19 ihyo86spfzjfvjx0jqy9b3jxpijykoag3k j \
aduthgr97vlnot 2ly371j5w0405c s 3zwkuu5rzcqzwtwrd 13btgl8l35q1cddio 11 -a8u0sxouentn97et 26nmx6h66bg2oqr1c 1a -2h82ki6rmbf55nrljyz7aquslsb0iehhr18ei0p \
79v8y2fhsfb105obrwsdwdxj16azkrjwta3i3gg t com5604elifekpdf27syum gahfj0ke2in8m7hzlyx00ekp 12 -ozxx8cn6r98kqbtzo1mwkcy 0 1b \
oyls8cu5dzl4x9l5nk62hf8yi8s4uszwoeu5188cw5yodx 29cu2zanno47wx0urof0npnuv0y6xtfruv7pi2pue1gogz8 1k -444e9rfhlpttburnorpxc 9q8vg87po6te3q3qd9xu5 13 \
-711r48w9gg3qtdmd5m9yvwx56790s4u8184 9ep9f5swm7t3yyykz784z0cs7n8yz26z6jah 1c 8vc5m9254ho6nrwbvukeute4ho5hutob6h12344rfia36atdknsmj7uq0 \
c2xvs7lrdmc20cr2k5izg681er115ksvodyb3sci2oeroul8uneercanz 1l ac2jc6lm8uhafjdd06867t22rctzhnnzsw @6,1 23 -8vmp6qh36a2imlw6nf1oxqh6cbwjlg7347wg 0 1d \
-8s5mzsvshl0o65w93piz1hd6v4ad952ornnx3c4sy11bwrgcw5c823pnv3s6ee8esy4al 18gs0ulsieu0zdubmvpl3jhbl5k7hgknk9uyb2exnvn6n0a5b3mm73tvr7nws1ez5qpaya 1m \
-pu9i3zfegzsoydoqq1cq9wlrz9uc6k7el7xcd1z6p3fddw ht3feoii75nufq58xn5knhu2ijbpl9nu7xcugfcyrv9h6id 24 -8f0wk0fqy4gvxwrje4lwl9upp93wr2jrh937hcpif1g05s 0 1n \
17bzizwgt7n2hxghiwzw4gu0vguvrbpgonx74z3ks3tsk6exiv1vpaonhru3xu9xc6d3az0xyixuzyy1nolktl8wxkckshwtmztjybjaps \
2zapmvoedtap9n3dzkoj64srogit41h50q2ymngyrfiopqfk0iz4vuvnl8d3lwcqi5vb97whsfowoqlckwh8buly5vt6per20v0146gzuf 1w \
-25q8qajx4572aywkar8328hk5xljn1qz2z8eexv5vy3f6elzac5hzvh3xq1jel9w8lwrm4l8jrdou82itagtgbcjb8yul043q2jtujdq0w 0 25 \
-b4qfk8a5lriwxop2ty250rohg06239df0lf7pos3rs08ne5os18teh7rt9xgaz26n01t5mxdyh0qak9j1fx1hc3cgtmz9jt8ppu61og \
8xw4wn175fw3sxa5yq1lieeb1dkfc4ff268vvyewaak257ao1kxenkmyrp3atp27ihlxrnphdb2q27s1qpfozjtuhnfk48962l03cjezj9 1x \
-1e3uf6njtry19tqvinkznul48hm7auybyty09dj8k3p6u5fzs0zb3cvmntfgqnm8a4mg9nhcloufj2iqt8aq0jdzmculmlraafhl6v5qxxpx2dadu \
1oe9rofaqcl9xsj94vdhzwa4l9dhd2rtarmjc3pcdq21bqc9seek3agzslwopatp3fes4fdd9y7aelqrp8f4dux1c43fopuf85adi8p41lis84bg1 26 \
1i8qxcwpz65pv07e6le5hl2hynbs5v8ltvlaji9ev9s1ye10ep6hgwywcoq09x2v8uey06u6rduyflh6wkufbxmkqf5fulx410iyq9614rx12o7b4 0 27 \
-1haq3qkfnfc92d7hvw9nv1gstd8fkby478r7puo30l63n12ia34cepjjssgd99l5ayvj7zffdyeew8qwsbp9ltv8xquqf9gxffw08jbyqaqgfikx59zw65fk \
2pkkt8mh6doyrdyvz798qnusp26f45trygf4eal8v96cqkktbma83dnamiqdfvgu704rvuzywwjh4t1fwfpxnl043pe2jmd8hwnn8jvc9yvw0by24io25ujf 82ab0v @7w,1 243hpi5sw1j3 \
1n9ovc2kr69ds @18,1 1ha5s7iobg6hd5sn7a3x1c @11,1 4rwnlnkebinb6hfekq9ek0q60u8dr4runhqm8 @u,1 6252u0oulxx2nlpa6oom9ynywqmrn10i60hul8xbdv2986ps @k,1 \
4cy1uynbec3ls8x4jnu4393snkj5jurhezqkqx8onttnlkk9nesgtmaxknkkqvfqhw9xs4pp0aygbl97d881kr5pwicmjwiftbyru3imnsw @j,1 \
r68hnus4y0ee49018srolizxhsaphtahsmrqr7vngso1bh9tb5gesb360667kt2mruj0q17yippkslo3acasvf5g7qgmu0j4i2mbp2r3l0v0vzprgb9c \
wiuxqvhq4kbl4nmnqf2wvy9kcq51dxxbhh1grj2yf248uuxrvfep4jrji8shahm2c1lambzmyuhplohat8n7v01d8goujgetyvvqumg3bmmo3zcpi80py6h \
2jrth9bhakx6a0envd163g6o0wcdo3thsbja38meee1ni3xpbpwc6piav3x1iozcna3gu1mc4hw2n0fanm93tys8zoim8ttqnpwa6ejrknbn646gkhncc9zsfshs \
ynztobansh8yu92rrmm8go9ta4y45fofcnyo66gban23pcyvyc481q5qk7zdptsrmdv9hd0t04l3uxf2pmvpdyekfxfzmmx51rihd4nup4ecgsp6mfd7xbxcr7j9up \
2ad7oq14lvmi2752jxwttbh8vzu37e4ys345aftn0rule4a907wttaulfatjl9tvuck2lacrz3zy8gvsvab2f7nnt4rzulwb74cm3lyokve7th4b488iw444n0b7hv2yk1s 97 b4 0 1 -cc8hh \
bwo3k -2fmbep @33,1 -2vnidp @31,1 b6vqx @8x,1 7v 8w 0 1 -7xbx0n @a,1 -1jocmj 0 -ijsd1 0 5z2wez @e,1 2cjd 3fgg 1inwp 1ivb4 0 1 1psp 270g ycp uv4 653p5 \
@9r,1 -7ktrut @k,1 -3a207f @1k,1 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 \
beqa3vk4t2i5mlsqd 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg n9960p @u,1 @ay,4 kx m8 @6,2 2j 5k @bc,2 @8,2 1b 2s 1o 2 3s22qp @10,1 @at,4 il0e3 \
@b8,2 3p3xqt @ab,2 erap @1a,1 7 @c,3 8mrln @9,2 381hh 22f6m8 1 8szn tro8w 1 1pa3f @6,2 anyrh @u,2 anz79 0 b 2532xl @i,2 12jlgd @x,2 1uer ilsnk 2 @u,2 \
@6n,9 b @9z,6 3 0 1 b 0 1 gjdguz 0 1 1s @a5,5 @f,3 @9k,e 12 @c,9 @o,4 @an,2 e @1i,2 1m67cp 0 1 ex79jb 0 1 j 0 1 6 @1c,j @3,3 l 1 gjdgxp @l,4 @u,3 13qexv \
0 1 ffn1z7 @2f,8 @x,b 83re9p @3z,1 -ew9yp @6r,1 -1q04mv @4,1 m6ex1 @42,1 emjy3 @4,1 95049 0 -3nicz @6,1 k 9 @c,1 khoyek i -91reyawv cnd6kjgg r \
30gwf6ny5c9r 9ew3hq8qmznk j 43h6r2r07 1ym4zdv4kg s -1cl9vcn3f2ckz 1gjwk6y2aynojk t lqsflubrxxac73mtdsnv vv3ua184979j7rffe23k 12 -hpk7ucf7canwqzuo \
45ur8gqaojarjlt8b 1k -v81f9wv4zlobpb7k 0 13 f7x6c5tb1qztnmwr4ez8coigi4ts505c 13j31u80dg1phwl3jloisc2e8dt3f2crrz 1l 8u0enn5s3heh7dq1i0fjd3t4k59e4j8xs 0 23 \
-edjkwgeep71d3y5vatotzv1mqb7kgcjy8 0 1d -1ucojfm7o7b8sjvyzk2mudphght65om40dm470j 6jo20bjj9oi5ztqkv8xirll7s7zwz69x3ofmzcr 1m \
-1novpi5l7rl80vemr8usyq616lcvipevijfke8 fplqf63on8essdrshe8g8n0ioj6zy0nt1mn4r9 24 5nep3komf1foh6p8w0s9gnu48d4aq5xcn0r28 0 1n \
-qu5a3gzekc9zr99crwu96cnvt2969w0r7hv2ed4d1c rp12k03adb5wq43prwtreysr5o10b1fyypqopsdpvrn 1w -b55ugau666yfa3es5cmkvhs2dqvoa3480vbdurutak9 0 25 \
-22nq3xiz6ln61p1ufuantqdu96sadnvryp2ylb1fxxx 51a0gq755oxsuxh1ew5eswibhe6q8jwcwhrrei91fle 1x -xg8tmwe8o1g7p1s77i7wdo18bdnhjfm3nvx32srgsmky49x8tscpq \
104it91jyjw5n57ptgg0wnq4ns5z6011sbl3h3pdj53vba287fhur7 26 12j3dmeu7pyx45ovwozwe86hfqsuw21sfl4mwskvdijqd18wr52jgg 0 27 \
-1s08zllw01l5oh1fn2hfq0fqninrlne00zuj5879qqg8hcey8m5u75kdjdags 313doe1pwzbcq0jnxkfg1zm5a1rdnd29dl4nm57bs24xj4pud5g6v0og9mc8l 54f8ln @1r,1 36e9ifzb \
its6zghh9zb4 @18,1 k0w1t8pseh8r4zqbk @14,1 8avha8txngujqorz1kn5h5zzoo2eqh0e0w 1b4t79ib1xp8ed5bdg6pcpx1k1lkzu1zf4vxe9r \
pf9b33vo6hc7hozlat5hm63kh0ew9a05i9fupz4 @q,1 dj6ugz9lbb4a6alp5hphrjh4h49c26s01nqdflr835c0 @j,1 2x7hd1r17cmwzypgin1ptkbuz7mjmjnmn15o43wlfibgaqjzwjih8u8 \
@f,1 7mgrdx37nn6qxhzuqs6cd1fqcmxbuiw8zlb9dh3tcl04ygdo5n4h3l1mqsllxhxq8 1a34ep8jrvbqus0l10hwzxngabv8iiv7w7hwo8d6gv8c9chg41dhj3hqbysb1rgj1h0z \
2vlsrerxm3is5kihjzhzr1hrmy75snjdveo57qaf6xa2lx3gr4p7gjg72pblp9d43qongqio kx m8 0 1 -3tm87p @7c,1 2qnus5 @2j,1 iah1r 0 jc08t 1njchs @84,2 0 1 -e1mkzz @a,1 \
7tf6r tro8w g9ptf @33,1 2fbyy1 @i,1 c5i9 dpts @9g,2 1z0xyp @c,1 @9o,2 @8,2 r6zx 2bq2y -3tcxsx @e,1 -6lyl9n @1k,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 \
123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 7mg25gqw0tg7q6wdd 549m2c942qd9avbi8 pw5sillrohzracxp @7,1 pyotfp @o,1 @9a,4 @9k,4 \
1h 2s @a,4 31 5k 1x 2 9kwm6x @9k,5 1 @q,1 2 ee5nd evu4g @9,3 6 f6m1n @l7,5 dkhut @6,2 10c4bd 0 1 y6jn @2h,1 1 2l8z5 0 1 33zk1 0 1 7ryxb @a8,2 5eqwv @ks,2 \
2gg3j1 @l,2 2gfsbh 0 4 @9n,b 5 @gv,7 @h7,2 3 0 1 3t @ha,2 44ud67 @kv,2 4 0 @hp,r w @c,a @u,3 2r88tm 1 j @x,2 2af6md @16,2 9o3x0d @6,2 d @mp,5 @23,6 @ja,n \
n @9,6 5 0 1 h @10,2 89oqfp @10,3 1dm4et 1 1 @1f,3 @9,3 @o,3 @1c,a 44wfd 2dqf4 -2fuxh ntc74 4goq6x @4o,1 29emf ntc74 a01ud @4v,1 25zqd @7g,1 -6pi4d @8,1 \
q 9 @c,1 1qcykem i -mxszcu6f 12hs05gow r bq8o0pjfucr ps6s77qr0xs 10 ggfx8bt0j snbjc0lq11j4 19 412hscnyimj463s1pz1ub8l3j9qdgv7yr \
hvsc791d4flsquoxbweqdncnumgxjpnksg j 1ia1n77agvfxid fg80rmic2ypi8 s 15f33q55yqpa5epg9 ack0ay49cc50wrwg 11 -1y2ma7vq20yhjn40h bhy8c5wqdphl0f01s 1a \
-2kflo4tsgnk3ajimhge0uu4zhzt9wv03fdg56fd 76ei8z4cqir3msntr81z6d9mronvftnezzwbuv4 t -5wrhg02mjatt11m71czsh9 seocknknq9t45kzl61elx34 12 \
-51jy57u4otda4wol4fpchld 1ktcp5b5bgjm8b5z6c2t7u68 1b 4cmzkqoizofm28vr0kj0vlffm345hmcnxjmu9ib9si28l b2zswc4hq1ndko16ov2cwvd66rj98h7suj0bqcreq0g4s 1k \
-lnr81zflyo4hwh6xd8g 1bppburnxqyque4a5x3v 13 fbq2e909wpufti4sy04i8x69pcgnbml75zv 50tt9ji46c5oicxbkb5ip9s9q3i7k0j9lpda 1c \
2tfpw05yxqtcrwhnzpftkjonvorm35681mctegs6492968t2krtgbetu0 4ijo1zng0p6ur60m9eu9zhung51o1x15ynlxx0zpnn68amw3dvkh9m717 1l \
-31m8zrkac532m73q9wh0vo4fw8i4jdm2o0 i2zbr5etfm61u3byfijvbs0z0cmcsuq5rqj 23 -f8cj416o876jpgw74tbfokn3sx7ycufbdhc 0 1d \
-50w591zfcljy9n3ydb2qlo0p0klpj2rf7o8o4xkmks3cqqd6c1inz5tzksdvvdg4kjzmma k5edxdc9pf73un82mr4icgtsmzy6pt85w28icy3r4b0ct9x5egzuvr2k8u4v1s0lpvdm4v 1m \
-w4i9q7kf2czpid447nlb8vbe2ajfwyjch24wp7kbqhntsvk g51314hvw6i1elzwf6hn8j167q31dixpcx8kf4owv7kf26vn 24 w3kvvi91euo14a4z58nlhtv1jpy0gh6aipri99oyo78y7pc 0 1n \
38xt8xf3b4bicgv0p6vxp9je5e5aqrfdacdfixlkjz8ys5a26hmp80cm9b4s8k06jx2d2ad3ohwrirfls5cq7f4kqddhgl7undzwg2xbw1s \
8v19jyojiav0lr1oig0oudc34x7jont7hxlrau0kz1mupohl587fqdkkrgfrtr8i9vq7100xzjczvxf0qcpfnx2a6364p4e8qu35gk5wvs5 1w \
-66s6l12aboyizhvj831gaifrwypxgs6nsdwo81bsvlgfqfoex34fgml4rn3ftod3j2wg8i4ru6yavod3fcelz776fuqsgry5ct5gb70nabk 0 25 \
-a2svkf6zuacl93benaukck9p3yld5ymd3c6ou3073mpbf6ginfykyw7klsf3xxco0265uimtymck4fpdw6gh67j2vzr61as7lzsx9atc 0 1x \
-1lkgxtstl3gnijs4jjq03cpp8jo6b6kgpya8ao9oc57xziyzanvzep19ec0bc1g2layv5yisb4xoi30rswq3tk1edu0pdgyrca7ovkwuyjvxj4w793o \
1vcy30qjjh3jxk55ac53ln21fei0s2pnwt8ajy6vrt7l59f9gvgjmbm8gjxwh1f7el4b97l4howo1q9rwh4ghkyjjcg2ssauqwjpfhb03gs5l6zrdxt 26 \
1q1oozdz75lr39tdk45nekftttr3g41d14ncoaqbeuihwl6ayh1wjaupfwtv4q8tb6xfhyv5a47nytnln3c1ykeravk53cgc7elc57cduanc8c280c0 0 27 \
-bpjkf7ctxhn0oxpg7tkzt2iy59rgov0mqzmfadtegchitpnbfktkmh2822ywo3zy2g9f1xig24al8267g8cod0br6e7a6qeh5bt51rxkmng18g1fe7rposl8g \
klnydxud0w0yx0awq4hlj88crobu9vsx6atk1kscrr8zuwsaa1ncvv6tiz4c7rrqlty8hlmkwuaua13thhsavuga4tmxeulo70p87k2iaruymb9dt2e3ofr4v v6ha7b @29,1 2338qrp5la33 \
1lan2o17g2328 @18,1 9uw9f4bptrz4he706vb4 @11,1 6nt4mh0y45x8g6g3e59e30cqr5jmub5y0bgg @u,1 4lmvno1mreux21zsgilkerx57erzfwurcqai59ekzv4hq835s @q,1 \
3y8outknktt3fmxad7a7rmi6mb0uq6tuk39s04b2p3zz2wcxvz05l88qw2cvz28naiy5sst05b2rvwmnyabehvz1l63tqdbk4lo8avg5h3b4 @j,1 \
xnxtwtlkzvovgpfwtgz7scmtb9xzh7npxhi9u3uztasj80teq0lnvy93shll404mgpbk9e9fao8m6i8hlhcai1ejwctftp399jlayhtnm7eiqhiw8pwoao \
1pszv5tj32o2wr0wq6dgslop2b0zitneriwgo4qd2b9qzkqcuu4y2nlkgkxd0nbb7thupgsvqqiwiu3bgghcwnjcuegws8jt0l23omo7iwbkvuxs5f76b1b9el \
4ql7ay6skjzz43e6nopm5kf3u904ctrg3um5ue9xjn3p6peuyvryd66z677ykmbcaxecotrs1nlw1i3yhnixqp0wyu1wyg44znt1sqqheg6k0chzil8vg1l9ihxcsg \
x6gaknh2mvi3q5u3r7v1gw51av3xhed4brz72roiyfaemtl589uggrdhk09135bnoh15q331sz3y0a70duum130h8txgc27co6z91982bjnzmrr5o6dgpemfm0vh4k9p \
269evcixjc08yjipmhoe0dujeoav40qyncthc0wuac2htuzs8f47h0xm4bbcuf6tln7hvnxuqxamixghqdpvf2n7auo5ih1c61ukh3lzelli0ujmcr80gt2qh93pp73hzo7pc @at,6 -7tf6r tro8w \
-w2kcl @q,1 d5zfp @33,1 @at,6 -2qnus5 0 7qvx7 @g,1 65tqij @6,1 @at,4 0 1 @at,4 2md25x @c,1 @at,4 @kd,8 as9ayu7imeoqta0x9 @kd,3 n4ee6z @at,5 7v 8w @4,2 1h \
2s @4,2 @c,2 31 5k 3p 0 @an,3 as102h @aw,4 3 @9,2 1 1 @jy,1 2 dywarl @6,2 2t 0 6 6tvax @be,5 c1yxh @c,2 14a9up 0 1 lqq1 @w3,2 p2bj1 @9,2 75nbl @vu,2 \
1fiwp tro8w 7 54zsf @az,2 18frcj 0 1 b435t @13,2 @1i,3 @b2,b @1o,5 @hv,6 @ls,2 3 @cb,2 btpv ilsnk 1 38z0d7 @xf,2 n @1x,2 h @o,2 9 @o,3 @26,3 @1r,2 3 @c,2 \
@x,4 @c,3 @1i,6 @1f,5 @3,15 b 1 gjdgxx @z0,7 @lp,4 5ighnb 1 1 3b2ozl 1 3 @6,2 7 0 1 e @9,2 h0obk 0 1 4q3d17 @c,2 t 0 1 v @10,1 1 g @x,3 @i,2 7 @9,2 @x,3 \
4 @6,2 4 @19,6 @l,3 @c,2 @y9,6 @yc,q @3,r 3 1 gjdgxw @69,7 3 89oqgy 1 4 44ud8h 1 k 0 1 gjdgq3 @i,2 2j 0 1 p @i,3 @f,2 2 0 1 5 @x,3 @9,2 3 @6,2 @6c,4 \
@10,2 @1l,7 @1i,5 @3,18 sjo7sv @7q,1 -1q3m5f 0 vh1sv @8r,1 eixch @8e,1 ide9r @8,1 am5td 0 -2nrit @8b,1 q 9 4dd90b 1q13gzu i -oak5ajz5 12agd5oao r \
61nyarmhrulv e8xnzf36ip6o 10 4hh7k6874j 4qz7zt1268e8 19 5uwbaaiodmi411hzhp2auc360bkgpxbl qokshqqd1imotano9spfptkcyufkkkxq8 j xljzykac97hrz 91o2745sjj8ww \
s ctiuj4yu4ymeul3dz 3d6mkmhqe2brbpnnk 11 -2kz99050ayyx3eixx gtx4v4gnybmsmka9s 1a -6ocxn4mgzr4gal9z2u3zo0f7mup7mg91j3gp59 \
iwtrtqeewy86w21qv5pfp6mt59b7zfkv9roezk t -77pg0pcw1kevwaxutf3h37 3bflukxmabkrefc05n0pgxxb 12 -3b7wejqk1jjnvksvka6xqrjr 1h2xplaxwl586etc2i8bbj2sw 1b \
1g7jzgbep1on42ueasr11nckj0dvgi85dfd7mi3r26kf8f 453xqvn1v1hum1eandclny8wlj0ddf1d0cci8m2ta99a97 1k -v8stj2pmmkqsa50lxkow 1zbpm3qpeqdflqh6fa4nv 13 \
26w6803vjqf6seevivkcnd2uy2njjtjs0l6b 1l6noyxlcdv37k3znntbnp5a7m5sxfoxn2y8a 1c yugzz0syg73i4oydzu8f9wd6uwd940ly2wrie3cyt8cajkjb1dnfphfk0 \
1feiyz0e75a2qkeukbdjmbsg9ctnic8gxquzzx2zvco5syeltqwsr1p06p 1l -d6p9d3966at4pm4elbfx552zcwloa3qmm8 5pv63hrc1dwpyesrkdqd644md0kw563d3w81 23 \
-53y5l2mkzhwtiuloa5qxg9838b0r3nw579c0 0 1d -3ci168ntolu8nhwlils0zxnku9kqucp80cwa52igyf5vua1e6181to9dcj8n0e4try6fncg \
erpnmry3dtlyzf1b6mh9pt7rcq4s6c3vovm6cv9dcsp0atuy0pieh4sk8jm50o132zm5ke3 1m -2reg58yac8fbaxw6mj70lv6oqxxj0lgavusx2v0g97kebgnt4 \
1n5gctp91bi0ntqxqyxhhckp0g1apvqacogjrwpca78ocim0i3 24 h616sqwagvakze039lrdi5ffc0yw1uw1tif5y04vjabs50g0 jptg9wf0fu07xwz8zn5ts6wc5cfkmkrg85ilawg3eew467c61 \
1n bw55j09hxteikgy54h714wu9ruezqbabl1qeaziop2gtfsycvp6tsc84kc07xo1slrirligycxgow7l4udcgehqm00hlf3jbb3yqd7tu88ow \
uul3v77cqf0tqfqparhboxhuqt1s6jk5ne5qlhebtnrbg36j06udaqicwpd14oal7sfz47gu3ubogkajrqknkbp8ezp0irihrxzeqjvyzhvh 1w \
-ly2kp93ipjilzy4o7txse6u1cvls0aamfiwvor6sew5orl1wapsn2v8ncph41r9rk8ab42wof7mjcbix2qgv80065864od372kiilrpbnvuo 0 25 \
-10q1414vu14hjqunbxc4nsq9sklzl9702bj9i3iq18rgr5stqu3bijf0b9tj3vrosdca0ld07neb9pnl7rg01i5jrh2p2sy3w8hpmb1atc 0 1x \
-biq7zkcx1p36fz701au7d3j31ul8nxklib6mmx55bwe5lrbi53nwt5mli0vjmuihkloikodfcx96tzq9alvekli5pa1go64bxumw9wk34pn07g3rkbuo \
dnjx27ohlthg3ood0kps69q1tuhe9k3ays5an07340i7eh1c7u6oedybrrjobiqe0j3ikn1ftfgmvjhf7eprzxkk0aciqsefmtdpsu5bmng2xvx2ni9p 26 \
cduzw1b66k1grwyz3gg3knmaihhxkyfdu2930lmlg46cyraljqfl3jfknugc0fsivykfzd3hazwf1c0m799v6m56x4a04wehqza8slfya5wc0wfbo3r4 0 27 \
-3fxo7n53b78pxqv93xshyxr5pvbp58yy8ld0txi3us92g6lqh8yvnj4sswgojzhio1z9hb61gk485rlxiesms9d34bxdwk4r0yi3x14ppe8q118atnxy05l7bpc \
679wiuvhspj581n4elwxw034r4s17h8wcpeayv6ofoeqd7vgaz63qvhs7cp4n41u8ne1m7j2bkahee31heggh24mzk2d9zhddt8hoyzl4ndgg1b5xzbw020rmvz v0jqhx @2d,1 219ww78i4e8b \
1kzqnxocq2sqo @18,1 ctrbx5ty1ul6gvkh3wmbk @11,1 2hmb6wturecrmkt4bqzwdsw47kx382v0g3if4 @u,1 i6r7cd6bdfaj42tfq1hw3u2e5z5gjhmfh3cfqnkyt3bwnc9se8 @q,1 \
ehb581a0h02fh1nu44yrim6jvswck3urmk7v8zsi0x4ytgqxfcfpogp9sifbjab2kspzxohbgc21jma41xpb5nkjetr3g0trbzhsa75rdep6o @j,1 \
6idppkrrh7epj6y15sey8olohipzp3ao0qw1zhe6dbeq8e4c28qlb47enkvwge0wknodb7ojabghe66jmi3dyuk70gf7t3h8d4ymj3z5mry56tk7wq0rd728 @f,1 \
hafjr5x6feo161ch906gfzrp86zhrecwjwymycw9zu6pducb39uzi0vp1uzwsodnuxup8d0sjxz9zaplye8qjzqkfbwxu0qg6cb4ytd34u9e3qrae6zrdf5j6rhc64g \
jwembvxrzzhb497mccesuymapeb4ruknwv6kpa6xrqknkggzgcjp55dlhngg8lu6dka89p0hnouqi02qpg3pby3rkql988ip7aukv7mghd82fbv4qphw20quedw2cfaatv \
1b4c804be7692l85132sp078qgy17vqu12gmn0pzpqba897e2gfx883bb2t8yz207udls4odrtuill2kv4gxyuvaqh9ahekd7semr1iirr4q99310ymlxl94wrfn31j5kirf7r4 @106,4 -g7qck7 \
@m,1 -4lsja7 0 -gyu85 @35,1 1oxc0x @6,1 @gh,4 -ey57in @6,1 -2x0a0l 0 -324x9 0 1imlox @e,1 @g3,2 @fz,2 0 1 @4,2 @g7,2 @g5,e 2rvnw5i3gtrqxjest @4,1 @g5,4 \
@fv,4 @4,2 97 b4 @10i,4 7v 8w 1b 2s 3p 0 7 @en,2 2pfyvb @de,2 d @e5,1 @eh,4 7zhtf @5b,1 2 3m1vxt @6,2 845ut 0 6 @5t,4 @gn,5 x1y5 @et,2 ctrvz @dz,2 52m8t \
@9,2 1op45 @9,2 mhwh @rv,2 34hiz @6,1 b 9wvaz 0 1 27adc7 @e8,3 @1f,2 845s1 @g8,d 6 @8h,7 @8w,6 @9b,2 7 @f,2 d 0 1 8 @9,2 21 @i,2 gjdglh @c,2 w @9,2 9 0 1 \
9 @c,2 b @c,2 @1bq,4 @10,5 @ab,g @ae,1d @jw,3 8 @i,d @iq,5 @j2,3 @j8,4 @c,3 @jz,2 @jq,4 @c,2 7 @lk,2 319 @f,2 gjdaip @c,2 1p @6,2 17 @6,2 n 0 1 7 @u,5 \
@70,2 @13,5 @kw,2 @kk,j @3,6 @kq,g 4 1 gjdgxr @9,4 2 0 @in,4 a 0 1 y 0 1 gjdgja 0 1 a1 0 1 1a 0 1 h @x,3 1u5hvr 1 2 5ighn9 1 4 @10,3 @6,2 @13,4 @9,2 \
@jb,1b 5ekaob @3k,1 -12vtfv 0 -aoaev @40,1 lj63x @6,1 bbcx ilsnk 6rnz ntc74 -12ish @4h,1 m 9 -1hdg2b q0v3ks i -6hb3ei7d 815ljqv4 r 33sscrp9e4v \
dg6rmo921fk 10 -3vvv23 bye0k5k1t9ts j f6xi67ch 8z4r19bqo s -5d2y5g6zy1lp 8clmh5cyo0reo 11 -4707v0gn29n7 m9lnxqakg2134 t 1dzaucxr0dblubax2ggsj \
1x0xiqllyjvq3s1lbubts 12 -2voqex2pzdhbat9g1zux yigrdasz9xv1w0snx5ww 1k -9vcpj1spitztyadc 1adhpo77pc5ks0tsv 13 p9ypmza0pvc53zk7bi13tqbsoull4l97 \
qs67eqv17rsrgbq9f49xw310ts4y7bzoh 1l 51svjyqdnh6y0ml3oqew22b7eu64ohv5s 0 23 -9pdhc7tkbjlica1g2802n7qxjex8wlc00 0 1d \
-61x356wxvbtig2mwi4aro87xrethdb7ocnlwo5yr2kk1ds hgv04x4mp534ci8o7lcakrn22tk36vgdgpef7sjfz9uqy3 1m -25yo94x3uhtq09ggl8d3dqr2jnv693qeux3c9quhu4m3fk 0 24 \
9968c6syhoupw7yfnimq8db2li09et7r24042dxosow00 5tmc1n1jkdp1g62w2j43ix7ooxup2ahghkgt2lihbra8zd 1n -7yc0ihxxg1oay1guj4ud8vo11icnh3n4kvkzk3qfmkl97gaw74",
  "7wlo0706a00i3w29573pby0sr2upouvryaoo9ese0s7mn2e53j7 1w -39t5k8bt5n4epvo0gjuy2d5hlq6mfs1dd1itm2qotk1kx17qg9o 0 25 \
-3e19j8yypwpcif6dgiz6y63p2r10jaqqt7plmcd8vj85jl4fr39 0 1x -4y4mjzhxwoxxwc38ocxpkqpbuf7l3qyxte5pmiibm6c0m63m4u0goqhky3wqf \
5iusj9dapjb50dxujz8uru0h4meouo9x6ssjwtpqkkapvcmlq1i4h1p529lhs 26 d6uc0uprwwvhiygu5xy6w5fpghkpos5trnq1077eo5gvs4axks4uq0owkibo \
cffa7c2x3gg29vd5qyax8mj2jef1x0mboas8suuws9o47jeuvlds2ctke3ld 27 -119ztnui121y1psxi53fjbuxvrwvojhx4239zhz91j7i9p9yweqdvdo4ssnung8eps0 \
1tzg0ujxzjvnfdw6bu8l1bhw7nes6zpyxvjujbg1108e98t7hi2dfmr99oykk9qea8v 6i7rw7 @23,1 41eqkd73 nws14b43mjnk @15,1 6d2xk1jecpxh91lhc @14,1 \
4huygovx665u5srcysp42oz8dcv6n5wav4 @x,1 dmnbbhs5o68rnwk16vy6vhhcq5hl67uc072qtasggya1b0g @q,1 40g3v63ggkzmhyxvg49olrhya421w5zlalpnivzmnebd3t3cx9mo @g,1 \
xs9zwvnnf1r4odwc7vzqgxddvgxxk9bu0roqw284w50vplz7iddy1tplb22u8 @f,1 4pys24c4e9chorkiahv0g9y4pcrpuc8auiwft7vr54emvi2an9lxhen9bkn6z0f7spgbtvk \
sehre9frtplv2epqiwnfhbikndl4xw7zt4q40yaip12xm11cpbnz1n2otemjgn09datz1wgon 1qnxty79fvbyirrdwpb3e2jbkdb4grznvf9vm9v3qnmjry2yzbk0lx8nqjmvi2l5p78hvbbsz8wk00 \
@fh,4 -wbptl @7l,1 2kbfjp @62,1 12sfeb 0 bxlgz tro8w @vy,4 -tkhwl @c,1 42wc7t @c,1 2izhp evu4g 5a0s8v @14,1 @fn,2 @1gd,2 1jr4fl @6,1 @fr,2 @g1,2 n3f69 \
@3d,1 -w9j9r @k,1 -66nny1 @16r,9 7recl27g3y5tk00vx @16r,3 3cru8r @e0,1 @fj,4 @ft,4 @16r,4 @a,2 31 5k 25 2 3yjlwt @8n,3 @f8,2 2p @82,4 2 jrp867 0 1 h @z,1 \
6 dj3c9 @vv,5 su2x @a5,2 10hidp @l,2 1xp5n @u,2 7a5f 4ng5w 1 hbzy5 @i,2 hc05d 0 7 2aa8v @9q,1 4 2j400l @i,2 2j2f7t 0 2 @az,2 @fn,c @16x,5 @13f,3 @1rj,5 \
tm94b 0 1 1b59nb @13x,2 @15o,3 7 @r,3 @143,j @3,9 u 1 gjdgxq @9,5 89oqgv 1 3 @9,2 7 0 @qv,4 6uxbsh 0 1 9og52b 0 1 v 0 @1ik,4 3 @o,2 @1ss,4 @10,3 @9,2 \
@13,4 @19,6 @3,g k @2i,4 @3c,3 @2u,2 5ighmn @17c,2 4 @9,2 @1a6,q m1tvz bwo3k -1oalrb @57,1 1a174p @53,1 bf3aj @5q,1 43e9j @4,1 6yjyv @8,1 -9eyaj 0 q 9 \
2k2e9e x5nif7 i -9hak5mnn gdghzi4g r gztaz39je2p y9sw1bpgrts 10 -96tyjrdx39 f8cu8l7bgd8g 19 1y3xsq5r909vctapiz00n88mmihyrx5l \
ap3b1z9pzsygsrbrslwwg5ud84w8mg6hk j 1ox5u9llzg435 hm8we7fk7q0w s 156g4azyuut4arnbbf a0khubdacc540lpfk 11 -1tcu4bkxmgoae9179 50a8x5on662k0aups 1a \
-zt25ml2uluj25s3dj6y045jji5rou6rbfdlpt 3ilvj59g69ucfhl8qqy9fsd6kwql6sal4lmuo8 t 1dz03f6ue3wxhsdzuquit9j iituw06desao8iwcnhnqlsk 12 \
2x0dt8ipnc61gp8pi42osu7 0 1b dgmnxtv50h5ay3mckms77akk3qhsgk719lrjw3d0op1s 15mj51pq4bpk6nozlcsire414hbxbet5c3fwm74pbur9h 1k -1rhkja4g6rwnmp4ie4g \
3zd1fjpwmgbx4vl5xld 13 1yxv68r5xzqkf97yqhg0mxviowtkso1k0tbck 4w8qg2jy3l31jw61h2str2km7vkrv436ebc2h 1c \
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
t8vhhsjs9z5mlcgkdpx8qg0j3zl6pdvre55uebszzspj3e7i4eczpsatzo5dugzzp8akalxk1dmfhy4adyp01vkvyowiy6jciop9w9sthw6foatikv8q79hhvt8sk8lzkbvv9c @bh,6 -42wc7t @o,1 \
-4qcgb @33,1 3b21jp @169,3 @bh,4 -2kbfjp @8,1 17dmg9 0 1g34x7 @3j,1 @bh,4 0 @17f,3 @bh,2 tf773 @q,1 @bh,4 @ra,8 2rdvshhgqdeykdftv @ra,3 by1fj7 @e,1 @b7,4 \
97 b4 @17f,4 @8,2 @17f,4 1y 2 eea9rt @17c,9 0 2 2yf54b @bt,4 6 1z6m9 @kv,2 @bh,3 4o969 @o,2 1aundv @l,2 2juar @kv,2 2gizx @f,2 t5yjb @9,2 t5z1x 0 7 4906t \
@17c,2 ipymt @x,2 2ll2x3 @c,1 @1ib,c @233,7 @200,3 52fsl5 0 1 bgxobn @9k,5 @b8,7 @7z,d 10 @1qj,3 @c,6 3 0 @1qp,4 i 0 1 tj 0 1 gjdg1w @b8,5 9 0 @rp,4 \
@1s1,6 @ld,k o @1l,9 d 0 1 gjdgu4 0 1 2c @2u,5 @1f,9 @1c,h 85vt5d @4z,1 -cyydp @4m,1 2dw0uh @4r,1 v0e9n 0 6dvn5 0 3a033 0 -619ov @1ib,3 @c,1 z951rh i \
-ufcvhijf 17iu8eczk r 1a27eel5cglt 38luo0qvs0sg 10 6em0ph0car 0 19 1o9y1qaue9jfs14226tygte6ejb2ygbu9 a3y8x2fdatbc9sbsu9nhuj15v0w9sdkl4w j 32311r5d9dawdv \
rph0ll4ri5vls s 7u2jzhp7dvo3awkd9 228eutm2w5puxfda8 11 -1zsisvtq98a8glsr 7f8ook7hm66oxxq8 1a -1swlzmatxx8im1ifw60c9bvvknsvfzr56j2zcmx \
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
42mchays7guyvrxyb1qzvk9ui8k0j7k1ikpvramsnwkfbayzbms17f2iusp3qzkt8pa1x6uc263q0o1dzt42i9hbq7p7urgyhm6oq5c5tq22k83tmbigj046n2n4epbezhxc @22o,4 @126,4 \
-19mqm7 @37,1 313wvj @21i,3 0 @126,5 -pd4hx 0 mu6j 1hl0g @au,2 @126,4 @au,2 @ay,2 @aw,e 5u5f8syiy8g8q8z3r 44r39rdgd958o5zwg @aw,4 @am,4 @b0,4 b p @22w,4 \
2j 5k 1h 2 3wz69n @1sp,5 jwev3 @21r,2 39m09z @9,2 1f @6,1 @22o,4 9b1ob @9,2 5lpbp @an,2 4avpx @6,2 6e09d @az,2 46iel @ah,2 kwjht @9,1 b 23t063 0 1 23t2sd \
0 2 @vu,2 @m4,c d @22o,9 d 0 1 3b2oz7 @21l,2 v @f,2 6 @7t,d 15 @2bq,9 @js,6 gjdgtd @f,2 2t @8z,5 @js,h m @23,6 4 0 1 f42koh 0 1 1faw8q 0 @20,c 52r4p \
ilsnk -13pyn 9awbs -4e9ut @5i,1 ld4az @3e,1 4gybl @41,1 c0113 @3r,1 -yjm1 @qo,1 k 9 -z66ug 6m94cb i -1zgtxdwr 39nm56rk r 9bqyiq9u7jt lw1z8b63pj4 j \
3o4ruont 15medfquo s -5fqxuejdv5 2dn4jcp10xs t 1gecjif1nzvw8rqtk27f 27ccfp6wp3qbshe2wiik 12 -29oofusfngcukn40 bug7beq3l6pvsr2j 1k -2ud750fhqt3ujitc 0 13 \
-wvow8mmwiiuaj6vpwrgb6q8kms9wcg 9wa651f2grmbam6frnbypg8m9om4y6kj 1l 1z1j8erbbe78bmqn62qflnhmyp9rtrls 0 23 -bfk0biziiycgdgoaj7m0qpwd6y2z9y4g \
touif497eauxvujbaxzw4cput1ueujpl 1d -2k3v7ypjhukqc9f11xsd8awm82fsy1i5i77xt 9tykd0k804itvvptjhddxa7hvmobwme3933m6 1m -70nqlib1qtfi46a60e8jn64nq96oljro31ts \
1mzre63dc0r4zbaax8w8bjp8z9s1zfqcjiilp 24 -rn0l23tyagackp2mx4cq2ok5cwvol99bls aes4m92cpjm1zvgr1kieqrqzvdf694ne15ef 1n \
-avwryhhmpxcwyy2cm39o3v8bunqp7etzfx9l974lc 8ze3j9c2unb4d4mxjg5tsflmq6fhm6nf7874p315r5 1w -3hmys98bly4eg81tgcre4oj2hla3mbdmybbf3cpp0c 0 25 \
-3m8u33ii5knjjk1wz38cj5x2xzrx26z82dxfv5jrz2 0 1x -2649ggayvrx9spv88vtiiy8pwxlwpgva8dpg8duihbwpol1uy9mn \
27lti1h9muj3ubdtxc0affjztvf5z6qfje7ne4idv7k17a6zjns6 26 atk2re0j4bu81lfa4c73rn1ct3dxk0abjkz23c6luo4d35fmg54w \
9y86r6npctdzaf88o01axfzz8fe8wcaxx9yf9kaqeg05ervfyh0r 27 -ps2f333ernsgqm5pw7g65osjl3xfx5nsz4fmpccfkimwh5kgjn2rvbtd74 \
16e8cs0n2pxkpxv0ihqh4ihdpse0fhrhfh8biuv35uys5541auy1hqq7xbx @1m,1 @1t,1 iqa2g33 31g9w5juijnk @18,1 23jfe6ytr6lutc9hc @y,1 \
6m5aww6hdf64qrdy5w7iy2kdmqnx1mvwg 4wza6ia4029exxuwrqooyn3qxtc5yb71mjjt3 29u4pe5po3ys3neof5jvygp2dcsvlguaarsoow @q,1 \
4iluqjy0rllbz3bsf50mcj5pk2syljo3ayiauwoqsqo @g,1 y4hlnziye4civk4lbwbdh2em20jjqcx4wsl2te99mszhk52l2amm8 \
e4qs9c7own6wnac65wtpi5sklgo55x5t5qruaad1ybldppcfmbchwwqn3z xlmazymna4rlh8er404pb54s8ph5j8rgcy7pwe01au7e75y4a59iped3hgelfk \
zf3vec7vwdl91agyds3nd79uw1yjf54h4p93v5c4s68ae3yk0w3kkm6odk41m3haq1 28iwd18rhscamiptlx9gkpikm2bah6scrfxuno2orbad6ntsnwrud2sgfszg86fwk735hc0 @jj,4 -xmtpx \
@2l,1 42wc7r @o,1 13fvp7 0 johzt @2j,1 5v 5k 0 1 -6ss27n @2v,1 1fknqt @2v,1 dyxz7 @a,1 9jbwcz @21x,3 @8v,2 a2krx @6x,1 @2bl,2 @95,2 1d3dwt @g,1 -3xxom9 0 \
-c7ryx evu4g -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 4u1y3yj0g2u90o35 \
39png3imke8yjbb4 494szcu1gd207yxy 5nyd7j8tbbfl51y5 d0nia3 @10,1 @8p,4 @v6,6 5v 0 @a,2 e p 17 2 5zhvir @2mm,4 4 68uef @19q,2 fz2i65 0 @9,3 7 1 0 4 qr4h \
@2mm,2 13codb @8w,2 bnr75 0 1 xjyvl 0 1 il577 @92,2 1169m5 @c,1 7 4oepf @28,1 4 2kzumr @i,2 bmv95 @2m,1 @jp,c 7 @ro,6 1dm4eo @uu,2 n @2jj,3 @vf,6 @7q,4 \
12 @ja,6 5 0 1 81kbnx 0 1 8ht599 0 @uc,4 @9k,b y @c,3 871jaf 0 1 8cbxn3 @ak,5 @i,5 yw61pv @2h,1 -13qieb 0 33ahf9 @2u,1 whggp 0 v7t4b @8,1 ijscv 0 -ozr \
1uz9k o 9 @c,1 11h5wcm i -318t896r 4mka7s1s r 3ia5uffqypb 9j9sz83hlvk 19 4drlkiiln7d1qdpnhnz2bm31krpdo2rx9 atmgibvgspywpg8815ovhb6juetynyjmrk j \
dk0sa08jygkm7 5ocaf1wvobqjk s 6ck5h0hjwt836s58t 241c99ijdj9r0rm68 1a -4ns0d2czatrrzgxrz15h51isuehx574upy9xpvl d9zrtglseszakyjxbfr8w5sh5jud7emxodc5af4 t \
8u5lv4u3r81zigpm25adzcd 2wl6lv4qj2qoscst6bv66cio 12 -lvip3ob7uouo5z0f3ls 1y9mi08k27wpmcdpz3lf 1b 2c05mf23947gkip3qg881rjoncf0eqorpdgy0pmicfpub \
4zb7nres7iar0oo7d22pqktus30bhxicvbhwlqumvv2ow 1k -rkqz5bltn7jv7cc0vls @6,1 13 -11r5br1jxuabh9yykd4253kyb0n7zhhyyakg 3lkslt7ccihymf5nelbkj9nd1dhbt6h4npip \
1c rmlrwey8c3ncrspgkcel0bjyu5k3n6weiieyplt8r676k2un1qqlg9cio 14q7trhxrf5eiq0iunv8epkrsq4ymcxhq7zfvx3ks4zybtq91ah2htyohd 1l \
7w165naakhluzmk5gdqi33670fqkltmxe68 @6,1 23 -2uuflgopmtdg4xbrk3zrzd8zoklmmnp2t79c 0 1d \
1ll4af3mg4ymqy1yc5j5expohr5z491a2oanpv3dsbwq2tdm9xbejjb5l2dyymrsgxn cml0gulinj7fadqa22p1cgqpxzyzybiftiqggrf3zr0tgohmsivzymtp6tbuee1lpsw 1m \
-84dtz9b8uolo6zy1ycmk0zw2fps7s54wrgb0e77k 12v7a4516t5gw5v4rxj3kvk3f94eeovybax5wz6ln 24 -93aie1pzdfaqnc1a4ysthgcjoocx3mvsd7gpcf0g 0 1n \
6f693r2nqsw7puoywrsm9q4ljmrtywqzgiftsmodx3hcwcujgobtnxf3v3swwiuxk7a3nstjuk5guowvk9ekylikronrkk1ifwg \
ihagsfz0nl262qo0jo8n4koich8mnfaa7x6qlqxkv3yv81c7o1dfx7k1atixrntf00c9t0kp4l2bfdy5vzvnp60mpgzhib7vk61 1w \
-c8i2mmnseoxikvv4loi5673xc7d46httvwxu37mbl6vfou7d4x8625fs0dw1rh01tsg6zmsl6pshayh1y20ekj55zf4k1746l1c 0 25 \
-a07gthcj1cuhue2ex6zc8hmupw3vr9oxi59qt0mv0tfcm4ookk4kt7hyrwbg8ykp2xkv8y4mfgrlp79li12gk890skl6coao 0 1x \
-4270qh4i9azuzba5hjsnwsy9tn5ygxzyvoh1ebplztxi0j3vpoopjgjeurutzd0r205ysfqux1i1r4zy5d22zb2gy8r0syeyeqaccv649gc \
4t6xx7idquntajhidk2logfjrickguyho60o6b1b73s4d0frt8azyfqricidb8ndqa4a1pvvjbdnkjwbbgy7m8jsdftbfscipubfa2jka65 26 \
4418zf38tbp5yvdajsna5r1vgbhynbl4prw5i87lzp81klmj1g5ydegflzi27an0yelcpzo7o4v87j6mnc9ygvcy9mydmkape0vki7ps2dc 0 27 \
-3t709gk8ki0x9hrmxhi7wbh3ohfsskcmrch8k7hdl76z8npm653soin2eq9vs5ri5tmq9ix7faw6dv4rxk16zeeoj81515btsj8e94js6r5784uqyo \
6p1xlignqcj6fukpg4ve82q4f4w7rmkmb2jlha5l1iisfbltg2bk8bjrsqk4bngahca8zni2zz4efnebxt2xj558wsw7g2nj6gic1i1v2sv4wk9tcj 3qwzmv @ox,1 19z5xzj3iz1h h7spblmashz4 \
@18,1 bl7p8bbhvcr15jiztiww @11,1 138nacx1xfohe089e8et5scfciosv815orl6o @u,1 bwlfnj0ssgftsy63tht1xdqzyxelkj8jlk12bu0ow @q,1 \
6140370zwwi70tuxub71supqsz2afrmps5hzxbr9nwg7nwy4p8quln169oqspqzy6mdq0zx4i1vffq0f4krlfzicngy80tkc3z0g @j,1 \
3wekexea0qyxt9gprfs62w9v2bprfbh4p75zm22909b199vyhix1px06qq766cmb15vy740nbaahh8wg2icbr5i8tnerdui2dfqn5u3jooy756o @f,1 \
i9x313ovavm5s0se7jxlgo8a3wey4inbbshqb02tslcb4xfnkut4waj85o31bwumzon381ak3hq3sfl1wcdj5pwz3rie5jgu0710a7d5psqay3knt330n4 \
ahfdo9gd4sfk6v3mhtwqhn5llsvld2lq7xw3bvftclzybvouqxgvmps7c9e1daeqk1moqxbkrmgowl0t0iiqh525m2fwo9a2lnhlil0ysks2mfu4mexn4ie6z \
pfpfmr01acvgpgtkc66gka2f473brx2ygu5j6hdjgjn7xei8v69s8b4ktz166icbr092ie6tw1slnjsgjqb044zr1zq5jwglhlyfnpqkkqvbd97nbagqtmueecsu8 @8h,6 -1fknqt @6n,1 -eff3j \
@2x,1 -3twbt @5r,1 @8h,6 -42wc7r @a,1 1lw90t 0 xchcp @c,1 @8h,4 0 1 @8h,4 2c08qb @g,1 @8h,1 @u,1 @8h,2 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 \
27d2q610qmh4w117v 2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 b7oc27yxwdc3cdp0v 99sffu2xl5auz8oow 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg mr0k3f \
@i,1 @2k2,6 @s6,4 @8,2 @c,2 e p 1s 2 4uk2t7 @s0,4 4 1av27 @2o,1 2 29enj9 @s9,5 @sl,4 @f,2 embxr @6,2 5yfed @1j7,2 2zmxt @98,2 e8qd 7fx28 1 v7tpb @c,2 \
7sygv @2ak,2 5bgor 0 4 18mio3 @8t,2 2h8hyx @s9,f @2hp,8 9v6zgs 0 1 6o6hg2 @gg,5 4 @7z,d @3,6 z @hp,c 5 @hd,2 44ud5z @6,2 87 @i,2 @11k,3 @2an,3 @hs,7 @u,3 \
@to,d s @1c,6 @2b5,3 2vj8yp 0 1 u7eub @13,2 @2xu,7 @16,j swoxul @42,1 -m0xr 9awbs 2quu4l @49,1 1wvr6r @6,1 q8bzd 0 27ihx @4x,1 -3gk2r @ru,3 wya1j agnbq9 \
i -axff42sz fhzw1k00 r 82dmldb4uvh n2jizzawow0 10 4zq71 1in2o5mzb400 19 15k8fcukf57v9u6d9d4kd8tv71khfs0r 2in5kq0fb8uaanqgysbqw1803weubo41s j \
ey2bpw1v8309h 5y1x61c1jomio s yhvwql5ppnmrzzef d9wne20dh7mt1r0g 11 -jbzk1ln6ap5 5j4lquu5m66i3q96o 1a -9asf3p0bcgly9746xj9743i0fy1b7xznjzzcxr \
q2u1ya9o498utizf2chzgp2l2ullrqodfb7tog t 25vxkflfmnbdkmbdcacsu2z xn4iekoehh2hchlubjr8x7m 12 -ztqddkx60oaw6r75l75u9g7 4o7mk0ve0fdceqg17lqs8m22 1b \
1equdjp6j80drhc9pnmuutrhgkn6qdusind49sebpaqf6r 3o6fz3joj41gesatatgyjecqgy9bp58nrqzgybq1apsl2h 1k -3vwxb85ht17stqzm9n9c a1n1jlepwp418lqt7red 13 \
-29blct4nvs93vlv4zlk4aqgjrpo3pw7vkn9np 5sjsknzelo5wefqctim3mu35ygvzzbck3rket 1c 4eortoqugf8s8szc038lwha1t5jf7adadoqbxoca86ume0njnsg1zxk000",
  "5yj194wnoic5zw0emk3c0yu8yo71nw9bbhlhue13boog8qixty7jnavwm7 1l 349fd5jhcou4z5oevwcyvcf3qfsga04h4k5c 15pk44soiqfkvoqvd3q0q60mshrzzv2if5ihd 23 \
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
rvl8b1dk471knlxuwfyg80s2thefk1r3rk2duxpkzf5irhu44ugjyqku8cu3mbb3no5p5dl9k36u3hwigjzyuof3003ltdh0xb537yjx1qgwugvvday1tvku30u1eiqq6kqo @ri,4 -gr6gjz @2v,1 \
-1lt1bn @7k,1 -16yycj @37,1 -vzigt @1u0,5 -7o9hhd @8,1 -4lsja5 @8,1 -1s6lp @12,1 fo8jv @8u,1 @ro,4 0 @1u0,3 @ag,2 @ae,e 5yj5sq1glqmpmhder \
4mw7px1gsknfhmccg @ae,4 @a4,4 @ac,2 97 b4 @ru,4 @2uo,4 1q 2 15mt4v @ae,5 146zf3 @iv,2 1cnwmv @9h,2 2rup9 0 @ru,4 7ptdt @9z,2 krnut 0 1 22axl @f,2 16yn5 \
@12k,2 a4qr @ae,2 mij41 @ru,2 j4s0d @an,2 j4vdl 0 2 2runv @ru,d c @11h,c 8 0 1 1w 0 1 gjdguj 0 @11n,4 @zw,k 11 @1dp,c @x,3 a @9,2 pinzj 0 1 f4c4wn @c,2 b \
@9,2 7 @6,2 @j7,4 @1dj,j i @2r,3 @r,3 e 0 1 gjdgwn 0 1 c @2f,g qlqcx @9y,1 -229o0l @4a,1 -6esqp @4,1 ixsl3 @45,1 c0cxp @6,1 1bxfv @5f,1 -9vyjn @4,1 k 9 \
@c,1 20c8q7 i -l3t9ppr sku44jk r 3m9rmqq3o87 dajrhd09yps j 19h8jdox jxmy15z4 s -8e7r6hxpil3 99srjnu3ehvk t 9v5kxilhc0flp31shix e3i5p8pazqfp7oj50we 12 \
-2mkynhpwy63a1a8 i6ni1cju7zmaf0x 1k -4jk2ms7jb8zlo1s 0 13 51440wz7q0xd1us9ouyrgvhlfiu1a8 6tlsto1q7899ywg4eq2lngnqivl58j7 1l \
15tzu1wm65xtsz9vb22dy7mmshtnitc 0 23 -2l9jdrc0yuefk9o27ieve1zyn1xhslc 0 1d -4dy3mlnpsq6n8yqkh8f5nwqzxdtuztvgvbyx dzr97d5q60ore82gb4vrac59i0fdb1ksms35 1m \
-di1kp7hqa1d18mb6ck2jepfxaidg1jiapz4 2sr1u9ty17c5h8tagmkr22fgasvvglwyiyf1 24 jk85t16nc0bqg7ziurg2gd5drz4sghqf40 k5ernke08o13g5uw4ijt7oouykrw4dsi6vt 1n \
-egya5opi6h7ox2mse9q7rqebv4ogcv7uxm4he4n4 bltkgmhcmoaf8yepzpcm1k7cq9kwdezf5aw0d7yw3 1w -4mztmonqxo8067tvqqtqexzs2id3m5b2jv8n72aay 0 25 \
-4ts852c7n6jlkxnrb7829dgkwh2v5tf4b6yqcya0t 0 1x -278rl77hhhrvrdtw1nbn28jzacyeseh2msv9c5x1al87tx7emuy 2anw7pmq4gu17e3iyu4smb7bk1oxhntgnft0kdtfizjho6n3bxh \
26 5irrk3aq7w6xst1z6w509w7n04g76h2pr8s0wvd7xdgdprnpm9s 51uyvd6so88h1v0k4n3cka8wmi4g2ustfkdfn8sqykla2t0ej1n 27 \
-4c5edyprq3xwx9hyrpkedmilkbjnwvvf886m2rvogn8omcqgy3wlqdwan8 78z3lsjkbzmgja16k1iov5q177m2w33lkudfk50ds8n97g1ar0jnao0w6n egujn tro8w 5lu2tkt x8depeiowsg \
@18,1 3m8r5xypsdzy0jcw @14,1 1blohkg2sxlyabnkv1p0afdsct2sioe8 @r,1 djf9kv76ctitqho4jk6nx0hprk34kvifu1hc @q,1 6ff7yzu1bb9nlwaw5dhhgiyip0n1zkkebx4gkeny0w \
@g,1 hmvr8ykhbt4qfvoexud4v41ze9spuaki7b3f5epmgpe3doip5iio @f,1 hg1gc5041u8r2ndf0to2vkfjz0oxj3vb5b05cjfc3mck6x736ghb15l316xdds \
7hst4tdu3yp4bmoquy4hmzsqf1kfs70q6niwyu2o7b9vgsjs2mmapvs0jwfb6a0xf3 gtuf87ilksm8v77lnyipdxrirh6kkvezanebx06f16fh0bv2h0578kq0yfd3fmqo2uvmkg @k4,4 -e1ml01 \
@2d,1 6veu1 tro8w w623b @2n,1 33067n 0 @k4,4 -cq2p5l @c,1 o88h7 @2z,1 3ou7gb @4,1 aglq1p 0 @9o,2 @11m,2 2twkpj @8,1 @9o,2 @9y,2 1nrgmj @7o,1 -7epv23 @s,1 \
-2jfyen @3d,1 @sl,8 w264zutdo32veg5d @4,1 @sl,2 r0mtoh @k4,3 @k2,4 97 b4 @sl,4 @a,2 e p 3b 1 @jp,3 kxy1rn 0 @9t,3 3 @1ww,3 @1wq,2 2 k1u5j9 0 @11q,3 6 \
bvul9 @ka,5 5wop 0 1 j1ib3 @l,2 2a82r @an,2 w0965 @f,2 13cwzb 0 1 jogd7 @12e,2 1ew2 15v1h 4 1ukg5 bwo3k 1 n44zv @1nx,3 @a2,d 4 1 gjdgxu 1 1 89oqgx @2cy,5 \
0 1 6 2r88tn 1 b01u5d @f,2 x7xry @6,2 p @i,2 3 @6,2 5 @6,2 1 @6,3 @i,2 2 @9,3 5ighna @13,4 @8w,a @1i,3 @at,d @3,u c 1 gjdgxv @9,4 @2u,6 a 0 1 u 0 1 6m 0 \
1 gjdglg 0 1 21 0 @1eg,4 @26t,4 0 @o1,4 4 @aw,5 @1ep,9 @2jj,1k 8 @21w,4 @22b,3 @22h,2 gjdgu4 @9,2 15 @2o,5 7 @2l,5 @22q,3 @22n,1b gplnyt @8e,1 -7132p \
@91,1 75j3rh @90,1 fugn3 @8n,1 cxwf 9awbs awyzl @6,1 -8u0v5 0 q 9 @c,1 1zzbgp4 i -am7ie9nn hrtxwf7k r 1hobnjzo968l 3b1keqg9a6f4 10 -kawmi7sla9 \
x2fo3cikts74 19 631w1mf2gm2jovtpuj9dfqdrn3pvfuo gfya4qo8n85nkuw21vvxosmnuz0nkgn5 j 2z8pzm6lxkv51j 17y8k6h02kxio0 s 17pmwwkekvw5zextop dmmxvrvkxw2wuxq80 \
11 -6dwjtgnskg62sw5t 3113j270nj4navhts 1a -2t2mibuwl06ngsdy51fdrlyck7icergjd438xs 91ap0h2yvfv3rf0qgcyzju3v4pq3rgzt0jsb9r t 1kqxu96mhslndx26c4rbywl \
65aprn2ppkyyku0r6va2t0ep 12 -j2zn3f5rroxsn7gk7c4i0j59 2qcrga97fdbjd9cc31wh8w6j4 1b 4ler3crnjpo4cnropz3jb09hjztnb77t310pvp15aev7y8 \
9nsb96444gpacmhyjkebzah9jkbvzohfwoo7a4oa9qk7it 1k -bhafh4jrkfswrnb20w00 qfjf3sjyx6wvd5lr3b01 13 -40axym7lsazpea4y8szmo6i0ju5qwkbweqy7 \
32vvz653z0sal6f6992wjc60dx0n1oamwppn0 1c 5k6a0o2nhx0r7qmhc1qshb8ouj0x1v1sdbaqjf48cslm7feig7fsbht5vk \
8poeugtqleqfk1gtt4yznjlyyzo643nxa6utmtnl187m85r34sbaefckqr 1l 1ih5tt0xdjozzr41dz04ybvi02hu5r90bnk 98nnxifbx2cvrj9irr8pm0i15r1x50vwq54x 23 \
-1v7ga74z0506zpkah6b19jxkv4e6bs77cu8sg 2b5wzdltz9l7xvtdoxt6ei4iafrha97z6ja89 1d -8nl3g188z1kbzmlgkt3x8s9vszcr613l0u80f69392wqzedgowlfgq01ofhjeunajbxhy4g \
1tk6e74pbvqdfccm9i8bdi2tjrz4djqmrad95mosed2708bwc7l6n956c82s0mdmkltwi6ph 1m -58u1tu06w2diz1gk1g1k2qx0edyfasw1onv1v1yzhrv696bmo \
15pse6jkzhrm0qwk565bd7exqn9y9ofoxemsfi0wfqmvso57w1 24 -3pqoyicbdd24c8cq6jflbg7uxyex4sqd3nm46awzjin51k1fk \
3h5d6jmqyhau28pofify3m8t7xtut1b2s7wdai2pb7wne0fno3 1n \
160r2mhflgwvl89zhbdvxwp8jlricpl3bmbd7krn17x92hii4qw3br6lj2rk1qf4tye85gp9mhr8s7kb85nrre58x0eadrqnh5q8iaolgqo \
39rxsi3angvp584ygxeknvxgbvj7lo3v0fvn901y30y71td3yh2ikk5j1en0if0lt93yrdbks9god7gadiwi9q8f966i9jvztmgbduvtmy1 1w \
-279xntlvyevsrfm17tgi8eb0p67mj3jeecaaqn6z246rv1a6zo6h651a91ef76szqgosolj06zyblz8yb3yaccbkvy1suggudqg60pvfn0w 0 25 \
-1t264xtst6posnoo0tqod5czxf5s4gkgq9ba1n10ay3mx5uwu9vphnvsrbm45l7m0hcf5o9u603r3z77pr28d2cnkustoumsgd2j2q8w 0 1x \
-l4mkvrsqyj6noysltfonq3g7kd4mtt26ql3zh8wi7qlgprt8badl2g2cxxcn6zanfvxpjw1ccvy2wxpjjcyeqgc43s7j5rah5fvl3gek06jiwzrwwx \
phf3czlrl1rp1rknor3ftv4mj8mv2s84tn7y2izwkwwj00badyw8ke1ibhat37q2ls1cs1qr60k0daj1sqzztch8a90pf0auboextg2vi7vtfrgiyb 26 \
lpnscqv7oogjaqaapa9hjp6dwdryr45i51u5w3m4erw8y1viatnentwafl54qubfl3a0pxcoz9ugx69ayatgcgeeqodlrm8ilkhqz04k821jiemtmw 0 27 \
-12py6lvm69isvj4eeahnll92svyxedlv83s2fibjx69cc0ujv8s4ubm6gfoz67b9341zwji4znjqhzyxszetfmux6stq21yva4md6zu0biadrw1va7r20hzrw8 \
1xhkkjvox655bnsdbhhbr2fk5cnschvbk2qv2dn0cpltpiqes2mlab4kg1xhm879tegkatxhdf4vkjkbuyedpiebid0fthzi9fjpzn94cqdl3bhvj9ftei81af 8zwxl5 @2f,1 4y029q7nourr \
1u4vc6p15nke8 @18,1 4zh2ehjek2g8q73pr9xc0 @y,1 n2a25shjgyvjct6d5aw8eh3v0wnnpsv5f4t8g @u,1 br7fe8m1wb3ntu7k57qdtbsl65b929zlcprzoofo6lysghhzpc @q,1 \
14ymzjnss7o8xb9aoezc8rux4pcptreasgy21yjbcl86qn2myjr5q0v1d1lo7nsbp7xovrzav1rllqun135g39ythceai124hn7797sma29s @j,1 \
kpo7zkei1vvou8wxuyklw0oglzwjldtrc6s68ot19q21dd1nx5pair99av6ucooctrwxn7iip1hpvc6d5ug28gcupfjhs3sk63poch4i54dmifa6wcv4sg @f,1 \
5dm4dev6t8pp0k0xzfnhlohrtxsddke3mue7ld0a85p3166adhqwby8xk5kwgvdkaeuju096nh4xz55kcbczaudagdb37siqnpann3cd4gqkcsix5ow6xd8jpauj28 \
212vhc72zib3dnzas1bulp25dhfiejot52sz6tfbrqqpn8al44urkvidc9l9e4juwfn7vb8jmb3nis64h753rdy2c5wyg0q66hpn87fa4yar2mbjiklq8uet0bjeund9b \
4vz979j9et70k84xh8bddvd8gfr8cd875qzzbwaxgsolwtncosurs70kwzzgj9hp8ynckksv0m9bwutr83gi1ql8jl9glioc29owiasp56k0lb2omuhgsfb2e75p0ex6ggw00 @ez,6 -o88h7 @en,1 \
-vigj @q,1 vpgz 9awbs @ez,6 -6veu1 tro8w 1t01fl @4,1 5uynsn @ez,5 0 @z3,3 @ez,2 c9uvl @s,1 @ez,4 @op,8 804lqcabc2f66rcv 6f32dqd3v97ioebk @op,2 n95qqf \
@ez,5 @3uf,4 31 @8,3 @z3,4 12 2 e9svgb @22e,5 3 117lb4 2 6hdxwv @9,4 6 1oyvl @17z,5 akb47 @ek,2 1en9ep 0 1 d4mj @2x9,2 srqiz @9,2 gkw5 9awbs 1 th385 \
@17n,2 86351 @1rc,2 1a7j6p 0 1 1a6jmf @39n,f @mg,2 k6c0j @mp,2 ff0swl @mm,7 1a @mg,6 gjdgx0 0 @2vf,4 @16n,8 10 @10,3 5 0 1 gjdgxf @i,a 35jcep @r3,1 \
-140gq1 @27,1 nby9p @4,1 1xhga7 @4,1 gbz2f 0 a1f6l 0 -5sv9 ntc74 q 9 38nrch y3sigc i -a1yl9oiz e19iepz4 r 5s4f6bukuwbj fo1fnzaionpc 10 gvf38dofj \
isuisry80sg 19 1dvc05v44ltaaha49ujpkdo612gb14pel 43qleszurlbcu9jdlqignlr5buqwgo31ts j roc9g1im2rv99 9ni6ih9c8e8cg s 1czyykbfq6seg4kb2d hyjqutc537i15faww \
11 -azp92mjzkbozm0ml 8z9vfeo2jlr0kpngg 1a -tba98fgxykhdd3e7qtzx9ffcwdvyao32u8vm0r 2tlypp37yd6y8w336e61q9m3j5aqjyxf9r2emf4 t 1dv0qnvojzba0fewmvutpfj \
2r6qd6aphiv09g5y69am8hxu 12 -v4r0zph4if800h0mbnbzfx 999nsfedmvozfwpqzfe2poa 1b 8hjc930zuqyy2crykbax88xreioq26sdrdgimivppue1x \
p31285omgnsq98n33eym7xe33xpxkt6v7brlhg808l08k 1k -2btsoohx6y8tu7jzkoxkw 5rbi6a2aaw4unxej5qke3 13 -13ri2iygbb8kb0yox1jgdfq9hj7t9ax1zvyqi \
68s052rps5mz2p0t6tayymc14hy6vhlnhv7pj 1c 46diqo36t624oxs1h2qc4pqxoui5p9otmtnku69bqpolvosf1wkyct4eo0 \
5fndnm3r45j9k8rf87p1qftwhu7dk9vuamjfyi9jl0g8nlstiraxqdv2xv 1l 4f4xdxiuf8ewgcxj8zz130bw14dsq2fjkt8g @6,1 23 -5tewy89w9yq4eg8bk7ellbvos7f7xn9cj73eo 0 1d \
-mrtze5nvzwslblqcquml3dwo9y6mjmu8enf74w87lwq885ntlhufqmbisob2aonc3qwyvy cbfyfryzrbb7y4dga9re7xd8e72gypf3xi2d3jntbarfd9yjv5focs6s17hk4iypqdkj6lt 1m \
-vcx6kzmcoib1eajykzbb7ydctedo0l28aqmvs72mntl8c44f 7u5x1b2jhttp7stpux365m8fo243ba1w39xgvprsm1l8jehtp 24 -14cozczub9bk9az3svvl1khmjj3ix6mem98jtjdkxavrohty0 \
0 1n 1030731acakvu3atmued934pnqhizzlekyi0am9p5frvuonqhqa1sddl1veua4oyzip337454njmhzxnveah1jzfs4or0v6vg36z5ei9ul8g \
2gynk5yukgq0xdfikjnkn0sg386p5don9kjxwj50v8w7hokm3uzkoft14opds08or55if8vmuj469bpwa8x0m06ld4f80qgn3zb3h0rsp0hv 1w \
-5aez2l2x3li4j08zrkxiunrxkkhp55pr9x9m3ijkhy7kwd7hnpx3ne5hc9qg0b6dq793g7i7gn6nh0qm8u3zlbzaa5kk12ut0fiph90v50cg \
7evyohwjpe62s4ajpmypx2dc9ok3g51xspntplf2lqomh1pubkyq1bf3e245c0q29fgj9qmwjlcirz5ouqr1u0js3d9o27dxbxxaf2be31hl 25 \
-4puozwb74qfstlkrcvnj3ce33r9cf5ntk4c3urpy1tez1wl0vgaokrltq5td1og5idoxbekmao622mw498uod22mhk5xtrmti4of8ghds 0 1x \
-1q46nscvhrvluldkktb88gm4hpfrsalbxymyzpc7b5yx32freccpohqai6k90jv9bj107zxte0jckhuw0jfu2xkww1469brgfd62dznjhl76d99cc40 \
254334yb2krmpiq754ltlgyftfq74m9e6g6flpx62cinyuvxt0sw22vyhwme7kklxk6cyt1vuyjtu6zemeo9q9zcc0qz03mv8hjs3xu4fq28jm9kgk1 26 \
5cxe1r1kx46k9h75ck009gs1unye9lgw2plj3gdcq0xzbc762qmmpwu40ohcddgea55gv4vsio4k2h5wgh0poffb69ju0svm0693qqjkpgorgn4zu3q \
6fc99eux7qaw4k6lfdtgsevbgb6ldus6jcjat5ri71jzwkntf2eo68nvhpv6mpptsoj2wf5nkvnhiky7v80t6ty1028x0awlpgncbtidb66pmuspdo3 27 \
-156h39btgypdypf8t4twhqhtjo6a7zy7otsgal2e39s2e0ir7qx9i8mhmvx9ibizmiwifbhuqaxngo3z4f4pd71442etmhv98q1b9ka7fp1ow72zfso7k64zh4 \
254qhns05is5j9ub7n2oowgrdijsb9kfeu5yline8qdllg0jidg44ymcnxsacyhjllpopdpy32um6vhriisvcyk7m2bf4rk1dos54z2i870twonaxxx5p7gtfz 8iy4m3 @5b,1 133e8dn3mjln \
@21,1 @18,1 rdfwu7xvh5x1wgzc0ctfk @11,1 2vdd50dgh4ga3jpp192ov02pbkacak4p0bbytc @u,1 34lii2bnsgr5oug0vg7792sifqe7i04fd2hglmolhlb32uiry8 @n,1 \
31ggdvwxnz1c900isjye19j616homd7u0ixx5pnkqfepu0v7ipurr52x5gzxfvlsmfp2iqepwjk2o67nu5b1v1r8lx70qn188ysg6ch0l6n7k @g,1 \
4oz2eifihxjy46ff1t4r7dn6b4dyx0w9ekderter23r1woekgfdrqt75ejtfkx40jxcdayra0y9ex6gzsw32t6gs17t4vlvp7hhv4vnjwv6dba9284uaq68 @f,1 \
63p9vg1oehju8yzt5kd6hkx0yyzaa1yvfnjo7simk1k5zgztvc3w64j9b47681aujer5oem0rnfvti2tvn9zv60k5jc7mma0018itm0d75wtgbgglr3vt2pv5uh5mo \
519u4oshg17g0w1ibrw9kp73pbjkvgzb9eqjaz778qy2o443k0n5rjmn96o80t763gfqno8oume8aiu3jvi5y53gun3twqng4xjl29a3g4kwflmhu12db70pqnqh6zwhp \
c7i93qde6ou4aheb1lvey528bhybe8cc5w773h0jhb4giqq89lxlx7fx59rlvr7htad3tivgcdc2evimot42epiyxwnm0cbxufkhwocpj1n1rn9gc4m16naqtari2jihi5udc @1or,4 @wx,4 \
-1k5bn9 @5d,1 ibddn @lp,3 0 @wx,5 -11598n 0 5fsow7 0 @3rf,a @88,e hhre07vhcd967mdl cu64rgq7qif1csn4 @88,4 @3rf,6 @wx,4 @2r5,4 2j @42p,3 @mv,3 2h5dyz \
@7w,2 2t @168,2 12732t 0 2 1zcrr @2q3,2 fixr @3ri,5 3k27f @8k,2 oanql @82,2 24ubj @6,2 5v87n 0 1 4y17v @u,2 9w2gj @9,1 b 27vnqj @f,2 13x87r @95,3 @6,2 \
7rgj @36z,3 @8b,a 8 @2k9,6 @ka,6 4 @h1,5 2 @hg,2 m @h1,2 g3a6j g3a6r 1 3d @r,2 s @hm,8 5 @hp,e @hg,w a 1 gjdgxt c @i,c @j4,6 3 @1x,6 2d1x9z 1 c @u,1 1 o \
0 1 a @9,2 fsxqon @9,2 qfq07 0 1 9 1i4hwj @r,4 h @c,2 a @u,5 5 @9,2 @na,i @2u,k 6 @113,9 @59,6 t @f,2 2gksvv 0 1 71ebza @f,2 h 0 @p7,4 @116,3 2 @11u,5 \
@2es,t @3,6 4h85lj @7w,1 -3xcxx tro8w -19ys15 @7x,1 jr3xp @6,1 5oj53 0 1ow0b @8f,1 -7pzzf @10u,3 @c,1 mcnxv6 i -5xg7f8hh 6wcq0aao r ia6zzxr8b9 \
32wb16w6i68 j 1x0xw1ywz 12c8qpacq8 s -o7qq2wpby6x 1fcymwme2xwow t 2idb03wzvii6rqi153p 46p22mawkepv9fsutoc 12 -merk6wdtt8r4ni8 57hn0ysr0m1lz035 1k \
-1bx0y076s4rv6a9s 0 13 l1p6lmbejood6npfvu8nwdnb6ps0 nzwwesxqz0h04jnpu4fvavbrlrbxg1 1l 4v43zqse4ky465bko05rmljj5frhxc 0 23 -96kc5pskz27ko1qbmj82vqnn5qrsao \
0 1d -sgdz0lknuvb6cw34as4fj3w8t2vvzin1ah 2nj1y2xfze8wudvxgdtuyoq41iyion93z5q 1m -5ts35bz5jsrsmidxzz9q38gbzwszzk6bxs 1briz1gpzp4gf6xyq6wxhcd20rh9cbmjzkv \
24 1c8mt5aema1xcjknp8liv9c6pvxarcl6o 0 1n -3gdgbu161f6rj04nfp4y6x869canhggr98ecl4 36ldia8tg1xv6l1fdqm4csh9tvxawaoxiqe9hjp 1w \
-7s98ggn9q6x8xm4259stmwv18cypf7q5ash0oct j3k91pgwobn73i8kafoq4qvmzbjtds5l4edkxa6 25 -fzqt3152k7yggza5v96jsop74spibp46nve328v \
1274i3extcnae70h4kvdg9hr9yn3mrkb68sr5ukc 1x -294c0axq3wtmxby6254px5vu0rft2i20readdj0gy9d3ghvvi 2e32ih9pq1m9nu2eyjav96jqfzxg3iz7hxr4p2qskohae692v 26 \
2jhplv5uttetzbu25qhhdcyylsv4fn10o3bnvknsaraq3o160 0 27 -q3yzijqy0fyafl0wwcljyl0k2o6nnqjg6bf1nrfiut7p90lyb98w2f7j \
18w8m11rii1v3n78d4q0by7raz2fc3c8j7vphk9qcs7oiwswwlt3dco4w b6byxl @1r,1 3g7ziu3b kjbdjxyjd5hc fmgx2we91u4tx09f 2pumykcnn98dgqhog @14,1 \
5irqixinr9k1ywrjrzaw2ljy53k6l1c 3zakx4e5z3dd9ktw6kqsg1362afs0yvnyql 2r7w09ea15m7xmln45bp3ovnexi01etccscg 9js4iuqgc5tljr4a57ud2dfthnrwow2sk76sgn3 \
5hhgi0f2jcscs7aj96feu9rbdzqds4hm24t55n5s @j,1 827k031vqxfozj9biuyfvmfaia6pxs1jzruwlp57i61468z9c0 2t0jdkcywmm6z779tjmiqvzgfowgi7ij78qccilwarha6jt21d2gl1ib \
6t9h9vse9d103374567tpe673dcjy30uzdn35odsafjm3guuhfd5eveip9hc 45tsgl06ipi56z61fxleb0qma961ekqon218zqdqmatmhtg3i2jf2e7rijw3to0l \
9h3fei3x2pakezj3qh6g649i80cpes6toxx51xryy1mfhxdl0sn9kjiau20k9h5iu2v4 @1a8,4 @1ky,2 @10u,2 fkyr7 @2n,1 auz5v @2or,5 @lv,2 @1tf,2 6ce7x tro8w btvuv1 @3kp,3 \
@dp,2 nznqj @a,1 @3kp,4 7tkvn3 @c,1 -gs9zt ilsnk -1hw8ez @bd,1 @10u,8 y638hhtvl0icwwcl @10u,3 dyer0l @2da,3 @3vi,4 @10u,4 @a,4 e p 1q 2 ba1bcn @lv,5 verl \
@zi,2 cch3i9 @10i,4 6 cp9p @lv,5 dc70f @c,2 13qluv 0 1 1dhi7 @1l1,2 7armx @f,2 8pf2j 0 1 ytndh @lv,2 i1e13 0 4 ma3sx @c,2 2h3idv @1ky,d 5 1 gjdgxm 1 1 \
89oqgt 1 1 2d1x9y 1 bremf @6,2 14uh4a 16iymz 1 b @f,2 2 @f,3 @r,3 @o,3 @7b,a z @1bq,6 @2d4,6 r 0 1 gjdgux 0 1 10 0 @bb,4 @2bm,q q @22w,6 6 0 1 fkjlkc 0 1 \
ytvcl 0 @3mm,5 @16,g s9k7j9 @3w,1 -p3pwx @51,1 48jdb3 @4,1 3thn5 @77,1 ixqvp @4,1 4n5ln @8,1 -7s187 @1ks,3 1eugfp khsf5y i -r063deeh 11y9yr0ao r \
35vy7x2e70ir 9exot1lpxcsg 10 -8rha96h cpka37kblmo 19 62uqcg966jlxsee37qu7f3yim2av26j4x esnwh5d63ynrrhga3rn9bf07uyc15bs2rk j 1nm4hmlcuo89h9 nn05vw00plt0g \
s 36pan31kaabl1fvk3 1196avch9rvtdpy4g 11 -u26x555o8jcv3g5 275zw3m0p9r3xnn0g 1a -20j2as61ynsmukr8d1k9ft3al2omz0ina8ihfx \
5bm4ji24nkqszc205zkw23csfieuffbctxa0hs t mf62gps3xhqx18c3clyg329 hgxz2yrtjas7483ix0fy790w 12 -85wsgkfz92kqx6dlgn06figd 17ocxpexju8yhsk8taj3vi4k8 1b \
1mg0nnxuv9bzrj99ln0e0xqekhdk62m62t0c92n1cc8zysr 3ta63vzfqsbkmktgymwcacicc6pkfx5ob3ltxyuhoi0ccfk 1k -6wilk69vmf5qwmguje2o grnbs3frpj9f9bev3jyh 13 \
-ndovt17friwt8q7osgo8n025t4zmpa92xqx1 4if0hdnqpq5yn5mk0kwdzs5nsy4v85cgh63k2 1c",
  "gaoe57vxekj0ida8pjb9mu3d1gp8w9wv7nl0hmsexih7rkcrc54wxkdb40 piwj130dubnm8dy4nn0buoml8azio5yfwbx44rnog54lt2x4g6z1wl26yp 1l \
26yie2yx1zheyxvs32pp5j3zz0ow52xakg00 297i8otvcv2zbkta0ag6zw2twh2fm2o88l1s1 23 -1tygl8rmwbxo05xow6c4vy8df9qs2frrw4etc 0 1d \
-3t8qmba36cpcmow75ygzbsojl52rv7pqmegc2l8btlgw263h95t94qc6xipdvt5ew7eky3i 478dcgqqen9frs46z7dy90bo63a77jry4rdv2g0avttajnslcq3yo0c5lvqhvuigx04p1zaj 1m \
-i1v5oz9wqdfny4dxkcjf6se9lbjeez4lcbizbe1mgpt0o9s34 2o89r12inwdkg8dyv8k3j61bxs8cqglaa6ypiy1393ve4q7m3z 24 \
-fbob5qrlathbefd33nnkp94aqacvlpunteqn21iltg1lu46io 0 1n \
1zgv17ubxjvu9py7f3t9axqh00cfwsich2uiz81wgfuicl2jhnnnuoe50txqpmtlwte19urt0hu7c8p2ndhyanzkkp6fglyf0lx5ve8ha03k0 \
59r2bzm867bosgow2a3daw69tso41sis9at50r0hncgcuokxtsybe73i30lqfxr2ylgf0di2axqfvihrb1qwjliy2w05k9eg9syzei8y7doch 1w \
-3nsvs05gdcdgyidls13xqoxztp5x02zxj4fyhghif95sjck9yd5y4gg31uzlavu9iba7puaq11upf4kocenyr7xehpdcc3bo4wm56zauv2olc 0 25 \
-36pt4a1unnr6zv3zar9l0b7iaxgrr7s27ied2d4ovi64ecfct4kn2iuvv99fb6jbzx16m92ddfxg9isgx5mpxquq5wz2jtwaxnrysbuxhc 0 1x \
-57tzdcpp22a8fh2k4lulmmvz4znzrorxtgo7e8f82bafotmnzlzxtl4xztw1aq6h24s30ym4gbotn08zzdkbaynpsb70gkuhs55z5of376bn01osn2rq \
6cwz4ykcpz9makfs7kt1buduc33mbyz0jpoqpu4os3678njtp4g0pe8fi8cj61xrrgfdn59mu8ei9cjtk4eqxlecntpr1hfbwn05sepkcnq2qdl9zz3l 26 \
ct0obewd0e7rcpyrw85gny50ghnszoyafwgtn4zadgyzfvvj3mlzfe19mk3p1vgs4cm4wth1b4ev5pjulsnb44mn7axxn8jpahak7f9xtws6pekouhk \
f9ecbwk1qcn33rga3sc36tq0t08osqc1bb8zblwuo7m2z64doao1oy5u0k1a04ng8amiccn4eykf0u4dcakzu85n6s47arf6z4t6ozayfzc6k3tgsqn 27 \
-9b1jws9lzauoy03mrbo6ko80gcbc74k5tvyhvlhxiprjpfjvp0jf9tc4kkvgcf6xn4b8jbk9mpf0b4h2zx3m91k91yhov0d2k3orjzztqtm70p14m3z8lh7bolc \
h9mt9bf1rbejk39dchgrdafyts7se7a4ka06mxukd8fywmkd3xa5rt1bodvn4ky4gjq8f98r6nde0z50nk74u99wc1ir01mir7j00y2pu2o3kywh13mmq85aumh uqomqx @29,1 12aml1za415t \
itvdm37fupkw 39djago2dyqtyt7w1ovpb k3z2m45m3ub67fxko8tmo @11,1 plrgwvlaxwbmi3i869av0yxurz3i1uifccy68 @u,1 \
15bpnta78f9jszbwcdggdn1w4i7v8vdsemj47arksoqpdel3vnk @q,1 \
22npt7ywrb33i98ofm1br38vvx55h21ydnkre0534kdbbo4ex5jx0u23w4vpjxhjrbg3n2qaxapqjmrn2xzry97x81qhlhcpmhtxzwkr384pvk \
19s70zpo571x9bacubd09kh62f0q2e703xxqxytqk0mu8xid50w052uhi1o3u0dycovvj11xd8vp92id40vqziogxkcclwa9kxefk2xwvby0jobgee7x \
101haz2vjlijmq3ii6idlpwb1mtyuvxlruvj7b4rg6z7s98bzzjnixbrlnyml0p2a7g7z931gxkqz2cjfuetx70sgp20lztdc70lkhcv15l1k957v6nqecu8 @f,1 \
1cb72lsiddrq497q63ejc26dq7n8ih3o40x1tpjjt9p0dvpgxvrmjvfmlm0um4auymethf46murlatx12gq2arprvl6nbesj3do8yh06ul91xbpoje6rhmf7knhphhxc \
di3p2olzjybzhxvfidj3epc60kiuazws4bzgxr3f3qkezujr2gsz43b3glpdhwf6z0s474k9vtlqnh4hkb362q62ax7jyzmsgzmy4fud569aeurnj0npm8tex9o0ud91et \
wspxjiz14rwa5i5b1ilwicwd4aep7gfbsizn430m697kdz3by5s66mhsjzvzwai6e7idhk3wk6vxu1drhkujbcfxdpja3aw23iwjz0gfsv4s7bl0648zb9hcx9s7gm79kkx8xs @a8,6 @1v6,2 \
-1bo32l @q,1 5o0ff @2xt,3 @a8,4 @w3,2 1c1vtd @4,1 1esvt1 @2ni,9 @8,2 vmdxz @s,1 @a8,4 @nv,8 cir8xyrubex8mvutp @1v6,3 o5snq1 @3ux,5 @2ni,4 @1v6,4 @c,2 e p \
1u 2 6nonxz @2ni,b 6v8b37 @w6,5 3eemv @1az,5 51z5h @c,2 18f4mx @9,2 auvkx 0 1 raorz 0 1 16c4l @245,2 3oay3 @21,1 7 fmhx evu4g 4 3cxxr @9,2 2bzs7p @2ni,k \
@1to,3 15 @1to,2 89oqep @9,2 b @248,5 @2ni,j @9,6 @24t,5 @1v0,3 4pstwv @6,2 2ye5qq @6,2 b @2p3,5 @1c,4 @2ww,m @ae,4 2 0 @19w,4 333lop 0 1 dg9v7x 0 @1kv,4 \
@4h4,3 2 @l,5 @16,e ab2xir @4t,1 -x1t2d @47,1 4gidl bwo3k 3s8vd @7j,1 grjh ilsnk 1v6z 3pyj4 -2y21 9awbs q 9 115l57 7ndt5r i -1gc6w825 2tzs4so0 r \
1g2brs14iy5v 2mvr7vkckyo0 10 1cznqmbbd 2wp3yrdrjeo 19 lnr9rpu61o8m15exrlc6xjlj6gv3sc1 13ri0c9vwpfmrajm7foz6u7quqj1ha2rk j gisv9c5rj5z7 6s4xt42lcn1c s \
4m7v59m0x69cbd827 1r351xjtva7ibdzpc 11 -21hqhm3jid664x9 2eipg0r70qccrym8 1a -1s26xcgjfpal2oelhlx92wak1kvnfg5ss8isr 4rbpd74v9pem85hg9p43jy2fx8rcrd5u0ezy8 t \
1494fe3l5ww2ocrswbqs1d 1k37tr11hky7m2iqvkqsdc0 12 -7wjgtphrjsixj4y33fn6gd 1vb26wfndwc94vtp1w3cg00 1b 9jqdk2oy4hz5fch7xla09kimw2yytjwcl995ais67 \
qd2svssy691pmhhauvp4ip1lw697abykgh6isivz0 1k -1uxx2l1ebagwgmi4g 4isj1m8mkrrhxy27r 13 -lxfavhdxdmfq71tv5psfm0m8v3obtt3zvh \
40fn6opa55mlc3j53jbi388ki56yxeeqdy6 1c 1xbn6p4josw1neuhyf328tsrsu40leavn0s7ymsbnia1fthdy1rkc65mo 2qd1njnn3s65ftxip35hmpwiswwr8urejp2tbxsh5fn92c43xmu6pta2p \
1l 71iykve64ujimw3qvuuckqwjtspyx93fuo 8oxw8hirz66y87nh1nux6zukfb93od7x681 23 -2izbvttwhmdyyp4y25yu9v0zl91fhhedc0 2vcugoa5xqtdm75fv9j4oroyhlvqn8nr51 1d \
-ixk5v2qflozugqi9ngpgvpbvfm75myjl3s3m2zqe91pbv1qh2zpa3uzk7kbzhkog3i5eg b36bthcvc6iww75zrxgfxiubvbg00d7hbwjgh99lce7quwqicejzmjzdd4fd3ytjixzqlb 1m \
-587hplrksj87ndpebhpbnnk1ek5avv12mpxzko9p3doz8un4 z9zfmc5fct2hebjyuz75tkatleh93tgkcl2gl9ph1j53e2fz 24 -g8alx3w8uatsn46sz9zl4n4oo73kudihxfjgmamb2tasxv5s \
2xtyav0ga2f7g6ynwkxlhgowgs7frbgdp1r7drt4f4lfa67bx 1n \
86r5vw4c5f37barbqdftbrvl60ftmy5qkbm1lb68cm3isvgwe2kmfcfcrrx01161da8jmi047fn49rygogj93kmx4l02v9nu4m6t6h8px4w \
kl1w3684l42ltwo9ep9ofkncyd8ta8douqtfwj2w55sqikodgzo283nn6ce3l0e6w1isp2mqyu5c4f40ebwe2nyijrsgzmtkcjj4qcwmonb 1w \
-eojhwgpt7ytnc7ez4zr6ocmmzv8c8xbnes2swhdvhde1ssk75j9u0ha87wl29c45zsfxol0618yul58d5hnnytl6fkbmfy1eja7pr4ixb0g 0 25 \
-yz15kdcjxz0lwjt2xt31lpdkv57an7kaqx8377fw36t27vf9pvrtui0nr3cwwrj49bmbajp7k1d983z5zpz205i5f1vo36f7hixbdtz4 \
1pr5o9iodrc7thq0s83t1apy2v3qfup52k8gbpl8ofhe7jq14ez06oayxj16ar16ko4ke37w8wig0d9c16zp67zvjnbdeywgp1mle72pw1xx 1x \
-c2atwfof5fgnoccadfapqw5qermcdcxsh5eu5uc9pc40flnrqy8birrlzv6tkt7fcudr3fxncn7l5qzopk3rjh27vvvwuydaec9xoz2j9cp5cll4j7 \
ez4gsrxlurixlu1dtueoxsc5p3e80mj4cx9109p345k6jvsnb41uccl973toe9s4bsvw2monbigpez9t9bwn00ngchkmum5lpt74g68kyw9gtx5cd0 26 \
311w2p1099nsyke7g04720bgv0r8gt08eh04sqrm34fdgu45ik24yv00olsygi16xi1unj4xhurl3luxpt3ybk9k9f5rmou6surdjdfzhnqqegy8v4 \
3qs476zegovqegicgglo8g31f9uk05ms38b992f9s1e1myy5ts0gl35baryf3kg12y7z0no5tvm6cqtgbbz5r05v34e5pnjefgas41k58q2d7hac39 27 \
-1rexoi61b0958mz16g0g0tum5f9pi9p1jrvhg52wne5ja81ve429qepfugrmccjcj46ep8nb3ymgt16xmrdo20ly0bzchoq6u59ry24oa9e4mfnnxvi899ev4 \
3d49lqfv0z9zwszu6exwaabxbsw3m99xv9zfuhju6gmlxv325j12sfa9eqem4nrklds94f0umow65sc0z2ippdjr6p8y1fxtxqnado9nn0kvve110dpf0jy9v my5fh9 @2j,1 qd7e8cy9v \
c57sxzq39c dkdl4upvqbahtu6n9 22rpzmfi2erkdhwzcw @11,1 3niwavbfrlrdapnngei0hpfttl0vr94tw5c0 @u,1 h0hxs2gobjgov6mvb2bt4pj6djoyh2czgdv4iyje6kglq330g @q,1 \
8w81ujdb4ahdjfqz4ha0nppdlsq2dr22p50a7mdgjfg3zt57vkgzctsfvrknccaqa4rlq9shpfcv4ng7qfzosj6pvtv46wmanxc5pc2ahgjk @g,1 \
39amkzk9nagibbkktf6h4v6xv0ttvmzflayvtwntdw8620yy35g2e03weuq0ekguqlcc41q2vfiwds44f8efhlvafqneif1uv25cl27eqalvdlget5cups @f,1 \
9hc1ag6bns311blm08w9iadhjnuc21nw7ftpfdbx3sivmuxa3z15opi6xv76cvmxdq4yipm6u478s3ph4nofn61133ca2s8wq32h0dklpa0f1vc5tnsuh4apgjy80 \
fq8wtslm679tjnamwz3r1e0vg1m61nxjurmn96cazfjvd87oxwprcbcjwvjqq63a8y8uc6v5nzbcmxck9ggw2i2jc6g49uiaqeg2d8lntton7uk9ink1pynqiz558cot \
12caw6imvg630bfg70l2x8zsw51a6865r4vzyvkr8lv2vu7ts3yb1wyjsjt4wfuztl73qx79vgwddx1yqt1zuq59p2byiy0a7h6sx0qcwhe42183ryq1ergwwayf94sscfthc @yf,4 -znzml @31,1 \
-2qfxd 7fx28 -2tcbm7 @q,1 9lotd @9w,1 @aw,4 -3m9dx9 @6,1 -2667vh @3l,1 -s1zn @4,1 3e39ft @4,1 @2n6,6 @3pc,4 @ak,e d0x4199oj32o6uxsf @ak,5 @aa,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0488Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0488Rows : Rows :=
  SourceModel.build half0488Geometry HalfCapacityData.lines
def half0488 : Input :=
  mkInput 162 2 .bound
    (11252772961937336770637154667991884309790560894453488026206540178937124158469 /
      67590198748609518833507132713292942117507625791425312500000000000000000000000)
    half0488Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0489Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0489Rows : Rows :=
  SourceModel.build half0489Geometry HalfCapacityData.lines
def half0489 : Input :=
  mkInput 163 0 .bound
    (2570260173730889193773214853917250201354671 / 12499999900000000187500000000000000000000000)
    half0489Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0490Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0490Rows : Rows :=
  SourceModel.build half0490Geometry HalfCapacityData.lines
def half0490 : Input :=
  mkInput 163 1 .bound
    (896921725663172140544307842782736505363841603915662368423917764291377 / 5407215926924841141304776323587316987337195000000000000000000000000000)
    half0490Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0491Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0491Rows : Rows :=
  SourceModel.build half0491Geometry HalfCapacityData.lines
def half0491 : Input :=
  mkInput 163 2 .bound
    (45188426060360432221171436464382154836792800917021591780898762930846825833673 /
      270360799860932429032362972820808227569161628165701250000000000000000000000000)
    half0491Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0492Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0492Rows : Rows :=
  SourceModel.build half0492Geometry HalfCapacityData.lines
def half0492 : Input :=
  mkInput 164 0 .bound
    (50545840072683960426592879440910235199806461 / 250000000749999999000000000000000000000000000)
    half0492Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0493Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0493Rows : Rows :=
  SourceModel.build half0493Geometry HalfCapacityData.lines
def half0493 : Input :=
  mkInput 164 1 .bound
    (146557326692586466361162434230088462997711114830753474782760471111055169331177 /
      901202652685068214575849006829627390027093504220935000000000000000000000000000)
    half0493Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0494Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0494Rows : Rows :=
  SourceModel.build half0494Geometry HalfCapacityData.lines
def half0494 : Input :=
  mkInput 164 2 .bound
    (37141778122215881788301724548864406217819800623930322132173249828015915045487 /
      225300662945966390022093870819707834023968501582850625000000000000000000000000)
    half0494Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0495Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0495Rows : Rows :=
  SourceModel.build half0495Geometry HalfCapacityData.lines
def half0495 : Input :=
  mkInput 165 0 .bound
    (533178116576630769185897099791455298354127 / 2499999977500000050000000000000000000000000)
    half0495Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0496Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0496Rows : Rows :=
  SourceModel.build half0496Geometry HalfCapacityData.lines
def half0496 : Input :=
  mkInput 165 1 .bound
    (8723151371033005196338406969483502136931739752537620060300161593574589561691 /
      56721750680359670816950130905554860487997934435840125000000000000000000000000)
    half0496Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0497Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0497Rows : Rows :=
  SourceModel.build half0497Geometry HalfCapacityData.lines
def half0497 : Input :=
  mkInput 165 2 .bound
    (178475756175022620051943109271932893995225029361397551098594010312353819822003 /
      1134435013607193416339002618111097209759958688716802500000000000000000000000000)
    half0497Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0498Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0498Rows : Rows :=
  SourceModel.build half0498Geometry HalfCapacityData.lines
def half0498 : Input :=
  mkInput 166 0 .bound
    (52591641828850956364119599989921792349546143 / 249999998750000001500000000000000000000000000)
    half0498Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0499Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0499Rows : Rows :=
  SourceModel.build half0499Geometry HalfCapacityData.lines
def half0499 : Input :=
  mkInput 166 1 .bound
    (53050132014272362925203482334555000450524516013050069744088198311653682592581362808481 /
      349056931103378043351028142606719252465524639926877990197415000000000000000000000000000)
    half0499Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0500Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0500Rows : Rows :=
  SourceModel.build half0500Geometry HalfCapacityData.lines
def half0500 : Input :=
  mkInput 166 2 .bound
    (3152128568299984864890333776115257401775982974753348193914057962945104674141 /
      20137899690107635253766915904412491550273000565533750000000000000000000000000)
    half0500Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0501Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0501Rows : Rows :=
  SourceModel.build half0501Geometry HalfCapacityData.lines
def half0501 : Input :=
  mkInput 167 0 .bound
    (221467271719589136209506906119550001224073445845443 / 1041666664583333332291666668750000000000000000000000)
    half0501Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0502Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0502Rows : Rows :=
  SourceModel.build half0502Geometry HalfCapacityData.lines
def half0502 : Input :=
  mkInput 167 1 .bound
    (27012165201962564120089135261391052907465668006708993656825761831691368187969773650341 /
      170165250849922248503627811004191879122962705195376803318597187500000000000000000000000)
    half0502Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0503Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0503Rows : Rows :=
  SourceModel.build half0503Geometry HalfCapacityData.lines
def half0503 : Input :=
  mkInput 167 2 .bound
    (10896261934826710974841102606476067990829354782212132840664257451851032364017 /
      68066100680299402939080341002206070158886568871680250000000000000000000000000)
    half0503Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0488, half0488Geometry⟩,
  ⟨half0489, half0489Geometry⟩,
  ⟨half0490, half0490Geometry⟩,
  ⟨half0491, half0491Geometry⟩,
  ⟨half0492, half0492Geometry⟩,
  ⟨half0493, half0493Geometry⟩,
  ⟨half0494, half0494Geometry⟩,
  ⟨half0495, half0495Geometry⟩,
  ⟨half0496, half0496Geometry⟩,
  ⟨half0497, half0497Geometry⟩,
  ⟨half0498, half0498Geometry⟩,
  ⟨half0499, half0499Geometry⟩,
  ⟨half0500, half0500Geometry⟩,
  ⟨half0501, half0501Geometry⟩,
  ⟨half0502, half0502Geometry⟩,
  ⟨half0503, half0503Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0488_accepted : GramData.Row.Accepts ⟨half0488, half0488Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0488_check : half0488.check = true := half0488_accepted.1
theorem half0488_source_check : SourceModel.check half0488Geometry HalfCapacityData.lines half0488Rows = true := half0488_accepted.2.1
theorem half0488_box_check : SourceModel.checkBox half0488Geometry half0488 = true := half0488_accepted.2.2.1
theorem half0488_geometry_check : SourceModel.checkGeometry half0488Geometry = true := half0488_accepted.2.2.2.1
theorem half0488_role_check : RoleBinding.checkInput PartitionData.boxes half0488 = true := half0488_accepted.2.2.2.2
theorem half0488_source_rows : half0488Rows = SourceModel.build half0488Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0488_source_check

private theorem half0489_accepted : GramData.Row.Accepts ⟨half0489, half0489Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0489_check : half0489.check = true := half0489_accepted.1
theorem half0489_source_check : SourceModel.check half0489Geometry HalfCapacityData.lines half0489Rows = true := half0489_accepted.2.1
theorem half0489_box_check : SourceModel.checkBox half0489Geometry half0489 = true := half0489_accepted.2.2.1
theorem half0489_geometry_check : SourceModel.checkGeometry half0489Geometry = true := half0489_accepted.2.2.2.1
theorem half0489_role_check : RoleBinding.checkInput PartitionData.boxes half0489 = true := half0489_accepted.2.2.2.2
theorem half0489_source_rows : half0489Rows = SourceModel.build half0489Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0489_source_check

private theorem half0490_accepted : GramData.Row.Accepts ⟨half0490, half0490Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0490_check : half0490.check = true := half0490_accepted.1
theorem half0490_source_check : SourceModel.check half0490Geometry HalfCapacityData.lines half0490Rows = true := half0490_accepted.2.1
theorem half0490_box_check : SourceModel.checkBox half0490Geometry half0490 = true := half0490_accepted.2.2.1
theorem half0490_geometry_check : SourceModel.checkGeometry half0490Geometry = true := half0490_accepted.2.2.2.1
theorem half0490_role_check : RoleBinding.checkInput PartitionData.boxes half0490 = true := half0490_accepted.2.2.2.2
theorem half0490_source_rows : half0490Rows = SourceModel.build half0490Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0490_source_check

private theorem half0491_accepted : GramData.Row.Accepts ⟨half0491, half0491Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0491_check : half0491.check = true := half0491_accepted.1
theorem half0491_source_check : SourceModel.check half0491Geometry HalfCapacityData.lines half0491Rows = true := half0491_accepted.2.1
theorem half0491_box_check : SourceModel.checkBox half0491Geometry half0491 = true := half0491_accepted.2.2.1
theorem half0491_geometry_check : SourceModel.checkGeometry half0491Geometry = true := half0491_accepted.2.2.2.1
theorem half0491_role_check : RoleBinding.checkInput PartitionData.boxes half0491 = true := half0491_accepted.2.2.2.2
theorem half0491_source_rows : half0491Rows = SourceModel.build half0491Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0491_source_check

private theorem half0492_accepted : GramData.Row.Accepts ⟨half0492, half0492Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0492_check : half0492.check = true := half0492_accepted.1
theorem half0492_source_check : SourceModel.check half0492Geometry HalfCapacityData.lines half0492Rows = true := half0492_accepted.2.1
theorem half0492_box_check : SourceModel.checkBox half0492Geometry half0492 = true := half0492_accepted.2.2.1
theorem half0492_geometry_check : SourceModel.checkGeometry half0492Geometry = true := half0492_accepted.2.2.2.1
theorem half0492_role_check : RoleBinding.checkInput PartitionData.boxes half0492 = true := half0492_accepted.2.2.2.2
theorem half0492_source_rows : half0492Rows = SourceModel.build half0492Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0492_source_check

private theorem half0493_accepted : GramData.Row.Accepts ⟨half0493, half0493Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0493_check : half0493.check = true := half0493_accepted.1
theorem half0493_source_check : SourceModel.check half0493Geometry HalfCapacityData.lines half0493Rows = true := half0493_accepted.2.1
theorem half0493_box_check : SourceModel.checkBox half0493Geometry half0493 = true := half0493_accepted.2.2.1
theorem half0493_geometry_check : SourceModel.checkGeometry half0493Geometry = true := half0493_accepted.2.2.2.1
theorem half0493_role_check : RoleBinding.checkInput PartitionData.boxes half0493 = true := half0493_accepted.2.2.2.2
theorem half0493_source_rows : half0493Rows = SourceModel.build half0493Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0493_source_check

private theorem half0494_accepted : GramData.Row.Accepts ⟨half0494, half0494Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0494_check : half0494.check = true := half0494_accepted.1
theorem half0494_source_check : SourceModel.check half0494Geometry HalfCapacityData.lines half0494Rows = true := half0494_accepted.2.1
theorem half0494_box_check : SourceModel.checkBox half0494Geometry half0494 = true := half0494_accepted.2.2.1
theorem half0494_geometry_check : SourceModel.checkGeometry half0494Geometry = true := half0494_accepted.2.2.2.1
theorem half0494_role_check : RoleBinding.checkInput PartitionData.boxes half0494 = true := half0494_accepted.2.2.2.2
theorem half0494_source_rows : half0494Rows = SourceModel.build half0494Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0494_source_check

private theorem half0495_accepted : GramData.Row.Accepts ⟨half0495, half0495Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0495_check : half0495.check = true := half0495_accepted.1
theorem half0495_source_check : SourceModel.check half0495Geometry HalfCapacityData.lines half0495Rows = true := half0495_accepted.2.1
theorem half0495_box_check : SourceModel.checkBox half0495Geometry half0495 = true := half0495_accepted.2.2.1
theorem half0495_geometry_check : SourceModel.checkGeometry half0495Geometry = true := half0495_accepted.2.2.2.1
theorem half0495_role_check : RoleBinding.checkInput PartitionData.boxes half0495 = true := half0495_accepted.2.2.2.2
theorem half0495_source_rows : half0495Rows = SourceModel.build half0495Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0495_source_check

private theorem half0496_accepted : GramData.Row.Accepts ⟨half0496, half0496Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0496_check : half0496.check = true := half0496_accepted.1
theorem half0496_source_check : SourceModel.check half0496Geometry HalfCapacityData.lines half0496Rows = true := half0496_accepted.2.1
theorem half0496_box_check : SourceModel.checkBox half0496Geometry half0496 = true := half0496_accepted.2.2.1
theorem half0496_geometry_check : SourceModel.checkGeometry half0496Geometry = true := half0496_accepted.2.2.2.1
theorem half0496_role_check : RoleBinding.checkInput PartitionData.boxes half0496 = true := half0496_accepted.2.2.2.2
theorem half0496_source_rows : half0496Rows = SourceModel.build half0496Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0496_source_check

private theorem half0497_accepted : GramData.Row.Accepts ⟨half0497, half0497Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0497_check : half0497.check = true := half0497_accepted.1
theorem half0497_source_check : SourceModel.check half0497Geometry HalfCapacityData.lines half0497Rows = true := half0497_accepted.2.1
theorem half0497_box_check : SourceModel.checkBox half0497Geometry half0497 = true := half0497_accepted.2.2.1
theorem half0497_geometry_check : SourceModel.checkGeometry half0497Geometry = true := half0497_accepted.2.2.2.1
theorem half0497_role_check : RoleBinding.checkInput PartitionData.boxes half0497 = true := half0497_accepted.2.2.2.2
theorem half0497_source_rows : half0497Rows = SourceModel.build half0497Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0497_source_check

private theorem half0498_accepted : GramData.Row.Accepts ⟨half0498, half0498Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0498_check : half0498.check = true := half0498_accepted.1
theorem half0498_source_check : SourceModel.check half0498Geometry HalfCapacityData.lines half0498Rows = true := half0498_accepted.2.1
theorem half0498_box_check : SourceModel.checkBox half0498Geometry half0498 = true := half0498_accepted.2.2.1
theorem half0498_geometry_check : SourceModel.checkGeometry half0498Geometry = true := half0498_accepted.2.2.2.1
theorem half0498_role_check : RoleBinding.checkInput PartitionData.boxes half0498 = true := half0498_accepted.2.2.2.2
theorem half0498_source_rows : half0498Rows = SourceModel.build half0498Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0498_source_check

private theorem half0499_accepted : GramData.Row.Accepts ⟨half0499, half0499Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0499_check : half0499.check = true := half0499_accepted.1
theorem half0499_source_check : SourceModel.check half0499Geometry HalfCapacityData.lines half0499Rows = true := half0499_accepted.2.1
theorem half0499_box_check : SourceModel.checkBox half0499Geometry half0499 = true := half0499_accepted.2.2.1
theorem half0499_geometry_check : SourceModel.checkGeometry half0499Geometry = true := half0499_accepted.2.2.2.1
theorem half0499_role_check : RoleBinding.checkInput PartitionData.boxes half0499 = true := half0499_accepted.2.2.2.2
theorem half0499_source_rows : half0499Rows = SourceModel.build half0499Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0499_source_check

private theorem half0500_accepted : GramData.Row.Accepts ⟨half0500, half0500Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0500_check : half0500.check = true := half0500_accepted.1
theorem half0500_source_check : SourceModel.check half0500Geometry HalfCapacityData.lines half0500Rows = true := half0500_accepted.2.1
theorem half0500_box_check : SourceModel.checkBox half0500Geometry half0500 = true := half0500_accepted.2.2.1
theorem half0500_geometry_check : SourceModel.checkGeometry half0500Geometry = true := half0500_accepted.2.2.2.1
theorem half0500_role_check : RoleBinding.checkInput PartitionData.boxes half0500 = true := half0500_accepted.2.2.2.2
theorem half0500_source_rows : half0500Rows = SourceModel.build half0500Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0500_source_check

private theorem half0501_accepted : GramData.Row.Accepts ⟨half0501, half0501Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0501_check : half0501.check = true := half0501_accepted.1
theorem half0501_source_check : SourceModel.check half0501Geometry HalfCapacityData.lines half0501Rows = true := half0501_accepted.2.1
theorem half0501_box_check : SourceModel.checkBox half0501Geometry half0501 = true := half0501_accepted.2.2.1
theorem half0501_geometry_check : SourceModel.checkGeometry half0501Geometry = true := half0501_accepted.2.2.2.1
theorem half0501_role_check : RoleBinding.checkInput PartitionData.boxes half0501 = true := half0501_accepted.2.2.2.2
theorem half0501_source_rows : half0501Rows = SourceModel.build half0501Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0501_source_check

private theorem half0502_accepted : GramData.Row.Accepts ⟨half0502, half0502Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0502_check : half0502.check = true := half0502_accepted.1
theorem half0502_source_check : SourceModel.check half0502Geometry HalfCapacityData.lines half0502Rows = true := half0502_accepted.2.1
theorem half0502_box_check : SourceModel.checkBox half0502Geometry half0502 = true := half0502_accepted.2.2.1
theorem half0502_geometry_check : SourceModel.checkGeometry half0502Geometry = true := half0502_accepted.2.2.2.1
theorem half0502_role_check : RoleBinding.checkInput PartitionData.boxes half0502 = true := half0502_accepted.2.2.2.2
theorem half0502_source_rows : half0502Rows = SourceModel.build half0502Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0502_source_check

private theorem half0503_accepted : GramData.Row.Accepts ⟨half0503, half0503Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0503_check : half0503.check = true := half0503_accepted.1
theorem half0503_source_check : SourceModel.check half0503Geometry HalfCapacityData.lines half0503Rows = true := half0503_accepted.2.1
theorem half0503_box_check : SourceModel.checkBox half0503Geometry half0503 = true := half0503_accepted.2.2.1
theorem half0503_geometry_check : SourceModel.checkGeometry half0503Geometry = true := half0503_accepted.2.2.2.1
theorem half0503_role_check : RoleBinding.checkInput PartitionData.boxes half0503 = true := half0503_accepted.2.2.2.2
theorem half0503_source_rows : half0503Rows = SourceModel.build half0503Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0503_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0488_check, half0489_check, half0490_check, half0491_check, half0492_check, half0493_check, half0494_check, half0495_check, half0496_check,
    half0497_check, half0498_check, half0499_check, half0500_check, half0501_check, half0502_check, half0503_check]

end DiskCovering.N19.Hexagon.GramData.Block029
