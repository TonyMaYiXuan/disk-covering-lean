module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block002
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7119, String.intercalate " " [
  "g 7v 8w 5v 5k 2v 0 kx m8 1df 18g 1h 2s 2w 2 bfepx9 89oqgw 1 1 5yc1s 2 1 gjdgxs 2 3 0 2 7pfg9 9awbs @c,3 1 8edj @c,1 5 1 0 @9,3 4 5mhx 0 1 1mml1 ntc74 \
1 1stsf 3b2ozk 1 67pkn 44ud8g 1 50y71 @6,2 1kjp3 117lb4 7 8bxyh @r,1 4 19n6l3 @1c,2 3nfet ntc74 4 @13,3 @10,4 @3,4 4 1 gjdgxq 1 1 89oqgv 1 2 0 1 6 0 1 2l \
@c,2 89oqe9 @c,2 11 @6,2 6 @6,2 3 0 @l,4 3 @u,5 @16,4 @9,3 @1f,7 @3,i p 1 gjdgxr @c,7 2 @6,3 5ighn9 @6,4 e @i,2 1j 0 1 flc6nw 0 1 y1a45 0 1 1m 0 1 j 0 1 \
a @u,3 @r,2 5 @16,3 @6,2 @16,4 @9,2 2 @1c,6 @3,11 c @4o,6 @40,3 4 @6,2 e 0 1 8q6na1 @9,2 7t6tkb 0 1 i @c,2 d @9,2 7 0 1 2 @r,5 @4r,7 @4u,v @3,3 fwe8wz \
@7b,1 -26s33h @7g,1 4z54n tro8w 79j7z 22f6m8 zu4sr @6,1 rird3 0 -1e6rz @c,1 q 9 ovpn7 h61fi2 i -pr99dev9 16e0v5wxs r 1waejdohhz7 4fpg9afgcnk 10 1jng5d \
fruht12y4zr4 19 b65gjyry33oofi2eqn7y7yzl9733 24sg8ibvv7p2pzore52ufavxfx0kcg j 6zcpz3w2tayvn 18g70ydnyipvk s c3vn02wmygrwmmt 2bqg6ilw2ci4xek 11 \
-ihqrwezyem3 2ap8fbpmc3gkv7pj4 1a -191t4rhiouy8jy09illhdzafmbz2gnqk2x 28itc26t8yeftjn1w3anujy1ydj8elrcow t jx95x5nndizhdlta7qezyv 4rsj3bo211knmgp1or4owur \
12 -8gwvkdt8f4ttsj6zfyi8tdp pg85tq8atke5zt1l00p0v80 1b ktx59gb3mnfviz6wwhoymwegyq2lz4b9a2xixb5d 1py8fgscbp2mluvnb2adi00frsoak484zpybk9dp0 1k \
-12sdmf7y8r9xq5ibqk8w 2uldqq02mzalgtfblu9r 13 -6bnemdlpbvcyewc2eeoiruo467paoxu8k1f 9yv00zyfe5rmn6knjpm37rfjldkhingdbgw 1c \
5qnd6ml30ma1jt4xjbttxs2cm2z2q5wqnn6oylg72cfd6f53tyo 8qgui7ra5bj6po82y939w9pe357cemnkvq73yaunpxunbomjig1 1l kpabtanw88xyxra6cd9kzz3zzk4cp337k \
4hhjt8zaiyztzmralgxc8w570mb0olcrld 23 -3eeylkey9igv67co8em2c4ug3tg5m8k5c0 0 1d jsdgw0nlu8jn1ff15s3kjv8lv4t95j7v4p1mklpve9x0bn07qdq8nshf9eo6y9wo \
2fqyh9qhnbntg3wjpj942mt1ktpc1k85vzt4k2lgbiq1dgtz8w0keerjrhfgn7n45 1m -93rbj277n9q0cd0qbxitaor7anbq4nifknci4xptrwxz4gg \
1927gipag3j2ag5e7sl76qjw8oua5f802pwniohqdn4funit 24 -fa22ezjvrgncv0w51vzanx8pcr6n2mhrssyiz50b161gcuo 0 1n \
12yurqdosrs2slubalitn1zvwi0djtul8t7y3cgeuqdeq7zahkc369vbdohj4zrpf9v87artih34c93m5acxkh4lp95tsin2tc \
2zlfa85kyrcjaausy5racqs63boipl4mfvkiotkj5xvid18anlypzxq7o9gz6dayxtwp72l2wlr5z94sumy0gpu2abnrd29bxb 1w \
-683fahbi7q6juc58ice3lov3l0veiopefqf6p9d21yxm6ut5nveyv9o1t3s31j5ddmtd2ngi8s2fj9j8hcazxa1azeivz453b4 \
8ys9uogqwa1luwkeuh9v28ci9z1k4rdvbmpk2gplhtmj33ovytw5zt6n0sexj3wwthq3l7r8pt9hxreejwu1e5i6uyza36rzrx 25 \
-nm9adw52ykoa79cknvu2ldjkuep0nqiejiwdr5moaznndg7t6mp4z4ya3hz6x99k7bun1rbk8cgm2t9yoctkki0klku483k 0 1x \
-ehibfwqpgocp5wu0zysqu6luxmld5p3zqzmroxzfnw0m16ou8v2gsetinvfp89dmzo5ch9d84o1y5wzkccoe82mf8ygka9l8208iekxix \
gbmnba56sngukrrvg71wxpmhztfy3hv3hmiwge0m1mtc1nnt2hfgakpyktj0o8dn0xyomae67upibz98rb8158va9zsszvdlksq6ah3n7 26 \
1btfmhzr8dafzhl9b51eyod2dm9v81dg5otz244y51sfniz073bjb143kfgur32dvw558o684bfzux26c4eiefl7ek8odvhxg1joiio4am \
1cyvxxufkdyejqbbmcl5qt4vhzgbuahlagvkpd61u4wg04yzf7gacvq5vqgl20p4x2tw1uv6ink4izxrq9xo3fqlutzeezm4sqe6ivfaxl 27 \
-2qsmgj30gvtofsgzx9ytih60aij2b8x8cgu8ayl0ehrh3ck3igadjkm6n9dwpw1pkm783d77bz9aa1dwqyopbnmi4mzg5cbdwhu18ym2pudghhcr \
4maeb563me81ri5p7tvpdq5sg7k40bwupd3b6xzwtl2ywrzppi5mj7y2llii1n140oivaahekvue16o1yas9gbzfwldupi1f9z51datgwryqg4vz 8l0pr1 @a8,1 2i0e88f2m7b 3xymg99qj8xs \
@18,1 fr7zin53ta94ekz250jk @11,1 20iebobt34w8gd8v07814un9o9s4int5hc0 @u,1 e9lzbg57y16zl5jl8s8spz74jxf4ixov2k2v6wksb3gh1kow @n,1 \
453l0afr9q54cyo6xltufwhdiw2d28y328sy3m4y9jqdj6epoemtxjk82zruqncluiak38djgciug2jlcjaoi28rzfd4nyoq8zk @g,1 \
bcq8ck1qgmroa0r6p32zwb5wphnq8e1mr91x0h326ewgy3ptph923r4s9ghe6hsceac4dmunmwym31lrgzxwainp2p3wrvjwvz0tu3qtwzri8 @f,1 \
cegb52ostssg4i97htmwqbpjbftzcka1nchfnyp4oe5jeges5uxxqj04zgdwhc9gseurf3evj9vb7rvf19994v0labx812rew5kfchc08liunw9qds00 \
25hqctt3nwhf2lv6135bzdsi4nrchj65kz2mkx16cnw3htge486x5v8k2p2533ik3djqzuqp04kdcusbpvrm73ct54g13bc7ctvkvvwtkahionddie2tqb \
51xdv6xr75o9jqc0t9tni5li1xq5tu6po8ogea4h6uywufg48bpultbsu4h7u8o7t75xgj6op2vufu0kgt6hvtznh49nnde65vgs2fu18ozgrt3ju17t24zev4 7v 8w 0 1 -wya1b tro8w -mbsr \
2z60w -8at9v 1njchs -mbsr 5yc1s kx m8 0 1 -254h17 @3d,1 -5wstn @a,1 -72ow1 @12,1 xrvs5 0 1psp 270g ycp uv4 0 1 c5i9 dpts 1vu09 1ivb4 67qnj @i,1 -4b2xa7 \
@g,1 -1w7fyp @4,1 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk 5amfffguvtmkerf 9m6cnv4zsomv1ts hhavechkrxtvcr duhsbbpwts9vr4 \
1izrb9ovcd1r0bx 3j2yaab8l7r1lua 24qqht @y,1 @dg,4 5v 5k 97 b4 1b 2s @8,2 7v 8w 2p 5k 40 1 1 @ce,2 15zeoh @11,1 1 @ce,4 @dt,2 1 0 1 11554r 0 2 3zny8f @i,2 \
d @i,1 3 @f,2 3 @dw,6 d54sh @9,1 1 n9be9 0 1 5k2kh 0 1 8mfw7 @o,2 r6t6n @c,2 r6tcj 0 b 2gd693 0 1 m9tdf @2i,1 2 1 0 2 @dw,b @1r,3 4 @c,a @g2,3 @6,3 @f8,2 \
3 @9,3 @38,1 1 j @1i,2 d @c,2 15 @9,2 gjdgax @9,2 25 @i,2 1h @f,3 @o,3 @fw,1 1 b @9,2 1 @3f,2 @10,4 @gb,2 @19,4 @f,2 3 0 @3,4 @1r,7 @2i,a @ah,u @3,6 \
@iq,5 @3l,e @29,3 @2f,3 7 @6,2 b 0 1 9 @i,2 15 @9,2 11 @2x,2 4swvs1 @6,2 5v8aed @c,2 11 @l,3 @r,2 1 @jw,2 @3r,6 9 0 @dt,4 @3u,y @3x,j 3 1 gjdgxt @30,5 \
@c,3 2d1x9z 1 1 vc2sb 1 1f @f,2 1i4hvw 1i4hwj 1 2e @6,2 o 0 1 c 0 1 8 0 1 5 0 1 4 @x,5 @lb,6 @3,9 @5x,z @3,i 1rlb5b @8h,1 -2eda3v @3m,1 -28mitj 0 okg03 \
@48,1 o9o3x @6,1 fifl7 0 -wfhd @9e,1 m 9 @c,1 x67av2 i -34b8yr4b 54agkcj4 r rxssatdikdp 1wkqovqp9q4g 10 -1ba5m5 yadcfvcmv28 j 18fk3rd1v sf1u5zxqw s \
-aizrfhqok5ub akopj120hfwzk 11 -4yh7hc7fk8h1 16aqu4481xrny8 t dfvbhi5wpkwu0azj69yh eninf2iakrsfozwxoyb4 12 -hlno3mhi2b200zwdk9iv 39857ck2cm6bhjzbhjmgw 1k \
-2u022k2mxq6ou9c0 jotlm2pemadstlcn 13 2syabjjqkvxh3siviocgm0m2th3whtrr 176vujbcwqjw2zfu4rac6asqu2zth49t4 1l 7z88tu9lqq5bulaa7yzqbw7pjbic5c0 \
12ve9hdtm9hwh33gbhcwk2io5h3fq7g1 23 -djc65xc03absy3hfrefybe0cmuw72f4 0 1d -2fbyfhx7lzq90aoe14e24bnm5pjl6tzv0gs9540z7pt14w \
90jqk7qya73kyymntwda45hlmv5pstc2sgvmy5kcv6lx21 1m -wes8ofsm5wt1y3xmqsnm0xfxobu4n67x5o60p9yrz3ao0 0 24 fm7dpvvjlrj4qk1ykt6dq4788pj0ysizfztrmf3yg0ao0 0 1n \
-1h8tjhvjh9zb20k37ytr8zth0ykm9090mewu3snrmmzo92xu60 1eqy9jmaz6abmfry28e1ilb7eymdwzdunrc8zayjvzl0o70tyip 1w \
-25qp96slg9k3jdd3q89s282kibmhqp0nuqr1bc2pfv2apq03na7 5mzt26h7wp5ahr3s8xk62d8tnuhjnxjen1czx7u7jyc2os3bu2s 25 \
-4e7ba1y5p18gz01x1ujyfbmehp0u2yips0bvic6n0q3hru5mg31 b9zm4cyfteakzi7khv4c4qhnboz3bv2ta2pzufof3wo5dk6no5k 1x \
-27h0jgp1c9wdyfsiopu03phvf7fdzn4omfzxiomonnf7pitoj7p3i2tq0l9k 2cl3dxwedkn5ev9jr2c2xm9puxpu52v5p7j5ww337hl2ag1wckl8ouws07hv 26 \
2lsw5ogq7lff2c5oz2hwgl28tpwinu6yox6bjs0ctuz43lotocrcfxxlw800 0 27 -6dg3un33tru5ooxfjj96kaz89n0xuqxremgs7132j7dkblhx665x7lkfahwigs5t34 \
a5he68piv2ae5tuxirsna8j8qu0oon9agl9lkm8xa3aeao3cpqw7rjladeklz20tzp gl3nfj @21,1 545dcll7 uh7v23v8blz4 @15,1 20j0msotm1ep2flds @11,1 \
66no4ag6sffbbxzo25a2tvqer2i2y6m8 @x,1 31w8tqzltnj1yz36czrpvih386n98walungcjh6n3zvphj4 @q,1 imxgh8ym8yqymt0g83idae0ai85oe20w00x76okwtuee3k9tr28 @j,1 \
60vojq1b9znnb1smo5qp7ecsrr0ohoxp9cd65szpz8vpyqg2xln2redxtyxog @f,1 ppeomnonfy9ki6vxrtcjqm47ntnqkqbmfz152nhe6yv7qg9o035a5mmf6f6fs5wz0wgf0g \
13xg6tgvkwjdi3xlwfwe76qq7nbw1jz6ctkn57gys2rh64lguth9yym0ovnfxio4ogvvdaste5 2g5g8lr5kav2xahpq7js5ygt79kwezz8pr4bkubz7jv11tge88zvnn0er4kcpnveozpczmuhdv6e4g \
5v 5k 0 1 -ek73nl @m,1 1ad4g5 0 5di73 @2n,1 gj3nb @7f,1 @fa,2 0 1 -dfy1fv @c,1 2qnus7 0 1hozgt @35,1 7i6p87 @6,1 @go,2 2cjd 3fgg gb5iv @6,1 @go,2 @gy,2 \
3hntuz @6,1 -1ma8av @s,1 -e6k92v @4,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts \
qoak3tdsnotimyux k266f39gkln1q1vk 2wtc3xf2nakudswof @7,1 o4wd7b @e,1 @gg,4 @gq,4 2v 5k @a,4 1h 2s 14 2 5vkiqj @9t,3 @fz,2 @98,2 2 3s638b @9h,3 5yc1s 7 1 \
0 4 92ifh @9b,2 sia8r @8w,2 88wzf 0 1 plvy1 0 1 xwlm5 0 1 xwkyh 0 7 8gegx 0 4 2mo8hl 0 1 2yiph ilsnk @u7,c a @oa,3 @os,3 1o54vo 0 1 d73761 @9,5 @l,4 \
@os,4 13 1 gjdgxp @8z,4 d 0 1 gjdgwx 0 @ps,5 @1c,7 w @tm,3 gkzat 0 1 5cxhvm @tg,3 @tv,4 12egk9z @2q,1 -gr84x @34,1 kl20x @3f,1 pd6lt @2z,1 vu3at @8,1 \
ds8f bwo3k -496tt @6,1 o 9 kl20x kikeds i -fpzd8grt pbt6n8cg r qhbhn7wnwwh 1vuwpbe221vk 19 204qhehkctmo8c5rh43v6nlov053 gonaurekajvxp8y76uihkujhhojy8 j \
hwva2582uft61 3fjhj3ypc4ce8 s 1r0fewm8ofuv3zs1r 96zmv2yjvaloeeps 1a -elhmuzpudr9w0juxixc2esehd4kkffkjh9 ov766uxz4b9jezky24g7550yc47x5imby8 t \
93n8anizo7qnnjq3m80q6z 21yzdzdkpr087b4ae0z3diw 12 -3qvm1sgizh9lo86v7if4 8fphf5gbrw9qix04365h 1b 2jyif2pf7bg07cd2mvg9k6xmjfxspot6sffvisw1x \
5k2c3veqk1a4ek1hbamjyf1h9mzta0g0zb9rb0mb4 1k -3cs11riut2mbgj7paf40 @6,1 13 -19zx2gnkn881np0xs0hpebzkqv02fiz7r4 4vpa0b7av4ia7x5hwmgbpabrbicf0j0qgz 1c \
r6gsnzfce6425gm3pwav2qsghffi3rtgtkbxj4xlsx2d8x547w0 1biqq5n6wztb26smkkuzquvaoicp7yq2352ub496lf7vfc3usejj 1l alf2ans6g0e2si5u7fvhlexo2681p5a80 @6,1 23 \
-3k4e7c9x51uisw3h5nb0x759b25odwm6tc 0 1d 1k86iuo7bzmbacpcmgmevkknplpjeizpf1oijjny3km7277al6hp2oapc9e9z \
fb2bknryxda5p3ph368hprbqt1wq2x8vui1udsmda43mb1lptzebh8jq3c7ps 1m -2oklvl049emewjb51ghcr079kicw033dsk9hc0 bneixoy1oodi5q93d6d5xdi7wzhctnysltqjwj 24 \
-3b88wiopqi811gvk25297paqpyhitvmd6jsms5c f7jypzkg77tmph9ve7b6qkmsc2bnqqafchtnzgt 1n \
cgzlqssissy02tzbopp1un8dq69m5bug4otq0gx7993h7szzdg0fyicibjpvab6fp8wgqmq62uhcnznr5k2n8xs00 \
12qaax2qui5ag1gnszzvg62w9x6ec4ud6zhk3oxu4qnz3pgcwo7zpq9om1vu1jeb8yiexadopwjo04ctlxb86m4i3z 1w \
-25xcrkom6arwwwkic5zsyjy6n1drncdbdvfxt4evuh9kg2lme7yrlna77kem2vtxwrzzq84c8eaoe85cxj6a17gmbk \
386uwr88jifvc4dzezzmci8otrj70ej3kygob2tie7zxb4d2q0nz56t1u5ni4m6xqvj8rv525pn00d2gtrxojudibx 25 \
-8uxcmj58y9mymsyb47ie1p522w9nhbe3i1x2pkoohfumg52z44flhburngmxx6htwt69m1inzivxb64uo6a88ow 0 1x \
-1fsikbeu0623oznp46vf71i8i41iy0mkrhfttm9cuzptgvjpracvblgjolg8cccg5cqpbjrejq4xqg8oz0h5u054ejrv4kn4x \
1koqevcda090b3knixmxpzepuwb1zbzxwrwb88vvepugisxi4k4ruhpsdinp72916f5hz3ilwjhvuehtz3q0rl3pnxxpcwelk 26 \
28s39iug7xudkk4g9h4do7uhr0nohv7hshd1vbfqseafrzpn3apdymdbrql0uks02fll5hm22ffs6c04il0yp24rmy0la7pc0 \
25y0bg3i99cdx9ewcj91d86qjzf782zx4kcxfu7toqjdpus2f9okafcyil5l57lf4bu27rc348t3aaxiprma1xilsf5ud8k2n 27 \
-8ia7rfpbflkpwiwfa2ydwxyop02hnbeaclbouwxc2sloktta569graj82mvutxujq23s2bjd1edwvq0evo15w11vdatkau2h3283203k \
dnpk36hniurewdf0k03cymtp7ok1a702anhs6ay5pjavbanbqxm5v5n0ggnyv2s5g2c8gm1c7z6y94ijtoczzqnvyvleg65axwfdjbaj 1a5rwd ilsnk 2s2gpx39q0n 4pn9rah554ow @18,1 \
1y2ejovr2kot2x4q9h43k @11,1 1dyepij69we0qghpuyjrlfpltzof9jh15og @r,1 4xkqrvo055n5n3rc9qg2ngtk88ea53yxovc8fy0w @n,1 \
1ebr8t2z2yfvg7sz6dx9n437uo2w75hatxw4o9qvevy67edomr3ns25qrju4v0mn5g4qm5e6gkgcxfd6pc245v83xfk @g,1 \
ie2jri8h8mxf2debzbya1dgsd8hc717o2v5445irjq4x4emgwznk3oslsmfhy2c7z0ypvg3n44xt1jjy0ojn9sug4d1tg59u0ev4 @f,1 \
zw1m374wb4lxccunfnij9xi476535i01t3ugsaal1b3it91t3fkcn59lqldeuhjrdczhhmdjs848rwjlhiibk0bvoabhlh62vfnqg2qmuneo \
1k2ek15nhj8gfehvpw693in3tprqgdtzzcljmllbmgxvdcvrebdxqkgxteuldy3qtlcqz83hi3t5vtznhs4rh1z3y0fm7tbn691jcrifqdgc8ud \
3itye420ibztm4hvoeric87rdukwis6mhdp2ncmi4l4hr1zm6dbzijbsgc3ghq6fdkztbgzx983ek4mv9lf9qyyab56qhonn7qh5e8bpm5gu8prkigw @88,6 -2qnus7 0 1ogpn tro8w -371ih \
@2v,1 @88,6 -1ad4g5 0 2f877j 0 2qu3t1 @c,1 @88,4 0 1 @88,4 k9b2b @3r,1 @88,4 @oy,8 8e0rymmmxup3z1 6x8w5nuyew4xvk @oy,2 mn0twx @88,5 97 b4 @12o,4 @8,2 \
@12o,4 21 2 4v0qod @7z,4 @88,4 17g52x @ma,2 @88,6 c9h8l @85,2 mx2ul @8b,2 4k1r9 0 1 2wrgt @m7,2 odvy9 @c,2 odxq1 0 7 3la59 @f,1 4 2i14zb @9,2 2i0s21 0 \
@88,c 5 1 gjdgxo 1 1 5ighn8 1 1 1dm4et 1 gjdgq7 @9,2 23 @9,2 d @6,2 5 @o,3 @i,3 89oqgu 1 @r,4 @fp,a z 1 gjdgxn @9,4 @130,4 @8q,5 y 0 1 nkdwr 3b2ozj 1 \
d9jjba @l,2 3 @6,2 b @r,3 @6,2 3 @6,2 @id,t m @9,6 @15f,6 v 0 1 gjdgs2 0 1 3i 0 @1r,4 6 @1x,3 @o,5 @1o,k 5vrn1v @62,1 -jq33n @76,1 16rnnd @56,1 t1jhp 0 \
c4jlf 0 8v5g9 0 -35piz @5b,1 o 9 @c,1 vwvc8m i -a9w5dnh3 frcd5l34 r ap0fsziwb09 qe0e5oitgjk 19 ka96br16846brdjtulpzc7wqc4q9 \
3yqtln98qgc7nseu5h8guxi53vpdkw j ox4xhs356oj4v 467ebibsj5fgg s 4j9ulbh8s1ntjnh3 vftuiuajonzojps 1a -l2diht5b8sznus9smy33fwifecybkpe489 \
11sijgyrftiev71v1yc4y4x7hfbwdflr37k t 26s99cn3dm2fu922nzfbix w8xth5tb7ykt37g60kdj8e 12 -9zsd68oq4jmzjr0a7eo 1c59u4we5rsr3pxjhz87 1b \
3lh68s72h02khk5mt2zcsocfp5650z0vc2hkgbf9r c43gcxwdz2cc1ifq83fdaqbxcmidp8vmyxlardymk 1k -iw0a3x0l1btwfc0rx1c @6,1 13 -brmm5kfu8c3oywgtrtmt5dva0re9ex3400 \
ohnvna5lx1ofp7tubp85qr0yolij0gcc8h 1c n5d26u45econc2oo8v17ofb0pccorls4m27qnznp090g4gd50c00 x4a15fn62f8059vy1f0nw3dabarnzb5nlw61t19u97yi88vb0c55 1l \
29xd6ix675z2pgwpookjvqa7p7be2j30g0 @6,1 23 -k5h645w5ramcon6sxgw4de8moxthvhmo00 0 1d j1g6teaezeto9evgvbi7ula2xsro2yx1q2d4h17uh1mxwtu0z8vexr2sud9l \
3jt4telb6siwigqnajxwtdvt66saef46oo6q24u5rfj5sov6npwpyzmnfb24q 1m -5gf4rnnl67zhb6z87l50khmr8cjadutu46x2bk0 s7ymcqto5y4bzu2sjmtpzbhcn9en6yrqadom8dt 24 \
-9055582rhfr1hqnaog4yseki8b65a49oidc0000 0 1n bvv4yhw35bvb7w44lotuzwnunkl6xfsvupreus3ivq6drdsh691k6vy3onkaqxnkhgkliahl4vlv4z89udf9jta80 \
ud483kwh8fstj9kpntv1dhby0d1ojhij4lvpiq2469ce860agc4hn4j3wuits2o2pdb415w0f0cjsje50ku7tb5gv 1w \
-1tq2iv678pwbtinlam2sqh4t36kw8xtx28tfxq9tsky653ab4echcpjo8pw1q8gx6hu022a6mv4obwsqsgmc0ggf0g \
2j3coaqpfpbeglsq4zhl44fzu1351mgjldtn4k66cis16oi0vd0dgxdlbqjkhc80843xc3ho1911ndm6f1qinfxgel 25 \
-70qzxrhqzcfi5wm06rb95uy4exn0z8x4s3fj6oed72ntkrb6oqo0jttc5x7aw02hgyfggblbmdfd8no7717gj5s 0 1x \
-2r7h282a6rlwuqzcqmh7ydnkkhxklhgi951j4ow1xw0j527554szyy13d2hp1snxfcpthi9tovj9uco87oecham3yayd8bii0 \
37qnjaz5d5x4vb7gbmu10q2tnh5m54yj9jwy8dvwennnqjirjm4oohmm8ocoym49lsoe6b30rjs9hjp06pabmo9h404iuuz8h 26 \
qdlsyc1elrfya7fphgrhm0664b67z9uehikgsutwp0lk5esxou8twpcwo1lxrz1e6xy2e0ok9t4yt3u3sausn9r0rx9vmdc \
rldh8krzbnvft4vjp8cn25x20r34su60uhvacdbs1tpx9ns9g05vtpnnri1nqyvdjh0r92v6bvaltq85euld9u5icwjr58n 27 \
-f3g5g2fw2g86kkc3md5tdy8xmn8d5zyl7r4nq4mq969124nzuii0xrjstnkknwl26rew1pi3d2jf5deu03937agltqfe8s2l8ojngnwg \
qm5l53tnxis0vnj1tuas2yvurjloij0ki79sld0d7i4xrynot5dubge7huklvlqicdmc926uxfbvhai5lcw7l0o3dafvwux3geeyvg5n fyfo4b @2b,1 8g5zapevodp ens7v5mgd6v4 @18,1 \
6tcfwi6decoipvzx6igw @11,1 c3khhvhm48hqgouv98o5g3o64sa10t3vaww @u,1 b913ki2yar0gmek6nse36e206l2sh0gfw59hpu68 @n,1 \
1aotbt2yazml90xu802rw0p26qqebru1hpckuui88hc0nkcmqgzj05niwq784yjsovf1ybgsgd4dy3ru69mibaxx81s \
9n7ylwxg3hrelxmcywi3268gyfgufevlsnqup5np7yyz7mkamue21gvuq122vucste16ix92ancsgn30k3uyw0sfc0dkkkxpf \
24wbx2cve2pa2iytb92eorr11o5p0fvszb4gkrw955v578ulx933xd9vbw3q17lqy5qgz2zjc2bexlqpt0u63e259qq4vh7dkzzsw @f,1 \
21a0ug3za31i0qovjukza8lmgyxzlkrma09thqiqqpo3ytzj7t76329ilyl6jqgpvp51cf03nd9my1a3cim9r6cwj0147sothe65rui04hxxc \
2e5woi6l3462b1e5f79f5x8uebe8guikwn554p07vwqhytj7ke25f6r1dury0x0nfpnu1jk7s7u7tcq4bpmnc7gjoz287pz8pnrkys7owwd7dp6l \
5m7m3qiodm5foziggxp5esr63d7svr6m4pvdk8k06w2asforrc8pkhvhcke7cgx8hwp0tqqx8tj88kdjzrj1la1xqqyzyio1jepicvh0h31au2b3jq4g 97 b4 0 @zx,5 -2ya4oz @2t,1 -j69jz \
@9j,3 0 @zx,5 -16rej evu4g 2nldc1 @14,1 @ax,2 @zx,4 @ax,2 @b1,2 @az,e 5866fadypamla8b 3ugxv59749uqtj4 @az,4 @ap,4 57 4g 97 b4 b p e9 b4 kx m8 1b 2s 2b \
@to,4 amw69h 0 @at,3 @u3,5 0 2 25und tro8w 2 2vfyo3 @9,3 @b8,4 @1e8,4 d7o37 0 1 1011n @tr,2 rmvv @bz,2 72hcf @bh,2 d1i0t 0 1 d1gr5 0 b 15ktav 0 1 advxl \
@2z,1 @b8,c d @su,6 @a5,9 5 0 @v0,4 t 0 1 oggv9 19sq85 1 7pfdkc @r,2 u @r,3 @t9,2 6 @9,2 @sx,6 @ab,q n @ks,3 @20,c 4 @20,5 q 0 1 ck 0 1 gjdghq 0 1 14 0 \
@v0,4 6 @o,5 @20,t e @e2,3 @r,3 8 0 1 e4tg6t 0 1 2ek0pv 0 @n1,4 4 @19,j et4kr3 @65,1 -29l9ad 0 -1opsdh 0 1ukrn ntc74 8qa6l @86,1 6k7y5 0 -266xf @68,1 k 9 \
@c,1 y8kepm i -g3d2laal l4udix4w r 28hzbevsftmv fq8eig5rop34 j 3xotthci7 3a0acomb1c s -1f6lwkdokgouz 2ftnfkvwg66gao t 5kxos4rddifoiierv5fhz \
6ec6vveb5o7lgdec4n7z4 12 -42ipzg93yjn9q80 8ww6t2e4wp5pb6d 1k -1v6r4a7h70ki8lc 0 13 farfam583tx9v22medux1xvnjvmds2pz4 9o9znr5rskc0jwai5dih26c7g2551ntbj5 \
1l 1eoun8extnj9svqyiwfs433i801kv7lekg 0 23 -3q1xgxifnh6tgxqkc9pa8ffvaqq9ycvrb4 0 1d -3jtsv2r46g6rvjupw16fql93sc3z1b4qv0ae64z \
fnjam9dgl06mt5ainjouhbayrjlf4xpzdp4fvkv 1m -24o4ta8i3hlyyr9hima6i4jc0u39if99yp6qghs 0 24 fp5ya15zktd4f7qiir2gsuc6w0eqo68f7sgt8g 0 1n \
-s51qeiodzsug5631hfq52ogwfjcjck0yi83hfq2tcsg h7j53sflcyqyo7oxf0jr66st3djti2qti9n4tilcxgtj 1w -65b7asmghiuplrexuzbagc2wcw8u3ukgee4p0eihfi1u 0 25 \
-6gjg4vo0bwwug6e8hk6pf08anabgze8lwisfleb3ol39 0 1x -zf6fdr7now7i130s1f9c4n2h3yy71thl42vq23q7rsg4uufm2d1ck1 \
wuy2qa064qzfahnoc6zwz9by7k2akn5rrj066m7qqnc3lcd2pqdldv 26 12x1mhk9xb20hbdpexkgxd7248ctw1gabco1r2mn2q7db2r04fg4bnk 0 27 \
-143xh7bwkr9dgim8mtozjkrv4hu6pcx8wyikf3t720bhbgiuqggsikg0jb4iaj 1mlu1ht11obk60dmd85wggyk37rpglhxmqdfafwj58judtuwju0lol3sgy07pu h4a7ct @23,1 5b684phf \
vggt0wbjde68 @18,1 1xe3ej63ezzrjjeo @14,1 1o0i02qn4idt1slm449ynxznwl9h0ck0ohs @x,1 4fzvfupd8135lb8yys53eowl0k1n6q0tk7n2oqgw @q,1 \
76vurm2ohs1mpmfcrx3zilkqa5i3qwyqcfgy79buxrgn4 @j,1 3mqwtd4x8m51dez65rb9umvqvy0lmooa51p99fkes4qefjho3cwoeark \
tax0qwiiu5s306t6m2y88ha1lvuqaqytd6pn7y9km9x6wxg9x0auajw8h03ux 1qev9cfape0m3ekuwtxua4fatx3s8k2qy56xptn2o7ihido8819z4fjwtt007bfjwg \
1cuml4ph3m7lq11emnrolfz56gry0mtjp5jotbxj5uzoon7z3h37oh1zs7gvjcphclbzn",
  "33bdsrn1lv83piy7wsivlfobs51bajbsoml0pe4vkp0mfoxdijtzd62qzcj4rlba22jjj1beo 57 4g 0 1 -3tm87p @2h,1 2kbfjp @o,1 10cd3r @8m,1 n2uvx 0 e9 @bt,3 -cq2p5l \
@a,1 1fknqt @e,1 2eky2j @c,1 1mat07 @4,1 qzd jr4 @mg,4 5n29 3fgg @1bg,2 1k6nox @e,1 -5nbkp 4rgu8 -1hjcm5 @bj,1 -17ap3qskljt 2kj1s18ebkp 29rv7lre0w0 0 \
gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 rea1srtjcjdkfloh @4,1 494szcu1gd207yxy 5nyd7j8tbbfl51y5 4qt085 @3p,1 @b7,4 @bh,4 1h \
2s @a,4 e p 1t @13z,4 1zmvvxz @b2,4 1 @13q,2 3 3 0 2 2h873t @mv,4 1 fh6mr @6,1 6 @n1,3 5okpd @mg,2 u8ewd @r,2 ba259 0 1 18b5kr 0 1 1f0fid 0 1 10q7j bwo3k \
7 6wb17 @o,1 4 3p6x3d @i,2 qn7gh @6,2 @bh,b 6 @lj,9 @ky,3 g @c,2 77wdgy 0 1 1v3f2y @9,2 m @9,2 8 @95,b @92,k p 1 gjdgxm @9,4 @x,3 1 16iymz 1 2d1x9n \
2d1x9y 1 11 @f,2 4 89oqgt @19,b @u,5 @3,8 u 2 @29,2 28b639 @2f,2 5dtmh1 @ns,5 @c,3 @r,b lk7n8z @3z,1 -cxuon @4p,1 5vfl5 @g2,1 dtmr1 @6y,1 4boefp @4a,1 \
uvysn @4,1 -1bv27 @c,1 o 9 5vfl5 dxs561 i -30e5mz58v 3tnvalb7k r 1xfq4u7kladh khndawzfqd4w 19 ju6iy5s171kshhc0tm6u733b15iv4bhx \
3747bgo8imfmvnihd0oyzgqmb0ivzsaigw j uwcac3iz69d47 dxma0v7pv0yf4 s 1wt379j48lqg457wn inyq1uxbnz1jwikg 1a -80kskdy5mhmks4n7nbwycga1tjzg7iahznngu5 \
bngpsju040pmktn16prbkzcqf1gm1x2ipx8cxs t 6qopukzemt8f1zhnh0bndhuz f3t8fvyqhxu6ux053tbvqak0 12 -gj44cu9e1g4gcimpbt2bk e3fwq44y67l9r343ucdar 1b \
5aixbbi4hz2tnka6e4bsckxkolh1di870ufta46yvvbra7 bsc0i6rsnhdha130kt62s8tmj8sx9yss13h4p8k779qcni 1k -37kppgtvykvf89e195q0w @6,1 13 \
-pqlpy4s9uagmjxggsvuiwro6fb1cb5f4jlhq8 17pf1k36jo9pejcio0oera12nkj5bugmz3biw1 1c 5er9zetsjuekogasxrpc8gotob8qfzcnjb8ofk8z40yf0xhywkufqydysxs \
awvg351bmv9wff1mmnavc39xk1ubjh8rhvrbayif2r9pk650zinbyba6eup 1l 6f6rciy0xviyr2xx5wwupqnzqap8hb3c1kpog @6,1 23 -rfyqwxcfwac8ra9y0dzyq90flrp5kwe3phj40 0 1d \
1g0xgexesgrj0wcs05e6d8saj91h90fxqdk87zth2vrvpjyv4r0say40bqq74bxyk3sp 33y3voy01bjfu0qtzp7r0zhz8nk24gx77g43ib72c217y96whdlq9btq5e21r0fuur9u 1m \
-xef2p1hi1cxqiebtcfydbotgy1capr58davf8b7ny8 3pvfe2jambh7jubdvrevmyysn4x9hfjoj8tzq9xljel 24 -1582szyatxsomvam7g6zaah9x8puct98vfj0a3xdmgw 0 1n \
fld09klwpdqat2jtthi2j2p1i6cdp62e75oq0ef29q39a30u7efps0kf0nfx10jx887s3ps3yiwm97h2lap6fo8v5m1u65tep181s \
1p9bs9wfiawmfu14hvk2hatzb17yi6jfqhhn30u8pvz18fjqavuyrarlx7op632rlkq697ceb766cll0ky096w3in9slcq8sgvjlav 1w \
-z4fkny22ox557lyt8weocurnv34bafmgvzvlei505k8yaxzcjtw8uhe1tndztxj6d11czvsywp7kxtpmuohm1zpaatoh8t8qjitc0 0 25 \
-yakxbx70wohc138tkkkyrpe7u0ja0acm39fvx350hzzkdbo7z28iht5ppiehjkq8odomwmxa0t2r7p5dg856t8fapojhdlfny8 0 1x \
-5j2idu0tgsxzievqvcw96xpw2940cxr4bg432np2moa5eehahrkg1itygjorr5r88kvqmg9pwnixo3ywplahc5f7drkyvfb1bmjh2vcgyrdlf \
5p3o68qcjy086ulh9b8y9d0klxvdygk800hwb8hfmqoli3l35zameu41rowyn6w5ay9ljcr245m7firk4orzgsa4jrswkeoxt7m4mt66jzsy5 26 \
g7yuqxtv20xkcgh3vb968vvbexi8shzb1yiiauafil46f56o1ey0mk4q5lc0nmvvik3boop7by80by9fjggl6rg99nufk4gszdhicyppoj2m8 \
h3b0iq71nu0okjsfrxqus31pttm5vdoo01hoxpgaw81siar9hxvv8ic5b2qvxkofwussm296cgumakaoe2byecudnbepp82tfmudwfijnzeuf 27 \
-10mn7ia3out4osghvfsn8mgeh2gofitkr7ljlv2phj1xuo3rd26i9s5rosu6drw2z1zqv22zv785akifxqx36qrfu7pnya4jdpfzpbkt82mh0knn0lj4 \
1iw77ohrz0fszhgdfv0sfgi8oqkt8492c6s4gtvexuzpcarm6h7hpcfv8xuigzabg395alnd34tsxx28m0iz9n2w1khfpopltyu67t2clh0ojqtil055 @1y,1 @2d,1 bab7edrhphp 6eijwnt2nzls \
@18,1 1r7yelzkmc1y252gg7b0u8 @11,1 7vdjxakjt8h15u6ml1qy7wr3i3vwxiiqgne9s0 @u,1 k2tgdhk3ekoeab36qbp7kc307etmsdn19tp9vmmvhts @q,1 \
d3xonma5av9lz92w44y5eo4lxl83cnifgxobm9vl3jremi59ylelmlcpvbqpbafneh60helx3gjktorzjdbjd9ptues1wb3usmc2yo @g,1 \
cxf1k9dfcbn84mokxgpkaakr6525fbpl2gkqjlp00cojfdm20vu3312051q8bakxnlzus6z17eybvsbgtsupedza6zserq9c4ve5lpgr2bxmqb8jk \
4koln1hbx1beygd4bl2dadiq27qfocr70kcdehm8tkz40waujfmh41blqtjjexuyc9rfvsy39ehetr6pu1kxsx8o4pgb524thwiinf71sf21n8gjr0ff \
atkf2e1f5bor9ywr53dvssh2sqiydt1gjiumiwsgrtee9206u0cltv1yvar5z6idmopagaxr57e11d8ef9joohod01vlboz31sugz2hqfwsqb9lah6deflkw \
442z6wq55von5jyxn0xweg7w34t8p96x9dyzjjx892v6wg77g72odigz9861lrp9mebm8cnl71ep1vyr7e9op40k2dw5tkrsezvjyl8nn2ew1tfye471e0mjqj \
a0cb1hs9itm9nqvkiy76k13l4r9hx1gm9rpnwwx9v0wdko4smkarzx2pqkxvvn7jvkhmgimg4ed7nsn2k069ddwu2k1dclvlqm5iahb1ihypp7ua49c46k5mrnuwao @ab,6 -1fknqt 0 2m323 \
tro8w @4,1 @8c,1 @ab,6 -2kbfjp 0 7mxyd tro8w 23i63 evu4g @ab,a 5zzvn @a7,1 @ab,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 fgzalf7bghvtqa0d evibrxqu4iiv7ssg 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg aw6s03 @16,3 kx m8 97 b4 57 \
4g 1h 2s @8,2 @c,2 e p 1w 1 @1da,3 11no0n ilsnk @9z,3 6 546g43 @ah,5 ciksj @a5,5 ae79d @aw,2 1i7mz1 @f,2 5k18n @6,2 v6cdb @6,2 o5giv 0 1 2ey15 @1y,1 7 \
a85bh @wu,2 nq537 @165,2 2mzrv7 @1ky,3 @1z9,c @75,5 8j77sw @6,2 806941 0 @jg,4 @hj,k 10 @8q,4 @95,5 b @9,2 2d @9,2 gjdgr9 @6,2 a @6,2 1 @9t,2 2 @6,3 \
@9n,j @3,3 t @m1,6 2 0 @nv,4 i 0 @zf,2 0 1 5n 0 1 h 0 @yf,4 @ck,t 3n4547 @85,1 -4y53 15v1h t7mv 5yc1s b5piz @5e,1 cefxx @8,1 2ihelb @4o,1 z0ql 0 o 9 \
kaavj fvwun6 i -440iwih 4ev4ifo r x37oz4gi2pl 4v5lay422hog 19 2seahbbas8svpyvh6u25iv2iwxcmd40n 6u0ea5mqfj5lk5fzqe7w5p9w31ohhyt34 j ehupdsqt5n5 \
543uco6xfs2 s gcbdhinxnx9j7ek9 6rkzqdyxovmthr0g 1a -5oaj2k3rpdzxcmx03y4xmkjrvw7b83q4jie2r 9i4bgvnkm5j5tv9aky9ma12peud5f8rpf7mf4 t 4mzy5n2sph2pk4mvizt411 \
ji51kkml2g2vlxunvokkxs 12 -6iw31hi5rxqi0i1gg bsk27ys0qas8m892j 1b bragfr0fmr987k4s57xxg03s6t3oeffttxk562ltx4d \
1539km5aixg7764mopfkpxmte2u3vet1v06mepap053o 1k -ap29c1nkulvq06u6s zdo6nwc26wcpuor7l 13 -1h9s83yz1dav931271gum17feauvg5h3b4 \
133gxy0js3csfuneqkrliv1x017gpa28lr 1c io1q20soc4vxmi38bfp11yhcbjvnuaxnpt9diyht555gykle0tcw7og 1ct6qm655pbavnyp0yie7m7sa8vsoa323yaqof5x0dj6xcxs422q3u0r 1l \
a9oz0x2b0znimcebfoyacx7mq2mo4y7sw @6,1 23 -igkrbzhpjlfnledger9899psipyhc1o1s 0 1d lp21p09sl2owy7ceayulhouiw0bzpy6nots3mg1v4tkcjo1i91cv76qxt4iwiz \
165760tfl77lfhcobug6pxa2ffv4x9erpa47c5vomz7q9z6qpal8x53ef5clypb 1m -dhr6quesguszi0t52ieaq3z02x3qj6va50dtcw 1xzxk8bw50pbudi5eohy4nu3eam6ae9jde2auxv 24 \
-yarpqzy40ydb1832b20noqph7u13z6wjtowi68 0 1n 1grvk28tjdzx0dzc427fvy1pkvx9uifn8ph9zmlqn0zsm9rk9dqdgmf22cj1h9ssvirjk14oku4m6j8gl49fv0ve7d9161r8cg \
4423bltj8qycdvhbxx22ey00bovf6g7m72of24xf67ed5aocf6n8jjfrlntrrnovp2egdmtbc3ve82kqlim5ggzrlnnp6tfwj1 1w \
-2ows0c7chwie6io0rln3fi0xt3z7ono139u421jxa6qhdw0fcotdydx9ob3cc226wye81apmu1v38m97so0md2o1gdasjqe6tc 0 25 \
-326nk1k6jxrbpsmdyyirrkjtzdhdxgusb51jrk9adfnwcufh4lmoszii45fe88br3wgl1pmz7qlsoiydw2tu8kfmg8jql1c 0 1x \
-88vusepjxi9pew9q58l6mmvyiwb3js88wj33hoy4wdukjer9ycgetpvg4dogsjghv4d4ya9d6jx6gm3rqdykrfj8h00g9i8a4xkxmntze \
993vj754vc1vyvet8036lrzmdr8yy2u6fbhncxhb5ofeieos332bw73ocfig2aihsqqqz8zzb05qkdlu9llyyn2ou3ntehcea9d12q98b 26 \
1610icc582mqlkxelp0xgi44bmtsxwhygrfjsmc3waqwzj3ozkgez10fkfdod8zs2qusuq3tgeqd8ela70qrckxzoz01ko09ybpvhjy0w \
1bl4i65vjwkua4hjlpq633zy1yqzukz626s8h9xbvo277rt95l0bzgfyc27s0bscttj8zw551kle2wsu1ddfa3ao4at477mcbr1v0e1bh 27 \
-3flm07q5zi59t48q4l4iq61uh8qzz0gj3st1x0h75xf53qvi098roh52olglpfea7lg66bmzozbexjwtjhrejm7i3x1p8rr66t18ceqe4bmlxq8 \
5mf2iunvg7izh4yb3vqdbyin4yozav5g4ef1unj8doikgnqlw9wlk0kn5ra3g4z55kf2pvhslb5bmdnn0vonyg0eusz1lqgatmq9rzme21bdcth 7xyfbl @6w,1 2k1x6c3gpw1 1tolhlsirxmo \
@18,1 39gvgd4jiwx7615yps @11,1 d66i0ace3b8khc88aqjjjfv6r4gt5p1rsw @u,1 hykzodkojacnava1beo5ri2gygjjzamzngt1mo0 @q,1 \
1fepfcyjgy48z2a4rsqbahnsyg79iou072rfferryw0tuy9m1xo180ehfa9jocvpdnkl5iu5k7azeju8uknr6i8yobjyrk1acqo @j,1 \
68z3wjcne4r5x9mtyifhayfg9kyksrzfbeayuuobrn8jg1xn918hrxz5r823t3y8eaisysj2oa69vewu3bcx3x6lx8upc23c5amnlhjmzd9ts @f,1 \
egmcmx8ug0aigg5o85a8gp223cbqy0n928ohnr7spjoals31l502jsmcft2jz8wnitqpzvc7kybo8eb4aiz4tx10ynexn4ils6oga08wc60del3nc3k \
8mvco6ylv28vvf0z4gfzpbaklawzobu2e6o5v2zyb9ut3rl4figyej0gbul7v44wcdscxr2zh75a4fmj6htiqmvezc2ai60s34t782uk5mg6smo1xs0iwz \
lcxvcy3r0cu8v0x5gvztfgboox9u6uj0f3tvkjxzt8vs1qp3jihorarom11kipwpfbk3bvzhfq3a9jo62z2zma3wj7mujqho5cxoo95ganepzqt8wz7hqfmwhs @wc,4 -3r09x 2z60w -e1yhv \
tro8w -134jmj @q,1 @4,1 @1v3,3 0 1 -8zhmdx @7x,1 -d1ean @8,1 -17aht9 @37,1 6g7jn @4,1 @ai,2 @am,2 0 @1w9,3 @am,2 @ak,e 2lrob7vjn9v3k3777 @4,1 @ak,4 @aa,4 \
5v 5k @6,2 2j 5k 57 4g @8,2 1b 2s 4x 0 @w3,3 d3gyv 0 1 4m3axp 0 1 1f @a2,2 5eybx @c,2 b8iuh @65,5 dqpat @c,2 @o,3 52h4pd @l,5 1 tro8w @1pu,8 @188,3 @9,3 \
@bt,2 1v @6,3 @aw,2 1wkvt @1xr,3 @9,2 eas8h @13,2 13h2p @x,2 amlj @xc,2 fvuff @9,2 lyfz9 0 1 lyfz7 @78,4 @1y9,4 @1c,2 @y3,3 @c,3 @1y6,4 26m8ch 0 1 fq1t5 \
@1r,3 @1r9,5 h @2c,3 @u,3 @ch,9 tro90 1 1 gjdh00 1 1 44ud90 1 7 @6,2 b @f,3 13owc0 1 7 5igho0 1 1 jug60 1 7 2r88u0 1 1 9x830 1 b 22f6mi 1 3p @o,2 5t 0 1 \
4t 89oqi0 1 fv @9,2 4jp 0 1 3b2k2d 3b2p00 1 5k1 @x,2 77 @f,2 cj @f,2 9t 0 1 t 1u5hw0 1 5h @9,2 v @l,2 p 0 1 2v @9,2 t @r,2 5 @1u,2 b @1o,2 t @x,2 d @2c,2 \
1b @i,2 17 0 1 d @29,3 gjdh0 1 b @6,2 v @x,3 0 1 1 m1tyo 1 5 @1c,2 1 ot27i 1 n @36,3 @13,2 @33,4 @3o,2 r gjdgzz @3x,4 @11l,6 7 0 @2cw,4 e @dz,5 o 0 \
@1ae,4 15 0 @2dt,4 23 0 1 2x 0 1 48 0 1 6f 0 1 ae 0 1 iy 0 1 1kr 0 1 rua 0 1 19sngm 19sq8b 1 322 @1r,2 fd 0 1 82 0 1 85 0 1 6s 0 1 5g 0 1 4f 0 1 3n 0 1 \
32 0 1 2m 0 1 2a 0 1 20 0 1 1s 0 1 1l 0 1 4 @19,2 1b @19,2 @46,3 14 0 1 11 0 @1eq,4 w 0 @14f,4 s 0 1 r @u,3 5ighnz 1 2 gjdgzx @tj,4 g 0 @4r,4 1d 0 1 2e 0 \
1 4h 0 1 9e 0 1 nt 0 1 a0bs8d 0 1 6j1jms 0 1 pb @10,2 j7 @10,2 3a @6,2 68 @6,2 4d 0 1 3a 0 1 1 6egtt 1 4 vc2sf 1 1s @f,2 @4l,3 g @o,2 17 @9,2 2 @f,2 z \
@6,2 w @1x,5 9 @i,2 p @c,2 n 0 1 m 0 1 7 @c,2 k @c,2 1 @u,2 6 @9,2 h @9,2 g 0 1 5 @9,2 5 0 1 e @c,2 e 0 @14l,4 @3,3 @3o,2 403n4h @bt,1 -z0eaf 0 -6pwo5 \
@cx,1 1fv7jz @ce,1 1ait0t 0 127ob7 0 -16i47 @c8,1 q 9 -1hr9d4 a6tilf i -6k2qefwn ckv3ufuo r 4nsz01fpi9x5 9d1275yjvitc 10 -27dyo1 aj5oz27dcyo 19 \
2z9iybovglgyilpe78gjlh66fhn7tujkjdupya2uayp oeljx4li2lwfenbx8ho7a6tlj9ojhf4ya0yisgakknab5ufpc j -3ab0uvjafl0v 14n3vu8cchig s -4kfb677ikj3hg6mh \
1ce6yka45m7vw3cw 11 -et7g94zy5wn 3s3x2pjg6sqog0g 1a ju3cl7kvek38089npurmadvbg62hyabqhpu0hnbauox6y8emb \
fbxypcu0fefdm3jupo9sdy9lhc5elkzc727g4v1e8i9ntep0nhbi8 t 7cs70yg9rm64i5ycgibhmv7 9h80yhnxaotmt5h27cyhey8 12 -o4loijc1ftfptolmrl2djm \
1rz96gt8hr5k0yry5vogrjx 1b fnl7tywl1qv83i212mkkdwrt3975fd563ufgyqft7tiurudugjrv5htb eew56i1zeh1qq561c0t1g5gsf5850ysjcnnwcuxy6dqwtctjy7vv497c1j3qo 1k \
-6sisr2r92wqf4n893wg 127hvh5gk1dfnul319jl 13 -mpow3pklh3ngjijgyl7po5emgoegvljq7r4 meu3f0omzkb3gbzemk4kvfxs3dr91prj71l7 1c \
1d2m5gudu51j75hewx18kvh4nqv4zuxm6xnszyzlk3j5gmeo2ha3tp77fkqgo9c96l068 29snyfo43x79sh8a1sx4kvet7l2o0dnvr3882alhr1kdbdm4bkbmhaqdm6ib3swrpopx0v11nt 1l \
5wgz1jae1mr37v412mhql7nn49ce7b165ts q0yy5ttruujupxnp44sjlf0wmiaqrjgvkyd 23 -8bj8p2iwc96tipdnu0ypplil6gagiqyztm2o @9,1 1d \
-ud78midgibqnzvihrem33lqduyzigfnzq5kq3qpzkrnxly12wzuj0z3rdkttg2o8x8eh3ifb2kyfwe7zvhky7 \
4sxf42sf2ty1nak3ikph7yijbmph7q989txdc90s74g77ymzyfzhjvoxllco1816p6po72tk7rjg9jc1s3k0fk 1m -21fwwxfqiokwabpo27m72e2380bvs206wvz3sy61uf9ryd2 \
lblb8x62dwtpnkezkfzqmczj3z3cyul16czpv2gcn3yewqt 24 -7e5cqlbrbym284wx1sfdkljqv0w62lh0ekgq6rtmeib3s0 0 1n \
-54ich3ba2x9zmqttohwtqcny81wrrp7nbtvmemdhsybh67a3huetsfmlgllw364koos0g5g0l3h74fpnnm5v7bskw7v50vy16api6sco8jjwt89rjvf5le6vhsivt11shqg9yi51c \
4jsyua4gi2lp2bbbw6jr5dnm4t27u7ml35i3g6sikd7mq25dtdmnasmlq6peijf1vhr8z1rpajsc5qkvowjgifnu5b0uos9s8476sz0ithpj1y352dk18nka1c9obp4b4twy2w8g9h 1w \
-1ni6tj8oxitrt9hoq8p6ezk7xixjix4u7xgluptny6oumah52gk1g8oyfr4mizicqw60bcya6rixvvwlxcddqcatn5r6sjdqrrbeh3ketyz9nmzufjwrdcaa8x8hclb2wvd5q78lxc 0 25 \
-1onjquxmfx92b0dmwvss3s1b8ptq9g2wgxuszm8olmj4li15r2kd9tl89xbo95uplq3f5zy6my6h9mcrf7j7bhacukmfmnx9qldxnmdxxqd978c4by3ga7gih9dx4m891w307njdvk 0 1x \
-awuc4dp62gkbx0nx4e96hfwjzqp5pfupqdadulrmsndayamvlhjsf39rrq636iu3gg8e06idcjy6jkv1oit2hwjdnp1gepd75rmcjmbu0ldggc5wshy901x2vm8tnsx8e99cakaxka1hdy9rsg00 \
an40rjgdzftkaf00ukeyjz7818vvrda0pg00rk4z4osowisvoeh86w32txjyky4yui15ngaz0q3fnlfzbmcpt8w0y0ygnx2c4fakaafxujp3llsmizrchgrxlesuql90g8r1bldzlyr6nysqfyj1 26 \
bzn08nhp9ldbibvb6biho2u041bavydizx84cdaua39k0vb535tbzfigjsyerlkb3qjdjtoqtjwwtf834lgc3h8ko58eluhtd54oi9cdv6cj14xlafihlza71w5mpqrwxhrq4agei1k5jfmdxc00 0 27 \
-1742hua4njw3jw4x4t8z0xujs0dgaheijuvhds05ymbay5cwaejm1j2m91h3v4e5v5443do39vprult644k25i1chsfwjs068sbtbt2c0tjmdro57ka02muaasxappuqjyj2m7m3w69uj8g41rckizihq\
tc \
1ztf0kkmpn56zah4j1ssra2of6gvvyuqpe9hrdioyfd9cqvba7wyaw0odeuafjqj5bqpiykiywjuwlsg0y1y32vkl8acdw5gk0bal1gnhaqdivw64ijgsic952n2iqg0ecq9ayqivu0eeyp585tzhvx9fz\
5 @24,1 @2f,1 7bcxt79f7h 4oij3kz9xreo @18,1 54efzvpxgdeclp8fq60w @y,1 4xt46ozwix4l1v26lhngv5jdwtch3jdgjttz4 @u,1 \
4bw5axdhvvuaawya4vas0bsstsfkuly3xtw736xbag0htcao @q,1 \
1pybxbg90epsr9h3hc5na77gami89nsvm6qigavmny28p31ore1owrffrpj134o81kch4q77l08i6e2oermzfr99m49zuk2vyp2j9yjiar6yy1d11xdrev7irgpzwynuqpfcvk458u8 @j,1 \
ykieeyn9aad2j7srrnlvtx65wsyqffpc7g54q4eoz15x5sof8dyo2vae0hl2qwqmvl59h79yj7vi0wssw3a6un450pdl95fnkfw6mar135ioqxnaixqy7z1g3pwbf7iafcheo29j3sn93fc9o1s00 \
11wixauvzj7qomj1e1y76ebew0ewtve83ej0dg4v663zxq6iye6e3qwcv2tzi7f03t73h08u0f6hb7i0ghz0zminv7dgjbyvqk5yl3rse4nx4ytz8ds9v1ogtoe6bvyg7kpuwsbzysu7lwb9rb2tqfujzf\
jn \
28upbik6w2iz8pz02xtlvkq2t78i5mn3rklnrfohplppa8yyrknb5rngzq269k2mgb8um50u5o7g1qzh3mbqcu0ygxvzx6do4s7hgcqqlzl2p1no65u68cv2dt2nw5nak8fo466zpzcs5emuvmgp7u9g2f\
1reha8 \
6t0mxtlj1b8peswn98zwqcapkso80yvi7zpzud0e436ff5kjmde8b1u1fq44hph6lhhvj1z0s4nsg0eoh5vsqzzve28ml8zkeoa6j16r6ggnaqywctecvppi509ok4sorpxpa62a7mq3824d9cx5c15yrs\
f7eh4lwz \
f5mse1ytzm0oqslnmrkd7nxk4pz3zgkjzvokvk28vloeifkd9fty80qoq3jf97sjgjlh10j1azve1pg2wsqo43zmo5sjpjifnd4y74xxmojw26gwtvkgs8znr8jkyzr2x9lfe389krs6bx0g9s9zorh2fv\
kq0b2alhuj9c @1r4,4 -cc8hh bwo3k 2x0a0l @o,1 80dn ntc74 590i1 @gx,1 @up,4 -ey57in @a,1 2fmbep @3l,1 1a7qxb 0 4qfed evu4g @1g3,2 @jp,2 0 1 @jx,2 @8,2 \
tosdd @g,1 -k140v1 @k,1 -7vvd8h @4,1 -5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds \
9cq3ltlpdtl61yx1 7dcehrq2zm4owxkw pw5sillrohzracxp @7,1 5fujs9 @hr,1 @jj,4 @jt,4 1h 2s @a,4 31 0 2i @1g5,4 d9u3wh @1zf,4 @je,3 3 bcsuh 0 2 c9mif7 0 @c,4 \
ckjhn @5c,1 5 @hz,4 @2gn,4 3 v1r5x 0 1 wakbx 0 1 19ib3 @jb,2 73xdf @i5,2 9l6f 4ng5w 1 y3axx @i,1 7 vp83 @2ts,2 368vil @u,2 36ckzv @1rj,i @9,3 @1r4,2 7 \
@9,2 n 0 1 cqpk1 @9,2 7qko3b @1rd,2 b @1s1,5 1 2r88tm 1 1 44ud8f @r,4 @1rv,4 0 1 @1ry,e @3,f l @ua,c d 0 1 2s 0 1 gjdgs6 0 1 12 0 @1g2,13 @20,b @1gb,5 9 \
0 1 1hiovu 0 1 30dcsw @18x,5 6 @1o,y e2pacd @6b,1 -2e69bb @61,1 qspxh @4,1 1ebx0x @4,1 1p811n @8n,1 2vuu81 @4,1 -20p8j 0 q 9 3pzlnd 433imgs i -i7x2uuqz \
mp7jgt7k r axmiiiz3i88r 1vkq6ambmnaps 10 -zeyor xsd35b5tbncw 19 kmhbqjobmvp5692e4qllk2nl8ydwznq9 3dhjyzq6n7cjz6x5wz8rohmf9fil1vgvsw j jwrdfqs7kzz07 \
6og2f498r8pco s aatqvosslol8qioqi1 2revz1c9o124xfwoao 11 rcv0e7m20s3 gkhbu81m06ctkng1s 1a -5xtsosj3la4rt2uf4vgafcz75kdogpfxwp2793 \
bwxw5qu75sj0a0ynlw6d19y3siouxfqtyvgwzk t 2h6sli9crc9egp3qlr6twv4h 69ol7c3yhcklfm8dwaud36rk 12 -2wd1be72xccqiimhkclo6s3kf 2ykm0gpva6xq4dhyk94c6i70g 1b \
2d3wtjpslm139jqwmxjn8qggrnbaan44l8xda2f6u1tm9 5zjn0b0z61iykuog3xxkpy4rwygvvs9pdg4w1gcpx5ogg 1k -15luj5l9kchduxzv8q40 4h3mp9ornfkpzu296ovd 13 \
-1davx0dh9b1q4688rd7tjpn5880m761pxf1x3 1im4r90xhtqv51g7mcxem2vgt6ffa68db1tqp 1c k4jjbtsz8r814osjhu24lce2edrnmd6ej4znnvin00z115j0917na74y0 \
18mopzairgoi94kiizy2scfvtp4hxok6oumwwxa5okviefj05skh61u6mb 1l bcdoof9x5i50esd2reebq3inlgro2ise6olc @6,1 23 -2x1qhww6rhqyjcsk485ypcpvzilf797xd9ts \
4yqm43cv2pcnd80oxwhowzl5xb7xnh4hd98z 1d 2slyffdfv8b9nlp0oywxxt4m133n6o71o9uxw57wmh14qqvyyi5jnlyi84qmjigirfwvp95p \
5rr8k4w7e4wkepr2mxtf6wbxqwokd7hxtuq0xvilcz0sq7iq1l8f7duget854pyxr1jz63k7 1m -5bfom5tmbxohsjm0b5ri8swjdfzd1cwcum7j0bfy1ls4pkxdko \
n41kofg5ld3cyse14y2ydl13eanwidr6ybrm6k7w4iplwedhlj 24 -8mfj8lrh19q7tvlyromcux75asgc6src85gbz8mytem0p9gp34 0 1n \
5htq6aqsyx3mtvjeezpa77rwuu1k0miluebrg0xap41hqj8j8ezipy05473w1qnrf5rt3jap4ixg1tauf5xu2jznofzwtx4l635gfg0h416o \
jbd46aiclbducgwcnijaa4705bbe6pgv6phmdjpsw5leozuc0g2wnr2cuph6w5y2go7oqq1l5a63o7gqdc5f5p9u0co6z6tvnif3w68rngfj 1w \
-boa5mg2dv7ya75h7e2y0tqqxlia9tzo2d2r088yfnvrbl91tlfc8r2so0xlvzgpftttkjp6gsums6glzh65j35a2exvrgoz41odk7hrqfuv4 0 25 \
-1h6ub3eocl611ckh2y7ra5akfp6qk8fks99fobhu8xdjpxxttk3vk7j7is928o1z68244l1bt4mqiltuhdcgx8ow3e7onr43ya9hr0wi68 \
1ly3civj1ry5j1ep1yjluucl0fxy6k4elk4gv4n5eogs82zj01c8pz972k4fkohu7e0n2864rfuib0me740g9h3ti120kxkhmyj9boiqaydal 1x \
-4pymvdu1zqlw5s13slqutbhfmifqlqtnfaairrnshazljvuz672i0exkkjmv08vlr37lq54zl4t1nz6pmac4x5ekomymkzovwu70avybwrhzntkijjuo \
4wv9grw3azt8bwenghvf9ky1xq0r4olibu9ont2or09jvh76jjaoe5wux2rownm71oxud2qbewndjhrcp283yf2ztoypsv2dmjstc44y6uwwo18k863j 26 \
4thbow9qdd67mtobr84kwrfc597ioto22jg7kvxljb89uyr5jjiuy4972dnen4bxstf3tlk3n33zkbxkwi7re9k51pqf9pja7pin66cvx2lguhqgy0ao 0 27",
  "-a1b9byk0sxyit1k3q2nlrqe5u5gufveqipl79zsgivogxpzrz44ov1kf6l3274ndhjtiic53bo4injp3jorkj0vxquvaplhwfrxo2pj09zjxbqjbsndpnwipvy8 \
f8x95ww50l447m9ot8piarejlhwqqn8h3n9le7zn8eerjhey3njzx3dcktlxhg9bjg6rt5wml93yc9xeo6d47h80sg97rjaknwnxafyw1dll5jswi4e2z06xf7n 10rvnm7 @2d,1 60egkt14a48f \
3r5gcl8n9alfk @18,1 lb2vlgkfxeu9l5escyyo @11,1 ep7hjb5sk2ei7qqv4qp16363w8vnl346csy68 1xc4q1acgs3a2wd63eu8v4r3a6vzpj59kuzaujonodk4tp74gsl \
d4gwz1e8b1ojgr0ucjiowuqepgd63oicw6a2e4y1sg7enmpmtj4 @k,1 \
gamrjnkitur0ienrzeuix9ldqtr9jlbopraze3mq6a0ixbn9pig8hq90fkjvapz5orj1jvt2q8lbl5ob7c3srucff47uhrip488uise9a5pts @j,1 \
2pu1931ucyf8ilhmgjprjb69vtaqolapwagwgdvlhaow8euq4vh1w2f50za8g45dguunap5dkyjyvlirmmje9dujyqjaq21yqm85131tauizi01sd0pnuhog @f,1 \
11brh8bzw2fuvq1lb66vz3uclrek59bdx2twwcu5w2amd9fd72e2wdiuhcb00v3ecrfsa1b7iahw1u8sxs4zkgjllmcpd3yxhm465nng05gzmg03i6eeitqqzs3pw9og \
40f1bjd933v308qqqfrkq3m9ptq8e5jmxyc3by4xqru62pvx5hbdeevkqcefxxaemdbgqwf4rz10o125qf216l0c6t298lb7sx4420z39ei1g0y7v6ev09bmq8fliq2pk0h \
9nje8ors38g60nvajc8dhjg2npqj24e8j5l2l90a6ggebasl8njrpzt0jrfrkz52wo633h491dsptz7u2bjpl6j9uxhzczzjou9mttzjcufibajm7b65nbejh3nbyeb4mtylzpc @ck,6 -2fmbep \
@o,1 -80ni3 @31,1 @4,1 0 @ck,6 -2x0a0l 0 frprx @3j,1 2gmrz tro8w @ck,a dtd8f @ck,5 @wd,8 8tynx0tvnwux5xvtf 89i6jiqwqiahcbzsw @wd,2 k3mwal @g,1 @ca,4 kx \
m8 @4,2 1h 2s @4,2 @c,2 31 5k 3f @ck,4 17boclb 0 @ck,6 1 1 0 2 33llv @1d,1 2 2irp9f @cz,5 eyd8d @6,1 @cn,9 @o,4 p8no1 0 1 806qv @ck,2 57ilz @up,2 6isrz \
@6,2 6zug9 @x,2 rze6h @cq,2 iw0er 0 4 24km5 bwo3k 1 1h71uv @17l,2 @cq,b 3 @34r,7 @2b5,2 7 @9,2 q 0 1 2gjhp7 0 1 e2tz4s 0 @r1,4 5 @i,2 8 @i,2 @2ls,6 @u,3 \
@34f,9 @2lp,18 g 1 gjdgxu @9,5 89oqgx 1 5 @9,2 b 0 1 j @9,2 478tzp @9,2 662beg @6,2 j 5ighna 1 a @6,2 b @c,2 7 0 @2r,4 2 @c,2 1 @i,2 @13,3 @1o,a @1l,6 \
@3,14 b @5i,3 @g5,6 e 0 1 m @4u,2 7clzg 7clzj 1 2a @i,2 m 0 @39,4 @2r,6 @5i,f @2l,18 cbwkl3 @8t,1 -26o8xp @8s,1 3v0iub 0 1go60v 0 316zch 0 2obhiv 0 -2r6b \
@37x,3 @c,1 2wjxu6k i -1hdwz6pgj 1sjf3ypog r 1924g5mvuh45 6053303ze1og 10 1s4wn9 1c14oo0vv4dfk 19 cu2fnvzyfgsgtryb6e37w15d6ouflck59 \
1nyrpwdfaut5r735db2649888mgrqplee4g j 2s6ym422xidxz7 u25nh0f0qhjmo s 5kzqwofm5si60jksz 1oeh16sf0jq1ists0 11 46pxeazrpbzh 1v42xbjkolwxow1340 1a \
-4fdhbys5hxexehohauk82x1plaqlj7bc057dpzz 9b5mw7nox5n16ia7bv613z87v818e1rdqy72w3k t 1qxx0zafox3b5k57t8laqjvd 5fqhd68h1quvmkzf4l2738vc 12 \
-2brshofus9b2t6hqkg7fn6mxp 30qpnbgpgyx5kjnoejp7xsxeo 1b 7ua7cg7dvwytrvzj501wukxbm48oghuppjnw320in0np0f mmkg10y0cjtryeh9jbrx2vgpde56mmlblygpryilp8ewvk 1k \
-6vkfqos5ne7l9ss47jsw ocp0x1h4qn0w967lag9b 13 -q7oxo45ra97s3gdorp0v7q7xzlvbfxj4r2f5h mloxgjq6xqeckxk3miwdrel128mobimpp3sks 1c \
kuttdqypmti6zspn45a1vm00mn1c2mmn8blcztcrmxhd0so06n9y1pj860 1eski7w74kfehnvpr9lswvyy965f6eaoc6aywboixohh93h6p4da4qw0xvv 1l \
1dm1v4jyqq1homocjw3pxa4jmc7g9o7co07wg 5nf8d4xjqfll58e0wmq3fun99k5o2vnof9y57 23 -30gbjkvjcn8z8bh697wyjzon29jlcf8zynsw0 0 1d \
21pq1jme95mu2to51my7tgmwpmc0z1o9fnagn1mosv5m8mj5waq5z8i7c7i67kmdgrxcb9ah 43shpzm9bcp4x0nsk3bk59ziw2xb86k1j7s5aggyz5z2309kmlznuea85j6rycvxldxsmon4 1m \
-340ma1axtd0820rm810ei0mdwx3qk873wg3loe7xvnm0azzph esp7wms17z5jzxvmlap0bnomfmdtnfx4iotqabjxkkkba5414 24 \
-1lg1eocdfdri8tgwgo6f2jmnsih245m23ausmiqcxhzo6r1df 3p6az5p0azsdzzgwnbo92wx5lwlgeuza4o7fkkvze552tja0a 1n \
wkel80ygfddbbelrr1txvhar547jmb5f8nntoar2pbeismstdv9g8dfeucrw8uy9sefhhoe31z5c1g3ugwabtizmhon7okxms5nnqfbudgw \
2tyapmxupc93xf4ch7hg59oq66crgbq9zkvt5mka47cc51b9dg7awxae39aiyvsbk5eq09shao8ay5i0ikq2derb63mv6xvqsdzayeeg0qv5 1w \
-1sacrvqgd6nccc27mgo4n1pbyzcosnr5kgk0pe54eqsax924n0rbsa6zdh6bb2xn1unzrc7tbmivicqs2oqcjpg91o64e0a1jyn347izdq0w 0 25 \
-2vlhgayvz33fbxow3hcirul2pgp82jkamp59vst0d82acf0nnmaf9wnvupmjg0stf3smpecgrpli6tnx7jxcknew3c303gup1rd8xln0g 0 1x \
-3wgzy2ctczh5alfioq20xx74f2z1mhc6qsse0b52qqlbi2xtfozvsmalfxzge692076e3nkmfbsju7ut8q4clxi6f5z1q5jouzbrv0dmjyb24ckqplc00 \
46s35jdh2awp5va8jij5dyoa28ml14eikc6zmhx9p41rafyksoshnal92igsuik661ww3afrvo7vfj6f19obqi41bce03vsyrmms4k8e90ia533rgzn01 26 \
3zx8iwyz56f5569fsc5zprr1q3iawmycd528yr6ci14tnwrhky081zcdtr6kfv7jqxyv47i4arr442o45ucuajmvz8204a0setmh194yh8uiivqb8u5r0 0 27 \
-3ldvn6g1t2d14pohbcdkeh5up7toau0bolo9w3pr48o8worzsmdu51iuswpqttpt3fj6fvb2zsfz89m3tepxwiv73g9agqtlln2r8a5rcet3muxuwq3cv10jj83 \
5nv65szptbminxegb2psezq1jz6t3nydufhtpfqgn3gn9fnikge0v1ey8zks8nf85e0utcjx3ukp79aa55wdy4kgagrdjn9vqnlxhrdf3pca4z4omt6q1nslgyt q4zgjn @29,1 5udd8chs3vr \
3ubw7ojtul8g @18,1 2uahm7ct3zk3bufk5kikg @11,1 1rqx2zeh62doyglp3vqg37c1uyllru907ts4qo 1ul5hkui5hw6zzqgbnu4jggksyaq7fhn2c3psafzp2kjern05 \
ek24qnfbj5nowyykb8o19agsn11wsgr6pqkde4m1aqd3bp1q8 @q,1 \
wlosxbf7y70egl2yzwcfagzkbfvq3pe2oqtaqr3cnwvb4trqj63jiz4ejtaxzg32g7dflygjfdxxgx4mx3zwqptomu2bx6ybbvxevvlisum8 @j,1 \
24i3dmaqbn9y6utlyuf64betzni5el84ozxl4yl1hy7vhj1k2o3bpn90whnh60yrrbeesokhwjr99eg853uzv1idi3n6rspdqvr646gouvfpb44ljbiqiv400 @f,1 \
ebi11vzjd427es364g6tfv50k1mngdk09lm2i8jwnkcjw66icrsnx9l1bukd4k0szq7c6xsp3qee6yjnk56pv3fcvs628zrfg1n7w7bebpur3pli1tsu2padh1z1h6o \
4fva2nnu5ar5oot5dq06mfhy97tj8teo0t2tr2pe2bv030pi8rwy4aldyo21qqovmfvfhg0j1k3d77daeavd4k5glhyqxkvxh8zmj2zfbfnlk8i3xhglgy4jdf8yol5j2h \
ar7w8g1u175t6pon25teco2abnj8962w0jh1vob69bt3u186gomb5m8hc1orrgrzj8z6b97o08okx42715nnwb2dge78dogo864v44sma0fpjjc6s4wwo9s2yh2ha9hu8v5k00 @1bc,4 -rc9l5 \
ntc74 -5e4tvt @37,1 -24ltz3 0 -2p2exx 0 @fn,4 -gr6gjx @a,1 -1muk8r @10,1 68gnx 0 12isn evu4g @f9,2 @280,4 @4,2 @fd,2 @fb,e 9fi4x67p7dy3cl7qv @fb,5 @f1,4 \
@fd,4 b p @8,4 2j 0 4z 0 @1ao,3 1d1jf 0 1 3106jd @ek,2 2v 0 1 17odr 0 1 392z evu4g 1 @1b3,3 7iesl @fe,3 @6,2 3isxib @l,5 l @7z,5 @13,3 @31r,4 @i,2 j @9,2 \
3t @339,5 fux 3pyj4 @f,4 ao0g1 0 1 2cr7 1uz9k 1 3zr0r @9,2 9ac7 @fn,2 ja9ot @6,2 3uuqn @1b0,3 @39x,5 7 @7w,d @i,4 142m8h @1l,2 285ig7 @339,8 11 0 @1e6,4 \
2t @hz,5 @6,3 a 44ud9d 1 1 89oqiq @o,4 b gjdh1g 1 4 @c,2 n @6,2 8 @6,2 b 0 1 1p @9,2 l @9,2 3b @6,2 4t 0 1 3n @x,2 5v 0 1 af 0 1 18p @f,2 49r 0 1 gjan4l \
0 1 16rh @i,2 25l 0 1 1ib @f,2 sz 0 1 if 0 1 6h @f,2 9p @c,2 7l 0 1 33 @9,2 1a @1i,2 4d @c,2 y @1o,5 2x 0 1 2n 0 1 2d 0 1 13 @o,2 1z @f,2 x @6,2 @2f,3 1l \
0 1 1h 0 1 p @c,2 1b @c,2 b @13,2 l @9,2 15 @9,2 21 gjdh1d @4u,4 4 @59,5 9 0 @v1,4 g @73,5 q 0 1 x 0 1 16 @1f,5 1v 0 @18o,4 35 0 1 46 @x,3 z0sj5 1 7z \
@1f,2 bq @2i,3 @9,2 w2 @9,2 1wm 0 1 63r 0 1 g72gww 0 1 cabw6 0 1 6st 0 1 291 0 1 15n 0 1 q1 0 1 i3 0 1 df @56,5 8e 0 1 6x 0 @5i,4 51 0 @19r,4 3v 0 1 3g \
@4u,3 0 1 2t 0 1 2k 0 1 2c 0 1 26 0 @1ei,4 o gjdh17 @7f,4 c 0 @10y,4 13 0 @1d9,4 @5f,3 4y 0 1 92 0 1 ix 0 1 1fv 0 1 blo 0 1 gjcvjl 0 1 3kq 0 1 14b 0 1 ku \
0 1 d3 0 1 95 0 1 6u 0 1 5e 0 1 4e 0 1 3o @4f,5 2q 0 1 2f 0 1 25 0 1 1y 0 1 1r 0 @3uk,4 @59,3 1d 0 1 1a 0 @1f6,7 12 0 1 10 0 @1f9,7 v 0 @1cu,4 @1fc,6 q 0 \
@1kx,4 o 0 3vyjh evu4g -26pb7 ilsnk -ivn4n @cu,1 5qnoj 22f6m8 2sqrz 1njchs 5g41n @do,1 -6b1c3 @bn,1 q 9 -2me7n7 d3b87o i -1efqjso9 2oz7664g r mbxe54ry7o5 \
17axdwrzo0lc 10 -4pv72j lngoydzu0ao 19 -huvf0qsfhe4y53wq0t6fx2vejfkqvwhf0l3yid2wpd 57kz8bqnlvl3fsi3xvern1953dsf2arbznd3qydyurawr5ds j -54fvo6dfb37x \
2ecy37aev2ow s -mzd11x7hs0lprebh 8xco0gdty5ajlnnk 11 -utfg77gey07t 4goc086wz2n9stts 1a 6ku6u9a6txldur9du3r3qaw3jjqbzbij9w00dxypm06z5q23 \
4n1lcwsgi6lyxjri6gmxaj0pkcl6mt6hkm4soak0kr4z3mjts4jk t 3b81c8cm8nhr0g0wu8pl13 4xop4ri43vm3wdcaj6nv9w 12 -18eq5voimemuyc422yoz07 3y5cwm03aaw34ao8fcj3f4 1b \
15v0h0rv5dqtkwuxmgopga3xkckkr883nllbpw4aieuwj9cvmt6hat5 zmu56n07sz6wnnxzoeiuzqe77w54brhcqrt6gar5wji5td1wtyy5idkm9yg 1k -4axzu4aaobmnkp4zrwg \
if7jpy62jm2lcm5crdd 13 -bprpk04vn6vh8cmuc0eigd8x33juyxsp7mj 75ncz2gabftya5bcdy02kf1czg7uky906n55 1c \
8d2c4uc18qp7t2nwqbsunqx2zl2wrmj6q41jgktjkwp9g9268w4d4rkjq9vupuafz7k 7fuzheujx8c82s7p7xmo26n7x29kz887xtuywg947jdwfk33u6w3hwx7fra4212m2arowrx1 1l \
1ilcqz21qudmfd2lisl6abo1d9hwtl8wcwlc @6,1 23 -2rhz2xwnknlzd6klao9k3w6b1v49vuc6b474 0 1d \
-1chhuyg3at2ixylfn4fnet5h8rpzg3lk1yexm30wmm709l23c1l0l5afvw9htogdtmw84vvzuszgzphdpxm \
6idd0sez3fvmg3b6grip1r845mnh58thsp27n72bzpk0qoz68m6in0h7wg3vz78ebqoz6ja4qhg6be2c0gb 1m -9p4v2l2jo9u8fk5jyqo85pwf4m3jq660nmcrr35m3wqn7k \
2cri3qrhu62ty2w5ne15v5eqxosjo8l8qcbbdd4juctub9p 24 -1wvberq9p3gasxb5whfth0nz66jj08c8x4vfwn5f1dpdkw 0 1n \
-qhy5ec17dn5w9t8dq15c64fgqcq7gn62rmw892v9avarwh69b64qfwfkvna0vwekuopm3x8cjem3mr680b71jrz2yw9428ln46cah9c83pdcgk325dxg08kg7viz04dajuo \
kpjkvjrin254e1w1axij4demyyl9lmi7gucy57409vzlq3xcvg6oxmhqg5q6j8iqdupen1tp7j5gycsazbu6r4scgfu5pv6pz6kb39y29r6wjq0bocm2poxvvtm7wl81p4wn 1w \
-7s26d44162tupb9kkzx6neh44t61fnejvd6316hvlhdqq6byjh1oldxa0f8v1ixjlpmz47dk3t8jozjzw47s3gm5676oxctxym30pufx8x5ji9cn02n6bdtmgvdbcoi4ycjk 0 25 \
-7z0q0sefcu8dbm3tan5ysmuzb853q16wjaqc6szzitbmfzigfifub50kx6dlphm261r1sq6mcx5uwgjxsm10bkf64azha19lo2lms1ekeyalf1dm88ol34dfxeeb52ojfvgg 0 1x \
-saag3h558pt3ppp2nags7os6nxp9j5jv1ia7z24rhue05wbgxd6pkg9ovwd6kylyzhchypd58cvoil18t5h3sx289g95iknvmo5wy74ost9das750fy4n60pu7574d40edqbw6piap978u8d \
rgc59wgr1l5cbl5zs0rj0d3k60h6prhwawklfjxql5utn0jfe8gfmv8z1fmbvr2ipa5294q9nvgkteb4fipe0aclz8s9rwtundsgpyz86m7upi27awz282syd0v6fuslbxupmhk6grqxtu2y 26 \
96qzdvqnsv5ma8n6xqiqctkittlfzz6x4uj97viuwsol8vv0mpbqub4x151h9zfcut0wmsdxqocxsscokw2v91x4q4m0a7uxruwqc6ea9vtvqxmeeplucmw8q57x88tjr38x32lg52p87zls \
88i1kyxtpocehvjsqemnpb4o1sxyexg639rs12dpz5cuhpd10o4xhnrw4133kbpyes8pvjf2wd1dg0oxq97m7aaze68hbz1r70jc7shrnl2ct90nsh3bgtn33wnr4r8kss5m359njfivqy83 27 \
-1lwen8ng5evu0y4o5h8sncq3167soonrird2xxos8tgsk31x7mayx69b1snv0zzewjtmmyocmkfgxqxphwu5ao9bx9s8dcmxutv6x7vavk41ljq474jzt2wx4p43xh88xkach7knr0vc5s696hi3m0ow \
2penkxd61mtg9pjk6h05nle3res0xs2nf2f8ho20klt4fni0ahc2bfmi55da7pa5ajf4oz0sy8isg2mg0se25dp5swbfd6uaimn6lsp40h18vws6dm651n22w838ehfk2zj6ohvxmx0gggon7yoi8ol5 \
39tt1x @e5,1 jfigx51jlb c119v3rwo5xc @18,1 3eg49zfez0ia81kmh9fk @11,1 1sart9xq51oa0qmsko2pbernpbv9i4gci47b4 @u,1 \
r6qx48agc2wki2xi9df969rk8uap2nsvzxu2rawh9i4e8sg @q,1 \
9z2rt7zzusnbrp9nx9b40ukiuy5g4zlv6v8qdasecurnia4h1zsz9d4nihd89k8r1x1w45cbucpldsvx5pcz1osye4u7yihlnek5i5wiin5wux4m2tns561tdn3f7vqv1bfgg @g,1 \
vixngk1lq1xf5r6nlfawv0n1islim5mnwwjn80jmyy757e6ujwmzln2g75x4cmdtga008jnub5qsh5psook4wstzueblnp1d3ha1h5l5ys2s5hdxjcssr4z6055oyb9uij86cven9nfpwcgzk @f,1 \
5skxb2x92xlvxmd2bjing8as07s8h53a4q5l0a4ktfubxhy03qpsne7rvwgzxsu4gyihz4lys8hwdxqqmbzi8h8fhflb058v7tzqpu5jepnrg3u1ivnfelpq80b0e7z381hl76ttg1w33ovndov90xirip\
ds \
dnlpqa1zh4a7wsfhsrtiyig3n21g23pt4lsmxud7i5crjljjhqocwx2ryy8dtpydj7cpyuabtrnh7k7sw9mw75nan9066bk4gcld13hk5s2pukp1soeuwn6p5okodhvy5q29cnrdfewfrpvjsjh6s1ue1g\
m8coj \
uu2vwsur304ovghbdqfqjv7gdk015hxthk8qq6awbpuprteyhg49gxtgpspeteg91wmb0sex987qgpjjcymdrayuns1izvo6q0pd5g0cyxfh11tdzdfpxvk25ir0c1f2kfylv2yvkcl52tdf4115qchfab\
ov1n4pslc @jn,4 -gr6gjz @2v,1 2667vh @o,1 b817 evu4g @4,1 @y4,3 0 1 -3m9dx9 @39,1 1lt1bn 0 m43td @3j,1 3ew2dh @32y,3 @za,8 2ru0fd @o,1 -5n135 4rgu8 \
-7multh @g,1 @2gi,8 1fu7abweoxo9n6vh 1298iqccqffif9z4 @2gi,2 1gg53l 117lb4 @1bu,8 31 @k7,5 e p 1n 1 @1sq,3 81w371 @2g6,5 @1b9,3 szyar 0 2 a0jgax 0 @c,4 \
xenmt @c,1 @26d,4 wfciv @h5,2 iqe6f @u,2 324mr @je,2 kp6uv @6,2 jext3 0 1 4uqg7 @63,1 7 1fln7 @1bo,2 q46gz @f,2 46f0h @45m,d 5 @19o,6 3 0 @eb,4 bh25zj 0 \
1 52bax0 0 @19u,4 5 @i,5 @sy,h v @18x,6 7 0 1 96jkkt 0 1 7ctwbx 0 @c5,4 @27p,k w @1d0,3 7 0 1 5ighmx @1d9,2 @2hc,4 @3,3 @35a,a 1hcl8m5 @45,1 -1khwln 0 \
11ldjr @3o,1 1mibf1 @6,1 2eih3 evu4g 4rbwd @5q,1 -zrxl @3cr,3 236r3i 1k91yi1 i -b1xgpwjb dw0heo8w r 1qjtid9irusf ac4a1hqhepz4 19 \
4lqv5nsma5m9pycznopndpzoz2955e9 c2c53uniz7ddq4iscyt9fx00axqu8xz4 j h6ph6knea1loh 8po4fph2ussao s e9fpifkte76tq4nrl 5ej5y4ttn7z1sh8n4 1a \
-164wzag4w1ls9s0urlbf61cwv83l9a397axnx 2itmzy0m8d8pbh0rh9g6t3jkmw33p1reluzgg t 7y9h7h202lrf3xsgzbrfw7z9 rqjtkf9wtlwll61csu56abv4 12 -5qsvrz4xmnxevsrlssg0 \
7gckd6y4zr9bhfaelvu1 1b 316294d4w6pmazjo1t2esc132ixqgimicml5t81iboy9 6h3nu4vvmbyq6cj87wgiuq5tvklfouo04vipy8z18b68 1k -28lqswumvr0lh3sqosg0 @6,1 13 \
-48vkclzr4crzdkqf37t2w8kc3tgtmd1c9fxfk 5f16whwbe9y2zjucvx67vozczrhjoyfuytoy1 1c 3kcstdcfx986tga1fkhx16vq4hv22hr4k159oei48h0oby3sbnk9kmjo0 \
6bn4yf614sw31azf2b36oyqkafatfl3zbcobhdmhmggpvaopg4rvee271 1l xskh9f7xj12g1ubv4o4muzi3z31qhaj5ds00 @6,1 23 -3kf8lebc9c5vu85y2jkc4rl0jrmba3h3txr0g 0 1d \
4pdc6qzovu4w0qoaa48wvyu9qdjmngbxykqci693i95sysbpt2g1vq9lijpzoeew1 avww4h8wwspb8vek32swh85oc2d3bmgelr09iqx6j8qr9q6h6ljlr3olzvf2v3zwe 1m \
-m5ugab2y2ryezdl9xqedenqt6ibooqc5ctmjg6io0 2s9edziacv31isdwxqlwszdpv31i55175m4r9yafyn 24 -yo0cbawohr7qm2q95gcg0g8rif0mwx4hrvv6ila0w 0 1n \
1gqs00l9lk8ykqiannmmhhgt8u9fyc00xowbltqarstl0075hebsafsj353z147qntsrtahsihqpdqaavalo3jokyscs6m800 \
4yg9cq8gpkpckv3d91ddu220jbgg9zvkaln3vevsy58x17lhyegfl9s2iekvp2gpscw8w7llfhhgsm751e2mg5fh0hbatd365 1w \
-2zemu60vdjx8n13tsucjpty95gj8w3bbq9nifd7irk5z1mhayjjnexc05aoedt5mv47ilk79vmjwnrp9mg10aits6gug699ts 0 25 \
-24at532jtc9q24l4fik29ic0iq11ac0hovti5h44c5i3vzqxxnbfwmebdwe5iysuknohk5iqyg38xsl647upxdp9uvepkw 0 1x \
-300c2dsevgrlubacylo14b582dth7n3w6tdvn90qb5glghfvpxdooko280086cwiqmu5h11rvb8qpvxkezez59zaoqhfo2xhpl3silex \
3c6h67qf5giael06uiuvje8kliiv84e0dpys5hydqdnv2pokgulbwkv1m3xbhwjcg13sh6mmtvux0qisk45ddi254dfl0qypmd30r9og 26 \
1mbrtjcjskw1hqo9z6z6fx3ipzzupdmpxdg67ox4rhj99pexzfoybdnsku3nm07p9x3x401v5f58riew1gyjupxlkpb8vsjmz3d5fs0 \
1vln5qum0tjacpbcuo3v8nrbl3o42bgvpputc3cl836o89y2ih7hy2qgnophptjvr0mdrnz8cb652nx2kbc0ruepdpk0ko60wtuy6c7 27 \
-1k1bowqrp14ewc05w2zf84jtycmjwe7kc5bw988gcw4ivr6wwhziua9h80cklj7bq9qe377r0cv1o71e2m0dfk0u2d4vmehrcmisep16hkilgcg \
2i7qowjqhsbtci3iubl91tgyf8gs1l1dh52kznng1lm9hfmur3bjiem51e0ho13na0ju5athbjuvjbdkfhcz9chnsffpra7knuhbe1gyka3oimv @1y,1 @29,1 zad3keyyyql cx5cjv63regw \
@18,1 zkvdj9puln0pf7vv4utc @11,1 1g17q5y6unv6hwasgsbo98wym0vyn7psng5wjk @u,1 hx3j982uttmrm07zqik2pc2irerndvovera8q1hlvk @q,1 \
16wmuou6tvd8ok10mtp5twp0o0nbhakrq12r0fl7dlqaxtv4ohlcv18opuw4tjm15lhb5x0rr2ir4g5oh9zspckrxnrldnmoe8 \
5msxh8ju2glv23y2k0blpz9yrb0c6yen55kg0a1ro9k0otu7jfmhu87dz24h5gnn91v5azxp0xif7zr7oy02bj8454o1q0i2qhkuj0l \
5anp3pqa937wlf71ihce2sp70fmc59e22s8tg06m523h4rnaib5fa9xw3eyadw547ck0n8yg45277m4g0ahz439o9ar3ybtpxnjzl9vapq2 @f,1 \
6c9mw8713g07u2rqx1m2ju0y1zrua78iugwuhsuk1c83tmd1aez6gdrsv4ggbj3wq5kupddprwr2akpy063bg6hw4b82tdtf0v64d5mmvxn6apvyebk \
3tr4f1clyvlwtrnstaqmnguf78cb7mbs2ckhn2zr401luqcjyxc8bb98n9tiqfq2gevmaxe3pjvpx5vyuky0pdky1ecz6it99nrxouy69tfvz4dlh9n1xv \
9ipep9mo2zz253bde11wmeljtmcdhx6yhk6uywvmoldmrce70gsl2ugxun1nbyb03df8iumgz5lz4nhb1d3gnn8voz7pkomcxt2tuqc9hzjj8accd00q3umvpc @9t,6 -1lt1bn @2z,1 -ap6yn \
@4,2 @2v,1 @9t,6 -2667vh @8,1 17p7e7 0 1fzu87 @3kz,3 @9t,8 mu4nf @g,1 @9t,4 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v 2bg3uyiqeabpqt668 \
6m386i327vfeo33nl bl8jaslnzfmkq1uv4 9y48f3gnaasy98yf3 99sffu2xl5auz8oow 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg ak4zo1 @16,3 @193,6 31 0 5v @1al,3 e p 16 2 \
fvkbqx @4ff,4 4 52x4j @40d,2 875zoz @qm,5 29z4l @52,1 @9n,4 pp83p @c,2 18i52f 0 1 64haz @r,2 iooyr 0 1 vczo9 @c,2 fohxz @9,1 7 17ur9 @9h,2 2pds9b @9,2 \
2pepn9 @1lb,i @6z,2 1pc5kt 0 1 26s6yn @1kt,3 @1kq,3 @78,4 15 @3kz,6 cb1nqc 0 1 48bt70 @9z,5 @8t,8 11 @u,4 @1lt,2 44ud8a 0 1 b @1i,5 @19,5 10cuufj @2b,1 \
-1ejedl 0 265l53 @2l,1 tsq95 0 2c941j @8,1 e5urx @dh,1 8k3 @3a6,3 q1v1p d0qvka i -6irqwdon 81cl9em8 r 7x72u1djrtjb zw19njt2rhmo 19 \
d7gic7bd6r2oddj4dbxq1cuszcdramir r2nmevno8hrd838nlengn02u0yqay35ds j kt6lxw1ckecc1 9hsxe28ue902o s b25xv923ndwcm48n3 4pl1314e1whyfmoe8 1a \
-d5nx7tjfxbny515gbwwx1jkpw5d56o8cmanmr tis12bt6hewgamo2kfvoi11799il1uq7ivlds t 8zwtdsiiitlovmh7hktlf3x 12nrdwecvm2pkuwaaw970tbg 12 -3fg4ywvx33j73rt5vytc \
5rse8iqwaoqf9hl814pz 1b 7tc8plkoyrt5xwez5zoueha84w2z8n9okvusc4kcuhnn9 jfx8i17add4ploqxof69k45ul832k9a7dw46eeietdwps 1k -1t7gusx3qrpf8wmx2gw0 @6,1 13 \
-574awdak36ew57o7hs3t62y0joztl2vzvlz40 53ppcdio2vn1287zc6v06h0nudwtjim4mibyp 1c v1l1ag1f0wamnhp27lqvpp04mj40820dqoccxu69vwt3kwooy0tymfn9i0 \
1lqsfpub8b3lbfe9qcxeep00bzm54dn11j2mdsx7qlb0wibxfdlxev2k9ld 1l 11um5rb61io6j8kdix5wovtetecwfonf162o0 @6,1 23 -36kvxxnjsjk2y6ezkt4sgtp6lxs4v8xxkecqo 0 1d \
h1kc3jmt72b662n4ho593h834786qn2ywbei5b8lzovhn4v2d8ukq4jplrs2pbm91ud 11ie2kubfh91m6g0iokbady4irsy9yxo1wq68x71y7j580rov5yofbyi9uuzevd7sv1c 1m \
-51icmajfaw9bj1kah8vakke22kauunotv4uf89hc oxca4vip52thhcq00s8tzz9c26qwv5lqeslr9wxn 24 -1iboagma0rfuwoubill1g8lobxh4vtq2jqjle77thc \
3pmquc4z8s842q17e47fctw11nq6a711ilbcn85kcb 1n 23lj4fs9nr2lvkkggkaasai9naqjnc38f8z4rmu83p5szdocnfq8seuphnla00mj47d27yqycmrigclipgia6hmilg50on0hri80 \
6enpr2t6d7s9iz4dnbl48m4sj4kne12g587q6krf86yuz6uf0fwbf62alveqqp3q5h2i8jdeyxjdf3oplrgbwn1nq1q7u9y8xn6z 1w \
-s43iyw7r2kzopzh864u4zjr3pum0sjk6seh0bj27jvsklwdznwjvfrw64m9tuo4fc5bl9n6kz4a65yhvn2xaibrr2p59mngxn9c0",
  "18um09jo8kihuotunj93toaxjpw0jq7h50li3a1bylcs0ubwx33a7y6g293v76vq32bhjnrlwsirlxpsz8c6bchbm2c3ivxnqjict 25 \
-lhvawymlx267a2rjb0fc1kwce4kkmezw5h96e0np8u867h1sxcxol84y3iomfwtj125ocvxzty7fwy34gl02dsgw3v3sz5s00 0 1x \
-40xcyvitcpmjq8fcmla1gn55dmi9tw0nqpqclytdkd65ji9fnk61an42xl8tfrz7ia5ydqiakn2x5xqfgd5s4050n0ww1mpbrunqeokq5tm \
4k44dwzamn68v80ma1l028d8gjs9zrfc0t51rqa5l72rl72tbulh7ec02infhjtl68w9uscb783nm8cyrerf0k24bfn8he1knj39v3bfiih 26 \
3wbhmw9ohn7g3ekr2k92fq8i6ppr3ezyy8iu1ew8819tyqkzvq9pazbdzf4r5qi4wk7xpltw0fo4lsb1lrgsa9yi24b3tmp51ygi9x37k00 0 27 \
-5gg6lecxdvwuleqek4cwq5vouglj5mm0rtg8xei2ahsixfgw61cva9pszf697070u1zt3jscsyjen1lttl8l8ma2ulzr2ilkxm1w46ix0gwe22o0 \
8zonwl2y0c258winbady7alsd08cwv2j9ewpb0wkm9xcr6f7w39lviibwl6bde15g4jfwdg6pcnk0wdiffu7rfyz5ewdooj8toy3mfxp462wl5jv 5mhy3 2dqf4 fdpzdf5orel 5zc7lxaugkxs \
@18,1 o8ch4rzrp1oym13k9qtc @11,1 1ofpisyod7fla8o6falssj4zofreh0c3vpzfuo b4w8j0exqcoc863m6cma2ho34z6iul34jry1xogp0x \
2ceaklhm5slaxaovrh27xvlg8yrccp7qqkrxt4co7wg @n,1 cfvtdqd7m4fgnungbdiz6m2qjtaetk7ymn8nn8uqvhlj8bvq20q1tchxc8bfqjlyc89um7462cws4u7nccqx7z7w7qqjqwvwiilmo \
@j,1 421b7hlfq55p7kgjxkmzmfg3hy0ktz8rk0yr1buobk7s3d1rbzixiwent7l8a3ajzky96ktc9xmygdg5dho0z2hgpgn2on3kjdzfmwva1qujksg \
qz1zpr8u106fqpjxxv5ulvtd30p2ql7ls8q3x2pputs29j9no9stmjizpriy463gcdmbp4ck41yo2p4jabinabwxg8p521lqh2uavbt3ci8prgnl \
1xsk9ts6jmmnn72owax4yj20afyarpy46f8ivskweaykwupzoxbunq15esq6o4rfzylk4oenpden6e0ku3d732pxxx79dy6aiw20hk7x11hwy2tpqtekg \
7zdb6awhcjbajnl2md1zs01c54c1zaqej5zkmhug8hheumvshhclz73pg89pntvu6eezxgndv42xcv76xz4dukad9f320sby7nuwwruicknj0rhu0s40wo7gx \
jrw4rimsr4qpdjitr3wjn07owh9zgbydmfghqz8uvqevyivyn7mk1gjdy0nid41r6yx78ltpvowuyygmmrq3th8j00cxepesf043kvgwggr41n6lvg6ykzk5ytr0g @126,4 -9a3usn @2x,1 -1s1ewh \
@6e,1 -27ks5p @2t,1 @4,1 @6,1 @8q,4 -g80e8f @8,1 -1daax 4ng5w 4eshx @37,1 16a1h7 @6,1 @126,a @8e,e amjd4tnwlgbh6i3t9 @8e,5 @126,4 @3a8,2 97 b4 @2du,4 \
@3a6,4 2q @10i,4 hp7ygx 0 @i7,5 @2yp,2 1c0dkp @109,2 xan7l @1he,4 @3lb,4 e1h6x @o,2 jld83 0 1 xtt7 @iy,2 g2kxv @9,2 1vds 15v1h 1 qmdkd @6,1 b 8qtcj @2du,2 \
5gr3d @98,1 @3tg,g @c,7 @4ie,5 3 @4it,5 15 0 1 3x40bk @9,2 8p5g5x @9,2 o @6,2 h @6,2 9 0 @o,4 @4o2,15 j @45o,d @2hl,5 @160,3 9 @6,3 @2go,2 7 @3l,2 gjdgmf \
@9,2 1f @4i,2 @489,3 @483,3 @l,3 @2i3,4 @47u,5 @47o,a @1r,c @3,j 8 @ct,3 2 0 @lg,4 e 0 1 es90de 0 1 1r4gik 0 @4qb,4 @2qw,w 5o5fel @2t,1 -haeql @3p,1 \
-7iktj @pa,1 c2ycx @6,1 82r6d 0 n5acl @2o,1 -4stz1 @2z,1 k 9 -f15n2 ck0xjt i -1du5fl0e9 1q085ogzk r 9gt31pmpzl 22r8u2inb7k j cpixctmb ebpmweeyo s \
-27p1t64a6jo1 7zunmz2hb8hs0 t gtkb6gv3jf10b98xlznk j7lpjf8pkzc5y71cm6j3 12 -61np1ec0mfkfzk74 jo1fdcrqvrcul16n 1k -po295283qyqycetc 3to9zlhe86bhy38ah 13 \
340f491o7k67byylthowb4dvpgr5my3gg 1n0bzcw5dvvdcw3wmso75h43iwuekeaczv 1l adup2sn82bttgpg30g3pzuep7gbfe6vpc 0 23 -lxcum1nno5i7ephcwmjbzesgt5wqm8sg0 0 1d \
-1x1njqekuvi13psg2ctz4ai33s017ij2iu1dl49 83kat5d9nbgw3tv41s5oidavzmvnp75di74r6xy 1m -h17kdbr3wuwqfl5tlx97ukgnoxqgayq7yriolc \
41s5ekomtnqg1wxk0w2u96nfztftulkor3kdlgz 24 4p25vdxsvx71pihxs5kyr6v1el3c4ev7h1f5s0 0 1n -5dhhdgj06d0342dg6eh3hh0ljjfya9kvjsf7tqgow0 \
3zibxlvdkq1qwh8uwhl49wd041uch6kxw3j7hlzws97 1w -3m5xj2os1ajd9gol9z3kz1055ocu7rgrs2rmmg2vizea 9usbi32kk8ebiamwebh7kh05a0k0uh9rscqhijds1uqb 25 \
-3q63yhlaaz71ca8flubcnyyfu2h1uyyko3di6f7szwbo 0 1x -4upr5i3ds6fiass334ajq99vr6ga216a49gupo7svq5j4cm9sbc8z \
4ru2hbsc51j9gimx2vrh8xit9erk8s6znjywigvsu5ih540p3jnr6 26 wu8zk0ftuwkc6h1r89foo9m8souqktnb3rcaz8d27fqfgllv11c0 \
sn0evyq0u97kr3tihakvhl4vkgldgp5xxbtf2tat0x2uuo46l9yj 27 -6h681oplj50leeqgi2n4hg4ghnai7a4eoenufe80h74xfbf0mnd1wbxv6whs0 \
9rars2uq7bxni9vvd2p6wyipej7wm2t0rorqv2fkz2k023n3q1rm3kbvs0py7 @1m,1 @1r,1 6ymwdar 15j4wpecy874 @15,1 lnyssqp07umtlr5z4 @14,1 \
a0e0i4k2lk4hb04vsaqmw0o8n71mzujsao @u,1 14nuvdukymki6aa8av4rky9qkwfgt423pdg1nmyo @n,1 3pxxm69fvrdluq1n9x3krg6htguk4uslyv6xtidiwvmkg \
2dx18nw62irmq9bgjfvqmgrempds4e3htrzg98fwf2r8kk0cjrtvl 7kkua3tokfy4ae2yl0mwlzz6c13pte0bghhgt66uxim4uyfcir2bcw @f,1 \
mevwg4kozls96ox6fmfdvj1lvful08euyyvn0w6bckmphyvalwmndd80ovp1im39c gf13h3vcpcuvz96qjhkkkmi99rieneq9tf8db8xj2kg2ppbl263oc3hopogc0j14ohf5 \
112i4cqhpdtmi8romfvler6x3dtz3jy5a6mo0k3wkfs0mrzosoyiqk4e0jinfcwzgf9jhy8zk @3xj,4 @3bf,4 rvluh @3bf,3 @l4,4 -tkhwl @63,1 7tf6r tro8w derbj @6j,1 wf8yj \
@33,1 @3mo,2 @314,4 @co,2 @cy,2 oht1l @3h,1 -28f4kp @e,1 -gfsl1 ilsnk @26r,8 3eai1g3cnake3y96f 2k4t164k1d6mnfnr4 @26r,2 306btp @g,1 @cg,4 @cq,4 @26r,4 \
@v3,4 15 @6z,4 554ypp @3xp,4 4 11p9pd @cn,2 hcthb @8e,2 @cn,6 s46pb @l,2 tljrl 0 1 9w86v 0 1 y2165 0 1 146l3v 0 1 146kxx 0 7 27a7r @10,1 4 p8qh @1eh,2 \
1k38bv @1tp,d 9 @3xy,6 9 0 1 gjdgwj @9,3 @l7,3 @jy,7 11 @l7,6 6zcac0 0 1 9k16ld @82,5 @7z,8 y @ck,3 56i11x 0 1 bcvfvp @c,3 @cz,3 @c,1 1xetvqz @2t,1 \
-2gpas3 0 22hes5 0 1kgrx1 0 fijgz @5i,1 l66ch @2f,1 -78a6z @l1,3 @c,1 4121et2 i -eh9s6mjh hwp29t4w r 4xnipkfxnz 176j7m9i5ds 19 \
6o10b1lc77s5ty9qahje9k1v942n6ifr 11frs3ei1u2fzhuu1eym4qjel32yyphhvk j 1m1pm7pp7tx6e9 mttu73snb97ts s 825m0iu5l5yxxe9qn 24gadiqzkofgc61ts 1a \
-s3tngp6qiiz8xa7q9yhy2uyeb2tzloxldlr9ur 1bq2ron88trqcauwemkuc0f1mw4eukeoxcc27z4 t ksodj43e3a7su240ieo3lzt 2jz3admk0ab6vkfytv5im4nc 12 -aae25g43emj3y8zzw1s \
ejf7b2utpt5wjvrnulx 1b 2fztvvtx9rxgj3y07i1peafme1ex4hbnacupb78942ycr 4s8peenpiv6b3v76a3rfsg3qumk78x6acjkfyj5agjy5j 1k -rt0zsup13dh2b5x5fr4 \
2ae25es6oe99ggo0r5g7 13 -ern5jn6zswvo24npt7dts9q925h01kdn3sw zcznj1yacqagzehq395mani34z8hb9i252h 1c \
56200osq4zb01rvby8ltuatis0e3agsz2i8dav8fin30zcgz2vze18o00 8tuwlcjm056sl8b3ht4u7ard3m40h2gs65nn7ywdfsd79dclt54ngvb3t 1l 3hoh0ql4ypfr0y74v8g3qdqcyadwsbau96o \
@6,1 23 -oqd48ukmjiph5buggxa0cljy7mx68bnvl6o 0 1d 15ec4q5vz7xc5bhbcal7t6icsr0h9xdcbzl3jes7np1rbum74afyvs1ep0nyt9ekth \
4dnw42qaplv6nvjb05jd7qbov3ns63d652v9aie0nijlyzj9nb0mfp5i6jws1xu2t5 1m -3kcx5s0rx3n91l07ex185e66o9egfs31xh6yi7eo f304zdiqskzm43irvrpeimudeenqczbf8wsgkenp \
24 -3w1clzkgb5a1m5h340005u377fgwj8su8vce988w 0 1n 8k2hr9oqfg61w7o74ovmmuzodun8v1s07f7izrgmgtqqhehbiyndzl682zx9efl4inv0rmvq6pbgt9b8hi2b499kjmgmlsn37k \
tgc5z2d7ra1agkq8pjl94xvifs4zxyl2qljw1am2cqmg1xvj5qz5a0r34h18p7nhgbfau1dff6rsb7ie2u956w2yg0b5on21tl 1w \
-1iqy2a1gjbtb08lyunhfx0765aazh39r9dp2ljns631fdbrnjylrmxceikakroivrxxxt8wsxem9wdxviu6cybb92yk5d3wg6bk \
2gd0hx73n9u3vdq6q4mrretmjbceztvr87sno3vu727vc5tmlh8xfu299df3q3mygcy9wi44a9kbcxmj68irfko8vc0xh1x65gr 25 \
-7cc0w9dm5mzgve4jqj03d35t3juxrs90lprkme7j4a59cluq98r9xvn1vmicd24jpttm6h5nurp7e9y87y890oej1qdejnk \
9tg1zosel3cfhiwqwij31nai59dnzbj0wv6mofjcs8vhcnaidwzprc911hoewejttft3m0gh5299fqi4oy31qaozhc3pw7oolv 1x \
-1fc7c7o84yuzg5nc3jjrp3zz29nz541ks7gl87q7w6mf3uv0sp66ed25ynse2qpy60rh1b7j4t2beprcd7fx0ren03cjzeg8bpaynpvivq \
1jjouse3082x1zd2fkznq6w5a6xsuojk9vd9b7nrynzmxqihle2hw3torl821duf1xpfy8cm04s90xdwhiishn0xaduodsovm8jyj75n0t 26 \
1fzk1srnhrp0d2e17hu14fqdcc6lbxysgqd2s2o07ye1d6t3hr30fbbq7szhloa96eqlxmgtvij5u6fghojiuy61338bfy60zju2j5tkw0 0 27 \
-da3n4xpqf8eyxwn2pf8y58sg9ecaepobszpvc07yyhwhg86hjcxn7ef27g1v3sh8hxhjmn76mavgyjrtt2jfnaugm7fatzdz8tzw6r4dwa4sh5340 \
l0j22dovgk88sifr3p57jo8mbptpg8gsw9j93f8hfamwnafsi4bwtx6tohklm6w5rthambgb10i47oip5gxsquczn0vo11iv8nx2ktvwg4f69kqph 20j0pej @23,1 10zd24b6t4jz qnl6xar7bm68 \
6v66g8ck16rsde029gcl 1alyvh3kbzq713pe6ckcg @11,1 8mkhwysxtpa04yoxy9zev565wbjggjj0aqdc @u,1 38yl4cc2u0zxodkzbqs4grwozsgherve9zeptpjwg @n,1 \
ql417bsxf8zzvz9wioek07ksasd3ftmwdp6271nfpqioi3j4cp04gk4ec2eowp5b5imx3dmh75bgupwuilpokty4cwjc043etj4 @j,1 \
11anpbjsoax3jkwurf3zug7t17ri21qnfhzbm1ayhluyp0o2rx3qvbtefhc0ra6n8qvbscrmndv7y4o2rqxkm70e4c04clsghaukczn1tguadc @f,1 \
1gr372jkhtilsh75cpoj1n5d3xmcmqjzqqsgfbd37o9znojwjcv0eescw2qrevvrkv2wsupf3kthcg6nwb8bh42nqwmcm6isepg7owrb49mrt34ek9w740 \
x1vw4lp3kxjiyexk0jdx1vqwysbp8lzb52e7su83nd4z5pdcaqbt1hkrk313pomuk1rvq5egzrlhd92u8nc6gke2dk3aov1awr21la6aqrw9drbscfx044hf \
27tvlk06pt2r8jkulrrwrhzq9qir6791ahzgkx5ykgi6r8r9ovahr4ruko99x45b3ny7ckwnem683r9zkvniguu9xxwn8vcqu7exsp79qo7hdf2dirtzgiahur3sw @8b,6 -7tf6r tro8w 1nfw7 0 \
@4,1 @2f2,5 @8b,2 @39f,1 @10,1 6ykpn @4,1 r0esz @7z,1 @8b,a 2602j ilsnk @8b,4 @1n7,8 gq2omtbbd40jhrbl @39f,3 5jmy47 @2f2,3 @39f,4 @460,4 @3jy,4 31 5k 1c 2 \
2srfkz @466,5 @22o,2 2 c29r6z 0 @9,3 1 1jawb @1f,1 @tf,4 gkwcr @8b,2 1e6han 0 1 5c0a5 @ga,2 ted gqte 1 6bjnt @gm,2 1tj7 16v7k 7 8ehdb @85,2 2e33el @l,2 \
2e2ii5 @tf,f @js,5 eh7eh9 @6,2 2262g7 0 1 @4eh,4 @jy,7 16 @u3,6 @8t,3 5ighjz @95,2 95 @c,2 @1nj,4 @u9,7 @8h,5 @1r,6 @tr,2 2f7fi7 @l,2 4mvl7b @13,5 @12b,b \
bjnu55 @2w,1 -d9su1 @34,1 2jv6up @4,1 vh3jb 0 8u5bj @47,1 i5z4t @6,1 -s0x bwo3k o 9 @c,1 pherov i -m03nhv5 19ay9874 r 650wez2we0bh bpgadn8q43r4 19 \
1jt8qvjyhgdhdvmte77eg0n6jklwi8mhx 3njjjq1s490d7z300oj992lxbkwp8iwku8 j 2nr9mn9bdbs2p txepl44vsdc0 s epn7eot86tcb66aob 55lvzaqxjysadvcw0 1a \
-18q4g23xbqgz1u599dda8xq6y84djltj9bybvo5 2ewb01p613kwwvayd25yqzfls7uwq5yzdmp22o0 t 1sy6os4ff0da2syded6vsg3 f3cz0wy73l8u1oivbit99hs 12 -1tazudvims9qan8h6o0 \
5ofi3li9ao4iwv6mx1z 1b r87g7h9g26qref0pw20w4nk9x56gmfn8lmpk5md209qz 2csnxwdkk8e0rscmtzldesoa3o9qe2zl29ut8yip6soaa 1k -225ug701oo9cf33qio0 @6,1 13 \
-l9hs4m35r05qcz70kgwbh09cj5ejhbw1fcw p5l46xkyjxvqmn299erusitmvkupzkncdjz 1c kh4mgqm12z3vjg36g1gej8edizgd406hz1qrdkxqh5j9uzkn607141mv4 \
velkir1h237mhy4yay1x3rwi0jber35buxv4059b6a850ieok1y3d0haj 1l 2f9r7c5557zvm58kopttgt7n4c38zpnbpc eug043alkmctvnn620gft85oppvpdblg5n 23 \
-i1ys3r9qpqr9ir9fd12o1qbfqd3qzzaq4n4 @9,1 1d a53alp67cf7q54flle1c6z15yn6kj8rs8p80t9b7j5mxb5mc216ais73aa6fbfp4cz \
w8c326xb2rf7cxk1pytgbsfe5jn9uh69iw79cepb9t6q4cparo4f1hn6kiv05647e0 1m -4gtl300d0as481owyq6awrt37xu3nlgum4sgth4w n4k166dfbhmzdy3jrkqlx2zyadc99178j5joibj3 \
24 -r91prtnho7ii7rfj5jvaseue114doc9b1l53dtz4 1xdo3ij49ygwy5uanaq7tr8zuv40rr3lplgn1iyl9 1n \
g2mpxu7eozb7i34hii0b8b24u2ddezu53s96ciaumajnmj319ion4owkzl9kow2zxvarbwvx4jb3sc5hzl67pyjccguxucauuio \
17r47msjjg23p2uiqy0p1e66irjdag1lbpcrnym9uaevegkxsegyj961o02d40297wrfbps12901xumv6tbbhqvp7flo2rxnf4ez 1w \
-ttit87w8igc82ngq7g5e5xbqqqedpz1cg805cyjstc2lqsiiomrm9av1jac2xztpzagjsp3xuxnovtzlc667uwzxhr5rtzu5ts0 0 25 \
-3ggxjw9fusmj45dcqvdbm52m9nju80fje8fllilqkpq16xne26v7jqnf1h8yob0424uv46z3a6utctuw0qpmwtg74v0scxds \
3z6xf5v8ba0c3j4z6d5jrgxbiv7r4qbr8um5g8kj47wb4s32ky9onqqc007qjn43zpehffn07d3g622u2nxrsminl1ywz9lrk1d 1x \
-di45x3bi5a136pr57ss7fclt9f7vjhk9mzrdfbads85ieo5106idcajlhtvq2g4fw0k08kzjcdp5cfqoensdf4i27pst7y2qgal9gfws5c4 \
fht577cr0jyixx3uhbt7k1u7d43va878w4d8uypa8deq0eopb1wd0kzaxvpy2sohu4eeajwqqeoq0mb3moh5q0n2bi3sfv8mlaa30dnzhkp 26 \
dufjl3p58x9rf6vj3i6dfe2sgcuxb94vnl17t34uiar6skjmm4q8r5c8pkrd38sy8rjd8qcxv5s53qbb15gbw45qxg5rp900zvl25e2t3b4 0 27 \
-cwzk0tup72vwh2orqmtziz0yef12kour45guptk1gbem2ovvoobv0h7599czyg7ocwfqmvsps9b9s8nplhf2tzu4k7ajif9rtt7sna0fl11vo3yhhc \
m25w1a8l3daar8iebhmnvr2ho5oylykt4ni1zdr5d38oum5n2wpvlzibv74fat7jfx5le87ywt40amt07mftxymqlg9xsunmgzwspsssgddq9tj0cn @1y,1 @58,1 8f0rg2adfur 5uq56tmd21vk \
@18,1 ofx3m0acenkrwfbrpc0 @y,1 bbq191jl621dh68c93x5cre2gbes2dwym77k @r,1 k81b09aotd7semuuw1uq0f47az5td3o35q2nv8pkw @q,1 \
gzg9pr1hq0kuc9ru69qbloso3l61fll9my1j2crvomw6308avb8vcbb3t2o4d4sk6epc3893fjn6gnatx14wqgx1u1uya3nu6m80 @j,1 \
98f00o1rkluh25pcca4zahj7z1qgpd8ngeha249391x2691e7vacf5432d7gna27xno0ce46ev2pyexe38fvpyyzeuhojewb63vi69cb3gft69s @f,1 \
1muzk660qcmahyqq9xmzutmtva4tym7jlioh17lyumgfxgfw7gorda9h2v7dy5vmpazkst9z8h36esmjz01tkl4257k1fxvqu4gp503rhns3wokp2qr49hc \
k0d185bnzvus4l76dyfetsnevmlhxb5h1jhf03emcax6e5sm63v3iuu90sxx3dvinqnvp9kr1259pru1mcwiuseyq9hzrrhr67ijgz5nzvi2ai6ql6y0zhy5 \
1c9p80qxb3snbvxikmfgyazqw3ayb2desvrkhbj6u71f9zika8943qt2fml1swrabc3mh0l21r22ymf72jy6w6wv0cn13f9guddu3cas0syeckusphvdq1em1qy2o @37r,4 @1w3,4 -33a9x evu4g \
@1w3,1 @4,1 @u9,4 -hnp32l @6,1 -1q0ruz @35,1 -3rjhv @96,1 3aufu9 @6,1 @8u,2 @8y,2 0 @37r,3 @8y,2 @8w,e 9ku2y55p7829um7h 7fr5vyvf299flwe8 @8w,4 @8m,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0038Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0038Rows : Rows :=
  SourceModel.build half0038Geometry HalfCapacityData.lines
def half0038 : Input :=
  mkInput 12 2 .bound
    (12176513272682032569721594796630902106353731409522081325569930512668389 / 69741297466869310793444054430463196989482140250000000000000000000000000)
    half0038Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0039Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0039Rows : Rows :=
  SourceModel.build half0039Geometry HalfCapacityData.lines
def half0039 : Input :=
  mkInput 13 0 .bound
    (48821082227904038113190252955642449 / 250000000250000000000000000000000000)
    half0039Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0040Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0040Rows : Rows :=
  SourceModel.build half0040Geometry HalfCapacityData.lines
def half0040 : Input :=
  mkInput 13 1 .bound
    (333444866396666274262102037875270422680955625492555892107055586107372824220869 /
      1964543584722406151910876677468479822481480261452213500000000000000000000000000)
    half0040Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0041Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0041Rows : Rows :=
  SourceModel.build half0041Geometry HalfCapacityData.lines
def half0041 : Input :=
  mkInput 13 2 .bound
    (2035112945634892237691747533747283398341991171273204599881431841158751 / 11623549508070254332038031751115740419970233750000000000000000000000000)
    half0041Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0045Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0045Rows : Rows :=
  SourceModel.build half0045Geometry HalfCapacityData.lines
def half0045 : Input :=
  mkInput 15 0 .bound
    (14892117963791983716180573514417210274836951365129 / 71022726775568182315340910156250000000000000000000)
    half0045Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0046Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0046Rows : Rows :=
  SourceModel.build half0046Geometry HalfCapacityData.lines
def half0046 : Input :=
  mkInput 15 1 .bound
    (220002750141093181960219779160187220667686745425344130251686543378331882039 /
      1544918825449808475327234351874655026647190919991725000000000000000000000000)
    half0046Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0047Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0047Rows : Rows :=
  SourceModel.build half0047Geometry HalfCapacityData.lines
def half0047 : Input :=
  mkInput 15 2 .bound
    (43131586285949648773347744132452303904576804461258307691712702641592054529649107023177 /
      270360793642634099821116562031266594929064522008776642004344375000000000000000000000000)
    half0047Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0048Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0048Rows : Rows :=
  SourceModel.build half0048Geometry HalfCapacityData.lines
def half0048 : Input :=
  mkInput 16 0 .bound
    (119176451183363212436023190948223003299522398635299385832409209115223948675802792097 /
      576206148742796335197662472731613761991705122725598903226750000000000000000000000000)
    half0048Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0049Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0049Rows : Rows :=
  SourceModel.build half0049Geometry HalfCapacityData.lines
def half0049 : Input :=
  mkInput 16 1 .bound
    (33454742745117964287253178618069672442190546620346475433408777265504111099028134190687 /
      216288635346684552280571443880868940728412158204487792402317000000000000000000000000000)
    half0049Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0050Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0050Rows : Rows :=
  SourceModel.build half0050Geometry HalfCapacityData.lines
def half0050 : Input :=
  mkInput 16 2 .bound
    (288213097343235433255363057334052063926825926315046442969559121345684253822119 /
      1802405317986973624419623034692629148208836372889532500000000000000000000000000)
    half0050Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0051Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0051Rows : Rows :=
  SourceModel.build half0051Geometry HalfCapacityData.lines
def half0051 : Input :=
  mkInput 17 0 .bound
    (119182555708485547900611027486744089080488843002364458842071552793985086926858306343 /
      551927896602305265615022900694389005834071057956902836036275000000000000000000000000)
    half0051Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0052Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0052Rows : Rows :=
  SourceModel.build half0052Geometry HalfCapacityData.lines
def half0052 : Input :=
  mkInput 17 1 .bound
    (1641610455081528800850526586534373597737517454435500446622707406953413955801495951681 /
      11344350079350183483030355364160841192044726399170090564159875000000000000000000000000)
    half0052Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0053Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0053Rows : Rows :=
  SourceModel.build half0053Geometry HalfCapacityData.lines
def half0053 : Input :=
  mkInput 17 2 .bound
    (102632066221169091896458156071571079948786437178175584327825355296274234489617 /
      680661008164316049803401570866658325855975213230081500000000000000000000000000)
    half0053Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0054Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0054Rows : Rows :=
  SourceModel.build half0054Geometry HalfCapacityData.lines
def half0054 : Input :=
  mkInput 18 0 .bound
    (6373001016997810183095656706763478034781103 / 31249999843750000187500000000000000000000000)
    half0054Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0055Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0055Rows : Rows :=
  SourceModel.build half0055Geometry HalfCapacityData.lines
def half0055 : Input :=
  mkInput 18 1 .bound
    (1050308423131930994998956935345883723885462265474539822686972577035700228766079122337 /
      6759019874860951923904832723265602771536585006047408655028962500000000000000000000000)
    half0055Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0056Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0056Rows : Rows :=
  SourceModel.build half0056Geometry HalfCapacityData.lines
def half0056 : Input :=
  mkInput 18 2 .bound
    (17939821681454180593301526755062656015046030749849091022600206277145616238227 /
      108144318322208185749101880819555286803251220506512200000000000000000000000000)
    half0056Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0038, half0038Geometry⟩,
  ⟨half0039, half0039Geometry⟩,
  ⟨half0040, half0040Geometry⟩,
  ⟨half0041, half0041Geometry⟩,
  ⟨half0045, half0045Geometry⟩,
  ⟨half0046, half0046Geometry⟩,
  ⟨half0047, half0047Geometry⟩,
  ⟨half0048, half0048Geometry⟩,
  ⟨half0049, half0049Geometry⟩,
  ⟨half0050, half0050Geometry⟩,
  ⟨half0051, half0051Geometry⟩,
  ⟨half0052, half0052Geometry⟩,
  ⟨half0053, half0053Geometry⟩,
  ⟨half0054, half0054Geometry⟩,
  ⟨half0055, half0055Geometry⟩,
  ⟨half0056, half0056Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0038_accepted : GramData.Row.Accepts ⟨half0038, half0038Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0038_check : half0038.check = true := half0038_accepted.1
theorem half0038_source_check : SourceModel.check half0038Geometry HalfCapacityData.lines half0038Rows = true := half0038_accepted.2.1
theorem half0038_box_check : SourceModel.checkBox half0038Geometry half0038 = true := half0038_accepted.2.2.1
theorem half0038_geometry_check : SourceModel.checkGeometry half0038Geometry = true := half0038_accepted.2.2.2.1
theorem half0038_role_check : RoleBinding.checkInput PartitionData.boxes half0038 = true := half0038_accepted.2.2.2.2
theorem half0038_source_rows : half0038Rows = SourceModel.build half0038Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0038_source_check

private theorem half0039_accepted : GramData.Row.Accepts ⟨half0039, half0039Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0039_check : half0039.check = true := half0039_accepted.1
theorem half0039_source_check : SourceModel.check half0039Geometry HalfCapacityData.lines half0039Rows = true := half0039_accepted.2.1
theorem half0039_box_check : SourceModel.checkBox half0039Geometry half0039 = true := half0039_accepted.2.2.1
theorem half0039_geometry_check : SourceModel.checkGeometry half0039Geometry = true := half0039_accepted.2.2.2.1
theorem half0039_role_check : RoleBinding.checkInput PartitionData.boxes half0039 = true := half0039_accepted.2.2.2.2
theorem half0039_source_rows : half0039Rows = SourceModel.build half0039Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0039_source_check

private theorem half0040_accepted : GramData.Row.Accepts ⟨half0040, half0040Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0040_check : half0040.check = true := half0040_accepted.1
theorem half0040_source_check : SourceModel.check half0040Geometry HalfCapacityData.lines half0040Rows = true := half0040_accepted.2.1
theorem half0040_box_check : SourceModel.checkBox half0040Geometry half0040 = true := half0040_accepted.2.2.1
theorem half0040_geometry_check : SourceModel.checkGeometry half0040Geometry = true := half0040_accepted.2.2.2.1
theorem half0040_role_check : RoleBinding.checkInput PartitionData.boxes half0040 = true := half0040_accepted.2.2.2.2
theorem half0040_source_rows : half0040Rows = SourceModel.build half0040Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0040_source_check

private theorem half0041_accepted : GramData.Row.Accepts ⟨half0041, half0041Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0041_check : half0041.check = true := half0041_accepted.1
theorem half0041_source_check : SourceModel.check half0041Geometry HalfCapacityData.lines half0041Rows = true := half0041_accepted.2.1
theorem half0041_box_check : SourceModel.checkBox half0041Geometry half0041 = true := half0041_accepted.2.2.1
theorem half0041_geometry_check : SourceModel.checkGeometry half0041Geometry = true := half0041_accepted.2.2.2.1
theorem half0041_role_check : RoleBinding.checkInput PartitionData.boxes half0041 = true := half0041_accepted.2.2.2.2
theorem half0041_source_rows : half0041Rows = SourceModel.build half0041Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0041_source_check

private theorem half0045_accepted : GramData.Row.Accepts ⟨half0045, half0045Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0045_check : half0045.check = true := half0045_accepted.1
theorem half0045_source_check : SourceModel.check half0045Geometry HalfCapacityData.lines half0045Rows = true := half0045_accepted.2.1
theorem half0045_box_check : SourceModel.checkBox half0045Geometry half0045 = true := half0045_accepted.2.2.1
theorem half0045_geometry_check : SourceModel.checkGeometry half0045Geometry = true := half0045_accepted.2.2.2.1
theorem half0045_role_check : RoleBinding.checkInput PartitionData.boxes half0045 = true := half0045_accepted.2.2.2.2
theorem half0045_source_rows : half0045Rows = SourceModel.build half0045Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0045_source_check

private theorem half0046_accepted : GramData.Row.Accepts ⟨half0046, half0046Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0046_check : half0046.check = true := half0046_accepted.1
theorem half0046_source_check : SourceModel.check half0046Geometry HalfCapacityData.lines half0046Rows = true := half0046_accepted.2.1
theorem half0046_box_check : SourceModel.checkBox half0046Geometry half0046 = true := half0046_accepted.2.2.1
theorem half0046_geometry_check : SourceModel.checkGeometry half0046Geometry = true := half0046_accepted.2.2.2.1
theorem half0046_role_check : RoleBinding.checkInput PartitionData.boxes half0046 = true := half0046_accepted.2.2.2.2
theorem half0046_source_rows : half0046Rows = SourceModel.build half0046Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0046_source_check

private theorem half0047_accepted : GramData.Row.Accepts ⟨half0047, half0047Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0047_check : half0047.check = true := half0047_accepted.1
theorem half0047_source_check : SourceModel.check half0047Geometry HalfCapacityData.lines half0047Rows = true := half0047_accepted.2.1
theorem half0047_box_check : SourceModel.checkBox half0047Geometry half0047 = true := half0047_accepted.2.2.1
theorem half0047_geometry_check : SourceModel.checkGeometry half0047Geometry = true := half0047_accepted.2.2.2.1
theorem half0047_role_check : RoleBinding.checkInput PartitionData.boxes half0047 = true := half0047_accepted.2.2.2.2
theorem half0047_source_rows : half0047Rows = SourceModel.build half0047Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0047_source_check

private theorem half0048_accepted : GramData.Row.Accepts ⟨half0048, half0048Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0048_check : half0048.check = true := half0048_accepted.1
theorem half0048_source_check : SourceModel.check half0048Geometry HalfCapacityData.lines half0048Rows = true := half0048_accepted.2.1
theorem half0048_box_check : SourceModel.checkBox half0048Geometry half0048 = true := half0048_accepted.2.2.1
theorem half0048_geometry_check : SourceModel.checkGeometry half0048Geometry = true := half0048_accepted.2.2.2.1
theorem half0048_role_check : RoleBinding.checkInput PartitionData.boxes half0048 = true := half0048_accepted.2.2.2.2
theorem half0048_source_rows : half0048Rows = SourceModel.build half0048Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0048_source_check

private theorem half0049_accepted : GramData.Row.Accepts ⟨half0049, half0049Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0049_check : half0049.check = true := half0049_accepted.1
theorem half0049_source_check : SourceModel.check half0049Geometry HalfCapacityData.lines half0049Rows = true := half0049_accepted.2.1
theorem half0049_box_check : SourceModel.checkBox half0049Geometry half0049 = true := half0049_accepted.2.2.1
theorem half0049_geometry_check : SourceModel.checkGeometry half0049Geometry = true := half0049_accepted.2.2.2.1
theorem half0049_role_check : RoleBinding.checkInput PartitionData.boxes half0049 = true := half0049_accepted.2.2.2.2
theorem half0049_source_rows : half0049Rows = SourceModel.build half0049Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0049_source_check

private theorem half0050_accepted : GramData.Row.Accepts ⟨half0050, half0050Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0050_check : half0050.check = true := half0050_accepted.1
theorem half0050_source_check : SourceModel.check half0050Geometry HalfCapacityData.lines half0050Rows = true := half0050_accepted.2.1
theorem half0050_box_check : SourceModel.checkBox half0050Geometry half0050 = true := half0050_accepted.2.2.1
theorem half0050_geometry_check : SourceModel.checkGeometry half0050Geometry = true := half0050_accepted.2.2.2.1
theorem half0050_role_check : RoleBinding.checkInput PartitionData.boxes half0050 = true := half0050_accepted.2.2.2.2
theorem half0050_source_rows : half0050Rows = SourceModel.build half0050Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0050_source_check

private theorem half0051_accepted : GramData.Row.Accepts ⟨half0051, half0051Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0051_check : half0051.check = true := half0051_accepted.1
theorem half0051_source_check : SourceModel.check half0051Geometry HalfCapacityData.lines half0051Rows = true := half0051_accepted.2.1
theorem half0051_box_check : SourceModel.checkBox half0051Geometry half0051 = true := half0051_accepted.2.2.1
theorem half0051_geometry_check : SourceModel.checkGeometry half0051Geometry = true := half0051_accepted.2.2.2.1
theorem half0051_role_check : RoleBinding.checkInput PartitionData.boxes half0051 = true := half0051_accepted.2.2.2.2
theorem half0051_source_rows : half0051Rows = SourceModel.build half0051Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0051_source_check

private theorem half0052_accepted : GramData.Row.Accepts ⟨half0052, half0052Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0052_check : half0052.check = true := half0052_accepted.1
theorem half0052_source_check : SourceModel.check half0052Geometry HalfCapacityData.lines half0052Rows = true := half0052_accepted.2.1
theorem half0052_box_check : SourceModel.checkBox half0052Geometry half0052 = true := half0052_accepted.2.2.1
theorem half0052_geometry_check : SourceModel.checkGeometry half0052Geometry = true := half0052_accepted.2.2.2.1
theorem half0052_role_check : RoleBinding.checkInput PartitionData.boxes half0052 = true := half0052_accepted.2.2.2.2
theorem half0052_source_rows : half0052Rows = SourceModel.build half0052Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0052_source_check

private theorem half0053_accepted : GramData.Row.Accepts ⟨half0053, half0053Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0053_check : half0053.check = true := half0053_accepted.1
theorem half0053_source_check : SourceModel.check half0053Geometry HalfCapacityData.lines half0053Rows = true := half0053_accepted.2.1
theorem half0053_box_check : SourceModel.checkBox half0053Geometry half0053 = true := half0053_accepted.2.2.1
theorem half0053_geometry_check : SourceModel.checkGeometry half0053Geometry = true := half0053_accepted.2.2.2.1
theorem half0053_role_check : RoleBinding.checkInput PartitionData.boxes half0053 = true := half0053_accepted.2.2.2.2
theorem half0053_source_rows : half0053Rows = SourceModel.build half0053Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0053_source_check

private theorem half0054_accepted : GramData.Row.Accepts ⟨half0054, half0054Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0054_check : half0054.check = true := half0054_accepted.1
theorem half0054_source_check : SourceModel.check half0054Geometry HalfCapacityData.lines half0054Rows = true := half0054_accepted.2.1
theorem half0054_box_check : SourceModel.checkBox half0054Geometry half0054 = true := half0054_accepted.2.2.1
theorem half0054_geometry_check : SourceModel.checkGeometry half0054Geometry = true := half0054_accepted.2.2.2.1
theorem half0054_role_check : RoleBinding.checkInput PartitionData.boxes half0054 = true := half0054_accepted.2.2.2.2
theorem half0054_source_rows : half0054Rows = SourceModel.build half0054Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0054_source_check

private theorem half0055_accepted : GramData.Row.Accepts ⟨half0055, half0055Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0055_check : half0055.check = true := half0055_accepted.1
theorem half0055_source_check : SourceModel.check half0055Geometry HalfCapacityData.lines half0055Rows = true := half0055_accepted.2.1
theorem half0055_box_check : SourceModel.checkBox half0055Geometry half0055 = true := half0055_accepted.2.2.1
theorem half0055_geometry_check : SourceModel.checkGeometry half0055Geometry = true := half0055_accepted.2.2.2.1
theorem half0055_role_check : RoleBinding.checkInput PartitionData.boxes half0055 = true := half0055_accepted.2.2.2.2
theorem half0055_source_rows : half0055Rows = SourceModel.build half0055Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0055_source_check

private theorem half0056_accepted : GramData.Row.Accepts ⟨half0056, half0056Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0056_check : half0056.check = true := half0056_accepted.1
theorem half0056_source_check : SourceModel.check half0056Geometry HalfCapacityData.lines half0056Rows = true := half0056_accepted.2.1
theorem half0056_box_check : SourceModel.checkBox half0056Geometry half0056 = true := half0056_accepted.2.2.1
theorem half0056_geometry_check : SourceModel.checkGeometry half0056Geometry = true := half0056_accepted.2.2.2.1
theorem half0056_role_check : RoleBinding.checkInput PartitionData.boxes half0056 = true := half0056_accepted.2.2.2.2
theorem half0056_source_rows : half0056Rows = SourceModel.build half0056Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0056_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0038_check, half0039_check, half0040_check, half0041_check, half0045_check, half0046_check, half0047_check, half0048_check, half0049_check,
    half0050_check, half0051_check, half0052_check, half0053_check, half0054_check, half0055_check, half0056_check]

end DiskCovering.N19.Hexagon.GramData.Block002
