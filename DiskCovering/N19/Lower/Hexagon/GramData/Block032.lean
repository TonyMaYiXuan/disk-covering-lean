module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block032
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7017, String.intercalate " " [
  "g 97 b4 97 0 31 5k kx m8 kx 0 e p 16 2 2xq8vh 3b2ozk 1 1 5yc1s 6 lxo1d tro8w @6,4 fukn 22f6m8 @6,3 4 84ad3 gjdgxs 1 18uo0n 0 1 5g6ul 89oqgw 1 qpj2r \
@9,2 96qf 4rgu8 1 6dol5 @x,1 7 49jv 4ng5w 4 15yixf @f,2 2bxa79 @f,1 4 @u,2 1 1 0 @3,6 6 1 gjdgxq 1 3 89oqgv 1 89oqgn 0 1 5 @9,2 1 @9,2 @f,3 1 0 17 1 \
gjdgxo 1 1 89oqgu 1 1 2r88tm 1 f0zu3h @9,2 r6tet @9,2 7 @f,6 @6,3 @1f,4 w 2 gjdgxp 1 10hag3 0 1 fiw6hf 0 1 3 @1x,7 ixsxhj @2b,1 -2tmer 117lb4 4arbnh @4,1 \
u2xar @2k,1 bo4f ilsnk 283kt @4,1 -20xvh 44ud8g q 9 @c,1 16jfyoq i -n35bren 11ta6tz4 r gv0ai186h09 z6d3dpfvnr4 10 7y9xuxdx9 lzh6m2efacg 19 \
2vgf0xejd5yh9ea5dwy601ea8jv58vr 5d0i5ulgsmnorlz7fahclpo17h0tn0v8 j 4ifxt3zmdi4hv 1szupee3ok4f4 s p02psd673nyfgrgt 8myggovifr26vngg 11 -1huz4xn0yodo8snz \
11sfr10tv5ww33h4g 1a -i5xv6s6x075wvszufxp8sc0ilzclpnae8urx 1be7oz1kqbdi9r09ohag4640ax5s6e94mluhe t eqfknjp5rg64t4h2n2clj 4czxacchb0hs48b6m5k2w18 12 \
-2ohsce39yps0bt9efq840p 138zbl34br4g122snje0q0b 1b 3p8rfk7tm33yd254harakajqe7xd48scox21o34onweo amv3ea3acoxjp5rfo6mzhzphi603qqm2894vt4pxm2kv 1k \
-1zza0m026uuppfsfoxs 4ork68c1tsaoo1pmnez 13 -74kdy9sauoauw1epjkg0g0l7v7j46wkb 9m8rd487xwtsdce15xsexy5cfso5ayjdt 1c \
1k7n3dyuh68ckqa08s8zyia1n94qx161pwc1l3gyuixlbd591f9rb40 2ltgzyhboeh6en476k8qls5qt287x19s7331wartltk91t88sxyk8gd 1l ucxs9srf218x8a3r9ngxn96qu532igw @6,1 \
23 -80j4ealuk4ounwmxoxpz2f5f2j3nnulmo 0 1d -fi8bqqanfg0ww0y95edjr8pgxnlonh7knqb96zrf2s3lhxtcc2yle7ss4h7e1pb8mxo \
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
bk4xqc46c3bc86eunwpbjxfxn82q6rnu20eiix1qbl0a10zys17c97lukxq3pyfdxuahopkymkiprilvszldlxflqk6qqn3nqtt5mibu3g65q6csksvobsl49oh483b4 97 b4 0 1 -xmtpx @35,1 \
-1fknqt @2x,1 -1cbqhf @31,1 54d0j @6,1 kx m8 0 1 -cq2p5l @3f,1 -6veu1 tro8w c78nx @c,1 297xnp @g,1 2cjd 3fgg 2cjd 0 0 1 c5i9 dpts c5i9 0 jcqb 1uz9k \
-3imran @e,1 -aj21wz @m,1 -epnqpf5svnl k6l5ekx3rr5 dtdsun9nif4 0 27d2q610qmh4w117v 2bg3uyiqeabpqt668 6m386i327vfeo33nl bl8jaslnzfmkq1uv4 \
6wzjeonlqdndpi26r 4mw7px1gsknfhmccg 2v5a3vjv7pbw0pdyd 8tgawo42yhwjk44vg 532yj9 @1y,1 @8a,4 @4,2 fv 0 2p 5k 5v 0 97 b4 1 2 2c 2 3jil03 @7h,2 @7e,2 3 1 \
@7z,2 gldqb 0 2 21ig5v @8k,2 2t @9,1 6 8fevp 0 @8q,4 22i8t @98,2 rcobx @l,2 3ae5p @u,2 1sx63 1njchs 1 gy0ql @6,2 xw1h5 @c,1 b 2amcip 0 1 2amdph 0 2 1 \
@3,3 @8q,a 7 1 @7b,2 @9,3 2 @7b,5 7 0 1 n 0 1 3pqnfd 0 1 ctmtfo 0 1 t 0 1 a 0 1 5 @o,5 @u,3 @3,3 @1f,8 @3,f r @a5,5 @3,5 @ah,2 3 @c,2 5 0 1 b 0 1 i @c,2 \
2mpqlb @c,2 dwnq89 0 1 17 0 1 f 0 1 4 @f,2 @be,3 3 @a5,6 @bk,3 @6,3 @1i,9 @3,g d 1 gjdgxm 1 1 89oqgt 1 4 0 1 gjdgnn @9,2 4i @9,2 b @6,2 2 @6,2 @u,7 @r,3 \
@16,a f7oitt @5w,1 -jyha9 @81,1 -1xkolx @4,1 bf1gp @4,1 394nn 0 m4zb @6x,1 -ebgi9 @8,1 m 9 -n6w7b bo78wc i -1gdl4k8d 3lowiv9c r 38vdaik1ait 4iviupe5780 \
10 -bvikjzj7yd 5d1d0e3fhw5c j l3oi25i62w05 239u8iy9my9c s 3gziasoozzdmafkv ai4sqxgon2fs1w0 11 -ex0llgnyw24gz33b 341f6n8xyu20b85c t \
1k9mmhitur9qqq8upw1izqp 22v5znrace2vy1e9cpu62vc 12 1j2g8yw7noh9h22wlizoqxv 5jn3z3crl1jp6rq0xwwg7nk 1k -hnghos8gj39b37qgw0 1v2bezxiq8je0a8pbav 13 \
16e9k9pnjpw9hakaknzvvsuj0sa7u4kvodcf 6mcuve6c5oi8vaihsfr5o6f9srccx6etdthk 1l 4jnuo7m4936rkknc4j2jskxjjp3c7okagw0 tslux9sipka3wtb81yw7iswq3f1m5auo86p 23 \
-ansucx4vfvlvqxg9856mabbzmxzpt6hurk0 0 1d -iz2bcrd88e2a4qrxgg1ffmnrqko99o5oz37jkwcdxfegvhts 8bkijaodbljtt24qbx9jenso642v7i1xn0kfu4flet54zpkz 1m \
74nf2m4ptofbai5nwetmywil2igt2xi39jztg0qylire7aqo 0 24 fapfzqcda20onyn99a962rcmvy2ervlzc6txt1om7fvxiio 83h1hsvhtrs1ratwfhrrn0rw9u8mkx4su6e1sc3hww8w3lz 1n \
2a51ixqsohs4ksux4rso2fpzxgu2v1pzcexn954iywndf79dmmw 69oiaqoed5lh8ximqwhhq5ul7acp7yk6pigdh9zwovk4hrv7orn 1w \
-p0e4yss4cmzqvh2tji31z0yeqb4g5xoqcmshu7e7ojf64ksi56mv xs62lvrhew5qy4mekz29iziu99sfww8s5hg8n3vi622g7s67fgxy 25 \
-1zyniafdob8261wfblsi9a0slefrwr4y2itcaejyi9noqbkx695 1vkc57riytsbhw98t5y4j1z1oijkvtshkaywha7r0c44wfkceuxvw 1x \
-pnwf523q8vdg3df5g3dutdgvn4phm9os0l2t3h31kslshspl0xgk1trkkoz tbt9fp9kb83lxugrouu18aw0x7tq12psmwx7nqawdf5gdsvkt0759gsaemr 26 \
f3fnr79k4jy1dh1yb6rl2ekyeqs3gkbji4mwpjs3ssdj8yzbtncowef6sg e2sg1rytwqxeun9hm0eezny3bmh5algp9k4f72jmqlo7v3s485usg2ap5l 27 \
-1ajtczpt7pzvcan7s4f4yo6rnajyj5si9k139juldbjnjyxfj9lags6bkg9d2nh848x 299kd6uktlwjbt3vjwchcl6seyayqzyuqrsoq80cc7ehfqqydpxzrtdctzk90p7xcw7 8r5fo9 @88,1 \
6rvvq6oml3 3kowo9eabxfk @15,1 ao81b34ud39pbdytzpc @11,1 3nnyf8sjybbl0kx23rkp3kdggt2xjyy66f40 @x,1 ubnlvc4l8wf2cdyrm8r9nyo4ruxfk4ycnvhupctqfrwf2fzls \
1eo93wtn84c8mf6xlvgleaha9dwonvcd6886cynt9933obo9b57ex yel1fgdagj8gceq5o2773kyjqfji9i6wyp45eruacqbg4vttrao3k \
168dc5bwhq8s8jxsgu178yzu9yvffvse3sod9l7mw7t0nlbccohkdc6w3gr yaiv8c3sqpg9w22khiuz6lcih3w9gfmo16s1524ry4yphw47jhrcgt8pnobgg @f,1 \
66tkjxpn5z6h7urfjmb91y6vwc1bc7xv4clb9rbflb4wvwir238uxup8qle4jcwh2oxerk0 16sm9c2s9gbkqnad0e0ql0hoe01r9yt5xytp64s3vmfb70i43iukst5l0tkoeowm4ejczu5gr4wz \
2kf78w5dw4p8c5c10kvsdn6hegvfrte6ucnco9gm7kh1yhq5zuwdelt7kbgjkv5pherua98m92rz2uww @be,4 -doo735 @2j,1 -1 0 xv113 0 4wfdpf 0 5v 5k 0 1 -br28un @c,1 4mwuf \
@9b,1 tkt7r @35,1 5md4il @14,1 @bk,2 6zkp 0 11sw39 @6,1 ycp uv4 @by,2 1lm8dx @e,1 -efror9 @k,1 -5j3qfv @a,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 \
5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 98tti4pddg0hmhs9t @4,1 2xq8qshidcmjnqsxx @7,1 qtsu6x @g,1 5v 5k 97 b4 @bq,4 1 2 \
@a,4 2v 5k 2y 2 946yqj @az,2 @bq,6 1b81 @1b,1 2 9dyu0l @c2,4 6 jy1xj @i,4 4 brsv1 @6,2 stkod 0 1 3kv3f @i,2 jzj05 @9,2 z7bnn 0 1 hlnpr @9,1 7 4oo7 @c8,1 \
4 2cpg8t @c,2 2cq7sl 0 @kg,c 5 @9w,c 2 0 1 9 @f,2 t 0 1 6e @c,2 89oq8b 0 1 q 0 1 h @f,2 9 0 @ld,4 @cn,4 @ld,6 @19,6 @9w,p @3,9 j 1 gjdgxv @c,7 @eb,6 5 0 \
@23,4 i 0 1 1w 0 1 ahnr8q 0 1 61ppht 0 1 22 0 1 p 0 1 d 0 1 8 0 1 6 0 @bb,4 @cn,6 @et,6 @ew,q @3,i @5i,5 @eh,3 0 1 2e4c3a 0 1 5vkect @2x,5 7 @i,2 2 @fq,5 \
@qd,8 @3,l io3drh @7k,1 -g6rvb @7p,1 63jb 0 12gyv evu4g 6po4t @7y,1 17df 4ng5w -dvnrz @c,1 q 9 uhoj 161lo0k i -b8f0yysv pyblhocg r exb1ct0ghrj \
lq98eiqh934 10 -3ca3zmg9y9 yrlz1mrysxs 19 afblmc3s0mtpbu3fxlnk7zflym03n etcg2axw98bsxxruusct704ooekfs3k j 67s7945ipp2sp 13bd54ct2ecf4 s 3i1a0l2bg5ujdmew9 \
iac57n2o2i469w3k 11 -2ei37oe4c03qvhcih 10koafa5c508cjs74 1a -31h5mu9fwcnzwy1js555kvaoz20zzjmapmd mfxxykaijy2sgjw3bsbravw52dl2rbf3cow t \
5bqqdeuq4b6s0gmtbmcswrez 7dsa2p3pedga9jwmid1t1s9s 12 x4kdux9eg0clj46hs4i1ab 2nokwnfqf95v1zys9hnouvs 1b 2zblt4zn35bkm0fa991at98n6rppwcz44senyahr7x \
2txks8hk5e4cid8evn2r5tbayj9t1ybbusiyu3bfhgw 1k -1cko3g14pc95996iieww 4ykex171rpwv3bsh9jkv 13 1vrxvhjys63e7pteulavtbddzx7agayb0z6mk \
7zaed7wh22z0txrxvyiuo3f03on7aybx6nfu9 1c 1mwnm0oz2re5nvfgej3g3wiitjg3ct9az23tbzq9ywg3sfiyzwacrgg 64cxdjfdsoq7839sp44jod7o9bmp5bodw29cyh7c7twl8fy9i1vfvlu9 \
1l 67vj2vqf57rwxat0y0mt7r9vbqp6t4bnlekg 151hhbexakzuz4tpeun9ivcffydlm4wk63cjr 23 -2ure0024hhwyztc9h9yrb4cdzqstmemy369ds @9,1 1d \
-624qm42kbqq057uv7e50r4a1fck0kb91cdt76fb4p33x3b36h7v1innb8uv7i2jowsz5 3cjd4vzjf94temc0pojrhrmd77arjdo0pha4ki1f8lcpzwww9nm6ipy91nz3wehrjxfw 1m \
p84zmncb0aog7cvrezaajqop96pq76igaxqfgx1g6esiy49y 13ac9esnjfan4n4bfc0hvc7ikeu56nywmqu1rhsqf6bok600z 24 1lkswi135l2wvegxhaoof5449zutjgd9kls0853x5vjwvkvkw 0 \
1n lnwqs15yoto1cl6wjsx0l2c2bu4tx2f8lyjts8gz8m2376swq785g2ohedpq8yalkzr26zq0ugvgscb3pag3jnlb2hmt6uiynh4hs \
1oicf1du90t9f1xqugmx1ojn2f88f01o3s8jthgl25vpykpfiemy737uu0ym4w07sux29p5i1o3ffurv2qt03rsyy004pzuipkrab1 1w \
-17vg7ogtxrm4n0li7hewyr8wn3ye5l6v5d0ma7gxziwqxe1prmbintb3it4jqjwkslwe6ya5y1kdxuydgqojt9eo36ge5yjiq08qgw 0 25 \
-dnj5nciswll5eh2m79uvm05l270e8pavl56j98xf4ilh3vwlp08cj42w7vws07y7oa70fbmq408yn0j7dyeelvnbbz6hafvo9a8 0 1x \
-t0us6d28zwjls1x8dclpnyrvkvzlywfui0cajl1qs8aeq3llrdc9nm6fel9aeqvwn594hg2osqh0kkziu9fw5f90ngvogj6mngtgdcdbp9yb5 \
xam7huyvzfpmp91pk0u7s3rizh5pka980ns46m6558egyu85354hx09p4chyhnw70ncpoc1d7zgo97sz89u5xdecrid3339aux5aldfhd1p4r 26 \
z6oa83nvqbnbn80hzdz08k21fhhteijrl1awyzoz2ygtesvg9h8enir06vht2dx1w04h92996udjh58rxx73dghs41yuj7b77fn57ikt66kq4 0 27 \
-qj86el618n8qv351urghktg4f06b860fxfes8ctvqbxewf660woz2plipom00hlx31lagcrplxbx2rys43o6fdxla63tz1gm018efsbjtx6g720suopg \
19qy163bx884blnrzyr5ve3ri43atqpmlg4ucy92climv8jkjucm5upnejym5lq73i5d6m3l7l31a4o2he0f8aa5b5hrjtzw7mlwt8b3x8gx8gw8z94wb aief05 @2d,1 8uggga2xu87 \
12moextb2o5j4 @18,1 rvergt4sauzatj1oyvi8 @y,1 ymhn7puhaovwquc9sqqceenzwbeq0pm05y1a8 @u,1 2a8ggwu6vqlqgcte96kb1rb8dd15d55fv0wtysxsgv5bik83k0 @q,1 \
10ax1rvrlwbc0vuc3dlwxyzk9pymdv6zwtd05gfcgtfinw3p6ox8vr89i5pgppzlm0kduk6riyua5bv24jme73v8xhotbxmnx25awhs @j,1 \
36xie458ajeyc8aqnyfj6muopi901pgpdjq4pz6c2osko88x31x2f45s1dkpmv37tyfbyt4glbb2tmqkslkcwf6ficbxh6athctmhk1kp47b4rdvk @f,1 \
3ih9iyu32lruxzu1c3fzm229vte4hkd5nc2wy6ttx10bb76zo67owlk4z2miox9s9e4u5dy8uvc7sos2yag19hp1zcl2po6hhtwp11cv47fo4ahobhilqbsw0 \
27o7h1rbak4nbttctzq0pqzgqiqdk5mbhtze0cxkurfs2w52vkq9syd0zazp6sc7snk0qesz9h4m5cb65bxcyvvfortkfdbtg30cakifjormpzs9i32z01fdonzj \
4tscxnrnlohgzlyzabq8xuczi30sxt0gjnyh7ejrwbat2a9ylji2tmvg2458yu72fqn4cc7s774dsjn3ysxzdjsu8b812kl5udikij4fim3wt0horbf2gf1fw81ngge8 @dw,6 -4mwuf @dk,1 3m5vb \
@39,1 und3h @dw,7 1 0 43n35 ntc74 aljot3 @6,1 @dw,4 16auox @6,1 @dw,4 2ql011 @1g,1 @dw,4 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n \
lq582vucn7uqikg 1mj5w3yxdstvt04x 30mq4ef7r839oku8 pqs6jyiotl3u83d hdps2b2oikol7nk 9k3gry4x423jqh5 @7,1 1awdz5 tro8w @dm,4 fv @pq,3 1 2 @8,2 @c,2 2v 0 1m \
2 8p6li1 @dk,4 4 n50x @ij,1 2 9as2e3 @dn,4 6 bwjev @dt,5 3i59h @l,2 1atie7 @9,2 3fsn 7fx28 1 hka01 @6,2 wlfx ntc74 1 mmw9j @6,1 7 15gt1 0 4 2cs5pt 0 1 \
l6xc9 @ew,1 @dt,e @pj,2 4 0 1 ig 0 1 gjdget @ae,5 @9z,b 18 1 gjdgxn @c2,a 4 0 1 g 0 1 6z9fug 0 1 9k411d 0 1 o 0 @qp,4 @be,6 @8w,e p @26,3 @l,3 6 0 1 11 0 \
1 gjdgvs 0 @ct,4 4 @13,g 928d9b @48,1 -geb25 @6n,1 -2jcfb @3x,1 1cnpfr 0 4la9r @8,1 upv 2z60w -13gwv @a,1 q 9 @c,1 14yhsgu i -2rbibgtf 47p383og r \
10rizj3xo27 29a93bmivb4 10 cr9t30i9mt 4pccxx7xb85c 19 oqs82ut9v1mje472st39ihok7pny5 i1gfyutu6rjjjqe1pqfwak34kiq5wqo j gi40fuxqvpza9 1yajxucf2yo4w s \
3pvjvzb5h7teau23 itzcjn0g4wuchj4 11 -ceyvk1muvbafer55 6jeruthnlpejc34w 1a -z39sncrk84pijlhjyyphsq8u2vknx5187lh 2sbc27d1x2wt5aardcrqqsolo26gsd1m5lds t \
975s46gco22kmouq2yf6pur u39qkrej9lnmn3vojene8ps 12 wouti500sgt7xdj5w2ckz39 46gcovt0oc0a57jeep18z7kw 1b 7ibh5971qz0ibzyr78tqrj3g8bm16a39guulb4xsnr \
4094n59vpw9cef23yr2w1jf9slbpt9zcjyqlkulq354 1k -s7rvavrkiqnobxnxq0w 2t2yg7hvy7jhdeb3dtwt 13 hvg3y4kk4m5819bx4m3swwljclijkie5sib \
1fr1j3xjv1dto3lrkh2hoe6d8ottxr4uwq3l 1c ukd05e4mndo8kprzhhe6oqh0r96t2a2gvw6xq6y1spzzgdbnwt5wg d8c3upgl2ahujrxksuvinax97c8bh5kmpslakj5knli4bw0yjvidd7 1l \
42k66webgvkdf0ri2ehu8i9v9bf9q6rpj40 h90idb6mcglw1796totw4q4ew9xz91mawp7 23 -7zx1sf8cgj4i8iqcuczu23uvjzaiw1228zk 0 1d \
-4m88c0u6zwtdx6iux20tk75k2zrez0yhpdol0u36h946sbtigd9qe3a7fs05ygks8yr 2x7ai4ifx2qnnrebf3gye6lbu2cy6xkxtfcbmfeybwk9yfsxhqk9pfdwfldc0i5fg6m 1m \
9d9gx878a2e34qfxjyevq4rmayvq5b6szah90zlwk9fix30 dprdz05f8lj3uwvkir4yxv1q7zebpxun37s7ek1hlt9x8jv 24 heahjs20hpuuulpradzw2945bae0ldi2p3jx58qbjnhawyo 0 1n \
11hbcjeet6nx1twsyiyc0xp9gxz5yd930g2gbclt45x2um9c747j8bpfm8cthirlod3eg6pprvsx5wtd3507lsy8ov5zic5ds6bk0 \
2e6v3bp3oaxjyajcwydb59ibfcexgtujlco5t7b9rnyi0cg7gw5ycyszakh05f79t875ykje13l60qcjaqp0lhftoak8375ya127j 1w \
-1vap1omszs3ufvueumyyjsvx06jsbsxf65bihary4kfy0cccvxnqtazrcnu11e973abpg01jpeerod1n6gb9uqlg5zgcxsq3dxr0g 0 25 \
-2bhh51jv0ch9xh87q64s2yjl9c0bjze9bsi7faubb217fckhlg49cetxt42mwd1jnuuam7a8c3x7yykdu0vfgzqcq868fzbf28 \
7u2tr8tse31tarxwg7r70v4b7o9l5zi57p3su4apf9ojo1h1jacxwm9r54tguu45xh0ji8b3df0jpayhc8tibej27i7a3x9ntju5 1x \
-5v0tn0volawmksb6qi4s51acptp5nycat50ug0ilwircaq2un7y3xvkn81awugwovyfnogrn1b7gjzwr5gpw1im44d563g0vpsfy1nyroqk5s \
7890phvt9tpm71on0fnj09nqab73vhje5acmcqp5d398p37nsas165mnboq6h32nkewkbtiynyria23gh60qmhfgjh6y14eq7zrkma6bdda9b 26 \
6xs9r7j1zxfseab5pth8s39pb17nhoafqxfw7mtguf4gmgomt8sw82icc5953yb3a6qp70y1ooghp2xoimejksrinep9sx2ywclcp5mnsn120 0 27 \
-b5o87prls4ujhmy2a3tq5p1qmrwzbuln3v2sjj4eq6zzv63foys0tz09dht5bknwx2ilw11axcl0ujjzjy04mug6ui84xflpvz6fv9ovnbkaroorv1w \
lj8f6xzxvei5rg8heer07x1k5h6nvrblbxtwl89p5lzvn5kyf0d7lptle8xj98dwdbj4cffrka4idbx5vhv3sftugphstqmo9028ikw55wy1zexwltj 43g6g3 @29,1 6bqzt0ebfcz \
11mqvjdreht6o @18,1 9ysw5vxe1jyxp1mviebk @17,1 e41ailsaykx9sa30uoyen7sauvf8xptzx5a8 @u,1 tmklpa0d307gy1bbf38hp2syd7rneabjjkddvlhj40oofo5c @q,1 \
1rdaiuycfr49w9c380f72ekgxbdw78f3tn17rdh86hmho7ddot4de41sqxkr1zuw78t3umccm3lbz4qfboy0rdp7wp22648tvqz30g @j,1 \
i6u3q483fwu27wp28j8oszbl2zl7x8m3u55pc4qdn40hzm8p9jrjg9exasg347m8eyku5showmxn39t35dumepahdlyu4lt36n5i37z7bafqyzgg @f,1 \
1psf3gmuz8li9q4j2zk6msghami6hzu14lb67k89rar4uhpr6c12hqexqismwng9tk6gx6turlqi0uemxw7epsxccfkcho899vwhe762247xkw7ae9q7qw7k \
1zxfuopj0nf8ir73v5mpsxn59sjtx1iaeprljvcj5o8ggd3k1pi5xp24cnrars3xmu39fyzy3zqmliu7tfv13t6i3giv2g1bh4wfhq2217s1zsxhamso3yt7rsj \
4jlv3tiwzdytb3xrtl11zjpocslkmt27rb1qsn67lnjw98p21da2mdvcp0x99pa0qxznqwso9h97i7po1c7y2oldqyfu53clwvhinvvfgxqmfhvua5po2ht8nh4u58g fv @9w,3 -8q25lt @2z,1 \
-3p00j @ze,1 -3sx7d ilsnk 21dqwz @6,1 @zu,4 -7qycyl @7r,2 0 -85kcr @77,1 1boyln @8c,1 6zkp @zc,3 @9w,2 @9u,2 @9y,2 @9w,e 4f5u5gqv1ipisbd 2prniczakwhcbbk \
@9w,4 @9m,4 @ns,4 1b 2s @a6,4 2p 5k 2j 2 2ybg3x @9w,5 3099n @bw,1 2 1re2p 2z60w 1 3txib @zf,2 12b1x 0 @f,4 chnr @9k,2 pcbfj @9q,2 2u2z5 @r,2 7tl8h 0 1 \
1vkzb @2r,1 1 5en5 2z60w b jrz97 @2j,1 1 13ju8p @f,1 2 3txfj @l,1 @zf,c 8 @hd,7 @xi,b j @c,2 gjdgqb @c,2 3z 0 1 d @9,2 b @18z,5 @nm,d @ip,p o 1 gjdgxr \
@b8,a @bb,6 7 0 1 5 5ighn9 1 18 @o,2 55fc4 0 1 ge81gg 0 1 1g 0 1 j 0 @11u,4 2 @l,2 4 @19,3 @6,2 2 @6,2 @n4,z 9 @cb,6 5 0 1 v 0 1 gjdgvf 0 1 m @2i,5 @ce,6 \
@1o,k 4z07hb @6e,1 -11ka09 0 -15kfvz 0 le4oz 0 bf9d9 @6j,1 4skrj 0 -2najz @ae,1 m 9 @c,1 c54bze i -3n0dtlqx 7htsaaf4 r 18ep3mm1pcb 20ai29gpyww 10 \
-2ne78l078l 5kt66aag4zcw j 92ghkqh74krt 65enwhrf0tc s 6xq30kcshtfs6p 3yd63yttbqv0g 11 -7pssql8cl2yb1ud azgkz0qtgmm58g t 1iwdl5ovn2s3fgtgmevz3 \
2bjeqkifgdpg1ojvwioow 12 6qrwcpdqdbn50j0fx46f3 t08m84ed6rc2l0wkshkn4 1k -4buxsifl5i138bhc e14nkanw0ooplw2n 13 35g2ad73k7ixhqj4d3bho12tnpzfkws62 \
j6hxrbqgsmpxk84qc9g91sepsdysfeaux 1l 3n3svgkwhn2xj34eevt5cyxy7zaomww phtxoowis36822m0o9wkg43616hnxvb 23 -a91if33uom34b45caadapoio5ealzhfk \
rmbfhqz8cffqq8tuqaqa5gffja14xowx 1d -3tknzvij8qbvwnz5whse8ttkebn3j6b7lz3huptcyo0 1o5c2aoegqm21fvyp6lpqnq9x3af7aey096b5w4lxod 1m \
1e1rw1b7toffl5i2pd8fg7rxpffdpwek6bq6v4vn0jc 0 24 34re10nq4fo46ot9iksmlry674o4sgv5oz43k7hf5kw 0 1n 81f1vzx26atttvxsy4kwuvdjajyaqhjvhd40vtauoo6wcs \
npau2ohxnstdccdu8xu962yvav3mls6vpwsp85siaq1xez 1w -d2h4fjvwlk88lwq1pf1by1r0m4lb3muix2dpz8oatuuiwe5 hrz4k0dg8um109adopdovk85h5bpyc55sflix4cdq1jg289 25 \
-wi20b4ygwcdfogrwd5nwbqe0rrvkse8bd4brwor3fdc1td",
  "zjy940qwhp820ikrderdr4gayanfwoabkv71u8org32w4gi 1x -1zl7mszpv2lizi55z20wu5srcpw3ich8kiaqzoai5rqsu93sjkybf97m \
28v4gxm381qhrre3fw1u97vbr7gj9nf7liakamt4jhq83huxbn4n96t1 26 2fxhus5x7r9w3f75isbi2d8qneqz5o5c0mdfws0w4x9g62pppyqbhipg 0 27 \
-3olj1cyupkl2dzujp84uhtqjcanvk0udztlpcimpe5kpbsvlpztb6yq9v7wmvm3 6f0czoptg06tp75ip0btuqpmh2sawivgfbgx5sgss26c9n49sdk04le60uih9w7 62k5zp @29,1 9yoh4edgf \
@1m,1 @15,1 2tpo7ixkbgmqdsutc @y,1 3x1j3co1rtllj8ooirfg1dl54g5dwedj4 @x,1 7aay4foxq87qzbc4lbq8zimnjy4w58akpiz9crxu8utc @n,1 \
dtdcb26725hx1vyuibnkn3nl7u4u9obisobr9x09savnq5fk @j,1 2i1hnkljo0nchi381623v2c31ud8kygyvdy5jxetivnd3weppnpdrwqt4w @f,1 \
h2dcuajpkbq2rj49vy26abec1bvdaj6ivj3nhv5sro31zq319bzb1bm8vg7v64vz400 6s4fbzcnd0z09s4v0lpwoi1jkblm3vpl62jv7sgb4ancbzbmsqxyg4e047l1znzl4co2m6t \
emj55o8k4dsiozyfg6xxmzvyb3clu6rjz2ku1i4l9tfzeipnyivhidja49zkry2yh7ctvrxxxc0 @m7,4 -dmhhdz @2n,1 2hza9 @9k,1 1674jv @4,1 5h366j @m7,5 -2wcsi9 @9o,1 2kbfjr \
@a,1 3t3ml3 0 byw1et 0 @m7,4 95kex @ax,1 @m7,4 xomhd @cn,1 -cxps3 evu4g -awwbkh @k,1 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj \
5klps6wmlq0eh8irk e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 8q53srh4vrx21u3xp @4,1 2wtc3xf2nakudswof @7,1 6wz9zr @10,1 @103,8 2v @1bt,5 1h 2s 3c 2 ndwof @be,2 \
@103,4 @bq,2 3 @bb,2 9j0s6l @6,2 @1bt,3 fohn7 0 @ce,4 cmi29 @cb,2 gfwuv @f,2 8neld @6,2 4qc97 @1c2,2 jfug1 @9,2 7rxvl @1kj,2 4ypl evu4g 4 2dln6x @f,2 \
16su1h @ch,2 @11c,2 @ch,c 4 @f,2 @9,5 @1u,4 1 1 @19,2 3 @dh,2 l @c,2 bbyvc3 @c,2 2lpaq7 @6,2 7 @1e2,2 j @l,3 @1dn,2 7 @r,5 1 @r,2 @10,4 @fh,3 @1o,6 @1l,6 \
@3,11 9 1 gjdgxy 5 @f,a 89oqgz 1 3 @f,1 @b2,4 5 @9,2 l @9,2 23 0 1 gjdf23 0 1 1nj 0 1 15 @f,2 e 0 1 f @i,2 @yc,4 @bz,5 2 @16,5 @1db,4 @9,2 @1r,a @i,2 \
@3c,15 @3,3 3 @1pp,4 5ighn8 1 d @6,2 2r88rl @1qd,2 a5 @6,2 b @1q7,2 3 @f,2 5 @l,5 @1qj,4 @13,6 @1qp,7 @3,o k1px0n @6k,1 -22o5nd 0 1y15ht 0 1d94sj 0 7cu1t \
@71,1 2ax0r 0 -1gu19 @7k,1 q 9 @c,1 18un4f4 i -stfyn5f 1qak44zk r 6oavtum77wmn aavm61ss3j7k 10 -b154mh55wr 55ft30we1rls 19 eqdlkitrgck8g7grsv9nqvmklt9 \
2i9zgddi94rpuq4brub702r6z6pz4 j 3xackcgk90srn wkmjhphx4c9a s un6hd9is878vgctj5 5dxihafjoc66494hs 11 -1unbw3y3xj09do651 2oyr8n7ru63324k8w 1a \
-lm60x6bsvgcxixddfg8mv9klybl3sgyt9 1b7elun9zbtfzla167yvdxwjgrap01ugrk t t6e5is5r6zunnakm6mlv2v 5z868tf1ubrhym6p9lnel1c 12 1ri1cct9xqjzcwkuf9j8liv \
9ypmep132jltxoz64030b28 1b 66s0pgobhqnx7rcvki3humfpq5wxrj62dnh40e9 ltuc3g0fsovbos8rowo4mx52ofpl9v9um6ibql4 1k -15boi7amabbio2clk94 2idhlsb93ry6v1qkpkl 13 \
2ddezc102ewtvfngflea7kgy7l4pcwkdher 7itfgljk9jv765hwljk8gyulz55ft9ntibj 1c 2uu4de2vk8y361x4m92d8q2rg3lqw51dvu516vxb7dnejoi1sj00 \
end9liaaqplghgrqp9j7b46ksenkt2ikymcnwqnp2u91xhyb5ua7 1l 2d0yeiw1j6n0fm3cg5rojvzqc6wz3n3ixa8 1gnq086sxuv2e72hc6sxnary9u022ovmqk8p 23 \
-sdhh8duyp2iph4gv2jqo9xp59eibt1hpfk0 0 1d -2j8evkmaouzdew3n4rovoiy9damiyiyubkdgxw0p1q0j3w40c6odg9pzspvnslyki0 \
33y6b4bo0zn03zq5pw26kxcgkktt4b7kz4y8rn3jbtbi1ke2d830opmdlehesurqrb 1m 86dz2hn4h3zhkr02dtsekp5a7yrwzqvvftr430v7kpz5uvgg \
1lhllpihq7qzkkutfiv608jkrcjzlpheskcwsr6i0mv2mjspz 24 v9ikzi71xik9k6hlpvv9aejrnp2cu8yk5f38xiqx45b80lc0 0 1n \
3gr8iphid0uebaskw0ogcicmte97xhoz09w5w2twb3ir9qmnjbcoictcmaijc57z1lexpyr1kjx5aazuoo3giu1ei17buosg00 \
9h8zy2w5v9sv731ug4xsrn9fc665pjs5rhsxu8a4imfcsaa6bn62wiq4sb3wi5sslgz3og3x4sgnloqdgagjan2bu0zzjujxrj 1w \
-6swk5yxilymlvpi3plwzyqtfa69c8im386ggn5hhy1auqfzvyj83i2m7p5p6m2ormonxjn20ee1u2waoz56w5z5ebjx1y2lgcg 0 25 \
-ise8x9tbheis5x5mfwglw7ckoijvx79ch1dwrb56ax0xenouyx16n55c5awj2ux8jfmkw6470xwfxar1cal2rqq3mo7gzr4 0 1x \
-ip5brcetpaars2qmdgbvp2wogkby4ijkm4393y5028no5ellw1x9qbol3kyww27u1iz2wtbui9uek0zneu3g6j1mt4fs3mi0n8yyvwm7sw \
lr60ndeclooifynhty67662ptx8h4skvdx8q8rrf13zjr7f06edr5mcn08bepm4fxcis8c7ilqlsqvpbydy08748zj9gafl7nr6hr7byi1 26 \
lfxi8y0k1cb4wrtcoyzxmcsz60hy6mvww9f1grgpdyahe4ufca04dfairtnh2upjw6g7602owtrwvyp8nj52v9z3tumvz78e6006qq17uo 0 27 \
-xlcgbg3ax7lbusg11v85x057myw09iotl28ifl4havkr38r9bx7kaw0nkqwt5ed3zh2e57jbjjcx1docrdi3gnvy50f4uku3ihwz8uhpvw537qhvk \
1nlem75yjdiyzxf5x69awwa5on8i3poldgm9dubcbeku11wcghhcu0omhv4fsabzs4tqy06m8w2vl881h1n4xhbx9coeg5r8pg0f5xqyd20g4fzuy3 a3alp 7fx28 ngagwwravxb 157igo774e4u8 \
@18,1 ks6umpcv8sagxqrc54w @11,1 8rfijebhwqflhiu83b7lcmit9z641bm3cr9c @u,1 umia7afw9e1fsehe8d6zzzae8jqujxjdv7p8hl5y1ekjw5jwg @q,1 \
4r74qfdafk1zprirz58p1g69lxgo00y22me7ngnamtivz8m9o2a7is93fh2qljv4gw6neizgc4i1toah4l0oqq462bdfnvnlr7k @j,1 \
702at30k4w1edgz5m2rd0cs778x7h9zr2noraubr3srjchi6lwynr5vejbnhyfoesc9wc9r4gaybx66etto2yhfw87t4jvjbuu56jk1kxgioe8 @f,1 \
4la4xkogi2uljhhtvkkgx7ihqrzw035b5lj0nlshgu71u0nhv3pf2dsmb57kvsyv8ywmxnmraf9femgnhl4v0pcz14seovakdpwjgcngbpmdraxhiyuqkg \
ddi62nbv3o0jggbkkpznqjcmyegki1rzjmk9thm93n9d8h7am1ewudlc3pr0hibixl0nr4tp14a0sjrs82drhpa34cgv6mvplfdc53qrholb8kyk2zu0p7cv \
u6nhrwueg2w3u7dxgk8uau25sn5okb9g649ylw0p1gt31lo9g65gjajcdyqwwtxd2tzzycj4nt2k83vopj5ftm69oezhqrpju48z1m54u5eq238vwp3eyt3ewk5c @f2,6 -2kbfjr 0 styz @aa,1 \
gd79l @ar,1 @f2,6 -2hza9 @dk,1 c9h8n @a,1 52d8oh @1f5,5 awz8v @119,5 58uayl @6,1 @f2,4 -5jbzc5bx5 8df4ple3d 6a3jx622o 0 1rjh555malvisx5 1x8gxkmlk4xderk \
5amfffguvtmkerf 9m6cnv4zsomv1ts 1eehdrputpywu2l ym8gsbas2gopds 1izrb9ovcd1r0bx 3j2yaab8l7r1lua puok8t @1f5,5 @119,4 2v @8,3 @c,2 1h 2s 20 2 2fnim3 @1z3,5 \
14dz 4rgu8 2 4r8okz @1f2,5 7qw11 @119,5 1btdx @cq,2 6jmct @o,2 29ksx @ct,2 a9i1b @l,2 4yoqb @c,2 1ju4f @2i,1 7 2cmtd @9,1 4 2osih ilsnk 1 8lwux @60,1 \
@119,c 4 @ms,6 d 0 1 gjdgwd 0 @1cb,4 @1qd,9 @7q,b 13 @1py,f @1rv,6 4qa59i @c,2 72t6br @c,2 z 0 @ss,4 @sd,d @sa,m k @13f,6 @2i,4 3b2ozj 1 m @c,2 gjdgup 0 \
1 1d @f,3 @c,2 @l,3 3 @f,2 @ps,k hlt0p evu4g -256cv3 @5m,1 qkefl @50,1 1jrpaj @4,1 8xcgr 0 4pxrp 0 -5mi71 0 q 9 qkefl ly9l6w i -2be4gicr 3dyd9q9s r \
12u8fiddxi37 2ire1mtb4i68 10 9mwvt5txkr 51is39mm90cg 19 7i54rn42wct9gvg0r2cbenpokeub 1d3ekf830o7l3kw0gj88dycl1nwtfk j 4c04v5z18cj5n r5qd9pyusgzc s \
xa11r0lk7km9dcdd 6qjqzxlq5wilnla8 11 -11y3swq2aqgha3px 2p0p768ov5t1gmww 1a -1s4l689abhlyyv48bzul5n1vsq732n0vox 3n776ip84o17rkp9ndfmvkk56l4sjvrj7k t \
1b9b1mxmhy7l69a3lq4vrbf 18j1bh6adulprxfzheg0x7i8 12 5lrnwmmxpql246gs0ekznr 20v5fiaag49cq2d2fdthvfk 1b jkd06ywir2fwv283wbm13lkidrxkfdiynqytsgr \
2tcnk3v9naafhe5q2h0d3tb8gkxju5jucdv29rts 1k -63gcpfvcwbptfk350qo eyhwd5s579l1o3sdvjp 13 vhyuf6lb80ppd469u3fsl9of2h9ddgn6hzw \
39hhj0se9tlqdwqzztkqj6dmlu4utqkg9an5 1c 2xnuhu56zl4j5ojxz119xgd0jtwkq40ehkd8s1143w373qdqzwmqw 6cs61da7oka3rrm3z4hkd06vdoatkdmq2qn8bi9b9h2nksohnxwgh 1l \
4vfaux2948a9la0gbyzjp5cfhdr89apumtc @6,1 23 -2o3jok4bftxkqtu25rdpdga5wl0lo3m1bd34 0 1d \
-sqgxn4xrulccuhsutxewxuoc5fp16oj5wvrbe1d3tthl1wrw9bndt6o5dbx6myepn5 19p990ro62o9qsdieo8ec6vp3wkb7kl6xkn4p1t9ur6jc612gyxghrut7glbl1gfn97 1m \
q4k3ob4ywpru82tzfgjqr0jn7l13kzzbeosgheknwzk5b11c 4oz5i7j2s3ymez3d9bisq719b2i7rwl44xdp0p66c0gojwflb 24 1n0c8qmf3ppbew1hbrfsbfirk48m4jt0y1z8o6l74i0ez6m0w 0 \
1n 5h7u81lpebr77r9te0doa6ovgizs7n0eprhwh99avzzy8hb2oi6fu9ge75j4gyvaoqsmrioawt89ls73mwlvj29yyromzm8xz40 \
cep6gmdv38qtqqh27v96tw1km1s2e1aylb4gwseusvnaia628hvh94ya6yjklm1s7g6ulaxrq1nmqw6m2jyx6f34rr5aas990bz 1w \
-9mzup6m62zc4rhte88byz5pmg00c4zwut76vogcd5kx0a7lywqkyymchab4b1gyfl14eyusvapa8267cwzz7zug42hkffi5djb4 0 25 \
-w1jusbvrbc5y1d81idrdmanj224mpyni27ix4lywg54it28aejwonsbzl4m6cu44bcxlfnynsx5pei8t5ukygmke3hmcvo5c 0 1x \
-25tmfq00p9e3c5dabppnc9vx7n9q0rd47cds4zfav65ay1nvbst9n24tkgeh12l7jocpkzti4t7by12xy6akcc2v9a8y80yawm3pz4746w3 \
2o4rksbgn8aa2qtqn3x5m0t3rt7tj8df8s87zfvw1vhxlnroyxw2rcw6kqz2wyj7pwton2394rdl80qmu7d8jp1rupee9o3yemfqduyz6ms 26 \
m1297dd6lp0hm91u67nfuzj3r4inpdg7lce2bzqhv7jf6z9tre91p41e7oz150w39lyo4qhxwrk442ksuq5cmdfshq8xmt8zjaudw7drk0 \
o16w72v5t2kiopfnrzaei79xyaydt3ct721zuyz0gvheexx8qh0ou81n6qrq8msxh7f5rita6ueb06npjub4x9fyoclkf0zlnlxlgqqsnp 27 \
-wm20t3yxi7gjd0phvi5ps9aprgj8kndve5h40izlnqpxga0zyr1wwm4kull3tl46vugnjsjy4bxutumcvlv9kqyueevb9u31nc0wsoiyp1atlsk5c \
1rphnx9u83yxph9bb0l1ku2mv1gv9r6kqbgwvzy9qfy2a2gc6cm2ajjiu7thbj31kerok71l6y0oott9qxyv6u789ybs30ljfr205qe4rudfrt7ot7 2qs75d @7w,1 4vzpffh2nuf a31k6j98i0ow \
@18,1 1xbctgnceyd1w4hhm0ao @11,1 1g7hs5wdm9xdm8130xbcw1yxny54yzixcd98g @u,1 3bklk6fugier5d0gxyx2f2lz3zvdie1ul1ngt7qeustfdor8jk @q,1 \
7rk0i462opaxjxlbkm9pdho6dnpjvw4bjaycaz8ecjkg73zbievsszo5mbzaub2ahnf9mvol7af3178jc9mhzcc4p1zm4m5mnaps @g,1 \
5w42u92j18gq27ave003okdlj0mmchfbc8mqbsj3s7ijkunkzccn2c9j3f8shz0hty58gst5ajh7o80fdmeawk1eapo39c2twz86vdx29axty8 @f,1 \
52lbi10gohfzihhx9ml5h8n42ge7ii5gadgimfch726k701yle702bf4523bojdeglg1jjhjtiuh4ulkja6fuchxu886o1evnlk1teox30hljhdkt4pnnk \
5scgti4zr01rohxp0zrrrp52hzn8eu99uu5rtk7ww7ykbpywe3pr0vkw98zlqd0muwyrnsyf12x9f2lni0dd5vddmpr0enfqbwhatgk0iksgx5oecrrf3hzwp \
dg0v7i60w8wj8kybowai74q39n6e650czmnhgkett0sv8ixovv40xrt5j4j79e74vvurpo15uhzm7hh260r52rnyb4xcirmecjz5t8k4vin1py60gfu0pqfh1l3i8 @12f,4 -8onz89 @33,1 -epn27 \
@o,1 -ftq3 1uz9k 39t4j9 @37,1 @12f,4 -7n8gfd @c,1 -1gqkc9 @8,1 -9m1v3 @8v,1 9y5lir @4,1 @12f,4 @b2,2 @12f,4 @b2,e p1ho1vcaje88n fkt0cqonfib48 @b2,4 \
@12f,6 3 5 @12f,4 fv m8 1 2 2q 2 3fxl4l @21x,8 l7z27 0 2 arks2r 0 1 by9lh @f,1 6 10ll @1c2,2 @b5,3 h6dr @qs,2 1mpfb 0 1 1sff @2ah,2 8elrr @x,2 m5bl9 0 1 \
18ani9 @21x,2 289ulh 0 1 289rvj 0 2 by9k3 @q4,3 @21x,c @12i,h @200,3 78sovf @c,2 4nadyz @6,2 19 @6,2 8 @6,2 @1qp,3 @ms,4 @1l7,9 @1l,6 @1q7,s c @1q1,2 9 \
@f,9 @zx,6 @1q7,6 a 0 1 l 0 @1q7,4 pvvye pvw1h 1 1rq @1r1,2 1t @x,3 @9,2 d @9,2 @1q7,1q 3 3 @22i,2 feile @22u,2 7ua7v4 @1u,6 @23l,5 @230,e @3,3 9tohxz \
@72,1 -fi1eb @ic,1 -1v2isj @4,1 8w3sd @4,1 42xa5 @71,1 1408p @6,1 -6gsx9 @9x,1 m 9 @c,1 o3wp2w i -48psy8bl 7fvfao3k r 6g0s04b9xvjh b2pm5oo39dkw 10 \
-1owc44buf 18us550wrls j 1aanjuwgdurr1 2ljkb0ok1xww s in2s788l4hpwo9zn ruhaj0wy670ty4g 11 -bfjbkfl2bbqzp9 1f9h3u450q4qw8 t 6l7nnstn1e6l9km10jjxvv \
86g10oixfyzarqoxts114w 12 hs6ir7o9va3p1zbus5clj 2k0ibgnwy8oj463akk0bls 1k -1b2xm4rfxhiam7nd34 4ajqqqooin00c87o4j 13 vkdkmep9ub3cjkh04zij1zy6lwdwhtuz7kg \
92i6oyvasilulqm234sqmyr0z6ylylm0pw0x 1l xuuardqzblfuwn0ltq9us8iwik6nt22chz4 0 23 -11o4dsznv1db1w35nzpmb7xriypaa4nhktmo \
30u28bmfli7a78vcp1lkvnl0bqbjbj7c8mob 1d -7rkfnc844oa2lozcwxt8esl9qplvmqmrti3kkcb05ck9o0 2va9sygopxkf00k16m0frdgrtvhhnciiknc35q0lbrh5vb 1m \
328jlc1ye0wezghr7rho4ireu5vd4vxkhgrnxdbzdo9t5k 0 24 6wefdt08eyo8cdj5hqy5p6ht7idq9864dg6vsvsdn6wj80 0 1n l1fifw4rn24j1ro56yuu28bhvhivagpsak7miwcm9suyw3ok0 \
1lckza1bvkyqt4vmozvnfav5u8lgbwgfyvd2q9tmhae6fkysyn 1w -o46mut25obrudd8n1lfcxo2wvj0d9vydibmfjf0t22stoitaq9 \
vuznlkqljnaw6pklvxl0i1b8srx2m14vdf9ilgghlrvknnc38s 25 -3iio6rvr1ct0k5mkllrnd09uh7swcqtj5qhzhr62dyegnl7f9 0 1x \
-186ap6lk18r1x1vaet6d78br9rgdps5v625nyiesphntzsnp52kivwpg6wu 1g2tzrfdj3c3limav1ghcmk9itirjk33gsktmih3pnz9urx2oysldbgmoxj 26 \
1likuy0uk0z5z7j9q0tvinq4s4klboh04jv4vp5pz26vplzssnh11xix3k0 0 27 -mc27z6gn461nnx0zjoo8nlcyak0zs9nj0a85v1kby8v95xbn3dabspfj0wyz8wjze9 \
13zpz8pqns6hkyafyg4fzr0hzzkdha4vfn57zz4d441d33uqoqcbfuffj1aaak5ok7t 30hl4v @1x,1 1om6j8i7t7 4fhg29v8i5fk @15,1 tubxtaw76t8abe9ou8 @14,1 \
qmyhcgnci23syoz5jk6e3e2wisl1aefxh81s @x,1 gtmfu8d446jn3qg9osgepreqp00pk7pt5qrl0jriplefxmo @q,1 16pc30jy9z5m96x0ucpo3yrvj80cumm617yamse4iv7rqt8u94w @j,1 \
c3pqcoi1oku70uvxeyh404rsjht615g9ot47ffqclypm042e0xp37cegrs1z4 @f,1 31wp17o46z0gsk3rfczzm7r9yr0u7cao7c6ektu0l38y63zcvkl7wapfvrwh7zdo91udvr4 \
2zhfho79j2x6gyx2od7uq5lfx0womwzqam5qtmmycnnkz4zfi2h6m9gh76k173lobmzlom64t 678bnzkerehn43ce8t3tpfdcpgvw6469iyp4q66aletjrsama7fec2oi6q43r1igatdrftkip8mbk \
@ny,4 -bsy50x @233,3 1vq227 0 9mb4b ntc74 @ny,4 -70n93 bwo3k 13tajf @31,1 ydizt @35,1 1nyzhx @dc,1 @ny,2 9 p 10rhed @1a,1 @cu,2 @d4,2 9bablb @u,1 -cgbjcb \
0 -2akjbt @a,1 @130,8 j0e7vj8kdc8kltnd bst1np7okl77d7gg @130,2 2w7sfx @m5,1 @cm,4 @cw,4 @233,4 @a,2 1h 2s 2v 2 aqr65p @233,6 @14,1 3 hw1r7n @9,2 lsyol 0 \
6 oez2v 0 @ct,4 6fl51 @ck,2 fgos9 0 1 8450r @i,2 bap0p @9,2 1i4lj3 @6,2 1i4mtz 0 7 i7q7 @ny,2 gtq9x @o7,2 2c4ufj @12u,2 lsylt @2et,d 5 @1db,6 @1d5,6 1 \
1u5hvr 1 p @f,2 1j 0 1 gjdgs2 0 1 15 0 @1b5,4 b @r,3 @1d2,8 @13,4 @1d5,5 @9z,12 @3,3 g @236,f 4 0 @cb,4 j 0 1 1m 0 1 6e14wj 0 1 a5cbuo 0 1 1k 0 1 r 0 \
@12o,4 9 0 @236,1r @3,3 6 @qj,3 3b2oz8 @20,5 6 @qa,2 @2jw,t j0ly5 ilsnk -12a7al @7j,1 2brxv @a2,1 8xlvb @7k,1 2v65t @8m,1 -lkcj @7l,1 -ss0i5 0 q 9 9b3rg \
j8o5q1 i -d8kvc6m1 nr5dqcsg r apk2a1zhdukt hof0yfspxibk 10 -1mot0tbq4ph 8u7ih7wcyr5s 19 2lvgppne2eelfhvroubqtgqmxaavr 249ul3bekmt6rzflbqrgsteulkgawbk j \
1ih90n6x4nhn5 eqdu12fpf8mo s idoorx265dc7fe05n 3nknmyw5ce3g7z0g0 11 -37outzyy91kh8ff41 1tsbthg2o71q3zi80 1a -1rasszq6z59a0utv29hk7roww879dqbb71 \
froi4wkz21ix147y9i0eoll955dhcnppig t 3zkr5lkqczws94tbso093ynb 4otb0scp4bxpnrr9mksbo5lc 12 qadyztqn0ml1v5nadsmkkl5 2cenie6ck5yutvvmtae5u2so 1b \
2z0ad2qh58ezx9mza1bpgu1zrjg8ul83teqhtoju6 2p43syanmrfm0d0fpvm74ys72l62yqy012uxuuq7s7 1k -46093dx3sjpr61h0xs0 f4eh7lhd83p99er55pj 13 \
5qlaggryae5n2m39ai3ue5ra4cfla349caa8e 10e6j4yn76vpccacs67rhnv2wa136c2r2tybp7 1c 3hbpkkab1kk86xqa1t84xv4qvk8std98re30ez9mogolnmvf37xt6o0 \
rwy4obe4lchk47ql3zotgrl9bqt4j6c9ogs2ybn7hwtvflg18bgp5sd7 1l 3vws4bvx01ppg6tyefadlwannb5s5bmdzj0g0 @6,1 23 -c8zkekkaej26uh4r4m26xcap4bqyffeuqw16o 0 1d \
-f04oefqgole678dl1jzenrbqswlrwnpe95souucgvabazpl5n473r85jk8bd4nyhfudk 7trln1toiyc4m0t0rh86kz7hu7mtvn87y9l09v4s18e6joqutp9qz9oln7xgcowwmxt1 1m \
1dqzt5t0ol3gcwen6piek2f3rmvw95eevq1usrznjnq2leky0 21gwk5uefwi8magm71yahd5n388b9i2a2dhest1zevo27ndtt 24 3akw7dbwyclgmkxhn1em9i52eyhup7fmqyjwuek8ia6q029og \
0 1n go20281qg3ciqifi3szigj5u34md3kcg3cj72e8c5vrfqbpn68l41iaydrb0fdrm1byhbq7v2fouafc2rpak2tgf2jxvcbx6kxds0 \
1af158x2a1utu7hmjjp6owdfq2e5lcwosmt0m2jmee14g37l28hccv2o07kfy1kh80zb4u7ps7wum32z3do6ugiz66v51595unhrc1 1w \
-6fvfqdbezvbmtfov69lh3er41bmb5b6lx59mj2qw52rnj9jiz55y8m7hiqhuxbzfg70aic3vn5oxmuqz59d6n571gwpldu0ogm9czk \
90x80qffyczsvgfdstwauam22gr35ictkfn4ahtcsq7v4mh3fndei1io1gz3mazck6v5xvi0hjdyalktnnpbx7ou7c1z80s4ykgbc7 25 \
-w5brm19qucow9hrzmuhzibeiy354j48piv6wkxkxnwtsjh2djgwgm4pgjdlxqe5ay4s8i2v9vjrw937g0dp5pwbv5o7zzd8gsg0 0 1x \
-62jlute6dk6w02agcjsf32zy770evgrao3xs1ehlwcx0s2q3diyqipx01a37r485fl1puk31fzkmwe63fl1r114yi5njjeonaef6gxzxucsrk9 \
77yizgati3qc7c43jhjtgneleypfq1txn7r2xs5joe31gr6a46djznxjf4d74vcmaxvcnb2mbya8d1ehskiyywgsdqcxty35x2jmgcaxjxqvnk 26 \
6njn8uzn20v00aquurzehwcf5cp7j7t77yv6594aki8ywq5ncj2f1137r24xqobozulcay2uq2arhhqwd51pxq0450knc4xnmai4e1ca1qfr \
6cvkmlsb3t40kjnyf78g5nqjmygx0mqqvschuix22au2gphnrxsdant4yu288lca8ulqe9cvefpfyyhuja8vkjz4n1op3a204gpvwdyo2ajd 27 \
-13bsb7cakdyxzk024e3aq0efc0onflcwsf45y2n5n7wddq84sco6ggi018w222m4g5tc0ckf2jea52wrxp573jlyjauxgdhg4j16ch1mz8dgtfkaur96o \
1xm09fjje8kvbv2pej7oskn07ffteep3vut3igcikzv32zxw1diaddxjbe9x6csqjoezz3jxn48m49nvu3cu6n7464cfsg6vayd3yke00yshz4j92o4lp @24,1 @2b,1 3z7c2g4yl19 @1y,1 @18,1 \
287rjhurkct2smaf6pz4 @11,1 2fyu89yzkdtlxlscydz6w6lwgly78d0l31igao @u,1 460gvpokw6aksjamkd3ypk7x81shayfks078wpfqaf1o83zz7k @n,1 \
4pq1l2bk1f2urfqozrcqp4fyosic0ejsc4j4ecz77320jhrmzg23bzu2g6vyq5t8ttg9x4rkwfp7l9ujvpnavrxlr7rzcda10unwef4 \
42866fx33flkd4kazpmebm5yjo0t3ej36b3zei34bgx7koaa6ul4ht7m697f9hmujnjvv3z828197c1eibjo64rfyq2s13fa2uojdox5dgqdb \
rjupab8046usjibafm7eqxhxknpvzp62zfthkb713jsrgu3pz68tr6ucg1k027ziqbyauvrl890bkjeti6tr65lrtx3xuj673ach98hbv5t3ffi0 \
5su0samm6pqlzl847ln2dpx0mabg783bnkfajd1jqzl98zto44iv45sly6trj2e7n18zxansxcpucsznia2ijxlcid1bdcklwv3bvp602wdhxdlr80dt3 \
gp3nd1513pti2io6vhtus7ety0pifu9901voa8kpvtbp2xre1rpnhvaf2uyi013aqvnnhvk1p8f9248fflksthsd528w5t7yy54lnjsb6cmfnt5fs2zr9w3r4 \
1p7ykfy07yropodk3yx7j4f88c7l8b3tsff9m2875z9oycldrovsykj8pr0i5wcwd4f2gbgynqaletfh7087fy7fxdtmacoyj1w2j3ukw9j0e5h664asl8dsshgf \
3o7v7qvv0c6vg6s8rwui7jy1608jzem8cu27zskg2dgy5h8a8j3mz90jd2d6kh1hon5xzrgl4oj1rs9vwdmkj9e1hewrzbsaiekep1ual23iok81u46dd6qt8lc6mv7k @dn,6 -13tajf @37,1 \
1q0rp tro8w 5kofg9 @10f,3 0 @dn,3 @ov,2 1xb05d @e,1 c7ylfx @22u,3 9 p 12fgtd @2gq,3 @dn,2 7d3bml @dn,5 @1sy,8 6ozdzr61de4wga3 4cfg0kro4n65aww @1sy,2 \
3g2xif @12r,3 fv @dl,3 kx @qd,3 @8,2 @11l,4 33 0 @1dh,2 2 9g5yd7 @10x,2 1f @6,1 @qm,3 3 7agp7l 0 1 2t 0 6 45r7d 0 @e5,5 @de,2 5fvz @qm,2 l5p1l @r,2 yzmf \
@1et,2 1xupz 0 1 33rb7 @120,2 4yt7f @1gq,2 8yvt @11l,2 2ma54z @o,2 2y1p9 @11u,2 @1ez,4 @1gt,d 3 4 @11x,2 b98qtn 0 1 5a4q32 0 1 c 0 @2s7,10 s 1 gjdgxx 6 \
@f,9 @13,4 5ighnb 1 4 @i,1 @12f,4 e 0 1 b @c,2 4s @c,2 gjdgke 0 1 3p 0 1 12 0 @d8,4 b 0 @dh,4 2 @10,5 @16,3 @1f,4 @9,2 @cw,1h 5 @1lh,9 @1kn,3 b @c,2 11 0 \
1 5yec1 @8q,2 11770h @66,2 3 @6l,2 h @f,2 @2lk,4 @r,3 @1lb,5 @1i5,4 @1le,1a ml25gr @12,1 -i3y81 @2d,1 1gfkr 0 ujeyb @1h,1 2p07h @8,1 55ef @29,1 -6bdav \
@2h5,3 7a5vr 1eeol7g i -7nuxuaw9 7s1kltcw r 1no6ava0mr6t 5sevustmnuv4 10 11yh8laub uqzdzj4iv4 19",
  "5pcqi3soi7bv3ymo22kfq2b1ze3l5 27xgu5jgvlmxyf0c0w0e5fm5l0uvmrk j 2y6przkmuqh1v bikfqsx7ytg8 s 80b5b5svy9ih1devr 16un5jqqy1wl0ae0w 11 -1snqrnc4g834d841 \
326sojws5a1i0qps 1a -aacltirbakjtydt16yyhrby7km5hkwaz9x gwj33irs9w65032vs5u32bt8ssonpjhpvk t jbl1dyctwiy9xqgivf3y847 55t3zb0i0cl1uxpt6idc001s 12 \
dcxwklbexfjqxj5rmqicfml 0 1b 1l5zpc9srv6ugjvqhtruylapjl6um06nxzwl5twxo3 htccwva6wm40pnld6d9g9a5b51yaanuco7qrzbphc8 1k -kw0kf27vn2wqbt0msqo \
1qf0zjrd2k4qidlv0r6t 13 458gzopgvuzrppmxfd84o3hq4awbvibys1lb ic3q9v017efsy8v200myouddxndjzi4ciieh 1c \
3g8azn30guy481f2o116rh6a8k6qklj5incjdaulqqb89uazrxu63b4 e2bhi4aqgztfqoznh50l6ulpu0wfdxwyi0ofs39cp561oix1ewkhhqh 1l 37xhfuwrqq5j1o2zw1td1bmusptvn1od8yyo \
@6,1 23 -bec8qrtmnbgnx8st261vj50f8o2spjwouuww 0 1d -1rfb6t0sxqdz70rf359cxyx61fev2wjmexdy7ag691zlxj1c2u8con42j7qh6bf2tlhy \
152vkgrxph1bcvmp3dxn4w53ubl8pna9oumn19q93ah9nbayvb8m54yqvptg4ww4g4cd 1m 15lad55p29186rrnon5ougot8na86x0r5q1ovxcvstoxg7b9c \
1hk21sbyd1yrj2v63v166dzfzxkamfmfi4rlm8ze65c0st7od 24 1zis008uxguybe3praqgmfzkhry700qcnub5cp8e1v4yupiww 0 1n \
5u7awkgqtjuaw1vu1oncfqlkzrui722onj56kptew1ep6k0chlza32gjlof50m5ori3m7hl5po01f810ud3kuh6h9c1qcthzletxc \
bnrkn0zvm4f6019qkrr966acijwwtdybf1cy0t0bf2b07ow8gyt17vlryr4odez0cw4k7jg6qhea2oy2swt6xk3j3upc95zj5lpu7 1w \
-t15nniugd7zv843ci90bbiha23ashblaret1kzrds3hedahzdx8y7g8ld4u7dhrt0sttpg4korbld5pev4tox0mlo7bwh2jt5skjk \
yzapx2zmud9i03t7qb9riiv1jnqqg5uy942u2f0y96x0n2opewf3nmtbw9e148x12odommck7g6u82u8eqfksoalbk40rhylgt5il 25 \
-4v336wwag9knola48ah0f5m06m5qm5kf92qvb544klpnbyy5a6oohp5zwqlsxtaayegn50oi3aahd4414cfqqmvl9v70m4n75s \
taandgqhg7r7jceeuegjopu6bfow6u0sodgltngpbvqt028yo71rc91y8l98gy98fmx826zms05q537qansy5l6ctrpyyqrafqx3 1x \
-10oxmvu9wdpadyt9fponz6xdy69vssoynt7xmzi6fjuykscsb24pjh0rvq5p0240vx03eag38lcwmh7pz4jowpyvyd0d2a7x1v7c8pg7rim \
1d3h9tnzlios70eiw5hg1tl95ii4aw7ean092fgbnhma7gkj05o3w33ggdeqyj3pqpmkaw16q1m6cjs0mxvl5qatthsq7qww1kddl6l6r9j 26 \
au8sass51dobp9ghsz20com0vo7ocrge6zui6m1w1qbfjyv77ukr9nwuev20o9w2f2luix382t6pufjm11b6llmh3v4njgq7zfzgebhapyf4 \
bvyj5tzpakp85wx0a9eo3vq9l2acayq2t4xzu6avyy6frtu4urtjiol4twvyle46l1dokitjltopc6stjywc8jusboxtb4sowuklug133nnf 27 \
-bly2m5jursan9vcr0pdb8dgi4axg9he7mkc97pvuwkrobjievy8s5h5pm9qnstewskhqr2wuylgv1ijk3y03zcexa4cbtxofjexpcnx8xzbd3794w \
p29xb2y78j4bmvy9jxeqdhzj1zzheriqsx3l2sd4z3uslja9u9vymgorij3c4j15nh1l39zj7lsvhbpkwfec15fh5s2uqbgz0nc743643c6z9ocsf clo5av @2f,1 ad3zrq13kjb 1abb2uel1auww \
@18,1 42y9rv7mq7mb3synvym8 @11,1 61upd8s7o1vwfku0u6krcxppusojmbhp90pvk @u,1 4nyfryq0lep0gxlmyalbjbwuq9pr00tvrjtk1d93v3vanktxq8 @n,1 \
oqt3f3eexurq9rreoblevqypauaemm0749r847qijg6ixpquzmf4rwqkwkfrw3a2asnis11moptve0bt4fb2pzlbxiw5le9v18qvwg \
znvlhhz3vq3ohqr0us80bn6sr6v0ww68fetziiwnwujbbhiekbgmk1rehqnvs6cjr451pkgmth240kegnwp0pnkcz2tfxee2qjptjc39ayy9 \
3jkfc24kdqi041r7ccbumk0fowiutkjsbih7btsdzr4n9sfjarw3k6gde5rmoeszj0axpvlz2neji46uxztavtyd1aednh7k4lhyaxnitxqakykg \
8crb3ozeeudfvmnf6n4wshzucnztsx68xn170xgdnpa9j6ffa3anjhk966d41icdvtoj13buej9mhrwiyt4s0dt5pxcy8rtno7s2dd21d42br849h \
ov8cxhvrp838r3x84u617otekrth5mhfigu7bu5wcgugk62jo75of44m7hiq5352ct7zehi39t7binlk8btlhnbnqlirsgpudqgob5r912ren4z9b0w74 \
pckmj11a0r6xatloqsevckl5ncvr1anig49r61hi25tpiubnbie53jl2vtl62sjhuzidl66ldnbsnu5rxi1puo5ltf95ag6o3wguwmxu41x09uoyo32ipuk5sb \
1lmroc1s3uc634mbcka3isri11i1s0zgow7srn1xhb4h1xerz2py7amjtxm8qgokwgj2o55fez04vkzed18scr4o2xob67fskr888l6p1kdp8za8e3kynkn4pftx4w0 3 5 0 @279,3 @14u,2 \
-2vukf 9awbs 50oyx5 @31,1 @156,4 @14u,2 1 0 -3x7mb @5j,1 @eb,2 9 p @ed,2 @eb,2 @e9,2 @ed,2 @eb,e 2ejxrede0fvj0fv 1cvtr6hnag8o5ns @eb,4 @e1,4 97 b4 @14u,4 \
kx m8 @36r,4 2j 0 @cq,3 b8hmsb 0 1 @rm,3 jxpyf @9,2 3j8xct @1w,2 eqlx @5g,1 6 d0hd @1fz,5 518e5 @6,2 wdjhp 0 1 18d95 @88,2 eqngj @9,2 63lwf @6,2 dq3j \
7fx28 b 547bh @85,2 14xcj9 @fk,2 eqld @c,1 @e2,c @3fh,4 @9,4 @1e8,5 5 0 1 1l @f,2 89oqen @c,2 p 0 @276,13 u 1 gjdgxt @f,a @r7,c i 0 1 29 0 1 7a134t 0 1 \
uaxyt 1i4hwj @i,4 h @13,2 @r4,l @b8,w 7 @1hh,6 3 0 @g5,4 gjdglx 0 1 ab 0 @2kz,4 6 @1u,s b1q1vb @6n,1 -287ui3 0 -1jv799 0 li57p @6h,1 5n4pv @8,1 54jt \
@kw,1 -7hm0n @6,1 m 9 @c,1 qn6lxq i -2gbqm4e1 3af1dhvk r 2atqgm211s1v 64bkkmldb9j4 10 -1idsulhakb c8n5596qmj28 j 4efd83rd8uuj 1u1ihqo10io s \
91g8s8w3uofumydv 3evgwkloqrbuadc 11 -5xpg8wpw6zif7wpz 6tqxt57dhinokqo t ew7jp69fmo61a9st3nlcd oues1eah9ww8f67urub0k 12 cv4tf81weopf15cujp1v5 \
2rdn45l5x3nkxoovf3d828 1k -dw5scotrrrf21m2o 1elp1bnsr46zua3sb 13 hpbhlfnf6h6cwm1p9kd1g9ov4bsdxrw97 4w03d0l32q99vsn2l5s7zczqrbvyk9ew7l 1l \
rclljm2i6wpqejorpcrlyq116idru2hog 0 23 -lczl2ba5zzy5laqdfqc3y5vea3d7l6o00 1mo14c710wr3aljov1xensbwx3ynir4yqj 1d \
-dmqr125li16l4xucqm4aaj2ry7tf1pq07fnmqhy0s84q2o 4ezar3f0w7l9n7ogd2ayvfpbviwj3jx5lpc1vfgqfzndcv 1m 628onn7obn3qa82l0bib09eh42hk8wkhty3j3236b33wr4 0 24 \
cdx6mj41jo8ffvw072wf9vd0p06ob2c1qp9rwoezkbs000 0 1n uiojm1rdb59skwleregmxh5hy72t8g1k40vg5q39nnzjajezbk \
2f92i6w2urq5xbiphdik5139ph6k4li5f9b8e1fwa810f2tivkf 1w -hvzst893gk8q3eedshzk5jnzvy3ncwhgbn1fnt46g6rqcdzbz \
nz70bsbrytq33zn7spzhlgk9770uxxucfqztyqwi75hz73fwl 25 -66xghsq32xq6a73zq7jet1qxttilshr5e20zgmbydq14yoqg4z @6,1 1x \
-82ft869ztfd6sorvw35w521lzqxrgxxqbogzw9u9xug4z3yzsd3uf187pt6a 9utmvgf326zhd8het1wz1ep9ac998963zxmbbj8ya3cy7nvlt5kf58u7g3rn 26 \
a8to2p32ifum67mir6o2viboie30cjpoh01ca5zxg9hfuaebhkp2oktr9p5s 0 27 -6d7vzr4uw5njskzyeopmlehidfbbrazsjyt8hoabh42a9c452j920fqm5a5owpid9l \
cliyg14eg654wczw4reptpm8lvdmwt8nlr1u8c5pefjifuwh0aegj3mlxnwc6lph2e 2nx26z @8h,1 euxuzp7ff ohaaaidh924g qpg7p5k6b7owzbzxt 3quacqd186hft0cyyo @14,1 \
naxdw93yegqqj1jvjb1uf0aexsjvbzy2gw @x,1 18s5jv93uy3mvhadylqeoigjab11enelight8nocitqqdlhc @k,1 2118w9k1wxkx2olzngsgy2b8scfj2xxjkjhxwtlj88w3i9w3byf4 @j,1 \
3okvhs06z2k9zsiegdn6w1jiiatln4izv2tbogwgiwrxpsbnayvz41vvij2y2o 6arh80k7832kg6hy2dpcwut4axotgembsvix462up7rr7xg8i5789jtayty63auqj7 \
hi6kf6djl4p3ycoe10mx9ayy9fizbctraq969egltyci0brxizjgz6vyqcoobtx6qw27ls 8x3lh0775k6a6au6hfjyybnx7ge0dx8ys8k4kkfeeldpr6op8cywqubulujsatod3ubo4u7ql \
j54wuq4quu9z13s3xdaz70o3gpcb4h23qtav8oreo8or0c6ppzmclqznpzb6ulaie5gavgzz3ak8w @1gt,4 @37c,4 -1 0 18iv1z @3hw,3 0 @qm,3 @279,2 11m07f @bt,1 frer7l @1gz,3 \
9 p 3nn9wn @qs,3 @8,2 av11gf @6,1 -1lyrvn @bv,1 -82d82b @279,9 a0e6ao52znrgbyb15 @279,3 txvjz5 @e,1 @c1,4 @cb,4 1 2 @a,4 1h 2s 3g 0 @cb,3 ebb6p5 0 @bw,3 \
@q7,4 1 0 2 1zsn 3fgg @27c,4 e23d @27u,4 4 6cvej @i,2 3pttv @qj,2 7q1s9 @6,2 2cb6r @kd,2 y8epl @6,2 6uhc9 @qm,2 ll1x @2tg,2 15lnwz @db,2 2b79gl @qg,3 \
@14f,d 4 @aq,6 @ce,6 1 @a5,2 17 @f,2 cdn5pw 0 1 45qb2o 0 1 1i @f,3 vc2sb 1 a @u,3 2d1x9z 1 5 @6,2 @ah,6 @om,9 @op,1b @3,3 8 @14r,2 @s4,d @1hw,9 8 0 @s7,4 \
v 0 1 2b 0 1 f236h0 0 1 1haa4x 0 1 44 0 @17x,4 l 0 @1wm,4 @27o,9 4 @3,5 @159,f @3u,z 3 @1yp,3 3 @20,5 @5u,3 gjdgt7 0 1 1a @33,5 @2c,6 @gb,18 @3,6 qv5pb \
tro8w -fwn11 @97,1 14fsd @93,1 l1vrn 0 1bgx5 @6,1 m1zx @6,1 -3u3dj @3yg,3 14fsd h8ihw2 i -34iwxnhv 497of0xs r 1aqchso99l 3a7xa9e29s 10 -n26qabcsv \
zmrqjgn7wcg 19 1hz5eepunaz4d8ha7c5cjxwff8cm8f f6mgl3hlkm4rqihvqmmj43qxjmbt88w j 2l3w0t3gnhc53 flqsw3puhtq8 s 2eoxhv5iahwlajj c1g0ijr9z35se8 11 \
-3mfiyprwb4bfjycb 3mn6e39muluo6qbk 1a -wayuhvstw9wmfeg9ozppijukcdnnd1g97xf 1jo5jaa8ovdxt8p6aig2iblg3a9k1wmmjd34 t b7jyr2z2nn045kvtm179 \
1ahrc1n4v4p9y2fdqzkvk 12 4hijipe9i2dc0xnuv7zf1j s0ywg5nbbksj3k6b4xmsss 1b fz230jvk04itoji9ilu0gi84xifngu6sfnr6zz9c1 \
2zhjpue9dq4nhcaf565ke9h0czkxqd1zw3glgcb9bw 1k -zt1uo2igkirtv1hvr4 2idsdc4d78kc4vsgndl 13 1l1gpyq9f44cj2ikec7lfm96rr4kyry2k \
7nnsuexdv6xitroz4z601w6g9fmyubq3b 1c mtlzg6qt67gcjkjnf7zn8hp82wh07akb7j45bs7afna6lib19hc 5vfuls8c5pvwxlpuxjjs12xeljmim6d0prbnokjvp7e9pl8sb9fb 1l \
9suzvazmh9ow1lgikvag4x7f48ikg0 36blk42k0g58mj2cnrmwwe9lzgrthej 23 -1i7s3m2hzublojuum0h687fcfpbmnls 0 1d \
-ydpcu5t0wzgy4a1h70nmebs8agzimcnpbqfvxexwkypapisrn4s9oheidtxwgz q20phkjdngrh9w7cu064c84hdsetk5beuyxx3s7qbnoyedq2n6kea76l8v4tcs 1m \
pbu2p3h6otd7jtryanaygcoebmh8dhs28dhrln1pnp 1p59j3q79os8ywgp3c03ct9o4yw2awmg5ij0cps92xn 24 1rfml9u313b9ne8o576oeegjwhe745xvlvvncd2brjg 0 1n \
16jkfuo34xt54rip877gmqzq8jmpitygxk1gveworfoz1kgkv0je9u3kzlgq3bru3w49ygc4f0w6z6x3aleal5666wmvm5fk \
2v82qbl9sbo6o6bsadm5h9nu7ip3pv4j182it4re2ltqhjwr3x112j6pq5pnkk1g30n9ashx34jsebpiz4dy1027m0zhvq67 1w \
-280g192ryqbex5vluwi15xj1yjgixgf7c269wctqtbhcdrjmxdgbev0i95tufic0ni7cajs5xv9tjedui2jcn7yna5wpvk00 0 25 \
-ct1zddlllpfk7u6s3v6abmucq6zvm6jzarmy4lbhdys955sq282pvozm6gt1t02we5982d1gewstl1h6252q854shvf9c 0 1x \
-8vwd77vnqalb8o8vd4ahvqcapyvk9yp6ne43is6mm9z8otx7ui98jlocqgpk3xd51soh35wv8ugya77r3t2g2ivb01s6qudlo08wpan9 \
asxnhqiksyrhkf7bdpg66kw3umls1egg9kf3tpqelol9uhm2bnbfv48xq2lstss1afo4n2org2j2l2wotrxni19d39wxim02r8c89zng 26 \
2ovma4f073v0ogknk78um39ycgvizsruxtok4nwug8jg8zdtlqd2674g323ev40l4oolvlg2x9bzjlzyfd47t49i48qna9tpj88dm0zx \
2p8evfmn78ove3stufd1jn80ynng0cm42e3ryfflnf5bgmeikwtuys28fing7g70blx15ro6v0mrn9q67fzevibc9th8dni0ot322hwv 27 \
-fgfmuburmum5z3h9mwym0wneungcgrx0luq5s3ss8593kejt27bjvg4otr4hsfmsup1thtvtknt0njkauaep5nuvmprw2xauam7su360r7f830 \
tpy02m2hyp42j3kjbk8cis38a6lkac4vk7alkdxt0ecf9im8km7j0dq0rj2marvlbfm892jppq5msi06o64i6m5w8wy7dzypdlr5cqqac00iob 8m98y1 @2b,1 1r72cm0noi7 7x25wbp5r6rk \
@18,1 fxgy6g0t6w7tkt0p69s @11,1 i32xtdmikjee0xk9b3gach1ftmbhgcg @u,1 2u9gprrkv0ktdms9p1hvdqnlhmdw06oib4v2plqn29z4 @q,1 \
1ymlax15r9c38lugeb55yg1lm8nvcto2y5fh6c6a91roecl0c4a2m9v0armc1pwyp5t02n675es9szxbq7xueyi915uof03cw @g,1 \
gc6r291o260sywdoiz7qhf7sn26jcda36jdv14jjspe7629d17yposqr0lgbhd4w6s6d4x9860p041q1mjpjs1iakrm3ai1xpzwhlpn4juo \
5s1m0iahhqvshpozr8xmfngmlza6y0cy4xf26ypkn2seyumbo0bgp2o25cpic3f5581blrhu0033fji1ap6vjab59qenfpzqxn8a1h740c03mq5 \
gezljn2mg1r06kezqqaolscvauwrehyvqzl3szmko0ugia6v95lhu3wa8hgshhyi4e7u94b6yrhvz9qnd0jfjrlmk532cimtt9bqifrg6ib18o58mbk \
2tlk3abc8omocfvjopcixu42jtcuqpilttghyfm6nx5xcykwiy50gi95dxf8nwrk7wfgs4w0mscekvjygy7nyjtewrnjc850rjhytfi96pjv6vfa9wf4o5 \
69sxpy3e6zgz61l7j3dclcfbc5n4k2tf9ytswzn2gboc6f4qref2fs4har4ux6p9suqhbgwugitk6asrt2l8disr9lv4upj04nfqccvybx6y7jnsd6a9kjcu0w @fe,6 @27l,2 -19p1k3 0 m22or \
@co,1 @fe,6 @dn,2 1gdhmt @12,1 eh91fr @fe,5 mt8nv @27r,3 @8,2 48i4fr @6,1 @fe,4 @rp,8 46gdhcd96v00vyr7 2ewkwbjdekvey29s @rp,2 sdif6t @fe,5 3 5 @rj,4 \
@2mv,4 1h 2s 1r 2 b91oo5 @3mq,7 3 48yx9x @eb,2 xy3j 0 6 kerv @280,5 3xfbh @l,2 d8k7z @z0,2 1nkpt @rg,2 4h8f5 @6,2 qhot1 @c,2 qholz 0 7 31odp 0 4 298ltd 0 \
1 14mbwb @rp,2 xy25 @1jn,f @8z,5 fiyin8 0 1 10ey9x 0 @bz,4 @27l,e @47f,5 @9,3 @2gk,6 44ud8f @2h5,4 1ml4o1 @2he,2 6ruotj @l,2 n @c,2 @47r,4 @2hb,6 @2h5,j \
l @40v,9 a 0 1 gjdgss 0 1 41 @bq,5 @2a6,h 1em4l1 @4t,1 -24y50j @4d,1 4tje1 @43,1 5oh0f @6,1 4cp5p @6,1 mbnd @6,1 -ahyf ilsnk q 9 4tje1 di5mhl i -4yghqavb \
8c3gzqqo r 18dj3gocop7 28eg5kaoz9c 10 1rfwxe5qf 15viwwbkid4 19 7zy9zmuz8hp67ckzyajup295bicnvz 1bl283peyxfdij2s0se0rvgmngxnln9c j 5xa7b2jw6a6lb \
zdr0miqzqo1s s wpvyjtnq7ydzuvn 5pkuelju6numw3k 11 -437txbkatozawosf 6kzj1tudaohte03k 1a -3rwbtycm80bp6x0v34fj5u17q28sijb01m9z \
5lz1g1rjcnfy7gawwin10ere0dqxkf7gk9a8 t z4n4q47z7c0tk92up50aqv a8yv87qfby32s6osy2iv3x4 12 g39icdnsh0gzsjuscsi6zn 54hfm3v7nz1je3ceh19fjyk 1b \
lfjjex2nwy3a4qjatezcc4zt35o17f89cmpiehoth5 4d872m6u0cb5ckpcf7qwjhnc77qzsnuu81qsl7ekzq8 1k -w4hsjxovh7ilq96w934 2amok5xkrbvu130sbvml 13 \
i1vmg85xsybu01z9j538euldttmfs4jmrii 2cfuc4iq7aypr2g8y10f2fr7mgiid1d5mkx7 1c everfk7apb1p83pib2qs6j5rb6dmak9bd4mmzns14jpxqbrhjdgso0 \
1srndut4w01rh2s8po2kk8gopzh99l2kr3udr2ttnv587x98cuwbdl7 1l 7bqromixs38bt7p7nrcb5dvucvrm4l3oge8 @6,1 23 -1g248f7tizcrocj4zxuwzg9nmtw6nrhfa60w 0 1d \
-1l1jg8p5bo8398o3buot50it8zh1fbsilioco57un4wwqkysk589acigz3aggj6lo3d 1cwwa38ju4ygvf90r10kv6jd3taseqannexn1lg1m5oql684jtbjjnn9x1hskttafwk 1m \
1akkj7xt1ap3a91ekmno40bnalvj1tvmno4afudqgyat1os 36sblxvw6m0zq3bks5ey3cp8jjgdkkw6ezvcoysdh2eckj1 24 2sqjcu7f1m8ltaiynx89vofijyajzi86twauj5mv1lxzrn0 0 1n \
92qsj3vvanb0vdobgk5rk07rjiqceshz87vw2i129vemd5zokus9nam4urpg7q2s8wqvvwa3kngwof6zeqjjopfhl8zvtpmmccg0 \
jnk2usrxt269giip47ah5n3m2lkn94bgbsphzgsxydef15s039as0lu62k415r6pfi8yhk3ueisc0dgm9ix1zkv7l770c20lvn5t 1w \
-2a2ipfb3gg2vg3djfltqbpzs1ommsre9qbrq2go5tmm4drbikln4zgv72op66xlmk7ecn6npdvrj3xg4o79y9hpwldq6jifne48w \
2t2v9jjf45gbmxi3l66n0t0ikxxt1awhredxfcopf7225b400gr9589gang05yqo7cw4xd5owxjh572dgsf0a84giggfh5fijy5z 25 \
-1z3514v59yuulhh0j8t7w4rhshgxad12gv3ll8bafcmu45tyzqiapj42qs5m14tdgtk7fg5wugx3f060cxdgoo5l5qa16v81ds @6,1 1x \
-1e78ka08nk6mwnw9bwsmd3j4npp8uzokrga7u2arozvb4o0klv4fba4szx4e03mlrhy59aqafc8vzw7iytf1fxrczbmdgnz3zd4qjtb9zk0xf \
1qtw7ov7o7jkq1z3i7meawj703bgpxd5wfvvz8a4gylc47k0mwjtwtr2i0puksv9awy86j2txh262u3qbo9lj6of7i84zkhfrl5brrqthveyk 26 \
14g3w87oty0roash27x5brpudxf4zbj0s42ksgp2lsvi87g1eajswr9gym7gp2y0xw72mt5s6jlxrhfdb30wflj0lbb1xt0zbkqybkux3oc6 \
17hxdmr5b7zpf9oaqgcqimitrr7xq99432oug2yp8z0xb800fuucef24i0hw8v297k1jid7hy91i1yoqj5q127e4znp0omhlzppuax1y9lqz 27 \
-6mm995194qyexk5wpal3hbcwboc3u0y8don7ohyx7re6omk1ok1ywt1mbjlei5gj6kunv2lbpu80d5l704zijfv1pwd3zmr7cov5uze77foa0r07zns \
drnicywwdsjq5lebc8gsija1big61ob6hgc8nrenxn7qyei3i4m9b6nddtxfit7258ki86qso5yhp615wp0n3691xrscz7h3rktrlmb62ulu445a8fj @24,1 @2d,1 snqkb1i9id 33o2fq6uoyyo \
@18,1 a17ebc3xf2dk3h5ynbi8 @11,1 o177zvyjhwuzpji13uof9t1gnb2n45ord3wg @u,1 61j91llktwqg3y07kcscm3ifeyf3wnng05e5uc7zwvb6lqm8 @k,1 \
eqcba7b9jl3z6eec78azs58lu8pusb5xdw34wab7waghw305d6etby9t8n85t3l1lwjgjiu1av0qk67mpn3oqqg0vuu3ny1qswjr4 \
fph1x7sx1vw6ihrvjwlkq4sr0tv6hcah3yyzt2j48nc11w05q4yh7frmi6gn77tbq8k1mrphd9jipixkx2edso3svk18w4cxwabxxxpdguqn \
33zroqtqp7g8o2qhlngv9chp1az7tephphwpp3ye75pala55mhwqq2eafnpmylm4w1ji9jo88xc6wofc9iocnf4aianfv9qdelxap77h7icpybuo @f,1 \
13s2g653vdqz03ysq7ikbcy1el8qgnticf8oqr8yl21qwif05aprbsiop7d2rononp1o6mrnz050pgb30p5w3r8yv5110twzey8ys64klcgepqhr7ilvyyv4 \
19pcst4so7pyl0rkfat1i81q20lsr0lyybx6br2x1qponxzgp33k8j0dpv0jbsx2zhyrras1coh4enrt9nwnyk8majfok9g7i58agvmp2zhwk351htqe0978kdb \
2wlqmfwn4ufnh710x8ueuafd4x22d60m5o1xgyny117yf2s8r83vsuvrlg53lqghbmhuklcmp3kd884l1wjdy33ww8rv3qnyb6c7ordqxpgx2i7we3kiwgj04hp2n0g @120,4 -fke95d @m,1 \
-2x0a0n 0 -49k9dn 0 gy4yz @n5,1 @an,4 -dfy1fv @3j5,3 4d2tn 0 @ab,1 0 9 p @a5,2 @ab,2 @4,2 @ad,2 @ab,e 4garx8fxd92j9bpn @ab,5 @a1,4 @2wy,4 2j @2wy,5 1b 2s \
1k 2 2jvug9 @399,5 12l42x @og,2 1bo9er @9q,2 1lgg3 @ov,2 @c,3 1vu87 @9,2 5t73n 0 1 2gj6l @o,2 2qemp @ab,2 5kimh 0 1 rumdt @26o,2 au77 2bq2y 1 4tfqx @q7,1 \
2 1lgfj @11u,d c @10o,6 @m4,4 @113,2 5ckxwl 0 1 5u7l3j @f,2 6 @11l,5 @u,4 @11f,a 12 @ae,a @9t,2 3 0 1 n @9,2 44ud7q @a8,2 j @l,2 2 @6,2 @o,7 @ab,d j \
@ck,6 551u2o 0 1 bebmuo 0 @28f,5 @o,7 1kv0uj @45,1 -10r7er @41,1 -wzagz 0 4ysax @5t,1 4ylhx @6,1 23hph 0 -1niw9 @6,1 k 9 @c,1 8giujw i -3583puv9 57z6uxz4 \
r gen2dncu1l9 yz2d9gp0jy8 j xedl9msx emxse42cg s -4v8ggnnp5dyl 2q1evkejztsow t 1c7sbsjfxgh0b3xvcno3 1nnfr2bzv7vahq1sjluw 12 -2zkttoxcoiywjcw \
w275bjcntcf6udp 1k -l02aoknzbmoeyv4 2o6lfym1zg19kj53 13 g6heovi2aizhp7032edn64vo60qaqrk djupxesxyppq1ob707wn3wf00ycbnl6b 1l \
27gcre716ni0p0jit5la315yphgjuj9c 0 23 -4tpslfeag5e730eeyktx8etbe47caubk 0 1d -pjbswh4o47ymdjfj3gmr0b2aifmrs11w0oo5 1xspi5srl1nuzg8o5jjwyaq5uces6709kstbb \
1m -9g8e09k8aaaesz3cwmyc6wer21wzzr30zny8 0 24 4m5v7emj8kzogfwxf8nzm734j22izdhxisxs 0 1n -zmal0diswszp15jmi4vli6wqdwbgmh8aoa7jbuv4 \
w22va1pn71jurdaqya8d7sdua7uwff2w0s8atksjp 1w -qhykyuuv64q3agiicatw8nj69kmchctzsvtu5bpv7 1s45qk3fae33piqlhwkgqfkrokfpsuu5s1kgln5l3e 25 \
-rds0vq4w3mwkbz0gd94d48ed0czugq377bhysidb7 0 1x -6jxy7ha9iyf0tzx0h6hxa2wbz937d9oaxfgssoaxhjdrf3n1xiyc \
789i47ex3nh4f4c7snwluv0383bxmwqv9biq4xrsfmwo05t76y6z 26 1kw81g3su7koauqmh659v3v1pw3qqgd8znmgomjr2ihjaw8ecqo0 \
1g1wf8ol0qamhf9n5qdpyz00n7v6q6jrunwjml5k34kxlmrfu6u7 27 -cf7tg3iyzixg7fyoih9ouisxu5u1wu19xq2jlpm2fii0k8nxi2cfwkybegu \
lghfncmzvz93cgg5gzheq2x57d7a4yn0cwk1ubmbq92uf1i1qhlbkksxquv 244pmz @23,1 npn22pb 3vw9h1us27sw @15,1 exxs1qyxd86pnfnk @14,1 \
1xxs4r2vyk1dea9howl5r9fk30dkoinls @x,1 1k11tjhpt1lx4m0w3uxie7xmqgaqat6x5jms8w @q,1 g15svb65oilzlt2y2tqs6xe3xdzzx1w01sukdr50xs @g,1 \
424w6fq8ilrhnxgxlsx9qgbeqc89n564gcgc6so5gf7wl0e2chn9c @f,1 1ixd3cbko6f66xi39cy456yqjayc70yb11q8ybjefrfjisfq9z0jy70ziph7k9hc \
46nffi07e6nb322cq5yh0z53vg7mkb56brptmu4rbjozeei6aw4p281vcnlnxoa6bgv 921y3d2o0p7t3ialqjb8pj5s5t7ymwhdtxnd60h4cjjbkwtbrjjmc0ha08s66767sx492bk @j7,4 -dfy1fx \
@6f,1 jwn9p @o,1 1h1u4p @4,1 644syh @366,5 -bc2pg1 @8,1 1wq4cb @2v,1 271sr9 0 6cunz7 @366,5 e38ub @31,1 @2r4,4 8optjt @i,1 -e6k92x 0 -5c1tat @k,1 \
-5o6ityn3xgx b53xj4eetkh 9l920draj28 0 123mshkxsl1uwwmuz 1a2eil2a0olbbptvk 36awdgqtdr5kqpwkx 6ec0kxbe3eykml5ds 89u8y0df1zubcqnif 549m2c942qd9avbi8 \
pw5sillrohzracxp @7,1 1s6g0h @7l,1 @366,8 1h @3ih,5 31 5k 1i 2 ap60lb @jj,8 hmtu15 0 @9,3 6 aey6p @f,4 4 dktb @1op,2 uk63",
  "evu4g 1 l5rn @z3,2 pbiir @f,2 3vluj @z0,2 12s2ef @3sd,2 5f0br @236,2 1oq79 @m9,2 l3221 @3sd,d @4hw,4 2 0 @s0,4 46woql 0 1 ccgs6b @h7,5 @gy,h 10 @8b,7 \
@30f,3 @8n,2 36pwl 1dm4et 1 2kut09 @jj,2 @313,3 @100,4 @jg,g r @3uj,6 gjdgx2 0 @1rd,4 @4rg,8 @3,3 4tlhpx @38,1 -udmdz @3g,1 oyukd @cn,1 1f5pl1 @3n,1 73qv1 \
@6,1 4aykb @4,1 -ds9fb 0 q 9 3gu8tt 179gpwc i -d6mfw94z qpebjiio r 62h074b58qpz 9xqt1xr3q22o 10 -88akehi0px 6mhvdai2hdds 19 \
1fqdb0v5xh8hgylbnzzz1pjh81wdnhoz9 44vlwo8k5s6pg90rfpcvg83q3lc5tohc74 j 2e260fgs9y7f5 scpeqdcc5i8w s 16uivkjapwq1xxd15h a99h8hkaktuw5iakg 11 \
-4ibspye0ukqkti33 l3ml215qwka2ddz4 1a -15hczgv7kdogu6aksoqms0lv22khc93o6upmf6r 2k7b0yypy1gv674zwvtpfmrs8jlobu5xhvaxdz4 t -afbim7axoxypc1laddpfw9 \
q6itrolz1hoqj6x76z2lwm8 12 -1tscq8wqycrpyc9ojfxeobj 1gd1njd7y2zdh2duedy57t8g 1b 3a8ebrc4b64kvocnxzg6hbw87ybxo8yyphr6vuxfs2l59 \
866f2z2bumtfot8l8eikecjtpwjsbnz5j0ku64stczreg 1k -89572cbj640do27xd6o hl8axvcs7jfj3od8pun 13 53gu2uki8qhwz04pek9jcbnn0iyam51zt6p53 \
uwcropvwksyem1jl4aedv5zka6og40uy5irs2 1c 48z0miy48wib8o4uu8dpptupf0a8yt194vzhknphdeo0weq08hcw6ihrc0 \
aokpak7yet8avlyyyirrldtljuwzya7cvdd2ovdp2yynlp4dk7eu3x5x2d 1l -2plldafbbnmpn6weqmco3ylcvwz4ghscn400 fg6ducxyaeh7b0rsk576xkzs53c820fh2rdw1 23 \
-jywd4tw3mao60b8rbg9zae8g0majugnkqy9s t9t5dxzwradnbeq4ul7xz7kffc0f9hv7q2mj 1d -5yzpbcdax6w4xj76i4qjw0n54z6ttjqs76peyiob59b3sp4iabek6ggmvhrx6r2kpsesgnp \
co9eaetqf4xkaer2852yjx84ru4kyjbqhx62tnkttjt49kcsp7m5egs8l9o9yroin5o061o 1m -wfmpfqo59g0vo7cwudi05u9ivzt14albl44n3zbhytuy4i8 \
ugd7kry2fc5z8ym38xrpb2v8swc6iwm2unzzhqer4rixxezd 24 6ydkw5jlduiacyl82f7t6a3afh8vny3etbdlezo0p25lqwae 0 1n \
hxye9x1toevgje86zhiw9pgy6cdleq6mthnsn0c0kovnmmr56tlwhz3dc5p6fstv0dh83qslhz0ixw9uto8wc3jewlfqyi07ic9s2090h6o \
1cb6zexaia1o4x4yneeynmycp387rejry2wi6jcsbme7wjreq2fxteu1ooikeu2mbbugstb34ai6dm0qar18yih1ladi23loebc5ngdifyqt 1w \
-y8rbig24xed9kgcx4np4qa82erezj8lgpza2hiqd01omtjbqgtj1glfb0a1i7tty29p2gbwqwo2mxppry19rpw0n8h6szr6t4ciin454w00 0 25 \
-185irjzhe4es1p8xje8nwu2yzchc7f8vv6mia03fzgoldfeva5ggp34lrleym6v3eqc706yfvd6blw809ipct5243m2gcpcjj8uwjnk00 0 1x \
-urdpzohjc1abgvggl5lmvy5tvk5p2ey7567pzm3x37c11e7ysb3jj40hnp55q5p7qfufakr91g5kvnmp2jja2m719z7kyqhb9u8ln26yiztixx1db7 \
10zbxbofy54fz406fo5fdgc9xg1zgyf0ycgaoi8imqzlqzsbirpr7xadb0f03p8wsl5l2yzn4q2rk29xm0c5a9liprkxdz6b17peyn6ibnime6t1x0a 26 \
x8y6tagmqyaj7pdkfy5zyxffip2658go8281jiaxebyxnhbifnti4nvjxzj0pn5s1mtlim2vepuuj2vb98fzaysnf1fvqd579mw29h3p7lzbk0d58l 0 27 \
-92ild03ckvbwjltz4ufea7gbsuzf2yzv87ida81w8d0iw37oh293td2xekmgma2zzkg5uinivqleka8dzv6d45w8mcb6g58uqeblap64hcuvwn6j7yuk7gsdc \
gpqogmfesn2woz104jojzj0xmwmkmtta2v9678s9tg5kvze5vcqfbk6o7d41kfgdhna9gt4a4iancwk12jard26nbzoipft4o37cqafo8a1s3fxhf0bcwlntb atd6h3 @2d,1 8xisxv7b10j \
7y71n5ehdn9c @18,1 40q2b6og3zjfr6ji8yrk @11,1 3bdho6gs7jp9n94itu0mde1j54h1xr1sfdmry8 2jd3mqbu7a0hxqvu9qtb3x8lqep0jkpu8jzzyh789eakts8y3 \
13stq111obidlb6koyrsl7edetxzzzoo0y9ac429l8p0phcmww @q,1 \
md794ulzqfpmoyjsitx3n5en6lyyyu7xscf20w7d0f51lpea45olvyrlmez2vyo8w1phawj02iwj1pftruxfj7ohims6whmegdnjd8t11gqo \
ihnynu7z2k7zk037u2poq64yq0zqh7ih685c949bdhsvhw5rduvlyn6ni7i1umgeaksjhhtkd1ds14yt062n4srcvsgozl5iluphbl95trb73eiyi5 \
bgxa0gkl29p14zkzmrpsu30oqkfmmntz2ipn3atqevkz04zgvslsdsrt2las89vwu4a7gpxbn3oq24a9gy5d04gsm2hdn85qwiyr2qywqmb3el6fbyg85s @f,1 \
1atszg9urc6aiy429dfe1frl7sc55iyhh35kiq0wk875bhkahaxu5i08mcan8uhwyocteovebmu5rhtdv65w6arri3822j08hmyi7utup9nf1xsj4gk1mrblqvohz4 \
r32dlz5x94x47tnibb24g3i79hh4zkuibsnyj2ohj642xa5k8vlv1cpx78qsg2eh8u7bd4xmnfkubl16uo2v4mecsbum88ya6xm6pxicdq02aezj8w4ryninvgeqa2hh \
1rhvfvwrb1iicp6z7wxzad2esmeg1q2sgerq059r8u53bs41777vir8jr350iw2awj38m1s0r9eqqgcsuvzx1uylixjqwqba72a84nlxicgowddxfg9y9tynfq7dbixtm2u4g @9k,6 -1wq4cb @o,1 \
-9uos1 @4,1 rwcip @3ek,3 @9k,4 -jwn9p @8,1 5y6wv @7d,1 9p5x2p @41x,5 0 1 @9k,4 53d3gl @9k,5 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv \
22djmvoq6mkmc2zy8 5sq2xubv5f51rm45l abvq6efmx4v3oezr4 bu85nbk91bhmzrj09 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg cuw3gf @e,1 @30o,8 1h 2s \
@2pw,4 31 0 39 0 @18h,3 kk8cfd 0 1 2t 0 3 1 0 1 l4kt @s6,2 9iygmz @423,5 47yv5 @9q,5 5r8np @6,2 1j1u9j 0 1 52ajn @j1,2 4j6h5 @j1,2 cysl3 @6,2 t6an ilsnk 7 \
12nxj @c1,1 4 lo2k9 @jm,2 2ep61l @u,3 0 3 @1z0,c @39k,9 7de31t 0 1 4kzowv @8e,2 p @9,2 @39k,a @i1,6 @6,3 @39k,v q @1zl,2 @9,4 @1zf,9 @2c5,6 5 13owbv 1 zg \
@f,2 gjddrn @f,2 s @6,2 @i,3 d @9,2 3 @9,2 @10,4 3b2ozl @1zf,7 @1zc,1k @3,6 @4l5,8 @1q4,8 j 0 1 7nh9j5 @i,2 4fy3mv @f,2 s 0 @w9,4 @2uv,3 @1qa,9 @4uy,a \
@3,3 @4l5,y @3,6 2i6bpr @8h,1 -1u5acd @8d,1 2xq0rv 0 c1v3p @8w,1 3vrrt @8v,1 etav @in,1 -2q36f @4,1 q 9 @c,1 18w5ry0 i -jk8xtli1 rpmoczk0 r 8hoj8j1nel0z \
kmgc7d007wg0 10 nelsygtnkp 0 19 3opubxy32k1qoh0a3f8jooez34uh2xkn cvgsbtt1mbvthhwkxdujyouz07qvs169s j 2vu36kcm94ctpv qbfh7hcu67rog s 1w7ucyix9dlfan2xmv \
jl3e12ec48dug4tfk 11 -22s7qaij43ucsdtp mqthgc2pono7hkow 1a -1gq5lancf6ntr9cp764k14qx12tj76g2ndctkr 3js84bjq3ni8gandk7g1uh8903opzwxegmw20w t \
-9043bj2kaslabodgpm06oz i19h1xk7lvishfswyvzmjm2o 12 -4gev1d5bxvvgxniu52poia7 f11w7lyuc89nqj63h2nosce8 1b 537gdok6pr0sdd5db80fwj515zghrymb1lev1vly5jljj \
l3xas9b4eytvzj46w1yhiwq4u8ewc4k3cfjm3chgyzlt2 1k -67kxltyxce074deeyk8w f598acrxp4z20ydpo0ll 13 1gqbet7p91lvug865rwmvauruokb7q9azkv0u \
1cg0dx0e41ilr568cqaqqeodsfk8dju8eh7061 1c 7s3aq502u6z0vurmvbxnsx2jhheb9f5s0vsvpg46bpmlygbeefoangd3itc \
c3gwli75569wf2unt3zfe5850bz4gx9r9e2f9qlum9htdr2k61hdammtisp 1l -131i0xh02q0ane8hgbb4als4aznhae5gi29s @6,1 23 -18l08bimcpojj817t5i1qftaplhrschqbro0lc 0 1d \
-shitz1r3ucho1wnp7q25tsiog7vc5bcqw73up0r16fo9mhbuz9p1rukyqsgo0d0hvi140js 2irb43c62nxb03y3tc1oa0ofxj6l13m20q9i0kxspwvwtq4v092xgriaeok21mg1xeyjoo1n 1m \
-1inxlzi9kgd1hatw9tu4zh986uxzcqebzjlutuw4tnvu5l67e 20p1oljp0hv7gb5kjn5f114bngdew83nxenym30zmzmdbd15ov 24 36kgmnzqqjxuikjipnyv16fshbgtv1rgr2mxhs32ebf863t6o \
0 1n 3jajwotvbu09ti9ljxcphpm7oh07yo16nlwe6j2lvc209bcly58g0w5fpd494v4x0vmtnidku91tkenbtls5busvqt8hsyiyh6t5umbzzdvk \
7wvsmpcumqx9hpovw6slsjpbrpi4ym2lebftc4csd82hz8q1cwe97va6xvoglw28bj57hn9y65anpcmcksh8rzqg37sgaglb4bv7u47ac9y9 1w \
-63hu3kbe6sbrw2wzmtrtlbp1w5wyi8umkvuzq1iq087jcb8gyu24hji0i8lssf8tt0bzfqaata372vyfuey6o74b6m6exuplliu1b2f3gtfk 0 25 \
-32iojdhcdpvuwwtrrsybht6amexgoh1do3xnfutkpml3zbf00hfft9184dvtxevwqdx6de5kny0yhruu6ut8nmgngdxohemexu7bxeeww \
2myljkga7kz35wkamq9j9ikfx8i1njcv4rt9s1g9geotzqwogasr2mfebak5jaoqrudqhvrbe1rjwg7g6xhqxbwtd2lhfhj3pfyem1efg3bf 1x \
-1tzpd50hwu1z63ghpag1z80liehx26jhnq5kc59m3yc9jdz4eeydja7iotdprrndh9ujd0krce8zu5rpy4unjsirjfouxkrfo5nmntase5mf17vljm5s \
2aynsuuikr798q9o3p2m9403xesi39o3cgby21czz8tojgufuw9tpp832zco4tefo3viphc87hd6oo44dw9x9a4xdcgx1qocjmhgi9j8r23cw5y7eol1 26 \
1zkha4svagu3ynyb4re9kp01emr99ylcq2f68bk6act3rv4vw3i5raczy41ifxmrzkij966bqd8p7y9zbj5jxft4hzmk7tqdck98abemtbav5dxfyu2o 0 27 \
-10omg94nw0qnemncp3v818en3iyzdw3fcgeye6qynlu8yrxf0e7b2j0ywovqhg3ijua8lela3aevcjeigrx2pg6v6zz50zpvlnedyqu3p3ywdowfvhopzafn2bk \
213s40zukh5og5kiz6e5xzz5urzzxmexn51axoy04xvlfz1cuutgu1gyagk7esbpmuk0twttgxupd1suxdpmk3bw7axzczx81q5vnp7cz9v5fjmca7es0ubhyfl 5m0pzr @az,1 16mu4478k2vb \
158woeq00fsw0 @18,1 1v60ntdwiu7wwwt5vdbsw @11,1 nhtd4s4aekjanggcjof8fy3hndaelt80a380lc @u,1 1jguszudau6ik5gvqag9dp89aezn5wda84ifj843q990fkr24u8 @q,1 \
4g637u1l53pfsmej9wzjq7ep6nxz6bb9ibqbktxjc8jq5z0c81r0mjymq35ce9ba25ig2x99j7gu7janhzesmi8b22zstme6y1aqsrfkia328 @j,1 \
142xtdt3by7kimjt0frkih2p8t6w20ib3f2fhauk70pr243mj2q3ok1tixvy19nou4lifgnnkvw2cws2r04yzkjgjfnr1x5l9fk5y6ci2e7szk2hsm30r280 @f,1 \
5u3r0lkt5okbxcetx934aokn7w9t0lvgmvq7dsftmwlpa801vl2r4qaymtqh0jdvdbuu5h5ynhp2habvv87ytmjqcjarabe08l4oxjdg66hmbza974myrfu5detopvk \
6idck72mov7xdu4xnchzxol9o5viu2elag4ak5wgfd4dmaqa39y4xt55o15z6phtqpkms0ktarc2gm9mwyq3399g2z4vaetitn4y5zfzh2qqhwlcwzu0rec1wa6ldghtgb \
fff1cd53czxulafcs8r835koyov5xuwugjwt7j9ustycnm9yyowa6vdyqip1hyqqospfpmg6pderp83zssn1sj64lui2c3pfp99gmiw8vevuk1pxytjalx9auuekzp4ifofxmo @1z9,4 -cc8hh bwo3k \
-2fmbep @2x,1 -4dbgf5 @39,1 mxabb @s,1 @xl,4 -ey57in @8,1 -2x0a0l 0 -5aalr @3n,1 4ntfin @1zf,3 c5i9 0 0 1 @34f,4 @et,e d4ngwxfl3at4j6yqx @et,5 @ej,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0536Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0536Rows : Rows :=
  SourceModel.build half0536Geometry HalfCapacityData.lines
def half0536 : Input :=
  mkInput 178 2 .bound
    (22709255873411446079832415976865922933059243998620533368575603208875533599951381941327 /
      141804376417290423640576973179136496692220533649610640320799375000000000000000000000000)
    half0536Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0537Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0537Rows : Rows :=
  SourceModel.build half0537Geometry HalfCapacityData.lines
def half0537 : Input :=
  mkInput 179 0 .bound
    (23039488981024821131332561118258765469231648764130269 / 124999998625000004499999995500000000000000000000000000)
    half0537Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0538Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0538Rows : Rows :=
  SourceModel.build half0538Geometry HalfCapacityData.lines
def half0538 : Input :=
  mkInput 179 1 .bound
    (6300640841499517532508449829225412792556716144014368468824360869442985563 / 35601615047297300029998367621863261068650765239250000000000000000000000000)
    half0538Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0539Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0539Rows : Rows :=
  SourceModel.build half0539Geometry HalfCapacityData.lines
def half0539 : Input :=
  mkInput 179 2 .bound
    (12834880382634009840393981065625063876553287243124794590493259454972176083 /
      71203229453765531344742231560522597595371173803750000000000000000000000000)
    half0539Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0540Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0540Rows : Rows :=
  SourceModel.build half0540Geometry HalfCapacityData.lines
def half0540 : Input :=
  mkInput 180 0 .bound
    (24020973707800826208046974441266046467869738390635539 / 124999999250000001374999999250000000000000000000000000)
    half0540Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0541Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0541Rows : Rows :=
  SourceModel.build half0541Geometry HalfCapacityData.lines
def half0541 : Input :=
  mkInput 180 1 .bound
    (3871726160789842983034692452846325515938337783217391329775139566529 / 22702245382674413203332139734129313761788514648437500000000000000000)
    half0541Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0542Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0542Rows : Rows :=
  SourceModel.build half0542Geometry HalfCapacityData.lines
def half0542 : Input :=
  mkInput 180 2 .bound
    (9699335742560542303082227850260684765747347869008486531104575110186292833373073 /
      55793037582944183266631407335391746093341650726214317000000000000000000000000000)
    half0542Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0543Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0543Rows : Rows :=
  SourceModel.build half0543Geometry HalfCapacityData.lines
def half0543 : Input :=
  mkInput 181 0 .bound
    (5483235918083550045825190156920894372396183818117503 / 31249999843749999625000001125000000000000000000000000)
    half0543Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0544Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0544Rows : Rows :=
  SourceModel.build half0544Geometry HalfCapacityData.lines
def half0544 : Input :=
  mkInput 181 1 .bound
    (1008557954253907740204905751509303108639228959189585116218356714945251462134941247 /
      6329175983091704841600768381576568849813233155032993227000000000000000000000000000)
    half0544Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0545Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0545Rows : Rows :=
  SourceModel.build half0545Geometry HalfCapacityData.lines
def half0545 : Input :=
  mkInput 181 2 .bound
    (9313583187222401203139270437140328698416249048265816037098691985743580387 / 56962584132638263554047228397623146306503060957000000000000000000000000000)
    half0545Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0546Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0546Rows : Rows :=
  SourceModel.build half0546Geometry HalfCapacityData.lines
def half0546 : Input :=
  mkInput 182 0 .bound
    (18829880773164609586125798721087718859761649993046459 / 99999999400000000300000001000000000000000000000000000)
    half0546Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0547Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0547Rows : Rows :=
  SourceModel.build half0547Geometry HalfCapacityData.lines
def half0547 : Input :=
  mkInput 182 1 .bound
    (17769584418404559928994779500672663903184027919546556745291401076766600368474953171 /
      101718900135135142637695777903890486479007087919038993882500000000000000000000000000)
    half0547Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0548Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0548Rows : Rows :=
  SourceModel.build half0548Geometry HalfCapacityData.lines
def half0548 : Input :=
  mkInput 182 2 .bound
    (15746778560451760183398201900347101950278610717407528910728917617678673489 /
      89004036906210951443154889942716538905183673803750000000000000000000000000)
    half0548Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0549Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0549Rows : Rows :=
  SourceModel.build half0549Geometry HalfCapacityData.lines
def half0549 : Input :=
  mkInput 183 0 .bound
    (6231468895693698757031213289582253092177048549725533 / 31249999718750000812499999250000000000000000000000000)
    half0549Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0550Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0550Rows : Rows :=
  SourceModel.build half0550Geometry HalfCapacityData.lines
def half0550 : Input :=
  mkInput 183 1 .bound
    (293236302754664430066122836992059841042797647017551322318107191625789926502083 /
      1802405303567731120176750966557662672191748012662805000000000000000000000000000)
    half0550Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0551Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0551Rows : Rows :=
  SourceModel.build half0551Geometry HalfCapacityData.lines
def half0551 : Input :=
  mkInput 183 2 .bound
    (1873877394130811512807144249479156667121153242571483357813719799649792463298375070193 /
      11265033214888518475014875996360905302190380679455031513808437500000000000000000000000)
    half0551Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0536, half0536Geometry⟩,
  ⟨half0537, half0537Geometry⟩,
  ⟨half0538, half0538Geometry⟩,
  ⟨half0539, half0539Geometry⟩,
  ⟨half0540, half0540Geometry⟩,
  ⟨half0541, half0541Geometry⟩,
  ⟨half0542, half0542Geometry⟩,
  ⟨half0543, half0543Geometry⟩,
  ⟨half0544, half0544Geometry⟩,
  ⟨half0545, half0545Geometry⟩,
  ⟨half0546, half0546Geometry⟩,
  ⟨half0547, half0547Geometry⟩,
  ⟨half0548, half0548Geometry⟩,
  ⟨half0549, half0549Geometry⟩,
  ⟨half0550, half0550Geometry⟩,
  ⟨half0551, half0551Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0536_accepted : GramData.Row.Accepts ⟨half0536, half0536Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0536_check : half0536.check = true := half0536_accepted.1
theorem half0536_source_check : SourceModel.check half0536Geometry HalfCapacityData.lines half0536Rows = true := half0536_accepted.2.1
theorem half0536_box_check : SourceModel.checkBox half0536Geometry half0536 = true := half0536_accepted.2.2.1
theorem half0536_geometry_check : SourceModel.checkGeometry half0536Geometry = true := half0536_accepted.2.2.2.1
theorem half0536_role_check : RoleBinding.checkInput PartitionData.boxes half0536 = true := half0536_accepted.2.2.2.2
theorem half0536_source_rows : half0536Rows = SourceModel.build half0536Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0536_source_check

private theorem half0537_accepted : GramData.Row.Accepts ⟨half0537, half0537Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0537_check : half0537.check = true := half0537_accepted.1
theorem half0537_source_check : SourceModel.check half0537Geometry HalfCapacityData.lines half0537Rows = true := half0537_accepted.2.1
theorem half0537_box_check : SourceModel.checkBox half0537Geometry half0537 = true := half0537_accepted.2.2.1
theorem half0537_geometry_check : SourceModel.checkGeometry half0537Geometry = true := half0537_accepted.2.2.2.1
theorem half0537_role_check : RoleBinding.checkInput PartitionData.boxes half0537 = true := half0537_accepted.2.2.2.2
theorem half0537_source_rows : half0537Rows = SourceModel.build half0537Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0537_source_check

private theorem half0538_accepted : GramData.Row.Accepts ⟨half0538, half0538Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0538_check : half0538.check = true := half0538_accepted.1
theorem half0538_source_check : SourceModel.check half0538Geometry HalfCapacityData.lines half0538Rows = true := half0538_accepted.2.1
theorem half0538_box_check : SourceModel.checkBox half0538Geometry half0538 = true := half0538_accepted.2.2.1
theorem half0538_geometry_check : SourceModel.checkGeometry half0538Geometry = true := half0538_accepted.2.2.2.1
theorem half0538_role_check : RoleBinding.checkInput PartitionData.boxes half0538 = true := half0538_accepted.2.2.2.2
theorem half0538_source_rows : half0538Rows = SourceModel.build half0538Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0538_source_check

private theorem half0539_accepted : GramData.Row.Accepts ⟨half0539, half0539Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0539_check : half0539.check = true := half0539_accepted.1
theorem half0539_source_check : SourceModel.check half0539Geometry HalfCapacityData.lines half0539Rows = true := half0539_accepted.2.1
theorem half0539_box_check : SourceModel.checkBox half0539Geometry half0539 = true := half0539_accepted.2.2.1
theorem half0539_geometry_check : SourceModel.checkGeometry half0539Geometry = true := half0539_accepted.2.2.2.1
theorem half0539_role_check : RoleBinding.checkInput PartitionData.boxes half0539 = true := half0539_accepted.2.2.2.2
theorem half0539_source_rows : half0539Rows = SourceModel.build half0539Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0539_source_check

private theorem half0540_accepted : GramData.Row.Accepts ⟨half0540, half0540Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0540_check : half0540.check = true := half0540_accepted.1
theorem half0540_source_check : SourceModel.check half0540Geometry HalfCapacityData.lines half0540Rows = true := half0540_accepted.2.1
theorem half0540_box_check : SourceModel.checkBox half0540Geometry half0540 = true := half0540_accepted.2.2.1
theorem half0540_geometry_check : SourceModel.checkGeometry half0540Geometry = true := half0540_accepted.2.2.2.1
theorem half0540_role_check : RoleBinding.checkInput PartitionData.boxes half0540 = true := half0540_accepted.2.2.2.2
theorem half0540_source_rows : half0540Rows = SourceModel.build half0540Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0540_source_check

private theorem half0541_accepted : GramData.Row.Accepts ⟨half0541, half0541Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0541_check : half0541.check = true := half0541_accepted.1
theorem half0541_source_check : SourceModel.check half0541Geometry HalfCapacityData.lines half0541Rows = true := half0541_accepted.2.1
theorem half0541_box_check : SourceModel.checkBox half0541Geometry half0541 = true := half0541_accepted.2.2.1
theorem half0541_geometry_check : SourceModel.checkGeometry half0541Geometry = true := half0541_accepted.2.2.2.1
theorem half0541_role_check : RoleBinding.checkInput PartitionData.boxes half0541 = true := half0541_accepted.2.2.2.2
theorem half0541_source_rows : half0541Rows = SourceModel.build half0541Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0541_source_check

private theorem half0542_accepted : GramData.Row.Accepts ⟨half0542, half0542Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0542_check : half0542.check = true := half0542_accepted.1
theorem half0542_source_check : SourceModel.check half0542Geometry HalfCapacityData.lines half0542Rows = true := half0542_accepted.2.1
theorem half0542_box_check : SourceModel.checkBox half0542Geometry half0542 = true := half0542_accepted.2.2.1
theorem half0542_geometry_check : SourceModel.checkGeometry half0542Geometry = true := half0542_accepted.2.2.2.1
theorem half0542_role_check : RoleBinding.checkInput PartitionData.boxes half0542 = true := half0542_accepted.2.2.2.2
theorem half0542_source_rows : half0542Rows = SourceModel.build half0542Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0542_source_check

private theorem half0543_accepted : GramData.Row.Accepts ⟨half0543, half0543Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0543_check : half0543.check = true := half0543_accepted.1
theorem half0543_source_check : SourceModel.check half0543Geometry HalfCapacityData.lines half0543Rows = true := half0543_accepted.2.1
theorem half0543_box_check : SourceModel.checkBox half0543Geometry half0543 = true := half0543_accepted.2.2.1
theorem half0543_geometry_check : SourceModel.checkGeometry half0543Geometry = true := half0543_accepted.2.2.2.1
theorem half0543_role_check : RoleBinding.checkInput PartitionData.boxes half0543 = true := half0543_accepted.2.2.2.2
theorem half0543_source_rows : half0543Rows = SourceModel.build half0543Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0543_source_check

private theorem half0544_accepted : GramData.Row.Accepts ⟨half0544, half0544Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0544_check : half0544.check = true := half0544_accepted.1
theorem half0544_source_check : SourceModel.check half0544Geometry HalfCapacityData.lines half0544Rows = true := half0544_accepted.2.1
theorem half0544_box_check : SourceModel.checkBox half0544Geometry half0544 = true := half0544_accepted.2.2.1
theorem half0544_geometry_check : SourceModel.checkGeometry half0544Geometry = true := half0544_accepted.2.2.2.1
theorem half0544_role_check : RoleBinding.checkInput PartitionData.boxes half0544 = true := half0544_accepted.2.2.2.2
theorem half0544_source_rows : half0544Rows = SourceModel.build half0544Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0544_source_check

private theorem half0545_accepted : GramData.Row.Accepts ⟨half0545, half0545Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0545_check : half0545.check = true := half0545_accepted.1
theorem half0545_source_check : SourceModel.check half0545Geometry HalfCapacityData.lines half0545Rows = true := half0545_accepted.2.1
theorem half0545_box_check : SourceModel.checkBox half0545Geometry half0545 = true := half0545_accepted.2.2.1
theorem half0545_geometry_check : SourceModel.checkGeometry half0545Geometry = true := half0545_accepted.2.2.2.1
theorem half0545_role_check : RoleBinding.checkInput PartitionData.boxes half0545 = true := half0545_accepted.2.2.2.2
theorem half0545_source_rows : half0545Rows = SourceModel.build half0545Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0545_source_check

private theorem half0546_accepted : GramData.Row.Accepts ⟨half0546, half0546Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0546_check : half0546.check = true := half0546_accepted.1
theorem half0546_source_check : SourceModel.check half0546Geometry HalfCapacityData.lines half0546Rows = true := half0546_accepted.2.1
theorem half0546_box_check : SourceModel.checkBox half0546Geometry half0546 = true := half0546_accepted.2.2.1
theorem half0546_geometry_check : SourceModel.checkGeometry half0546Geometry = true := half0546_accepted.2.2.2.1
theorem half0546_role_check : RoleBinding.checkInput PartitionData.boxes half0546 = true := half0546_accepted.2.2.2.2
theorem half0546_source_rows : half0546Rows = SourceModel.build half0546Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0546_source_check

private theorem half0547_accepted : GramData.Row.Accepts ⟨half0547, half0547Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0547_check : half0547.check = true := half0547_accepted.1
theorem half0547_source_check : SourceModel.check half0547Geometry HalfCapacityData.lines half0547Rows = true := half0547_accepted.2.1
theorem half0547_box_check : SourceModel.checkBox half0547Geometry half0547 = true := half0547_accepted.2.2.1
theorem half0547_geometry_check : SourceModel.checkGeometry half0547Geometry = true := half0547_accepted.2.2.2.1
theorem half0547_role_check : RoleBinding.checkInput PartitionData.boxes half0547 = true := half0547_accepted.2.2.2.2
theorem half0547_source_rows : half0547Rows = SourceModel.build half0547Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0547_source_check

private theorem half0548_accepted : GramData.Row.Accepts ⟨half0548, half0548Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0548_check : half0548.check = true := half0548_accepted.1
theorem half0548_source_check : SourceModel.check half0548Geometry HalfCapacityData.lines half0548Rows = true := half0548_accepted.2.1
theorem half0548_box_check : SourceModel.checkBox half0548Geometry half0548 = true := half0548_accepted.2.2.1
theorem half0548_geometry_check : SourceModel.checkGeometry half0548Geometry = true := half0548_accepted.2.2.2.1
theorem half0548_role_check : RoleBinding.checkInput PartitionData.boxes half0548 = true := half0548_accepted.2.2.2.2
theorem half0548_source_rows : half0548Rows = SourceModel.build half0548Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0548_source_check

private theorem half0549_accepted : GramData.Row.Accepts ⟨half0549, half0549Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0549_check : half0549.check = true := half0549_accepted.1
theorem half0549_source_check : SourceModel.check half0549Geometry HalfCapacityData.lines half0549Rows = true := half0549_accepted.2.1
theorem half0549_box_check : SourceModel.checkBox half0549Geometry half0549 = true := half0549_accepted.2.2.1
theorem half0549_geometry_check : SourceModel.checkGeometry half0549Geometry = true := half0549_accepted.2.2.2.1
theorem half0549_role_check : RoleBinding.checkInput PartitionData.boxes half0549 = true := half0549_accepted.2.2.2.2
theorem half0549_source_rows : half0549Rows = SourceModel.build half0549Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0549_source_check

private theorem half0550_accepted : GramData.Row.Accepts ⟨half0550, half0550Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0550_check : half0550.check = true := half0550_accepted.1
theorem half0550_source_check : SourceModel.check half0550Geometry HalfCapacityData.lines half0550Rows = true := half0550_accepted.2.1
theorem half0550_box_check : SourceModel.checkBox half0550Geometry half0550 = true := half0550_accepted.2.2.1
theorem half0550_geometry_check : SourceModel.checkGeometry half0550Geometry = true := half0550_accepted.2.2.2.1
theorem half0550_role_check : RoleBinding.checkInput PartitionData.boxes half0550 = true := half0550_accepted.2.2.2.2
theorem half0550_source_rows : half0550Rows = SourceModel.build half0550Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0550_source_check

private theorem half0551_accepted : GramData.Row.Accepts ⟨half0551, half0551Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0551_check : half0551.check = true := half0551_accepted.1
theorem half0551_source_check : SourceModel.check half0551Geometry HalfCapacityData.lines half0551Rows = true := half0551_accepted.2.1
theorem half0551_box_check : SourceModel.checkBox half0551Geometry half0551 = true := half0551_accepted.2.2.1
theorem half0551_geometry_check : SourceModel.checkGeometry half0551Geometry = true := half0551_accepted.2.2.2.1
theorem half0551_role_check : RoleBinding.checkInput PartitionData.boxes half0551 = true := half0551_accepted.2.2.2.2
theorem half0551_source_rows : half0551Rows = SourceModel.build half0551Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0551_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0536_check, half0537_check, half0538_check, half0539_check, half0540_check, half0541_check, half0542_check, half0543_check, half0544_check,
    half0545_check, half0546_check, half0547_check, half0548_check, half0549_check, half0550_check, half0551_check]

end DiskCovering.N19.Hexagon.GramData.Block032
